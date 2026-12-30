# Local: Generation and validation of corpus proofs.
"""Replay paired scan successes as individual kernel proofs on the imported bodies."""

import argparse
import csv
import json
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

# A single dispatcher can have hundreds of call sites with several origin paths each.
csv.field_size_limit(16 * 1024 * 1024)

ROOT = Path(__file__).resolve().parents[1]
HEADER = """import Rust.Proofs.Coverage.RegionInputs
import Rust.Proofs.Coverage.Callbacks
import Rust.Proofs.Coverage.Replay
import Rust.Tools.Import
open Rust Rust.Coverage Rust.Translation Rust.Translation.Import
set_option maxHeartbeats 10000000
set_option maxRecDepth 65536
set_option synthInstance.maxSize 1024
noncomputable section

def checkedInput {α : Type} (d : Option α) (P : α → Prop) [∀ x, Decidable (P x)]
    (ok : d.any fun x => decide (P x)) : {x // d = some x ∧ P x} := by
  cases d with
  | none => contradiction
  | some x => exact ⟨x, rfl, of_decide_eq_true ok⟩

"""


def path(steps):
    if not isinstance(steps, list) or any(step not in ("left", "right", "behind") for step in steps):
        raise ValueError(f"Unknown projection {steps}")
    return "[" + ",".join("." + step for step in steps) + "]"


def slot(value):
    i, steps = value
    if type(i) is not int or i < 0:
        raise ValueError(f"Unknown local {i}")
    return f"({i},{path(steps)})"


def address_table(bindings):
    entries = {}
    for declaration in bindings:
        i = slot(declaration["addressBinding"])
        exclusive, lender = declaration["exclusive"], declaration["lender"]
        if i in entries or type(exclusive) is not bool:
            raise ValueError(f"Invalid address binding for {i}")
        bound = "none" if lender is None else f"some {slot(lender)}"
        entries[i] = f"({i},{str(exclusive).lower()},{bound})"
    return "[" + ",".join(entries.values()) + "]"


def store_table(stores):
    return "[" + ",".join(f"({slot(src)},{slot(dst)})" for src, dst in stores) + "]"


def enclosure_contract(imports):
    rows = [d for d in imports if {"privateHolders", "guardLoans", "delegatedViews"} & d.keys()]
    if not rows:
        return None
    if len(rows) != 1 or set(rows[0]) != {"privateHolders", "guardLoans", "delegatedViews"}:
        raise ValueError("Expected one complete private storage contract")
    holders, guards, views = (rows[0][key] for key in ("privateHolders", "guardLoans", "delegatedViews"))
    for indices in (holders, guards):
        if (not isinstance(indices, list) or not indices or
                any(type(i) is not int or i < 0 for i in indices) or len(set(indices)) != len(indices)):
            raise ValueError("Expected distinct private holders and protecting loans")
    if not isinstance(views, list) or any(
            not isinstance(pair, list) or len(pair) != 2 or
            any(type(i) is not int or i < 0 for i in pair) or pair[1] not in guards for pair in views):
        raise ValueError("A delegated view requires a declared protecting loan")
    pairs = ",".join(f"({k},{g})" for k, g in views)
    return f"(⟨{holders},{guards},[{pairs}]⟩ : Borrow.Flow.Enclosure)"


def region_table(imports, key):
    result = []
    for decl in imports:
        if key not in decl:
            continue
        i = decl[key]
        if type(i) is not int or i < 0 or ("regionInput" in decl and "regionResult" in decl):
            raise ValueError(f"Invalid region source {decl}")
        if key == "regionInput" and "resultPath" in decl:
            raise ValueError(f"Unexpected result path on region input {decl}")
        access = "none"
        if "elementAccess" in decl:
            kind = decl["elementAccess"]
            if kind not in ("exclusive", "read"):
                raise ValueError(f"Invalid element access {kind}")
            access = "some true" if kind == "exclusive" else "some false"
        result.append(f"({i},{access})")
    return result


def result_path(decl):
    trail = decl.get("resultPath")
    if not isinstance(trail, list) or any(
            not isinstance(p, list) or len(p) != 2 or
            any(type(k) is not int or k < 0 for k in p) for p in trail):
        raise ValueError(f"Invalid result component path {decl}")
    return "[" + ",".join(f"({tag},{field})" for tag, field in trail) + "]"


def writable_cells(imports):
    result = []
    for decl in imports:
        if "writableCell" not in decl:
            continue
        cell = decl["writableCell"]
        entry = decl.get("entry")
        if (not isinstance(cell, list) or len(cell) != 2 or not isinstance(cell[1], list) or
                any(type(n) is not int or n < 0 for n in [entry, cell[0], *cell[1]])):
            raise ValueError(f"Invalid writable result storage {decl}")
        result.append((entry, cell[0], cell[1]))
    return result


def callback_table(imports):
    result = []
    fields = {"callbackDestination", "callbackEntries", "callbackResult", "callbackInput",
              "callbackField", "callbackCells", "callbackArgument"}
    for decl in imports:
        if not fields.intersection(decl):
            continue
        keys = {"callbackDestination", "callbackEntries"}
        holder = keys | {"callbackInput", "path"}
        if set(decl) not in (keys | {"callbackResult"}, keys | {"callbackCells", "resultPath"},
                             keys | {"callbackArgument"},
                             holder, holder | {"callbackField", "offset"}):
            raise ValueError(f"Expected a single callback provider {decl}")
        dest = decl["callbackDestination"]
        entries = decl["callbackEntries"]
        cells = decl.get("callbackCells", [])
        if "callbackCells" in decl and (not isinstance(cells, list) or not cells or
                                         any(type(n) is not int or n < 0 for n in cells) or
                                         len(set(cells)) != len(cells)):
            raise ValueError(f"Invalid callback cell providers {decl}")
        provider = decl.get("callbackArgument", decl.get("callbackResult", decl.get("callbackInput")))
        if (not isinstance(entries, list) or not entries or
                any(type(n) is not int or n < 0 for n in [dest, *entries]) or
                (not cells and (type(provider) is not int or provider < 0)) or
                len(set(entries)) != len(entries)):
            raise ValueError(f"Invalid callback site or targets {decl}")
        if cells:
            site = f".cells {cells} {result_path(decl)}"
        elif "callbackArgument" in decl:
            site = f".argument {provider}"
        elif "callbackResult" in decl:
            site = f".result {provider}"
        else:
            field, offset = decl.get("callbackField", []), decl.get("offset", 0)
            if "callbackField" in decl and (not field or type(offset) is not int or offset < 0):
                raise ValueError(f"Invalid callback field {decl}")
            site = f".input ({provider},{path(decl['path'])}) {offset} {path(field)}"
        result.append(f"({dest},{entries},{site})")
    return result


def input_table(detail, marker):
    if marker not in detail:
        return []
    data = detail.split(marker, 1)[1]
    entries, end = json.JSONDecoder().raw_decode(data)
    if data[end:] and not data[end].isspace():
        raise ValueError(f"Unexpected data after {marker}")
    if detail.count(marker) != 1 or not isinstance(entries, list) or not entries:
        raise ValueError(f"Expected one nonempty input table for {marker}")
    return entries


def pointer_cells(detail, marker):
    result = {}
    for cell in input_table(detail, marker):
        if not isinstance(cell, dict) or set(cell) != {"arg", "path", "offset"}:
            raise ValueError(f"Malformed pointer cell {cell}")
        i, p, off = cell["arg"], path(cell["path"]), cell["offset"]
        if (type(i) is not int or i < 0 or type(off) is not int or off < 0 or (i, p, off) in result):
            raise ValueError(f"Invalid pointer cell {cell}")
        result[i, p, off] = f"(({i},{p}),{off})"
    return list(result.values())


def input_captures(detail):
    """Record references supplied only for initialized guarded fields."""
    result = {}
    for field in input_table(detail, "inputCaptures="):
        required = {"arg", "path", "offset", "trail", "pointerOffset", "exclusive", "referent"}
        if not isinstance(field, dict) or set(field) != required:
            raise ValueError(f"Malformed guarded capture {field}")
        i, p, off = field["arg"], path(field["path"]), field["offset"]
        trail, addr, cap = field["trail"], field["pointerOffset"], field["exclusive"]
        if (any(type(x) is not int or x < 0 for x in [i, off, addr]) or addr < off or
                type(cap) is not bool or not isinstance(trail, list) or not trail or
                any(not isinstance(step, list) or len(step) != 2 or
                    any(type(x) is not int or x < 0 for x in step) for step in trail) or
                not isinstance(field["referent"], str) or not field["referent"]):
            raise ValueError(f"Invalid guarded capture {field}")
        key = i, p, off, tuple(map(tuple, trail))
        if key in result:
            raise ValueError("Repeated guarded capture")
        result[key] = f"(({i},{p}),{off},{list(key[3])},{addr},{json.dumps(cap)})"
    return "[" + ",".join(result.values()) + "]"


def input_headers(detail):
    """Check the exact slot, field paths and element access recorded for a header."""
    result = {}
    for entry in input_table(detail, "inputHeaders="):
        keys = {"arg", "path", "offset", "data", "length", "element", "minimum", "exclusive"}
        if not isinstance(entry, dict) or set(entry) != keys:
            raise ValueError(f"Malformed input header {entry}")
        arg, off, limit = (entry[k] for k in ("arg", "offset", "minimum"))
        if (any(type(n) is not int or n < 0 for n in (arg, off, limit)) or not limit
                or type(entry["exclusive"]) is not bool):
            raise ValueError(f"Invalid input header {entry}")
        paths = []
        for trail in (entry["data"], entry["length"]):
            if (not isinstance(trail, list) or not trail or
                    any(not isinstance(step, list) or len(step) != 2 or
                        any(type(n) is not int or n < 0 for n in step) for step in trail)):
                raise ValueError(f"Invalid header projection {trail}")
            paths.append(list(map(tuple, trail)))
        name = path(entry["path"])
        key = arg, name, off
        if key in result or paths[0] == paths[1]:
            raise ValueError(f"Ambiguous input header {entry}")
        target = read_target(entry["element"])
        result[key] = (f"(({arg},{name}),{off},{paths[0]},{paths[1]},({target}),{limit},"
                       f"{json.dumps(entry['exclusive'])})")
    return "[" + ",".join(result.values()) + "]"


def input_exclusions(detail):
    """Decode entry restrictions separately from ordinary, store-derived flags."""
    result = {}
    for field in input_table(detail, "inputExclusions="):
        if not isinstance(field, dict) or set(field) != {"arg", "path", "offset", "trail", "excluded"}:
            raise ValueError(f"Malformed field exclusion {field}")
        i, p, off = field["arg"], path(field["path"]), field["offset"]
        trail, values = field["trail"], field["excluded"]
        if (not isinstance(trail, list) or not trail or
                any(not isinstance(step, list) or len(step) != 2 for step in trail) or
                any(type(x) is not int or x < 0 for x in [i, off, *(k for pair in trail for k in pair)]) or
                not isinstance(values, list) or len(values) != 1 or type(values[0]) is not bool):
            raise ValueError(f"Invalid field exclusion {field}")
        key = i, p, off, tuple(map(tuple, trail))
        if key in result:
            raise ValueError("Repeated field exclusion")
        result[key] = f"(({i},{p}),{off},{list(key[3])},{json.dumps(values)})"
    return "[" + ",".join(result.values()) + "]"


def input_words(detail, field="inputWords="):
    words = input_table(detail, field)
    result = {}
    for word in words:
        if not isinstance(word, dict) or set(word) != {"arg", "trail", "value"}:
            raise ValueError(f"Malformed argument word {word}")
        i, trail, n = word["arg"], word["trail"], word["value"]
        if (not isinstance(trail, list) or
                any(not isinstance(step, list) or len(step) != 2 for step in trail) or
                any(type(x) is not int or x < 0 for x in [i, n, *(k for pair in trail for k in pair)])):
            raise ValueError(f"Invalid argument word {word}")
        key = i, tuple(map(tuple, trail))
        if key in result:
            raise ValueError("Repeated argument word")
        result[key] = (i, list(key[1]), n)
    return list(result.values())


def owner_fields(detail):
    marker = "ownerFields="
    if marker not in detail:
        return []
    fields = json.loads(detail.split(marker, 1)[1].split()[0])
    if detail.count(marker) != 1 or not isinstance(fields, list) or not fields:
        raise ValueError("Expected one nonempty table of by-value owners")
    result = {}
    for decl in fields:
        if not isinstance(decl, dict) or set(decl) != {"arg", "path", "payload"}:
            raise ValueError(f"Malformed owner field {decl}")
        i = decl["arg"]
        p, inner = path(decl["path"]), path(decl["payload"])
        if (type(i) is not int or i < 0 or not decl["path"] or not decl["payload"] or
                "behind" in decl["path"] + decl["payload"] or (i, p) in result):
            raise ValueError(f"Invalid owner field {decl}")
        result[i, p] = f"({i},{p},{inner})"
    return list(result.values())


def normal_guards(imports):
    """Recover the normal-return conditions and the exact affected sites."""
    providers = {d.get("entry") for d in imports if "name" in d and d.get("reporting") is False}
    result = []
    blocks = set()
    for d in imports:
        if "normalGuard" not in d:
            continue
        row = d["normalGuard"]
        if (set(d) != {"normalGuard"} or not isinstance(row, list) or len(row) != 4
                or any(type(x) is not int or x < 0 for x in row)
                or row[0] not in providers or row[1] in blocks):
            raise ValueError(f"Invalid normal-return condition {d}")
        result.append(tuple(row))
        blocks.add(row[1])
    return result


def read_target(text):
    """Render a closed Rattle Ty from a reported pointer target."""
    if not isinstance(text, str):
        raise ValueError("Invalid read target")
    tokens = iter(text.replace("(", " ").replace(")", " ").split())

    def atom():
        head = next(tokens, "").removeprefix("Rattle.Language.Ty.")
        if head in ("unit", "bool", "usize", "isize", "raw_pointer", "non_null"):
            return "." + head
        if head == "int":
            width = next(tokens, "").removeprefix("Rattle.Language.IntTy.")
            if width in {k + str(n) for k in "iu" for n in (8, 16, 32, 64, 128)}:
                return f".int .{width}"
        if head in ("float", "maybe_nan"):
            fmt = next(tokens, "").removeprefix("Rattle.Ieee.Format.")
            if fmt in ("binary32", "binary64"):
                return f".{head} .{fmt}"
        if head == "maybe_uninit":
            return f".maybe_uninit ({atom()})"
        if head in ("array", "simd", "generic", "named"):
            child = f" ({atom()})" if head in ("array", "simd") else ""
            n = next(tokens, "")
            if n.isascii() and n.isdecimal():
                return f".{head}{child} {int(n)}"
        raise ValueError(f"Invalid read target {text}")

    term = atom()
    if next(tokens, None) is not None:
        raise ValueError(f"Excess read target data {text}")
    return term


def clause_conflict(imports):
    entries = [d for d in imports if "clauseConflict" in d]
    if not entries:
        return None
    if len(entries) != 1 or set(entries[0]) != {"clauseConflict"}:
        raise ValueError("Expected one clause conflict declaration")
    value = entries[0]["clauseConflict"]
    if not isinstance(value, list) or len(value) != 2:
        raise ValueError("Expected clauses and their conflicting indices")
    clauses, keys = value
    if (not isinstance(clauses, list) or not clauses or
            any(not isinstance(c, str) or not c for c in clauses) or
            not isinstance(keys, list) or not keys or
            any(type(k) is not int or not 0 <= k < len(clauses) for k in keys) or
            len(set(keys)) != len(keys)):
        raise ValueError("Invalid clause conflict")
    return clauses, keys


def result_aliases(imports):
    result = {}
    for decl in imports:
        if "resultAlias" not in decl:
            continue
        pair = decl["resultAlias"]
        if (set(decl) != {"resultAlias"} or not isinstance(pair, list) or len(pair) != 2
                or any(type(x) is not int or x < 0 for x in pair) or pair[0] in result):
            raise ValueError(f"Invalid result alias {decl}")
        result[pair[0]] = pair[1]
    return list(result.items())


def scalar_results(imports):
    """Render exact, component-local observations without accepting Lean from a report."""
    result = {}
    for decl in imports:
        if "scalarResult" not in decl:
            continue
        entry, value = decl["scalarResult"], decl.get("value")
        if (set(decl) != {"scalarResult", "resultPath", "value"}
                or type(entry) is not int or entry < 0 or entry in result
                or not isinstance(value, dict) or len(value) != 1):
            raise ValueError(f"Invalid scalar result {decl}")
        kind, n = next(iter(value.items()))
        if kind not in ("word", "address") or type(n) is not int or n < 0:
            raise ValueError(f"Invalid scalar result {decl}")
        v = (f".ptr ⟨{n},.no_provenance⟩" if kind == "address" else
             f".int (Rattle.Language.unsigned_word (Linked.declarations caller.image).target) (.pos {n})")
        result[entry] = f"({entry},{result_path(decl)},{v})"
    return list(result.values())


def result_reads(imports):
    """Recover the exact pointer projections and their shared target types."""
    result = {}
    for decl in imports:
        if "resultRead" not in decl:
            continue
        entry = decl["resultRead"]
        again = decl.get("recursive", False)
        fields = {"resultRead", "resultPath", "targetType"}
        if (type(again) is not bool or set(decl) != (fields | ({"recursive"} if again else set()))
                or type(entry) is not int or entry < 0):
            raise ValueError(f"Invalid result read {decl}")
        trail = result_path(decl)
        if (entry, trail) in result:
            raise ValueError(f"Duplicate result read {decl}")
        result[entry, trail] = f"({entry},{trail},{read_target(decl['targetType'])},{str(again).lower()})"
    return list(result.values())


def slot_targets(imports):
    """Bind each loaded target to the component of a named provider."""
    providers = {d["entry"] for d in imports if "name" in d and "entry" in d
                 and ("exclusiveFields" in d or "sharedFields" in d)}
    targets = {}
    for d in imports:
        if "slotTarget" not in d and "pointee" not in d:
            continue
        entry, cap = d.get("slotTarget"), d.get("exclusive")
        if (set(d) != {"slotTarget", "resultPath", "pointee", "exclusive"}
                or type(entry) is not int or entry < 0 or entry not in providers
                or entry in targets or type(cap) is not bool or not d["resultPath"]):
            raise ValueError(f"Invalid returned slot {d}")
        path = result_path(d)
        fields = "exclusiveFields" if cap else "sharedFields"
        if not any(p.get("entry") == entry and "name" in p and
                   any(isinstance(field, list) and len(field) == 2 and field[0] == d["resultPath"]
                       for field in p.get(fields, [])) for p in imports):
            raise ValueError(f"Unmatched returned slot {d}")
        ty = read_target(d["pointee"])
        targets[entry] = f"({entry},{path},{ty},{str(cap).lower()})"
    return list(targets.values())


def stable_tags(imports):
    """Validate the entire family of provider choices before rendering terms."""
    providers = {d.get("entry") for d in imports if "name" in d}
    slots = {d.get("referenceSlot") for d in imports if "referenceSlot" in d}
    fields = {"stableTag", "throughSlot", "variants"}
    table = {}
    count = 1
    for d in imports:
        if "stableTag" not in d and "throughSlot" not in d:
            continue
        entry, indirect, n = d.get("stableTag"), d.get("throughSlot"), d.get("variants")
        if (set(d) != fields or type(entry) is not int or entry < 0 or entry not in providers
                or entry in table or type(indirect) is not bool or indirect != (entry in slots)
                or type(n) is not int or n < 2 or count * n > 32):
            raise ValueError(f"Invalid stable provider discriminant {d}")
        count *= n
        table[entry] = f"({entry},{str(indirect).lower()},{n})"
    return list(table.values()), count if table else 0


def reference_slots(imports):
    """Check protected loads and any named target permissions."""
    providers = {d.get("entry") for d in imports
                 if "name" in d or "storageSlot" in d or "threadLocal" in d}
    result = {}
    named = []
    fields = {"referenceSlot", "targetLocal", "targetType"}
    extras = {"targetExclusive", "ownerPayload"}
    parent_fields = {"parentLocal", "parentType"}
    parents = []
    chains = []
    for decl in imports:
        if not ({"referenceSlot", "readChain"} | extras | parent_fields).intersection(decl):
            continue
        entry, reg = decl.get("referenceSlot"), decl.get("targetLocal")
        if (set(decl) - {"readChain"} not in (
                fields, fields | {"resultPath"}, fields | extras, fields | extras | parent_fields)
                or not isinstance(decl["targetType"], str) or not decl["targetType"]
                or any(type(n) is not int or n < 0 for n in (entry, reg))
                or entry in result or entry not in providers):
            raise ValueError(f"Invalid protected reference slot {decl}")
        if "resultPath" in decl and result_path(decl) == "[]":
            raise ValueError(f"Empty reference component path {decl}")
        if "targetExclusive" in decl:
            full, pre = decl["targetExclusive"], decl["ownerPayload"]
            if type(full) is not bool or not isinstance(pre, list) or not pre or "behind" in pre:
                raise ValueError(f"Invalid protected target permission {decl}")
            named.append(f"({entry},{str(full).lower()},{path(pre)})")
        if "parentLocal" in decl:
            parent = decl["parentLocal"]
            if (type(parent) is not int or parent < 0
                    or not isinstance(decl["parentType"], str) or not decl["parentType"]):
                raise ValueError(f"Invalid protected parent cell {decl}")
            parents.append(f"({entry},{parent},{read_target(decl['parentType'])})")
        if "readChain" in decl:
            ts = decl["readChain"]
            if (not isinstance(ts, list) or len(ts) < 3 or decl.get("targetExclusive", False)
                    or "parentLocal" in decl or decl["targetType"] != ts[1]):
                raise ValueError(f"Invalid protected read chain {decl}")
            types = [read_target(t) for t in ts]
            if any(t != ".non_null" for t in types[:-1]):
                raise ValueError(f"Non-pointer link in read chain {decl}")
            chains.append(f"({entry},[{','.join(types)}])")
        result[entry] = f"({entry},{reg},{read_target(decl['targetType'])})"
    return list(result.values()), named, parents, chains


def region_cells(imports):
    result = []
    seen = set()
    for decl in imports:
        if "regionCell" not in decl:
            continue
        entry, offset, minimum = (decl.get(k) for k in ("regionCell", "offset", "minimumLength"))
        if (any(type(n) is not int or n < 0 for n in (entry, offset, minimum))
                or entry in seen or decl.get("elementAccess") != "read"
                or any(k in decl for k in ("regionInput", "regionResult", "regionHeader"))):
            raise ValueError(f"Invalid protected region cell {decl}")
        seen.add(entry)
        result.append(f"({entry},{result_path(decl)},{offset},{minimum})")
    return result


def header_table(imports):
    result = []
    for decl in imports:
        if "regionHeader" not in decl:
            continue
        location = decl["regionHeader"], decl["offset"], decl["lengthCutoff"]
        if (any(type(n) is not int or n < 0 for n in location)
                or decl.get("elementAccess") != "read"
                or "regionInput" in decl or "regionResult" in decl):
            raise ValueError(f"Invalid shared header {decl}")
        arg, offset, cut = location
        result.append(f"({arg},{path(decl['path'])},{offset},{cut})")
    return result


def effect_table(effects):
    sites = []
    for effect in effects:
        extract = effect.get("extract")
        if effect["preserveOrigins"] is not (extract is None) or effect["retain"] != []:
            raise ValueError("Expected a scoped contract")
        removal = "none"
        if extract is not None:
            argument, location = extract
            removal = f"some ({int(argument)},{path(location)})"
        slot = effect["typeSlot"]
        ty = "none" if slot is None else f"some {int(slot)}"
        links = [f"(({int(r['argument'])},{path(r['from'])}),{path(r['to'])})"
                 for r in effect["returns"]]
        statics = ",".join(path(q) for q in effect["statics"])
        fresh = ",".join(path(q) for q in effect["fresh"])
        inactive = ",".join(path(q) for q in effect["inactive"])
        families = [
            f"({path(grant['to'])},{int(grant['root'])},{int(grant['fieldType'])},"
            f"{path(grant['field'])},{json.dumps(grant['mutable'])})"
            for grant in effect["families"]
        ]
        views = []
        for view in effect["views"]:
            destinations = view["to"]
            projections = view.get("projections", [[] for _ in destinations])
            parts = [f"({path(dst)},{path(src)})"
                     for dst, src in zip(destinations, projections, strict=True)]
            views.append(f"(({int(view['argument'])},{path(view['from'])}),[{','.join(parts)}])")
        sites.append(
            f"({int(effect['block'])},⟨{ty},[{','.join(links)}],[{statics}],[{fresh}],"
            f"[{inactive}],[{','.join(families)}],[{','.join(views)}],{removal}⟩)"
        )
    return "#[" + ",".join(sites) + "]"


def table_witnesses(imports):
    fields = ("entry", "receiver", "interface", "trait", "methods")
    tables = ["⟨" + ",".join(str(int(d[k])) for k in fields) + "⟩"
              for d in imports if "trait" in d]
    return "[" + ",".join(tables) + "]"


def drop_witnesses(imports):
    fields = ("self", "witness", "dropTrait", "table", "normal", "reporting")
    drops = ["⟨" + ",".join(str(int(d[k])) for k in fields) + "⟩"
             for d in imports if "dropTrait" in d]
    return "[" + ",".join(drops) + "]"


def thread_witnesses(imports):
    threads = [
        f"⟨{int(d['entry'])},{int(d['threadLocal'])},{int(d['typeSlot'])},"
        f"{json.dumps(d['mutable'])},{int(d['element'])}⟩"
        for d in imports if "threadLocal" in d
    ]
    return "[" + ",".join(threads) + "]"


def release_witnesses(imports):
    releases = [
        f"⟨{int(d['entry'])},{int(d['releaseOwner'])},{int(d['element'])},"
        f"{json.dumps(d['reporting'])}⟩"
        for d in imports if "releaseOwner" in d
    ]
    return "[" + ",".join(releases) + "]"


def proof(row, rattle_path=None, source_rows=False, row_batch=0, indexed_graph=False):
    """Check the selected inputs, boundary declarations and both derivations together."""
    capture = Path(row["capture"]).stem
    i = int(row["index"])
    name = f"Case{capture}_{i}"
    element_cases = stable_cases = 0
    targets = []
    paths = "paths" in row["detail"].split()
    graph = "graph" in row["detail"].split()
    partitioned = "partitioned" in row["detail"].split()
    discards = (json.loads(row["detail"].split("discards=")[1].split(" graph")[0])
                if "discards=" in row["detail"] else [])
    unread = (json.loads(row["detail"].split("unreadReleases=")[1].split(" discards=")[0])
              if "unreadReleases=" in row["detail"] else [])
    header_releases = (json.loads(row["detail"].split("headerReleases=")[1].split()[0])
                       if "headerReleases=" in row["detail"] else [])
    if not isinstance(header_releases, list) or not isinstance(unread, list) or any(
            not isinstance(p, list) or len(p) != 2 or p[0] not in discards or
            any(type(n) is not int or n < 0 for n in p) for p in unread + header_releases):
        raise ValueError("Expected pairs of discard blocks and release entries")
    if discards and (not graph or not paths or "imports" not in row or
                     any(type(j) is not int or j < 0 for j in discards)):
        raise ValueError("Silent drops require a caller graph and a list of block numbers")
    if partitioned and not (graph and paths and "imports" in row):
        raise ValueError("A loan partition requires a caller graph proof")
    split = "true" if "alternatives" in row["detail"].split() else "false"
    flags = (json.loads(row["detail"].split("flags=")[1].split(" paths")[0])
             if "flags=" in row["detail"] else [])
    if flags and (not paths or split == "true" or any(type(i) is not int or i < 0 for i in flags)):
        raise ValueError("Expected a list of drop flag indices on an unsplit path proof")
    hints = f" (Scan.flagHints root {flags})" if flags else ""
    refinement = f" {flags}" if flags else ""
    if partitioned:
        refinement += " (copies := copies)"
    callers = "imports" in row
    omitted = (json.loads(row["detail"].split("omittedEdges=")[1].split()[0])
               if "omittedEdges=" in row["detail"] else [])
    if omitted:
        if not (callers and graph and paths and isinstance(omitted, list)) or any(
                not isinstance(edge, list) or len(edge) != 2 or
                any(type(i) is not int or i < 0 for i in edge) for edge in omitted):
            raise ValueError("Expected a caller graph with pairs of row and successor indices")
        exclusions = "[" + ",".join(f"({i},{j})" for i, j in omitted) + "]"
        refinement += f" (omitted := {exclusions})"
    if source_rows and (not callers or rattle_path is None):
        raise ValueError("Source row import requires a Rattle caller")
    if row_batch and (not callers or rattle_path is None or row_batch < 1):
        raise ValueError("Replay batches require a Rattle caller and a positive batch size")
    rows = source_rows and paths
    guided = paths and bool(row_batch)
    check_rows = guided and not rows
    conditional = row["borrow"] != "true"
    bounds = json.loads(row["detail"].split("outlivesResult=")[1]) if conditional else []
    bound_def = (f"def requiredBounds : Borrow.Flow.OutlivesResult := fun i => i ∈ ({bounds} : List Nat)"
                 if conditional else "")
    out = "requiredBounds" if conditional else "(fun _ => False)"
    projection = f"Scan.source {split}" if paths else "Scan.ResultBounds.project"
    projected_source = f"({projection} root mode {out}{refinement})"
    src = f"{projected_source}.bind (some target)"
    # Share one verified base row across the copies produced by flag and
    # loan refinement. The trusted-source mode still supplies complete rows.
    if check_rows:
        edges = exclusions if omitted else "[]"
        checked_source = f"(Scan.baseProjection {split} root mode {out} {edges})"
    tests = {}
    artifact = ""
    document = f"def doc := doc{capture}"
    item = f"  let item ← doc.bodies[{i}]?"
    if rattle_path is not None:
        if rattle_path.name != row["capture"]:
            raise ValueError("Rattle import does not match the selected capture")
        ref = f"{json.dumps(str(rattle_path.resolve()))} {i}"
        if not callers:
            artifact = f"def artifact := rattle_linked% {ref}"
    if callers:
        imports = json.loads(row["imports"])
        conflict = clause_conflict(imports)
        if conflict is not None:
            clauses, keys = conflict
            labels = json.dumps(clauses, ensure_ascii=False)
            tests["recordedClauses"] = f"item.clauseConflict? = some (#{labels},#{keys})"
            tests["recordedDomain"] = (
                f"src.staticDomain = (⟨List.range {len(clauses)},[{keys}]⟩ : Rust.StaticDomain)")
        effects = json.loads(row["effects"])
        primitives = [d for d in imports if "primitive" in d]
        if primitives and primitives != [{"primitive": "exposeProvenance"}]:
            raise ValueError("Unexpected primitive operation requirements")
        bindings = [d for d in imports if "addressBinding" in d]
        covered = []
        borrowed_inputs = []
        ranges = []
        for binding in bindings:
            if "addressRange" in binding:
                key, fields = binding["addressBinding"]
                if (binding["addressRange"] is not True or type(key) is not int or key < 0 or fields
                        or binding["lender"] is not None or "throughResult" in binding or "borrowedInput" in binding):
                    raise ValueError("Expected a frame-local address range")
                ranges.append(key)
            if "borrowedInput" in binding:
                key, fields = binding["addressBinding"]
                if (binding["borrowedInput"] is not True or not binding["exclusive"] or fields
                        or binding["lender"] != binding["addressBinding"] or type(key) is not int or key < 0):
                    raise ValueError("Expected exclusive access to an input cell")
                borrowed_inputs.append(key)
            if "throughResult" in binding:
                if binding["throughResult"] is not True or binding["lender"] is not None:
                    raise ValueError("Expected a separate external result lifetime")
                covered.append(slot(binding["addressBinding"]))
        stores = [d["storeBound"] for d in imports if "storeBound" in d]
        lasting = [d["lastingLoan"] for d in imports if "lastingLoan" in d]
        enclosure = enclosure_contract(imports)
        if enclosure and (not partitioned or not discards or not omitted or split == "true"):
            raise ValueError("Unexpected private storage refinement")
        if lasting and not stores:
            raise ValueError("Lasting loans require recorded storage bounds")
        if stores and (not paths or split == "true"):
            raise ValueError("Unexpected refinement for input-to-storage bounds")
        exact = [(int(d["entry"]), int(d["exactByte"])) for d in imports if "exactByte" in d]
        byte_sites = [(int(d["entry"]), int(d["protectedByte"]), list(map(int, d["byteCuts"])))
                      for d in imports if "protectedByte" in d]
        if byte_sites:
            if len(byte_sites) != 1 or not exact:
                raise ValueError("Expected one protected byte and its comparison constants")
            provider, offset, cuts = byte_sites[0]
            byte_site = f"({provider}, {offset})"
            tests["recordedByteCuts"] = f"Scan.ByteProvider.cuts item caller = {cuts}"
        words = [(int(d["entry"]), int(d["exactUsize"])) for d in imports if "exactUsize" in d]
        if any("elementAccess" in d and not ("regionInput" in d or "regionResult" in d
                                             or "regionHeader" in d or "regionCell" in d) for d in imports):
            raise ValueError("Element access requires a region source")
        region_inputs = region_table(imports, "regionInput")
        if "elementCases=" in row["detail"]:
            element_cases = int(row["detail"].split("elementCases=")[1].split()[0])
            if not 2 <= element_cases <= 32:
                raise ValueError("Invalid element case count")
        if element_cases and not any("regionInput" in d and d.get("elementAccess") == "read"
                                     for d in imports):
            raise ValueError("Element cases require a read-only input region")
        region_results = region_table(imports, "regionResult")
        fixed_counts = []
        for decl in imports:
            if "fixedCount" in decl and ("regionResult" not in decl or "resultPath" in decl or
                                         type(decl["fixedCount"]) is not int or decl["fixedCount"] < 0):
                raise ValueError(f"Invalid fixed region count {decl}")
            if "fixedCount" in decl:
                fixed_counts.append(f"({decl['regionResult']},{decl['fixedCount']})")
        protected = region_cells(imports)
        references, named_targets, parent_cells, read_chains = reference_slots(imports)
        fixed_tags, stable_cases = stable_tags(imports)
        callbacks = callback_table(imports)
        if bool(callbacks) != ("callbacks" in row["detail"].split()):
            raise ValueError("Missing or unexpected callback requirements")
        if callbacks and row["detail"].startswith("structured ") and any(
                "callbackDestination" in d and "callbackArgument" not in d for d in imports):
            raise ValueError("Expected argument callbacks in a symbolic interface")
        headers = header_table(imports)
        if fixed_tags:
            if element_cases or row["stage"] == "generic" or words or exact or headers or byte_sites or callbacks:
                raise ValueError("Incompatible provider tag family")
            tests["recordedStableTags"] = f"Scan.stableTags caller mir = [{','.join(fixed_tags)}]"
        if callbacks and (region_inputs or region_results or protected or references or headers or words or exact):
            raise ValueError("Incompatible callback and provider profiles")
        if headers and (region_inputs or region_results or protected or references):
            raise ValueError("Multiple region profiles in one caller")
        cells = [(int(d["entry"]), int(d["sharedCell"])) for d in imports if "sharedCell" in d]
        exclusive = [(int(d["entry"]), int(d["exclusiveCell"])) for d in imports if "exclusiveCell" in d]
        mutable = [(int(d["entry"]), int(d["exclusiveResult"])) for d in imports if "exclusiveResult" in d]
        def field_table(kind):
            return [(int(d["entry"]), [([(int(k), int(j)) for k, j in path], int(slot))
                                       for path, slot in d[kind]]) for d in imports if kind in d]

        constant_tags = field_table("constantTags")
        reads = result_reads(imports)
        if bool(reads) != ("resultReads" in row["detail"].split()):
            raise ValueError("Missing or unexpected result reads")
        if reads and (row["stage"] == "generic" or callbacks or region_inputs or region_results or
                      protected or references or fixed_tags or headers or words or exact):
            raise ValueError("Incompatible result read profile")
        result_tags = []
        for pair in field_table("resultTags"):
            if pair not in result_tags:
                result_tags.append(pair)
        argument_tags = []
        for decl in imports:
            if "argumentTags" not in decl:
                continue
            index, tags = decl["argumentTags"]
            pair = (int(decl["entry"]), int(index),
                    [([(int(k), int(j)) for k, j in path], int(tag)) for path, tag in tags])
            if pair not in argument_tags:
                argument_tags.append(pair)
        if argument_tags and not result_tags:
            raise ValueError("Missing selected result component paths")
        views = field_table("sharedFields")
        full = field_table("exclusiveFields")
        writable = writable_cells(imports)
        def storage_guarantee(marker):
            entries = []
            for decl in imports:
                if marker not in decl:
                    continue
                if decl[marker] is not True or "writableCell" not in decl:
                    raise ValueError(f"Expected {marker} on a writable result")
                if decl["entry"] not in entries:
                    entries.append(decl["entry"])
            return entries

        nonzero_storage = storage_guarantee("nonzeroStorage")
        bounded_storage = storage_guarantee("storageExtent")
        nullary = [(int(d["entry"]), int(d["nullaryResult"])) for d in imports if "nullaryResult" in d]
        published = row["detail"].startswith(("published ", "structured published "))
        targets = slot_targets(imports)
        if targets:
            if not row["detail"].startswith("structured published ") or callbacks or fixed_tags:
                raise ValueError("Incompatible returned slot profile")
            tests["recordedSlotTargets"] = f"Scan.slotTargets caller = [{','.join(targets)}]"
        if published and callbacks:
            raise ValueError("Incompatible callback and published result profiles")
        guards = normal_guards(imports)
        scalars = scalar_results(imports)
        aliases = result_aliases(imports)
        returned = "true" if aliases or scalars or fixed_tags or guards or nullary or views or full or writable or mutable or constant_tags or result_tags or reads or any(
            "sharedCell" in d and "name" in d for d in imports) else "false"
        reps = ",".join(f"({int(j)},{int(k)})" for j, k in json.loads(row["representations"]))
        # Imported rows already contain the projection. Compare the site
        # assumptions exported with those rows with the independent scan,
        # including when the recorded table is empty.
        lenders = "lenders" in row["detail"].split()
        owners = "owners" in row["detail"].split()
        if owners and not mutable:
            raise ValueError("An exclusive owner requires a full result share")
        result = ("c.withObligations candidate.effects" if rows else
                  "c.withLenders" if lenders else
                  "c.conditional" if effects else "ConditionalCaller.mk c #[]")
        if rattle_path is not None:
            support = 3 if views or full else 2 if returned == "true" else int(bool(cells or exclusive))
            if mutable or full:
                support += 6 if owners else 2
            if row_batch and (region_inputs or region_results or protected or references):
                support = 16 + support if returned == "true" else 6
            if nullary:
                support += 32
            if guards:
                support += 64
            if result_tags:
                support += 128
            if constant_tags:
                support += 256
            if reads:
                support += 512
            if scalars:
                support += 1024
            if aliases:
                support += 2048
            loan_mode = 3 if partitioned else 2 if graph else int(paths)
            if bindings:
                loan_mode += 64
            if covered:
                loan_mode += 128
            if enclosure:
                loan_mode += 256
            if discards:
                loan_mode += 4
            if stores:
                loan_mode += 8
            if lenders:
                loan_mode += 16
            if omitted:
                loan_mode += 32
                tests["recordedOmissions"] = f"candidate.omitted = {exclusions}"
            args = f"{ref} {int(split == 'true')} {support} {loan_mode} {flags}"
            if guided:
                guide_import = "rattle_guided_base%" if check_rows else "rattle_guided_rows%"
                artifact = (f"def bundle := {guide_import} {args}\ndef candidate := bundle.1\n"
                            "def sourceRows := bundle.2.1\ndef guide := bundle.2.2")
            elif rows:
                artifact = (f"def bundle := rattle_rows% {args}\ndef candidate := bundle.1\n"
                            "def sourceRows := bundle.2")
            else:
                artifact = f"def candidate := rattle_candidate% {args}"
            document = ""
            item = "  let item := candidate.item"
            caller = f"candidate.caller {i}"
        else:
            caller = f"(doc.caller {i}).toOption"
        prepare = f"""  let c ← {caller}
  let mir ← c.root.crate[0]?
  return ({result},item,mir)"""
        data = "ConditionalCaller × OpenItem × Rust.MIR.Function"
        defs = {
            "conditioned": "row.1",
            "caller": "Scan.withDiscards conditioned.caller" if discards else "conditioned.caller",
            "root": "caller.root", "image": "caller.image", "target": "caller.target",
            "requirements": "caller.imports", "constantRequirements": "caller.constants",
            "threadRequirements": "caller.threads", "tableRequirements": "caller.tables",
            "releaseRequirements": "caller.releases",
            "dropRequirements": "caller.drops", "representations": "caller.representations",
        }
        if bindings:
            bound_caller = "Scan.withAddresses conditioned.caller"
            if covered:
                bound_caller = f"Scan.withResultAddresses ({bound_caller})"
            tests["recordedResultAddresses"] = f"root.info.resultAddresses = [{','.join(covered)}]"
            defs["caller"] = f"Scan.withDiscards ({bound_caller})" if discards else bound_caller
            tests["recordedAddresses"] = f"root.info.addressBindings = {address_table(bindings)}"
            tests["recordedRanges"] = f"root.info.addressRanges = {ranges}"
            tests["recordedBorrowedInputs"] = f"Scan.borrowedInputs root = {borrowed_inputs}"
        if aliases:
            providers = "candidate.providers" if rattle_path is not None else "doc"
            defs["caller"] = f"Scan.withResultAliases {providers} row.2.1 ({defs['caller']})"
            tests["recordedResultAliases"] = f"caller.resultAliases = {aliases}"
        if scalars:
            defs["caller"] = f"Scan.withScalarResults ({defs['caller']})"
            tests["recordedScalarResults"] = f"caller.scalarResults = [{','.join(scalars)}]"
        if guards:
            defs["caller"] = f"Scan.withNormalGuards ({defs['caller']})"
            tests["recordedNormalGuards"] = f"caller.guards = {guards}"
        if nullary:
            providers = "candidate.providers" if rattle_path is not None else "doc"
            defs["caller"] = f"Scan.withConstructors {providers} row.2.1 ({defs['caller']})"
            tests["recordedConstructors"] = f"caller.nullary = {nullary}"
        if returned == "true":
            profile = f"{str(bool(views or full)).lower()} {str(bool(mutable or full)).lower()}"
            defs["caller"] = f"Scan.resultProfile ({defs['caller']}) {profile} {str(owners).lower()}"
        if result_tags:
            defs["caller"] = f"Scan.withResultCases ({defs['caller']})"
            tests["recordedResultTags"] = f"caller.resultTags = {result_tags}"
            tests["recordedArgumentTags"] = f"caller.argumentTags = {argument_tags}"
        if constant_tags:
            defs["caller"] = f"Scan.withConstantCases row.2.1 ({defs['caller']})"
            tests["recordedConstantTags"] = f"caller.constantTags = {constant_tags}"
        if reads:
            defs["caller"] = f"Scan.withResultReads ({defs['caller']})"
            tests["recordedResultReads"] = f"caller.resultReads = [{','.join(reads)}]"
        if stores:
            declared = store_table(stores)
            evidence = "candidate.stores.bounds" if rattle_path is not None else declared
            kept = "candidate.stores.lasting" if rattle_path is not None else str(lasting)
            defs["caller"] = f"Scan.withStoreBounds ({defs['caller']}) {evidence} {kept}"
            tests["recordedStoreBounds"] = f"root.info.regions.stores = {declared}"
            tests["recordedLastingLoans"] = f"root.info.regions.lasting = {lasting}"
        if enclosure:
            evidence = "candidate.stores.enclosure" if rattle_path is not None else enclosure
            defs["caller"] = f"Scan.withEnclosure ({defs['caller']}) {evidence}"
            tests["recordedEnclosure"] = f"root.info.regions.enclosure = {enclosure}"
        if effects or rows or lenders:
            defs["effectRequirements"] = "conditioned.effects"
            tests["recordedEffects"] = f"effectRequirements = {effect_table(effects)}"
        if discards:
            tests["recordedDiscards"] = f"Scan.discardBlocks conditioned.caller = {discards}"
            defs["unreadReleaseRequirements"] = "Scan.releasedFields conditioned.caller"
            sites = ",".join(f"({block},{entry})" for block, entry in unread)
            tests["recordedUnreadReleases"] = f"unreadReleaseRequirements = [{sites}]"
            defs["headerReleaseRequirements"] = "Scan.headerReleases conditioned.caller"
            sites = ",".join(f"({block},{entry})" for block, entry in header_releases)
            tests["recordedHeaderReleases"] = f"headerReleaseRequirements = [{sites}]"
        sites = ",".join(f"({int(d['assemblyBlock'])},{int(d['entry'])})"
                         for d in imports if "assemblyBlock" in d)
        tests["recordedAssembly"] = f"caller.assemblySites = [{sites}]"
        allocator_drops = ",".join(
            f"({int(d['entry'])},{int(d['allocatorDrop'])},{int(d['ownerType'])},{int(d['allocatorType'])})"
            for d in imports if "allocatorDrop" in d)
        tests["recordedAllocatorDrops"] = f"caller.allocatorDrops = [{allocator_drops}]"
        requests = "[.expose]" if primitives else "[]"
        tests["recordedPrimitives"] = f"Footprints.requiredPrimitives target.body = {requests}"
        tests["recordedThreads"] = f"threadRequirements.map Prod.fst = {thread_witnesses(imports)}"
        tests["recordedReleases"] = f"releaseRequirements.map Prod.fst = {release_witnesses(imports)}"
        tests["recordedRepresentations"] = f"representations = [{reps}]"
        empty = (json.loads(row["detail"].split("emptyReferents=")[1].split()[0])
                 if "emptyReferents=" in row["detail"] else [])
        if any(not isinstance(p, list) or len(p) != 2 or
               any(type(n) is not int or n < 0 for n in p) for p in empty):
            raise ValueError("Expected argument and referent type indices")
        tests["recordedEmptyReferents"] = (
            f"caller.emptyReferents.map (fun p => (p.1,p.2.1)) = {[tuple(p) for p in empty]}")
        fields = owner_fields(row["detail"])
        tests["recordedOwnerFields"] = (
            f"Scan.ownerFields src target.parameters.length = [{','.join(fields)}]")
        tests["recordedDrops"] = f"dropRequirements = {drop_witnesses(imports)}"
        tests["recordedTables"] = f"tableRequirements = {table_witnesses(imports)}"
        if callbacks:
            sites = ("Scan.Callbacks.cellSites caller" if row["detail"].startswith("uniform ") else
                     "Scan.Callbacks.argumentSites caller" if row["detail"].startswith("structured ") else
                     "(Scan.Callbacks.propose caller src).bind Scan.Callbacks.Plan.locations")
            tests["recordedCallbacks"] = f"{sites} = some [{','.join(callbacks)}]"
        if headers:
            tests["recordedHeaders"] = (
                f"(Scan.headerPlan caller src).map Scan.HeaderPlan.locations = some [{','.join(headers)}]")
        if region_inputs or region_results or protected or references:
            defs["regionRequirements"] = ("Scan.symbolicRequirements caller"
                                          if row["detail"].startswith("structured ") else
                                          "Scan.callerRegions caller")
            tests["recordedReferenceSlots"] = (
                f"regionRequirements.references = [{','.join(references)}]")
            reference_paths = [f"({d['referenceSlot']},{result_path(d)})" for d in imports
                               if "referenceSlot" in d and "resultPath" in d]
            tests["recordedReferencePaths"] = (
                f"regionRequirements.referencePaths = [{','.join(reference_paths)}]")
            tests["recordedReadChains"] = (
                f"regionRequirements.chains = [{','.join(read_chains)}]")
            tests["recordedTargetPermissions"] = (
                f"regionRequirements.owners = [{','.join(named_targets)}]")
            tests["recordedParentCells"] = (
                f"regionRequirements.parents = [{','.join(parent_cells)}]")
            region_paths = [f"({d['regionResult']},{result_path(d)})" for d in imports
                            if "regionResult" in d and "resultPath" in d]
            tests["recordedRegionPaths"] = (
                f"regionRequirements.resultPaths = [{','.join(region_paths)}]")
            tests["recordedRegionCounts"] = (
                f"regionRequirements.fixedCounts = [{','.join(fixed_counts)}]")
            tests["recordedRegionCells"] = (
                f"regionRequirements.locations = [{','.join(protected)}]")
            for field, table in (("inputs", region_inputs), ("results", region_results)):
                tests[f"recordedRegion{field.title()}"] = (
                    f"regionRequirements.{field}.map (fun e => (e.1,e.2.2)) = [{','.join(table)}]")
        inputs = input_words(row["detail"])
        word_limits = input_words(row["detail"], "inputLimits=")
        nonzero = pointer_cells(row["detail"], "nonzeroCells=")
        if inputs or word_limits or nonzero:
            if (callbacks or headers or region_inputs or region_results or protected or references or
                    words or exact or published or returned == "true" or row["stage"] == "generic"):
                raise ValueError("Incompatible argument and provider profiles")
            tests["recordedInputWords"] = f"Scan.inputWords mir = {inputs}"
            tests["recordedInputLimits"] = f"Scan.inputLimits mir = {word_limits}"
            tests["recordedNonzeroCells"] = (
                f"(Scan.argumentPlan caller mir src).map Scan.nonzeroCells = some [{','.join(nonzero)}]")
        if words:
            tests["recordedWords"] = f"Scan.wordValues item caller = {words}"
        if exact:
            tests["recordedBytes"] = f"Scan.byteValues item caller = {exact}"
        if returned == "true":
            tests["recordedStorage"] = f"Scan.writableCells caller = {writable}"
            tests["recordedNonzeroStorage"] = f"Scan.nonzeroStorage caller = {nonzero_storage}"
            tests["recordedStorageExtent"] = f"Scan.boundedStorage caller = {bounded_storage}"
            tests["recordedMutableResults"] = f"Scan.exclusiveResultCells caller = {mutable}"
            tests["recordedViews"] = f"Scan.viewCells caller = {views}"
            tests["recordedExclusiveFields"] = f"Scan.viewCells caller true = {full}"
        if cells or exclusive or returned == "true" or published or protected or fixed_counts or byte_sites:
            tests["recordedExclusive"] = f"Scan.exclusiveCells caller = {exclusive}"
            shared = "regionRequirements.shared" if protected or fixed_counts else "Scan.sharedCells"
            recorded = f"{shared} caller {returned}"
            if byte_sites:
                recorded = f"({recorded}).filter (·.1 != {provider})"
            tests["recordedCells"] = f"{recorded} = {cells}"
    else:
        image = ("""  let image := artifact
  let target ← Rust.Tools.Import.entry image""" if artifact else
                 """  let image ← (Rust.translate r.crate).toOption
  let target ← r.lower.toOption""")
        prepare = f"""  let r ← (doc.linkRoot {i} {{symbolic := true}}).toOption
  let mir ← r.crate[0]?
{image}
  return ((r,image,target),item,mir)"""
        data = "(LinkedRoot × Rattle.MIR × Rattle.Language.Function) × OpenItem × Rust.MIR.Function"
        defs = {"root": "row.1.1", "image": "row.1.2.1", "target": "row.1.2.2"}
    defs.update(item="row.2.1", mir="row.2.2", mode="linkedModes root item mir")
    if partitioned:
        if artifact:
            artifact += "\ndef copies := candidate.copies"
        else:
            limits = f" (omitted := {exclusions})" if omitted else ""
            defs.update(proposal=f"(Scan.proposeCopies root mode target {flags}{limits}).getD ([],[])",
                        schedule="proposal.1", copies="proposal.2")
    if rows:
        defs["metadata"] = f"({projection} root mode (fun _ => False){refinement}).metadata"
        src = f"SourceRows.bind sourceRows metadata mode {out} target"
    witness = ""
    independent = row["detail"].startswith("independent ")
    if row["detail"].startswith("no-instantiation "):
        if not callers or conflict is None or row["stage"] == "generic":
            raise ValueError("An empty instantiation domain needs explicit caller evidence")
        tests["typeCheck"] = "Linked.qualifiedCheck image target src = true"
        typing = "Linked.Typed image target src := Linked.qualified_sound typeCheck"
    elif independent:
        backed = "true" if cells or exclusive or returned == "true" else "false"
        tests["typeCheck"] = (f"Scan.checkArguments {backed} caller mir src "
                              f"(Scan.flagHints root {flags}) {returned}")
        typing = """Linked.Uniform image target src :=
  Scan.checkArguments_sound (c := caller) (m := mir) typeCheck"""
    elif row["detail"].startswith("published "):
        rules = f"(Scan.publishedRules caller {returned})"
        tests["typeCheck"] = ("(Symbolic.checkResultsAt image src target (Scan.callerTypes caller) "
                              "mir.body.basicBlocks.size (Scan.callerMethods caller) "
                              f"(Scan.flagHints root {flags}) (Scan.callerActuals caller) {rules}).isSome = true")
        typing = f"""Symbolic.UniformResults image src target (Scan.callerTypes caller) (Scan.callerMethods caller)
    {rules} :=
  Symbolic.results_sound (count := mir.body.basicBlocks.size) (actuals := Scan.callerActuals caller) typeCheck"""
    elif callers and callbacks and row["detail"].startswith("uniform "):
        tests["typeCheck"] = f"Scan.Callbacks.checkCells caller mir src (Scan.flagHints root {flags}) = true"
        typing = """Scan.Callbacks.UniformCells caller src :=
  Scan.Callbacks.cells_sound (c := caller) (m := mir) typeCheck"""
    elif callers and callbacks and row["detail"].startswith("structured "):
        tests["typeCheck"] = f"Scan.Callbacks.checkArguments caller mir src (Scan.flagHints root {flags}) = true"
        typing = """Scan.Callbacks.UniformArguments caller mir src :=
  Scan.Callbacks.arguments_sound (c := caller) (m := mir) typeCheck"""
    elif row["detail"].startswith("structured "):
        rules = "(Scan.slotRules caller)" if targets else f"(Scan.publishedRules caller {returned})"
        extra = f" [] (some {rules})" if published else ""
        assumptions = f" [] {rules}" if published else ""
        replacements = pointer_cells(row["detail"], "inputReplacements=")
        check = ("(Symbolic.checkFieldsAt image src target (Scan.callerTypes caller) "
                 "mir.body.basicBlocks.size (Scan.callerMethods caller) "
                 f"(Scan.flagHints root {flags}) (Scan.callerActuals caller) "
                 f"(Scan.parameterLimits mir){extra} (names := Scan.parameterPayload mir) "
                 "(regions := Scan.symbolicRegions caller))")
        tests["typeCheck"] = f"{check}.isSome = true"
        tests["recordedReplacements"] = (
            f"({check}.map (fun result => result.1.replacements.map fun (i,off) => "
            f"(result.1.slot i,off))) = some [{','.join(replacements)}]")
        typing = f"""Symbolic.UniformFields image src target (Scan.callerTypes caller) (Scan.callerMethods caller)
    (Scan.parameterLimits mir){assumptions} (names := Scan.parameterPayload mir) (regions := Scan.symbolicRegions caller) :=
  Symbolic.fields_sound (count := mir.body.basicBlocks.size) (actuals := Scan.callerActuals caller) typeCheck"""
    elif row["detail"].startswith("parametric "):
        tests["typeCheck"] = ("Symbolic.checkCalls image src target (Scan.callerTypes caller) "
                              f"mir.body.basicBlocks.size (Scan.callerMethods caller){hints} = true")
        tests["hasInstance"] = "Symbolic.witnessWith image target (Scan.callerActuals caller) = true"
        typing = """Symbolic.UniformCalls image src target (Scan.callerTypes caller) (Scan.callerMethods caller) :=
  Symbolic.calls_sound (count := mir.body.basicBlocks.size) typeCheck"""
        witness = "Symbolic.witnessWith_sound (actuals := Scan.callerActuals caller) hasInstance"
    elif row["detail"].startswith("symbolic "):
        tests["typeCheck"] = "Symbolic.check image src target = true"
        tests["hasInstance"] = "Symbolic.witness image target = true"
        typing = "Symbolic.Uniform image src target := Symbolic.sound typeCheck"
        witness = "Symbolic.witness_sound hasInstance"
    elif row["stage"] == "generic":
        tests["typeCheck"] = "uniformCheck src target = true"
        typing = "UniformTyping src target := uniform_sound typeCheck"
    elif callers and callbacks:
        tests["typeCheck"] = f"Scan.Callbacks.check caller mir src{hints} = true"
        typing = """Linked.Typed image target src :=
  Scan.Callbacks.sound (c := caller) (m := mir) typeCheck"""
    elif callers and headers:
        tests["typeCheck"] = f"Scan.headerCheck caller mir src{hints} = true"
        typing = """Linked.Typed image target src :=
  Scan.headerCheck_sound (c := caller) (m := mir) typeCheck"""
    elif callers and (element_cases or stable_cases):
        stable = str(bool(stable_cases)).lower()
        stages = f"Scan.variantTests caller mir src{hints} (returned := {returned}) (stable := {stable})"
        tests["recordedVariantCases"] = f"({stages}).length = {element_cases + stable_cases + 2}"
        tests["typeCheck"] = f"({stages}).all id = true"
        typing = """Linked.Typed image target src :=
  Scan.variantTests_sound (c := caller) (m := mir) typeCheck"""
    elif callers and (region_inputs or region_results or protected or references) and not row_batch:
        tests["typeCheck"] = f"Scan.regionCheck caller mir src{hints} (returned := {returned}) = true"
        typing = """Linked.Typed image target src :=
  Scan.regionCheck_sound (c := caller) (m := mir) typeCheck"""
    elif callers and (inputs or word_limits or nonzero):
        tests["typeCheck"] = f"Scan.argumentCheck caller mir src{hints} = true"
        typing = """Linked.Typed image target src :=
  Scan.argumentCheck_sound (c := caller) (m := mir) typeCheck"""
    elif callers and byte_sites:
        tests["typeCheck"] = f"Scan.ByteProvider.check item caller mir src {byte_site}{hints} = true"
        typing = f"""Linked.Typed image target src :=
  Scan.ByteProvider.sound (item := item) (c := caller) (m := mir) (site := {byte_site}) typeCheck"""
    elif callers and words:
        tests["typeCheck"] = f"Scan.wordCheck item caller mir src{hints} = true"
        typing = """Linked.Typed image target src :=
  Scan.wordCheck_sound (item := item) (c := caller) (m := mir) typeCheck"""
    elif callers and exact:
        tests["typeCheck"] = f"Scan.scalarCheck item caller mir src{hints} = true"
        typing = """Linked.Typed image target src :=
  Scan.scalarCheck_sound (item := item) (c := caller) (m := mir) typeCheck"""
    elif callers:
        backed = "true" if cells or exclusive or returned == "true" else "false"
        if artifact:
            artifact += "\ndef strategy := candidate.strategy"
            regions = str(bool(region_inputs or region_results or protected or references)).lower()
            if defs.get("regionRequirements") == "Scan.callerRegions caller":
                defs["regionRequirements"] = "strategy.regionRequirements caller"
            tests["recordedRegionProfile"] = f"strategy.regions = {regions}"
            tests["typeCheck"] = (f"Scan.Replay.check strategy {backed} {returned} caller mir src "
                                  f"(Scan.flagHints root {flags}) = true")
            typing = "Linked.Typed image target src := Scan.Replay.sound (c := caller) (m := mir) typeCheck"
        else:
            tests["typeCheck"] = f"Scan.callerCheckWith {backed} caller mir src{hints} (returned := {returned}) = true"
            typing = f"""Linked.Typed image target src :=
  Scan.callerCheckWith_sound (backed := {backed}) (c := caller) (m := mir) typeCheck"""
        header_check = "inputHeaders strategy" if artifact else "callerHeaders"
        tests["recordedInputHeaders"] = (
            f"Scan.Replay.{header_check} {backed} {returned} caller mir src "
            f"(Scan.flagHints root {flags}) = some {input_headers(row['detail'])}")
        if "inputCaptures=" in row["detail"] or "inputGuards=" in row["detail"]:
            strategy = "strategy" if artifact else ".components"
            tests["recordedInputCaptures"] = (
                f"Scan.Replay.inputCaptures {strategy} {backed} {returned} caller mir src "
                f"(Scan.flagHints root {flags}) = some {input_captures(row['detail'])}")
        if flags:
            strategy = "strategy" if artifact else ".components"
            tests["recordedInputExclusions"] = (
                f"Scan.Replay.inputExclusions {strategy} {backed} {returned} caller mir src "
                f"(Scan.flagHints root {flags}) = some {input_exclusions(row['detail'])}")
    else:
        tests["typeCheck"] = "Scan.typing image mir src target = true"
        typing = "Linked.Typed image target src := Scan.typing_sound (m := mir) typeCheck"
    if row["stage"] == "generic":
        casts = input_table(row["detail"], "plainCasts=")
        if any(not isinstance(p, list) or len(p) != 2 or
               any(type(x) is not int or x < 0 for x in p) for p in casts):
            raise ValueError("Expected source and destination type parameter slots")
        pairs = ",".join(f"({a},{b})" for a, b in casts)
        tests["recordedCasts"] = f"Symbolic.plainCasts target = [{pairs}]"
    if "inputReplacements=" in row["detail"] and "recordedReplacements" not in tests:
        raise ValueError("Input replacements require structured field replay")
    if "inputHeaders=" in row["detail"] and "recordedInputHeaders" not in tests:
        raise ValueError("Input headers require structured field replay")
    if "inputCaptures=" in row["detail"] and "recordedInputCaptures" not in tests:
        raise ValueError("Guarded captures require structured field replay")
    if "inputExclusions=" in row["detail"] and "recordedInputExclusions" not in tests:
        raise ValueError("Entry exclusions require a caller proof with field flags")
    if witness:
        typing += f"""
theorem instantiated : Nonempty (Symbolic.DirectInstance image.program.declarations target) :=
  {witness}"""
    if paths:
        if callers and artifact:
            artifact += "\ndef schedule := candidate.schedule"
            plan = " (plan := some schedule)"
        elif partitioned:
            plan = " (plan := some schedule)"
        else:
            plan = ""
        if graph:
            plan += " (graph := true)"
        if rows:
            tests["loanCheck"] = (f"SourceRows.bounds sourceRows metadata mode target {out} "
                                  f"schedule {json.dumps(graph)} = some {bounds}")
        else:
            tests["loanCheck"] = (f"Scan.pathBounds {split} root mode target mir.body.basicBlocks.size "
                                  f"{out}{refinement}{plan} = some {bounds}")
    elif conditional:
        tests["loanCheck"] = "Scan.ResultBounds.check root mode target = true"
        tests["needed"] = ("(Scan.ResultBounds.required (Scan.ResultBounds.project root mode "
                           f"(fun _ => False))).eraseDups = {bounds}")
    else:
        tests["loanCheck"] = "Scan.checkBorrow root mode target mir.body.basicBlocks.size = true"

    # Project from one proof so the kernel can share the reductions of the
    # linked image, source graph and types across all premises for this body.
    external = {"requirements", "constantRequirements"}
    if "image" not in tests["typeCheck"]:
        external.add("image")
    context = "\n".join(f"def {k} := {v.replace('row.', 'verified.val.')}" for k, v in defs.items())
    input_def = f"do\n{item}\n{prepare}"
    batch_input, projected = "input", "projected"
    effect_check = cached_projection = ""
    check_proof = "by decide +kernel"
    if check_rows:
        # Check the reconstructed source once. Rewriting back to the raw
        # item keeps the public input independent of all batch caches.
        batch_input, projected = "cachedInput", "cachedProjected"
        effect_check = f"""theorem prepared : Rust.Tools.Import.originalSource candidate.item = candidate.preparedSource := by
  apply Rust.Tools.Import.Candidate.source_eq
  repeat' apply And.intro
  all_goals rattle_refl
theorem accessBodyChecked : candidate.accessResult = candidate.normalized :=
  by rattle_refl
def familyPending := candidate.familyTasks
rattle_batches familiesComplete := familyPending [{row_batch}, candidate.familyCount]
theorem normalized : candidate.reconstruct = candidate.normalized :=
  Rust.Tools.Import.Candidate.reconstruct_eq accessBodyChecked familiesComplete
theorem rebuilt : candidate.preparedCaller {i} = candidate.caller {i} :=
  Rust.Tools.Import.Candidate.prepared_eq prepared normalized {i}
"""
        if effects or lenders:
            # Compare every site, then restore the original resolver.
            use_lenders = str(lenders).lower()
            selector = f"{i} {use_lenders}"
            input_def = f"candidate.siteInput {selector} false"
            effect_check += f"""def cachedInput := candidate.onCaller (candidate.preparedCaller {i}) {use_lenders} true
theorem routesChecked : Rust.Tools.Import.callerRoutes (candidate.preparedCaller {i}) = candidate.normalized :=
  Rust.Tools.Import.Candidate.callerRoutes_eq normalized (by rattle_refl)
def effectPending := candidate.effectTasksFrom (candidate.preparedCaller {i}) {use_lenders} candidate.normalized
rattle_batches effectsComplete := effectPending [{row_batch}, candidate.rows.length + 1]
theorem recomputed : candidate.checkEffects {selector} = true := by
  apply Rust.Tools.Import.Candidate.checkEffects_of_rows
  unfold Rust.Tools.Import.Candidate.effectChecks Rust.Tools.Import.Candidate.effectTasks
  rw [← rebuilt, routesChecked]
  exact effectsComplete
theorem restored : cachedInput = input := by
  rw [cachedInput, rebuilt]
  exact Rust.Tools.Import.Candidate.siteInput_eq recomputed
"""
        else:
            cached = input_def.replace("candidate.caller ", "candidate.preparedCaller ")
            effect_check += f"""def cachedInput : Option ({data}) := {cached}
theorem restored : cachedInput = input := by
  unfold cachedInput input
  rw [rebuilt]
"""
        check_proof = "by\n  rewrite [← restored]\n  decide +kernel"
        cached_projection = ("theorem cachedProjected : cachedInput = some verified.val :=\n"
                             "  restored.trans projected\n")
    batched = ""
    # Uniform and row-wise proofs can share the same checked projection.
    # Restore the original source on the outside of either derivation.
    task_src, restore_source = src, ""
    if check_rows:
        cache = f"(SourceRows.cache {checked_source} sourceRows)"
        partition = "copies" if partitioned else "[]"
        cache = f"(Scan.refineRows root {flags} {partition} {cache})"
        task_src = f"{cache}.bind (some target)"
        restore_source = "  unfold src Scan.source\n  rw [← SourceRows.cache_eq projectionCheck]\n"

    # Distinct input fields can require distinct layouts. This is a
    # scheduling estimate only. Replay reconstructs the entire family
    # and proves that no tasks remain after the last batch.
    callback_fields = len({(d["callbackInput"], tuple(d["path"]), tuple(d["callbackField"]))
                           for d in imports if "callbackField" in d}) if callers else 0

    def batches(key, prefix, stages):
        # Use separate declarations so the kernel can release the reduction
        # cache after each group. Exhaustion is checked even for a bad count.
        count = {"projection": "sourceRows.length", "typing": "strategy.taskCount",
                 "graph": "(guide.length + 1)", "elements": str(element_cases + stable_cases + 2),
                 "callbacks": f"Nat.add (Nat.mul sourceRows.length {callback_fields}) {2 * callback_fields + 1}",
                 "calls": "(Symbolic.taskCount candidate.callPlan)",
                 "results": "(Symbolic.taskCount (candidate.resultPlan.map Prod.snd))"}[prefix]
        # Each family member checks the complete body in its own frame.
        width = 1 if prefix == "elements" else row_batch
        task_inputs = ("conditioned", "caller", "root", "target", "item", "mir", "mode", "metadata")
        if prefix == "projection":
            task_inputs = tuple(k for k in task_inputs if k != "target")
        task_defs = "\n".join(f"  let {k} := {v}" for k, v in defs.items() if k in task_inputs)
        stage_goal = stages.replace("src", "(src requiredBounds)") if conditional else stages
        # In direct replay the table is only a reduction cache. Check the
        # proposed rows once and rewrite the result back to the original
        # projection, with the caller's own bounds, arm map and metadata.
        prepare_rows = ""
        transport = ""
        # A strengthened input contract changes the projected type of
        # the receiver. Recompute its rows directly from the final root.
        if prefix == "projection" and not (callers and borrowed_inputs):
            # Compare the body and families against this caller's final
            # input. All row checks still use the resolver and move policy
            # installed on the caller, including conditional effects.
            root_defs = "\n".join(f"  let {k} := {v}" for k, v in defs.items()
                                  if k in ("conditioned", "caller", "root"))
            prepare_rows = f"""
def rowData : SourceRows.Inputs := (candidate.normalized.map Prod.fst, candidate.normalized)
def rowInputs (row : {data}) :=
{root_defs}
  Rust.Tools.Import.eventRequest root
theorem rowMatch : SourceRows.inputs root = rowData := by
  have h : {batch_input}.map rowInputs =
      some (candidate.normalized.map Prod.fst, candidate.request) := by rattle_refl
  rw [{projected}] at h
  exact Rust.Tools.Import.Candidate.rowInputs_eq normalized (Option.some.inj h)
"""
            replay = f"(SourceRows.replayBase {split} root mode {out} {edges} rowData)"
            stages = f"SourceRows.checks {replay} sourceRows"
            transport = "  rw [← SourceRows.replayBase_eq, rowMatch]\n"
        if prefix != "projection":
            transport = restore_source
            task_defs += f"\n  let src := {task_src}"
        if prefix == "graph" and indexed_graph:
            target_source = "(src requiredBounds)" if conditional else "src"
            outlives = "fun _ h => h" if conditional else "fun _ h => nomatch h"
            return f"""
noncomputable def visits := rattle_index% guide.steps, schedule
def graphTasks (row : {data}) :=
{task_defs}
  FlowCheck.Replay.Indexed.Context.mk src target mode schedule {bounds} (guide.placeIndex schedule)
noncomputable def graphInput := {batch_input}.map graphTasks
noncomputable def permissionTasks := FlowCheck.Replay.Indexed.approvals graphInput visits
rattle_batches permissionsOK := permissionTasks [1, visits.grants.length]
theorem initialOK : FlowCheck.Replay.Indexed.starts visits := by decide +kernel
rattle_visits graphComplete := graphInput visits [{width}]
theorem {key} : BorrowSafe {target_source} target := by
  have ok := graphComplete
  have valid := permissionsOK
  unfold permissionTasks at valid
  unfold graphInput at ok valid
  rw [{projected}] at ok valid
{transport}  exact FlowCheck.Replay.Indexed.sound (c := graphTasks verified.val) (w := visits)
    rfl ({outlives}) valid initialOK ok
"""
        return prepare_rows + f"""
def {prefix}Tasks (row : {data}) :=
{task_defs}
  {stages}
def {prefix}Pending := ({batch_input}.map {prefix}Tasks).getD [false]
rattle_batches {prefix}Complete := {prefix}Pending [{width}, {count}]
theorem {key} : ({stage_goal}).all id = true := by
  have ok := {prefix}Complete
  unfold {prefix}Pending at ok
  rw [{projected}] at ok
{transport}  exact ok
"""

    if independent:
        # Quantify over the actual arguments outside the Boolean conjunction.
        # The importer supplies the same target and access rows to both proofs.
        check = tests.pop("typeCheck")
        task_inputs = ("conditioned", "caller", "root", "target", "item", "mir", "mode", "metadata")
        task_defs = "\n".join(f"  let {k} := {v}" for k, v in defs.items() if k in task_inputs)
        goal = check.replace("src", "(src requiredBounds)") if conditional else check
        batched = f"""
def checkAt (row : {data}) (g : Nat → Rattle.Language.Concrete) :=
{task_defs}
  let src := {task_src}
  {check} g
theorem allArguments : ∀ g, ({batch_input}.any fun row => checkAt row g) = true := by rattle_uniform
theorem typeCheck : ∀ g, {goal} g = true := by
  have ok := allArguments
  rw [{projected}] at ok
{restore_source}  exact ok
"""
    if row_batch and not independent and tests["typeCheck"].startswith("Scan.Replay.check "):
        stages = tests.pop("typeCheck").removesuffix(" = true").replace(
            "Scan.Replay.check ", "Scan.Replay.tests ")
        typing = typing.replace("Scan.Replay.sound", "Scan.Replay.tests_sound")
        batched = batches("typeCheck", "typing", stages)
    if (guided and callback_fields > 1 and
            tests.get("typeCheck", "").startswith("Scan.Callbacks.check ")):
        del tests["typeCheck"]
        stages = f"Scan.Callbacks.familyTests caller mir src{hints}"
        typing = typing.replace("Scan.Callbacks.sound", "Scan.Callbacks.familyTests_sound")
        batched = batches("typeCheck", "callbacks", stages)
    if row_batch and (element_cases or stable_cases):
        del tests["typeCheck"]
        batched = batches("typeCheck", "elements", stages)
    if guided and row["detail"].startswith("published "):
        del tests["typeCheck"]
        external.add("image")
        stages = ("Symbolic.resultTests candidate.resultPlan caller.image src target "
                  "(Scan.callerTypes caller) mir.body.basicBlocks.size "
                  f"(Scan.callerMethods caller) (Scan.flagHints root {flags}) "
                  f"(Scan.callerActuals caller) {rules}")
        typing = typing.replace("Symbolic.results_sound", "Symbolic.resultTests_sound")
        batched = batches("typeCheck", "results", stages)
    if guided and row["detail"].startswith("parametric "):
        # The supplied table proposes register invariants. Each row is
        # proved for every substitution, including every incoming edge.
        del tests["typeCheck"]
        stages = ("Symbolic.callTests candidate.callPlan caller.image src target "
                  "(Scan.callerTypes caller) mir.body.basicBlocks.size "
                  f"(Scan.callerMethods caller) (Scan.flagHints root {flags})")
        typing = typing.replace("Symbolic.calls_sound", "Symbolic.callTests_sound")
        batched = batches("typeCheck", "calls", stages)
    if check_rows:
        batched = batches("projectionCheck", "projection",
                          f"SourceRows.checks {checked_source} sourceRows") + batched
    if guided:
        del tests["loanCheck"]
        batched += batches("loanCheck", "graph",
                           f"FlowCheck.Replay.tests src target mode schedule {bounds} guide")
    # Batching can move the judgment checks out of the conjunction.
    # Keep the source when an interface declaration still references it.
    local_src = f"  let src := {src}\n" if any("src" in prop for prop in tests.values()) else ""
    if guided and not local_src:
        # Recorded store bounds and region obligations still inspect
        # the caller's root and target after the proof tasks move out.
        external.update(("item", "mir", "mode", "metadata"))
        if not (stores or enclosure):
            external.add("root")
        if not (region_inputs or region_results or protected or references or "hasInstance" in tests):
            external.add("target")
    local = "\n".join(f"  let {k} := {v}" for k, v in defs.items() if k not in external)
    goals = " ∧\n  ".join(tests.values())
    if conditional:
        context += f"\ndef src (out : Borrow.Flow.OutlivesResult) := {src.replace('requiredBounds', 'out')}"
        typing = typing.replace("src", "(src requiredBounds)")
    else:
        context += f"\ndef src := {src}"
    facts = []
    for j, (key, prop) in enumerate(tests.items()):
        field = ".2" * j + (".1" if j + 1 < len(tests) else "")
        if conditional:
            prop = prop.replace("src", "(src requiredBounds)")
        facts.append(f"theorem {key} : {prop} := premises{field}")
    if not conditional:
        lemma = f"Scan.paths_sound (flags := {flags}) (split := {split}) (bounds := [])" if paths else "Scan.checkBorrow_sound"
        safety = f"""theorem safe : BorrowSafe src target :=
  {lemma} (f := target) (root := root) (mode := mode)
    (n := mir.body.basicBlocks.size) loanCheck"""
        if guided and indexed_graph:
            safety = "theorem safe : BorrowSafe src target := loanCheck"
        elif guided:
            safety = """theorem safe : BorrowSafe src target :=
  FlowCheck.Replay.sound (s := src) (p := mode) (bounds := []) rfl (fun _ h => nomatch h) loanCheck"""
        elif rows:
            safety = """theorem safe : BorrowSafe src target :=
  SourceRows.closed (f := target) (rows := sourceRows) (metaData := metadata) (p := mode) loanCheck"""
        elif paths:
            safety += " (fun _ h => nomatch h)"
    else:
        if guided and indexed_graph:
            safe = "  exact LoanPaths.widen (out := out) loanCheck bounds"
        elif guided:
            safe = f"""  exact LoanPaths.widen (out := out)
    (FlowCheck.Replay.sound (s := src requiredBounds) (p := mode) (bounds := {bounds}) rfl (fun _ h => h) loanCheck)
    bounds"""
        elif rows:
            safe = f"""  exact SourceRows.sound (f := target) (rows := sourceRows) (metaData := metadata)
    (p := mode) (needed := {bounds}) loanCheck out bounds"""
        elif paths:
            safe = f"""  exact Scan.paths_conditional (flags := {flags}) (split := {split}) (root := root) (mode := mode)
    (n := mir.body.basicBlocks.size) (bounds := {bounds}) loanCheck out bounds"""
        else:
            safe = """  apply Scan.ResultBounds.conditional root mode target loanCheck out
  intro i mem
  apply bounds i
  rw [← needed]
  exact List.mem_eraseDups.mpr mem"""
        safety = f"""theorem safe (out : Borrow.Flow.OutlivesResult) (bounds : ∀ i ∈ ({bounds} : List Nat), out i) :
    BorrowSafe (src out) target := by
{safe}
theorem pairedSafe : BorrowSafe (src requiredBounds) target :=
  safe requiredBounds (fun _ h => h)"""
    theorems = "\n".join(facts)
    if rows:
        artifact = "-- The driver supplies projected accesses and routes. Both judgments are relative to these rows.\n" + artifact
    return f"""
namespace {name}
{document}
{artifact}
{bound_def}
def input : Option ({data}) := {input_def}
{effect_check}abbrev Checks (row : {data}) :=
{local}
{local_src}  {goals}
theorem checked : input.any (fun row => decide (Checks row)) := {check_proof}
opaque verified : {{x // input = some x ∧ Checks x}} :=
  @checkedInput _ input Checks (fun row => inferInstanceAs (Decidable (Checks row))) checked
theorem projected : input = some verified.val := verified.property.1
{cached_projection}theorem premises : Checks verified.val := verified.property.2
{context}{batched}
{theorems}
theorem typed : {typing}
{safety}
end {name}
"""


def evidence_summary(rows, source_rows):
    """Count assumptions on the selected bodies, including mixed replay batches."""
    bounded = sum("outlivesResult=" in r["detail"] for r in rows)
    stores = sum(any("storeBound" in d for d in json.loads(r.get("imports", "[]"))) for r in rows)
    effects = sum(bool(json.loads(r.get("effects", "[]"))) for r in rows)
    summary = (f"Result lifetime bounds apply to {bounded} of these bodies, "
               f"store bounds to {stores} and supplementary effects to {effects}.")
    blocked = sum(r["detail"].startswith("no-instantiation ") for r in rows)
    if blocked:
        summary += (f" For {blocked} bodies, the proof uses the compiler's declaration that "
                    "no instantiation satisfies the required clauses.")
    excluded = sum("inputExclusions=" in r["detail"] for r in rows)
    if excluded:
        summary += f" Guarded input field exclusions apply to {excluded} of these bodies."
    if source_rows:
        supplied = sum("paths" in r["detail"].split() for r in rows)
        if not supplied:
            return summary + " No proof in this batch uses supplied source rows."
        summary += (f" The driver supplies source rows for {supplied} of {len(rows)} bodies. "
                    "The kernel checks both judgments relative to those rows. "
                    "Projection fidelity is trusted.")
    return summary


def positive(value):
    n = int(value)
    if n < 1:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return n


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corpus", type=Path)
    parser.add_argument("--stage", choices=["generic", "ok"])
    parser.add_argument("--callers", action="store_true",
                        help="Replay additional pairs from the explicit caller interfaces")
    parser.add_argument("--sample", action="store_true",
                        help="Replay the entire pinned risk sample with explicit caller contracts")
    parser.add_argument("--rattle", action="store_true",
                        help="Import emitted Rattle MIR directly, then check source evidence and both judgments")
    parser.add_argument("--source-rows", action="store_true",
                        help="Trust driver-supplied projections for path proofs and check both judgments against the rows")
    parser.add_argument("--row-batch", type=positive, default=0,
                        help="Batch typing and loan proofs into kernel checks")
    parser.add_argument("--indexed-graph", action="store_true",
                        help="Check flow graph visits independently, with a default batch size of six")
    parser.add_argument("--bounds", action="store_true", help="Replay conditional lifetime results")
    parser.add_argument("--jobs", type=positive, default=2, help="Concurrent Lean processes")
    parser.add_argument("--batch-size", type=positive, default=4, help="Proofs per Lean file")
    args = parser.parse_args()
    if args.indexed_graph and not args.row_batch:
        args.row_batch = 6
    if args.source_rows or args.row_batch:
        args.rattle = True
        args.callers = True
    if args.sample:
        args.callers = True
    output = ROOT / "build/corpus-proofs"
    output.mkdir(exist_ok=True)
    report = "judgments-additional.tsv" if args.callers else "judgments-all.tsv"
    captures = (ROOT / "build/judgment-evidence" if args.callers else args.corpus.resolve()) / "captures"
    if args.sample:
        from check_caller_judgments import report as read_report, sample_rows
        selected = sample_rows(read_report(ROOT / "build/judgments-callers.tsv"))
    else:
        with (ROOT / "build" / report).open() as f:
            selected = list(csv.DictReader(f, delimiter="\t"))
    rows = [r for r in selected if r["typed"] == "true"
            and ("outlivesResult=" in r["detail"] if args.bounds else args.sample or r["borrow"] == "true")
            and (not args.stage or r["stage"] == args.stage)]
    if not rows:
        raise SystemExit("No paired scan successes selected")

    prefix = ("caller_" if args.callers else "") + ("bounds_" if args.bounds else "") + (args.stage or "all")

    if args.sample:
        prefix = "sample_" + prefix
    header = HEADER
    if args.rattle:
        prefix = "rattle_" + prefix
        header = header.replace("import Rust.Tools.Import", "import Rust.Tools.RattleImport")
    if args.indexed_graph:
        header = "import Rust.Tools.IndexReplay\n" + header
        prefix = "indexed_" + prefix
    evidence = evidence_summary(rows, args.source_rows)
    if args.source_rows:
        print(evidence, flush=True)
        prefix = "rows_" + prefix
    if args.row_batch:
        prefix = f"batch{args.row_batch}_" + prefix

    def replay(start):
        path = output / f"{prefix}_{start}.lean"
        batch = rows[start:start + args.batch_size]
        docs = [] if args.callers and args.rattle else sorted({captures / r["capture"] for r in batch})
        imports = "".join(f'def doc{p.stem} := rust_open% {json.dumps(str(p))}\n' for p in docs)
        cases = (proof(r, captures / r["capture"] if args.rattle else None, args.source_rows,
                       args.row_batch, args.indexed_graph) for r in batch)
        path.write_text(header + imports + "".join(cases))
        # The interpreter builds a field list for the Rattle array shape
        # before the kernel checks the uniform element proof.
        return subprocess.run(["lake", "env", "lean", "-s262144", "-j1", "-DElab.async=false", path], cwd=ROOT).returncode

    starts = range(0, len(rows), args.batch_size)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        failures = [start for start, code in zip(starts, pool.map(replay, starts)) if code]
    if failures:
        raise SystemExit(f"Kernel replay failed for batches {failures}")
    source = "emitted Rattle images" if args.rattle else "open Rust captures"
    print(f"Kernel checked both judgments for {len(rows)} bodies from {source}. {evidence}")


if __name__ == "__main__":
    main()
