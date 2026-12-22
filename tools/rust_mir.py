# Local: Repository checks for the Rust MIR translation.
"""Read rustc's printed MIR into Lean and translate it to Rattle MIR.

The reader supplies MIR syntax and compiler metadata only. Use --source to
inspect the typed input. All translation goes through Rattle typed bodies.
"""

import argparse
import json
import re
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path

if __package__:
    from . import rust_models
else:
    import rust_models


def require(condition, message):
    if not condition:
        raise ValueError(message)


def items(text):
    """Split a list of simple MIR operands/types at top-level commas."""
    result = []
    depth = start = 0
    # Ignore delimiters inside literals, without treating '_ as a quotation.
    for token in re.finditer(r"""'(?:\\u\{[0-9a-fA-F]+\}|\\.|[^'\\])'|"(?:\\.|[^"\\])*"|.""", text):
        i, ch = token.start(), token[0]
        if len(ch) > 1:
            continue
        if ch in "([<{":
            depth += 1
        if ch in ")]>}" and not (ch == ">" and i and text[i - 1] in "-="):
            depth -= 1
        if ch == "," and depth == 0:
            result.append(text[start:i].strip())
            start = i + 1
    require(depth == 0, text)
    if text[start:].strip():
        result.append(text[start:].strip())
    return result


def array(xs):
    return "[" + ", ".join(xs) + "]"


INT = r"[iu](?:8|16|32|64|128)"
LIMIT = rf"const ({INT}|[iu]size)::(MIN|MAX)"
BINARY = {"Cmp", "Offset", "Add", "Sub", "Mul", "Div", "Rem", "Shl", "Shr", "BitAnd", "BitOr", "BitXor",
          "AddUnchecked", "SubUnchecked", "MulUnchecked", "ShlUnchecked", "ShrUnchecked",
          "Gt", "Lt", "Ge", "Le", "Eq", "Ne", "AddWithOverflow", "SubWithOverflow", "MulWithOverflow"}
CLOSURE = r"\{closure@[^}]+\}"
FRAME = r"\{async fn body of (\w+)\(\)\}"
COROUTINE = r"\{coroutine@[^}]+\}(?: \{ (.*) \})?"
TASK = "Context<'_>"
NON_NULL = f"std::ptr::NonNull<{TASK}>"
ASYNC_RECORDS = {
    "Poll": {"types": ["T"], "variants": {"Ready": ["T"], "Pending": []}},
    "Pin": {"types": ["P"], "fields": {"pointer": "P"}},
    "PinMacroHelper": {"types": ["T"], "fields": {"value": "T"}},
    "ResumeTy": {"fields": {"context": NON_NULL}},
}
RANGE = r"std::ops::Range"
LAZY_ITER = rf"(Map|Filter|FilterMap)<(.+), ({CLOSURE})>"
LAZY_METHOD = r"<(.+) as Iterator>::(map|filter|filter_map)::<(.+)>"
LAZY_KIND = {"map": "Map", "filter": "Filter", "filter_map": "FilterMap"}
ARRAY_ITER = r"std::array::IntoIter<(.+), (\d+|[a-zA-Z_]\w*)>"
SLICE_ITER = r"std::slice::Iter(Mut)?<'_, (.+)>"
ARRAY = r"\[(.+); (\d+)\]"
PARAM_ARRAY = r"\[(.+); ([a-zA-Z_]\w*)\]"
CONST_PARAM = r"const ([a-zA-Z_]\w*): usize"
RUNTIME_CHECKS = ("UbChecks", "ContractChecks", "OverflowChecks")
REF = r"&(mut )?(.+)"
RAW = r"\*(const|mut) (.+)"
SCALAR = rf"(?:bool|char|f32|f64|{INT}|usize|isize)"
DYNAMIC = r"dyn (\w+)(?:<(.+)>)?"
VIRTUAL = r"<dyn (\w+)(<.+>)? as \1>::(\w+)"
ITEM_PATH = r"\w+(?:::\w+)*"
FIELD = r"\((.+)\.(\d+): (.+)\)"
VARIANTS = {"Option": ("None", "Some"), "Result": ("Ok", "Err")}


def float_bits(ty, literal):
    """Recover rustc's bit pattern by rounding its decimal once at target precision."""
    width = int(ty[1:])
    mantissa, bias = (23, 127) if width == 32 else (52, 1023)
    sign = 1 << (width - 1)
    infinity = (2 * bias + 1) << mantissa
    special = {"INFINITY": infinity, "NEG_INFINITY": sign | infinity,
               "NAN": infinity | (1 << (mantissa - 1)), "MAX": infinity - 1,
               "MIN": sign | (infinity - 1), "MIN_POSITIVE": 1 << mantissa,
               "EPSILON": (bias - mantissa) << mantissa}
    if literal in special:
        return special[literal]
    x = abs(Fraction(literal))
    if not x:
        return sign if literal.startswith("-") else 0
    # Find the leading bit, clamp the exponent for subnormals and round
    # to nearest, ties to even. A carry goes straight into the exponent.
    e = x.numerator.bit_length() - x.denominator.bit_length()
    if x < Fraction(2) ** e:
        e -= 1
    e = max(e, 1 - bias)
    bits = ((e + bias - 1) << mantissa) + round(x * Fraction(2) ** (mantissa - e))
    require(bits < infinity, "float literal out of range")
    return bits | (sign if literal.startswith("-") else 0)


def syntax_only(text, rewrite):
    # Normalizing a type spelling inside a literal would change its bytes.
    parts = re.split(r'("(?:\\.|[^"\\\n])*")', text)
    return "".join(part if i % 2 else rewrite(part) for i, part in enumerate(parts))


def literal_bytes(literal):
    """Decode rustc's quoted Rust string or byte string, including Unicode escapes."""
    binary = literal.startswith("b")
    data = literal[2 if binary else 1:-1]
    escapes = {"0": 0, "n": 10, "r": 13, "t": 9, "\\": 92, "'": 39, '"': 34}
    out = bytearray()
    for token in re.finditer(r"\\u\{([0-9a-fA-F]+)\}|\\x([0-9a-fA-F]{2})|\\(.)|.", data):
        if token[1]:
            n = int(token[1], 16)
            require(not binary and n <= 0x10ffff and not 0xd800 <= n <= 0xdfff, literal)
            out.extend(chr(n).encode("utf-8"))
        elif token[2]:
            n = int(token[2], 16)
            require(binary or n < 128, literal)
            out.append(n)
        elif token[3]:
            require(token[3] in escapes, literal)
            out.append(escapes[token[3]])
        else:
            require(not binary or token[0].isascii(), literal)
            out.extend(token[0].encode("utf-8"))
    return bytes(out)


def normalize(text, async_crate):
    # The header and the declaration of _0 can spell the same type differently.
    text = text.replace("std::boxed::Box<", "Box<")
    text = text.replace("std::vec::Vec<", "Vec<")
    text = text.replace("std::string::String", "String")
    text = text.replace("std::vec::IntoIter<", "RattleVecIter<")
    text = text.replace("std::vec::IntoIter::<", "RattleVecIter::<")
    for kind in ("MaybeUninit", "ManuallyDrop"):
        text = text.replace(f"std::mem::{kind}<", f"{kind}<")
    for kind in (*LAZY_KIND.values(), *rust_models.ITER_ADAPTERS.values()):
        text = text.replace(f"std::iter::{kind}<", f"{kind}<")
    text = text.replace(" as std::iter::Iterator>", " as Iterator>")
    text = text.replace("dyn std::iter::Iterator<", "dyn Iterator<")
    text = text.replace(" as std::iter::IntoIterator>", " as IntoIterator>")
    if async_crate:
        for path in ("std::task::Poll", "std::task::Context", "std::future::ResumeTy",
                     "std::pin::PinMacroHelper", "std::pin::Pin"):
            text = text.replace(path, path.split("::")[-1])
    return text.replace("std::option::Option<", "Option<").replace("std::result::Result<", "Result<")


def constant_body(ty, body, promoted):
    """Keep a straight-line initializer, including rustc's typed temporaries."""
    rows = [row.strip() for row in body.splitlines() if row.strip()]
    slots = {}
    for row in rows:
        if row == "bb0: {":
            break
        decl = re.fullmatch(r"let (?:mut )?(_\d+): (.+);", row)
        require(decl and decl[1] not in slots, f"invalid constant declaration {row}")
        slots[decl[1]] = decl[2]
    require(rows[len(slots):len(slots) + 1] == ["bb0: {"] and rows[-2:] == ["return;", "}"],
            "expected a single constant block")
    code = rows[len(slots) + 1:-2]
    require(slots.get("_0") == ("&" if promoted else "") + ty, "constant result type mismatch")
    root = "_0"
    if promoted:
        ptr = code and re.fullmatch(r"_0 = &(_\d+);", code.pop())
        require(ptr and slots.get(ptr[1]) == ty, "expected a promoted borrow")
        root = ptr[1]
    return slots, code, root


def promotions(text):
    pattern = re.compile(r"^const (\w+)::promoted\[(\d+)\]: &(.+) = \{\n((?: .*\n|\n)*)^}", re.M)
    data = {}

    def collect(m):
        key = (m[1], int(m[2]))
        require(key not in data, "duplicate promotion")
        data[key] = (m[3], constant_body(m[3], m[4], True))
        return ""

    return pattern.sub(collect, text), data


def statics(text):
    """Collect named static definitions and rustc's local allocation names."""
    pattern = re.compile(r"^static (mut )?(\w+): (.+) = \{\n((?: .*\n|\n)*)^}", re.M)
    refs = set(re.findall(r"= &/\*tls\*/ (?:mut )?(\w+);", text))
    tls, named, ids = {}, {}, {}

    def collect(m):
        name = m[2]
        require(name not in tls and name not in named, f"duplicate static {name}")
        item = (bool(m[1]), m[3], constant_body(m[3], m[4], False))
        if name in refs:
            tls[name] = (len(tls), *item)
        else:
            named[name] = item
        return ""

    text = pattern.sub(collect, text)

    def allocation(m):
        key, name = m[1], m[2]
        require(name in named and ids.setdefault(key, name) == name, m[0])
        # Parse the initializer above. The dump is diagnostic, and can
        # occur once per use of the same allocation in different functions.
        return f"{key} (size: {m[3]}, align: {m[4]})" if m[3] else ""

    text = re.sub(r"^(alloc\d+) \(static: (\w+)(?:, size: (\d+), align: (\d+))?\)",
                  allocation, text, flags=re.M)
    return text, tls, named, ids


def saved_locals(lines):
    """Keep one logical slot per _sN even when several variants share it."""
    def row():
        return next(lines, "").strip()

    fields, variants = [], []
    line = row()
    while m := re.fullmatch(r"field _s(\d+): (.+);", line):
        require(int(m[1]) == len(fields), line)
        fields.append(m[2])
        line = row()
    require(line == "variant_fields = {" and
            [row(), row(), row()] == ["Unresumed(0): [],", "Returned (1): [],", "Panicked (2): [],"],
            "unsupported coroutine layout")
    line = row()
    while m := re.fullmatch(r"Suspend(\d+) \((\d+)\): \[(.*)\],", line):
        require(int(m[1]) == len(variants) and int(m[2]) == 3 + len(variants), line)
        names = items(m[3])
        require(len(set(names)) == len(names) and all(re.fullmatch(r"_s\d+", x) for x in names), line)
        variants.append([int(x[2:]) for x in names])
        line = row()
    n = len(fields)
    require(line == "}" and {x for row_ids in variants for x in row_ids} == set(range(n)),
            "inconsistent saved fields")
    require(row().startswith(f"storage_conflicts = BitMatrix({n}x{n}) ") and row() == "}",
            "bad coroutine storage map")
    return fields, variants


def inherent_header(line, metadata):
    # A printed impl header has no owner ID. Require one declared nominal
    # receiver or constructor result, and fail on ambiguous ownership.
    m = re.fullmatch(r"fn <impl at .+>::(\w+)\((.*)\) -> (.+) \{", line)
    if not m:
        return None
    first = items(m[2])
    arg = first[0].removeprefix("_1: ") if first else ""
    candidates = []
    for owner, record in metadata.get("adts", {}).items():
        symbol = f"Inherent::{owner}::{m[1]}"
        if symbol not in metadata:
            continue
        formals = record.get("types", [])
        nominal = owner + ("<" + ", ".join(formals) + ">" if formals else "")
        if arg in (nominal, "&" + nominal, "&mut " + nominal) or m[3] == nominal:
            candidates.append(symbol)
    require(len(candidates) <= 1, f"ambiguous implementation header {line}")
    return f"fn {candidates[0]}({m[2]}) -> {m[3]} {{" if candidates else None


def assembly_constants(text):
    """Resolve scalar inline constants whose terminators print only an item ID."""
    pattern = re.compile(
        rf"^(\w+::\{{constant#\d+\}}): ({INT}|[iu]size) = \{{\s+let mut _0: \2;\s+"
        r"bb0: \{\s+_0 = (const .+);\s+return;\s+\}\s+\}$", re.M)
    values = {}

    def collect(m):
        require(m[1] not in values and f"const const {m[1]}" in text, "unexpected assembly constant")
        require(Reader.scalar(m[3])[0] == m[2], "assembly constant type mismatch")
        values[m[1]] = m[3]
        return ""
    return pattern.sub(collect, text), values


def declarations(text, saved=None, metadata=None, tags=None):
    """Collect flat functions, retaining basic block numbers and local types."""
    if metadata:
        text = syntax_only(text, lambda s: erase_lifetimes(s, metadata))
    # The header and the matching local can be separated by literals.
    # Select one spelling for the entire crate, including linked bodies.
    async_crate = "{async fn body of " in text
    text = syntax_only(text, lambda s: normalize(s, async_crate))
    lines = iter(assembly_constants(statics(promotions(text)[0])[0])[0].splitlines())
    functions = {}
    explicit_tags = {}
    ctfe = False
    for line in lines:
        if line == "// MIR FOR CTFE":
            ctfe = True
            continue
        if not line.strip() or line.startswith("//"):
            continue
        if re.fullmatch(r"const \w+::\{constant#\d+\}: usize = const \d+_usize;", line):
            continue
        if m := re.fullmatch(rf"const (\w+)::(\w+)::\{{constant#\d+\}}: ({INT}|[iu]size) = const (-?\d+)_\3;", line):
            owner, variant, kind, number = m.groups()
            record = (metadata or {}).get("adts", {}).get(owner, {})
            require(record.get("repr") == kind and variant in record.get("variants", {}), line)
            require((owner, variant) not in explicit_tags, f"duplicate discriminant {line}")
            explicit_tags[owner, variant] = int(number)
            continue
        # Read-only dumps of literals and statics follow their users.
        # Named allocation IDs were resolved before parsing the functions.
        if re.fullmatch(r"alloc\d+ \(size: 0, align: \d+\) \{\}", line):
            continue
        if re.fullmatch(r"alloc\d+ \(size: \d+, align: \d+\) \{", line):
            for row in lines:
                if row == "}":
                    break
                require(re.fullmatch(r"    (?:0x[0-9a-f]+ │ )?(?:(?:[0-9a-f]{2}|__|╾─*alloc\d+(?:<imm>)?─*╼) +)+│.*", row), row)
            else:
                raise ValueError("unterminated allocation dump")
            continue
        # Drop implementations have no stable printed DefId. Cross-check
        # the receiver and an explicit Drop declaration in the sidecar.
        # rustc prints its separate coroutine_drop dump with the poll body's
        # name, but it takes only &mut Frame and returns unit.
        if cancel := re.fullmatch(r"fn (\w+)::\{closure#0\}\(_1: &mut \{async fn body of \1\(\)\}\) -> \(\) \{", line):
            line = line.replace("fn ", "fn Drop::", 1)
        elif inherent := inherent_header(line, metadata or {}):
            line = inherent
        elif d := re.fullmatch(r"fn <impl at .+>::drop\(_1: &mut (\w+)(<.+>)?\) -> \(\) \{", line):
            line = f"fn Drop::{d[1]}(_1: &mut {d[1]}{d[2] or ''}) -> () {{"
        elif f := re.fullmatch(r"fn <impl at .+>::poll\(_1: Pin<&mut (\w+)>, _2: &mut Context<'_>\) -> (Poll<.+>) \{", line):
            line = f"fn Future::{f[1]}(_1: Pin<&mut {f[1]}>, _2: &mut {TASK}) -> {f[2]} {{"
        elif m := re.fullmatch(r"fn <impl at .+>::(\w+)\((.*)\) -> (.+) \{", line):
            # The printed header has no trait ID. The receiver and method
            # must identify a unique declaration in the supplied table.
            args = items(m[2])
            require(args and args[0].startswith("_1: "), line)
            receiver = args[0][4:]
            candidates = [f"Impl::{key}::{m[1]}" for spec in (metadata or {}).get("traits", {}).values()
                          if m[1] in spec["methods"]
                          for key, pattern, _ in implementations(metadata, spec)
                          if receiver in (pattern, "&" + pattern, "&mut " + pattern, f"Box<{pattern}>")]
            require(len(candidates) == 1, f"missing or ambiguous implementation header {line}")
            line = f"fn {candidates[0]}({m[2]}) -> {m[3]} {{"
        elif line.startswith(("fn Drop::", "fn Future::", "fn Impl::", "fn Inherent::")):
            raise ValueError("reserved implementation name")
        h = re.fullmatch(r"fn ([a-zA-Z_]\w*(?:::(?:\{closure#\d+\}|\w+))*)\((.*)\) -> (.*) \{", line)
        require(h and (h[1] in functions) == ctfe, f"unsupported or duplicate item {line}")
        params = items(h[2])
        slots = {}
        for i, param in enumerate(params, 1):
            require(param.startswith(f"_{i}: "), param)
            slots[i] = param.split(": ", 1)[1]
        blocks = {}
        poll_body = bool(re.fullmatch(rf"Pin<&mut {FRAME}>", slots.get(1, "")) and
                         "::{closure#" in h[1])
        for line in lines:
            if line == "}":
                break
            stmt = line.strip()
            if not stmt or stmt == "}" or stmt.startswith(("debug ", "coroutine debug ")):
                continue
            # The nested declarations still name function-wide MIR locals.
            if re.fullmatch(r"scope \d+(?: \(inlined .+\))? \{", stmt):
                continue
            if stmt == "coroutine layout {":
                require(poll_body, "unexpected coroutine")
                layout = saved_locals(lines)
                if saved is not None:
                    saved[h[1]] = layout
                poll_body = False
                continue
            if m := re.fullmatch(r"let (?:mut )?_(\d+): (.+);", stmt):
                require(int(m[1]) not in slots, stmt)
                slots[int(m[1])] = m[2]
            elif m := re.fullmatch(r"bb(\d+)( \(cleanup\))?: \{", stmt):
                pc = int(m[1])
                require(pc not in blocks, stmt)
                blocks[pc] = ([], bool(m[2]))
                for instruction in lines:
                    ins = instruction.strip()
                    if ins == "}":
                        break
                    if ins.startswith('asm!("'):
                        ins = instruction.lstrip()
                        while not re.search(r"options\([A-Z_ |]*\)\) -> [^\n]+;\s*$", ins):
                            more = next(lines, None)
                            require(more is not None, "unterminated assembly")
                            ins += "\n" + more
                        ins = ins.rstrip()
                    require(ins.endswith(";"), ins)
                    blocks[pc][0].append(ins[:-1])
            else:
                raise ValueError(f"unsupported declaration {stmt}")
        else:
            raise ValueError(f"unterminated function {h[1]}")
        require(not poll_body, "missing coroutine layout")
        require(slots.get(0) == h[3] and set(slots) == set(range(len(slots))),
                f"inconsistent return type or local numbering in {h[1]}")
        require(blocks and set(blocks) == set(range(len(blocks))), f"bad blocks in {h[1]}")
        fn = (len(params), slots, blocks)
        if ctfe:
            require(functions[h[1]] == fn, "distinct CTFE duplicate")
            ctfe = False
        else:
            functions[h[1]] = fn
    # rustc prints constants only for explicit discriminants. Declaration
    # order in the sidecar determines the implicit successors.
    for owner, record in (metadata or {}).get("adts", {}).items():
        if "repr" not in record:
            continue
        kind = record["repr"]
        require("variants" in record and re.fullmatch(rf"{INT}|[iu]size", kind), owner)
        width = 64 if kind.endswith("size") else int(kind[1:])
        lower = -(1 << (width - 1)) if kind.startswith("i") else 0
        values = []
        for variant in record["variants"]:
            value = explicit_tags.get((owner, variant), values[-1] + 1 if values else 0)
            require(lower <= value < lower + (1 << width) and value not in values,
                    f"invalid discriminant for {owner}::{variant}")
            values.append(value)
        if tags is not None:
            tags[owner] = (kind, values)
    require(functions and not ctfe, "expected function body")
    return functions


def closure_info(functions, saved):
    """Match the printed closure type to its call body and captured locals."""
    captures = {}
    for _, slots, blocks in functions.values():
        for block, _ in blocks.values():
            for line in block:
                for m in re.finditer(rf"const ZeroSized: ({CLOSURE})", line):
                    require(not captures.get(m[1]), "capture in zero-sized closure pointer")
                    captures[m[1]] = []
                if m := re.fullmatch(rf"_\d+ = ({CLOSURE}) \{{ (.*) \}}", line):
                    fields = []
                    for field in items(m[2]):
                        local = re.fullmatch(r".+: (?:move|copy) _(\d+)", field)
                        require(local, f"unsupported capture {field}")
                        fields.append(slots[int(local[1])])
                    captures[m[1]] = fields
    result = {}
    for i, (name, (_, slots, _)) in enumerate(functions.items()):
        if m := re.fullmatch(rf"Pin<&mut ({FRAME})>", slots.get(1, "")):
            if name != m[2] + "::{closure#0}":
                continue
            _, constructor, blocks = functions[m[2]]
            require(constructor[0] == m[1], name)
            fields = []
            for code, _ in blocks.values():
                for line in code:
                    if c := re.fullmatch(rf"_0 = {COROUTINE}", line):
                        for field in items(c[1] or ""):
                            capture = re.fullmatch(r"\w+: (?:copy|move) _(\d+)", field)
                            require(capture, field)
                            ty = constructor[int(capture[1])]
                            require(re.fullmatch(SCALAR, ty) or f"Drop::{name}" in functions,
                                    "non-scalar capture requires a coroutine_drop body")
                            fields.append(ty)
            result[m[1]] = (i, fields, saved[name])
        elif name.startswith("Drop::") and "::{closure#" in name:
            require(name[6:] in saved, f"missing poll layout for {name}")
        elif "::{closure#" in name:
            m = re.fullmatch(rf"(?:&(?:mut )?)?({CLOSURE})", slots[1])
            require(m and m[1] in captures and m[1] not in result, f"unresolved closure {name}")
            result[m[1]] = (i, captures[m[1]], [])
    return result


def import_binding(imports, name):
    """Bind complete generic arguments. Fixed path components match literally."""
    if name in imports:
        return imports[name]
    path = rf"({ITEM_PATH})::<(.+)>(::\w+)?"
    call = re.fullmatch(path, name)
    if not call:
        return None
    matches = []
    for key, body in imports.items():
        if "$" not in key:
            continue
        pattern = re.fullmatch(path, key)
        require(pattern, f"invalid import pattern {key}")
        if (call[1], call[3]) != (pattern[1], pattern[3]):
            continue
        params, actual = items(pattern[2]), items(call[2])
        require(all(re.fullmatch(r"\$\w+", p) for p in params)
                and len(set(params)) == len(params), f"invalid import arguments {key}")
        if len(params) != len(actual):
            continue
        subst = dict(zip(params, actual))
        require(set(re.findall(r"\$\w+", body)) == set(params), f"unbound import parameters for {key}")
        matches.append(re.sub(r"\$\w+", lambda m: subst[m[0]], body))
    require(len(matches) <= 1, f"ambiguous imports for {name}")
    return matches[0] if matches else None


def match_receiver(pattern, receiver, params):
    """Match one nominal type pattern. Never guess between multiple candidates."""
    subst = {}

    def visit(p, ty):
        if p in params:
            return subst.setdefault(p, ty) == ty
        head = re.fullmatch(r"(\w+)<(.+)>", p)
        if not head:
            return p == ty
        value = re.fullmatch(r"(\w+)<(.+)>", ty)
        if not value or head[1] != value[1]:
            return False
        xs, ys = items(head[2]), items(value[2])
        return len(xs) == len(ys) and all(visit(x, y) for x, y in zip(xs, ys))

    if visit(pattern, receiver):
        require(set(params) == set(subst), f"unbound parameter in {pattern}")
        return [subst[x] for x in params]
    return None


def implementations(metadata, spec):
    for i, impl in enumerate(spec["impls"]):
        entry = {"type": impl} if isinstance(impl, str) else impl
        require(isinstance(entry, dict) and "type" in entry and set(entry) <= {"type", "types", "bounds", "associated"},
                f"invalid implementation {entry}")
        pattern = entry["type"]
        require(isinstance(pattern, str) and re.fullmatch(r"\w+(?:<.+>)?", pattern), pattern)
        if "types" in entry or "<" in pattern:
            # Distinct concrete substitutions can have the same outer name.
            key = f"case_{spec['id']}_{i}"
            params = entry.get("types", [])
        else:
            key = pattern
            params = metadata.get("adts", {}).get(pattern, {}).get("types", [])
            if params:
                pattern += "<" + ", ".join(params) + ">"
        require(isinstance(params, list) and all(re.fullmatch(r"\w+", p) for p in params)
                and len(set(params)) == len(params), f"invalid parameters for {pattern}")
        require(match_receiver(pattern, pattern, params) == params, pattern)
        bound = entry.get("bounds", {})
        require(set(bound) <= set(params), f"invalid receiver bounds for {pattern}")
        parts = entry.get("associated", {})
        require(isinstance(parts, dict) and set(parts) == set(spec.get("associated", []))
                and all(isinstance(t, str) and t for t in parts.values()),
                f"missing or unknown associated types for {pattern}")
        yield key, pattern, {"types": params, "bounds": bound, "associated": parts}


def associated_bounds(spec):
    return [(p, tr, eq) for p, required in spec.get("associated_bounds", {}).items()
            for tr, eq in required.items()]


def check_traits(metadata, functions):
    # rustc omits the trait name and implementation bounds. Share one
    # ordered set of arguments across the ordinary and unwind methods.
    traits = metadata.get("traits", {})
    configs = {}
    claimed, ids = set(), set()
    for name, spec in traits.items():
        require(re.fullmatch(r"\w+", name) and set(spec) - {"generics", "associated", "signatures", "associated_bounds"} == {"id", "methods", "impls"}, name)
        require(type(spec["id"]) is int and spec["id"] >= 0 and spec["id"] not in ids, name)
        ids.add(spec["id"])
        methods = spec["methods"]
        require(methods and len(set(methods)) == len(methods), f"duplicate or missing methods in {name}")
        parts = spec.get("associated", [])
        require(isinstance(parts, list) and all(re.fullmatch(r"\w+", p) for p in parts)
                and len(parts) == len(set(parts)), f"invalid associated types in {name}")
        for p, targets in spec.get("associated_bounds", {}).items():
            require(p in parts and isinstance(targets, dict) and targets, f"invalid bound on {name}::{p}")
            for target, eq in targets.items():
                require(target in traits and isinstance(eq, dict)
                        and set(eq) <= set(traits[target].get("associated", []))
                        and set(eq.values()) <= set(parts), f"invalid associated type equality for {target}")
        schema = spec.get("signatures", {})
        require(isinstance(schema, dict) and set(schema) == (set(methods) if parts else set()),
                f"expected signatures for all methods with associated types in {name}")
        generics = spec.get("generics", {})
        require(isinstance(generics, dict) and set(generics) <= set(methods), f"unknown method of {name}")
        for method, own in generics.items():
            require(isinstance(own, dict) and set(own) <= {"types", "bounds"}
                    and isinstance(own.get("types"), list) and own["types"]
                    and set(own.get("bounds", {})) <= set(own["types"]),
                    f"invalid method parameters for {name}::{method}")
        signatures = {}
        for ty, receiver, config in implementations(metadata, spec):
            params, receiver_bounds = config["types"], config["bounds"]
            subst = {"Self": receiver} | {"Self::" + p: t for p, t in config["associated"].items()}
            for method in methods:
                symbol = f"Impl::{ty}::{method}"
                require(symbol in functions and symbol not in claimed, f"missing or ambiguous {symbol}")
                claimed.add(symbol)
                count, slots, _ = functions[symbol]
                require(symbol not in metadata, f"provide implementation bounds on {ty}")
                own = generics.get(method, {})
                types = params + own.get("types", [])
                config = {"types": types, "bounds": receiver_bounds | own.get("bounds", {})}
                # Body binders list types first, then evidence. Rattle's
                # method call supplies just these positions, in this order.
                config["method_params"] = list(range(len(params), len(types))) + [
                    i for i, (p, _) in enumerate(bounds(config), len(types)) if p not in params]
                configs[symbol] = config
                require(count and slots[1] in (receiver, "&" + receiver, "&mut " + receiver, f"Box<{receiver}>"),
                        f"unexpected receiver in {symbol}")
                if parts:
                    signature = schema[method]
                    require(isinstance(signature, list) and len(signature) == count + 1,
                            f"invalid signature for {symbol}")
                    expected = [re.sub(r"\bSelf(?:::\w+)?\b", lambda t: subst.get(t[0], t[0]), x)
                                for x in signature]
                    require(expected == [slots[i] for i in range(count + 1)],
                            f"associated type mismatch in {symbol}")
                    continue
                sig = [re.sub(rf"\b{re.escape(receiver)}(?!\w)", "Self", slots[i])
                       for i in range(count + 1)]
                require(sig == signatures.setdefault(method, sig), f"inconsistent method signature {symbol}")
    require(all(not n.startswith("Impl::") or n in claimed for n in functions),
            "missing metadata for local method")
    return configs


def bounds(config):
    return [(ty, name) for ty, names in config.get("bounds", {}).items() for name in names]


class Reader:
    def __init__(self, ids, closures, metadata, name, functions, allocations, tls, named, static_ids, tags, constants, helpers, library):
        self.asm_constants = constants
        self.helpers = helpers
        self.library = library
        self.tags = tags
        self.tls = tls
        self.named, self.static_ids = named, static_ids
        self.static_slots = {}
        self.functions = functions
        definition = functions[name]
        self.ids, self.closures, self.metadata = ids, closures, metadata
        # The printed form omits DefIds. Give library items distinct IDs
        # after all local functions, consistently across the crate.
        self.records = metadata.get("adts", {})
        self.async_crate = any(re.fullmatch(FRAME, key) for key in closures)
        if self.async_crate:
            require(not self.records.keys() & ASYNC_RECORDS.keys(), "ambiguous async type")
            self.records = self.records | ASYNC_RECORDS
        self.adts = {k: len(ids) + i for i, k in enumerate([*VARIANTS, "Range", *self.records])}
        self.variants = dict(VARIANTS)
        self.variants["std::ops::ControlFlow"] = ("Continue", "Break")
        for key, record in self.records.items():
            require(re.fullmatch(ITEM_PATH, key) and key not in (*VARIANTS, "Range"), key)
            require(set(record) - {"types", "drop", "repr"} in ({"fields"}, {"variants"}), key)
            require(record.get("drop", False) is (f"Drop::{key}" in ids),
                    f"missing or undeclared Drop implementation for {key}")
            if "variants" in record:
                self.variants[key] = list(record["variants"])
        self.resolving = set()
        self.resolving_impls = set()
        self.cursors = {}
        self.boxes = []
        self.ancestors = ()
        self.argc, self.slots, self.blocks = definition
        self.types = {}
        self.name, self.allocations = name, allocations
        config = metadata.get(name, {})
        if "::" in name:
            owner, tag = name.split("::", 1)
            if tag in self.variants.get(owner, ()):
                config = {"types": self.records[owner].get("types", [])}
        self.traits = metadata.get("traits", {})
        if name.startswith("Drop::") and "::{closure#" not in name:
            key = name.split("::")[1]
            formals = self.records[key].get("types", [])
            expected = key + ("<" + ", ".join(formals) + ">" if formals else "")
            require(self.slots[1] == "&mut " + expected, f"wrong destructor receiver for {key}")
            config = {"types": formals, **config}
            require(config["types"] == formals, "inconsistent destructor parameters")
        self.params = config.get("types", [])
        self.method_params = []
        if name.startswith("Impl::"):
            config = config.copy()
            self.method_params = config.pop("method_params")
        self.consts = {}
        for i, param in enumerate(self.params):
            if m := re.fullmatch(CONST_PARAM, param):
                require(m[1] not in self.params, f"ambiguous parameter {m[1]}")
                self.consts[m[1]] = i
            else:
                require(re.fullmatch(r"[a-zA-Z_]\w*", param), f"unsupported parameter {param}")
        self.methods = config.get("methods", [])
        self.bounds = bounds(config)
        self.bindings = config.get("bindings", {})
        for param, traits in self.bindings.items():
            for trait, eq in traits.items():
                require((param, trait) in self.bounds and trait in self.traits
                        and set(eq) <= set(self.traits[trait].get("associated", [])),
                        f"unknown associated type binding for {param}: {trait}")
        self.assembly = config.get("assembly", {})
        self.models = []
        require(isinstance(self.assembly, dict) and set(self.assembly) ==
                {f"bb{i}" for i, (code, _) in self.blocks.items() if code and code[-1].startswith("asm!(")},
                f"{name}: missing or stale inline assembly binding")
        require(not set(config) - {"types", "methods", "bounds", "bindings", "spread_argument", "assembly", "cancel_order"},
                "unknown function metadata")
        if "cancel_order" in config:
            require(re.fullmatch(FRAME, self.slots[0]) and self.slots[0] in closures,
                    "cancel_order requires an async constructor")
        self.spread = "none"
        if "spread_argument" in config:
            i = config["spread_argument"]
            require(type(i) is int and 0 < i == self.argc, "spread local must be the final argument")
            ty = self.slots[i]
            require(ty in self.params or (ty.startswith("(") and ty.endswith(")")),
                    "spread argument must be a tuple")
            self.spread = f"(some {i})"
        require(len(set(self.bounds)) == len(self.bounds), "duplicate trait bound")
        for ty, trait in self.bounds:
            require(ty in self.params and trait in self.traits, f"unknown bound {ty}: {trait}")
        require(len(set(self.params)) == len(self.params), "duplicate parameter")
        require(len({m["name"] for m in self.methods}) == len(self.methods), "duplicate method")
        for method in self.methods:
            for key in ["slot", "trait"]:
                require(type(method[key]) is int and method[key] >= 0, "invalid method ID")

    def instance(self, receiver, trait):
        spec = self.traits[trait]
        matches = []
        for key, pattern, config in implementations(self.metadata, spec):
            actual = match_receiver(pattern, receiver, config["types"])
            if actual is not None:
                symbols = [f"Impl::{key}::{m}" for m in spec["methods"]]
                matches.append((symbols, config, actual))
        require(len(matches) == 1, f"missing or ambiguous implementation of {trait} for {receiver}")
        return matches[0]

    @staticmethod
    def associated_types(config, actual):
        subst = dict(zip(config["types"], actual))
        return {p: re.sub(r"\b\w+\b", lambda m: subst.get(m[0], m[0]), t)
                for p, t in config["associated"].items()}

    def projected_bound(self, receiver, trait):
        m = re.fullmatch(r"<(\w+) as (\w+)>::(\w+)", receiver)
        if m and (m[1], m[2]) in self.bounds:
            for i, (part, target, _) in enumerate(associated_bounds(self.traits[m[2]])):
                if (part, target) == (m[3], trait):
                    return i
        return None

    def helper(self, body):
        """Allocate each trusted MIR adapter once, after all imported bodies."""
        return self.helpers.setdefault(body, len(self.functions) + len(self.helpers))

    def iterator_item(self, receiver):
        """Resolve the blanket IntoIterator implementation for an Iterator."""
        if "Iterator" not in self.traits:
            return None
        if m := re.fullmatch(LAZY_ITER, receiver):
            return self.lazy_item(*m.groups())
        if (receiver, "Iterator") in self.bounds:
            return self.bindings.get(receiver, {}).get("Iterator", {}).get(
                "Item", f"<{receiver} as Iterator>::Item")
        if adapter := self.iterator_adapter(receiver, "Iterator"):
            return adapter[2]["Item"]
        if any(match_receiver(pattern, receiver, config["types"]) is not None
               for _, pattern, config in implementations(self.metadata, self.traits["Iterator"])):
            _, entry, ts = self.instance(receiver, "Iterator")
            return self.associated_types(entry, ts).get("Item")
        return None

    def lazy_item(self, kind, inner, closure):
        require(closure in self.closures, f"unknown callback {closure}")
        index = self.closures[closure][0]
        count, slots, _ = self.functions[list(self.functions)[index]]
        item = self.iterator_item(inner)
        require(item and count == 2 and slots[1] == "&mut " + closure,
                f"unsupported {kind} callback for {inner}")
        expected = "&" + item if kind == "Filter" else item
        require(slots[2] == expected, f"{kind} expects {expected}, got {slots[2]}")
        if kind == "Filter":
            require(slots[0] == "bool", "filter predicate must return bool")
            return item
        if kind == "FilterMap":
            result = re.fullmatch(r"Option<(.+)>", slots[0])
            require(result, "filter_map callback must return Option")
            return result[1]
        return slots[0]

    def into_types(self, collection):
        if (collection, "IntoIterator") in self.bounds:
            eq = self.bindings.get(collection, {}).get("IntoIterator", {})
            return {p: eq.get(p, f"<{collection} as IntoIterator>::{p}") for p in ("Item", "IntoIter")}
        if adapter := self.iterator_adapter(collection, "IntoIterator"):
            return adapter[2]
        _, config, params = self.instance(collection, "IntoIterator")
        return self.associated_types(config, params)

    def cursor(self, receiver):
        """Return a forward adapter's next body, type arguments and item type."""
        if receiver in self.cursors:
            return self.cursors[receiver]
        kind, _, rest = receiver.partition("<")
        if kind not in rust_models.ITER_ADAPTERS.values() or not rest.endswith(">"):
            return None
        op = "flatten" if kind == "FlatMap" else kind.lower()
        body = "rattle_" + op + "_next"
        if body not in self.library:
            return None
        args = items(rest[:-1])
        arity = {"Zip": 2, "Chain": 2, "FlatMap": 3}.get(kind, 1)
        require(len(args) == arity, receiver)
        if kind == "FlatMap":
            args = [f"Map<{args[0]}, {args[2]}>", args[1]]
        item = self.iterator_item(args[0])
        require(item, f"unknown iterator item for {receiver}")
        if kind in ("Zip", "Chain"):
            other = self.iterator_item(args[1])
            require(other and (kind == "Zip" or other == item), receiver)
            if kind == "Zip":
                item = f"({item}, {other})"
        elif kind == "Enumerate":
            item = f"(usize, {item})"
        elif op == "flatten":
            require(kind != "FlatMap" or args[1] == item, f"wrong flat_map result in {receiver}")
            converted = self.into_types(item)
            args = [args[0], item, converted["IntoIter"]]
            item = converted["Item"]
        self.cursors[receiver] = body, args, item
        return self.cursors[receiver]

    def iterator_call(self, name, dest, args):
        m = re.fullmatch(rust_models.ITER_CALL, name)
        if not m:
            return None
        receiver, op, params = m.groups()
        target = "rattle_" + op
        ts = [receiver]
        inputs = [receiver]
        if op == "next":
            cursor = self.cursor(receiver)
            if not cursor:
                return None
            target, ts, item = cursor
            inputs, result = ["&mut " + receiver], f"Option<{item}>"
        elif target not in self.library:
            return None
        elif op in rust_models.ITER_CONSUMERS:
            item = self.iterator_item(receiver)
            require(item, name)
            if op == "nth":
                inputs = ["&mut " + receiver, "usize"]
            result = "usize" if op == "count" else f"Option<{item}>"
        elif op in rust_models.ITER_ADAPTERS:
            kind = rust_models.ITER_ADAPTERS[op]
            if op in ("chain", "zip"):
                require(params and len(items(params)) == 1, name)
                inputs.append(params)
                ts.append(params)
                other = self.into_types(params)["IntoIter"]
                result = f"{kind}<{receiver}, {other}>"
            elif op == "flat_map":
                require(params and len(items(params)) == 2, name)
                result = f"FlatMap<{receiver}, {params}>"
                callback = items(params)[1]
                inputs.append(callback)
                ts.append(callback)
            else:
                if op in ("skip", "take"):
                    inputs.append("usize")
                result = f"{kind}<{receiver}>"
            _, actual, _ = self.cursor(result)
            if op in ("flat_map", "flatten"):
                ts.append(actual[2])
        else:
            return None
        require(not params or op in ("chain", "zip", "flat_map"), name)
        require(len(inputs) == len(args) and self.projection(dest)[2] == result
                and all(self.argument_type(a, t) == t for a, t in zip(args, inputs)),
                f"wrong iterator signature for {name}, expected {inputs} -> {result}")
        return target + "::<" + ", ".join(ts) + ">"

    def iterator_adapter(self, receiver, trait):
        """Describe the same operation used by direct calls, as a witness method."""
        if trait not in ("Iterator", "IntoIterator"):
            return None
        spec = self.traits[trait]
        if trait == "Iterator":
            if cursor := self.cursor(receiver):
                body, types, item = cursor
                args = self.arguments(self.metadata[body], types)
            elif m := re.fullmatch(LAZY_ITER, receiver):
                kind, inner, closure = m.groups()
                item = self.lazy_item(kind, inner, closure)
                args = [self.ty(inner), self.ty(closure), self.ty(item), self.evidence(inner, "Iterator")]
                tag = kind[0].lower() + kind[1:]
                body = f'Lazy.next .{tag} {spec["id"]} {self.closures[closure][0]}'
            elif "rattle_vec_next" in self.library and (m := re.fullmatch(r"RattleVecIter<(.+)>", receiver)):
                item, args, body = m[1], [self.ty(m[1])], "rattle_vec_next"
            elif m := re.fullmatch(ARRAY_ITER, receiver):
                item = m[1]
                args = [self.ty(item), self.const_argument(m[2])]
                body = "arrayNext"
            elif m := re.fullmatch(SLICE_ITER, receiver):
                item = ("&mut " if m[1] else "&") + m[2]
                args = [self.ty(m[2])]
                body = "sliceNext " + (".Mut" if m[1] else ".Not")
            elif m := re.fullmatch(rf"{RANGE}<({INT}|usize|isize)>", receiver):
                item, args, body = m[1], [], "rangeNext ." + m[1]
            else:
                return None
            require(spec["methods"] == ["next"] and spec.get("associated") == ["Item"]
                    and spec.get("signatures") == {"next": ["Option<Self::Item>", "&mut Self"]}
                    and not spec.get("generics") and not associated_bounds(spec),
                    "unsupported Iterator witness shape")
            return body, args, {"Item": item}

        if "rattle_vec_into_iter" in self.library and (m := re.fullmatch(r"Vec<(.+)>", receiver)):
            item, args, body = m[1], [self.ty(m[1])], "rattle_vec_into_iter"
            result = f"RattleVecIter<{item}>"
        elif "rattle_vec_iter" in self.library and (m := re.fullmatch(r"&(mut )?Vec<(.+)>", receiver)):
            item = ("&mut " if m[1] else "&") + m[2]
            result = f"std::slice::Iter{'Mut' if m[1] else ''}<'_, {m[2]}>"
            args = [self.ty(m[2])]
            body = "rattle_vec_iter_mut" if m[1] else "rattle_vec_iter"
        elif m := re.fullmatch(ARRAY, receiver) or re.fullmatch(PARAM_ARRAY, receiver):
            item, length = m.groups()
            result = f"std::array::IntoIter<{item}, {length}>"
            args = [self.ty(item), self.const_argument(length)]
            body = "fromArray"
        elif m := re.fullmatch(r"&(mut )?(\[.+\])", receiver):
            array = re.fullmatch(ARRAY, m[2]) or re.fullmatch(PARAM_ARRAY, m[2])
            elem = array[1] if array else m[2][1:-1]
            item = ("&mut " if m[1] else "&") + elem
            result = f"std::slice::Iter{'Mut' if m[1] else ''}<'_, {elem}>"
            args = [self.ty(elem)] + ([self.const_argument(array[2])] if array else [])
            body = ("fromArrayRef " if array else "fromSlice ") + (".Mut" if m[1] else ".Not")
        elif (item := self.iterator_item(receiver)) is not None:
            result, args, body = receiver, [self.ty(receiver)], "fromIterator"
        else:
            return None
        require(spec["methods"] == ["into_iter"] and spec.get("associated") == ["Item", "IntoIter"]
                and spec.get("signatures") == {"into_iter": ["Self::IntoIter", "Self"]}
                and associated_bounds(spec) == [("IntoIter", "Iterator", {"Item": "Item"})]
                and not spec.get("generics") and "Iterator" in self.traits,
                "unsupported IntoIterator witness shape")
        return body, args, {"Item": item, "IntoIter": result}

    def check_bindings(self, receiver, trait, expected):
        if not expected:
            return
        if (receiver, trait) in self.bounds:
            actual = {p: f"<{receiver} as {trait}>::{p}" for p in self.traits[trait].get("associated", [])}
            actual.update(self.bindings.get(receiver, {}).get(trait, {}))
        elif adapter := self.iterator_adapter(receiver, trait):
            actual = adapter[2]
        else:
            _, entry, ts = self.instance(receiver, trait)
            actual = self.associated_types(entry, ts)
        require(all(actual.get(k) == v for k, v in expected.items()),
                f"associated type equality failed for {receiver}: {trait}")

    def dynamic_bindings(self, trait, args):
        spec = self.traits.get(trait)
        require(spec and (spec["impls"] or trait == "Iterator") and not spec.get("generics"),
                f"invalid dynamic interface {trait}")
        bindings = {}
        for arg in items(args or ""):
            m = re.fullmatch(r"(\w+) = (.+)", arg)
            require(m and m[1] not in bindings, f"invalid dynamic binding {arg}")
            bindings[m[1]] = m[2]
        require(set(bindings) == set(spec.get("associated", [])), f"missing or unknown binding for {trait}")
        return bindings

    def evidence(self, receiver, trait):
        spec = self.traits[trait]
        if (receiver, trait) in self.bounds:
            key = ("bound", receiver, trait)
            require(key in self.types, f"missing bound {receiver}: {trait}")
        elif (index := self.projected_bound(receiver, trait)) is not None:
            key = ("projected", receiver, trait)
            if key not in self.types:
                ty = self.ty(receiver)
                n = len(spec.get("associated", []))
                value = f'.projectedBound {ty} {index} {spec["id"]} {len(spec["methods"])} {n}'
                self.types[key] = (len(self.types), value)
        else:
            key = ("implementation", receiver, trait)
            if key not in self.types:
                require(key not in self.resolving_impls, f"cyclic implementation for {receiver}: {trait}")
                self.resolving_impls.add(key)
                ty = self.ty(receiver)
                if adapter := self.iterator_adapter(receiver, trait):
                    body, args, types = adapter
                    index = self.ids[body] if body in self.library else self.helper("Rust.MIR.Iterators." + body)
                    table = array([str(index)])
                else:
                    symbols, config, actual = self.instance(receiver, trait)
                    args = self.arguments(config, actual)
                    types = self.associated_types(config, actual)
                    table = array(str(self.ids[s]) for s in symbols)
                parts = [self.ty(types[p]) for p in spec.get("associated", [])]
                witnesses = []
                for p, target, eq in associated_bounds(spec):
                    inner = types[p]
                    self.check_bindings(inner, target, {k: types[v] for k, v in eq.items()})
                    witnesses.append(self.evidence(inner, target))
                self.resolving_impls.remove(key)
                value = (f'.implementation {ty} ⟨{spec["id"]}, {table}, {len(parts)}, {len(witnesses)}⟩ '
                         f'{array(map(str, args))} {array(map(str, parts))} {array(map(str, witnesses))}')
                self.types[key] = (len(self.types), value)
        return self.types[key][0]

    def arguments(self, config, args):
        formal = config.get("types", [])
        require(len(args) == len(formal) and not config.get("methods"), "missing arguments or external evidence")
        subst = dict(zip(formal, args))
        actual = []
        for name, arg in zip(formal, args):
            if re.fullmatch(CONST_PARAM, name):
                actual.append(self.const_argument(arg))
            else:
                actual.append(self.ty(arg))
        for p, tr in bounds(config):
            eq = config.get("bindings", {}).get(p, {}).get(tr, {})
            self.check_bindings(subst[p], tr, {k: re.sub(r"\b\w+\b", lambda m: subst.get(m[0], m[0]), v)
                                               for k, v in eq.items()})
            actual.append(self.evidence(subst[p], tr))
        return actual

    def const_argument(self, arg):
        key = ("const", arg)
        if key not in self.types:
            require(re.fullmatch(r"\d+", arg) and int(arg) < 1 << 64, f"unknown usize argument {arg}")
            self.types[key] = (len(self.types), f".constArg {arg}")
        return self.types[key][0]

    def binder_payload(self, text):
        # rustc prints bound lifetimes inside unsafe<'a> even though the
        # surrounding runtime MIR has erased them. Only erase declared names.
        m = re.fullmatch(r"unsafe<('\w+(?:, '\w+)*)> (.+)", text)
        require(m, f"expected an unsafe lifetime binder: {text}")
        names = m[1].split(", ")
        body = re.sub(r"'\w+", lambda t: "'_" if t[0] in names else t[0], m[2])
        return erase_lifetimes(body.replace("&'_ ", "&"), self.metadata)

    def ty(self, text):
        if text.startswith("unsafe<"):
            return self.ty(self.binder_payload(text))
        if text in self.types:
            return self.types[text][0]
        if m := re.fullmatch(r"Box<(.+)>", text):
            # Slice types need the element term before the wide pointer.
            if m[1] == "str" or (re.fullmatch(r"\[.+\]", m[1])
                                 and not re.fullmatch(ARRAY, m[1])
                                 and not re.fullmatch(PARAM_ARRAY, m[1])):
                payload = self.ty(m[1])
                self.types[text] = (len(self.types), f".boxed {payload}")
                return self.types[text][0]
            # Reserve thin pointers before resolving recursive payloads.
            index = len(self.types)
            self.types[text] = (index, None)
            self.boxes.append((index, text, m[1], (*self.ancestors, *self.resolving)))
            return index
        # A recursive nominal type can recur at the same substitution
        # through a pointer. Growing substitutions generate no finite table.
        owner = text.partition("<")[0]
        if owner in self.records:
            for parent in (*self.ancestors, *self.resolving):
                require(owner != parent.partition("<")[0] or len(text) < len(parent),
                        f"recursive by-value or expanding layout {text}")
        require(text not in self.resolving, f"recursive by-value layout {text}")
        self.resolving.add(text)
        ty = self.type_data(text)
        self.resolving.remove(text)
        index = len(self.types)
        self.types[text] = (index, ty)
        if owner in self.records and self.records[owner].get("drop"):
            _, actual, _, _ = self.record(text)
            if actual:
                config = {"types": self.records[owner]["types"], **self.metadata.get("Drop::" + owner, {})}
                args = array(map(str, self.arguments(config, actual)))
                self.types[("drop", index)] = (len(self.types), f".dropArgs {index} {args}")
        return index

    def record(self, text):
        m = re.fullmatch(rf"({ITEM_PATH})(?:<(.+)>)?", text)
        if not m or m[1] not in self.records:
            return None
        record = self.records[m[1]]
        formal, actual = record.get("types", []), items(m[2] or "")
        require(len(formal) == len(actual) and len(set(formal)) == len(formal), text)
        subst = dict(zip(formal, actual))
        variants = (list(record["variants"].values()) if "variants" in record
                    else [list(record["fields"].values())])
        require(all(isinstance(v, list) for v in variants), "expected ordered payload types")
        fields = [re.sub(r"\b\w+\b", lambda t: subst.get(t[0], t[0]), field)
                  for variant in variants for field in variant]
        return m[1], actual, list(map(len, variants)), fields

    def type_data(self, text):
        if self.async_crate and text == TASK:
            # Keep the opaque task handle distinct from ordinary raw pointers.
            return ".taskContext"
        if self.async_crate and text == NON_NULL:
            return f".raw .Mut {self.ty(TASK)}"
        if text.startswith(("Flatten<", "FlatMap<")) and (cursor := self.cursor(text)):
            outer, _, inner = cursor[1]
            return self.type_data(f"RattleFlatten<{outer}, {inner}>")
        if m := re.fullmatch(LAZY_ITER, text):
            return f".aggregate (.tuple 2) [{self.ty(m[2])}, {self.ty(m[3])}]"
        if m := re.fullmatch(ARRAY_ITER, text):
            storage = self.ty(f"[{m[1]}; {m[2]}]")
            return f".aggregate .arrayIter [{storage}]"
        if m := re.fullmatch(SLICE_ITER, text):
            return f".sliceIter {'.Mut' if m[1] else '.Not'} {self.ty(m[2])}"
        if text == "!":
            return ".aggregate .never []"
        if text in ("()", "RangeFull"):
            return ".unit"
        if m := re.fullmatch(r"<(\w+) as (\w+)>::(\w+)", text):
            require((m[1], m[2]) in self.bounds, f"unresolved projection {text}")
            parts = self.traits[m[2]].get("associated", [])
            require(m[3] in parts, f"unknown associated type {text}")
            return f".associated {self.evidence(m[1], m[2])} {parts.index(m[3])}"
        if text in self.params:
            return f".param {self.params.index(text)}"
        if text == "bool":
            return ".bool"
        if m := re.fullmatch(r"std::ptr::DynMetadata<(dyn \w+(?:<.+>)?)>", text):
            return f".dynMetadata {self.ty(m[1])}"
        if m := re.fullmatch(DYNAMIC, text):
            self.dynamic_bindings(m[1], m[2])
            spec = self.traits[m[1]]
            return f'.dynamic {spec["id"]} {len(spec["methods"])}'
        if text == "std::cmp::Ordering":
            return ".aggregate .ordering []"
        if text == "std::fmt::Arguments<'_>":
            return f'.aggregate (.adt "std::fmt::Arguments" [1]) [{self.ty("&str")}]'
        if m := re.fullmatch(r"(MaybeUninit|ManuallyDrop)<(.+)>", text):
            kind = "maybeUninit" if m[1] == "MaybeUninit" else "manuallyDrop"
            return f".{kind} {self.ty(m[2])}"
        if text == "str":
            return f".slice {self.ty('u8')}"
        if text == "char":
            # Rust's char has a 32-bit scalar representation. rustc checks
            # validity for safe constructors before emitting MIR.
            return ".int .u32"
        if text in ("f32", "f64"):
            return ".float .binary" + text[1:]
        if re.fullmatch(INT, text) or text in ("usize", "isize"):
            return ".int ." + text
        if m := re.fullmatch(PARAM_ARRAY, text):
            require(m[2] in self.consts, f"unknown length {m[2]}")
            return f".arrayParam {self.ty(m[1])} {self.const_argument(m[2])}"
        if m := re.fullmatch(ARRAY, text):
            return f".array {self.ty(m[1])} {m[2]}"
        if m := re.fullmatch(r"\[(.+)\]", text):
            return f".slice {self.ty(m[1])}"
        if m := re.fullmatch(RAW, text):
            return f".raw {'.Mut' if m[1] == 'mut' else '.Not'} {self.ty(m[2])}"
        if m := re.fullmatch(r"(?:unsafe )?fn\((.*)\)(?: -> (.+))?", text):
            ps = array(str(self.ty(t)) for t in items(m[1]))
            return f".fnPtr {ps} {self.ty(m[2] or '()')}"
        if m := re.fullmatch(REF, text):
            return f".ref {'.Mut' if m[1] else '.Not'} {self.ty(m[2])}"
        if record := self.record(text):
            name, _, arities, args = record
            shape = array(map(str, arities))
            if name in self.tags:
                tag, values = self.tags[name]
                kind = f'(.tagged "{name}" {shape} .{tag} {array(map(str, values))})'
            else:
                kind = f'(.adt "{name}" {shape})'
        elif text.startswith("(") and text.endswith(")"):
            args = items(text[1:-1])
            kind = f"(.tuple {len(args)})"
        elif m := re.fullmatch(rf"(Option|Result|{RANGE})<(.+)>", text):
            args = items(m[2])
            kind = "." + m[1].split("::")[-1].lower()
        elif m := re.fullmatch(r"std::ops::ControlFlow<(.+)>", text):
            # The discriminants are Continue = 0 and Break = 1. The type
            # parameters are declared in the opposite order.
            stop, go = items(m[1])
            kind, args = ".result", [go, stop]
        elif text in self.closures:
            index, args, layout = self.closures[text]
            if frame := re.fullmatch(FRAME, text):
                fields, variants = layout
                config = self.metadata.get(frame[1], {})
                require("cancel_order" not in config or "Drop::" + frame[1] + "::{closure#0}" not in self.ids,
                        "duplicate cancellation specification")
                orders = config.get("cancel_order", [None] * len(variants))
                require(isinstance(orders, list) and len(orders) == len(variants), "wrong cancellation states")
                states = []
                for slots, order in zip(variants, orders):
                    if order is not None:
                        require(isinstance(order, list) and all(type(k) is int for k in order)
                                and sorted(order) == sorted(slots), "invalid cancellation order")
                    drop = "none" if order is None else f"some {order}"
                    states.append(f"⟨{slots}, {drop}⟩")
                kind = f"(.frame {index} {len(args)} {array(states)})"
                args = ["u32", *args, *(f"Option<{ty}>" for ty in fields)]
            else:
                kind = f"(.closure {index} {len(args)})"
        else:
            raise ValueError(f"unsupported type {text}")
        return f".aggregate {kind} " + array(str(self.ty(t)) for t in args)

    def projection(self, text):
        if m := re.fullmatch(r"unwrap_binder!\((.+); (.+)\)", text):
            i, steps, ty = self.projection(m[1])
            require(self.binder_payload(ty) == m[2], f"binder payload mismatch: {text}")
            return i, steps + [f".UnwrapUnsafeBinder {self.ty(m[2])}"], m[2]
        if m := re.fullmatch(r"_(\d+)", text):
            i = int(m[1])
            return i, [], self.slots[i]
        if m := re.fullmatch(r"\((.+) as variant#(\d+)\)", text):
            i, steps, ty = self.projection(m[1])
            require(re.fullmatch(FRAME, ty) and 3 <= int(m[2]) < 3 + len(self.closures[ty][2][1]), text)
            return i, steps + [f".Downcast none {m[2]}"], ty
        if m := re.fullmatch(r"\((.+) as (\w+)\)", text):
            i, steps, ty = self.projection(m[1])
            variant = self.variants.get(ty.split("<")[0], ()).index(m[2])
            return i, steps + [f'.Downcast (some "{m[2]}") {variant}'], ty
        if m := re.fullmatch(r"\(\*(.+)\)", text):
            i, steps, ty = self.projection(m[1])
            ref = re.fullmatch(REF, ty) or re.fullmatch(RAW, ty)
            require(ref and ref[2] != TASK, text)
            return i, steps + [".Deref"], ref[2]
        if m := re.fullmatch(FIELD, text):
            i, steps, _ = self.projection(m[1])
            return i, steps + [f".Field {m[2]} {self.ty(m[3])}"], m[3]
        if m := re.fullmatch(r"(.+)\[(\d*):(?:-(\d+))?\]", text):
            i, steps, ty = self.projection(m[1])
            require(re.fullmatch(r"\[.+\]", ty) and not re.fullmatch(ARRAY, ty), text)
            return i, steps + [f".Subslice {m[2] or 0} {m[3] or 0} true"], ty
        if m := re.fullmatch(r"(.+)\[(\d+)\.\.(\d+)\]", text):
            i, steps, ty = self.projection(m[1])
            a = re.fullmatch(ARRAY, ty)
            lo, hi = int(m[2]), int(m[3])
            require(a and lo <= hi <= int(a[2]), text)
            result = f"[{a[1]}; {hi - lo}]"
            self.ty(result)
            return i, steps + [f".Subslice {lo} {hi} false"], result
        if m := re.fullmatch(r"(.+)\[(-?)(\d+) of (\d+)\]", text):
            i, steps, ty = self.projection(m[1])
            base = re.fullmatch(r"\[(.+?)(?:; \w+)?\]", ty)
            require(base, text)
            end = "true" if m[2] else "false"
            return i, steps + [f".ConstantIndex {m[3]} {m[4]} {end}"], base[1]
        if m := re.fullmatch(r"(.+)\[_(\d+)\]", text):
            i, steps, ty = self.projection(m[1])
            base = re.fullmatch(r"\[(.+?)(?:; \w+)?\]", ty)
            require(base, text)
            return i, steps + [f".Index {m[2]}"], base[1]
        raise ValueError(f"unsupported place {text}")

    def place(self, text):
        i, steps, _ = self.projection(text)
        return f"⟨{i}, #{array(steps)}⟩"

    def constant(self, ty, value=".ZeroSized"):
        return f"(.Constant ⟨⟨0⟩, none, .Val {value} {ty}⟩)"

    def virtual_receiver(self, m):
        # check_traits verified the same receiver shape at every implementation.
        spec = self.traits.get(m[1])
        require(spec and not spec.get("generics") and m[3] in spec["methods"], m[0])
        if not spec["impls"]:
            require(m[1] == "Iterator" and m[3] == "next" and m[2], m[0])
            return "&mut dyn Iterator" + m[2]
        key, pattern, _ = next(implementations(self.metadata, spec))
        _, slots, _ = self.functions[f"Impl::{key}::{m[3]}"]
        require(re.fullmatch(REF, slots[1]) or re.fullmatch(r"Box<.+>", slots[1]),
                f"expected borrowed or boxed receiver: {m[0]}")
        return re.sub(rf"\b{re.escape(pattern)}(?!\w)", "dyn " + m[1] + (m[2] or ""), slots[1])

    def argument(self, name, i, text):
        if i == 1 and (m := re.fullmatch(VIRTUAL, name)):
            actual = re.fullmatch(r"(?:copy|move) (.+)", text)
            require(actual and self.projection(actual[1])[2] == self.virtual_receiver(m),
                    f"wrong receiver for {name}")
        # rustc prints no element type for an empty array constant. Recover
        # it from the instantiated signature, including usize parameters.
        if text != "const []":
            return self.operand(text)
        if i == 1 and (m := re.fullmatch(r"(?:Box|MaybeUninit|ManuallyDrop)::<(.+)>::new", name)):
            return self.operand(text, m[1])
        if i == 2 and (m := re.fullmatch(r"MaybeUninit::<(.+)>::write", name)):
            return self.operand(text, m[1])
        if i == 1 and (m := re.fullmatch(r"<(\[.+; 0\]) as IntoIterator>::into_iter", name)):
            return self.operand(text, m[1])
        m = re.fullmatch(rf"({ITEM_PATH})(?:::<(.+)>)?", name)
        require(m and m[1] in self.functions, f"unknown array type in {name}")
        count, slots, _ = self.functions[m[1]]
        params = self.metadata.get(m[1], {}).get("types", [])
        names = [re.sub(CONST_PARAM, r"\1", p) for p in params]
        subst = dict(zip(names, items(m[2] or "")))
        require(i <= count, name)
        expected = re.sub(r"\b\w+\b", lambda t: subst.get(t[0], t[0]), slots[i])
        return self.operand(text, expected)

    def static_pointer(self, name, pointer):
        require(name in self.named, f"missing static {name}")
        writable, ty, value = self.named[name]
        if pointer is None:
            pointer = ("*mut " if writable else "&") + ty
        shared = pointer == "&" + ty
        require(pointer == "*const " + ty or (shared and not writable)
                or (writable and pointer == "*mut " + ty), f"static type mismatch for {name}")
        if name not in self.static_slots:
            self.static_slots[name] = len(self.allocations)
            self.allocations.append((ty, value))
        i = self.static_slots[name]
        flags = f"{str(not writable).lower()} {str(shared).lower()}"
        return self.constant(self.ty(pointer), f"(.Scalar (.Ptr (.Allocation {i} 0 {flags})))")

    def operand(self, text, expected=None):
        if m := re.fullmatch(r"const \{(alloc\d+): (.+)\}", text):
            require(m[1] in self.static_ids and expected in (None, m[2]), text)
            return self.static_pointer(self.static_ids[m[1]], m[2])
        if m := re.fullmatch(r"const <static\(DefId\(0:\d+ ~ \w+\[\w+\]::(\w+)\)\)>", text):
            return self.static_pointer(m[1], expected)
        if text == "const []":
            require(expected and re.fullmatch(r"\[.+; 0\]", expected), "missing empty array type")
            return self.constant(self.ty(expected))
        if re.fullmatch(r"const \[\(\)(?:, \(\))*\]", text):
            return self.constant(self.ty(f"[(); {text.count('()')}]"))
        if m := re.fullmatch(rf"const ZeroSized: ({CLOSURE})", text):
            require(m[1] in self.closures and not self.closures[m[1]][1], text)
            return self.constant(self.ty(m[1]))
        if text == "const RangeFull":
            return self.constant(self.ty("RangeFull"))
        if text in RUNTIME_CHECKS:
            flags = self.metadata.get("runtime_checks")
            require(flags is not None, f"missing compiler settings for {text}")
            key = ("runtime_checks",)
            if key not in self.types:
                self.ty("bool")
                bits = " ".join(str(flags[name]).lower() for name in RUNTIME_CHECKS)
                self.types[key] = (len(self.types), ".checks " + bits)
            return f"(.RuntimeChecks .{text})"
        if (m := re.fullmatch(r"const (\w+)", text)) and m[1] in self.consts:
            return self.constant(self.const_argument(m[1]))
        if m := re.fullmatch(r"(copy|move) (.+)", text):
            return f"(.{m[1].title()} {self.place(m[2])})"
        if m := re.fullmatch(rf"const <({SCALAR}) as std::mem::SizedTypeProperties>::(SIZE|ALIGN)", text):
            # The comparison target uses the 64-bit scalar layouts.
            size = (1 if m[1] == "bool" else 4 if m[1] == "char" else
                    8 if m[1].endswith("size") else int(m[1][1:]) // 8)
            return self.constant(self.ty("usize"), f"(.Scalar (.Int {size} 8))")
        if m := re.fullmatch(r"const <(.+) as std::mem::SizedTypeProperties>::(SIZE|ALIGN)", text):
            elem, result = self.ty(m[1]), self.ty("usize")
            index = len(self.types)
            align = "true" if m[2] == "ALIGN" else "false"
            self.types[("layout", index)] = (index, f".layoutOf {align} {elem} {result}")
            return self.constant(index)
        if m := re.fullmatch(r'const (b?"(?:\\.|[^"\\])*")', text):
            data = literal_bytes(m[1])
            index = len(self.allocations)
            stored = f"[u8; {len(data)}]"
            self.allocations.append((stored, data))
            if m[1].startswith("b"):
                return self.constant(self.ty("&" + stored), f"(.Scalar (.Ptr (.Allocation {index} 0 true true)))")
            return self.constant(self.ty("&str"), f"(.Slice {index} {len(data)})")
        if text == "const Option::<!>::None":
            return self.constant(self.ty("Option<!>"))
        if text == "const ()":
            return self.constant(self.ty("()"))
        if m := re.fullmatch(r"const (\w+)::promoted\[(\d+)\]", text):
            i = int(m[2])
            require(m[1] == self.name and i < len(self.allocations), text)
            ty = self.ty("&" + self.allocations[i][0])
            return self.constant(ty, f"(.Scalar (.Ptr (.Allocation {i} 0 true true)))")
        ty, n, size = self.scalar(text)
        return self.constant(self.ty(ty), f"(.Scalar (.Int {n} {size}))")

    @staticmethod
    def scalar(text):
        if text == "const ()":
            return "()", 0, 0
        if text in ("const true", "const false"):
            ty, n, size = "bool", int(text == "const true"), 1
        elif m := re.fullmatch(r"const ('(?:\\u\{[0-9a-fA-F]+\}|\\.|[^'\\])')", text):
            n = ord(literal_bytes(m[1]).decode("utf-8"))
            ty, size = "char", 4
        elif m := re.fullmatch(r"const (-?\d+(?:\.\d+)?(?:[Ee][+-]?\d+)?)(f32|f64)", text):
            ty, n, size = m[2], float_bits(m[2], m[1]), int(m[2][1:]) // 8
        elif m := re.fullmatch(r"const core::(f32|f64)::<impl \1>::([A-Z_]+)", text):
            ty, n, size = m[1], float_bits(m[1], m[2]), int(m[1][1:]) // 8
        elif m := (re.fullmatch(LIMIT, text) or
                   re.fullmatch(rf"const core::num::<impl ({INT}|[iu]size)>::(MIN|MAX)", text)):
            ty = m[1]
            size = 8 if ty.endswith("size") else int(ty[1:]) // 8
            signed = ty.startswith("i")
            bound = 1 << (8 * size - int(signed))
            if m[2] == "MAX":
                n = bound - 1
            else:
                n = bound if signed else 0
        elif m := re.fullmatch(rf"const (-?\d+)_({INT}|usize|isize)", text):
            ty, n = m[2], int(m[1])
            size = 8 if ty.endswith("size") else int(ty[1:]) // 8
            if n < 0:
                require(ty.startswith("i"), text)
                n += 1 << (size * 8)
            require(0 <= n < 1 << (size * 8), text)
        else:
            raise ValueError(f"unsupported operand {text}")
        return ty, n, size

    def aggregate(self, kind, fields):
        return f".Aggregate {kind} #" + array(map(self.operand, fields))

    def function_item(self, name):
        return f"(.Constant {self.function_constant(name)})"

    def function_constant(self, name):
        callee = self.callee(name)
        index = len(self.types)
        self.types[("fn", index)] = (index, f".fnDef ({callee})")
        return f"⟨⟨0⟩, none, .Val .ZeroSized {index}⟩"

    def adt_value(self, dest, text):
        """Recover the same field order for runtime and static constructors."""
        if record := self.record(dest):
            name, actual, arities, fields = record
            base = name + ("::<" + ", ".join(actual) + ">" if actual else "")
            if not text.startswith(base):
                return None
            tail = text[len(base):]
            info = self.records[name]
            if "fields" in info:
                require(tail.startswith(" { ") and tail.endswith(" }"), text)
                pairs = [field.split(": ", 1) for field in items(tail[3:-2])]
                require([f[0] for f in pairs] == list(info["fields"]) and all(len(f) == 2 for f in pairs), text)
                tag, values = 0, [f[1] for f in pairs]
            else:
                m = re.fullmatch(r"::(\w+)(?:\((.*)\))?", tail)
                require(m, text)
                tag, values = self.variants[name].index(m[1]), items(m[2] or "")
            require(len(values) == arities[tag], text)
            start = sum(arities[:tag])
            return name, actual, tag, values, fields[start:start + len(values)]
        if m := re.fullmatch(r"(Option|Result)::<(.+)>::(\w+)(?:\((.*)\))?", text):
            require(dest == f"{m[1]}<{m[2]}>", text)
            tag = VARIANTS[m[1]].index(m[3])
            actual, values = items(m[2]), items(m[4] or "")
            require(len(actual) == (1 if m[1] == "Option" else 2), text)
            fields = actual[tag:tag + 1] if m[1] == "Result" else (actual if tag else [])
            require(len(values) == len(fields), text)
            return m[1], actual, tag, values, fields

    def rhs(self, dest, text):
        if m := re.fullmatch(r"wrap_binder!\((.+); (unsafe<.+)\)", text):
            require(m[2] == dest, f"binder target mismatch: {text}")
            value = self.operand(m[1], self.binder_payload(dest))
            return f".WrapUnsafeBinder {value} {self.ty(dest)}"
        if m := re.fullmatch(r"(\w+(?:<.+>)?)\((reborrow|coerce shared) (.+)\)", text):
            require(m[1] == dest and self.record(dest), text)
            kind = ".Mut" if m[2] == "reborrow" else ".Not"
            return f".Reborrow {self.ty(dest)} {kind} {self.place(m[3])}"
        if m := re.fullmatch(r"&/\*tls\*/ (mut )?(\w+)", text):
            require(m[2] in self.tls, "missing thread-local declaration")
            ident, mutable, ty, value = self.tls[m[2]]
            require(mutable == bool(m[1]) and dest == ("*mut " if mutable else "&") + ty, text)
            key = ("tls", ident)
            if key not in self.types:
                elem = self.ty(ty)
                init = self.initializer(ty, value)
                decl = f".threadLocal {ident} {str(mutable).lower()} {elem} ({init})"
                self.types[key] = (len(self.types), decl)
            return f".ThreadLocalRef {ident}"
        if m := re.fullmatch(r"\*(const|mut) (.+) from \((.+)\)", text):
            parts = items(m[3])
            require(dest == f"*{m[1]} {m[2]}" and len(parts) == 2, text)
            k = ".Mut" if m[1] == "mut" else ".Not"
            return self.aggregate(f"(.RawPtr {self.ty(m[2])} {k})", parts)
        if m := re.fullmatch(r"&raw const \(fake\) (.+)", text):
            return f".RawPtr .FakeForPtrMetadata {self.place(m[1])}"
        if m := re.fullmatch(r"&raw (mut|const) (.+)", text):
            return f".RawPtr .{m[1].title()} {self.place(m[2])}"
        if m := re.fullmatch(rf"const ZeroSized: ({CLOSURE}) as ((?:unsafe )?fn\(.+?) "
                             r"\(PointerCoercion\(ClosureFnPointer\((Safe|Unsafe)\), (Implicit|AsCast)\)\)", text):
            require(m[1] in self.closures and not self.closures[m[1]][1] and m[2] == dest, text)
            return (f".Cast (.PointerCoercion (.ClosureFnPointer .{m[3]}) .{m[4]}) "
                    f"{self.constant(self.ty(m[1]))} {self.ty(dest)}")
        if m := re.fullmatch(r"(.+?) as ((?:unsafe )?fn\(.+?) \(PointerCoercion\("
                             r"ReifyFnPointer\((Safe|Unsafe)\), (Implicit|AsCast)\)\)", text):
            require(m[2] == dest and dest.startswith("unsafe ") == (m[3] == "Unsafe"), text)
            return (f".Cast (.PointerCoercion (.ReifyFnPointer .{m[3]}) .{m[4]}) "
                    f"{self.function_item(m[1])} {self.ty(dest)}")
        if m := re.fullmatch(r"(.+) as (.+) \(PointerCoercion\((UnsafeFnPointer|ArrayToPointer|"
                             r"MutToConstPointer), (Implicit|AsCast)\)\)", text):
            require(m[2] == dest, text)
            return f".Cast (.PointerCoercion .{m[3]} .{m[4]}) {self.operand(m[1])} {self.ty(dest)}"
        if m := re.fullmatch(r"copy \((_.+?)\.0: std::ptr::Unique<(.+)>\) as \*const (.+) \(BoxDerefTransmute\)", text):
            require(m[2] == m[3] and self.projection(m[1])[2] == f"Box<{m[2]}>", text)
            ty = self.ty(dest)
            return f".Cast .BoxDerefTransmute (.Copy ⟨{int(m[1][1:])}, #[.Field 0 {ty}]⟩) {ty}"
        if m := re.fullmatch(r"(.+) as (.+) \((PtrToPtr|FnPtrToPtr|Subtype|Transmute|PointerExposeProvenance|PointerWithExposedProvenance)\)", text):
            require(m[2] == dest, text)
            return f".Cast .{m[3]} {self.operand(m[1])} {self.ty(dest)}"
        if m := re.fullmatch(REF, text):
            return f".Ref .Erased {'(.Mut .Default)' if m[1] else '.Shared'} {self.place(m[2])}"
        if m := re.fullmatch(r"(.+) as (.+) \(PointerCoercion\(Unsize, (Implicit|AsCast)\)\)", text):
            require(m[2] == dest, text)
            for pointer in (REF, RAW, r"(Box)<(.+)>"):
                target = re.fullmatch(pointer, dest)
                if target and (obj := re.fullmatch(DYNAMIC, target[2])):
                    source = re.fullmatch(r"(?:copy|move) (.+)", m[1])
                    ptr = source and re.fullmatch(pointer, self.projection(source[1])[2])
                    require(ptr and obj[1] in self.traits, text)
                    self.check_bindings(ptr[2], obj[1], self.dynamic_bindings(obj[1], obj[2]))
                    self.evidence(ptr[2], obj[1])
                    break
            return f".Cast (.PointerCoercion .Unsize .{m[3]}) {self.operand(m[1])} {self.ty(dest)}"
        if m := re.fullmatch(r"(.+) as (.+) \((IntToInt|FloatToInt|FloatToFloat|IntToFloat)\)", text):
            return f".Cast .{m[3]} {self.operand(m[1])} {self.ty(m[2])}"
        if m := re.fullmatch(COROUTINE, text):
            require(re.fullmatch(FRAME, dest) and dest in self.closures, dest)
            return self.aggregate(f"(.Coroutine {self.closures[dest][0]} #[])",
                                  [f.split(": ", 1)[1] for f in items(m[1] or "")])
        if self.async_crate and dest == "ResumeTy" and (m := re.fullmatch(r"ResumeTy\((.+)\)", text)):
            return self.aggregate(f"(.Adt {self.adts[dest]} 0 #[] none none)", [m[1]])
        if adt := self.adt_value(dest, text):
            name, actual, tag, values, _ = adt
            args = array(f".Type {self.ty(t)}" for t in actual)
            return self.aggregate(f"(.Adt {self.adts[name]} {tag} #{args} none none)", values)
        if m := re.fullmatch(rf"{RANGE}::<({INT}|usize|isize)> \{{ start: (.+), end: (.+) \}}", text):
            kind = f"(.Adt {self.adts['Range']} 0 #[.Type {self.ty(m[1])}] none none)"
            return self.aggregate(kind, m.group(2, 3))
        if m := re.fullmatch(rf"({CLOSURE}) \{{ (.*) \}}", text):
            return self.aggregate(f"(.Closure {self.closures[m[1]][0]} #[])",
                                  [f.split(": ", 1)[1] for f in items(m[2])])
        if text.startswith("[") and text.endswith("]"):
            if ty := re.fullmatch(PARAM_ARRAY, dest):
                rep = re.fullmatch(PARAM_ARRAY, text)
                require(rep and ty[2] == rep[2], text)
                return f".Repeat {self.operand(rep[1])} {self.const_argument(ty[2])}"
            ty = re.fullmatch(ARRAY, dest)
            require(ty, text)
            if rep := re.fullmatch(ARRAY, text):
                require(rep[2] == ty[2], text)
                return f".Repeat {self.operand(rep[1])} {rep[2]}"
            return self.aggregate(f"(.Array {self.ty(ty[1])})", items(text[1:-1]))
        if text.startswith("(") and text.endswith(")"):
            return self.aggregate(".Tuple", items(text[1:-1]))
        if m := re.fullmatch(r"(\w+)\((.*)\)", text):
            op, args = m[1], items(m[2])
            if op == "discriminant":
                return f".Discriminant {self.place(m[2])}"
            if op in ("Not", "Neg", "PtrMetadata") and len(args) == 1:
                return f".UnaryOp .{op} {self.operand(args[0])}"
            if op in BINARY and len(args) == 2:
                return f".BinaryOp .{op} " + " ".join(map(self.operand, args))
        if text.startswith("no_retag "):
            return f".Use {self.operand(text[9:])} .No"
        return f".Use {self.operand(text, dest)} .Yes"

    def callee(self, name):
        if self.name in self.library and name in ("rattle_map_bytes", "rattle_unmap_bytes"):
            return f'.memory "{name}"'

        if name == "<char as From<u8>>::from":
            return f'.intFrom {self.ty("u8")} {self.ty("char")}'
        if name == "char::methods::<impl char>::from_u32_unchecked":
            return f'.intFrom {self.ty("u32")} {self.ty("char")}'
        if name == "Arguments::<'_>::from_str":
            return ".formatLiteral"
        if name in ("std::rt::panic_fmt", "core::panicking::panic_fmt"):
            return ".panicFmt"
        if m := re.fullmatch(VIRTUAL, name):
            self.virtual_receiver(m)
            spec = self.traits[m[1]]
            return f'.virtual {spec["id"]} {spec["methods"].index(m[3])}'
        if re.fullmatch(r"<(?:Option|Result)<.+> as Try>::branch", name):
            return ".tryBranch"
        if re.fullmatch(r"<Option<.+> as FromResidual<Option<!>>>::from_residual", name):
            return ".fromResidual"
        if re.fullmatch(r"<Result<.+> as FromResidual<Result<!, .+>>>::from_residual", name):
            return ".fromResidual"
        if m := re.fullmatch(r"<(.+) as (Future>::poll|IntoFuture>::into_future)", name):
            if re.fullmatch(FRAME, m[1]):
                poll = self.closures[m[1]][0]
            else:
                require(self.async_crate and "Future::" + m[1] in self.ids, name)
                poll = self.ids["Future::" + m[1]]
            return f".direct {poll} []" if m[2].endswith("::poll") else ".intoFuture"
        if self.async_crate and re.fullmatch(r"Pin::<&mut .+>::new_unchecked", name):
            return ".pinNew"
        if self.async_crate and re.fullmatch(r"Pin::<&mut .+>::get_mut", name):
            return ".pinGet"
        if re.fullmatch(rf"std::pin::pin_new_unchecked_in_helper::<{FRAME}>", name):
            return ".pin"
        if re.fullmatch(rf"Pin::<&mut {FRAME}>::as_mut", name):
            return ".pinMut"
        if name.endswith("::leak::<'_>"):
            name = name.removesuffix("::<'_>")
        if m := re.fullmatch(r"Box::<(.+)>::(new_uninit|assume_init|from_raw|into_raw|leak)", name):
            op = {"new_uninit": "box_uninit", "assume_init": "box_assume_init"}.get(m[2], m[2])
            return f'.storage "{op}" {self.ty(m[1])}'
        if m := re.fullmatch(r"(MaybeUninit|ManuallyDrop)::<(.+)>::(\w+)", name):
            if m[1] == "MaybeUninit":
                allowed = {"uninit", "new", "write", "as_ptr", "as_mut_ptr", "assume_init",
                           "assume_init_ref", "assume_init_mut", "assume_init_read", "assume_init_drop"}
                constructor = "init"
            else:
                allowed = {"new", "take", "into_inner", "drop"}
                constructor = "manual"
            require(m[3] in allowed, name)
            if m[3] in ("drop", "assume_init_drop"):
                return f'.direct {self.helper("Rust.MIR.dropInPlace false")} [{self.ty(m[2])}]'
            op = constructor if m[3] == "new" else m[3]
            return f'.storage "{op}" {self.ty(m[2])}'
        if m := re.fullmatch(r"<ManuallyDrop<(.+)> as Deref(Mut)?>::deref(_mut)?", name):
            require(bool(m[2]) == bool(m[3]), name)
            return f'.storage "deref{m[3] or ""}" {self.ty(m[1])}'
        if m := re.fullmatch(r"Box::<(.+)>::new", name):
            return f".boxNew {self.ty(m[1])}"
        if m := re.fullmatch(r"(?:std|core)::mem::(size|align)_of(_val)?::<(.+)>", name):
            align = str(m[1] == "align").lower()
            value = str(m[2] is not None).lower()
            return f".layoutQuery {align} {value} {self.ty(m[3])}"
        if m := re.fullmatch(r"(?:std|core)::mem::drop::<(.+)>", name):
            # A supplied import has already resolved above.
            body = self.helper("Rust.MIR.dropValue")
            return f".direct {body} [{self.ty(m[1])}]"
        if m := re.fullmatch(r"core::str::<impl str>::(as_bytes|len)", name):
            return ".strBytes" if m[1] == "as_bytes" else ".strLen"
        if m := re.fullmatch(r"(?:(?:core|std)::ptr::)?(read_unaligned|write_unaligned)::<.+>", name):
            return f'.memory "{m[1]}"'
        if m := re.fullmatch(r"(?:core|std)::ptr::(copy_nonoverlapping|copy|write_bytes|read|write|swap|replace)::<.+>", name):
            return f'.memory "{m[1]}"'
        if m := re.fullmatch(r"(?:core|std)::mem::(swap|replace|forget)::<.+>", name):
            return f'.memory "mem_{m[1]}"'
        if name in ("assert_unchecked", "std::hint::assert_unchecked", "core::hint::assert_unchecked"):
            return '.memory "assume"'
        if m := re.fullmatch(r"(?:(?:core|std)::ptr::)?drop_in_place::<(.+)>", name):
            if name.split("::<", 1)[0] not in self.ids:
                sliced = re.fullmatch(r"\[(.+)\]", m[1]) if not (
                    re.fullmatch(ARRAY, m[1]) or re.fullmatch(PARAM_ARRAY, m[1])) else None
                body = self.helper("Rust.MIR.dropInPlace " + ("true" if sliced else "false"))
                return f".direct {body} [{self.ty(sliced[1] if sliced else m[1])}]"
        if m := re.fullmatch(r"(?:core|std)::slice::(from_raw_parts(?:_mut)?)::<.+>", name):
            return f'.pointerMethod "{m[1]}"'
        if m := re.fullmatch(r"(?:(?:core|std)::ptr::)?(slice_from_raw_parts(?:_mut)?)::<.+>", name):
            return f'.pointerMethod "{m[1]}"'
        if m := re.fullmatch(r"(?:core|std)::ptr::(const|mut)_ptr::<impl \*\1 .+>::(\w+)(?:::<.+>)?", name):
            if m[2] in ("read", "write", "read_unaligned", "write_unaligned", "write_bytes", "swap", "replace",
                        "copy_to", "copy_from", "copy_to_nonoverlapping", "copy_from_nonoverlapping"):
                return f'.memory "{m[2]}"'
            return f'.pointerMethod "{m[2]}"'
        if m := re.fullmatch(r"core::slice::<impl \[.+\]>::(as_ptr|as_mut_ptr)", name):
            return f'.pointerMethod "{m[1]}"'
        if m := re.fullmatch(r"(?:(?:core|std)::)?(f32|f64)::<impl \1>::(\w+)", name):
            return f'.numeric "{m[2]}" {self.ty(m[1])}'
        if m := re.fullmatch(rf"core::num::<impl ({INT}|usize|isize)>::(\w+)", name):
            return f'.numeric "{m[2]}" {self.ty(m[1])}'
        if m := re.fullmatch(r"(\w+)(?:::<(.+)>)?::(\w+)(?:::<(.+)>)?", name):
            symbol = f"Inherent::{m[1]}::{m[3]}"
            if symbol in self.ids:
                types = items(m[2] or "")
                require(len(types) == len(self.records[m[1]].get("types", [])), name)
                args = self.arguments(self.metadata[symbol], types + items(m[4] or ""))
                return f".direct {self.ids[symbol]} " + array(map(str, args))
        if re.fullmatch(r"core::slice::<impl \[.+\]>::iter(?:_mut)?", name):
            return ".intoIter"
        if m := re.fullmatch(LAZY_METHOD, name):
            inner, method, params = m.groups()
            ts = items(params)
            require(ts and re.fullmatch(CLOSURE, ts[-1]), name)
            closure = ts[-1]
            item = self.lazy_item(LAZY_KIND[method], inner, closure)
            require(ts[:-1] == ([] if method == "filter" else [item]), name)
            body = self.helper("Rust.MIR.Iterators.Lazy.pair")
            return f".direct {body} [{self.ty(inner)}, {self.ty(closure)}]"
        if m := re.fullmatch(rf"<({LAZY_ITER}) as Iterator>::next", name):
            adapter = self.iterator_adapter(m[1], "Iterator")
            require(adapter, name)
            body, args, _ = adapter
            index = self.helper("Rust.MIR.Iterators." + body)
            return f".direct {index} " + array(map(str, args))
        if re.fullmatch(rf"<(?:{ARRAY}|{PARAM_ARRAY}|{ARRAY_ITER}) as IntoIterator>::into_iter", name):
            return ".intoIter"
        if re.fullmatch(rf"<{ARRAY_ITER} as Iterator>::next", name):
            return ".arrayNext false"
        if re.fullmatch(rf"<{ARRAY_ITER} as DoubleEndedIterator>::next_back", name):
            return ".arrayNext true"
        if re.fullmatch(rf"<(?:&(?:mut )?\[.+\]|{SLICE_ITER}) as IntoIterator>::into_iter", name):
            return ".intoIter"
        if re.fullmatch(rf"<{SLICE_ITER} as Iterator>::next", name):
            return ".sliceNext false"
        if re.fullmatch(rf"<{SLICE_ITER} as DoubleEndedIterator>::next_back", name):
            return ".sliceNext true"
        if re.fullmatch(rf"<{RANGE}<({INT}|usize|isize)> as IntoIterator>::into_iter", name):
            return ".intoIter"
        if m := re.fullmatch(rf"<{RANGE}<({INT}|usize|isize)> as Iterator>::next", name):
            return f".rangeNext {self.ty(m[1])}"
        if m := re.fullmatch(r"<(\w+(?:<.+>)?|<\w+ as \w+>::\w+) as (\w+)>::(\w+)(?:::<(.+)>)?", name):
            ty, trait, method, args = m.groups()
            if (trait, method) == ("IntoIterator", "into_iter") and "Iterator" in self.traits:
                if (ty, "Iterator") in self.bounds or self.projected_bound(ty, "Iterator") is not None:
                    return ".intoIter"
                if (ty, trait) not in self.bounds and self.iterator_item(ty) is not None:
                    return ".intoIter"
            if trait in self.traits:
                spec = self.traits[trait]
                slot = spec["methods"].index(method)
                own = spec.get("generics", {}).get(method, {})
                actual = items(args or "")
                if (ty, trait) in self.bounds or self.projected_bound(ty, trait) is not None:
                    w = self.evidence(ty, trait)
                    ts = self.arguments(own, actual)
                    return f'.method {w} {spec["id"]} {slot} ' + array(map(str, ts))
                symbols, _, receiver = self.instance(ty, trait)
                symbol = symbols[slot]
                ts = self.arguments(self.metadata[symbol], receiver + actual)
                return f".direct {self.ids[symbol]} " + array(map(str, ts))
        for i, method in enumerate(self.methods, len(self.params)):
            if method["name"] == name:
                w = self.types[("external", i)][0]
                return f".method {w} {method['trait']} {method['slot']}"
        if m := re.fullmatch(rf"<({INT}|usize|isize|char|bool) as Ord>::cmp", name):
            return f".ordCmp {self.ty(m[1])}"
        if m := re.fullmatch(rf"<({INT}|usize|isize) as From<({INT}|usize|isize)>>::from", name):
            return f".intFrom {self.ty(m[2])} {self.ty(m[1])}"
        if m := re.fullmatch(rf"<({CLOSURE}) as (Fn|FnMut|FnOnce)<.*>>::(\w+)", name):
            method, prefix = {"Fn": ("call", "&"), "FnMut": ("call_mut", "&mut "),
                              "FnOnce": ("call_once", "")}[m[2]]
            index = self.closures[m[1]][0]
            _, slots, _ = list(self.functions.values())[index]
            require(m[3] == method and slots[1] == prefix + m[1], f"closure receiver mismatch: {name}")
            return f".closure {index}"
        m = re.fullmatch(rf"({ITEM_PATH})(?:::<(.+)>)?", name)
        require(m and m[1] in self.ids, f"unresolved call {name}")
        args = items(m[2] or "")
        config = self.metadata.get(m[1], {})
        return f".direct {self.ids[m[1]]} " + array(map(str, self.arguments(config, args)))

    def assertion(self, msg, args, target):
        if msg.startswith("misaligned pointer dereference"):
            kind = ".MisalignedPointerDereference"
        elif msg.startswith("index out of bounds"):
            kind = ".BoundsCheck"
        elif "remainder" in msg:
            kind = ".RemainderByZero"
        elif "by zero" in msg:
            kind = ".DivisionByZero"
        elif "negate" in msg:
            kind = ".OverflowNeg"
        elif "shift" in msg:
            # The diagnostic omits the left operand. Recover it from the shift.
            op = "Shl" if "left" in msg else "Shr"
            shift = re.fullmatch(rf".+ = {op}\((.*)\)", self.blocks[int(target)][0][0])
            require(shift, msg)
            args = items(shift[1])
            kind = f".Overflow .{op}"
        else:
            op = re.search(r"\{\} ([+*/%-]) \{\}", msg)
            require(op, f"unsupported assertion {msg}")
            kind = ".Overflow ." + {"+": "Add", "-": "Sub", "*": "Mul", "/": "Div", "%": "Rem"}[op[1]]
        return "(" + kind + " " + " ".join(map(self.operand, args)) + ")"

    @staticmethod
    def unwind(text):
        if m := re.fullmatch(r"bb(\d+)", text):
            return f"(.Cleanup {m[1]})"
        if text in ("unwind continue", "unwind unreachable"):
            return "." + text.split()[1].title()
        if m := re.fullmatch(r"unwind: bb(\d+)", text):
            return f"(.Cleanup {m[1]})"
        if text == "unwind terminate(cleanup)":
            return "(.Terminate .InCleanup)"
        raise ValueError(f"unsupported unwind action {text}")

    def argument_type(self, arg, expected=None):
        if arg == "const []":
            require(expected and re.fullmatch(r"\[.+; 0\]", expected), "missing empty array type")
            return expected
        if re.fullmatch(r"const \[\(\)(?:, \(\))*\]", arg):
            return f"[(); {arg.count('()')}]"
        if arg == "const RangeFull":
            return "RangeFull"
        if arg.startswith('const "'):
            return "&str"
        if arg.startswith(("copy ", "move ")):
            return self.projection(arg[5:])[2]
        if m := re.fullmatch(rf"const ZeroSized: ({CLOSURE})", arg):
            return m[1]
        return "()" if arg == "const ()" else self.scalar(arg)[0]

    def resolve_import(self, name, dest, args):
        """Require a real body and compare its instantiated signature at the call."""
        if self.name in self.library:
            return name
        binding = import_binding(self.metadata.get("imports", {}), name)
        if binding is None and (target := self.iterator_call(name, dest, args)):
            return target
        if binding is None and self.library:
            target = rust_models.view_binding(name) or rust_models.binding(name)
            if target and target.split("::<", 1)[0] in self.library:
                binding = target
        if binding is None:
            if m := re.fullmatch(LAZY_METHOD, name):
                inner, method, params = m.groups()
                ts = items(params)
                require(ts and [self.argument_type(a) for a in args] == [inner, ts[-1]], name)
                expected = f"{LAZY_KIND[method]}<{inner}, {ts[-1]}>"
                require(self.projection(dest)[2] == expected, f"wrong return type for {name}")
            return name
        require(name.split("::<", 1)[0] not in self.functions, f"cannot override local item {name}")
        return self.checked_body(name, binding, self.projection(dest)[2], args)

    def checked_body(self, name, binding, result, args):
        m = re.fullmatch(rf"({ITEM_PATH})(?:::<(.+)>)?", binding)
        require(m and m[1] in self.functions, f"missing library body {binding}")
        count, slots, _ = self.functions[m[1]]
        formals = self.metadata.get(m[1], {}).get("types", [])
        actuals = items(m[2] or "")
        require(len(formals) == len(actuals) and count == len(args), f"bad signature for {name}")
        subst = dict(zip((re.sub(CONST_PARAM, r"\1", p) for p in formals), actuals))
        for i in range(count + 1):
            expected = re.sub(r"\b\w+\b", lambda t: subst.get(t[0], t[0]), slots[i])
            ty = result if i == 0 else self.argument_type(args[i - 1], expected)
            require(ty == expected, f"{name} slot {i}: expected {expected}, got {ty}")
        return binding

    def asm(self, site, text):
        """Require the complete rustc spelling, including output places and edges."""
        spec = self.assembly[site]
        require(isinstance(spec, dict) and set(spec) - {"constants"} == {"arch", "mir", "body"}
                and spec["mir"] == text and isinstance(spec["body"], str),
                f"{self.name} {site}: assembly binding mismatch")
        arch = spec["arch"]
        require(arch in ("AArch64", "X86_64", "RiscV64", "PowerPC64", "LoongArch64", "S390x"),
                f"unsupported assembly architecture {arch}")
        m = re.fullmatch(r'asm!\("([^"]*)", (.*?)options\(([A-Z_ |]*)\)\) -> (.+)', text)
        require(m, text)
        flags = ("PURE", "NOMEM", "READONLY", "PRESERVES_FLAGS", "NORETURN", "NOSTACK",
                 "ATT_SYNTAX", "RAW", "MAY_UNWIND")
        options = m[3].split(" | ") if m[3] else []
        require(set(options) <= set(flags) and len(set(options)) == len(options), text)
        settings = ", ".join(str(flag in options).lower() for flag in flags)
        edges = items(m[4][1:-1]) if m[4].startswith("[") and m[4].endswith("]") else [m[4]]
        unwind = self.unwind(edges.pop())
        targets = []
        for edge in edges:
            tag = "label" if targets or "NORETURN" in options else "return"
            branch = re.fullmatch(rf"{tag}: bb(\d+)", edge)
            require(branch and int(branch[1]) in self.blocks, edge)
            targets.append(branch[1])
        constants = {}
        inputs, outputs, operands, labels = [], [], [], []
        for op in items(m[2]):
            if label := re.fullmatch(r"label (\d+)", op):
                labels.append(int(label[1]))
                operands.append(f".Label {label[1]}")
                continue
            if c := re.fullmatch(r"const const (\w+::\{constant#\d+\})", op):
                require(c[1] in self.asm_constants and c[1].startswith(self.name + "::"),
                        "missing assembly constant")
                constants[c[1]] = literal = self.asm_constants[c[1]]
                ty, bits, size = self.scalar(literal)
                operands.append(f".Const ⟨⟨0⟩, none, .Val (.Scalar (.Int {bits} {size})) {self.ty(ty)}⟩")
                continue
            if sym := re.fullmatch(r"sym_static DefId\(0:(\d+) ~ \w+\[\w+\]::(\w+)\)", op):
                require(sym[2] in self.named, "missing assembly static")
                operands.append(f".SymStatic {sym[1]}")
                continue
            if sym := re.fullmatch(r"sym_fn (\w+)", op):
                require(sym[1] in self.ids, op)
                operands.append(f".SymFn {self.function_constant(sym[1])}")
                continue
            reg = re.fullmatch(r'(in|(?:in)?(?:late)?out)\(("?)(\w+)\2\) (.+)', op)
            require(reg, f"unsupported assembly operand {op}")
            kind = "Reg" if reg[2] else "RegClass"
            register = f'(.{kind} .{arch} "{reg[3]}")'
            mode = reg[1]
            args = reg[4].split(" => ")
            require(len(args) == 1 + int(mode.startswith("in") and mode.endswith("out")), op)
            if mode.startswith("in"):
                inputs.append(args[0])
                value = self.operand(args[0])
            if mode == "in":
                operands.append(f".In {register} {value}")
                continue
            late = str("late" in mode).lower()
            dest = "none"
            if args[-1] != "_":
                outputs.append(self.projection(args[-1])[2])
                dest = f"(some {self.place(args[-1])})"
            operands.append(f".InOut {register} {late} {value} {dest}" if mode.startswith("in")
                            else f".Out {register} {late} {dest}")
        require(constants == spec.get("constants", {}), "assembly constant binding mismatch")
        require(labels == list(range(int("NORETURN" not in options), len(targets)))
                and (targets or "NORETURN" in options and not outputs), text)
        if labels:
            outputs.insert(0, "usize")
        result = "!" if not targets else outputs[0] if len(outputs) == 1 else "(" + ", ".join(outputs) + ")"
        body = self.checked_body(f"{self.name} {site}", spec["body"], result, inputs)
        pieces = []
        start = 0
        placeholders = () if "RAW" in options else re.finditer(r"\{(\d+)(?::([a-zA-Z]))?\}", m[1])
        for part in placeholders:
            if start < part.start():
                pieces.append(".String " + json.dumps(m[1][start:part.start()], ensure_ascii=False))
            require(int(part[1]) < len(operands), text)
            modifier = f"(some '{part[2]}')" if part[2] else "none"
            pieces.append(f".Placeholder {part[1]} {modifier} ⟨0⟩")
            start = part.end()
        if start < len(m[1]):
            pieces.append(".String " + json.dumps(m[1][start:], ensure_ascii=False))
        key = f"asm_{self.ids[self.name]}_{site}"
        decl = (f"def {key} : Miri.MIR.InlineAsmTerminator :=\n"
                f"  ⟨.Asm, #{array(pieces)}, #{array(operands)}, ⟨{settings}⟩, #[], #{array(targets)}, {unwind}⟩")
        self.models.append((decl, f"⟨{site[2:]}, {key}, {self.function_item(body)}, {self.ty(result)}⟩"))
        return f".InlineAsm {key}"

    def terminator(self, text):
        if m := re.fullmatch(r"tailcall ((?:copy|move) _\d+|[\w:]+(?:<.+>)?)\((.*)\)", text):
            actual = items(m[2])
            if m[1].startswith(("copy ", "move ")):
                fn = self.operand(m[1])
            else:
                fn = self.function_item(self.resolve_import(m[1], "_0", actual))
            args = array(f"⟨⟨0⟩, {self.operand(a)}⟩" for a in actual)
            return f".TailCall {fn} #{args} ⟨0⟩"
        if m := re.fullmatch(r"falseEdge -> \[real: bb(\d+), imaginary: bb(\d+)\]", text):
            return f".FalseEdge {m[1]} {m[2]}"
        if m := re.fullmatch(r"falseUnwind -> \[real: bb(\d+), (unwind[^\]]*)\]", text):
            return f".FalseUnwind {m[1]} {self.unwind(m[2])}"
        if text == "resume":
            return ".UnwindResume"
        if text in ("return", "unreachable"):
            return "." + text.title()
        if m := re.fullmatch(r"goto -> bb(\d+)", text):
            return f".Goto {m[1]} #[]"
        # Preserve synchronous drops for structural glue generation in Lean.
        if m := re.fullmatch(r"drop\((.+)\) -> \[return: bb(\d+), (unwind[^\]]*)\]", text):
            return f".Drop {self.place(m[1])} {m[2]} {self.unwind(m[3])} false none"
        if m := re.fullmatch(r"switchInt\((.*)\) -> \[(.*), otherwise: bb(\d+)\]", text):
            cases = []
            for arm in items(m[2]):
                a = re.fullmatch(r"(\d+): bb(\d+)", arm)
                require(a, arm)
                cases.append(f".Case {a[1]} {a[2]}")
            return f".SwitchInt {self.operand(m[1])} ⟨#{array(cases)}, {m[3]}⟩"
        if m := re.fullmatch(r'assert\(const false, "`async fn` resumed after (completion|panicking)"\) -> '
                             r'\[success: bb(\d+), (unwind[^\]]*)\]', text):
            reason = "Return" if m[1] == "completion" else "Panic"
            return (f".Assert {self.operand('const false')} true (.ResumedAfter{reason} "
                    f"(.Desugared .Async .Fn)) {m[2]} {self.unwind(m[3])}")
        if m := re.fullmatch(r'assert\((!?)(.+?), "(null pointer dereference occurred|null reference produced)"\) -> '
                             r'\[success: bb(\d+), (unwind[^\]]*)\]', text):
            expected = "false" if m[1] else "true"
            reason = ".NullReferenceConstructed" if m[3].startswith("null ref") else ".NullPointerDereference"
            return (f".Assert {self.operand(m[2])} {expected} {reason} "
                    f"{m[4]} {self.unwind(m[5])}")
        if m := re.fullmatch(r'assert\((!?)(.+?), "(.*)", (.*)\) -> '
                             r'\[success: bb(\d+), (unwind[^\]]*)\]', text):
            msg = self.assertion(m[3], items(m[4]), m[5])
            expected = "false" if m[1] else "true"
            return f".Assert {self.operand(m[2])} {expected} {msg} {m[5]} {self.unwind(m[6])}"
        # Literal panics cannot return and cannot read a local argument.
        if m := re.fullmatch(r'(.+?) = core::panicking::panic\(const ("(?:[^"\\]|\\.)*")\) -> '
                             r'(unwind .+|bb\d+)', text):
            index = len(self.types)
            literal = json.dumps(m[2], ensure_ascii=False)
            self.types[("fn", index)] = (index, f".fnDef (.panic {literal})")
            return (f".Call {self.constant(index)} #[] {self.place(m[1])} "
                    f"none {self.unwind(m[3])} .Normal ⟨0⟩")
        if m := re.fullmatch(r"(.+?) = ((?:copy|move) _\d+|<.+>::\w+(?:::<.+>)?|[\w:]+(?:<.+>(?:::\w+)?)?)\((.*)\) -> "
                             r"(?:\[return: bb(\d+), (unwind[^\]]*)\]|(unwind .+|bb\d+))", text):
            actual = items(m[3])
            name = m[2]
            if name.startswith(("copy ", "move ")):
                fn = self.operand(name)
            else:
                name = self.resolve_import(name, m[1], actual)
                fn = self.function_item(name)
            args = array(f"⟨⟨0⟩, {self.argument(name, i, a)}⟩" for i, a in enumerate(actual, 1))
            target = f"(some {m[4]})" if m[4] else "none"
            return (f".Call {fn} #{args} {self.place(m[1])} "
                    f"{target} {self.unwind(m[5] or m[6])} .Normal ⟨0⟩")
        raise ValueError(f"unsupported terminator {text}")

    def block(self, i, code, cleanup):
        require(code, "empty basic block")
        stmts = []
        for line in code[:-1]:
            if m := re.fullmatch(r"(StorageLive|StorageDead)\(_(\d+)\)", line):
                require(int(m[2]) in self.slots, line)
                stmts.append(f"⟨⟨⟨0⟩, 0⟩, .{m[1]} {m[2]}⟩")
                continue
            if m := re.fullmatch(
                r"FakeRead\((ForLet\(None\)|ForMatchedPlace\(None\)|ForIndex|ForGuardBinding|ForMatchGuard), (.+)\)", line
            ):
                cause = "." + m[1]
                if cause.endswith("(None)"):
                    cause = f"({cause[:-6]} none)"
                stmts.append(f"⟨⟨⟨0⟩, 0⟩, .FakeRead {cause} {self.place(m[2])}⟩")
                continue
            if m := re.fullmatch(r"PlaceMention\((.+)\)", line):
                stmts.append(f"⟨⟨⟨0⟩, 0⟩, .PlaceMention {self.place(m[1])}⟩")
                continue
            if m := re.fullmatch(r"assume\((.+)\)", line):
                condition = self.operand(m[1])
                stmts.append(f"⟨⟨⟨0⟩, 0⟩, .Intrinsic (.Assume {condition})⟩")
                continue
            if m := re.fullmatch(r"copy_nonoverlapping\((.+)\)", line):
                ops = items(m[1])
                require(len(ops) == 3, line)
                fields = ", ".join(map(self.operand, ops))
                stmts.append(f"⟨⟨⟨0⟩, 0⟩, .Intrinsic (.CopyNonOverlapping ⟨{fields}⟩)⟩")
                continue
            if line in ("nop", "ConstEvalCounter"):
                kind = "Nop" if line == "nop" else line
                stmts.append(f"⟨⟨⟨0⟩, 0⟩, .{kind}⟩")
                continue
            if m := re.fullmatch(r"discriminant\((.+)\) = (\d+)", line):
                stmts.append(f"⟨⟨⟨0⟩, 0⟩, .SetDiscriminant {self.place(m[1])} {m[2]}⟩")
                continue
            require(" = " in line, f"unsupported statement {line}")
            dest, rhs = line.split(" = ", 1)
            value = self.rhs(self.projection(dest)[2], rhs)
            stmts.append(f"⟨⟨⟨0⟩, 0⟩, .Assign {self.place(dest)} ({value})⟩")
        site = f"bb{i}"
        end = self.asm(site, code[-1]) if site in self.assembly else self.terminator(code[-1])
        return f"⟨#{array(stmts)},\n    ⟨⟨⟨0⟩, 0⟩, {end}⟩, {str(cleanup).lower()}⟩"

    def initializer(self, pointee, value):
        if isinstance(value, bytes):
            return ".array " + array(map(str, value))
        slots, code, root = value
        values = {}
        inactive = set()

        def expr(ty, text):
            if local := re.fullmatch(r"(copy|move) (_\d+)", text):
                key = local[2]
                require(key in values and slots[key] == ty, f"invalid constant operand {text}")
                return values.pop(key) if local[1] == "move" else values[key]
            if ref := re.fullmatch(r"const \{(alloc\d+): (&.+)\}", text):
                name = self.static_ids.get(ref[1])
                require(name in self.named and ty == ref[2] and not self.named[name][0]
                        and ty == "&" + self.named[name][1], "invalid static reference")
                self.static_pointer(name, ty)
                return f'.address "{name}"'
            if ref := re.fullmatch(r"&\(\*(_\d+)\)", text):
                key = ref[1]
                require(key in values and slots[key] == ty and values[key].startswith(".address "),
                        "invalid static reborrow")
                return values[key]
            if ty == "()" and text in ("()", "const ()"):
                return ".scalar 0"
            tag = 0
            if a := re.fullmatch(ARRAY, ty):
                require(text.startswith("[") and text.endswith("]"), text)
                count = int(a[2])
                if rep := re.fullmatch(ARRAY, text):
                    require(int(rep[2]) == count, text)
                    item = expr(a[1], rep[1])
                    if item.startswith(".scalar "):
                        return ".repeat " + item[8:]
                    return f".fill ({item})"
                operands = items(text[1:-1])
                require(len(operands) == count, f"wrong constant array length: {text}")
                fields = [a[1]] * count
            elif ty.startswith("(") and ty.endswith(")"):
                require(text.startswith("(") and text.endswith(")"), text)
                fields, operands = items(ty[1:-1]), items(text[1:-1])
                require(len(fields) == len(operands), text)
            elif adt := self.adt_value(ty, text):
                _, _, tag, operands, fields = adt
            else:
                actual, bits, _ = self.scalar(text)
                require(actual == ty, f"constant type mismatch: expected {ty}, got {actual}")
                return f".scalar {bits}"
            children = [expr(t, x) for t, x in zip(fields, operands)]
            if a and all(x.startswith(".scalar ") for x in children):
                return ".array " + array(x[8:] for x in children)
            return f".construct {tag} {array(children)}"

        for statement in code:
            if mark := re.fullmatch(r"Storage(Live|Dead)\((_\d+)\);", statement):
                key = mark[2]
                require(key in slots and key != "_0", statement)
                values.pop(key, None)
                if mark[1] == "Live":
                    inactive.discard(key)
                else:
                    inactive.add(key)
                continue
            assign = re.fullmatch(r"(_\d+) = (.+);", statement)
            require(assign and assign[1] in slots and assign[1] not in inactive, statement)
            values[assign[1]] = expr(slots[assign[1]], assign[2])
        require(root in values and slots[root] == pointee, "missing constant result")
        return values[root]

    def emit(self, name):
        require(TASK not in self.slots.values(), "opaque task context by value")
        if self.method_params:
            self.types[("method_params",)] = (len(self.types), ".methodParams " + array(map(str, self.method_params)))
        for const, index in self.consts.items():
            word = self.ty("usize")
            self.types[("const", const)] = (len(self.types), f".constParam {index} {word}")
        # A supplied external method has no panic-reporting entry.
        for w, method in enumerate(self.methods, len(self.params)):
            receiver = re.match(r"<(\w+) as ", method["name"])
            require(receiver and receiver[1] in self.params, "unknown external receiver")
            decl = f'.bound {w} {self.params.index(receiver[1])} {method["trait"]} 0'
            self.types[("external", w)] = (len(self.types), decl)
        for w, (ty, trait) in enumerate(self.bounds, len(self.params) + len(self.methods)):
            spec = self.traits[trait]
            count = len(spec.get("associated", []))
            decl = f'.bound {w} {self.params.index(ty)} {spec["id"]} {len(spec["methods"])} {count}'
            self.types[("bound", ty, trait)] = (len(self.types), decl)
        slots = array(str(self.ty(self.slots[i])) for i in range(len(self.slots)))
        blocks = ",\n   ".join(self.block(i, *self.blocks[i]) for i in range(len(self.blocks)))
        data = []
        # An initializer may refer to another named static. First use
        # appends it exactly once, even for a shared or recursive edge.
        for i, (pointee, value) in enumerate(self.allocations):
            init = self.initializer(pointee, value)
            key = next((k for k, index in self.static_slots.items() if index == i), None)
            if key is not None:
                mutable = str(self.named[key][0]).lower()
                init = f'.named "{key}" {mutable} ({init})'
            data.append(f"⟨{self.ty(pointee)}, {init}⟩")
        for index, box, payload, ancestors in self.boxes:
            self.ancestors = ancestors
            # Existing entries resolve recursive edges immediately.
            self.types[box] = (index, f".boxed {self.ty(payload)}")
        types = array(ty for _, ty in self.types.values())
        index = self.ids[name]
        key = f"unlinked_{index}" if self.models else f"input_{index}"
        decl = (f"def {key} : Rust.MIR.Function :=\n"
                f'  ⟨"{name}", {len(self.params) + len(self.methods) + len(self.bounds)}, #{types},\n'
                f"   ⟨.Runtime .Optimized, {self.argc}, {self.spread}, #{slots}, #[\n   {blocks}]⟩, #{array(data)}⟩")
        if not self.models:
            return decl
        sites, bindings = zip(*self.models)
        linked = f"Rust.Translation.linkAssembly {key} {array(bindings)}"
        return "\n".join([*sites, decl, f"def input_{index} : Rust.MIR.Function :=\n"
                          f"  ({linked}).toOption.get (by decide +kernel)"])


def erase_lifetimes(text, metadata):
    # Erase leading lifetime arguments on nominal types and direct calls.
    lifetime = r"'(?:_|\{erased\})"
    # A lifetime-only associated type has one runtime type per implementation.
    text = re.sub(rf"(<\w+ as \w+>::\w+)<{lifetime}(?:, {lifetime})*>", r"\1", text)
    text = re.sub(rf"::<(?:{lifetime}, )+", "::<", text)
    for key in metadata.get("adts", {}):
        text = re.sub(rf"\b({re.escape(key)}(?:::)?)<(?:{lifetime}, )+", r"\1<", text)
        text = re.sub(rf"\b{re.escape(key)}(?:::)?<{lifetime}(?:, {lifetime})*>", key, text)
    return text


def source(text, metadata):
    text = syntax_only(text, lambda part: normalize(erase_lifetimes(part, metadata), False))
    text, constants = assembly_constants(text)
    text, data = promotions(text)
    text, tls, named, static_ids = statics(text)
    saved = {}
    tags = {}
    functions = declarations(text, saved, metadata, tags)
    metadata, views = rust_models.link_views(functions, metadata, declarations, import_binding)
    metadata, adapters = rust_models.link_iterators(functions, metadata, declarations)
    traits = metadata.get("traits", {})
    reserved = [m["trait"] for f in functions for m in metadata.get(f, {}).get("methods", [])]
    key = 1 + max([1000] + reserved + [t["id"] for t in traits.values()])
    if "IntoIterator" not in traits and {"rattle_zip", "rattle_chain", "rattle_flatten_next"} & adapters:
        spec = {"id": key, "methods": ["into_iter"], "associated": ["Item", "IntoIter"], "impls": [],
                "signatures": {"into_iter": ["Self::IntoIter", "Self"]},
                "associated_bounds": {"IntoIter": {"Iterator": {"Item": "Item"}}}}
        traits = traits | {"IntoIterator": spec}
        key += 1
        metadata = metadata | {"traits": traits}
    metadata, library = rust_models.link(functions, metadata, declarations)
    library |= adapters | views
    require(all(name in functions for name, _ in data), "promotion outside function")
    # A closed iterator chain over built-in types needs only the standard
    # next slot. Keep any supplied user implementations and their trait ID.
    if "Iterator" not in traits and (
            adapters or re.search(LAZY_METHOD, text) or {"rattle_vec_collect", "rattle_vec_next"} & library):
        spec = {"id": key, "methods": ["next"], "associated": ["Item"], "impls": [],
                "signatures": {"next": ["Option<Self::Item>", "&mut Self"]}}
        metadata = metadata | {"traits": traits | {"Iterator": spec}}
    metadata = metadata | check_traits(metadata, functions)
    if "runtime_checks" in metadata:
        flags = metadata["runtime_checks"]
        require(isinstance(flags, dict) and set(flags) == set(RUNTIME_CHECKS) and
                all(type(flag) is bool for flag in flags.values()), "invalid compiler settings")
    require(set(metadata) - {"adts", "imports", "traits", "runtime_checks"} <= set(functions), "metadata for missing function")
    for name in functions:
        if name.startswith("Inherent::"):
            params = metadata["adts"][name.split("::")[1]].get("types", [])
            config = metadata[name]
            metadata[name] = config | {"types": params + config.get("types", [])}
    ids = {name: i for i, name in enumerate(functions)}
    closures = closure_info(functions, saved)
    out = ["import Rust\nnamespace RustMir"]
    inputs = []
    helpers = {}
    for name in functions:
        allocs = sorted((i, value) for (owner, i), value in data.items() if owner == name)
        require([i for i, _ in allocs] == list(range(len(allocs))), "missing promotion")
        reader = Reader(ids, closures, metadata, name, functions, [v for _, v in allocs],
                        tls, named, static_ids, tags, constants, helpers, library)
        out.append(reader.emit(name))
        inputs.append(f"input_{ids[name]}")
    inputs.extend(helpers)
    out.append(f"def source : Rust.MIR.Crate := #{array(inputs)}\nend RustMir\n")
    return "\n\n".join(out)


def run_lean(data):
    root = Path(__file__).resolve().parents[1]
    with tempfile.TemporaryDirectory(dir=root / ".lake") as tmp:
        path = Path(tmp) / "Import.lean"
        path.write_text(data)
        result = subprocess.run(["lake", "env", "lean", "--run", path], cwd=root,
                                text=True, capture_output=True)
        require(result.returncode == 0, result.stdout + result.stderr)
        return result.stdout


def dump(data):
    return run_lean(data + """
def main : IO Unit := do
  let mir ← IO.ofExcept (Rust.translate RustMir.source)
  IO.ofExcept mir.checkIds
  IO.print mir.dumpLean
  IO.println "namespace RustMir"
  IO.println "export RattleDump (mir)"
  for f in mir.functions do
    if !f.name.contains "::" then
      IO.println s!"abbrev fn_{f.name} := RattleDump.function_{f.id}"
  IO.println "end RustMir"
""")


def link_text(main, libraries):
    """One symbol table in input order, with collision checks in declarations."""
    return "\n".join(path.read_text() for path in [main, *libraries])


def translate(text, metadata):
    return dump(source(text, metadata))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mir", type=Path)
    parser.add_argument("--metadata", type=Path)
    parser.add_argument("--library", type=Path, action="append", default=[],
                        help="append library MIR to the input symbol table (repeatable)")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--typed", action="store_true", help=argparse.SUPPRESS)
    mode.add_argument("--source", action="store_true", help="emit the typed input before translation")
    args = parser.parse_args()
    try:
        metadata = json.loads(args.metadata.read_text()) if args.metadata else {}
        emit = source if args.source else translate
        print(emit(link_text(args.mir, args.library), metadata), end="")
    except (ValueError, KeyError, IndexError, TypeError) as error:
        parser.error(str(error))
