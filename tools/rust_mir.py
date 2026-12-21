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
        if ch in ")]>}" and not (ch == ">" and i and text[i - 1] == "-"):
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
BINARY = {"Add", "Sub", "Mul", "Div", "Rem", "Shl", "Shr", "BitAnd", "BitOr", "BitXor",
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
ARRAY = r"\[(.+); (\d+)\]"
REF = r"&(mut )?(.+)"
RAW = r"\*(const|mut) (.+)"
SCALAR = rf"(?:bool|char|f32|f64|{INT}|usize|isize)"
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
    if async_crate:
        for path in ("std::task::Poll", "std::task::Context", "std::future::ResumeTy",
                     "std::pin::PinMacroHelper", "std::pin::Pin"):
            text = text.replace(path, path.split("::")[-1])
    return text.replace("std::option::Option<", "Option<").replace("std::result::Result<", "Result<")


def promotions(text):
    """Read a scalar or array initializer followed by a shared borrow."""
    pattern = re.compile(
        rf"^const (\w+)::promoted\[(\d+)\]: &({SCALAR}|\[{SCALAR}; \d+\]) = \{{\s+"
        r"let mut _0: &\3;\s+let mut _1: \3;\s+bb0: \{\s+"
        r"_1 = (.+);\s+_0 = &_1;\s+return;\s+\}\s+\}$", re.M)
    data = {}

    def collect(m):
        key = (m[1], int(m[2]))
        require(key not in data, "duplicate promotion")
        data[key] = (m[3], m[4])
        return ""

    return pattern.sub(collect, text), data


def saved_children(lines):
    """Keep separate storage per suspension state. Reject extra saved locals."""
    def row():
        return next(lines, "").strip()

    fields, children = [], []
    line = row()
    while m := re.fullmatch(r"field _s(\d+): (.+);", line):
        require(int(m[1]) == len(fields), line)
        fields.append(m[2])
        line = row()
    require(line == "variant_fields = {" and
            [row(), row(), row()] == ["Unresumed(0): [],", "Returned (1): [],", "Panicked (2): [],"],
            "unsupported coroutine layout")
    line = row()
    while m := re.fullmatch(r"Suspend(\d+) \((\d+)\): \[_s(\d+)\],", line):
        require(int(m[1]) == len(children) and int(m[2]) == 3 + len(children), line)
        children.append(int(m[3]))
        line = row()
    n = len(fields)
    require(line == "}" and set(children) == set(range(n)), "unsupported saved fields")
    require(row().startswith(f"storage_conflicts = BitMatrix({n}x{n}) ") and row() == "}",
            "bad coroutine storage map")
    return [fields[i] for i in children]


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


def declarations(text, saved=None, metadata=None):
    """Collect flat functions, retaining basic block numbers and local types."""
    text = promotions(text)[0]
    if metadata:
        text = syntax_only(text, lambda s: erase_lifetimes(s, metadata))
    # The header and the matching local can be separated by literals.
    # Select one spelling for the entire crate, including linked bodies.
    async_crate = "{async fn body of " in text
    lines = iter(syntax_only(text, lambda s: normalize(s, async_crate)).splitlines())
    functions = {}
    ctfe = False
    for line in lines:
        if line == "// MIR FOR CTFE":
            ctfe = True
            continue
        if not line.strip() or line.startswith("//"):
            continue
        if re.fullmatch(r"const \w+::\{constant#\d+\}: usize = const \d+_usize;", line):
            continue
        # rustc prints allocation dumps for string literals. No operand
        # can refer to them by ID in the supported grammar.
        if re.fullmatch(r"alloc\d+ \(size: 0, align: 1\) \{\}", line):
            continue
        if re.fullmatch(r"alloc\d+ \(size: \d+, align: 1\) \{", line):
            for row in lines:
                if row == "}":
                    break
                require(re.fullmatch(r"    (?:0x[0-9a-f]+ │ )?(?:[0-9a-f]{2} +)+│.*", row), row)
            else:
                raise ValueError("unterminated allocation dump")
            continue
        # Drop implementations have no stable printed DefId. Cross-check
        # the receiver and an explicit Drop declaration in the sidecar.
        if inherent := inherent_header(line, metadata or {}):
            line = inherent
        elif d := re.fullmatch(r"fn <impl at .+>::drop\(_1: &mut (\w+)(<.+>)?\) -> \(\) \{", line):
            line = f"fn Drop::{d[1]}(_1: &mut {d[1]}{d[2] or ''}) -> () {{"
        elif f := re.fullmatch(r"fn <impl at .+>::poll\(_1: Pin<&mut (\w+)>, _2: &mut Context<'_>\) -> (Poll<.+>) \{", line):
            line = f"fn Future::{f[1]}(_1: Pin<&mut {f[1]}>, _2: &mut {TASK}) -> {f[2]} {{"
        elif m := re.fullmatch(r"fn <impl at .+>::(\w+)\(_1: ((?:&(?:mut )?)?(\w+)(?:<[\w, ]+>)?)([,)].*)", line):
            # The printed header lacks the trait DefId. A unique (Self,
            # method) must occur in the supplied implementation table.
            line = f"fn Impl::{m[3]}::{m[1]}(_1: {m[2]}{m[4]}"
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
            if not stmt or stmt == "}" or stmt.startswith(("debug ", "coroutine debug ")) or re.fullmatch(r"scope \d+ \{", stmt):
                continue
            if stmt == "coroutine layout {":
                require(poll_body, "unexpected coroutine")
                children = saved_children(lines)
                if saved is not None:
                    saved[h[1]] = children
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
    require(functions and not ctfe, "expected function body")
    return functions


def closure_info(functions, saved):
    """Match the printed closure type to its call body and captured locals."""
    captures = {}
    for _, slots, blocks in functions.values():
        for block, _ in blocks.values():
            for line in block:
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
                            require(re.fullmatch(SCALAR, ty), "expected scalar capture")
                            fields.append(ty)
            result[m[1]] = (i, fields, saved[name])
        elif "::{closure#" in name:
            m = re.fullmatch(rf"(?:&(?:mut )?)?({CLOSURE})", slots[1])
            require(m and m[1] in captures and m[1] not in result, f"unresolved closure {name}")
            result[m[1]] = (i, captures[m[1]], [])
    return result


def check_traits(metadata, functions):
    # rustc omits the trait name and implementation bounds. Share one
    # ordered set of arguments across the ordinary and unwind methods.
    traits = metadata.get("traits", {})
    configs = {}
    claimed, ids = set(), set()
    for name, spec in traits.items():
        require(re.fullmatch(r"\w+", name) and set(spec) == {"id", "methods", "impls"}, name)
        require(type(spec["id"]) is int and spec["id"] >= 0 and spec["id"] not in ids, name)
        ids.add(spec["id"])
        methods = spec["methods"]
        require(methods and len(set(methods)) == len(methods), f"duplicate or missing methods in {name}")
        signatures = {}
        for impl in spec["impls"]:
            entry = {"type": impl} if isinstance(impl, str) else impl
            require(isinstance(entry, dict) and "type" in entry and set(entry) <= {"type", "bounds"}, name)
            ty = entry["type"]
            require(re.fullmatch(r"\w+", ty), name)
            params = metadata.get("adts", {}).get(ty, {}).get("types", [])
            receiver = ty + ("<" + ", ".join(params) + ">" if params else "")
            config = {"types": params, "bounds": entry.get("bounds", {})}
            for method in methods:
                symbol = f"Impl::{ty}::{method}"
                require(symbol in functions and symbol not in claimed, f"missing or ambiguous {symbol}")
                claimed.add(symbol)
                count, slots, _ = functions[symbol]
                require(symbol not in metadata, f"provide implementation bounds on {ty}")
                configs[symbol] = config
                require(count and slots[1] in (receiver, "&" + receiver, "&mut " + receiver),
                        f"unexpected receiver in {symbol}")
                sig = [re.sub(rf"\b{re.escape(receiver)}(?!\w)", "Self", slots[i])
                       for i in range(count + 1)]
                require(sig == signatures.setdefault(method, sig), f"inconsistent method signature {symbol}")
    require(all(not n.startswith("Impl::") or n in claimed for n in functions),
            "missing metadata for local method")
    return configs


def bounds(config):
    return [(ty, name) for ty, names in config.get("bounds", {}).items() for name in names]


class Reader:
    def __init__(self, ids, closures, metadata, name, functions, allocations):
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
            require(re.fullmatch(r"\w+", key) and key not in (*VARIANTS, "Range"), key)
            require(set(record) - {"types", "drop"} in ({"fields"}, {"variants"}), key)
            require(record.get("drop", False) is (f"Drop::{key}" in ids),
                    f"missing or undeclared Drop implementation for {key}")
            if "variants" in record:
                self.variants[key] = list(record["variants"])
        self.resolving = set()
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
        if name.startswith("Drop::"):
            key = name.split("::")[1]
            formals = self.records[key].get("types", [])
            expected = key + ("<" + ", ".join(formals) + ">" if formals else "")
            require(self.slots[1] == "&mut " + expected, f"wrong destructor receiver for {key}")
            config = {"types": formals, **config}
            require(config["types"] == formals, "inconsistent destructor parameters")
        self.params = config.get("types", [])
        self.methods = config.get("methods", [])
        self.bounds = bounds(config)
        require(not set(config) - {"types", "methods", "bounds"}, "unknown generic metadata")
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
        owner = receiver.partition("<")[0]
        names = [t if isinstance(t, str) else t["type"] for t in spec["impls"]]
        require(owner in names, f"no implementation of {trait} for {receiver}")
        symbols = [f"Impl::{owner}::{m}" for m in spec["methods"]]
        record = self.record(receiver)
        require(record or receiver == owner, f"unknown receiver {receiver}")
        actual = record[1] if record else []
        return [self.ids[s] for s in symbols], self.arguments(self.metadata[symbols[0]], actual)

    def evidence(self, receiver, trait):
        spec = self.traits[trait]
        if receiver in self.params:
            key = ("bound", receiver, trait)
            require(key in self.types, f"missing bound {receiver}: {trait}")
        else:
            key = ("implementation", receiver, trait)
            if key not in self.types:
                ty = self.ty(receiver)
                symbols, args = self.instance(receiver, trait)
                table = array(map(str, symbols))
                value = f'.implementation {ty} ⟨{spec["id"]}, {table}⟩ {array(map(str, args))}'
                self.types[key] = (len(self.types), value)
        return self.types[key][0]

    def arguments(self, config, args):
        formal = config.get("types", [])
        require(len(args) == len(formal) and not config.get("methods"), "missing arguments or external evidence")
        subst = dict(zip(formal, args))
        return [self.ty(t) for t in args] + [self.evidence(subst[p], tr) for p, tr in bounds(config)]

    def ty(self, text):
        if text in self.types:
            return self.types[text][0]
        if m := re.fullmatch(r"Box<(.+)>", text):
            # A box always has pointer layout. Resolve its payload after
            # the enclosing product so recursive ownership is well-founded.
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
        m = re.fullmatch(r"(\w+)(?:<(.+)>)?", text)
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
        if text == "!":
            return ".aggregate .never []"
        if text == "()":
            return ".unit"
        if text in self.params:
            return f".param {self.params.index(text)}"
        if text == "bool":
            return ".bool"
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
        if m := re.fullmatch(ARRAY, text):
            return f".array {self.ty(m[1])} {m[2]}"
        if m := re.fullmatch(r"\[(.+)\]", text):
            return f".slice {self.ty(m[1])}"
        if m := re.fullmatch(r"\*const (\[.+\])", text):
            return f".metadataPtr {self.ty(m[1])}"
        if m := re.fullmatch(RAW, text):
            return f".raw {'.Mut' if m[1] == 'mut' else '.Not'} {self.ty(m[2])}"
        if m := re.fullmatch(r"fn\((.*)\)(?: -> (.+))?", text):
            ps = array(str(self.ty(t)) for t in items(m[1]))
            return f".fnPtr {ps} {self.ty(m[2] or '()')}"
        if m := re.fullmatch(REF, text):
            return f".ref {'.Mut' if m[1] else '.Not'} {self.ty(m[2])}"
        if record := self.record(text):
            name, _, arities, args = record
            kind = f'(.adt "{name}" {array(map(str, arities))})'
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
            index, args, children = self.closures[text]
            if re.fullmatch(FRAME, text):
                kind = f"(.frame {index} {len(args)} {len(children)})"
                args = ["u32", *args, *(f"Option<{child}>" for child in children)]
            else:
                kind = f"(.closure {index} {len(args)})"
        else:
            raise ValueError(f"unsupported type {text}")
        return f".aggregate {kind} " + array(str(self.ty(t)) for t in args)

    def projection(self, text):
        if m := re.fullmatch(r"_(\d+)", text):
            i = int(m[1])
            return i, [], self.slots[i]
        if m := re.fullmatch(FIELD, text):
            i, steps, _ = self.projection(m[1])
            return i, steps + [f".Field {m[2]} {self.ty(m[3])}"], m[3]
        if m := re.fullmatch(r"\((.+) as variant#(\d+)\)", text):
            i, steps, ty = self.projection(m[1])
            require(re.fullmatch(FRAME, ty) and 3 <= int(m[2]) < 3 + len(self.closures[ty][2]), text)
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
        if m := re.fullmatch(r"(.+)\[(\d*):(?:-(\d+))?\]", text):
            i, steps, ty = self.projection(m[1])
            require(re.fullmatch(r"\[.+\]", ty) and not re.fullmatch(ARRAY, ty), text)
            return i, steps + [f".Subslice {m[2] or 0} {m[3] or 0} true"], ty
        if m := re.fullmatch(r"(.+)\[(\d+)\.\.(\d+)\]", text):
            i, steps, ty = self.projection(m[1])
            a = re.fullmatch(ARRAY, ty)
            lo, hi = int(m[2]), int(m[3])
            require(a and lo <= hi <= int(a[2]), text)
            return i, steps + [f".Subslice {lo} {hi} false"], f"[{a[1]}; {hi - lo}]"
        if m := re.fullmatch(r"(.+)\[(-?)(\d+) of (\d+)\]", text):
            i, steps, ty = self.projection(m[1])
            base = re.fullmatch(r"\[(.+?)(?:; \d+)?\]", ty)
            require(base, text)
            end = "true" if m[2] else "false"
            return i, steps + [f".ConstantIndex {m[3]} {m[4]} {end}"], base[1]
        if m := re.fullmatch(r"(.+)\[_(\d+)\]", text):
            i, steps, ty = self.projection(m[1])
            base = re.fullmatch(r"\[(.+?)(?:; \d+)?\]", ty)
            require(base, text)
            return i, steps + [f".Index {m[2]}"], base[1]
        raise ValueError(f"unsupported place {text}")

    def place(self, text):
        i, steps, _ = self.projection(text)
        return f"⟨{i}, #{array(steps)}⟩"

    def constant(self, ty, value=".ZeroSized"):
        return f"(.Constant ⟨⟨0⟩, none, .Val {value} {ty}⟩)"

    def operand(self, text):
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
        if text in ("const true", "const false"):
            ty, n, size = "bool", int(text == "const true"), 1
        elif m := re.fullmatch(r"const ('(?:\\u\{[0-9a-fA-F]+\}|\\.|[^'\\])')", text):
            n = ord(literal_bytes(m[1]).decode("utf-8"))
            ty, size = "char", 4
        elif m := re.fullmatch(r"const (-?\d+(?:\.\d+)?(?:[Ee][+-]?\d+)?)(f32|f64)", text):
            ty, n, size = m[2], float_bits(m[2], m[1]), int(m[2][1:]) // 8
        elif m := re.fullmatch(r"const core::(f32|f64)::<impl \1>::([A-Z_]+)", text):
            ty, n, size = m[1], float_bits(m[1], m[2]), int(m[1][1:]) // 8
        elif m := re.fullmatch(LIMIT, text):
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
        callee = self.callee(name)
        index = len(self.types)
        self.types[("fn", index)] = (index, f".fnDef ({callee})")
        return self.constant(index)

    def rhs(self, dest, text):
        if m := re.fullmatch(r"&raw const \(fake\) (.+)", text):
            return f".RawPtr .FakeForPtrMetadata {self.place(m[1])}"
        if m := re.fullmatch(r"&raw (mut|const) (.+)", text):
            return f".RawPtr .{m[1].title()} {self.place(m[2])}"
        if m := re.fullmatch(r"(.+?) as (fn\(.+?) \(PointerCoercion\(ReifyFnPointer\(Safe\), Implicit\)\)", text):
            require(m[2] == dest, text)
            return (".Cast (.PointerCoercion (.ReifyFnPointer .Safe) .Implicit) "
                    f"{self.function_item(m[1])} {self.ty(dest)}")
        if m := re.fullmatch(r"copy \((_.+?)\.0: std::ptr::Unique<(.+)>\) as \*const (.+) \(BoxDerefTransmute\)", text):
            require(m[2] == m[3] and self.projection(m[1])[2] == f"Box<{m[2]}>", text)
            ty = self.ty(dest)
            return f".Cast .BoxDerefTransmute (.Copy ⟨{int(m[1][1:])}, #[.Field 0 {ty}]⟩) {ty}"
        if m := re.fullmatch(r"(.+) as (.+) \((PtrToPtr|Transmute|PointerExposeProvenance|PointerWithExposedProvenance)\)", text):
            require(m[2] == dest, text)
            return f".Cast .{m[3]} {self.operand(m[1])} {self.ty(dest)}"
        if m := re.fullmatch(REF, text):
            return f".Ref .Erased {'(.Mut .Default)' if m[1] else '.Shared'} {self.place(m[2])}"
        if m := re.fullmatch(r"(.+) as (.+) \((IntToInt|FloatToInt|FloatToFloat|IntToFloat|PointerCoercion\(Unsize, Implicit\))\)", text):
            kind = "." + m[3] if m[3].isalpha() else "(.PointerCoercion .Unsize .Implicit)"
            return f".Cast {kind} {self.operand(m[1])} {self.ty(m[2])}"
        if m := re.fullmatch(COROUTINE, text):
            require(re.fullmatch(FRAME, dest) and dest in self.closures, dest)
            return self.aggregate(f"(.Coroutine {self.closures[dest][0]} #[])",
                                  [f.split(": ", 1)[1] for f in items(m[1] or "")])
        if self.async_crate and dest == "ResumeTy" and (m := re.fullmatch(r"ResumeTy\((.+)\)", text)):
            return self.aggregate(f"(.Adt {self.adts[dest]} 0 #[] none none)", [m[1]])
        if record := self.record(dest):
            name, actual, arities, _ = record
            base = name + ("::<" + ", ".join(actual) + ">" if actual else "")
            if text.startswith(base):
                tail = text[len(base):]
                info = self.records[name]
                if "fields" in info:
                    require(tail.startswith(" { ") and tail.endswith(" }"), text)
                    fields = [field.split(": ", 1) for field in items(tail[3:-2])]
                    require([f[0] for f in fields] == list(info["fields"]), text)
                    tag, values = 0, [f[1] for f in fields]
                else:
                    m = re.fullmatch(r"::(\w+)(?:\((.*)\))?", tail)
                    require(m, text)
                    tag, values = self.variants[name].index(m[1]), items(m[2] or "")
                require(len(values) == arities[tag], text)
                args = array(f".Type {self.ty(t)}" for t in actual)
                return self.aggregate(f"(.Adt {self.adts[name]} {tag} #{args} none none)", values)
        if m := re.fullmatch(r"(Option|Result)::<(.+)>::(\w+)(?:\((.*)\))?", text):
            require(dest == f"{m[1]}<{m[2]}>", text)
            tag = VARIANTS[m[1]].index(m[3])
            args = array(f".Type {self.ty(t)}" for t in items(m[2]))
            fields = items(m[4] or "")
            require(len(fields) == (0 if m[3] == "None" else 1), text)
            return self.aggregate(f"(.Adt {self.adts[m[1]]} {tag} #{args} none none)", fields)
        if m := re.fullmatch(rf"{RANGE}::<({INT}|usize|isize)> \{{ start: (.+), end: (.+) \}}", text):
            kind = f"(.Adt {self.adts['Range']} 0 #[.Type {self.ty(m[1])}] none none)"
            return self.aggregate(kind, m.group(2, 3))
        if m := re.fullmatch(rf"({CLOSURE}) \{{ (.*) \}}", text):
            return self.aggregate(f"(.Closure {self.closures[m[1]][0]} #[])",
                                  [f.split(": ", 1)[1] for f in items(m[2])])
        if text.startswith("[") and text.endswith("]"):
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
        return f".Use {self.operand(text)} .Yes"

    def callee(self, name):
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
        if m := re.fullmatch(r"Box::<(.+)>::new", name):
            return f".boxNew {self.ty(m[1])}"
        if m := re.fullmatch(rf"std::mem::drop::<Box<({SCALAR})>>", name):
            return f".boxDrop {self.ty(m[1])}"
        if m := re.fullmatch(r"core::str::<impl str>::(as_bytes|len)", name):
            return ".strBytes" if m[1] == "as_bytes" else ".strLen"
        if m := re.fullmatch(r"(?:core|std)::ptr::(copy_nonoverlapping|copy|write_bytes|read|write|swap|replace)::<.+>", name):
            return f'.memory "{m[1]}"'
        if m := re.fullmatch(r"(?:core|std)::mem::(swap|replace|forget)::<.+>", name):
            return f'.memory "mem_{m[1]}"'
        if name in ("assert_unchecked", "std::hint::assert_unchecked", "core::hint::assert_unchecked"):
            return '.memory "assume"'
        if m := re.fullmatch(r"(?:core|std)::ptr::(const|mut)_ptr::<impl \*\1 .+>::(\w+)(?:::<.+>)?", name):
            if m[2] in ("read", "write", "write_bytes", "swap", "replace",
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
        if m := re.fullmatch(r"<(\w+(?:<.+>)?) as (\w+)>::(\w+)", name):
            ty, trait, method = m.groups()
            if trait in self.traits:
                spec = self.traits[trait]
                slot = spec["methods"].index(method)
                if ty in self.params:
                    w = len(self.params) + len(self.methods) + self.bounds.index((ty, trait))
                    return f'.method {w} {spec["id"]} {slot}'
                symbols, args = self.instance(ty, trait)
                return f".direct {symbols[slot]} " + array(map(str, args))
        for i, method in enumerate(self.methods, len(self.params)):
            if method["name"] == name:
                return f".method {i} {method['trait']} {method['slot']}"
        if m := re.fullmatch(rf"<({INT}|usize|isize) as From<({INT}|usize|isize)>>::from", name):
            return f".intFrom {self.ty(m[2])} {self.ty(m[1])}"
        if re.fullmatch(rf"<{RANGE}<({INT}|usize|isize)> as IntoIterator>::into_iter", name):
            return ".intoIter"
        if m := re.fullmatch(rf"<{RANGE}<({INT}|usize|isize)> as Iterator>::next", name):
            return f".rangeNext {self.ty(m[1])}"
        if m := re.fullmatch(rf"<({CLOSURE}) as (Fn|FnMut|FnOnce)<.*>>::(\w+)", name):
            method, prefix = {"Fn": ("call", "&"), "FnMut": ("call_mut", "&mut "),
                              "FnOnce": ("call_once", "")}[m[2]]
            index = self.closures[m[1]][0]
            _, slots, _ = list(self.functions.values())[index]
            require(m[3] == method and slots[1] == prefix + m[1], f"closure receiver mismatch: {name}")
            return f".closure {index}"
        m = re.fullmatch(r"(\w+)(?:::<(.+)>)?", name)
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

    def resolve_import(self, name, dest, args):
        """Require a real body and compare its instantiated signature at the call."""
        binding = self.metadata.get("imports", {}).get(name)
        if binding is None:
            return name
        require(name.split("::<", 1)[0] not in self.functions, f"cannot override local item {name}")
        m = re.fullmatch(r"(\w+)(?:::<(.+)>)?", binding)
        require(m and m[1] in self.functions, f"missing library body {binding}")
        count, slots, _ = self.functions[m[1]]
        formals = self.metadata.get(m[1], {}).get("types", [])
        actuals = items(m[2] or "")
        require(len(formals) == len(actuals) and count == len(args), f"bad signature for {name}")
        subst = dict(zip(formals, actuals))
        types = [self.projection(dest)[2]]
        for a in args:
            if a.startswith(("copy ", "move ")):
                types.append(self.projection(a[5:])[2])
            else:
                types.append("()" if a == "const ()" else self.scalar(a)[0])
        for i, ty in enumerate(types):
            expected = re.sub(r"\b\w+\b", lambda t: subst.get(t[0], t[0]), slots[i])
            require(ty == expected, f"{name} slot {i}: expected {expected}, got {ty}")
        return binding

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
        if m := re.fullmatch(r"(.+?) = ((?:copy|move) _\d+|<.+>::\w+|[\w:]+(?:<.+>(?:::\w+)?)?)\((.*)\) -> "
                             r"(?:\[return: bb(\d+), (unwind[^\]]*)\]|(unwind .+|bb\d+))", text):
            actual = items(m[3])
            if m[2].startswith(("copy ", "move ")):
                fn = self.operand(m[2])
            else:
                fn = self.function_item(self.resolve_import(m[2], m[1], actual))
            args = array(f"⟨⟨0⟩, {self.operand(a)}⟩" for a in actual)
            target = f"(some {m[4]})" if m[4] else "none"
            return (f".Call {fn} #{args} {self.place(m[1])} "
                    f"{target} {self.unwind(m[5] or m[6])} .Normal ⟨0⟩")
        raise ValueError(f"unsupported terminator {text}")

    def block(self, code, cleanup):
        require(code, "empty basic block")
        stmts = []
        for line in code[:-1]:
            if m := re.fullmatch(r"(StorageLive|StorageDead)\(_(\d+)\)", line):
                require(int(m[2]) in self.slots, line)
                stmts.append(f"⟨⟨⟨0⟩, 0⟩, .{m[1]} {m[2]}⟩")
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
        end = self.terminator(code[-1])
        return f"⟨#{array(stmts)},\n    ⟨⟨⟨0⟩, 0⟩, {end}⟩, {str(cleanup).lower()}⟩"

    def initializer(self, pointee, value):
        def bits(text, ty):
            actual, n, _ = self.scalar(text)
            require(actual == ty, "promotion element type mismatch")
            return str(n)

        if not (decl := re.fullmatch(ARRAY, pointee)):
            return ".scalar " + bits(value, pointee)
        if isinstance(value, bytes):
            return ".array " + array(map(str, value))
        require(value.startswith("[") and value.endswith("]"), value)
        if rep := re.fullmatch(ARRAY, value):
            require(decl[2] == rep[2], value)
            return ".repeat " + bits(rep[1], decl[1])
        values = items(value[1:-1])
        require(len(values) == int(decl[2]), value)
        return ".array " + array(bits(s, decl[1]) for s in values)

    def emit(self, name):
        require(TASK not in self.slots.values(), "opaque task context by value")
        for w, (ty, trait) in enumerate(self.bounds, len(self.params) + len(self.methods)):
            spec = self.traits[trait]
            decl = f'.bound {w} {self.params.index(ty)} {spec["id"]} {len(spec["methods"])}'
            self.types[("bound", ty, trait)] = (len(self.types), decl)
        slots = array(str(self.ty(self.slots[i])) for i in range(len(self.slots)))
        blocks = ",\n   ".join(self.block(*self.blocks[i]) for i in range(len(self.blocks)))
        data = []
        for pointee, value in self.allocations:
            data.append(f"⟨{self.ty(pointee)}, {self.initializer(pointee, value)}⟩")
        for index, box, payload, ancestors in self.boxes:
            self.ancestors = ancestors
            # Existing entries resolve recursive edges immediately.
            self.types[box] = (index, f".boxed {self.ty(payload)}")
        types = array(ty for _, ty in self.types.values())
        return (f"def input_{self.ids[name]} : Rust.MIR.Function :=\n"
                f'  ⟨"{name}", {len(self.params) + len(self.methods) + len(self.bounds)}, #{types},\n'
                f"   ⟨.Runtime .Optimized, {self.argc}, none, #{slots}, #[\n   {blocks}]⟩, #{array(data)}⟩")


def erase_lifetimes(text, metadata):
    # Erase leading lifetime arguments on declared nominal types only.
    for key in metadata.get("adts", {}):
        text = re.sub(rf"\b({re.escape(key)}(?:::)?)<(?:'_, )+", r"\1<", text)
        text = re.sub(rf"\b{re.escape(key)}(?:::)?<'_(?:, '_)*>", key, text)
    return text


def source(text, metadata):
    text, data = promotions(text)
    saved = {}
    functions = declarations(text, saved, metadata)
    require(all(name in functions for name, _ in data), "promotion outside function")
    metadata = metadata | check_traits(metadata, functions)
    require(set(metadata) - {"adts", "imports", "traits"} <= set(functions), "metadata for missing function")
    for name in functions:
        if name.startswith("Inherent::"):
            params = metadata["adts"][name.split("::")[1]].get("types", [])
            config = metadata[name]
            metadata[name] = config | {"types": params + config.get("types", [])}
    ids = {name: i for i, name in enumerate(functions)}
    closures = closure_info(functions, saved)
    out = ["import Rust\nnamespace RustMir"]
    for name in functions:
        allocs = sorted((i, value) for (owner, i), value in data.items() if owner == name)
        require([i for i, _ in allocs] == list(range(len(allocs))), "missing promotion")
        out.append(Reader(ids, closures, metadata, name, functions, [v for _, v in allocs]).emit(name))
    inputs = array(f"input_{i}" for i in range(len(functions)))
    out.append(f"def source : Rust.MIR.Crate := #{inputs}\nend RustMir\n")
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
