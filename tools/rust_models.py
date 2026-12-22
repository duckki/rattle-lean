# Local: Resolve library bodies absent from rustc 1.100.1 runtime MIR.
"""Link the checked-in Rust models as ordinary, polymorphic MIR functions."""

from functools import lru_cache
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]


@lru_cache(maxsize=None)
def compile_model(name):
    # Compile repository sources only. A model guards capacity overflow
    # explicitly, independently of the caller's overflow-checks setting.
    version = (ROOT / "tests/rust/rust-toolchain").read_text().strip()
    with tempfile.TemporaryDirectory() as tmp:
        mir = Path(tmp) / "library.mir"
        subprocess.run(["rustup", "run", version, "rustc", "--crate-type=lib",
                        "--edition=2021", "--emit=mir", "-C", "overflow-checks=no",
                        ROOT / f"tools/rust/{name}.rs", "-o", mir], check=True)
        return mir.read_text()


VEC_TYPES = {
    "Vec": {"types": ["T"], "drop": True,
            "fields": {"data": "*mut T", "len": "usize", "cap": "usize"}},
    "RattleVecAllocation": {"drop": True, "fields": {"data": "*mut u8", "bytes": "usize"}},
}

ITER_TYPE = {
    "RattleVecIter": {"types": ["T"], "drop": True,
                      "fields": {"data": "*mut T", "start": "usize", "end": "usize", "cap": "usize"}},
}

VEC_METHODS = {
    "new", "with_capacity", "len", "capacity", "is_empty", "as_ptr", "as_mut_ptr",
    "as_slice", "as_mut_slice", "reserve", "reserve_exact", "shrink_to_fit",
    "push", "pop", "truncate", "clear", "insert", "remove", "swap_remove", "append",
}


STRING_METHODS = {
    "new", "with_capacity", "len", "capacity", "is_empty", "push", "push_str",
    "clear", "truncate", "pop", "as_bytes", "into_bytes", "as_str", "reserve", "reserve_exact",
}

STRING_TRAITS = {
    "<String as Default>::default": "new",
    "<String as From<&str>>::from": "from",
    "<String as Clone>::clone": "clone",
    "<String as ToString>::to_string": "clone",
    "<str as ToString>::to_string": "from",
    "<str as ToOwned>::to_owned": "from",
    "<String as Deref>::deref": "as_str",
    "<String as Add<&str>>::add": "add",
    "<String as AddAssign<&str>>::add_assign": "push_str",
    "<String as Index<RangeFull>>::index": "full",
    "<String as Index<std::ops::Range<usize>>>::index": "range",
    "<String as Index<Range<usize>>>::index": "range",
}


def binding(name):
    if name in STRING_TRAITS:
        return "rattle_string_" + STRING_TRAITS[name]
    if name.startswith("String::") and name[8:] in STRING_METHODS:
        return "rattle_string_" + name[8:]
    if m := re.fullmatch(r"<(.+) as Iterator>::collect::<Vec<(.+)>>", name):
        return f"rattle_vec_collect::<{m[2]}, {m[1]}>"
    if m := re.fullmatch(r"<Vec<(.+)> as IntoIterator>::into_iter", name):
        return f"rattle_vec_into_iter::<{m[1]}>"
    if m := re.fullmatch(r"<RattleVecIter<(.+)> as (Iterator|DoubleEndedIterator|ExactSizeIterator)>::(\w+)", name):
        op = {("Iterator", "next"): "next", ("DoubleEndedIterator", "next_back"): "next_back",
              ("ExactSizeIterator", "len"): "iter_len"}.get((m[2], m[3]))
        if op:
            return f"rattle_vec_{op}::<{m[1]}>"
    if m := re.fullmatch(r"RattleVecIter::<(.+)>::as_slice", name):
        return f"rattle_vec_remaining::<{m[1]}>"
    if m := re.fullmatch(r"std::boxed::box_assume_init_into_vec_unsafe::<(.+), (\w+)>", name):
        return f"rattle_vec_from_box::<{m[1]}, {m[2]}>"
    if m := re.fullmatch(r"Vec::<(.+)>::(\w+)", name):
        if m[2] in VEC_METHODS:
            return f"rattle_vec_{m[2]}::<{m[1]}>"
    if m := re.fullmatch(r"<Vec<(.+)> as (Index<usize>|IndexMut<usize>|Deref|DerefMut|Default)>::(\w+)", name):
        method = {("Deref", "deref"): "as_slice", ("DerefMut", "deref_mut"): "as_mut_slice",
                  ("Index<usize>", "index"): "index", ("IndexMut<usize>", "index_mut"): "index_mut",
                  ("Default", "default"): "new"}.get((m[2], m[3]))
        if method:
            return f"rattle_vec_{method}::<{m[1]}>"
    if m := re.fullmatch(r"<&(mut )?Vec<(.+)> as IntoIterator>::into_iter", name):
        return f"rattle_vec_iter{'_mut' if m[1] else ''}::<{m[2]}>"
    if m := re.fullmatch(r"<Vec<(.+)> as From<\[\1; (\w+)\]>>::from", name):
        return f"rattle_vec_from_array::<{m[1]}, {m[2]}>"
    if m := re.fullmatch(r"(?:std|alloc)::vec::from_elem::<(bool|char|[iu](?:size|8|16|32|64|128)|f32|f64)>", name):
        return f"rattle_vec_from_elem::<{m[1]}>"
    return None


def calls(function):
    for code, _ in function[2].values():
        if code and (m := re.match(r"(?:.+? = |tailcall )(.+?)\((?=\)|copy |move |const )", code[-1])):
            yield m[1]


def dependencies(library, needed):
    pending = list(needed)
    while pending:
        name = pending.pop()
        for call in calls(library[name]):
            symbol = call.split("::<", 1)[0]
            if symbol in library and symbol not in needed:
                needed.add(symbol)
                pending.append(symbol)
    return {name: fn for name, fn in library.items() if name in needed}


def link(functions, metadata, declarations):
    """Keep input IDs stable and link only the transitive body dependencies."""
    adts = metadata.get("adts", {})
    slots = [t for _, locals_, _ in functions.values() for t in locals_.values()]
    consumes = any("RattleVecIter<" in t for t in slots)
    strings = "String" not in adts and any(re.search(r"\bString\b", t) for t in slots)
    if "Vec" in adts or not (strings or consumes or any(re.search(r"\bVec<", t) for t in slots)):
        return metadata, set()
    bounded = "IntoIterator" in metadata.get("traits", {})
    records = VEC_TYPES | ITER_TYPE if consumes or bounded else VEC_TYPES
    if strings:
        records = records | {"String": {"fields": {"bytes": "Vec<u8>"}}}
    library = declarations(compile_model("string" if strings else "vec"), metadata={"adts": records})
    if (library.keys() & (functions.keys() | metadata.keys()) or records.keys() & adts.keys()
            or {"rattle_map_bytes", "rattle_unmap_bytes"} & functions.keys()):
        raise ValueError("library name conflict in Vec model")
    needed = {"Drop::Vec", "Drop::RattleVecAllocation"}
    if bounded:
        needed.update({"rattle_vec_into_iter", "rattle_vec_iter", "rattle_vec_iter_mut"})
    if consumes or bounded:
        # Iterator dispatch can use next through a generic witness even
        # when no call site spells out the concrete method name.
        needed.update({"Drop::RattleVecIter", "rattle_vec_next"})
    for fn in functions.values():
        for call in calls(fn):
            if target := binding(call):
                symbol = target.split("::<", 1)[0]
                if symbol in library:
                    needed.add(symbol)
    linked = dependencies(library, needed)
    functions.update(linked)
    types = {name: {"types": ["T"]} for name in linked if name.startswith("rattle_vec_")}
    for constructor in ("rattle_vec_from_array", "rattle_vec_from_box"):
        if constructor in types:
            types[constructor] = {"types": ["T", "const N: usize"]}
    if "rattle_vec_collect" in types:
        types["rattle_vec_collect"] = {"types": ["T", "I"], "bounds": {"I": ["Iterator"]},
                                       "bindings": {"I": {"Iterator": {"Item": "T"}}}}
    return metadata | types | {"adts": adts | records}, needed


ITER_ADAPTERS = {
    "zip": "Zip", "chain": "Chain", "enumerate": "Enumerate", "take": "Take", "skip": "Skip",
    "flatten": "Flatten", "flat_map": "FlatMap",
}
ITER_CONSUMERS = {"count", "last", "nth"}
ITER_CALL = r"<(.+) as Iterator>::(\w+)(?:::<(.+)>)?"
ITER_RECORDS = {
    "Zip": {"types": ["I", "J"], "fields": {"left": "I", "right": "J"}},
    "Chain": {"types": ["I", "J"], "fields": {"left": "Option<I>", "right": "J"}},
    "Enumerate": {"types": ["I"], "fields": {"iter": "I", "index": "usize"}},
    "Take": {"types": ["I"], "fields": {"iter": "I", "remaining": "usize"}},
    "Skip": {"types": ["I"], "fields": {"iter": "I", "remaining": "usize"}},
    "RattleFlatten": {"types": ["I", "J"], "fields": {"outer": "Option<I>", "inner": "Option<J>"}},
}


def iter_config(name):
    if name in ("zip", "chain"):
        return {"types": ["I", "C"], "bounds": {"C": ["IntoIterator"]}}
    if name == "flat_map":
        return {"types": ["I", "F", "J"]}
    if name == "flatten":
        return {"types": ["I", "J"]}
    if name in ITER_ADAPTERS:
        return {"types": ["I"]}
    params = {"zip_next": ["I", "J"], "chain_next": ["I", "J"],
              "flatten_next": ["I", "C", "J"]}.get(name, ["I"])
    return {"types": params, "bounds": {p: ["IntoIterator" if p == "C" else "Iterator"] for p in params}}


def link_iterators(functions, metadata, declarations):
    """A next method may only be reached through a generic iterator witness."""
    methods = {m[2] for fn in functions.values() for call in calls(fn)
               if (m := re.fullmatch(ITER_CALL, call)) and m[2] in ITER_ADAPTERS.keys() | ITER_CONSUMERS}
    adts = metadata.get("adts", {})
    kinds = {op for op, kind in ITER_ADAPTERS.items() if op in methods or (kind not in adts and any(
        re.search(rf"\b{kind}<", t) for _, slots, _ in functions.values() for t in slots.values()))}
    if not methods and not kinds:
        return metadata, set()
    if "flat_map" in kinds:
        kinds.add("flatten")
        methods.add("flatten")
    if "skip" in kinds:
        methods.add("nth")
    names = {ITER_ADAPTERS[op] for op in kinds}
    if names & {"FlatMap", "Flatten"}:
        names.add("RattleFlatten")
    records = {k: v for k, v in ITER_RECORDS.items() if k in names}
    methods.update(op + "_next" for op in kinds if op != "flat_map")
    configs = {"rattle_" + op: iter_config(op) for op in methods}
    if names & adts.keys() or configs.keys() & (functions.keys() | metadata.keys()):
        raise ValueError("library name conflict in iterator model")
    model = declarations(compile_model("iter"), metadata={"adts": records})
    functions.update({name: fn for name, fn in model.items() if name in configs})
    return metadata | configs | {"adts": adts | records}, set(configs)


OPTION_BODIES = {
    "unwrap": "require_value", "unwrap_or": "unwrap_value", "take": "take_value",
    "as_ref": "option_ref", "as_mut": "rattle_option_as_mut", "replace": "rattle_option_replace",
    "is_some": "rattle_option_is_some", "is_none": "rattle_option_is_none",
}
RESULT_BODIES = {
    "ok": "result_ok", "unwrap_or": "result_default", "err": "rattle_result_err",
    "is_ok": "rattle_result_is_ok", "is_err": "rattle_result_is_err",
    "as_ref": "rattle_result_as_ref", "as_mut": "rattle_result_as_mut",
}


def view_binding(name):
    if m := re.fullmatch(r"(Option|Result)::<(.+)>::(\w+)", name):
        bodies = OPTION_BODIES if m[1] == "Option" else RESULT_BODIES
        if m[3] in bodies:
            return f"{bodies[m[3]]}::<{m[2]}>"
    if m := re.fullmatch(r"Option::<(.+)>::ok_or::<(.+)>", name):
        return f"rattle_option_ok_or::<{m[1]}, {m[2]}>"
    if m := re.fullmatch(r"core::slice::<impl \[(.+)\]>::(\w+)(?:::<(.+)>)?", name):
        elem, op, index = m.groups()
        if op in ("get", "get_mut") and index in ("usize", "std::ops::Range<usize>"):
            suffix = "_mut" if op == "get_mut" else ""
            kind = "" if index == "usize" else "_range"
            return f"rattle_get{kind}{suffix}::<{elem}>"
        if not index and op in ("first", "first_mut", "last", "last_mut", "split_at", "split_at_mut", "copy_from_slice"):
            return f"rattle_{'last_ref' if op == 'last' else op}::<{elem}>"
    if m := re.fullmatch(r"<\[(.+)\] as Index(Mut)?<std::ops::Range<usize>>>::index(_mut)?", name):
        if bool(m[2]) != bool(m[3]):
            raise ValueError(f"inconsistent slice index method {name}")
        params = re.fullmatch(r"(.+); (\w+)", m[1])
        types = f"{params[1]}, {params[2]}" if params else m[1]
        return f"rattle_{'array_' if params else ''}range{m[3] or ''}::<{types}>"
    return None


def link_views(functions, metadata, declarations, import_binding):
    imports = metadata.get("imports", {})
    needed = {target.split("::<", 1)[0] for fn in functions.values() for call in calls(fn)
              if (target := view_binding(call)) and import_binding(imports, call) is None}
    if not needed:
        return metadata, set()
    library = declarations(compile_model("views"))
    linked = dependencies(library, needed)
    if linked.keys() & (metadata.keys() | functions.keys()):
        raise ValueError("library name conflict in slice, Option or Result model")
    functions.update(linked)
    configs = {}
    for name in linked:
        params = ["T"]
        if name.startswith("rattle_array_"):
            params.append("const N: usize")
        if name in RESULT_BODIES.values() or name == "rattle_option_ok_or":
            params.append("E")
        configs[name] = {"types": params}
    return metadata | configs, set(linked)
