# Local: Check deterministic capture, compiler diagnostics and Lean validation.
"""Run from the repository root with make rust-import-check."""
import json
import subprocess
import tempfile
from pathlib import Path

from check_rust_mir import EXPORTER, FIXTURES, ROOT, RUSTC, run


def capture(stem, roots, out):
    path = FIXTURES / f"{stem}.rs"
    raw = run(EXPORTER, path, *roots)
    if raw != run(EXPORTER, path, *roots):
        raise ValueError(f"nondeterministic export for {stem}")
    (out / f"{stem}.json").write_text(raw)
    return json.loads(raw)


def rejected_exports(out):
    invalid = out / "invalid.rs"
    invalid.write_text("pub fn invalid<T>(x: T) -> T { false }\n")
    empty = out / "empty.rs"
    empty.write_text("pub const N: usize = 5;\n")
    core = FIXTURES / "core.rs"
    cases = [
        (empty, [], "empty MIR export"),
        (core, ["missing"], "missing function"),
        (core, ["identity", "identity"], "duplicate root"),
        (core, ["use_identity"], "unresolved function"),
        (core, ["identity", "--library", core], "duplicate function"),
        (core, ["--model", "absent"], "unknown model"),
        (FIXTURES / "open.rs", ["first", "apply"], "unbound trait"),
        (core, ["--open", "--model", "iter"], "does not link"),
        (FIXTURES / "open.rs", ["format_values"], "unsupported external type"),
        (invalid, ["invalid"], "E0308"),
    ]
    for i, (config, reason) in enumerate([
        ({"types": []}, "unknown field"),
        ({"traits": {"A": 19, "B": 19}}, "duplicate trait ID"),
        ({"traits": {"A": 1010}}, "duplicate trait ID"),
        ({"imports": {"identity": "twice"}}, "shadows local function"),
        ({"coroutineDrops": ["missing"]}, "missing coroutine"),
        ({"cancelOrder": {"carry::{closure#0}": [[2, 1, 1], [3, 1, 0]]}}, "invalid cancellation order"),
    ]):
        binding = out / f"bad-binding-{i}.json"
        binding.write_text(json.dumps(config))
        path = FIXTURES / "suspend.rs" if "cancelOrder" in config else core
        cases.append((path, ["--bindings", binding], reason))
    for path, roots, reason in cases:
        p = subprocess.run([EXPORTER, path, *roots],
                           capture_output=True, text=True, cwd=ROOT)
        if not p.returncode or p.stdout or reason not in p.stderr:
            raise ValueError(f"expected atomic failure for {roots}: {p}")
    return len(cases)


def rejected_inputs(out, core, patterns, control, wide):
    # Mutate one reference or tag at a time in an otherwise genuine document.
    identity = "functions.0.item."
    first = identity + "body.basicBlocks.0.statements.0."
    second = "functions.1.item.body.basicBlocks."
    call = second + "0.terminator.kind.Call."
    adt = {"Adt": {"definition": 2, "variant": 0, "arguments": [],
                   "userType": None, "activeField": None}}
    cases = [
        (core, "schema", "v0", "unsupported MIR schema"),
        (core, "compiler", "unknown", "compiler"),
        (core, "target", "", "target"),
        (core, "helpers", [{"lazyNext": ["map", 2]}], "function index"),
        (core, "functions.0.extra", 0, "unexpected fields"),
        (core, identity + "body.phase", "Built", "phase"),
        (core, identity + "name", "twice", "duplicate"),
        (core, identity + "body.argumentCount", 2, "invalid runtime"),
        (core, identity + "body.spreadArgument", 0, "spread argument"),
        (core, identity + "types.0", {"fnPtr": {"parameters": [2], "result": 0}}, "type index"),
        (core, identity + "types.0", {"fnDef": {"fn": {"closure": {"body": 3, "args": []}}}}, "function index"),
        (core, identity + "types.0", {"methodParams": {"own": [1]}}, "method parameters"),
        (core, identity + "types.0", {"aggregate": {"kind": "option", "args": []}}, "aggregate arity"),
        (core, identity + "types.0", {"aggregate": {"kind": "result", "args": [0]}}, "aggregate arity"),
        (core, identity + "types.0", {"aggregate": {"kind": "never", "args": [0]}}, "aggregate arity"),
        (core, identity + "types.0", "borrowFamily", "borrow metadata"),
        (core, identity + "types.0", "borrowShared", "borrow metadata"),
        (core, identity + "types.0", "borrowMarker", "borrow metadata"),
        (core, identity + "types.0", {"borrowAllocated": {"pointee": 0, "allocator": 0}}, "borrow metadata"),
        (core, identity + "types.0", {"borrowUnion": {"fields": [1]}}, "borrow metadata"),
        (core, identity + "types.0", {"repeatLengths": {"counts": [2]}}, "borrow metadata"),
        (core, identity + "types.0", {"associated": {"witness": 1, "slot": 0}}, "associated type"),
        (core, identity + "types.0.param.index", 8, "binder"),
        (core, identity + "body.locals.0", 9, "type index"),
        (core, first + "kind.Assign.destination.localId", 9, "runtime"),
        (core, first + "sourceInfo.span.id", 99, "span index"),
        (core, first + "sourceInfo.scope", 5, "scope"),
        (core, first + "kind.Assign.value", {"unknown": 0}, ""),
        (core | {"helpers": ["dropValue"]}, first + "kind.Assign.value",
         {"Aggregate": {"kind": adt, "operands": []}}, "overlaps function index"),
        (core, "functions.1.bounds.3", {"copy": 0}, "Add"),
        (core, call + "target", 2, "target"),
        (core, second + "1.cleanup", True, "cleanup"),
        (core, call + "arguments", [], "signature"),
        (core, "functions.1.item.types.2.fnDef.fn.method.witness", 5, "witness"),
        (core, "functions.1.item.types.2.fnDef.fn.method.slot", 1, "witness"),
        (core, "functions.1.item.types.2.fnDef.fn.method.own", [15], "type index"),
        (core, call + "unwind", "abort", ""),
        (wide, "functions.0.binders.1.kind", "scalar", "invalid binder"),
        (wide, identity + "types.3", "bool", "missing high word"),
        (patterns, identity + "types.3.arrayParam.element", 99, "type index"),
        (patterns, identity + "types.3.arrayParam.length", 0, "const binder"),
        (patterns, "functions.0.binders.1.name", "T", "duplicate binder"),
        (patterns, first + "kind.Assign.value.Repeat.count", 0, "repeat"),
        (control, identity + "types.1.fnDef.fn.direct.body", 100, "function index"),
        (control, second + "0.terminator.kind.Assert.target", 999, "target"),
    ]
    args = []
    for i, (original, path, value, reason) in enumerate(cases):
        data = json.loads(json.dumps(original))
        *keys, last = [int(k) if k.isdigit() else k for k in path.split(".")]
        obj = data
        for k in keys:
            obj = obj[k]
        obj[last] = value
        file = out / f"invalid-{i}.json"
        file.write_text(json.dumps(data))
        args.extend([file, reason])
    return args


def check_identities(out):
    # A dependency can use a standard type's name for an unrelated layout.
    other = out / "other.rs"
    other.write_text("pub struct Option<T>(pub T, pub T);\n")
    lib = out / "libother.rlib"
    run(*RUSTC, "--crate-type=rlib", other, "-o", lib)
    client = out / "client.rs"
    client.write_text("pub fn id(x: other::Option<u32>) -> other::Option<u32> { x }\n")
    cmd = [EXPORTER, client, "--extern", f"other={lib}"]
    doc = json.loads(run(*cmd, "--open"))
    types = doc["bodies"][0]["types"]
    if not any(t.get("shape", {}).get("aggregate", {}).get("kind") ==
               {"adt": {"name": "other::Option", "arities": [2]}} for t in types):
        raise ValueError("lost the two-field dependency layout")
    result = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    if not result.returncode or result.stdout or "unsupported external type other::Option" not in result.stderr:
        raise ValueError("unbound dependency selected a standard library model")

    # The compiler identity of target coincides with a different linked slot.
    calls = out / "calls.rs"
    calls.write_text("""#[inline(never)] pub fn target(x: u32) -> u32 { x }
pub fn caller(x: u32) -> u32 { target(x) }
pub fn unused(x: u32) -> u32 { x }
pub fn decoy(_: u32) -> u32 { 42 }
""")
    (out / "calls.json").write_text(run(EXPORTER, calls))
    (out / "calls-open.json").write_text(run(EXPORTER, calls, "--open"))


def check_enum_tags(out):
    source = out / "tags.rs"
    source.write_text("""\
pub enum Ordinal { A, B, C }
pub enum Sparse { A = -3, B = 0, C = 21 }
#[repr(u16)]
pub enum Explicit { A = 17, B = 19 }
pub fn ordinary() -> Ordinal { Ordinal::B }
pub fn negative() -> Sparse { Sparse::A }
pub fn explicit() -> Explicit { Explicit::B }
""")
    expected = {
        "ordinary": {"adt": {"arities": [0, 0, 0], "name": "Ordinal"}},
        "negative": {"tagged": {"arities": [0, 0, 0], "name": "Sparse",
                                "tag": "i8", "values": [-3, 0, 21]}},
        "explicit": {"tagged": {"arities": [0, 0], "name": "Explicit",
                                "tag": "u16", "values": [17, 19]}},
    }
    bodies = json.loads(run(EXPORTER, source, "--open"))["bodies"]
    for body in bodies:
        kind = expected.pop(body["name"])
        if not any((t.get("shape") or {}).get("aggregate", {}).get("kind") == kind
                   for t in body["types"]):
            raise ValueError(f"lost fieldless discriminants in {body['name']}")
    if expected:
        raise ValueError(f"missing fieldless captures {list(expected)}")


def check_union_layouts(out):
    """Equal member tables need not have the same alignment or trailing padding."""
    source = out / "unions.rs"
    source.write_text("""\
#[repr(C)]
pub union Natural { pub bytes: [u8; 3], pub word: u16 }
#[repr(C, packed)]
pub union Packed { pub bytes: [u8; 3], pub word: u16 }
pub union Open<T: Copy> { pub left: T, pub byte: u8 }
pub fn natural() -> Natural { Natural { bytes: [0; 3] } }
pub fn packed() -> Packed { Packed { bytes: [0; 3] } }
pub fn generic<T: Copy>(x: T) -> Open<T> { Open { left: x } }
""")
    expected = {"natural": [4, 2], "packed": [3, 1], "generic": None}
    for body in json.loads(run(EXPORTER, source, "--open"))["bodies"]:
        result = body["types"][body["body"]["locals"][0]]
        if result.get("unionLayout") != expected.pop(body["name"]):
            raise ValueError(f"wrong or missing union layout in {body['name']}")
    if expected:
        raise ValueError(f"missing union captures {list(expected)}")


def check_opaque_call_boundary(out):
    """The same open call can observe distinct loan writebacks after linking."""
    library = out / "opaque_effect.rs"
    rlib = out / "libopaque_effect.rlib"
    client = out / "opaque_client.rs"
    client.write_text("""pub fn forward<'a>(left: &mut &'a mut u32, right: &mut &'a mut u32) {
    opaque_effect::update(left, right);
}

fn main() {
    let mut a = 1;
    let mut b = 2;
    let (mut left, mut right) = (&mut a, &mut b);
    forward(&mut left, &mut right);
    println!("{} {}", *left, *right);
}
""")
    program = out / "opaque_client"
    captures = []
    observed = []
    for implementation in ["let _ = (left, right);", "std::mem::swap(left, right);"]:
        library.write_text(
            "#[inline(never)]\npub fn update<'a>(left: &mut &'a mut u32, "
            f"right: &mut &'a mut u32) {{ {implementation} }}\n"
        )
        run(*RUSTC, "--edition=2021", "--crate-type=rlib", library, "-o", rlib)
        extern = ["--extern", f"opaque_effect={rlib}"]
        captures.append(json.loads(run(EXPORTER, client, "--open", "--crate-type=bin", *extern, "forward")))
        run(*RUSTC, "--edition=2021", client, *extern, "-o", program)
        observed.append(run(program).strip())
    if captures[0] != captures[1] or observed != ["1 2", "2 1"]:
        raise ValueError(f"expected identical open captures and distinct writebacks, got {observed}")


def check_lifetimes(out, stem, extensions, roots=()):
    """Lengthen the result lifetime and any matching borrow ascription."""
    capture(stem, roots, out)
    source = (FIXTURES / f"{stem}.rs").read_text()
    invalid = out / f"{stem}_too_long.rs"
    invalid.write_text(source.replace("&'r mut", "&'b mut"))
    result = subprocess.run(
        [*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=metadata", "--error-format=json",
         invalid, "-o", invalid.with_suffix(".rmeta")],
        capture_output=True, text=True, cwd=ROOT,
    )
    errors = [d["message"] for d in map(json.loads, result.stderr.splitlines())
              if d.get("level") == "error" and d.get("spans")]
    if not result.returncode or errors != ["lifetime may not live long enough"] * extensions:
        raise ValueError(f"expected lifetime extensions in {stem} to fail: {result.stderr}")


def check_cursor(out):
    capture("cursor", ["next"], out)
    result = subprocess.run(
        [*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=metadata", "--cfg=direct_cursor",
         FIXTURES / "cursor.rs", "-o", out / "direct_cursor.rmeta"],
        capture_output=True, text=True, cwd=ROOT,
    )
    if not result.returncode or "lifetime may not live long enough" not in result.stderr:
        raise ValueError(f"expected the direct cursor to fail its lifetime check: {result.stderr}")


def refcell_capture(source, *flags):
    capture = json.loads(run(EXPORTER, source, "--open", "--edition=2024", *flags))
    # Replay with runtime MIR and explicit call requirements.
    for body in capture["bodies"]:
        for ty in body["types"]:
            if ty["function"] is not None:
                ty["function"].pop("returnLender", None)
    return json.dumps(capture)


def check_refcell_guard(out):
    source = FIXTURES / "editions" / "refcell_guard.rs"
    result = subprocess.run(
        [*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=metadata", "--error-format=json",
         source, "-o", out / "refcell_guard.rmeta"],
        capture_output=True, text=True, cwd=ROOT,
    )
    errors = [d["code"]["code"] for d in map(json.loads, result.stderr.splitlines())
              if d["level"] == "error" and d["code"]]
    if not result.returncode or errors != ["E0597"]:
        raise ValueError(f"expected the 2021 tail guard to fail its lifetime check: {result.stderr}")
    word_dir = out / "refcell_word"
    word_dir.mkdir()
    for directory, fixture in (
        (out, source),
        (word_dir, FIXTURES / "editions" / "refcell_word.rs"),
    ):
        (directory / "refcell_guard.json").write_text(refcell_capture(fixture))
        proof = directory / "RefCellGuard.lean"
        proof.write_text((FIXTURES / "RefCellGuard.lean.in").read_text())
        subprocess.run(["lake", "env", "lean", proof], cwd=ROOT, check=True)
    print("Verified the reusable RefCell writer contracts for the u8 and u16 callers")


def check_refcell_readers(out):
    source = FIXTURES / "editions" / "refcell_readers.rs"
    (out / "refcell_readers.json").write_text(refcell_capture(source, "-Cpanic=abort"))
    proof = out / "RefCellReaders.lean"
    proof.write_text((FIXTURES / "RefCellReaders.lean.in").read_text())
    subprocess.run(["lake", "env", "lean", proof], cwd=ROOT, check=True)
    print("Verified RefCell writer attempts at two, one, and zero live readers")


def check_binding_storage(out):
    """Coroutine analysis can consume the early MIR before ordinary export."""
    path = out / "loop_storage.rs"
    path.write_text("""pub async fn collect(mut left: u32) {
    let one = 1u64;
    while left > 0 {
        let value = std::future::ready(left).await;
        std::hint::black_box(&value);
        left -= 1;
    }
    std::hint::black_box(&one);
}
""")
    original = json.loads(run(EXPORTER, path, "--open"))
    updated = json.loads(run(EXPORTER, path, "--open", "--binding-storage"))
    types = []
    for body in updated["bodies"]:
        for i in body.pop("renewedLocals", []):
            if i in body["mutableLocals"] or i <= body["body"]["argumentCount"]:
                raise ValueError(f"Unexpected renewed slot {body['name']} {i}")
            types.append(body["types"][body["body"]["locals"][i]]["display"])
    if original != updated or "u32" not in types or any("u64" in t for t in types):
        raise ValueError(f"Unexpected coroutine binding storage {types}")

    # Autoderef and trim create two &str results at the same source
    # location. They must match the two distinct call destinations.
    path = out / "method_storage.rs"
    path.write_text("""pub fn trimmed(lines: &[String], expected: &str) {
    for line in lines {
        assert_eq!(line.trim(), expected);
    }
}
""")
    original = json.loads(run(EXPORTER, path, "--open"))
    updated = json.loads(run(EXPORTER, path, "--open", "--binding-storage"))
    body, = updated["bodies"]
    renewed = body.pop("renewedLocals", [])
    slots = [body["types"][body["body"]["locals"][i]] for i in renewed]
    strings = [t for t in slots if t["display"] == "&'{erased} str"]
    if original != updated or len(strings) != 2:
        raise ValueError(f"Expected two renewed string slices, got {strings}")

    # The optimized range counter is a private scalar fragment of the
    # mutable iterator. Its temporary is marked immutable after inlining.
    path = out / "scalar_storage.rs"
    path.write_text("""pub fn count(n: i32) {
    for i in 0..n {
        std::hint::black_box(i);
    }
}
""")
    original = json.loads(run(EXPORTER, path, "--open", "-O"))
    updated = json.loads(run(EXPORTER, path, "--open", "--binding-storage", "-O"))
    body, = updated["bodies"]
    fragments = body.pop("mutableFragments", [])
    renewed = body.pop("renewedLocals", [])
    if original != updated or len(fragments) != 1:
        raise ValueError(f"Unexpected scalar replacement {fragments}")
    (i, fields), = fragments
    if (i <= body["body"]["argumentCount"] or fields != [0] or
            i in body["mutableLocals"] or i in renewed or
            body["types"][body["body"]["locals"][i]]["display"] != "i32"):
        raise ValueError(f"Unexpected iterator field {fragments}")

    # Range indexing inlines the slice constructor and can reuse its
    # raw data pointer as the named reference. The caller's outer
    # scalar must retain its original lifetime across iterations.
    path = out / "inlined_storage.rs"
    path.write_text("""pub fn windows(v: &Vec<u8>, z: &mut Vec<i32>, n: usize) {
    let anchor = std::hint::black_box(7_u64);
    for i in 0..n {
        std::hint::black_box(&anchor);
        z.extend(std::iter::repeat(0).take(i));
        let section = &v[i..n];
        std::hint::black_box(section.len());
        std::hint::black_box(&section[0]);
    }
}
""")
    original = json.loads(run(EXPORTER, path, "--open", "-O"))
    updated = json.loads(run(EXPORTER, path, "--open", "--binding-storage", "-O"))
    body, = updated["bodies"]
    body.pop("mutableFragments", None)
    renewed = body.pop("renewedLocals", [])
    slots = [body["types"][body["body"]["locals"][i]]["display"] for i in renewed]
    if (original != updated or len(set(renewed)) != len(renewed) or
            set(renewed).intersection(body["mutableLocals"]) or
            slots.count("*const [u8]") < 2 or "()" not in slots or "u64" in slots):
        raise ValueError(f"Unexpected inlined storage {slots}")


def open_captures(out):
    """Use the Lean decoder on all fixtures, including the native comparison drivers."""
    directory = out / "open"
    directory.mkdir()

    def export(name, path, *options):
        raw = run(EXPORTER, path, "--open", *options)
        (directory / f"{name}.json").write_text(raw)

    for source in sorted(FIXTURES.glob("*.rs")):
        flags = ["--crate-type=bin"] if source.stem.startswith("Compare") else []
        export(source.stem, source, *flags)
    for source in sorted((ROOT / "tools/rust").glob("*.rs")):
        export("lib_" + source.stem, source)
    source = FIXTURES / "open.rs"
    if run(EXPORTER, source, "--open") != (directory / "open.json").read_text():
        raise ValueError("nondeterministic open capture")
    export("pair", source, "pair")
    export("optimized", source, "--edition=2024", "-Cinstrument-coverage", "-O", "-Cpanic=abort")
    export("empty", out / "empty.rs")
    named = out / "named.rs"
    named.write_text('#![crate_name = "declared_name"]\npub fn value() -> u32 { 1 }\n')
    export("named", named, "value")
    # Keep a real upstream crate external, with a generic function reference.
    generic = FIXTURES / "generic.rs"
    executable = out / "native"
    run(*RUSTC, "--edition=2021", "--test", generic, "-o", executable)
    run(executable)
    lib = out / "libupstream.rlib"
    run(*RUSTC, "--edition=2015", "--crate-type=rlib", "--crate-name=upstream", generic, "-o", lib)
    client = out / "downstream.rs"
    client.write_text("pub fn call<T>(x: T) -> T { upstream::indirect(x) }\n")
    dependency = ["--extern", f"upstream={lib}", "-L", out]
    export("downstream", client, "--edition=2018", *dependency)
    export("transfers", source, "forward", "move_pair", "--cfg", "with_upstream", *dependency)
    export("field", FIXTURES / "borrow.rs", "field_write")
    export("echo", FIXTURES / "typing.rs", "read_echo")
    export("packed", FIXTURES / "typing.rs", "packed")
    export("unpacked", FIXTURES / "typing.rs", "unpacked")
    export("choose", FIXTURES / "typing.rs", "choose")
    export("slices", FIXTURES / "typing.rs", "read", "write")
    export("slice_refs", FIXTURES / "permissions.rs", "counters", "limits", "limit_at",
           "read_counter", "clear_counter", "port_slice")
    export("indexed", FIXTURES / "permissions.rs", "set_slot", "swap_slot", "set_then_get",
           "clear_ends", "changed_index")
    export("replace_counter", FIXTURES / "typing.rs", "replace_counter")
    (out / "replace_counter.json").write_text(run(EXPORTER, FIXTURES / "typing.rs", "replace_counter"))
    for entry in [
        "reset", "reset_field", "sample", "take_reading", "resample", "retry",
        "redirect", "replace_limit", "forward_cursor", "forward_port", "forward_queue",
        "counters", "limits", "limit_at", "read_counter", "clear_counter", "port_slice",
        "set_slot", "swap_slot", "set_then_get", "clear_ends", "changed_index",
        "set_panel", "forward_set", "leading", "set_first",
        "exchange_handles", "exchange_views", "exchange_nested", "exchange_read",
    ]:
        (out / f"{entry}.json").write_text(run(EXPORTER, FIXTURES / "permissions.rs", entry))
    capture("effects", [], out)
    capture("exchange_calls", ["replace_call", "swap_call", "replace_impl", "swap_impl"], out)
    capture("call_outcomes", [], out)
    for name, entries in [
        ("options", ["choose", "forward"]),
        ("terminal", ["stop", "terminal"]),
        ("continue", ["publish_then_check", "publish_forward"]),
        ("drop", ["Drop::Publish", "publish_on_drop", "-Cpanic=abort"]),
    ]:
        (out / f"call_{name}.json").write_text(run(EXPORTER, FIXTURES / "call_outcomes.rs", *entries))
    check_lifetimes(out, "lifetimes", 2)
    check_lifetimes(out, "boxed_references", 1)
    check_lifetimes(out, "recursive_reborrow", 3, ("pick",))
    recursive = FIXTURES / "recursive_reborrow.rs"
    (out / "recursive_box_move.json").write_text(run(EXPORTER, recursive, "pick_from"))
    (out / "recursive_box_forward.json").write_text(run(EXPORTER, recursive, "relay", "pick_after_call"))
    capture("drop_outcomes", ["Drop::PublishOutcome", "publish_outcome"], out)
    (out / "drop_pair.json").write_text(run(
        EXPORTER, FIXTURES / "drop_outcomes.rs", "Drop::Mark", "drop_pair", "-Cpanic=abort",
    ))
    outcome_test = out / "drop_outcomes"
    run(*RUSTC, "--edition=2021", "--test", FIXTURES / "drop_outcomes.rs", "-o", outcome_test)
    run(outcome_test)
    check_cursor(out)
    check_refcell_guard(out)
    check_refcell_readers(out)
    capture("permissions", ["indicator", "reading"], out)
    (out / "cell-effects.json").write_text(run(
        EXPORTER, FIXTURES / "permissions.rs", "hand_off", "rotate_ports", "test_lamps", "update_lamp",
    ))
    export("arguments", source, "pass", "nested", "endpoints", "array", "entries")
    export("raw_access", FIXTURES / "memory.rs", "flip")
    export("buffers", source, "buffer", "storage", "object", "nested_buffer", "slice_buffer")
    export("repeats", FIXTURES / "patterns.rs", "again", "splat")
    export("growing", source, "grow")
    for name in [
        "OpenBorrow", "OpenFields", "OpenReturned", "OpenProduct", "OpenSwitch",
        "OpenSlices", "OpenArguments", "Replace", "PlaceAccess", "LoopJoin", "Forwarding",
        "SliceReferences", "SliceUpdates", "IndexSelection", "Lifetimes", "Swap", "ExchangeCalls",
        "Calls", "Effects", "CallView", "Cursor", "BoxedReferences", "RecursiveReborrow", "CallOutcomes",
        "RecursiveBoxMove", "DropOutcomes",
    ]:
        proof = out / f"{name}.lean"
        proof.write_text((FIXTURES / f"{name}.lean.in").read_text())
        subprocess.run(["lake", "env", "lean", proof], cwd=ROOT, check=True)
    print("Checked open borrow coverage and entry safety for calls, returned references, "
          "product fields, switches and slice accesses")
    print("Checked open and linked mem::replace routes and linked entry safety")
    print("Checked exchange typing, registered callee contracts and linked Rattle no-fault proofs")
    print("Checked split, retained and correlated call effects, repeated receivers and typed field views")
    print("Checked nested lifetime shortening, rejected extensions, shared copies and Rattle entry safety")
    print("Checked the linked-list cursor's lifetime bound, lasting store and borrowed Box projection")
    print("Checked distinct result and stored-reference lifetimes through a borrowed Box")
    print("Checked Rattle loan guards and lifetime bounds for a selected field of a recursive Box")
    print("Checked optional results, diverging calls, unwind effects and destructor writeback")
    print("Checked destructor exit effects, product drop calls and whole recursive Box receiver moves")
    print("Checked borrow and typing proofs for place accesses, loop joins, transfers and slices")

    binding = out / "callable.json"
    binding.write_text(json.dumps({"traits": {"std::ops::FnOnce": 1007}}))
    (out / "apply.json").write_text(run(EXPORTER, source, "apply", "--bindings", binding))
    capture("generic", [], out)
    capture("assembly", [], out)
    (out / "recursive.json").write_text(run(EXPORTER, source, "walk", "raw", "count_pair"))
    test = out / "Open.lean"
    test.write_text((FIXTURES / "Open.lean.in").read_text())
    subprocess.run(["lake", "env", "lean", "--run", test, *sorted(directory.glob("*.json"))],
                   cwd=ROOT, check=True)


def main():
    with tempfile.TemporaryDirectory(dir=ROOT / "build") as temp:
        out = Path(temp)
        core = capture("core", ["identity", "twice"], out)
        patterns = capture("patterns", ["splat"], out)
        capture("templates", ["combine", "replicate"], out)
        control = json.loads(run(EXPORTER, FIXTURES / "core.rs", "use_identity", "add", "identity"))
        (out / "control.json").write_text(json.dumps(control))
        invalid = rejected_exports(out)
        check_identities(out)
        check_enum_tags(out)
        check_union_layouts(out)
        check_opaque_call_boundary(out)
        check_binding_storage(out)
        open_captures(out)
        wide = json.loads(run(EXPORTER, FIXTURES / "generic.rs", "wide"))
        args = rejected_inputs(out, core, patterns, control, wide)
        test = out / "Test.lean"
        test.write_text((FIXTURES / "Import.lean.in").read_text())
        subprocess.run(["lake", "env", "lean", "--run", test, *args], cwd=ROOT, check=True)
        print(f"Checked polymorphic templates and calls against {run(*RUSTC, '--version').strip()}")
        print(f"Rejected {invalid} invalid requests and {len(args)//2} malformed documents")


if __name__ == "__main__":
    main()
