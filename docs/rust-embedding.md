<!-- Local: The open structural embedding proved in this Lean workspace. -->
# Embedding Rust runtime MIR in Rattle typed bodies

**Rattle typed bodies can express the runtime control structure of every
body in the domain below.** Lean constructs an actual `Rattle.Typed.Function`
for each body, recovers its control graph from the target alone and proves
that Rattle's [lowering](../Rattle/Compiler/Body/Lowering.lean) succeeds.
The result holds for every choice of library bindings.

This answers a question about expressiveness. The
[executable translator](rust.md#using-rattles-typed-body-lowering)
also has to recover types and layouts, choose representations and link
implementations. Its coverage and the behavior of the linked program
remain separate questions.

## Theorems and scope

```lean
import Rust.Proofs.Embedding.Structural

example : Rust.Correctness.CrateEmbedding :=
  Rust.Structural.crate_embedding

example : Rust.Correctness.LoweringErasures :=
  Rust.Structural.lowering_erasures

open Rust.Structural Rust.Embedding in
example (e : Interface) (b : Miri.MIR.Body) (h : runtime b = true) :
    (embed e b).bind graph = some (sourceGraph b) :=
  read_embedding e b h
```

The [crate statement](../Rust/Correctness/Embedding.lean) takes an
`Array Miri.MIR.Body` in source order and an interface per index. These
[lean-miri bodies](../vendor/lean-miri/Miri/MIR/Syntax.lean) can come from
any producer. The theorem needs no function names, generic parameter
counts, promotion tables or particular loader.

For [open input](rust.md#structured-mir-import), the
[import theorem](../Rust/Proofs/Embedding/Import.lean)
`Rust.Structural.imported_embedding` starts with
`Rust.Translation.Import.parseOpen text = .ok d`. For every interface
`env` it produces a typed module for `d.mir` and a list of lowered
functions. The number of functions equals the number of input bodies,
and each typed item has the control graph of the body at the same index.
`Rust.Structural.runtime_of_parseOpen` supplies the premise for the
stronger per-item properties in `crate_embedding`.
With a successful [borrow projection and checked source evidence](rust-coverage.md#from-open-mir-to-borrowsafe),
`Rust.Coverage.imported_borrow_safe` gives `BorrowSafe` for each lowered
function in the same order.

For linked input, use
`Rust.Structural.embedCrate (c.map Rust.MIR.Function.body) env`.
The [coverage proof](../Rust/Proofs/Coverage/OpenCrate.lean) shows that
each item lowers to the same function used by the borrow judgment on
the original crate. The projection preserves the indices, including those
of uncalled functions.

The [readback functions](../Rust/Translation/Readback.lean) inspect the source
and target independently. The statement requires their control graphs to
agree and specifies the local slots, blocks, call sites and return reports
that translation preserves. The [single-body theorem](../Rust/Proofs/Embedding/Structural.lean)
`structural_embedding` proves the corresponding result for each body.
The [construction](../Rust/Translation/Structural.lean) checks the
following conditions in `Rust.Structural.runtime` before emitting code.

- The phase is `Runtime`. Local zero and all parameters exist. Block zero
  exists outside cleanup. Block indices fit in a `u32`.
- Local references used by the encoding, including dynamic indices, are
  in range. Successors are in range, including cleanup, assembly targets
  and imaginary edges of `FalseEdge` and `FalseUnwind`.
- Coroutine transformation and drop elaboration have removed `Yield`,
  `CoroutineDrop` and async drop edges. Executable places contain no
  `PhantomDeref` and executable borrows contain no fake borrow.

This is a shape check. It assumes neither successful translation nor
borrow checking. It can admit ill-typed input. The Rust visitor matches
the pinned runtime statement, rvalue and terminator variants. It targets
post-transform executable bodies. Compile-time evaluation, generating
monomorphized shims and running a Cargo build are outside that scope.
The proof covers every successful open decode. Totality and fidelity
of rustc export remain trusted.

## What Lean recovers

The [body proof](../Rust/Proofs/Embedding/Structural.lean) assigns a separate stack
home to each local, copies parameters into their homes and dispatches on
a program counter initialized to zero. Each block becomes one switch arm.
The decoder reads the loop, the switch and assignments to that same
counter that store constant block numbers. It visits nested branches in order. No auxiliary copy of the
source graph travels with the function.

| Property | Guarantee |
|---|---|
| `LocalHomes` and `Frame.home_injective` | Distinct source locals have distinct stack slots with the types chosen by the interface. |
| `PreservesBlocks` | Each block contains the ordered concatenation of the statement expansions followed by the terminator expansion. This checks composition. The expansion chosen for each operation still needs semantic review. |
| `PreservesSites` and `CallSlots` | The actual final call has the resolved callee or an indirect register, the reporting destination and the argument registers in order. Different argument positions use different declared registers. Switch keys retain their order. |
| `PreservesReports` | The producer of the returned register distinguishes success, resumed unwind and a forwarded tail call. |
| `read_embedding` | The recovered graph retains block IDs, back edges, disconnected blocks, repeated targets, branch structure, switch keys, defaults, cleanup edges, reports, aborts and unreachable exits. |
| [`Frame.lowers_frame`](../Rust/Proofs/Embedding/Lowering.lean) | `Rattle.Typed.lower_function` produces the precise parameter count, local types, stack scopes, argument stores and dispatch computed by the [frame plan](../Rust/Translation/Frame.lean). `Frame.scalar_dispatch` proves that the generated loop tests the scalar program counter directly. |
| `crate_embedding` | `embedCrate` builds a `Rust.TypedBody.Module` in source order. Every entry lowers successfully, with the same number of functions and the body properties at every original index. |

`reflects_graph` proves that identical embeddings of accepted inputs
imply equal runtime graphs. Raw syntax has no such inverse.
`erases_source_information` proves that changing the source span of a
one-block loop can leave its entire typed body unchanged.

## Open calls

`Interface` provides a type table, evidence for the `u32` dispatch type,
type indices, representation choices, session flags and symbol resolution.
It cannot supply target statements, continuations or blocks.
`independent_of_bindings` proves that changing the entire interface
leaves the decoded graph unchanged. Executed paths can still depend on
the implementation of a call.

- A resolved item can name a function, method witness or virtual method
  with generic arguments. Calling through a value uses an indirect call.
  Local direct IDs remain unchanged. External direct IDs shift by 31 to
  avoid the reserved language items. `symbol_injective` proves that the
  remapping keeps distinct IDs distinct.
- An ordinary callee reports `Some(value)` on success and `None` on
  unwind. Only the success arm writes the destination. A missing normal
  successor makes success unreachable. A drop helper reports a panic bit.
- Named primitives cover constants other than integer bit patterns, special projections,
  storage markers, tag writes, casts, checked arithmetic returning an
  overflow bit, three-way comparison, pointer offset and metadata,
  reborrow, assume, nonoverlapping copy, drop and assembly. The construction
  supplies their dynamic operands explicitly. Each implementation owes
  a contract for its type, effects, failure behavior and representation.

## Semantic discrepancies and remaining obligations

| Area | What a semantic proof would have to address |
|---|---|
| Types and linkage | Successful lowering does not validate every type index, monomorphization, trait witness, receiver layout, external signature or linked body. A caller must supply consistent choices across functions. |
| Moves and borrows | The typed syntax distinguishes reads from takes and borrows from raw addresses. Lean proves in [`lowering_erasures`](../Rust/Proofs/Embedding/Lowering.lean) that copy and move operands lower identically, read and take lower identically, and every borrow lowers like an address at the same destination and type. Lifetimes, mutability checks, two-phase activation and loan validity require separate evidence. |
| Storage and provenance | Homes live for the entire invocation. A storage helper receives an address. This alone cannot establish fresh allocation identity on reuse, invalidation of stale pointers, Rust aliasing rules or equivalence of undefined behavior. |
| Layout and values | Rattle variants use indices. Rust can expose explicit discriminants, niches and layout-dependent byte representations. Constants, promotions, padding, raw pointers, slice metadata, casts, arithmetic and floating-point behavior need representation arguments. |
| Boolean switches | [`switch_on`](../Rattle/Compiler/Body/Lowering.lean) lowers a scalar selector to a direct switch. [`as_bits`](../Rattle/Logic/Semantics/Denotation/Context.lean) accepts integer values only. For a selector declared as Boolean, [`Frame.selectCases`](../Rust/Translation/Structural.lean) casts to `u32` in the now unused program counter before switching. [`BoolTest.run`](../Rust/Proofs/Compatibility/Storage/Operations.lean) proves selection at zero for false and one for true. The interface must identify the Boolean type of the selector. |
| Unit returns | When the result temporary has unit type, structural lowering emits the unit constant. Rustc can omit the final assignment to slot zero. An ordinary return still needs an initialized result. |
| Slice indexing | When the interface identifies a slice, the indexed place keeps the fat reference for Rattle's two-word lowering. The [slice rules](rust-compatibility.md#slice-indexing) justify an in-bounds load or store from a matching footprint. For an indexed read and write of a Boolean slice the bounds assertion establishes index validity. The temporary used by rustc's `FakeForPtrMetadata` needs the same two-word representation as the slice. This case does not justify arbitrary raw pointer dereferences. |
| Control and diagnostics | Imaginary edges, source spans, loop hints, fake reads, type ascriptions, coverage, constant-evaluation counters and drop hints carry no executable effect here. Assertion messages, panic payloads and termination reasons are erased. Forwarding a tail call's report keeps an ordinary call frame. |
| Assembly and foreign code | The assembly import receives inputs and output addresses in operand order. Its selector chooses a normal target by index or unwinds on an out-of-range value. The model must justify clobbers, when output addresses are evaluated and which writes happen on each exit. A foreign callee needs a wrapper for the reporting convention. |
| Scope and suspension | The uniform frame matches the executable emitter's single-scope dispatch by `dispatch_agrees`. Nested storage scopes, the production translator's specialized operations and the correctness of coroutine and async drop elaboration are outside this proof. |

The result adds no Rust-specific rule to Rattle. The separate
[safety compatibility theorem](rust-compatibility.md#type-soundness)
derives `Checker.Safe` for a well-typed function given `BorrowSafe`,
valid inputs and sound call contracts. The borrow judgment uses source
facts erased by lowering. [Runtime entry soundness](rust-compatibility.md#runtime-entry-soundness)
uses the exact frame shape to derive allocations and spills from the
typed MIR locals. For operations outside the typing rules, a caller
can supply a checked borrow graph and prove instruction conditions
for that graph. Graph recovery alone gives no safety conclusion.

## Verification

Run `lake build Rust.Proofs.Embedding.Structural Checks.RustStructural`.
The [tests](../tests/Checks/RustStructural.lean) execute a linked caller
and callee in Rattle on normal and unwinding paths. They also check
rebinding, indirect calls, assembly successors, malformed references,
a shared switch target and a disconnected self-loop. In `make rust-check`,
the [compiler comparison](../tools/check_rust_mir.py) checks the runtime
condition on every body from [core.rs](../tests/rust/core.rs) and applies
`crate_embedding` for arbitrary interfaces, with overflow checks both on
and off. It also exercises the separate [executable adapter](rust.md#running-the-checks).
