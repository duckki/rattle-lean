<!-- Local: Organization of the Rust modules in this workspace. -->
# Rust module layout

Rust programs run with Rattle's MIR semantics. The Rust modules separate
definitions of safety, the trusted connection to compiler output, claims
about those definitions, and the proofs of those claims.

## Where code belongs

| Directory | Responsibility | Example |
|---|---|---|
| [Logic](../Rust/Logic) | General specifications and the Rattle side of the comparison. | [Access descriptions](../Rust/Logic/Access.lean), [`LoanSafe` and `NoFault`](../Rust/Logic/Safety.lean) |
| [Translation](../Rust/Translation) | Trusted interface to external Rust MIR. Resolve compiler metadata, lower bodies, and extract source access information for proofs. | [Typed bodies](../Rust/Translation/Emit/TypedBody.lean), [linking](../Rust/Translation/Link.lean), [access extraction](../Rust/Translation/Access.lean), [reference transfers](../Rust/Translation/Routes.lean) and [control-flow paths](../Rust/Translation/Paths.lean) |
| [BorrowSafety](../Rust/BorrowSafety) | Specify Rust-style borrow safety for Rattle MIR using the source information that lowering erases. | [Whole locals](../Rust/BorrowSafety/WholeLocal.lean), [projected places](../Rust/BorrowSafety/Places.lean), [region bounds](../Rust/BorrowSafety/Regions.lean), [function-wide borrow safety](../Rust/BorrowSafety/Function.lean) and [block invariants](../Rust/BorrowSafety/Blocks.lean) |
| [Correctness](../Rust/Correctness) | State relationships between specifications as named propositions. This directory contains no proofs. | [Place equivalence](../Rust/Correctness/Places.lean), [crate coverage](../Rust/Correctness/RustCoverage.lean) and [local transfers](../Rust/Correctness/Transfers.lean) |
| [Proofs](../Rust/Proofs) | Prove those propositions and keep supporting lemmas with the proofs that use them. | [Projections and reborrows](../Rust/Proofs/Places.lean), [value traces](../Rust/Proofs/Values.lean) and [deriving Checker.Safe](../Rust/Proofs/Transfers.lean) |
| [Tools](../Rust/Tools) | Optional Lean utilities for inspecting and comparing compiler output. | [AnTT printer](../Rust/Tools/AnTT.lean) |

Each directory has a Lean entry point with the same name. For example,
`import Rust.Correctness` exposes the claims for review. Use
`import Rust.Proofs` to load their proofs. The ordinary `import Rust` entry
point provides the translator and Rattle execution independently of this work.

## Dependency boundaries

- **Logic** defines the terms in which safety is expressed. Rattle's
  [loan predicates](../Rattle/Logic/Typing/Loans.lean) and
  [`Checker.Safe`](rattle-safe.md) live with the Rattle port. The Rust
  comparison uses the loan predicates without changing the machine.
- **Translation** consumes typed Rust MIR. The [Python reader](../tools/rust_mir.py)
  remains in `tools/`. It supplies Lean data from rustc's printed output.
  The [typed-body adapter](../Rust/Translation/Emit/TypedBody.lean) builds
  Rattle typed functions. The reusable [lowering port](../Rattle/Compiler/Body)
  lives with Rattle and has no Rust dependency. Both stages run in Lean
  and require [manual audit](rust.md#manual-audit). Execution never calls
  a borrow checker.
- **BorrowSafety** uses the shared vocabulary from Logic. It can be read
  without importing rustc-specific input types or running Translation.
- **Correctness** imports the specifications it compares. Use `def Claim : Prop`
  for a statement, including its hypotheses. An open claim stays a definition.
  Adding an axiom or a placeholder proof would let callers assume the result.
- **Proofs** imports Correctness. A theorem names the claim as its type so
  that Lean checks the implementation against the statement. For example,
  `Rust.Borrow.safety_equivalence` has type `Rust.Correctness.SafetyEquivalence`.
- **Tools** consumes translation results. The [reference comparison](rust.md#running-the-checks)
  uses `Rust.Tools.AnTT` to print Rattle typed bodies for upstream AnTT.
  Translation, execution and safety proofs have no dependency on Tools.

The [structural embedding](rust-embedding.md) treats library calls as
parameters. Its [statements](../Rust/Correctness/Embedding.lean) and
[proofs](../Rust/Proofs/Embedding) cover the shape of the generated code
and successful typed-body lowering.

### Typed body emission

Start at [`Rust.TypedBody.ofCrate`](../Rust/Translation/Emit/TypedBody.lean).
It assembles typed functions and generated helpers. To audit one MIR operation,
follow the corresponding module in [Emit](../Rust/Translation/Emit). The Lean
emitter and the [AnTT printer](../Rust/Tools/AnTT.lean) share the same typed
bodies.

| What to inspect | Where to look |
|---|---|
| Type representations, language item IDs and generic drop witnesses | [Types](../Rust/Translation/Emit/Types.lean) and [Signatures](../Rust/Translation/Emit/Signatures.lean) |
| Local addresses, projections, operands and promoted constants | [Places](../Rust/Translation/Emit/Places.lean) |
| Assignment rvalues, casts and pointer arithmetic | [Assignments](../Rust/Translation/Emit/Assignments.lean) and [Pointers](../Rust/Translation/Emit/Pointers.lean) |
| Argument evaluation, call targets and supported library methods | [Calls](../Rust/Translation/Emit/Calls.lean) and [Methods](../Rust/Translation/Emit/Methods.lean) |
| Page storage, boxes, memory intrinsics and destruction | [Memory](../Rust/Translation/Emit/Memory.lean) and [Drops](../Rust/Translation/Emit/Drops.lean) |
| Statements, scoped dispatch, branch targets and unwinding | [Blocks](../Rust/Translation/Emit/Blocks.lean) and [Terminators](../Rust/Translation/Emit/Terminators.lean) |

For a call that reports a panic and has a normal successor, follow
`terminator` through `call`, `prepare` and `preparedCall`. Check the
success and panic paths in `dispatchCall`.
[Lowering and linking](../Rust/Translation/Link.lean) consume the result.

## What the comparison means

[`Rust.BorrowSafe`](../Rust/BorrowSafety/Function.lean) takes a source
description and a Rattle function. It requires an ordered graph shared
by all locals. [Translation](../Rust/Translation/Borrow.lean) supplies
the source graph for supported Rust MIR. The [claims](../Rust/Correctness/Function.lean)
and [proofs](../Rust/Proofs/Function.lean) relate this predicate to
loan guards, source permissions and `Checker.Safe` under entry contracts.
See the [scope and assumptions](rust.md#function-wide-borrow-safety).

For multiple possible origins of a call result or indexed read, see the
[static alternatives](../Rust/BorrowSafety/Alternatives.lean) and their
[coverage proofs](../Rust/Proofs/Alternatives.lean).

For the block analysis, start with the [entry facts and transfer rules](../Rust/BorrowSafety/Dataflow.lean).
The [statements](../Rust/Correctness/Dataflow.lean) distinguish equivalence
to `Rust.BorrowSafe` from the conditions needed to derive `Checker.Safe`.
The proofs cover [joins and reference traces](../Rust/Proofs/Dataflow.lean)
and [cyclic dispatch](../Rust/Proofs/Dispatch.lean). The
[comparison](rust.md#static-dataflow-and-the-two-safety-judgments)
lists the hypotheses for each result.

The local predicates `Places.BorrowSafe` and `Places.LoanSafe` take a Rattle body, a local, and a description of the
possible accesses to that local. They require at least one described
sequence and check every such sequence. This matters because a Rust move
and a copy can produce the same Rattle code. The description preserves the
distinction for proofs without adding instructions to MIR.

The equivalence covers function entry, first assignments, product fields
and reference reborrows, starting without outstanding local loans.
A [join theorem](rust.md#first-assignments-and-control-flow) describes
when two branches can share the same continuation. The Rust-style predicate
requires source permissions in addition to the Rattle loan guards.
For [straight-line local transfers](rust.md#when-borrowsafe-implies-checkersafe),
Lean also characterizes the gap between `BorrowSafe` on all locals and
`Checker.Safe` at body entry. For [a reference load](rust.md#reading-through-a-reference),
the [forward implication](../Rust/Correctness/References.lean) needs
[read permission](../Rust/Logic/References.lean) from the argument's type.
The [proof](../Rust/Proofs/References.lean) uses Rattle's holders to
recover that permission. The comparison also covers
[projected loads and stores](rust.md#memory-access-through-product-fields),
[stack storage](rust.md#fresh-stack-storage) and
[dispatch](rust.md#the-dispatch-loop). The
[last-use example](rust.md#last-use-across-locals) shows why the order
of accesses across locals matters. The [nested reborrow proof](rust.md#nested-field-reborrows)
propagates last uses from children to parents. [Returned loans](rust.md#branches-and-returned-references)
retain their dependencies across the return. [Loops and calls](rust.md#loops-and-calls)
use a static invariant over access prefixes and separate Rattle triples
for execution. The
[Rust guide](rust.md#comparing-loan-judgments) distinguishes these guards
from the [Rattle safety judgment](rattle-safe.md), rustc acceptance and the
execution property `Rust.NoFault`. [Safe Rust coverage](rust.md#what-safe-rust-coverage-requires)
requires total import, lowering and one function-wide witness at every
source index. Lean [characterizes the required block invariants](../Rust/Proofs/RustCoverage.lean).
The [two-drop comparison](../tests/Checks/RustUniversal.lean) proves
coverage under both panic strategies. A [promoted reference](rust.md#review-of-universal-coverage)
has its own immutable static origin. Lean proves coverage of the callee and
caller and checks the caller's static result summary. Total import and
borrow evidence for arbitrary safe Rust remain open. The separate
[per-local theorem](../Rust/Proofs/Coverage.lean) uses valid access traces
for every local. The adapter uses a drop
witness for [a generic argument](../tests/rust/discard.rs) and derives
structural drop glue for [aggregates](../tests/rust/drop_shapes.rs).
The [tuple proof](../tests/Checks/RustCoverage.lean) checks the original
move separately from the calls on its fields.
See the [compiler comparison](rust.md#observed-differences-with-rust-11001)
for cases where the source evidence matters.
