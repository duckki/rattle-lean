<!-- Local: Organization of the Rust modules in this workspace. -->
# Rust module layout

For a successfully translated crate, **Rust execution means running the
resulting Rattle MIR**. [`import Rust`](../Rust.lean) provides the translator,
the structural embedding and Rattle execution. It imports no Rust borrow
analysis, correctness statements or proofs.

## Where code belongs

| Lean entry point | Responsibility |
|---|---|
| [Rust.Translation](../Rust/Translation.lean) | Translate Rust MIR, project source accesses and inspect the resulting bodies. |
| [Rust.BorrowSafety](../Rust/BorrowSafety.lean) | Define the static judgment and supporting analyses on a Rattle function with source evidence. |
| [Rust.Correctness](../Rust/Correctness.lean) | State the [principal claims](#principal-claims), specify their compatibility assumptions and identify their proof witnesses. |
| [Rust.Proofs](../Rust/Proofs.lean) | Prove the claims and keep supporting definitions with their proofs. |
| [Rust.Tools](../Rust/Tools.lean) | Load [structured MIR](../Rust/Tools/Import.lean) into Lean definitions and print typed bodies for [comparison with AnTT](../Rust/Tools/AnTT.lean). |

## Namespaces and imports

The module path tells you what to import. The namespace groups declarations
by the objects they describe. For example, `Rust.BorrowSafety.Function`
defines `Rust.BorrowSafe` and `Rust.Proofs.BorrowSafety.Function` proves
`Rust.Borrow.Flow.function_characterization`.

| Directory | Namespaces and entry points |
|---|---|
| [Translation](../Rust/Translation) | `Rust.MIR` for input, `Rust.Structural` for open embedding, `Rust.Embedding` for readback and `Rust.translate` for [linked execution](../Rust/Translation/Link.lean) |
| [Translation/Import](../Rust/Translation/Import) | `Rust.Translation.Import` for [shared validation](../Rust/Translation/Import/Body.lean), [open capture](../Rust/Translation/Import/Open.lean) and [linked crate construction](../Rust/Translation/Import/Linked.lean) |
| [Translation/Emit](../Rust/Translation/Emit) | `Rust.TypedBody` and `Rust.TypedBody.Emit` build the output. `Rust.Translation` supplies shared types, storage planning and inline assembly bindings. `Rust.MIR.Iterators` builds input bodies. |
| [Translation/Projection](../Rust/Translation/Projection) | `Rust.Translation.Projection` extracts accesses and paths. `Rust.Translation` supplies routes, evidence and checks. Reborrow expansion is a method on `Rust.MIR.Function`. |
| [BorrowSafety](../Rust/BorrowSafety) and [its proofs](../Rust/Proofs/BorrowSafety) | `Rust.Borrow` for whole locals, `Rust.Borrow.Places` for projected places and `Rust.Borrow.Flow` for reference flow across the function |
| [Correctness](../Rust/Correctness) | `Rust.Correctness` for the principal claims. Supporting predicates live with their subjects, including `Rust.Coverage`, `Rust.Embedding` and `Rust.Compatibility`. |
| [Proofs/Coverage](../Rust/Proofs/Coverage) | `Rust.Coverage` for crate and program coverage. Lemmas about individual graphs and traces extend `Rust.Borrow.Flow` and `Rust.Borrow.Places`. |
| [Proofs/Compatibility](../Rust/Proofs/Compatibility) | `Rust.Compatibility` for the connection to `Checker.Safe`. The individual operations use `Rust.Transfers`, `Rust.References` and `Rust.Storage`. General rules for triples live in `Rust.Proofs`. |
| [Proofs/Embedding](../Rust/Proofs/Embedding) | `Rust.Structural` and `Rust.Structural.Frame` for the embedding, its lowering and the [import theorem](../Rust/Proofs/Embedding/Import.lean) |
| [Tools](../Rust/Tools) | `Rust.Tools.Import` for the `rust_open%`, `rust_mir%` and `rust_crate%` elaborators and `Rust.Tools.AnTT` for the printer |

Use PascalCase for types and named predicates, lowerCamelCase for operations
and fields, and snake_case for theorems. For instance,
`Rust.Borrow.Flow.uses` computes a list, `Rust.Borrow.Flow.Checks` states
a proposition and `Rust.Borrow.Flow.checks_iff` characterizes it.

## Translation and execution

[`Rust.Translation.Import`](../Rust/Translation/Import.lean) exposes both
document formats and their shared [codec](../Rust/Translation/Import/Codec.lean).
The [exporter](../tools/mir-export/src/main.rs) captures runtime MIR from
the pinned rustc before generic substitution. The
[open decoder](../Rust/Translation/Import/Open.lean) supplies the array
of bodies for the structural embedding. The
[linked importer](../Rust/Translation/Import/Linked.lean) builds the
[Rust MIR crate](../Rust/Translation/MIR.lean) used by the
[execution comparisons](../tools/check_rust_mir.py). See [structured capture](rust.md#structured-mir-import)
for the trust boundary, commands and an example.

* [Emit](#typed-body-emission) builds [Rattle typed bodies](../Rust/Translation/Emit/TypedBody.lean).
  [`Rust.translate`](../Rust/Translation/Link.lean) applies
  [Rattle's lowering](../Rattle/Compiler/Body) and links the resulting functions.
  These steps require [manual audit](rust.md#manual-audit). Rattle defines the
  [denotation](../Rattle/Logic/Semantics/Denotation/Denotation.lean) and
  [machine](../Rattle/Logic/Semantics/Machine/Machine.lean).
* [Projection](../Rust/Translation/Projection) extracts [accesses](../Rust/Translation/Projection/Access.lean),
  [control-flow paths](../Rust/Translation/Projection/Paths.lean) and
  [reference transfers](../Rust/Translation/Projection/Routes.lean).
  The [adapter](../Rust/Translation/Projection/Borrow.lean) binds this evidence
  to the lowered function and passes along the caller's permissions and lifetime facts.
  Execution needs none of this evidence.

[Structural](../Rust/Translation/Structural.lean) constructs the open embedding
from an `Array Miri.MIR.Body` and interfaces for types and calls.
[Frame](../Rust/Translation/Frame.lean) computes the lowering context,
storage scopes and parameter stores around each dispatch.
[`OpenDocument.borrowView`](../Rust/Translation/Projection/Import.lean)
returns a `BorrowView` with session-local identities. Its `functions` field
provides the projection input. Only linked captures resolve array indices for calls.
[OpenCrate](../Rust/Proofs/Coverage/OpenCrate.lean) projects the bodies
from `Rust.MIR.Crate` in order when combining embedding with borrow evidence.
[Readback](../Rust/Translation/Readback.lean) computes
`sourceGraph` from Rust MIR and `graph` from a Rattle typed body.
[Embedding](../Rust/Correctness/Embedding.lean) states when these graphs agree.
Use `import Rust.Translation` for the full set of operations, including
readback, projection and [executable checks](../Rust/Translation/Projection/Checks.lean).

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

## Borrow safety and compatibility

For the judgment alone, start with `import Rust.BorrowSafety.Function`.
Its six Rust modules define [accesses](../Rust/BorrowSafety/Access.lean),
[whole locals](../Rust/BorrowSafety/WholeLocal.lean),
[places](../Rust/BorrowSafety/Places.lean),
[last uses](../Rust/BorrowSafety/LastUse.lean),
[regions](../Rust/BorrowSafety/Regions.lean) and
[function-wide borrow safety](../Rust/BorrowSafety/Function.lean).
They have no dependency on Rust MIR input types or the translator.

The broader `import Rust.BorrowSafety` includes [Analysis](../Rust/BorrowSafety/Analysis).
For example, [block invariants](../Rust/BorrowSafety/Analysis/Blocks.lean),
[dataflow](../Rust/BorrowSafety/Analysis/Dataflow.lean) and
[source diagnostics](../Rust/BorrowSafety/Analysis/Diagnostics.lean) provide
ways to establish or characterize the judgment.

Two modules under [Correctness/Compatibility](../Rust/Correctness/Compatibility)
specify the Rattle side of the comparison.

* [Loans](../Rust/Correctness/Compatibility/Loans.lean) applies
  [Rattle's loan guards](../Rattle/Logic/Typing/Loans.lean) to the access
  descriptions used in [the borrow characterization](../Rust/Correctness/BorrowSafety.lean).
* [Resources](../Rust/Correctness/Compatibility/Resources.lean) defines
  `Rust.Compatibility.ResourcesFor`. The [compatibility statements](../Rust/Correctness/Compatibility.lean)
  require these stack and dispatch obligations to derive
  [the full Rattle safety judgment](rattle-safe.md).

Lean declaration names are independent of their module paths. These imports
let you compare the two judgments on a local and its projected places.

```lean
import Rust.BorrowSafety.Places
import Rust.Correctness.Compatibility.Loans

#check Rust.Borrow.Places.BorrowSafe
#check Rust.Borrow.Places.LoanSafe
```

## Locating a proof

The four top-level files in [Correctness](../Rust/Correctness) have matching directories
under [Proofs](../Rust/Proofs). For example,
[`Rust.Correctness.FunctionCharacterization`](../Rust/Correctness/BorrowSafety.lean)
names its witness in [`Rust.Proofs.BorrowSafety.Function`](../Rust/Proofs/BorrowSafety/Function.lean).
Principal claims name their proofs and state any extra assumptions. For example, `OpenCrateCoverage`
defines a property of a crate. `SourceCheckedImpliesOpenCoverage` states
when that property holds and names the proof. Correctness statements
import no Rust proofs.

The [borrow proofs](../Rust/Proofs/BorrowSafety) and [coverage proofs](../Rust/Proofs/Coverage)
can be imported without Rattle's checker or its resource proofs. For example,
`import Rust.Proofs.BorrowSafety.Dataflow` provides `Rust.Borrow.Flow.analyzed_iff`.
To use `Rust.Compatibility.analysis_transfers` to relate that analysis to
`Checker.Safe`, import `Rust.Proofs.Compatibility.Dataflow`.

| Question | Proof modules |
|---|---|
| Which loan guards and permissions characterize `BorrowSafe`? | [Function](../Rust/Proofs/BorrowSafety/Function.lean) |
| What must hold for returned references, transfers and initialization? | [Origins](../Rust/Proofs/BorrowSafety/Origins.lean), [Routes](../Rust/Proofs/BorrowSafety/Routes.lean) and [Initialization](../Rust/Proofs/BorrowSafety/Initialization.lean) |
| When do block invariants and dataflow characterize the same judgment? | [Blocks](../Rust/Proofs/BorrowSafety/Blocks.lean) and [BorrowSafety/Dataflow](../Rust/Proofs/BorrowSafety/Dataflow.lean) |
| How do these results apply to every function of a crate? | [LinkedCrate](../Rust/Proofs/Coverage/LinkedCrate.lean) for linked code and [OpenCrate](../Rust/Proofs/Coverage/OpenCrate.lean) for parameterized calls |
| Which additional premises yield `Rattle.Checker.Safe`? | [Compatibility/Dataflow](../Rust/Proofs/Compatibility/Dataflow.lean) for transfers, branches and references, [Dispatch](../Rust/Proofs/Compatibility/Control/Dispatch.lean) for loops and [Compatibility/Function](../Rust/Proofs/Compatibility/Function.lean) for whole functions |

[Compatibility proofs](../Rust/Proofs/Compatibility) group the premises for each
fragment in `Spec.lean` alongside its proofs for
[transfers](../Rust/Proofs/Compatibility/Transfers),
[references](../Rust/Proofs/Compatibility/References),
[storage](../Rust/Proofs/Compatibility/Storage) and
[control flow](../Rust/Proofs/Compatibility/Control).
[Source traces](../Rust/Proofs/Coverage/Traces.lean) describe projected events.
[Dispatch rows](../Rust/Proofs/Compatibility/Control/Spec.lean) connect them to
the actual switch arms. The invocation property `Rust.NoFault` lives with its
[adequacy proof](../Rust/Proofs/Adequacy.lean).

## Principal claims

`import Rust.Correctness` exposes the following nine definitions in the
`Rust.Correctness` namespace. `import Rust.Proofs` loads the proofs listed below.
**`LinkedProgramCoverage` is a goal parameterized by an acceptance predicate, importer
and source evidence.** Its unrestricted instance for safe Rust remains open.

| File | Claim | Scope and status |
|---|---|---|
| [Embedding](../Rust/Correctness/Embedding.lean) | `CrateEmbedding` | [Proved](../Rust/Proofs/Embedding/Structural.lean) for runtime bodies and arbitrary external bindings. The result is structural. |
| Embedding | `LoweringErasures` | [Proved](../Rust/Proofs/Embedding/Lowering.lean) for copy and move, read and take, and borrow and address. |
| [BorrowSafety](../Rust/Correctness/BorrowSafety.lean) | `FunctionCharacterization` | [Proved](../Rust/Proofs/BorrowSafety/Function.lean) using one coherent graph, per-local Rattle loan guards and source permissions. |
| BorrowSafety | `AnalysisCharacterization` | [Proved](../Rust/Proofs/BorrowSafety/Dataflow.lean) for every annotated graph, including cycles. |
| [Coverage](../Rust/Correctness/Coverage.lean) | `LinkedProgramCoverage` | [Proved conditionally](../Rust/Proofs/Coverage/Diagnostics.lean) if every accepted input imports to a crate satisfying `LinkedFrames` and `SourceChecked`. [Open for rustc](rust-coverage.md). |
| Coverage | `CoverageCriterion` | [Proved](../Rust/Proofs/Coverage/LinkedCrate.lean). Coverage is equivalent to total import on accepted inputs, successful translation and a block certificate for each function. |
| Coverage | `SourceCheckedImpliesOpenCoverage` | [Proved](../Rust/Proofs/Coverage/Diagnostics.lean) for every source-checked crate and every choice of external bindings. |
| [Compatibility](../Rust/Correctness/Compatibility.lean) | `SafetyCompatibility` | [Proved](../Rust/Proofs/Compatibility/Function.lean) given borrow safety and resource contracts for the lowered function. |
| Compatibility | `ModuleCompatibility` | [Proved](../Rust/Proofs/Compatibility/Function.lean) for runtime crates with open coverage. Each original item uses its own resource contracts. |

## What the comparison means

[`Rust.BorrowSafe`](../Rust/BorrowSafety/Function.lean) takes a source
description and a Rattle function. It requires an ordered graph shared
by all locals. [Translation](../Rust/Translation/Projection/Borrow.lean) supplies
the source graph for supported Rust MIR. The [characterizations](../Rust/Correctness/BorrowSafety.lean)
relate this predicate to loan guards, source permissions and dataflow.
[Safety compatibility](rust-compatibility.md) also needs resource contracts
for the lowered operations.
See the [scope and assumptions](rust.md#function-wide-borrow-safety).

For multiple possible origins of a call result or indexed read, see the
[static alternatives](../Rust/BorrowSafety/Analysis/Alternatives.lean) and their
[coverage proofs](../Rust/Proofs/BorrowSafety/Alternatives.lean).

For the block analysis, start with the [entry facts and transfer rules](../Rust/BorrowSafety/Analysis/Dataflow.lean).
The [analysis characterization](../Rust/Correctness/BorrowSafety.lean)
concerns the static judgment. The [compatibility statements](../Rust/Correctness/Compatibility.lean)
specify the extra resources needed to derive `Checker.Safe`.
The proofs cover [joins](../Rust/Proofs/BorrowSafety/Dataflow.lean),
[reference traces](../Rust/Proofs/Compatibility/Dataflow.lean) and
[cyclic dispatch](../Rust/Proofs/Compatibility/Control/Dispatch.lean). The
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
the [forward implication](../Rust/Proofs/Compatibility/References/Safety.lean) needs
[read permission](../Rust/Proofs/Compatibility/References/Spec.lean) from the argument's type.
The proof uses Rattle's holders to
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
source index. Lean [characterizes the required block invariants](../Rust/Proofs/BorrowSafety/Blocks.lean).
The [two-drop comparison](../tests/Checks/RustUniversal.lean) proves
coverage under both panic strategies. A [promoted reference](rust.md#review-of-universal-coverage)
has its own immutable static origin. Lean proves coverage of the callee and
caller and checks the caller's static result summary. The
[coverage results](rust-coverage.md) explain source diagnostics and
[recursive ownership](../Rust/BorrowSafety/Analysis/Families.lean). The
[family proofs](../Rust/Proofs/BorrowSafety/Families.lean) check moves at arbitrary
depth. The separate
[per-local theorem](../Rust/Proofs/Coverage/Local.lean) uses valid access traces
for every local. The adapter uses a drop
witness for [a generic argument](../tests/rust/discard.rs) and derives
structural drop glue for [aggregates](../tests/rust/drop_shapes.rs).
The [tuple proof](../tests/Checks/RustCoverage.lean) checks the original
move separately from the calls on its fields.
See the [compiler comparison](rust.md#observed-differences-with-rust-11001)
for cases where the source evidence matters.
