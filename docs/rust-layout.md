<!-- Local: Organization of the Rust modules in this workspace. -->
# Rust module layout

For a successfully translated crate, **Rust execution means running the
resulting Rattle MIR**. [`import Rust`](../Rust.lean) provides the translator,
the structural embedding and Rattle execution. [`import Rust.Logic`](../Rust/Logic.lean)
provides the static judgments over those Rattle functions.

## Where code belongs

| Lean entry point | Responsibility |
|---|---|
| [Rust.Logic](../Rust/Logic.lean) | Group the typing and borrow safety specifications and their shared static instantiation requirements. |
| [Rust.Translation](../Rust/Translation.lean) | Translate Rust MIR, project source accesses and inspect the resulting bodies. |
| [Rust.Logic.BorrowSafety](../Rust/Logic/BorrowSafety.lean) | Define the static judgment and supporting analyses on a Rattle function with source evidence. |
| [Rust.Logic.Typing](../Rust/Logic/Typing.lean) | Specify instruction contracts for arbitrary bodies and relate register and stack operations to source accesses. Interpret input types, calls and return contracts in Rattle. |
| [Rust.Correctness](../Rust/Correctness.lean) | State the [principal claims](#principal-claims), specify their compatibility assumptions and identify their proof witnesses. |
| [Rust.Proofs](../Rust/Proofs.lean) | Provide derived rules, supporting lemmas, correctness proofs and proof-producing validation. |
| [Rust.Tools](../Rust/Tools.lean) | Load [structured MIR](../Rust/Tools/Import.lean) into Lean definitions and print typed bodies for [comparison with AnTT](../Rust/Tools/AnTT.lean). |

## Namespaces and imports

The module path tells you what to import. The namespace groups declarations
by the objects they describe. For example, `Rust.Logic.BorrowSafety.Function`
defines `Rust.BorrowSafe` and `Rust.Proofs.BorrowSafety.Function` proves
`Rust.Borrow.Flow.function_characterization`.

| Directory | Namespaces and entry points |
|---|---|
| [Translation](../Rust/Translation) | `Rust.MIR` for input, `Rust.Structural` for open embedding, `Rust.Embedding` for readback and `Rust.translate` for [linked execution](../Rust/Translation/Link.lean) |
| [Translation/Import](../Rust/Translation/Import) | `Rust.Translation.Import` for [shared validation](../Rust/Translation/Import/Body.lean), [open capture](../Rust/Translation/Import/Open.lean) and [linked crate construction](../Rust/Translation/Import/Linked.lean) |
| [Translation/Emit](../Rust/Translation/Emit) | `Rust.TypedBody` and `Rust.TypedBody.Emit` build the output. `Rust.Translation` supplies shared types, storage planning and inline assembly bindings. `Rust.MIR.Iterators` builds input bodies. |
| [Translation/Projection](../Rust/Translation/Projection) | `Rust.Translation.Projection` extracts accesses and paths. `Rust.Translation` supplies routes and evidence. Reborrow expansion is a method on `Rust.MIR.Function`. |
| [Logic/BorrowSafety](../Rust/Logic/BorrowSafety) | `Rust.Borrow` for whole locals, `Rust.Borrow.Places` for projected places and `Rust.Borrow.Flow` for reference flow across the function |
| [Logic/Typing](../Rust/Logic/Typing) | `Rust.Instructions` defines structural obligations. `Rust.FrameTyping`, `Rust.WellTyped`, `Rust.ValidInputs`, `Rust.SoundCalls` and `Rust.DispatchProgress` use the rules in `Rust.Transfers`, `Rust.References` and `Rust.Storage`. |
| [Logic/Typing/Library](../Rust/Logic/Typing/Library) and [Proofs/Compatibility/Library](../Rust/Proofs/Compatibility/Library) | `Rust.Library.RefCell` specifies the parameterized reader and writer models and proves that their providers satisfy registered effects. |
| [Logic/StaticDomain](../Rust/Logic/StaticDomain.lean) | `Rust.StaticDomain` specifies admissible function instantiations. Projection attaches the requirements to the source and typing checks them at entry. |
| [Correctness](../Rust/Correctness) | `Rust.Correctness` for the principal claims. Supporting predicates live with their subjects, including `Rust.Coverage`, `Rust.Embedding` and `Rust.Compatibility`. |
| [Proofs/Typing](../Rust/Proofs/Typing) and [Proofs/BorrowSafety](../Rust/Proofs/BorrowSafety) | Derived rules, state and contract lemmas, and borrow-safety characterizations. Declarations use the namespaces of the judgments they support. |
| [Proofs/Coverage](../Rust/Proofs/Coverage) | `Rust.Coverage` for crate and program coverage, including executable checks and their soundness proofs. Lemmas about individual graphs and traces extend `Rust.Borrow.Flow` and `Rust.Borrow.Places`. |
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
  [control-flow paths](../Rust/Translation/Projection/Paths.lean),
  [array and slice index distinctions](../Rust/Translation/Projection/Indices.lean) and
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
[`Rust.Coverage.imported_borrow_safe`](../Rust/Proofs/Coverage/Import.lean)
connects [source evidence](rust-coverage.md#from-open-mir-to-borrowsafe)
to the lowered functions of that open embedding.
[OpenCrate](../Rust/Proofs/Coverage/OpenCrate.lean) projects the bodies
from `Rust.MIR.Crate` in order when combining embedding with borrow evidence.
[Readback](../Rust/Translation/Readback.lean) computes
`sourceGraph` from Rust MIR and `graph` from a Rattle typed body.
[Embedding](../Rust/Correctness/Embedding.lean) states when these graphs agree.
Use `import Rust.Translation` for readback and projection. The executable
checks for whole-input transfers and linked frames live with the coverage
proofs. [TransferChecks](../Rust/Proofs/Coverage/TransferChecks.lean) ·
[Soundness proofs](../Rust/Proofs/Coverage/Owned.lean)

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

For the judgment alone, start with `import Rust.Logic.BorrowSafety.Function`.
The core specifications depend on Rattle functions and their projected source
evidence. Accesses, whole locals, places, last uses and regions provide the
basic vocabulary. [Access](../Rust/Logic/BorrowSafety/Access.lean) ·
[WholeLocal](../Rust/Logic/BorrowSafety/WholeLocal.lean) ·
[Places](../Rust/Logic/BorrowSafety/Places.lean) ·
[LastUse](../Rust/Logic/BorrowSafety/LastUse.lean) ·
[Regions](../Rust/Logic/BorrowSafety/Regions.lean)

| Module | Responsibility |
|---|---|
| [Source](../Rust/Logic/BorrowSafety/Source.lean) | Ordered source events, reference components, permissions and address contracts. |
| [Environment](../Rust/Logic/BorrowSafety/Environment.lean) | Live loans, origins, dereference permissions and result lifetime bounds. |
| [Routes](../Rust/Logic/BorrowSafety/Routes.lean) | Conditions for simultaneous transfers, call effects and writes through references. |
| [Writeback](../Rust/Logic/BorrowSafety/Writeback.lean) | Updates to origins, loan keys and suspended storage after a transfer or write. |
| [Steps](../Rust/Logic/BorrowSafety/Steps.lean) | Annotated events, loan transitions and the `JointStep` and `Follows` judgments. |
| [Function](../Rust/Logic/BorrowSafety/Function.lean) | Match the annotated and projected graphs and define `BorrowSafe` over their finite prefixes. |

The general rules compose at two levels. `Places.Typed` checks access
permissions and `Places.Allowed` checks initialization and live loans, with
`Places.Accepts` applying both to an access sequence. `Flow.JointStep`
checks a loan or origin transition against the current environment and
storage contracts. `Flow.Follows` composes those transitions, and `Flow.Checks`
requires both levels to hold on every finite prefix of a proposed loan
schedule. The schedule is a witness for `Rust.BorrowSafe`.

The broader `import Rust.Logic.BorrowSafety` includes [Analysis](../Rust/Logic/BorrowSafety/Analysis).
For example, [block invariants](../Rust/Logic/BorrowSafety/Analysis/Blocks.lean),
[dataflow](../Rust/Logic/BorrowSafety/Analysis/Dataflow.lean) and
[source diagnostics](../Rust/Logic/BorrowSafety/Analysis/Diagnostics.lean) provide
ways to establish or characterize the judgment.
Import [Rust.Proofs.BorrowSafety](../Rust/Proofs/BorrowSafety.lean) for derived
rules and characterizations. The [step lemmas](../Rust/Proofs/BorrowSafety/Steps.lean)
cover loan and origin transitions, while the
[function proof](../Rust/Proofs/BorrowSafety/Function.lean) relates the judgment
to function-wide and block invariants.

### Typing and function boundaries

[`import Rust.Logic.Typing`](../Rust/Logic/Typing.lean) exposes the whole specification.
For the hypotheses of the safety comparison alone,
[`Rust.Logic.Typing.Function`](../Rust/Logic/Typing/Function.lean) provides
`WellTyped`, `FrameTyping`, `ValidInputs`, `SoundCalls` and `DispatchProgress`.
Typing consumes original source accesses and lowered instructions.
The separate `BorrowSafe` witness supplies the loan schedule.

[`Inputs.qualified`](../Rust/Logic/Typing/Function.lean) conditions typing
and entry validity on the source's [static domain](../Rust/Logic/StaticDomain.lean).
The [replay check](../Rust/Proofs/Typing/StaticDomain.lean) proves that a supplied
conflict among required facts rules out every admissible instantiation.

`WellTyped` pairs entry matching with a `TypedProgram` derivation.
The general linear and dispatcher cases use `Storage.Linear.Segment` for
instruction sequences and `Storage.Linear.Dispatcher` for control flow and
joins. The structural rules compose instruction effects under sequencing,
scopes and loops. [Segment](../Rust/Logic/Typing/Storage/Linear.lean) ·
[Dispatcher](../Rust/Logic/Typing/Storage/Control.lean) ·
[Structural rules](../Rust/Logic/Typing/Instructions/Body.lean)

The `Storage/Linear` modules supply the premises of `Segment`.

| Module group | Responsibility |
|---|---|
| [State](../Rust/Logic/Typing/Storage/Linear/State.lean) and [Observations](../Rust/Logic/Typing/Storage/Linear/Observations.lean) | Track register and stack state, source names and facts about decoded values. |
| [Operands](../Rust/Logic/Typing/Storage/Linear/Operands.lean), [Addresses](../Rust/Logic/Typing/Storage/Linear/Addresses.lean) and [Cells](../Rust/Logic/Typing/Storage/Linear/Cells.lean) | Type computations, establish address validity and describe access to typed cells. |
| [Edges](../Rust/Logic/Typing/Storage/Linear/Edges.lean) | Specify successor obligations and the facts that must survive a join. |
| [Cleanup](../Rust/Logic/Typing/Storage/Linear/Cleanup.lean) and [Operations](../Rust/Logic/Typing/Storage/Linear/Operations.lean) | Describe components, erased drops and the other premises of individual instruction rules. |

The specification also includes specialized cases for transfers, spills,
indirect entries, cell loads and exchange. These state the entry and
source-trace obligations for those program shapes directly.

| Module group | What to look for |
|---|---|
| [Transfers](../Rust/Logic/Typing/Transfers.lean) | Straight-line value transfers, frame matching and the entry contract |
| [References](../Rust/Logic/Typing/References) | [Holders and footprints](../Rust/Logic/Typing/References/Types.lean), [call and result contracts](../Rust/Logic/Typing/References/Contracts.lean), [simultaneous transfers](../Rust/Logic/Typing/References/Actions.lean), [register operations](../Rust/Logic/Typing/References/Operations.lean) and [dispatch arms](../Rust/Logic/Typing/References/Dispatch.lean) |
| [Storage](../Rust/Logic/Typing/Storage) | [Scoped spills](../Rust/Logic/Typing/Storage/Stack.lean), [stack homes](../Rust/Logic/Typing/Storage/Homes.lean), [origins](../Rust/Logic/Typing/Storage/Origins.lean), [slice indexing](../Rust/Logic/Typing/Storage/Slices.lean), [arguments](../Rust/Logic/Typing/Storage/Arguments.lean), [operations](../Rust/Logic/Typing/Storage/Operations.lean) and [dispatch](../Rust/Logic/Typing/Storage/Dispatch.lean) |
| [Instructions](../Rust/Logic/Typing/Instructions) | Structural obligations for arbitrary lowered bodies |
| [Boundary](../Rust/Logic/Typing/Boundary.lean) and [Link](../Rust/Logic/Typing/Link.lean) | `Rust.Boundary` interprets typed returns and call signatures, then separates local entries from foreign implementations |

Import [Rust.Proofs.Typing](../Rust/Proofs/Typing.lean) for derived
`WellTyped` and `Segment` rules and their supporting lemmas. The
[compatibility proofs](../Rust/Proofs/Compatibility) interpret the Rust
judgments in Rattle, and [coverage proofs](../Rust/Proofs/Coverage)
establish the judgments for imported bodies.

[Type soundness](rust-compatibility.md#type-soundness) combines typing
and borrow safety with the input and call contracts. The default
`partialScene` discharges dispatch progress. The
[linking proofs](../Rust/Proofs/Compatibility/Link.lean) use the same
Rattle contracts throughout.

[Parameters](../Rust/Logic/Typing/Storage/Parameters.lean) describes how a structured
argument supplies multiple reference footprints through a single holder.
[`prepare_values`](../Rust/Proofs/Compatibility/References/Safety.lean)
recovers the holder assertions at the actual argument values.
[`structured_cases`](../Rust/Proofs/Compatibility/Storage/Dispatch.lean)
handles footprints indexed by those values, including a [slice of
unknown length](rust-compatibility.md#slice-indexing).
For an open lowering, `FrameTyping` combines [per-local layouts](../Rust/Logic/Typing/Storage/Frame.lean)
with typing of the reachable arms. The [frame proof](../Rust/Proofs/Compatibility/Storage/Frame.lean)
derives `WellTyped` for the actual prologue and dispatch.
[Arguments](../Rust/Proofs/Compatibility/Storage/Arguments.lean) justifies
loading a tuple of operands and tracks the parameter supplying each
reference argument. [Storage/References](../Rust/Proofs/Compatibility/Storage/References.lean)
connects each tracked pointer to its original footprint and proves
that selected argument cells can be lent to a call. [Operations](../Rust/Proofs/Compatibility/Storage/Operations.lean)
proves the corresponding stores, calls, branches and exits.
[References/Products](../Rust/Proofs/Compatibility/References/Products.lean)
derives variant encodings and byte round trips for untagged products from
their fields. [Storage/Products](../Rust/Proofs/Compatibility/Storage/Products.lean)
relates the product decoder to individual field loads.
[Components](../Rust/Proofs/Compatibility/Storage/Components.lean) separates
the corresponding byte ranges and restores the enclosing stack allocation.

For arbitrary lowered bodies, [Instructions](../Rust/Logic/Typing/Instructions/Body.lean)
recurses over the syntax and [Effects](../Rust/Logic/Typing/Instructions/Effects.lean) handles
primitive operations. [Entry](../Rust/Logic/Typing/Instructions/Entry.lean) supplies the
function boundary and reachable block conditions. The
[runtime entry proof](../Rust/Proofs/Compatibility/RuntimeEntry.lean) connects
both approaches to the actual lowered dispatch. For an open import,
source diagnostics supply the loan schedule.

[Correctness/Compatibility/Loans](../Rust/Correctness/Compatibility/Loans.lean)
applies [Rattle's loan guards](../Rattle/Logic/Typing/Loans.lean) to the
access descriptions used in the [borrow characterization](../Rust/Correctness/BorrowSafety.lean).

[Proofs/Compatibility/Resources](../Rust/Proofs/Compatibility/Resources.lean)
defines `ResourcesFor` for one annotated graph. The
[dispatch and module proofs](../Rust/Proofs/Compatibility/Function.lean)
use it to keep the borrow facts and Rattle obligations on the same graph.
The principal compatibility statements expose the typing and borrow
premises directly.

Lean declaration names are independent of their module paths. These imports
let you compare the two judgments on a local and its projected places.

```lean
import Rust.Logic.BorrowSafety.Places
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
| When can two slice elements be borrowed independently? | [Indices](../Rust/Proofs/BorrowSafety/Indices.lean) relates argument equality and pattern bounds to loan paths. |
| What must hold for returned references, transfers and initialization? | [Origins](../Rust/Proofs/BorrowSafety/Origins.lean), [Routes](../Rust/Proofs/BorrowSafety/Routes.lean) and [Initialization](../Rust/Proofs/BorrowSafety/Initialization.lean) |
| When do block invariants and dataflow characterize the same judgment? | [Blocks](../Rust/Proofs/BorrowSafety/Blocks.lean) and [BorrowSafety/Dataflow](../Rust/Proofs/BorrowSafety/Dataflow.lean) |
| How do these results apply to every function of a crate? | [LinkedCrate](../Rust/Proofs/Coverage/LinkedCrate.lean) for linked code and [OpenCrate](../Rust/Proofs/Coverage/OpenCrate.lean) for parameterized calls |
| How does typing yield entry safety? | [Compatibility/Typing](../Rust/Proofs/Compatibility/Typing.lean) combines typing with borrow safety. [References/Schedule](../Rust/Proofs/Compatibility/References/Schedule.lean) recovers reservations and activations through intervening loan ends. [Storage/Scope](../Rust/Proofs/Compatibility/Storage/Scope.lean) derives access permissions for a spilled cell. |
| Which additional premises yield `Rattle.Checker.Safe`? | [Compatibility/Dataflow](../Rust/Proofs/Compatibility/Dataflow.lean) for transfers, branches and references, [Dispatch](../Rust/Proofs/Compatibility/Control/Dispatch.lean) for loops and [Compatibility/Typing](../Rust/Proofs/Compatibility/Typing.lean) for whole functions |
| How do loan origins justify projected accesses? | [References/Views](../Rust/Proofs/Compatibility/References/Views.lean) relates valid origins to pointer registers. [References/Operations](../Rust/Proofs/Compatibility/References/Operations.lean) derives arm triples. [References/Dispatch](../Rust/Proofs/Compatibility/References/Dispatch.lean) proves entry safety for straight-line bodies and derives `ResourcesFor` for register dispatch. |

[Compatibility proofs](../Rust/Proofs/Compatibility) keep proof-specific
premises in `Spec.lean` alongside the proofs for
[transfers](../Rust/Proofs/Compatibility/Transfers),
[references](../Rust/Proofs/Compatibility/References),
[storage](../Rust/Proofs/Compatibility/Storage) and
[control flow](../Rust/Proofs/Compatibility/Control).
[Source traces](../Rust/Logic/BorrowSafety/Analysis/Paths.lean) describe projected events.
[Dispatch rows](../Rust/Proofs/Compatibility/Control/Spec.lean) connect them to
the actual switch arms. For the structural embedding,
[Storage/Transfers](../Rust/Proofs/Compatibility/Storage/Transfers.lean)
relates each checked read to the writes to its stack home.
[Storage/Operations](../Rust/Proofs/Compatibility/Storage/Operations.lean)
proves the [stack arm rules](rust-compatibility.md#stack-transfers-across-dispatch-arms)
for copies, moves, calls, integer switches, jumps and returns.
[Storage/Dispatch](../Rust/Proofs/Compatibility/Storage/Dispatch.lean)
composes them with allocation, argument spills and input ownership.
[Instructions/Ownership](../Rust/Proofs/Compatibility/Instructions/Ownership.lean)
handles [changes in ownership](rust-compatibility.md#calls-that-change-ownership)
across calls and their success or panic continuations.
[References/Scalars](../Rust/Proofs/Compatibility/References/Scalars.lean)
justifies storing unsigned integers and non-null pointers in either byte order.
[References/Routes](../Rust/Proofs/Compatibility/References/Routes.lean)
handles reference forwarding. [References/Arm](../Rust/Proofs/Compatibility/References/Arm.lean)
connects guarded array accesses and cleanup paths to separate source rows.
[Control/Calls](../Rust/Proofs/Compatibility/Control/Calls.lean) uses the
callee's contract to justify [success and unwind dispatch](rust-compatibility.md#calls-with-two-outcomes).
The invocation property `Rust.NoFault` lives with its
[adequacy proof](../Rust/Proofs/Adequacy.lean).

## Principal claims

`import Rust.Correctness` exposes the following claims in the
`Rust.Correctness` namespace. `import Rust.Proofs` loads the proofs listed below.
`LinkedProgramCoverage` states a coverage property parameterized by an
acceptance predicate, importer and source evidence. The pinned corpus
sets the scope of project validation.

| File | Claim | Scope and status |
|---|---|---|
| [Embedding](../Rust/Correctness/Embedding.lean) | `CrateEmbedding` | [Proved](../Rust/Proofs/Embedding/Structural.lean) for runtime bodies and arbitrary external bindings. The result is structural. |
| Embedding | `LoweringErasures` | [Proved](../Rust/Proofs/Embedding/Lowering.lean) for copy and move, read and take, and borrow and address. |
| [BorrowSafety](../Rust/Correctness/BorrowSafety.lean) | `FunctionCharacterization` | [Proved](../Rust/Proofs/BorrowSafety/Function.lean) using one coherent graph, per-local Rattle loan guards and source permissions. |
| BorrowSafety | `AnalysisCharacterization` | [Proved](../Rust/Proofs/BorrowSafety/Dataflow.lean) for every annotated graph, including cycles. |
| [Coverage](../Rust/Correctness/Coverage.lean) | `LinkedProgramCoverage` | [Proved conditionally](../Rust/Proofs/Coverage/Diagnostics.lean) if every accepted input imports to a crate satisfying `LinkedFrames` and `SourceChecked`. [Corpus evidence](rust-coverage.md). |
| Coverage | `CoverageCriterion` | [Proved](../Rust/Proofs/Coverage/LinkedCrate.lean). Coverage is equivalent to total import on accepted inputs, successful translation and a block certificate for each function. |
| Coverage | `SourceCheckedImpliesOpenCoverage` | [Proved](../Rust/Proofs/Coverage/Diagnostics.lean) for every source-checked crate and every choice of external bindings. |
| [Compatibility](../Rust/Correctness/Compatibility.lean) | `SafetyCompatibility` | [Proved](../Rust/Proofs/Compatibility/Typing.lean) for the single-threaded partial claim from `WellTyped`, `BorrowSafe`, `ValidInputs` and `SoundCalls`. |
| Compatibility | `TypeSoundness` | [Proved](../Rust/Proofs/Compatibility/Typing.lean) for register and stack operations given `WellTyped`, `BorrowSafe`, `ValidInputs`, `SoundCalls` and `DispatchProgress`. |
| Compatibility | `RuntimeEntrySoundness` | [Proved](../Rust/Proofs/Compatibility/RuntimeEntry.lean) for every runtime MIR lowering. [Entry safety](rust-compatibility.md#runtime-entry-soundness) follows from `FrameTyping` with the other four premises of `TypeSoundness`, or a checked graph with instruction conditions. |

## What the comparison means

[`Rust.BorrowSafe`](../Rust/Logic/BorrowSafety/Function.lean) takes a source
description and a Rattle function. It requires an ordered graph shared
by all locals. [Translation](../Rust/Translation/Projection/Borrow.lean) supplies
the source graph for supported Rust MIR. The [characterizations](../Rust/Correctness/BorrowSafety.lean)
relate this predicate to loan guards, source permissions and dataflow.
[Safety compatibility](rust-compatibility.md#type-soundness) combines
`BorrowSafe` with `WellTyped`, `ValidInputs` and `SoundCalls` to derive
entry safety for the same function.
See the [scope and assumptions](rust.md#function-wide-borrow-safety).

For multiple possible origins of a call result or indexed read, see the
[static alternatives](../Rust/Logic/BorrowSafety/Analysis/Alternatives.lean) and their
[coverage proofs](../Rust/Proofs/BorrowSafety/Alternatives.lean).

For the block analysis, start with the [entry facts and transfer rules](../Rust/Logic/BorrowSafety/Analysis/Dataflow.lean).
The [analysis characterization](../Rust/Correctness/BorrowSafety.lean)
concerns the static judgment. The [compatibility statements](../Rust/Correctness/Compatibility.lean)
distinguish the ordinary partial claim from general claims that require
an explicit `DispatchProgress` proof.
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
Lean also characterizes [the remaining static checks](rust-compatibility.md#what-safe-can-recover)
given `Checker.Safe` at body entry. For [a reference load](rust.md#reading-through-a-reference),
the [forward implication](../Rust/Proofs/Compatibility/Typing.lean) needs
[read permission](../Rust/Logic/Typing/References/Types.lean) from the argument's type.
The proof uses Rattle's holders to
recover that permission. The comparison also covers
[projected loads and stores](rust.md#memory-access-through-product-fields),
[reborrows across dispatch arms](rust-compatibility.md#references-across-dispatch-arms),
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
[recursive ownership](../Rust/Logic/BorrowSafety/Analysis/Families.lean). The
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
