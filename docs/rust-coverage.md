<!-- Local: Source coverage and recursive ownership in the Rust borrow projection. -->
# Does rustc acceptance imply BorrowSafe?

The Rust 1.100.1 corpus below sets the scope of project validation.
Lean proves the conditional implication from
[source diagnostics](#what-lean-proves-for-all-source-checked-programs).
The projection needs source facts such as last uses and lifetime bounds,
and it can reject an unsupported type or access. An earlier example of
that failure, a move of a recursive tree with mutable leaves, now has
a positive proof.

The [open import theorem](rust-embedding.md) covers runtime control
flow even for bodies whose layouts or callees are unknown. This leaves
two separate obligations for `LinkedProgramCoverage`. First, the
executable translator must link every accepted program. For example,
[`format_values`](../tests/rust/open.rs) uses safe standard library calls
that open capture accepts but the linked exporter cannot yet resolve.
Second, the projection needs the borrow evidence for every item.
The open importer can now supply the type structure for this projection.
The proof still needs the source facts.

## Automated projection coverage

The Rust 1.100.1 scan used the [published Borrow Calculus manifest][borrow-calculus-manifest]
of 4,274 test variants. On aarch64 macOS, the open exporter and Lean parser
produced 1,734 captures containing 7,027 MIR bodies. The scan checked access
and transfer projection on 48,766 rows using compiler evidence and the
built-in and inferred call summaries. It opted into final-use projection and
retried with symbolic families when concrete layouts were unavailable.
All bodies have local projections. With baseline evidence, 4,630 project fully and 2,397
have one or more pending effects. With the [scoped contracts](#measured-coverage-with-explicit-contracts),
5,810 bodies project fully. All 7,027 have a [parameterized projection](#parameterized-projection).

### Local corpus files

The ignored `.external/` directory holds the local corpus inputs and scan
scripts. The ignored `.evidence/` directory holds saved run inputs and
results. The corpus Make targets default to `.evidence/rustc-ui/borrow-calculus`.
Set `RUST_UI_CORPUS` to use another capture of the pinned corpus. Fresh scans,
generated proof batches, and compiler caches go into `build/`. Save the exact
captures, source evidence, proof scripts, results, and source revisions for
runs used in coverage claims.

### What Rust carries across a call

The MIR borrow checker uses the callee's function signature. It instantiates
bound lifetimes at the call, normalizes the signature, and checks the argument
and destination types. When it borrow-checks a closure, it can propagate
outlives requirements to the enclosing body. Those requirements are checked at
the closure creation site. [MIR call checking][rustc-call-checking] ·
[Closure constraints][rustc-closure-constraints]

We can use the same type and lifetime facts to constrain an explicit effect.
For example, `fn pick<'a>(x: &'a T, y: &'a T) -> &'a T` constrains the
result's lifetime while leaving its origin open. An effect summary can identify
that origin, describe updates through arguments and specify what happens
on unwind. A trait method's signature constrains all implementations. Effects
that depend on the implementation require an explicit contract for the
selected callee. [Projection inputs](../Rust/Translation/Projection/Routes.lean)

### Baseline pending effects by callee

The 8,519 pending sites form 991 groups. For external calls, the report groups
by the exported compiler identity and merges aliases such as the `core`
and `std` paths for `Iterator::next`. Local definitions are keyed within
their capture so unrelated fixtures can use the same name. An unresolved
function pointer or inline assembly remains a site-specific group.

| Effect | Sites | Groups |
| --- | ---: | ---: |
| External declaration | 6,898 | 264 |
| Captured local callee | 1,239 | 495 |
| Other local declaration | 365 | 215 |
| Indirect call | 11 | 11 |
| Inline assembly | 6 | 6 |

One declaration can need several contracts for different implementations or
instantiations. A parameterized contract can cover multiple sites. The
table estimates coverage if explicit contracts resolve every site for the
callee and all callees above it. A body is counted as newly complete only
when every pending site in that body is covered.

| Callee | Sites | Cumulative share of pending sites | Additional complete bodies |
| --- | ---: | ---: | ---: |
| `core::panicking::assert_failed` | 1,708 | 20.05% | 203 |
| `PartialEq::eq` | 887 | 30.46% | 297 |
| `Deref::deref` | 394 | 35.09% | 325 |
| `fmt::Arguments::new` | 307 | 38.69% | 325 |
| `fmt::rt::Argument::new_display` | 237 | 41.47% | 416 |
| `Fn::call` | 218 | 44.03% | 539 |
| `Index::index` | 183 | 46.18% | 565 |
| `Clone::clone` | 168 | 48.15% | 629 |
| `Iterator::next` | 149 | 49.90% | 652 |
| `FnMut::call_mut` | 148 | 51.64% | 740 |

Resolving these ten groups would bring full projection to 5,370 of 7,027
bodies.

### Measured coverage with explicit contracts

The [scanner](../tools/ScanProjection.lean) reruns the production access
and route checks after supplying effects. Each profile includes the previous
one. All four runs covered 1,734 captures and 7,027 bodies with zero local
gaps. A body counts as complete only when both refusal lists are empty.

| Profile | Rows | Complete bodies | Pending bodies | Pending sites |
| --- | ---: | ---: | ---: | ---: |
| baseline | 48,766 | 4,630 | 2,397 | 8,519 |
| assertions | 48,766 | 4,833 | 2,194 | 6,811 |
| library | 48,774 | 5,285 | 1,742 | 3,666 |
| scoped | 48,774 | 5,810 | 1,217 | 2,226 |

The [assertion contract](../Rust/Translation/Projection/AssertFailed.lean)
matches direct external four-argument calls to `core::panicking::assert_failed`
with a never destination and no normal successor. It assumes unwinding
preserves caller reference origins, including through formatting callbacks
and panic hooks. All 1,708 sites resolved, retaining all 490 cleanup edges.

The [library contracts](../Rust/Translation/Projection/Contracts.lean)
assume the selected implementations obey the specified origin and
writeback rules. All 887 `PartialEq::eq` sites have two shared arguments
and a Boolean result. Preservation of projected cells on both exits is
an additional assumption. Simple dereference and indexing results borrow
the receiver. Identity conversions forward matching components. Successful
unwraps select the payload variant. Iterator adapters store the iterator and
callback in their compiler-declared fields. Uninitialized boxes carry no
active payload. Formatting arguments, slice iterators and borrow guards
carry empty marker fields. The external contract must preserve the lifetime
and validity of the underlying raw pointers.
`Cell::get` reads the payload and `Cell::set` installs its replacement
before dropping the old value. Explicit unwind writes add eight rows.

The scoped profile additionally assumes no escape, retained views or
alias writes at the selected sites. The scalar-result rule checks for
absence of projected result components, opaque argument families and
reference cells under dereferences. Captured callees can also return a
shared argument through a chain of unique aggregate assignments. This
resolved 170 calls to the two captured `Allocator::alloc` definitions.
All of these assumptions are opt-in. They leave the default import unchanged.
Supply a different `SiteResolver` for implementations with other effects.
Projection coverage alone does not establish `BorrowSafe`, which requires
compatible effects and a loan witness.

The scoped run leaves 1,478 external sites, 366 captured calls, 365 local
dispatches, 11 function pointers and 6 assembly sites. The largest groups
are `Fn::call` (157), `FnMut::call_mut` (128), `Iterator::next` (98),
`Future::poll` (78) and `Deref::deref` (64).
The report writes all 684 groups to `pending.tsv` and every pending
block and row to `scan.jsonl`.

### Parameterized projection

[Parameters.project](../Rust/Translation/Projection/Parameters.lean)
compiles local routes and typed external operations into one control-flow
graph per body. A failed supplied effect or local route fails the graph.
A missing effect produces a parameter keyed by the original block. Its
signature retains the MIR terminator, operand and destination types, moves,
component paths, region annotations, variant guards and family identities.
Each action applies at its operand offset. A normal exit can supply results
and writebacks. Unwind and terminal actions can update cells without
installing a return value. An unwinding call with a normal successor gets
separate outcome rows even when unwinding leaves the function.

| Profile | Bodies with open graphs | Open rows | Normal actions | Unwind actions | Terminal actions |
| --- | ---: | ---: | ---: | ---: | ---: |
| baseline | 7,027 | 55,490 | 6,807 | 6,761 | 1,712 |
| assertions | 7,027 | 55,490 | 6,807 | 6,761 | 4 |
| library | 7,027 | 52,178 | 3,662 | 3,616 | 4 |
| scoped | 7,027 | 51,094 | 2,223 | 2,208 | 3 |

`Graph.bind` takes a state observation and an effect interpretation for
each action. Any missing interpretation fails binding. `Graph.symbolic`
keeps the interpretation in the state and requires it to stay fixed
across a transition. The result and writeback functions read the same
pre-call state. The client supplies admissibility, lifetime bounds, alias
conditions and the external memory relation. A graph with symbolic
parameters is conditional on that environment. The scan makes no claim
that every such environment is realizable or that it proves `BorrowSafe`.

The scoped graph has 666 result components with family origins and
2,128 possible writeback cells across the 2,226 parameters.
The scanner flags 22 sites with `needsFamilyOrigin`. They have no arguments
and return a family with no variant guard. For example, capture `0120.json`
calls `Foo::method` in `test<T: Foo>`. The opaque result has a `Send` bound
but no specified origin. There is no input to forward, no inactive variant,
and `familyRoute` rejects a fresh or static scalar origin for a family.
The parameterized interface represents a family origin as a function of
the suffix path. A concrete interpretation must supply that function or
provide more precise type evidence. The separate [caller scan](rust-judgments.md#caller-interfaces)
can also require an independent exclusive family as a site contract.
This obligation applies at every suffix for a specific family key.

The scan checks the symbolic binding, the rejection of missing bindings,
the exit set for every parameter and the target of every successor edge.
For bodies with no parameters it also compares events, successors and
routes against the original projection. The regression check compares
the parameter blocks with the remaining sites for every body.

Run the profiles and check the pinned corpus from the repository root.

```sh
lake build scanProjection
for profile in baseline assertions library scoped
do
  python3 tools/projection_coverage.py "$profile" \
    .evidence/rustc-ui/borrow-calculus/captures "build/open-projection/$profile"
done
python3 tools/check_projection_coverage.py build/open-projection/{baseline,assertions,library,scoped}
```

[borrow-calculus-manifest]: https://github.com/AeneasVerif/charon-borrow-checker/blob/163935518103d91a05fc38cb2ab36c2c56d86f29/docs/borrow-check-evaluation-results.tsv
[rustc-call-checking]: https://doc.rust-lang.org/stable/nightly-rustc/src/rustc_borrowck/type_check/mod.rs.html
[rustc-closure-constraints]: https://rustc-dev-guide.rust-lang.org/borrow_check/region_inference/closure_constraints.html

## Judgment sample

Run `make rust-judgments` to export nine local functions and check three
rustc diagnostics. With the pinned UI captures available, run
`python3 tools/check_rust_judgments.py --corpus .evidence/rustc-ui/borrow-calculus`
afterwards to include five accepted corpus bodies.

The runner checks both judgments on every selected function and adds
three uniform transfer proofs. The conditional in `pick` exercises both
successors and their join via `rust_dispatch`. The comparison and cast
examples use `rust_straight`. See the [full scan](rust-judgments.md)
for coverage and proof boundaries.

The runner links each body in isolation on x86-64. It supplies scalar Copy
permissions, input reference layouts and result types, and instantiates
generic identity functions at u32. The kernel checks the result types
against the lowering for the typing examples. `rust_typed` and
`rust_registers` construct evidence for the existing transfer and direct
rules. The value-flow argument now permits dereferences through preserved
input references and requires mutable access for writes through them.
`rust_borrow` checks all successor walks within a bound. Running out of
fuel leaves the goal open.

rustc rejects reuse after move (E0382), uninitialized reads (E0381) and
reassignment to an immutable local (E0384) before optimized MIR export.
For each diagnostic, `rust_reject` proves the negation of `BorrowSafe`
on a separately modeled access trace. The correspondence between the
Rust snippets and those traces is supplied by the test author.

## From open MIR to BorrowSafe

Use `import Rust.Proofs.Coverage.Import` for the
[projection](../Rust/Translation/Projection/Import.lean) and
[borrow proofs](../Rust/Proofs/Coverage/Import.lean).
Import `Rust.Proofs.Compatibility.RuntimeEntry` for the entry safety result
in step 4.

1. Given an open document `d`, obtain `d.borrowView args = .ok ⟨c⟩`.
   Omit `args` when all selected items have concrete shapes. The result
   wraps the array `c` in a `BorrowView`. Given a view `v`, use `v.functions`
   for source analysis. Call identities in this array belong to the compiler session.
   Passing the view directly to `Rust.translate` is a type error.
   `Rust.Coverage.borrow_view_bodies` proves
   `c.map Rust.MIR.Function.body = d.mir`. Every body keeps its index,
   including uncalled functions and any coroutine drop bodies.
2. Supply `facts : Nat → Rust.Translation.BorrowEvidence` and establish
   `Rust.Coverage.SourceChecked c facts`. For a successful `parseOpen`,
   `source_checked_of_parseOpen` discharges the runtime MIR condition.
   The remaining `ProjectionChecked` premise checks each item's accesses
   and reference transfers with its own argument and local counts.
3. Apply `Rust.Coverage.imported_borrow_safe` to the two proofs and any
   structural interface. It gives a typed module `m` embedding `d.mir`.
   For every input index `i` it gives a function `f` with
   `m.lower[i]? = some (some f)` and
   `Rust.BorrowSafe ((facts i).source c i (some f)) f`.
4. [`Rust.Compatibility.imported_type_soundness`](../Rust/Proofs/Compatibility/RuntimeEntry.lean)
   takes the same borrow projection, `SourceChecked` proof and interface.
   It identifies the actual dispatch and a checked graph at each index.
   For [Rattle entry safety](rust-compatibility.md#runtime-entry-soundness),
   supply `FrameTyping`, `ValidInputs`, `SoundCalls` and `DispatchProgress`.
   In `partialScene`, `partial_progress` proves the last premise. Alternatively,
   prove `Instructions.Conditions` for the recovered graph.

In the [open call proof](../tests/rust/OpenBorrow.lean.in),
[`forward`](../tests/rust/open.rs) passes a mutable reference to
`upstream::indirect` in a separately compiled crate. The caller supplies
a summary keyed by the call block and the callee's compiler definition ID.
It says the returned reference comes from argument zero. The caller also
marks the last use that appears as a copy in optimized MIR. Lean proves
that removing the summary while keeping the other facts fixed makes
`BorrowSafe` impossible for this projection, for every target function.
The [recursive examples](../tests/rust/Recursive.lean.in) use the same
region assignments and last-use information for open and linked captures.

The [direct call examples](../tests/rust/Calls.lean.in) use explicit
effects on caller-owned cells. `hand_off` proves `BorrowSafe` for a call
that exchanges two fields of one mutable pair. `test_lamps` specializes
the callee contract to index zero. It checks the projected events and
transfers at both calls and the final origins of the result and cell.
These checks leave the callee implementation and other indices open.

In this example rustc copies a mutable slice out of a tuple before each
call. `BorrowInfo.reborrows` supplies one-based statement keys in the
borrow projection, using the same numbering as `activations`. A key must
identify a copy of a mutable reference into a distinct temporary of
the same type. A retagging copy can pass a whole incoming reference
through that temporary directly to the next call, or select a mutable
reference using only fields of an incoming value. In the latter case
the new loan covers the pointee of that field. Its lifetime, accessibility
and lack of conflicting uses still require proof. Duplicate, overlapping
or missing keys fail validation. `BorrowInfo.moved` separately identifies
the last uses of the temporaries by event offset.

The optional [`BorrowInfo.consumeFinalUses`](../Rust/Translation/Projection/Consumption.lean)
policy projects eligible mutable pointer temporaries as reborrows. It
can consume an opaque family on a final MIR copy. The traversal checks
for repeated uses, address exposure and uses on successors, including
cleanup and back edges, up to a whole redefinition or storage boundary.
This chooses a stricter use of the copied value. It neither recovers
erased Rust source syntax nor establishes permission to move it.

An implicit reborrow at a call operand has no such assignment. For
[`revisit`](../tests/rust/Effects.lean.in), `BorrowInfo.callReborrows`
names the two receiver operands by block and argument index. The
projection assigns temporary locals before computing reference types,
loan keys and transfer offsets. Both the argument table and access
graph must use this expanded numbering.

For a conditional contract, `BorrowEvidence.projectCalls` constructs a
[projection](../Rust/Translation/Projection/Borrow.lean) with an edge
for each distinct effect. Bind it to the linked function with
`Projection.bind`. The proof for `dispatch` checks all reachable prefixes
of both branches with [`paths_checks`](../Rust/Proofs/BorrowSafety/Function.lean).
Each branch pairs its return with its own store. Choosing one of those
summaries and projecting it alone only tests that particular case.

The borrow theorem concerns the supplied evidence on the lowered functions.
It does not validate the external implementation against its summary,
derive evidence from rustc acceptance or establish Rattle's `Checker.Safe`.
See [structured capture](rust.md#structured-mir-import) for which type
shapes the projection can read.

## Audit of the evidence used by BorrowSafe

`BorrowSafe` asks for a graph whose rows match a `Flow.Source`. Every
finite prefix must satisfy the reference-flow rules in `AllowedAt` and
the per-local rules in `AcceptsFrom`. The graph supplies the placement
of loan ends. The projection fixes the source events and transfer
routes before that graph is chosen. [Function rules](../Rust/Logic/BorrowSafety/Function.lean),
[place rules](../Rust/Logic/BorrowSafety/Places.lean), [projection](../Rust/Translation/Projection/Borrow.lean).

| Rule | Evidence used and where it comes from |
|---|---|
| `Matches` | The projection supplies ordered events, successors, normal-return markers and routes at exact event offsets. It renumbers the MIR locals and distinguishes normal and unwind edges for calls and drops with separate effects. `Matches` checks reachable rows, bounds on local indices in the target frame, and final result moves. Optional flag splitting needs the relevant flag locals and computes their values. [Block projection](../Rust/Translation/Projection/Paths.lean), [flag splitting](../Rust/Translation/Projection/Flags.lean). |
| `read`, `inspect`, `write`, `deinit`, `destroy` | Typed place traversal supplies the local, field, index and referent path. Reads preserve the copy or move mode, with `BorrowInfo.moved` supplying erased last-use moves. Inspection records access to a live place, such as an enum discriminant, without copying its reference components. Storage markers and normal and unwind paths supply the deinitializations and drops. `destroy` identifies a declared capture or saved field through an exclusive frame reference. Destruction through an exclusive reborrow retires the lender views so the field cannot reappear when the loan ends. [Access extraction](../Rust/Translation/Projection/Access.lean), [block projection](../Rust/Translation/Projection/Paths.lean). |
| Per-local `AcceptsFrom` | Arity identifies the initialized input locals. The ordered trace supplies the first binding write and every subsequent copy, move, loan or update. `BorrowEvidence.permissions` supplies `Copy` and place mutability. The judgment checks initialization and loan conflicts using path overlap. Slice distinctions depend on the supplied `SliceIndices` partition, with stable index bindings checked against the MIR. [Place rules](../Rust/Logic/BorrowSafety/Places.lean), [index checks](../Rust/Translation/Projection/Indices.lean). |
| `borrow`, `borrowField` | A projected `Ref` supplies the owner path, mutability, destination and a statement key. `reference` and `fields` give the kinds of destination slots. `Through` and `LoanFits` use the current origins and lenders, computed from earlier steps, and the supplied region names and bounds. The normalizers can restore some lowered Box borrows by matching their pointer capture and use. Erased reborrows outside those recognized patterns need explicit evidence such as `reborrows` or `callReborrows`. [Box normalization](../Rust/Translation/Projection/Box.lean), [reborrow normalization](../Rust/Translation/Projection/Reborrow.lean), [routes and metadata](../Rust/Translation/Projection/Routes.lean). |
| `reserve`, `activate`, `finish` | `BorrowInfo.activations` maps the borrow to its activating call, including when MIR retains a `TwoPhaseBorrow` marker. The phase plan checks that the call takes the borrower as an operand. The witness places `finish` steps where the rules permit them. `Regions.lasting` supplies keys whose loans escape into caller-owned storage and cannot end in the current frame. [Phase plan](../Rust/Translation/Projection/Routes.lean), [region inputs](../Rust/Logic/BorrowSafety/Regions.lean). |
| `route` | Assignments supply sources, destinations and reference-component links from types and operands. Constructors identify absent variant components. Call summaries supply argument-to-result links, installed references, retained receivers, disjoint views, and region or storage requirements. The rule checks those claims against the incoming origins, component types and lender bounds. Conditional calls need a summary for each effect. The link between an external implementation and its summaries is a separate contract obligation. [Route extraction](../Rust/Translation/Projection/Routes.lean), [type and call contracts](rust-compatibility.md#type-soundness). |
| `giveBack` | The result local comes from arity, and normal return sites come from MIR. The component and variant paths identify what can escape, including a legitimately absent payload. The judgment follows each remaining origin and its lenders. `outlivesResult` and `Regions` supply the result lifetime policy and named bounds. [Return rules](../Rust/Logic/BorrowSafety/Steps.lean), [region inputs](../Rust/Logic/BorrowSafety/Regions.lean). |

Three limits matter for coverage.

- **Erased source facts.** Runtime MIR omits some permissions, move and
  borrow information, and named lifetimes. For example, leaving a temporary
  region unspecified defers the named bound in `LoanFits`. The proof still
  checks loan keys, and the audit must justify where a region can be omitted.
  [Region rules](../Rust/Logic/BorrowSafety/Regions.lean), [loan rules](../Rust/Logic/BorrowSafety/Steps.lean).
- **Call effects.** Each `CallSummary` accounts for every reference result,
  either with an origin or an inactive variant path. A call can use different
  summaries for different result variants. A terminal call or cleanup edge
  checks argument lifetimes and installs reference updates without writing a
  result. An explicit unwind effect on `Continue` gets an exit row even
  when there is no local cleanup block. A `Drop` can have separate effects
  for its normal and unwind exits. Both consume the same place. A single
  destructor effect applies on both exits. Omitting the destructor summary
  assumes its reference cells are preserved, as does omitting a call's
  unwind effect. A source audit must justify those assumptions. [Call
  projection](../Rust/Translation/Projection/Routes.lean), [terminator
  accesses](../Rust/Translation/Projection/Paths.lean).
- **Correspondence.** The projection keeps discriminant successors and
  downcast paths, and trusts the compiler to use a downcast only on paths
  where its variant is active. A graph that passes the rules proves
  `BorrowSafe` for that projection. Coverage also requires showing that
  import and projection succeed, that the supplied evidence describes the
  source, and that every accepted source admits such a graph. [Coverage
  criterion](#what-lean-proves-for-all-source-checked-programs).

The [call outcomes fixture](../tests/rust/CallOutcomes.lean.in) proves
`BorrowSafe` for both outcomes of a call returning an optional reference,
a diverging call with a borrowed input, a call that reports the same
reference store on normal exit and unwind, and a destructor that installs
a reference. The negative controls reject a returned component marked
both present and absent, a diverging call with an unsatisfied lifetime
precondition, and an unwind store with an insufficient lifetime bound.
Each test uses fresh [Rust 1.100.1 MIR](../tests/rust/call_outcomes.rs).
The [destructor outcomes fixture](../tests/rust/drop_outcomes.rs) checks
at runtime that each exit publishes a different reference. Lean checks
the two projected routes and proves `BorrowSafe` for their caller.
[Destructor proofs](../tests/rust/DropOutcomes.lean.in).

## Generic arguments and library fields

The same MIR body can carry different loans at different instantiations.
For example, moving a `Range<u8>` transfers no references. Moving a
`Range<&mut u8>` transfers two independent mutable references. The
[exporter](../tools/mir-export/src/open.rs) reads both fields from the
library declaration and substitutes its arguments. Lean then resolves
the remaining parameters of the function being checked.

For the [array function](../tests/rust/open.rs), this choice of
`BorrowArgs` asks Lean to check `T = &mut u8` and `N = 2`.

```lean
import Rust.Proofs.Coverage.Import
open Rust.Translation.Import

def arrayArgs (f : OpenItem) : BorrowArgs where
  argument
    | 0 => some (.ref .Mut f.types.size)
    | 1 => some (.constArg 2)
    | _ => none
  extra := #[.int .u8]
```

Pass `arrayArgs` to `d.borrowView` on a capture of `array`. Binder
numbers come from rustc. The first extra type occupies slot
`f.types.size`, so existing MIR indices stay valid. For an associated
type, `associated` takes the declaration ID and the body-local type
index. In the [Lean tests](../tests/rust/OpenArguments.lean.in),
`A::Entry` and `B::Entry` have the same declaration but different
indices. Lean proves coverage with a mutable reference for one and a
shared reference for the other.

The caller is responsible for choosing arguments that satisfy Rust's
bounds and for supplying the corresponding lifetime facts. Each proof
applies to the chosen instantiation. All instantiations share the
original MIR bodies by `borrow_view_bodies`.

### Hidden references and opaque types

The buffer in `Vec<T>` uses raw storage and a `PhantomData<T>` marker.
The [projection](../Rust/Translation/Projection/Import.lean) follows
the hidden type edge before deciding which loans to track. It also
checks box allocators and `MaybeUninit<T>`. When `ownedOnly`
can rule out references, as for `Vec<u8>`, no loan is needed. Otherwise
the projection assigns a [family](#moving-recursive-owners) to the
payload. Moving `Vec<&mut u8>` then moves all element origins together.
Two different element paths can still have different origins.

A family is a logical slot keyed by the compiler type index. Its
exclusive transfer rule prevents splitting, merging or copying it.
The [existing family proofs](../Rust/Proofs/BorrowSafety/Families.lean)
apply to every suffix under the slot. The rule conservatively covers
potential references, including those in a possibly uninitialized
payload. It does not imply the presence of an initialized element.

The [layout projection](../Rust/Translation/Projection/Layout.lean)
keeps a box allocator distinct from the pointer header and owned payload.
Erasing a boxed value with no loans leaves its possible loan family
inactive. Where the concrete layout is recoverable, the projection
follows unsizing, whole forwarding and aggregate fields. Borrowing such
a value mutably requires a compatible writeback contract.

Union fields alias one storage location. Loan-free fields overlap at the
root. Compatible reference views share slots, and constructing a scalar
arm leaves those slots inactive. Writing raw pointer bits to a union of
a shared reference and unit supplies no live reference. Incompatible
views remain opaque. Opaque aliases and unavailable coroutine layouts
also use families. Local coroutines can use the captured frame layout.

A shared reference to a hidden payload carries a shared dependency
at a separate path. Copying that view preserves the dependency and
does not expose or duplicate the owner. A shared coercion to a trait
object keeps the outer loan and groups the erased shared origins.
Several sources for the same group still require `Uniform` in a single
route. Owned families and mutable element families retain the exclusive
transfer rule. Ordinary fields of an opaque payload cannot be selected.
Taking a reference out of a vector needs additional evidence about the
library and the selected element. A valid Rust copy can also fail the
exclusive transfer rule.

The [open proofs](../tests/rust/OpenArguments.lean.in) cover moving a
vector, nested vectors, a boxed slice, `MaybeUninit` and a boxed trait
object. In the last case rustc emits a copy for the final use. Omitting
the source move fact makes the transfer fail.

### Slices of references

Open and linked MIR expose the same reference components for a slice.
In `&'a mut [&'b mut u32]`, the header loan has path `[]` and the
element family has path `[.behind, .left]`. The two lifetimes can differ.
For a slice of products, each reference field adds its own path below
that prefix. A whole transfer preserves each family's suffixes, including
the element index, without assuming a length or a nonempty slice.

A shared slice of elements with shared dependencies uses one origin
group per path, retaining the conditional prefixes of nested variants.
A zero-length array contributes only the outer loan to these groups. For example, coercing
`&[&T; 2]` to `&[&T]` keeps the header loan and links both array elements
to the same group. If `T` is opaque, a second group retains both hidden
dependencies. Each group still requires `CanRoute.Uniform`. The
[executable check](../tests/rust/Open.lean.in) tests the five links.

For a fixed-size array pattern with reference elements, the projection
maps the selected interval back to the original element slots. A move
or drop consumes the selected slots individually. A copy conservatively
reads the enclosing array and transfers just the selected origins.

The [projection](../Rust/Translation/Projection/Layout.lean) records a
read of each dynamic index. A unique constant definition, including
checked addition or subtraction that fits in `usize`, can select a
fixed-array slot. Otherwise an indexed copy can list all possible
origins. The safety rules still forbid duplicating exclusive references.
Reading or writing through a selected reference checks both the header
and the element. By default slice indices share a loan path. This permits reads and writes through references
while excluding a transfer that would overwrite a whole family for one
index.

For a scalar load or constant store through an element of type `&mut T`,
rustc can first copy the pointer into a temporary without retagging.
`accessBody` combines the two adjacent statements for borrow projection
only. It checks for remaining uses of the temporary across the function,
including call edges. The executable translation keeps both statements.
The [slice proofs](../tests/rust/SliceReferences.lean.in) check the
projected paths, a shared reference return, a scalar read and a store.
They also test that an extra use of the temporary blocks this projection.

### Distinguishing slice elements

[`BorrowInfo.indices`](../Rust/Translation/Projection/Indices.lean)
controls the paths used throughout one projection. A distinguished
element has a path `elementSlot i` under the left branch. Unselected
elements keep their original group or family under the right branch.
The projection uses the same partition for accesses, transfer routes,
regions and the entry and result components. Runtime MIR and the
two-word slice representation stay unchanged.

| Plan | Evidence and scope |
|---|---|
| `.whole` | The default keeps all indices together. |
| `.pattern front back` | A MIR constant index selects a position from the start or end. Its minimum length must accommodate both counts. In `[first, .., last]` the minimum is two. |
| `.stable values` | Each pair gives a MIR local number and its index value. The projection checks for stable `usize` bindings, rejects duplicate bindings and assigns equal values the same slot. |

Arguments get their values from the supplied evidence. A temporary
must receive its stated value from a single 64-bit `usize` literal in
the entry block before any use. The projection checks for further
writes, moves or escaping addresses across the whole function, including
cleanup edges. The [`set_first` test](../tests/rust/IndexSelection.lean.in)
checks the store route for `slots[0] = next` and rejects a mismatched
literal, a read before initialization and a second assignment.

For slices, a proof for one assignment of index values covers its
equality case. Fixed arrays of references already have one slot per
position. For these arrays the stable index plan uses the concrete index and
rejects values outside the array. For unrestricted inputs, cover every
possible selection. Different parameter names alone give no proof of
disjointness. The [index lemmas](../Rust/Proofs/BorrowSafety/Indices.lean)
relate equal values to equal slots, separate the two ends of a pattern
and prove exactly when a second exclusive loan is allowed. Dynamic
indices that change during execution and mixtures of pattern and
stable indices need more evidence. A successful projection alone
does not establish bounds safety.

The [update proofs](../tests/rust/SliceUpdates.lean.in) use fresh MIR.
`set_slot` moves an exclusive reference into one slot and preserves the
remaining family. `set_then_get` writes one shared reference and reads
one back. For equal indices its result comes from the incoming value.
For unequal indices the result comes from the original slice. The
`clear_ends` proof keeps both exclusive loans live across the stores.
[`swap_slot`](rust-compatibility.md#replacing-a-reference) checks an
exchange through a temporary borrow.

The [array and reborrow proofs](../tests/rust/IndexSelection.lean.in)
check three more optimized bodies. For each in-bounds index of a
four-element array, `set_panel` moves an exclusive reference into the
selected slot and `forward_set` copies a shared reference through two
exclusive pointers. In the latter, `accessBody` folds an unretagged
pointer temporary into the adjacent store only when no other uses
remain. The source value must be an independent whole local.

In `leading`, rustc emits a terminal unretagged copy for
`&mut *values[0]`. The projection restores a reborrow for this specific
return form through a mutable slice argument. The same rule handles
`&mut **cell` through a mutable reference argument. Both require named
regions for the outer borrow and the result, and no reference components
within the selected referent. The projection keeps the same accesses for
both shorter and longer result lifetimes. [Borrow safety](../Rust/Logic/BorrowSafety/Function.lean)
requires both the outer borrow and the element to outlive the result.
The slice tests lengthen the result beyond the outer borrow in one case
and remove the element's outlives bound in another. Both changes leave
the executable body unchanged.

### Nested reborrows

The [lifetime fixtures](../tests/rust/lifetimes.rs) use `'b: 'a` and
`'a: 'r`. For `x: &'a mut &'b mut u32`, returning `&mut **x` for
`'r` is valid. Returning it for `'b` would require the missing bound
`'a: 'b`. The same distinction applies to a field of a tuple behind
two mutable references. In that case rustc creates a temporary pointer
and the projection restores the first reborrow from source evidence.
When the stored reference is shared, copying it out for `'b` is valid.

The [Lean proofs](../tests/rust/Lifetimes.lean.in) establish
`BorrowSafe` for all three linked functions. For each mutable case they
also prove `¬ BorrowSafe` after changing just the result lifetime.
Both signatures have the same access row. The
[first_reborrow lemma](../Rust/Proofs/BorrowSafety/Overlap.lean) rules
out ending the temporary loan before borrowing its field.
`make rust-import-check` separately checks that Rust 1.100.1 rejects
both longer signatures. Their Lean comparisons use the accepted
bodies because rustc emits no runtime MIR for the rejected sources.

### Array repeats

In the open [array examples](../tests/rust/patterns.rs), the count in
`[x; 2]` is compiler constant **index zero**. The projection reads
the separate length table, resolves a const parameter with the same
arguments used for the array type and checks the destination length.
Unknown and mismatched lengths fail even for arrays of scalars.

The [repetition tests](../tests/rust/OpenArguments.lean.in) check one
operand read and two links to the same shared origin for both `again`
and `splat`. The coverage proof supplies the operand's last use. An
exclusive origin cannot initialize two elements. The [transfer
checker](../Rust/Proofs/Coverage/TransferChecks.lean) uses the same
uniqueness condition as `CanRoute`, and Lean proves its sufficiency.

## Moving recursive owners

Rust 1.100.1 accepts [this tree](../tests/rust/exclusive_tree.rs)
with unsafe code forbidden.

```rust
pub enum Tree<'a> {
    Leaf(&'a mut u8),
    Node(Box<Tree<'a>>, Box<Tree<'a>>),
}

pub fn identity(t: Tree<'_>) -> Tree<'_> {
    t
}
```

Each value is finite. Its type puts no bound on the number or depth of
independent mutable references. Enumerating reference fields by repeatedly
expanding the type used to fail even for `identity`.

The [adapter](../Rust/Translation/Projection/Layout.lean) follows boxed edges between
nominal types. It visits each reachable type once, collecting every
reference field and boxed edge from every variant. A declaration is
identified by its type index, field path and mutability. Two fields
can have the same erased type and different region bounds.

Each recursive box has one component per reachable declaration. This
component denotes a **family of paths**. Moving it from slot `s` to slot
`d` retains the origin of `s ++ p` at `d ++ p` for every relative path
`p`. For multiple declarations the slot contains a logical index under the
opaque payload. It is a name for the static analysis, never a runtime
offset. The adapter checks that the names are distinct.

For example, `Tree::Node(left, right)` moves two owners. Following the
same suffix into the two branches still leads to different input locals.
Moving an existing tree into `Box::new` adds one outer prefix. The adapter
exposes the immediate components at that allocation destination to keep
the origins separate. Rustc prints the last use of the tree as `copy`.
The source move fact is required to transfer exclusive ownership.

The [specification](../Rust/Logic/BorrowSafety/Analysis/Families.lean) describes possible
paths through a type. A path can stop at the reference field or cross any
recursive edge and continue. A path through an inactive variant need never
exist in a particular value. The [family theorems](../Rust/Proofs/BorrowSafety/Families.lean)
establish the following properties.

| Theorem | Guarantee |
|---|---|
| `family_total` | Every finite path to a reference in the layout has a component for its declaration. |
| `family_unbounded` | A nonempty cycle followed by a path to a reference yields paths of arbitrary depth to that declaration. |
| `family_borrow` | Issuing a loan preserves member origins in the child view. Ending any loan in its parent chain blocks access through that view. |
| `projected_families`, `family_link` | Projected transfers require a move between matching family types and forbid splitting or merging families. |
| `family_move` | A permitted direct move preserves each member's origin and clears the old component when it is outside the destination. |
| `checked_family_move` | The move guarantee holds at every such step on every finite prefix of a checked graph, including specialized drop flags and alternative origins. |
| `family_distinct` | Two suffixes under the same live prefix can name the same input leaf only if those suffixes coincide. |
| `family_return` | Each returned member with an input origin must come from an allowed parameter and satisfy the family's region bound. |

### What the tests establish

[`RustExclusiveTree.lean`](../tests/Checks/RustExclusiveTree.lean) proves
`SourceChecked`, `LinkedCrateCoverage` and `OpenCrateCoverage` for every external
interface in three cases. `make rust-check` obtains fresh MIR, supplies
the enum layouts and checks equality of each complete imported crate
with the corresponding Lean input.

* `Original` keeps the exact three functions of the former counterexample,
  including both constructors and their original IDs.
* The version compiled with `--cfg with_pack` adds `Box::new`. The
  `leaves` and `branch_origin` proofs track origins at arbitrary depth.
  `missing_bound` rules out every placement of loan ends if just the
  second child's region no longer satisfies the return bound.
* [`Chain`](../tests/rust/exclusive_chain.rs) places the recursive box
  before the mutable reference in one variant. Its other variant is empty.

The [mutually recursive enums and list with two lifetimes](../tests/rust/recursive.rs)
have a separate [proof](../tests/rust/Recursive.lean.in) that runs directly
on the fresh import. It covers all nine functions, including five
constructors and a returned `&mut *x` whose last use rustc prints as
`copy`. The test supplies the last-use fact. Swapping the two declarations
fails the route check. Changing just the second recursive field's result
region rules out every loan placement, even though both fields erase
to `&mut u8`.

### A finite proof for whole transfers

[`Owned.test`](../Rust/Proofs/Coverage/TransferChecks.lean) reads the route, events
and successors of an assignment followed by return, or a call followed
by a return block. It checks whole moves, matching kinds and region names,
inactive fields, unique destinations, exclusive source use, local bounds
and the trace at each local.
The [proof](../Rust/Proofs/Coverage/Owned.lean) derives the return origin from the
incoming link. A caller still supplies the source fact that each argument
can outlive the result. The test is sufficient and can reject valid code,
for example when two different region names satisfy a declared bound.

[`checkTransfers` and `checkFrames`](../Rust/Proofs/Coverage/TransferChecks.lean) run
on the original crate. `owned_coverage` applies the transfer test at every
original index. `frame_check` proves that checking linkage, arity and frame
capacity is equivalent to `LinkedFrames`. Both checks work independently
of the depth of a value and need no handwritten plan for a constructor.

### Scope

`exclusiveFamily` handles cycles of boxed nominal types with at least
one mutable reference, scalar referents, and optional scalar or unit
fields. Field region names, erased last uses and layout metadata are
trusted source inputs. Each declaration must have a compatible bound at every
recursion depth, even when lifetime arguments change along a cycle.
The importer and the correspondence of projected accesses to Rust operations
remain trusted.

The proof covers whole transfers and borrowed views. The projection
can also expose a successor node when a box header is read, keeping
the same layout in the parent the box moves out of. Repeated recursive
edges close with a family. Recording a raw access supplies no permission
to dereference it. Moves between incompatible representations still fail. The shared-only tree case has
its own [uniformity check](rust.md#review-of-universal-coverage).
Rattle execution and its safety judgment are unchanged.

When a body reborrows the root of an `&mut Box<Chain>`, every local with
that receiver type exposes the same root fields. The `Next` child remains
an opaque recursive family. In `pick_from`, rustc moves one of two receivers
into a common local. Lean checks both move routes, proves that either move
preserves every recursive family member, and follows the selected field's
origin through both reborrows. The generic relay fixture forwards the
same components through an explicit call contract. The single-receiver
fixture also proves `BorrowSafe` and rejects a longer result and reborrow
lifetime, which the pinned compiler rejects for all three callers.
Transfers across a boundary with a different representation still need
a correspondence proof. [Rust
fixture](../tests/rust/recursive_reborrow.rs), [receiver moves](../tests/rust/RecursiveBoxMove.lean.in),
[single-receiver proof](../tests/rust/RecursiveReborrow.lean.in).

## What Lean proves for all source-checked programs

The [source diagnostics](../Rust/Logic/BorrowSafety/Analysis/Diagnostics.lean) describe
what must be checked before selecting a Rattle body. A plan groups the
events in each projected block and inserts loan ends. The projection fixes
successors and reference transfers. A plan fails if any finite visit from
entry encounters one of the following errors.

| Error | Reason |
|---|---|
| `missing` | The reached row is absent. |
| `mismatch` | The steps disagree with the ordered events, slot bounds, reference transfers or return obligations. |
| `origin` | The environment immediately before a step cannot justify its references. |
| `place` | A local's trace violates initialization, permissions or a move or loan constraint. |

[`ProjectionChecked`](../Rust/Proofs/Coverage/Diagnostics.lean) requires one plan
with no such error. [`diagnostic_characterization`](../Rust/Proofs/Coverage/Diagnostics.lean)
proves the equivalence below for every projection `p` and function `f`.

```lean
ProjectionChecked p f.parameters.length (local_types f).length
  ↔ Rust.BorrowSafe (p.bind (some f)) f
```

The proof constructs the graph from the plan and the projected successors.
Every finite prefix extends to the end of its current block, even in an
infinite loop. Conversely a checked graph supplies the plan at every visit.

`SourceChecked` uses the original argument and local counts for every
runtime MIR function, including unused ones. It requires no target function
or block invariant. The [coverage proofs](../Rust/Proofs/Coverage/Diagnostics.lean)
give two ways to use this premise for an arbitrary set of accepted inputs.

* `open_program_coverage_of_source_checked` derives open coverage for every external
  interface if every accepted input imports to a source-checked crate.
  The structural embedding supplies enough slots.
* `linked_program_coverage_of_source_checked` also requires `LinkedFrames`. Linking must
  succeed and retain each original index, arity and enough local slots.
  If a projection introduces extra temporaries, the exact characterization
  can instead be applied at the target's actual slot count.

This source criterion is a specification. Establishing it still requires
source facts about moves, permissions, regions and external calls.
For [safety compatibility](rust-compatibility.md#type-soundness), combine
the resulting `BorrowSafe` proof with typing, valid inputs and sound
call contracts for the lowered function.

## Two cases where the projection now succeeds

* In [`maybe`](../tests/rust/flags.rs), Rust moves a box into `Some` on one
  branch and drops it on the other. Ignoring the drop flag admits the
  impossible walk `0 → 1 → 3 → 5` that does both. The [proof](../tests/Checks/RustFlags.lean)
  rules out coverage for that projection and proves source, open and linked
  coverage with `flags := [4]`. The [adapter](../Rust/Translation/Projection/Flags.lean)
  computes the flag value from literal writes. An unknown flag retains all
  successors. Each specialized row still identifies the original dispatch
  arm through `Source.arm`. Execution is unchanged.
* [`Box::leak`](../tests/rust/fresh.rs) can return an exclusive reference
  without an input lifetime. The [proof](../tests/Checks/RustFresh.lean)
  uses a fresh origin and checks that the operation consumes the owner.
