<!-- Local: Source coverage and recursive ownership in the Rust borrow projection. -->
# Does rustc acceptance imply BorrowSafe?

**The general implication still requires more than a compiler verdict.**
Lean proves coverage from [source diagnostics](#what-lean-proves-for-all-source-checked-programs).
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
An open document does not supply those facts. Treating a successful
open parse as a borrow check would omit both obligations.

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

The [adapter](../Rust/Translation/Projection/Routes.lean) follows boxed edges between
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

The [specification](../Rust/BorrowSafety/Analysis/Families.lean) describes possible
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

[`Owned.test`](../Rust/BorrowSafety/Analysis/Owned.lean) reads the route, events
and successors of an assignment followed by return, or a call followed
by a return block. It checks whole moves, matching kinds and region names,
inactive fields, uniqueness, local bounds and the trace at each local.
The [proof](../Rust/Proofs/Coverage/Owned.lean) derives the return origin from the
incoming link. A caller still supplies the source fact that each argument
can outlive the result. The test is sufficient and can reject valid code,
for example when two different region names satisfy a declared bound.

[`checkTransfers` and `checkFrames`](../Rust/Translation/Projection/Checks.lean) run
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

The proof covers whole transfers and borrowed views. Access through a
raw pointer to an opaque recursive box payload and moves between
incompatible representations still fail. The shared-only tree case has
its own [uniformity check](rust.md#review-of-universal-coverage).
Rattle execution and its safety judgment are unchanged.

## What Lean proves for all source-checked programs

The [source diagnostics](../Rust/BorrowSafety/Analysis/Diagnostics.lean) describe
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
Rattle [safety compatibility](rust-compatibility.md) separately requires
resource proofs for the actual lowered operations.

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
