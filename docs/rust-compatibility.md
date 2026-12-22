<!-- Local: Scope of the Lean comparison between Rust borrow safety and Rattle Safe. -->
# Safety compatibility

The two judgments meet at **one lowered Rattle MIR function**. A Rattle
typed body determines that function. Rust MIR and separately supplied
facts determine which accesses, loans and lifetime constraints to check.

```text
Rust runtime MIR  ──embed──▶  Rattle typed body  ──lower_function──▶  f
        │
        └──access projection + source facts──▶  src

BorrowSafe src f  ∧  ResourcesFor … src f count
    ⇒  Checker.Safe … (entry of f.body)
```

The [module statement](../Rust/Correctness/Compatibility.lean), proved by
[`Rust.Compatibility.module_compatibility`](../Rust/Proofs/Compatibility/Function.lean),
identifies the typed item at each original index, its individual lowering
and the function at that index in the lowered module. Both safety judgments use this same function.
The theorem assumes the [runtime fragment](rust-embedding.md) and
`OpenCrateCoverage`. It derives the entry judgment for each function given
its own resource obligations.

This is a **conditional, one-way implication**. The [coverage results](rust-coverage.md)
derive `OpenCrateCoverage` from source diagnostics, including for
[recursive owners](rust-coverage.md#moving-recursive-owners). Establishing
those diagnostics for every accepted crate remains a separate obligation.
There is no claim about preserving Rust executions through translation. The
[reborrow examples](rust.md#last-use-across-locals) illustrate why a
Rattle safety proof alone need not enforce Rust's source restrictions.

## What the static side checks

[`Rust.BorrowSafe src f`](../Rust/BorrowSafety/Function.lean) quantifies
over one graph annotated with loan ends. On every reachable path it
checks agreement with the projected events and successors, initialization,
moves, permissions, loan conflicts and the origins of references. The
[open adapter](../Rust/Translation/Projection/OpenBorrow.lean) binds the projection
at index `i` to the exact result of lowering the embedded typed body.
The trusted inputs include source permissions, region information and
summaries for returned references. Lowering alone erases information
such as the difference between copying and moving an operand.

[`OpenCrateCoverage`](../Rust/Correctness/Coverage.lean) requires this
judgment at every original index, including uncalled functions. External
symbols can remain parameters. Two results clarify the quantifiers.

* [`open_characterization`](../Rust/Proofs/Coverage/OpenCrate.lean)
  identifies open coverage on runtime MIR with
  a [block certificate](../Rust/BorrowSafety/Analysis/Blocks.lean) for each
  function of the actual lowered module.
* [`reachable_blocks`](../Rust/Proofs/BorrowSafety/Blocks.lean)
  characterizes a fixed graph by agreement with the
  projection and validity at every [reachable block entry](../Rust/BorrowSafety/Analysis/Reachability.lean).
  Distinct visits to a loop header may carry different origins and live loans.
  There is no bound on the number of visits.

## What remains to prove for Rattle

[`safety_compatibility`](../Rust/Proofs/Compatibility/Function.lean) derives
[`Checker.Safe`](rattle-safe.md) at the start of the body for the given
Rattle scene, holder laws, state, surroundings and goal.
`open_safety_compatibility` specializes it to a function of an open crate.
The [resource specification](../Rust/Correctness/Compatibility/Resources.lean) requires
the following proofs for each matching graph and admissible entry world.

1. Justify stack layouts and argument stores. Recover the allocation
   tokens and storage on each exit. Establish ownership at block zero.
2. For each reachable, valid block selected by the program counter,
   prove a Rattle triple for its actual dispatch arm. A return must
   establish the function's postcondition. A continuing arm must select
   a successor and supply its ownership after the static updates.
   A path may cross intermediate analysis blocks for cleanup or origin
   selection before reaching the next runtime block. When a drop flag
   distinguishes visits, `src.arm` maps the specialized rows back to the
   same runtime arm. Each visit still needs its own resource argument.
3. For partial correctness, supply the empty obligation ledger on back
   edges. Otherwise give a well-founded decrease on the locals.

Lean constructs the loop invariant from reachable borrow states and
ownership, then composes the arms, dispatch and stack scopes. The caller
still has to justify the effects of primitive operations and calls, and
the correspondence between logical Rust slots and actual storage.
The resource proof can use block validity at the current visit.
`BorrowSafe` supplies the graph and that validity for every visit.
A source summary for a library call does not prove its implementation
satisfies the Rattle contract.

## Reusing a borrow proof

The [rebinding proofs](../Rust/Proofs/Coverage/Rebinding.lean) fix the source
crate, index and evidence. Given a checked graph, `witness_compatibility`
shows that the same graph checks against a new target of equal arity
exactly when its reachable events fit the target's local count.
Arguments come first in the logical numbering, followed by the result
and remaining locals. This numerical bound says nothing about the
physical register or stack address of a slot. In particular the static
proof can transfer between different bodies of the same shape even if
they perform different operations. The adapter fixes which lowering is
used and the Rattle triples must justify those actual operations.

`loan_end_slots` proves that inserted ends only refer to owners of
previously issued loans. Consequently `linked_to_open` transports
[linked coverage](rust.md#what-safe-rust-coverage-requires) to every
structural interface for runtime MIR when each linked function has
the original arity and its reachable projected accesses fit the
original source locals. A projection introducing extra reborrow
temporaries may require the more general bound from
`witness_compatibility`. Resource proofs are specific to the target.

## Checked examples

* [`spin_safe`](../tests/Checks/RustCompatibility.lean) proves entry
  safety for a lowered self-loop, including its stack scope and dispatch
  arm, assuming matching frame locals, a partial claim and an empty ledger.
* [`External.coverage` and `External.needs_summary`](../tests/Checks/RustCompatibility.lean)
  use a caller forwarding a shared reference through an unlinked symbol.
  Open coverage holds for every interface with the supplied result
  summary. Removing just that summary refutes coverage. Rattle safety
  for the caller remains conditional on its resource proofs.
* [`open_drops`](../tests/Checks/RustUniversal.lean) reuses the linked
  `drop_two` borrow proof for every interface in both panic modes.

Run `lake build Rust.Proofs.Coverage.Rebinding Checks.RustCompatibility Checks.RustUniversal`
to check the comparison and examples.
