<!-- Local: Scope of the Lean comparison between Rust borrow safety and Rattle Safe. -->
# Safety compatibility

The two judgments meet at **one lowered Rattle MIR function**. A Rattle
typed body determines that function. Rust MIR and separately supplied
facts determine which accesses, loans and lifetime constraints to check.

```text
Rust runtime MIR  ──embed──▶  Rattle typed body  ──lower_function──▶  f
        │
        └──access projection + source facts──▶  src

WellTyped frame src f inputs  ∧  BorrowSafe src f  ∧  ValidInputs … f inputs
    ∧  SoundCalls (partialScene Z) inputs
    ⇒  Checker.Safe … (entry of f.body in partialScene Z)
```

The main [safety compatibility theorem](#type-soundness) uses partial
correctness with an empty progress ledger. A program may loop forever.
The [general theorem](#general-claims) retains the progress premise
for other Rattle claims. Both cover register operations
through multiple reference parameters, a scoped spill and dispatch over
stack homes. The caller supplies input ownership through `ValidInputs`
and contracts for declared calls through `SoundCalls`. The proofs derive
the Rattle obligations for individual instructions.

[Runtime entry soundness](#runtime-entry-soundness) covers every open
runtime MIR lowering. It derives the allocation and spill proof from the
source locals. A caller can prove the reachable arms with typing rules
or give instruction contracts and loop invariants directly.

**Neither judgment implies the other on its own.** The forward theorem
composes borrow evidence with proofs about the actual Rattle operations.
Lowering erases some of the information needed for the converse.

## Audit of the two judgments

| Question | What Lean establishes |
|---|---|
| Does rustc acceptance give `BorrowSafe`? | [Open coverage](rust-coverage.md) follows from `SourceChecked`. Establishing the projected facts and diagnostics for every accepted crate remains open. |
| Which part of `BorrowSafe` agrees with Rattle? | [`function_characterization`](../Rust/Proofs/BorrowSafety/Function.lean) gives an equivalence with one coherent annotated graph, Rattle loan guards on each local and the source permissions. |
| Does `BorrowSafe` imply `Checker.Safe`? | A reachable fault can have an empty borrow trace. [`safety_compatibility`](../Rust/Proofs/Compatibility/Typing.lean) also needs typing, valid inputs and contracts for declared calls. |
| Does `Checker.Safe` imply `BorrowSafe`? | The same safe body can implement a permitted move and a forbidden copy. For [typed value transfers](#what-safe-can-recover), Lean identifies exactly which static checks remain on the projected walks. |
| Does the entry theorem establish a fault-free run? | [Linking](#linking-and-execution) additionally requires a matching world for local invocations, sound foreign contracts and initial machine resources. |

The loan equivalence concerns [`Places.LoanSafe`](../Rust/Correctness/Compatibility/Loans.lean).
It applies Rattle's loan operations to projected accesses. The Rust
side still supplies the graph, cross-local reference flow and the rules
for origins and escape. [`Checker.Safe`](../Rattle/Logic/Checker/Invariant.lean)
requires a typing derivation at a program position for every world
satisfying the checker state and goal. It takes no Rust source evidence.

### Two controlled comparisons

The [Lean examples](../tests/Checks/Resources.lean) use synthetic runtime
MIR and prove that a checker entry is possible in each comparison.
They test the judgments independently of rustc acceptance.

* **Fix the borrow graph and change the terminator.**
  `Terminator.same_graph` compares two functions of type `fn(bool) -> ()`
  in separate crates. Both admit the same one-block graph with no accesses. The return
  flag differs, but unit has no reference to transfer. The frame matches
  and the postcondition accepts every typed result. Returning unit is
  safe. Executing `Unreachable` faults immediately. `Terminator.open_coverage`
  also proves borrow coverage for both inputs under every structural
  interface. The entry safety comparison uses the linked bodies.
* **Fix the lowered body and change the operand mode.**
  `Structural.erased_operand_mode` embeds generic identity with `Move`
  and with `Copy`, keeping the same interface, ownership contract and
  source permissions. Both lower to the very same safe Rattle function.
  With no `Copy` bound, only the move satisfies `BorrowSafe`.
  [`function_permissions`](../Rust/Proofs/BorrowSafety/Initialization.lean)
  shows why changing loan ends cannot help. Erasing them preserves
  the permissions required by each original projected walk.

The comparison concerns safety at the chosen target. It assumes the
MIR translation and projection and makes no claim about preserving Rust
executions through translation.

### Tests on compiler output

`make rust-import-check` runs Lean proofs on fresh Rust 1.100.1 MIR from
[permissions.rs](../tests/rust/permissions.rs),
[effects.rs](../tests/rust/effects.rs), [lifetimes.rs](../tests/rust/lifetimes.rs)
and [typing.rs](../tests/rust/typing.rs). For each case below Lean proves
`Rust.BorrowSafe` with explicit source evidence. The tests vary permissions,
final moves, loan ends and region bounds separately from the instructions.

| Cases | Additional evidence |
|---|---|
| [`reset`, `reset_field`](../tests/rust/PlaceAccess.lean.in) | `WellTyped` for matching frames, with a field layout for the tuple. Removing write permission refutes `BorrowSafe` for both bodies. |
| [`sample`, `take_reading`, `resample`](../tests/rust/PlaceAccess.lean.in) | `WellTyped` for the spill in `sample`. The other cases rule out specific early or late loan ends and reading an expired reference. |
| [`forward_cursor`, `forward_port`, `forward_queue`](../tests/rust/Forwarding.lean.in) | `WellTyped` for transfers of a nested pointer, a mixed product and a recursive queue. A literal copy of the exclusive cursor fails even if its binding has Copy permission. |
| [`replace_counter`, `redirect`, `replace_limit`](../tests/rust/Replace.lean.in) | [Conditional Rattle entry safety](#replacing-a-reference) for the counter. The old reference can be discarded. Identical lowered instructions allow a copy of a shared limit but require a move of an exclusive counter. |
| [`counters`, `limits`, `port_slice`](../tests/rust/Forwarding.lean.in) | `WellTyped` for whole slice transfers with matching frames. Element lifetimes are separate from the header's lifetime. |
| [`limit_at`, `read_counter`, `clear_counter`](../tests/rust/SliceReferences.lean.in) | A selected shared reference can escape under its element bound. Reading through a shared slice of mutable references is allowed. A write requires an exclusive path through both references. |
| [Reference-cell swaps](../tests/rust/Swap.lean.in) | [Conditional Rattle entry safety](#exchanging-references) for `exchange_handles`. Both old origins survive in the opposite cells. A post-swap reborrow can return the origin received from the other input. |
| [Direct calls](../tests/rust/Calls.lean.in) | An explicit two-field exchange contract suffices for the caller's `BorrowSafe`. Repeated slice calls check origin transfer for a chosen index. |
| [`set_slot`, `swap_slot`, `set_then_get`, `clear_ends`](../tests/rust/SliceUpdates.lean.in) | [Indexed updates](rust-coverage.md#distinguishing-slice-elements) preserve unrelated origins. The read after the write covers both equality cases. Two exclusive loans remain live in the slice pattern. |
| [`set_panel`, `forward_set`, `leading`](../tests/rust/IndexSelection.lean.in) | Every in-bounds array slot supports an exclusive move or a shared copy through the corresponding mutable path. A returned mutable reborrow requires both the outer and element lifetime evidence. |
| [`shorten`, `project`, `shared`](../tests/rust/Lifetimes.lean.in) | All three imported bodies have typing, borrow and conditional Rattle entry safety proofs. Extending either mutable reborrow beyond the enclosing cell refutes `BorrowSafe`. Copying out a shared reference keeps its own lifetime. |
| [`indicator`](../tests/rust/CallView.lean.in) | `WellTyped` for the linked body given a matching frame and a projected result contract. Its mutable argument supplies a shared field. The contract specifies the byte offset. |
| [`panel`, `attach`](../tests/rust/Effects.lean.in) | One source supplies disjoint views in a return or two stores. An overlapping exclusive view fails. The stores keep their loan keys live through exit. |
| [`refresh`, `reconnect`](../tests/rust/Effects.lean.in) | The result borrows the replacement or returns the updated receiver. The rule rejects a stale child and a lifetime extension, including an extension attempted by a later move. |
| [`dispatch`](../tests/rust/Effects.lean.in) | A single graph covers both possible pairs of store and return. Each reachable prefix extends to a path with the correct pair. |
| [`revisit`](../tests/rust/Effects.lean.in) | Two calls reborrow the same receiver. Each temporary ends before the next use, and the original cell is restored. |
| [`retry`](../tests/rust/LoopJoin.lean.in) | `LoopJoin.typed` proves `WellTyped` across the whole loop. A copy of the exclusive reference on the back edge refutes `BorrowSafe`. |

The [call typing tests](../tests/Checks/RustEffects.lean) separately prove
result origins for products and alternatives, including a successful
payload on the reporting ABI. They check the resource transfer rule for
a conditional store and for a reborrow of an installed value. Those
proofs require registered contracts and typed arguments. The caller's
`BorrowSafe` proof by itself establishes neither the contract nor a
whole-body typing derivation.

The [call outcomes fixture](../tests/rust/CallOutcomes.lean.in) checks a
variant-specific result contract, including the absence of a reference
payload. A terminal call has a `WellTyped` derivation when its registered
contract rules out every normal result. Stack typing covers a sequence of
returning destructor calls within one home. Each callee has a registered
contract, and each projected address fits the allocation established by
the stack prologue. The source graph records a single move of the product.
The [pair fixture](../tests/rust/DropOutcomes.lean.in) proves `WellTyped`
for the whole lowered caller with two generated field calls. Reporting
destructors and drop glue that branches, loops, or frees heap allocations
still require their own typed instruction derivations.

In `retry`, temporary 5 is uninitialized on entry and moved out on
the back edge. Its recorded location changes from `(5,0)` to `(0,0)`.
The loop invariant only needs register 3 to refer to argument 0 at
offset 0. Both predecessors establish this fact. The negative control
shows that [`edgeTo`](../Rust/Logic/Typing/References/Operations.lean) rejects
an edge that gives register 3 the wrong origin.

## What Safe can recover

For straight-line value transfers, **what must we add to `Checker.Safe`
to prove `BorrowSafe`?** [`borrow_safe_of_transfer_safe`](../Rust/Proofs/Compatibility/Dataflow.lean)
uses entry safety to establish initialization. The source must supply
permissions and the move history.

```text
Matching frame and possible entry
  + typed value transfers and corresponding source walks
  + Checker.Safe at body entry
  + Permitted and NoReuse [] for each local on each walk
  ⇒ BorrowSafe src f
```

`Permitted` checks source permissions such as `Copy` and mutability.
The first initialization of a non-parameter is allowed without mutability.
`NoReuse` excludes reads overlapping a moved place until the next whole
assignment. Sibling fields remain accessible. In
[`double_move`](../tests/Checks/Resources.lean), Lean proves entry safety
once for a body that reads a parameter twice. With unrestricted permissions,
the theorem gives `BorrowSafe` for a copy followed by a move. Changing
the first access to a move violates `NoReuse`, and Lean proves that
`BorrowSafe` fails for the same body.

The theorem makes three assumptions about the comparison.

* [`TypedTransfers`](../Rust/Logic/Typing/Transfers.lean)
  matches the lowered instructions to constants, reads, product field
  reads, whole assignments and a return. `FrameMatches` relates locals,
  result and argument bindings to the function.
* `Realized` supplies one possible entry with empty non-parameter locals.
  A first read of an uninitialized local would fault there.
  [`initialized_of_safe`](../Rust/Proofs/Compatibility/Transfers/Safety.lean)
  uses this observation without requiring the caller to accept every
  well-typed result.
* `ValueBody` restricts the source to the value fragment. On each walk,
  each local's accesses must be a prefix of its typed trace. The converse
  needs no walk that covers the entire trace.

With exact trace correspondence and the return contract,
[`analysis_transfers`](../Rust/Proofs/Compatibility/Dataflow.lean) also
establishes the necessity of the two static conditions.

For the two mutable [lifetime fixtures](../tests/rust/Lifetimes.lean.in),
the comparison fixes the lowered body, access row, caller ownership and
outlives declarations. The result region is the only change. Rattle
entry safety follows from the same typing and input premises in both
cases. For these fixtures, `BorrowSafe` holds exactly when the outer
cell's region outlives the result region. The copy of a shared payload
uses its own lifetime. The cell-load rule alone cannot distinguish
the two mutable signatures.

For general MIR, entry safety cannot recover erased operand modes,
reference origins, region bounds or evidence for every static path.
The [loan characterization](../Rust/Proofs/BorrowSafety/Function.lean)
still requires a coherent graph for those facts.

### Linked-list cursor

The cursor in [*Borrow Calculus*, §2](https://arxiv.org/html/2612.35978v1#S2)
reborrows the head and tail through `&'a mut &'b mut List`, writes the tail
back into the cursor, and returns the head for `'b`. Rust 1.100.1 rejects
that spelling because `'a` need not outlive `'b`. The
[Lean fixture](../tests/rust/Cursor.lean.in) proves the same requirement
for the head. Giving its temporary no region defers the check until
the head is forwarded to the result.

With equal regions, the modeled store is permitted exactly when the
tail loan is marked as lasting beyond the frame. The store preserves
the outstanding head loan. This is a `StoreThrough` assignment to the
original cursor cell. `CanInstall` governs writeback through a borrowed
call receiver.

The [compiler-accepted version](../tests/rust/cursor.rs) uses
`mem::replace` with a placeholder to obtain the old node as an owned
mutable reference. The [linked proof](../tests/rust/Cursor.lean.in)
establishes `BorrowSafe` for the whole imported function. The proof
checks both branches, including the tail store and the head return with
a shorter cursor lifetime. It uses the explicit `mem::replace` route
and marks the loans needed by the installed tail as lasting.

The [borrow projection](../Rust/Translation/Projection/Box.lean) recovers
the path through a borrowed `Box` from rustc's pointer temporaries. It
follows the same receiver across a single-entry chain of register
operations and pointer checks. The projection records a header read
when the compiler's temporary `Box` has no remaining uses. The linked
body executes the original checks. The cursor fixture tests rejection
when an edge bypasses the pointer capture or the receiver is rebound.

The [boxed reference fixture](../tests/rust/BoxedReferences.lean.in)
borrows a mutable reference field inside `&mut Box<(&mut u32, u32)>`.
The returned reference to the field is rooted in the receiver and has
its shorter lifetime. The stored reference behind it retains its own
origin and lifetime. Lean proves `BorrowSafe` for the imported function
and rejects extending the outer result to the stored reference's
lifetime. The compiler comparison checks the
[Rust fixture](../tests/rust/boxed_references.rs) with each result lifetime.
Abstract recursive payload summaries remain opaque to pointer projection.

## Runtime entry soundness

[`RuntimeEntrySoundness`](../Rust/Correctness/Compatibility.lean) applies
to any array of runtime MIR bodies and any external interface. At **each
original index**, [`Frame.lowers_frame`](../Rust/Proofs/Embedding/Lowering.lean)
identifies the exact argument count, local types and lowered body. The
[frame plan](../Rust/Translation/Frame.lean) fixes the order of stack
allocations, argument stores and the dispatch loop. This structural result
needs no borrow or ownership evidence.

The [theorem](../Rust/Proofs/Compatibility/RuntimeEntry.lean) gives two ways
to prove `Checker.Safe` at entry to that same body.

* **Type the source locals and reachable arms.**
  [`FrameTyping`](../Rust/Logic/Typing/Function.lean) requires the initial arm to be zero,
  [layouts](../Rust/Logic/Typing/Storage/Frame.lean) for the MIR locals, storable argument
  types, matching parameter descriptions and a [typing derivation](../Rust/Logic/Typing/Storage/Dispatch.lean)
  for each reachable row. [`FrameTyping.wellTyped`](../Rust/Proofs/Compatibility/Storage/Frame.lean)
  derives the prologue and `WellTyped`. Applying [type soundness](#type-soundness)
  then requires `BorrowSafe`, `ValidInputs`, `SoundCalls` and
  `DispatchProgress`. For `partialScene`, supply
  [`partial_progress`](../Rust/Proofs/Compatibility/Typing.lean) directly.
  The caller supplies no per-allocation proofs. The dispatch proof derives
  the resource invariant from the admitted reference origins at each arm.
* **Prove instruction conditions.** Given a checked loan schedule, a
  solution to [`Instructions.Conditions`](../Rust/Logic/Typing/Instructions/Entry.lean)
  constructs `ResourcesFor`. This route also applies to operations outside
  the stack typing rules. The assertions must describe the actual resources
  and justify the possible outcomes of each instruction.

The [structural rules](../Rust/Logic/Typing/Instructions/Body.lean) cover every
Rattle statement. Sequencing carries assertions for possible outcomes.
A conditional or switch follows the selected branch for the current
locals. Scope rules cover allocation and release, including early exits.
Every loop needs an invariant and either a decreasing rank or the
obligation ledger for a partial claim. A reachable `unreachable` instruction
requires a contradictory precondition.

[Primitive effects](../Rust/Logic/Typing/Instructions/Effects.lean) use Rattle's
[`operation_rule`](../Rattle/Logic/Triples/Triple.lean) and check all
answers to a request or nondeterministic choice. Retry loops inside an
atomic fetch also require progress evidence. The
[load](../Rust/Proofs/Compatibility/References/Load.lean),
[store](../Rust/Proofs/Compatibility/References/Store.lean) and
[call](../Rust/Proofs/Compatibility/Control/Calls.lean) proofs derive
these effects from ownership, layouts and callee contracts.
[`body_sound`](../Rust/Proofs/Compatibility/Instructions/Soundness.lean)
turns a solution into a Rattle triple by recursion on the syntax.
`entry_of_instructions` also works on a linked function with a different
prologue when the whole body satisfies the structural rules.

For imported MIR, [`imported_type_soundness`](../Rust/Proofs/Compatibility/RuntimeEntry.lean)
fixes the projection and obtains the checked graph from `SourceChecked`.
`imported_entry` specializes the typed route to a chosen item and its
dispatch arms. The following fixtures prove both judgments for functions
exported by rustc 1.100.1. They supply permissions, moves and lifetime
facts separately from the optimized MIR.

* [`forward_x86`](../tests/rust/OpenBorrow.lean.in) passes an exclusive
  reference to an external call in [open.rs](../tests/rust/open.rs).
  The call contract may use the referenced byte and must restore write
  permission on either outcome. Lean derives this contract from the
  signature. The static projection separately uses a supplied origin
  summary. The entry proof never assumes pointer equality.
* [`pair_x86`](../tests/rust/OpenBorrow.lean.in) moves a tuple of two
  exclusive references with separate lifetimes. Lean derives the product
  layout and byte round trip.
* [`field_write_safe`](../tests/rust/OpenFields.lean.in) proves that
  [`field_write`](../tests/rust/borrow.rs) can write one Boolean and
  load the other through a spilled reference to a tuple.
  [`ProjectionChecked.of_single`](../Rust/Proofs/Coverage/Diagnostics.lean)
  checks the access row at the source's two-local frame size.
* [`read_echo_safe`](../tests/rust/OpenReturned.lean.in) checks the
  two-block borrow graph directly and dereferences a returned reference
  under an [alias contract](#returned-references).
* [`packed_safe`](../tests/rust/OpenProduct.lean.in) constructs a tuple of
  two distinct shared inputs, projects its second reference, copies that
  pointer to a temporary and dereferences it.
* [`unpacked_safe`](../tests/rust/OpenProduct.lean.in) reads the second
  reference of a tuple passed by value. It obtains both footprints from
  the tuple's single input holder.
* [`choose_safe`](../tests/rust/OpenSwitch.lean.in) checks both arms of a
  Boolean switch, the initialization of a shared result slot and the
  decreasing dispatch rank up to the return block.
* [`read_safe` and `Store.write_safe`](../tests/rust/OpenSlices.lean.in)
  check both outcomes of a bounds assertion. Only the successful edge
  needs a cell of the slice footprint.

These examples require valid input contracts and a matching generic
environment. For the chosen x86-64 declarations,
[`variant_typed`](../Rust/Proofs/Compatibility/References/Products.lean)
derives the success encoding from the payload type, field layouts and tag
information. This proves that the result is representable. Proving that
the call returns a particular pointer is a separate functional property.

**Why require typing?** [`Trap.borrow_safe_trap`](../tests/Checks/RustCompatibility.lean)
exhibits hand-built runtime MIR whose projected access list is empty.
`BorrowSafe` holds, yet running the selected entry arm immediately faults.
In the same file, `spin_safe` proves safety for a loop with an unreachable
fallback that the checked edges never select. These results distinguish
the runtime shape check from evidence about reachable instructions. They
say nothing about rustc accepting the trap. A general derivation of typing,
source evidence and external contracts from compiler acceptance remains open.

## Type soundness

[`Rust.Correctness.SafetyCompatibility`](../Rust/Correctness/Compatibility.lean)
has four premises. [`partialScene`](../Rust/Logic/Typing/Function.lean) fixes Rattle's
`partial_fold`, clears the thread's progress obligations and uses the
empty ledger as the carried assertion. It keeps the original frame,
holders, call table and return specification. Both `ValidInputs` and
`SoundCalls` refer to this specialized scene. No theorem converts an
arbitrary scene's precondition to one that owns the ledger.

| Premise | What it establishes |
|---|---|
| [`WellTyped`](../Rust/Logic/Typing/Function.lean) | The instructions match the source accesses and the frame's types. Projections select declared cells, stores have encoders and incoming register locations satisfy the target row's invariant. |
| [`BorrowSafe`](../Rust/Logic/BorrowSafety/Function.lean) | Some placement of loan ends validates the accesses, including initialization, live origins and mutable access through references. |
| [`ValidInputs`](../Rust/Logic/Typing/Function.lean) | The frame matches the function and the available resources cover the postcondition for any typed result. A reference argument also supplies a holder and ownership of the cells described by the same `inputs` used for typing. |
| [`SoundCalls`](../Rust/Logic/Typing/Function.lean) | Each declared call has a Rattle contract for typed argument tuples matching its reference positions. The contract restores the resources supplied to the callee. Functions with no declared calls have no call obligation. |

[`safety_compatibility`](../Rust/Proofs/Compatibility/Typing.lean) handles
[straight-line value transfers](../Rust/Logic/Typing/Transfers.lean),
[register operations](../Rust/Logic/Typing/References/Operations.lean),
[a scoped stack spill](../Rust/Logic/Typing/Storage/Stack.lean) and
[stack operations](../Rust/Logic/Typing/Storage/Operations.lean). Dispatch
proofs extract the graph from `BorrowSafe`. Register dispatch and
plain stack transfers construct `ResourcesFor` internally. With reference
inputs on the stack, [`StackProgram.safe`](../Rust/Proofs/Compatibility/Storage/Dispatch.lean)
first extracts the argument holders, then proves the setup and dispatch
obligations with those resources in scope.

[`WellTyped.stack`](../Rust/Logic/Typing/Function.lean) uses one stack rule for all
input forms. `Inputs.args` selects the reference and call declarations,
`Inputs.sources` gives the initial origins, and `Inputs.Matches` relates
holders to the source signature. Value-only inputs start with
`RegisterTypes.empty`. The stack operations must type-check without
reference capabilities, so there is no separate requirement to rule out
reference annotations on every source local.

For register and structured inputs, `SoundCalls` requires both
[`CallContracts` and `CellContracts`](../Rust/Logic/Typing/References/Contracts.lean).
The latter quantifies over the declared cell calls and holds trivially
when that list is empty. Recovering a lent cell remains an explicit
obligation whenever a call uses it.

### What the compiler supplies

The [MIR borrow checker](https://rustc-dev-guide.rust-lang.org/borrow-check.html)
checks uses, moves and loans with inferred regions. A successful check
does not produce a Rattle entry world. Translating an accepted function
into a `WellTyped` derivation and projecting the facts for `BorrowSafe`
remain separate obligations. In particular, layout and encoding lemmas
connect the translated types to Rattle's memory operations.

| Premise | Evidence available from Rust | Additional Lean obligation |
| --- | --- | --- |
| `WellTyped` | Instantiated types, layouts, MIR instructions and control flow | Match the lowered operations and establish their typing rules. For a field projection, validate the offset against the translated layout. |
| `BorrowSafe` | Source permissions, move and loan information, and outlives constraints | Show that the projected accesses satisfy the borrow judgment with those facts. A typing derivation for an address computation gives no license to extend its lifetime. |
| `ValidInputs` | Parameter types describe the caller's obligations | Interpret the actual arguments as holders. Dereferencing a reference cell requires its initialized bytes and the ownership of the stored reference. |
| `SoundCalls` | Resolved callee and instantiated signature | Justify the callee's resource contract. Ownership-changing calls also need the relation between the input resources and each outcome. A signature does not identify which reference is returned or which cell is overwritten. |

The [open exporter](../tools/mir-export/src/main.rs) reads instance MIR.
Its fields need to be distinguished from information available elsewhere
in rustc.

| Evidence | Where it comes from in the current pipeline |
|---|---|
| Places, operand modes, executable edges, and drop sites | The runtime body supplies the surviving operations. Lean checks the translated frame, paths, and control flow. A fact about a move or loan erased before export needs separate justification. |
| `Copy`, binding mutability, and assignments to reused storage | The exporter queries `Copy` and records local mutability. `--binding-storage` can correlate assignments and bindings from earlier drop-elaborated MIR with runtime slots. Missing or ambiguous matches give no additional permission. [Type queries](../tools/mir-export/src/open.rs) · [Binding recovery](../tools/mir-export/src/bindings.rs) |
| Inferred regions, outlives bounds, and activation sites | Rust computes these during borrow checking. The runtime wire has no full region solution. The exporter can record a result-lifetime hint from a signature, and the projection can recover some activations from retained two-phase borrows and call operands. Other bounds and activations remain explicit evidence. [Region inference](https://rustc-dev-guide.rust-lang.org/borrow-check/region-inference.html) · [Signature hint](../tools/mir-export/src/open.rs) · [Projection rules](../Rust/Translation/Projection/Routes.lean) |
| Source rows and loan ends | The projection fixes the source rows. A replay using `--source-rows` checks a supplied table and relies on the driver for its correspondence to the input MIR. `BorrowSafe` checks a separate witness for the placement of loan ends against those rows on all finite prefixes. [Replay tool](../tools/replay_rust_corpus.py) · [Borrow rules](../Rust/Logic/BorrowSafety/Function.lean) |
| Result origin, installed values, or storage granted by a provider | The instantiated signature constrains the shape and lifetimes. These stronger relationships appear as explicit call effects and resource requirements. A linked proof must establish them for the callee's implementation. [Site obligations](../Rust/Translation/Projection/Obligations.lean) · [Linking](#linking-and-execution) |

Start with the typed MIR and reconstruct any witness that Lean can check
from it. For example, the guard regression below uses the captured `Ref`,
`Move`, and `Drop` instructions and infers a loan schedule from the uses.
An erased region cannot name a particular source lifetime. If a witness
depends on that relationship, its proof needs a constraint that survives
in the input or an explicit interface bound. A proof about the lowered
body can choose any coherent loan schedule. An implication from rustc
acceptance also has to justify the projected source requirements.

[`memory_type_soundness`](../Rust/Proofs/Compatibility/Boundary.lean)
specializes the main theorem further when a typed return and recovery
of the empty ledger suffice. Two inputs replace the general contracts.

* [`Rust.Boundary.InputsAt`](../Rust/Logic/Typing/Boundary.lean) gives a matching frame. Reference
  parameters additionally require holders owning the declared cells.
  Structured parameters account for all their components. Lean derives
  `ValidInputs`, including the return entailment. A non-null machine
  pointer alone cannot supply ownership.
  For a reference cell, [`CellOwnership`](../Rust/Logic/Typing/References/Nested.lean)
  supplies the holder and the representability of the returned offset.
  Offset zero follows from the pointer type. The typed-return boundary
  supplies the return entailment and the fragment has no call premise.
* [`Rust.Boundary.Uses`](../Rust/Logic/Typing/Boundary.lean) looks up instantiated callees,
  argument and result types, the optional success/unwind payload and
  borrowed fields by argument position. Lean constructs the Rattle
  contract table and proves `SoundCalls`, including the call measure
  and empty-ledger conditions. The precondition lends exactly those cells.
  Each outcome must restore their permissions. Exclusive contents can
  change. That restoration is an implementation obligation at link time.

For example, both functions have the same lifetime signature.

```rust
fn echo<'a>(x: &'a bool) -> &'a bool { x }
fn other<'a>(_: &'a bool) -> &'a bool { &true }
```

The [lifetime](https://doc.rust-lang.org/reference/lifetime-elision.html)
describes how long a returned reference can be used. Only `echo` here
promises the same address as its argument. The [negative test](../tests/Checks/RustTyping.lean)
shows that even declaring every signature cannot establish an exact
`alias` rule through `Uses`. A proof that follows the original reference
after the call must justify that stronger behavior separately. The
signature table omits ownership-changing returns. Those require
[explicit effect contracts](#calls-that-change-ownership). A typed Rattle
pointer result alone gives no permission to dereference it.

### Borrow Calculus comparison cases

The Borrow Calculus artifact reports that Charon-BC accepts all three
cases below. We checked the compiler outcomes with Rust 1.100.1. Of the
four compiled variants, only the edition 2024 guard produces a runtime
capture for our importer. [Published comparison](https://github.com/AeneasVerif/charon-borrow-checker/blob/163935518103d91a05fc38cb2ab36c2c56d86f29/docs/borrow-check-evaluation.md#sound-3)

| Case | Rust 1.100.1 outcome | What it tests |
|---|---|---|
| `lifetimes/refcell-in-tail-expr.rs` | Edition 2021 rejects with E0597. Edition 2024 accepts. | A model must identify which values still carry a live guard at scope exit and what the guard's destructor can access. |
| `nll/maybe-initialized-drop-with-uninitialized-fragments.rs` | Rejects with E0506 after both fields have been moved out. | A model must distinguish a possibly live aggregate from its initialized fields and identify what any remaining destructor can access. |
| `lifetimes/lifetime-errors/e0621-mut-ref-aliases-pointee-lifetime.rs` | Rejects both functions with E0621. | A model must track a reborrow of a stored slice written back through a receiver whose lifetime may be shorter than the stored reference's lifetime. |

For the 2021 guard, Charon-BC reports that it can establish that no value
borrowing the cell remains in the temporary. The 2024 edition shortens
the drop scope of the temporary itself.
[Artifact analysis](https://github.com/AeneasVerif/charon-borrow-checker/blob/163935518103d91a05fc38cb2ab36c2c56d86f29/docs/borrow-check-evaluation.md#lifetimesrefcell-in-tail-exprrsedition2021) · [Edition Guide](https://doc.rust-lang.org/edition-guide/rust-2024/temporary-tail-expr-scope.html)

The [guard fixture](../tests/rust/editions/refcell_guard.rs) makes the first row a
regression independent of the saved corpus. `make rust-import-check` checks
E0597 in edition 2021, exports edition 2024 without `--binding-storage`,
and removes the optional `returnLender` signature hints before the Lean
replay. [The proof](../tests/rust/RefCellGuard.lean.in) checks both judgments
with a reconstructed loan schedule and explicit call requirements.
The Lean replay, including the linked proof below, also succeeds on
the Rust 1.100.1 capture of corpus case `2522:0`. Removing binding
mutability from that capture makes the loan search fail.
The needed mutability is in the runtime MIR local declarations.
The original MIR still has the guard drop on normal return and during
cleanup. The [open caller emitter](../Rust/Translation/Projection/Caller.lean)
preserves both as destructor imports.

| Library entry | Required effect |
|---|---|
| `RefCell::new` | Return the initialized cell with an unused borrow flag and the supplied value. |
| `RefCell::try_borrow_mut` | On success, set the flag and give the guard a view of the same cell. Failure issues no guard. The source projection records the returned guard's lender and the absent marker. |
| `DerefMut::deref_mut` | Grant a writable view of the payload selected by the live guard. Removing this view makes the caller's typing replay fail. |
| `RefMut` drop | Release the guard's borrow by updating its flag and preserve the payload. |

The [library model](../Rust/Logic/Typing/Library/RefCell.lean) takes the
lowered payload type, aggregate types and payload offset as parameters.
The linker supplies import IDs and registers explicit effects. Lean
checks that the results encode in the instantiated layouts and that the
owned guard bytes decode to the guard for the original cell. The
[provider proof](../Rust/Proofs/Compatibility/Library/RefCell.lean) checks
these effect rows in Rattle's memory model for one unsplit mutable guard
on x86-64. The constructor initializes the cell. Acquisition implements
the 0 to -1 transition and the busy result. Dereferencing preserves
pointer provenance. Both destructor entries implement the -1 to 0
transition. Payload resources remain available in the call frame.
[Pinned library implementation](https://github.com/rust-lang/rust/blob/20ddd01716a87c0fcf06ae4752d85a4abc15bcdf/library/core/src/cell.rs)

The direct resource proof splits the caller's stack cell into the borrow
flag, payload and padding. It uses those pieces through the calls and
rejoins the original allocation after either guard drop.
`normal_restores_cell` verifies that the flag is clear and the payload is
1, so the caller can free the stack slot. `cleanup_restores_cell`
verifies that the flag is clear and the original payload is 0 before the
lowered caller executes its terminal user abort.

`caller_no_fault` applies Rattle adequacy to the actual lowered caller and
the five linked imports, starting from the loader's empty memory.
The same regression proof instantiates the library contracts at both
`RefCell<u8>` and [`RefCell<u16>`](../tests/rust/editions/refcell_word.rs)
using the layouts from their emitted callers. It checks the normal
library implementation and a reporting variant of `DerefMut` that
exercises the caller's cleanup edge. The reporting variant preserves the
same resources before handing control to cleanup. Semantic
correspondence with the compiled standard library remains a separate
question.

The [linked exchange fixture](#calls-that-change-ownership) checks the
resource effects of `mem::replace` and `mem::swap` against their lowered
callee bodies and combines those proofs with the callers' typing and loan
proofs.

### Shared `RefCell` guards

Rust checks the lifetimes of the guards statically. `RefCell` checks for
conflicting access at runtime because its payload can change through a
shared reference. `Typing/Library` supplies ordinary Rattle call contracts
for this protocol. The static caller evidence describes the returned
guard's lender through the existing projection rules. Linking requires an
implementation proof for any external effect the caller relies on.

The [shared library model](../Rust/Logic/Typing/Library/RefCell/Shared.lean)
records a distinct, exclusive permit for each live `Ref`. The
[provider proofs](../Rust/Proofs/Compatibility/Library/RefCell/Shared.lean)
show that the stored reader count is the length of the live-permit list.
Acquiring a reader transfers an unused permit to the guard. Dropping any
live reader takes its permit back and decrements the count. A mutable
acquisition attempt leaves a positive count unchanged. With no live
readers, it sets the flag to -1 and returns a `RefMut`. The successful
shared-borrow contract requires space in the signed counter.

The [lowered caller regression](../tests/rust/RefCellReaders.lean.in) links
explicit providers to the runtime MIR emitted for the
[Rust fixture](../tests/rust/editions/refcell_readers.rs), captured with
Rust 1.100.1 and `-Cpanic=abort`. It backs its two accounting permits with
separate padding bytes in the caller's stack cell. Lean checks that
writer attempts fail at counts two and one and succeed at zero, and that
dropping the writer restores the cell so the caller can free it. Rattle
adequacy proves `NoFault` and that every return is `true`. The regression
runs as part of `make rust-import-check`.

### Linking and execution

[`linked_bodies`](../Rust/Proofs/Compatibility/Link.lean) checks every
row of the same table against the program's function lookup. For a local
body, [`InternalEntries`](../Rust/Logic/Typing/Link.lean) supplies typing,
borrow safety, input interpretation, signature lookup and a Rattle
`CallEntry`. The latter connects actual arguments, the world at entry
and the promised postcondition. Lean derives `Safe` and applies
[`Safe.call`](../Rattle/Logic/Checker/Function.lean). A missing body
requires `ExternalContractsSound` for its actual foreign implementation.
Local bodies cannot use this escape route.

[`linked_no_fault`](../Rust/Proofs/Compatibility/Link.lean) applies
Rattle adequacy given platform agreement and initialization.
`start_main` supplies initialization for an argument-free entry with
no statics, a partial program claim and a compatible final condition.
[`Tests.Resources.Linked.safe`](../tests/Checks/Resources.lean) proves
`NoFault` for a local function calling a foreign Boolean function,
including the foreign implementation and initial resources. This
example uses hand-written MIR. Neither the program theorem nor the
entry theorem identifies the supplied source facts with rustc output.

### General claims

[`Rust.Correctness.TypeSoundness`](../Rust/Correctness/Compatibility.lean)
retains the four premises in an arbitrary scene and additionally takes
[`DispatchProgress`](../Rust/Logic/Typing/Function.lean). A dispatch loop needs a
decreasing arm rank or a non-total claim carrying the empty ledger.
The ledger tracks Rattle progress obligations independently of Rust
loans. [`partial_progress`](../Rust/Proofs/Compatibility/Typing.lean)
proves this condition for every source and function in `partialScene`.
In particular, [divergent loops](https://doc.rust-lang.org/reference/expressions/loop-expr.html)
require no ranking argument there.

For acyclic dispatch, [`progress_of_order`](../Rust/Proofs/Compatibility/Typing.lean)
derives `DispatchProgress` from a list of projected rows. Lean checks that
the list contains entry, every listed row exists and each successor
occurs in the list with a lower rank. The rank is computed on
`src.arm`, so an edge between two rows for the same arm cannot decrease the rank.
[`Cleanup`](../tests/Checks/RustCompatibility.lean) needs the order
`[0,3,4,1,2]` to put its intermediate edge rows before the normal and
unwind blocks. Omitting those rows or using numeric order fails the check.
A back edge still needs the partial claim and ledger when no decreasing
arm rank exists.

**Where does permission to access memory come from?** Consider a store
through a reborrow. Typing identifies the cell and its layout. The borrow
proof connects the live mutable path to the argument. The caller's
interpretation of that argument supplies ownership of the bytes. The
[store proof](../Rust/Proofs/Compatibility/References/Operations.lean)
uses those facts to justify the write and restore the footprint. This
derives the permissions needed by Rattle without a separate authorization
premise. It does not recover Rust's aliasing restrictions from execution.

### Scope of the theorem

* **Register operations** include ordinary and two-phase reborrows,
  product projections, loads, stores, assignments, Boolean conditions,
  calls, jumps and returns. Both arms of a condition must account for
  the same remaining accesses in the current row. They can jump to
  different successor rows. [`repeat_partial`](../tests/Checks/RustControl.lean)
  uses a conditional back edge.
* **Reference transfers** can move or copy a whole reference between
  registers. A call can read several registers and return a plain value
  or forward one argument of the same reference kind. The result
  contract identifies the argument by index. The proof carries its
  original address and offset to the destination.
  [`Forward.typed`](../tests/Checks/RustTyping.lean) uses the access and
  region projection of `forward_ref` with a register implementation. The
  test rejects a different pointer even when it has the same Rattle type.
* **Reference-cell loads** use the pointer stored in a borrowed cell as the
  base for a return or field projection. The input holder supplies the
  cell and the resources of the stored reference. A field projection
  requires its layout and a representable result address. The lifetime
  fixtures type the same lowered instructions for both result lifetimes.
  The borrow judgment distinguishes which lifetime is permitted.
  [Typing rules](../Rust/Logic/Typing/References/Nested.lean) and
  [imported fixtures](../tests/rust/Lifetimes.lean.in).
* **Calls** resolve to a fixed callee. [`CallAt`](../Rust/Logic/Typing/References/Contracts.lean)
  checks the measure, ledger, precondition and result rule at the actual
  arguments. Ordinary calls use the thread's carried resources. The
  [stack rule for reference arguments](#spilled-reference-parameters)
  also lets a callee use selected footprints. A [call with cleanup](#calls-with-two-outcomes)
  has separate source rows for the two continuations.
* **Guarded array access** supports a switch on a `usize` register with
  separate source rows for the selected keys and the fallback. For each
  selected index, [`ArrayCells`](../Rust/Logic/Typing/References/Dispatch.lean) requires
  an in-range array field and its typed cell in the input footprint.
  [`Indexed.run`](../Rust/Proofs/Compatibility/References/Index.lean)
  justifies a load or store through `element_of`. The fallback executes
  its own typed instructions. [`CheckedIndex`](../tests/Checks/Resources.lean)
  proves typing and borrow safety for a two-element array and rejects a
  switch that admits index two.
* **Slice access** uses the [data pointer and length in a stack home](#slice-indexing).
  Reads and writes require an in-bounds index and a cell at the
  corresponding byte offset. Writes also require the exclusive capability.
* **Stack storage** supports a straight-line chain of aliases of one
  spilled cell under [`StackPath`](../Rust/Logic/Typing/Storage/Stack.lean). The
  [dispatch rule](#stack-transfers-across-dispatch-arms) supports nested
  allocations, parameter spills, whole-local copies and moves, Boolean
  conditionals, integer switches, pure computations and calls with
  multiple arguments. A reporting call can propagate failure or jump
  to a separate cleanup block. Copies and moves can transfer a reference
  between slots, including overwriting another parameter. Dereferences,
  field projections and calls use the current origin of each slot.

The register examples use hand-written bodies and source rows. The
[stack examples](#stack-transfers-across-dispatch-arms) also check the
actual structural lowering, including a call with cleanup.

A returned reference can be followed when its contract identifies the
original input. [Stack products](#references-in-stack-products) can
retain their field origins both when assembled locally and when passed
by value. A `usize` comparison can establish a slice bound across a
dispatch edge. The stack rules track a fixed bundle of input roots.
[Calls that change ownership](#calls-that-change-ownership) use the
instruction rules, where the dispatch invariant can include newly
returned storage. Linking requires verifying the callees against their
contracts.

The [combined example](../tests/Checks/RustTyping.lean) uses a synthetic
body with a shared input and a mutable input. It reserves a reborrow of
the mutable input, loads a Boolean through the shared input, activates
the reborrow and stores the Boolean. One branch calls `echo` and the
other copies the value directly. Lean proves `BorrowSafe` and derives
entry safety under the stated boundary assumptions. It also proves that
the reservation alone cannot justify a store and that the missing
`echo` contract rules out `SoundCalls`.

## What the proof uses

The general [dispatch proof](../Rust/Proofs/Compatibility/Function.lean) composes
local safety proofs into a function entry proof. Its largest premise is a
Rattle triple for **each selected arm**, including the operations in that
arm and the resources it leaves for its successors. No premise assumes
`Checker.Safe` for the function or a triple for the enclosing loop.

| Obligation | How it is discharged |
|---|---|
| A row exists at each reachable visit and its accesses are valid | [`Checks.valid_at`](../Rust/Proofs/BorrowSafety/Blocks.lean) obtains the row, its successors and `ValidBlock` from the borrow proof. |
| The program counter selects the right arm | The setup proof establishes the initial value. Each continuing arm proves its next value and a path to the corresponding row. The dispatch proof follows that path. |
| Loads, stores, calls and returns satisfy Rattle's contracts | [`BlockResources`](../Rust/Proofs/Compatibility/Resources.lean) requires a triple for the actual arm. The proof of the triple can use `ValidBlock`. The dispatch proof never converts a loan directly into bytes or ownership. |
| Stack scopes, back edges and function entry are safe | Lean combines the supplied layouts, stores, ownership and progress evidence using the [stack rule](../Rust/Proofs/Compatibility/Storage/Scope.lean), loop rules and [`safe_iff`](../Rattle/Logic/Checker/Proofs.lean). |

[`ResourcesFor`](../Rust/Proofs/Compatibility/Resources.lean) is an
intermediate assertion used by the dispatch proof. The main
[compatibility theorem](#type-soundness) takes `BorrowSafe` and recovers
the graph internally. To use the dispatch proof directly, extract
the graph from `borrow : Rust.BorrowSafe src f` and
apply the supporting theorem. This leaves
`ResourcesFor laws s around goal src f count g` as the only goal.

```lean
obtain ⟨g, checked⟩ := borrow
apply Rust.Compatibility.dispatch_compatibility src f count g checked
```

If the graph is already known, supply its `Checks` proof directly.
Different placements of loan ends can give different borrow states on
the same visit. `Checks.valid_at` and the arm triple must agree on that state.

## What the static side checks

[`Rust.BorrowSafe src f`](../Rust/Logic/BorrowSafety/Function.lean) quantifies
over one graph annotated with loan ends. On every reachable path it
checks agreement with the projected events and successors, initialization,
moves, permissions, loan conflicts and the origins of references. The
[open adapter](../Rust/Translation/Projection/OpenBorrow.lean) binds the projection
at index `i` to the exact result of lowering the embedded typed body.
The trusted inputs include source permissions, region information and
summaries covering all possible call results and writes. Lowering alone erases information
such as the difference between copying and moving an operand.

For [nested reborrows](rust-coverage.md#nested-reborrows),
`Environment.lookup` tracks the original referent and live loan keys.
`Environment.lenders` records the additional lifetimes that limit a
reference. It follows mutable dereferences back to the first shared
reference, whose value can be copied independently. A move, store or
new borrow carries those bounds forward. An unnamed temporary can
defer the check. A named result region constrains every enclosing lender.
For an unnamed result, the caller must provide a result lifetime bound
for each enclosing input. Static and fresh roots have independent
lifetimes. A local or thread-local lender blocks the return.
[`WithinRegion.lender`](../Rust/Proofs/BorrowSafety/Function.lean)
proves that each such lender must satisfy the requested bound.

The order of the quantifiers matters. Fix the MIR, the source facts and
the lowering **before** asking for a graph. Two Lean results explain why.

* [`unconstrained_source`](../tests/Checks/RustCompatibility.lean) proves
  `∃ src, ∀ f, Rust.BorrowSafe src f`. A hand-written `Source` can ignore
  its argument and describe an empty row with no references. Quantifying
  freely over `Source` would make a coverage claim vacuous.
* [`bound_projection_iff`](../Rust/Proofs/Coverage/Diagnostics.lean) proves
  the exact condition for the [adapter](../Rust/Translation/Projection/Borrow.lean).
  `BorrowSafe (p.bind target) f` holds exactly when `target = some f` and
  `ProjectionChecked p f.parameters.length (local_types f).length` holds.
  A missing or different target fails at block zero. After the equality
  check, only the arity and local count enter the diagnostics. The
  projection still has to describe the right Rust operations, and the
  resource proof must cover the emitted code.

[`OpenCrateCoverage`](../Rust/Correctness/Coverage.lean) requires this
judgment at every original index, including uncalled functions. External
symbols can remain parameters. Two results clarify the quantifiers.

* [`open_characterization`](../Rust/Proofs/Coverage/OpenCrate.lean)
  identifies open coverage on runtime MIR with
  a [block certificate](../Rust/Logic/BorrowSafety/Analysis/Blocks.lean) for each
  function of the actual lowered module.
* [`reachable_blocks`](../Rust/Proofs/BorrowSafety/Blocks.lean)
  characterizes a fixed graph by agreement with the
  projection and validity at every [reachable block entry](../Rust/Logic/BorrowSafety/Analysis/Reachability.lean).
  Distinct visits to a loop header may carry different origins and live loans.
  There is no bound on the number of visits.

## What remains to prove for Rattle

[`dispatch_compatibility`](../Rust/Proofs/Compatibility/Function.lean) derives
[`Checker.Safe`](rattle-safe.md) at the start of the body for the given
Rattle scene, holder laws, state, surroundings and goal.
`open_dispatch_compatibility` exposes the lowered function and checked
graph at an open crate index, along with the implication from that
graph's resource obligations to entry safety.
[`module_compatibility`](../Rust/Proofs/Compatibility/Function.lean)
uses `OpenCrateCoverage` and the [runtime fragment](rust-embedding.md)
to obtain the corresponding typed item, lowered function and graph at
each original index. The proof sets the arm count to the number of
source blocks. Entry safety remains conditional on that graph's
resource obligations.

For one checked graph, the general
[resource specification](../Rust/Proofs/Compatibility/Resources.lean)
requires the following proofs for each admissible entry world.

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

The loop invariant pairs a reachable borrow state with the selected
program counter and the ownership assertion supplied for that visit.
The arm proof may use all of `ValidBlock` or ignore it. In particular,
a source summary for a library call describes reference flow. The
implementation still owes the Rattle contract for its effects.

[`BlockResources.no_immediate_fault`](../Rust/Proofs/Compatibility/Function.lean)
isolates the control-flow obligation. For a reachable row with a selected
arm, `Checks.valid_at` supplies the valid block. The arm triple and a
possible ownership state then exclude an immediate fault. An arm that
begins with `unreachable` must therefore have no such possible visit.
The static graph may still include it.

The conclusion mentions `f.body` in the supplied Rattle scene. It does
not construct a matching frame or establish that an admissible world
exists. [`FrameMatches`](../Rust/Logic/Typing/Transfers.lean) relates the scene
to the locals, result and parameters of `f`.
[`Realized`](../Rust/Proofs/Compatibility/Transfers/Spec.lean) exhibits a possible entry with
initially empty non-parameter locals.

## Which assumptions are necessary

The following examples separate three issues that can otherwise look
like a single missing proof.

* **Reference contracts.** [`verified_read`](../tests/Checks/Resources.lean)
  checks function-wide `BorrowSafe` for the linked
  [`read_bool`](rust.md#reading-through-a-reference). With only a non-null
  argument, a realized machine state permits a dangling pointer and Lean
  refutes `Checker.Safe`. With readable Boolean storage, Lean proves
  `Checker.Safe` for the same code and exhibits a possible entry. Safe
  Rust callers owe the second interpretation of `&bool`.
* **Body shape.** For that safe linked load, Lean also proves
  `¬ ResourcesFor … count g` for every count and graph. A real
  entry world forces [`Setup`](../Rust/Proofs/Compatibility/Resources.lean)
  to inspect the first instruction. Its constructors cover a stack scope,
  a parameter store or dispatch initialization. This body begins with a
  load. The [straight-line rule](../Rust/Proofs/Compatibility/References/Dispatch.lean)
  proves safety directly. The structural embedding uses a different,
  [uniform dispatch shape](../Rust/Translation/Structural.lean).
* **Existence of evidence.** [`External.needs_summary`](../tests/Checks/RustCompatibility.lean)
  removes a return summary from a caller that still lowers. No graph
  matches its entry row, so the caller lacks a `Checks` witness. With
  the summary, `External.forward_safe` gives a checked graph and
  establishes entry safety conditional on its resource contracts.

## References across dispatch arms

[`RegisterInput.resources`](../Rust/Proofs/Compatibility/References/Dispatch.lean)
derives the arm triples for register dispatch. The proof takes a matching
frame, a holder and footprint for each reference argument, a return
contract, the declared call contracts, typed rows and dispatch progress.
[`RegisterInput.safe`](../Rust/Proofs/Compatibility/References/Dispatch.lean)
uses the same argument on a body without a dispatch prologue.

The typed rows are a separate proof obligation. Each projection must land
on a listed cell of the right type, stores require a working encoder, and
each jump carries its actual map from registers to original arguments
and byte offsets. The destination row states a predicate on maps and
must type-check for every map satisfying it. Equality to a fixed map
suffices for straight-line paths. A loop can leave a dead temporary
unconstrained. The Rattle resource invariant retains a witness for the
actual map and the corresponding register views at each visit.

* [`prepare_registers`](../Rust/Proofs/Compatibility/References/Safety.lean)
  opens each distinct parameter holder once. Removing a binding from
  the separating conjunction preserves lookups for the other parameters.
  This gives a product of resource assertions, one per input reference.
* [`Footprint`](../Rust/Logic/Typing/References/Types.lean) describes
  the cells by byte offset and type. The input type supplies a separating
  conjunction of these cells, the remaining resources and evidence that
  the addresses fit. `Footprint.part` extracts any listed cell with its
  siblings framed out. A shared input supplies readable shares. A mutable
  input supplies whole shares.
* [`Views`](../Rust/Proofs/Compatibility/References/Views.lean) relates each
  valid reference origin to the pointer in its register. Reborrowing adds
  the field displacement to the parent's offset. A checked dereference
  requires live keys, and a checked write requires a mutable path back to
  the input. Ending a loan can invalidate several descendants while the
  machine registers remain unchanged. The aliases share one ownership
  proof for the original storage.
* [`actions_of_steps`](../Rust/Proofs/Compatibility/References/Actions.lean)
  shows that the source offsets and route table recover every simultaneous
  transfer even when the graph includes loan ends. [`Pending.route`](../Rust/Proofs/Compatibility/References/Routes.lean)
  checks all input reads against the old bindings before installing the
  destination. This also handles a destination that is one of the inputs.
* [`Pending`](../Rust/Proofs/Compatibility/References/Schedule.lean)
  relates the remaining source events to a suffix of the checked row.
  It consumes loan ends wherever the witness places them, including
  between a load and its destination write. Reservation computes the
  pointer. Activation changes the active loan at the original exclusive
  access without emitting a second address computation.
* [`Operations.run`](../Rust/Proofs/Compatibility/References/Operations.lean)
  follows the actual address, load, assignment and store instructions.
  It uses `ValidBlock` to recover live origins and initialization of
  register operands. A store can take a constant or a copied or moved
  register. Each access restores the input footprint. A direct jump
  transports that footprint, the updated origins and the write history
  to the successor. A back edge to entry retains the same resources.

The [regressions](../tests/Checks/Resources.lean) cover a shared Boolean
load and a shared reborrow followed by a constant store through the owner.
`non_null_insufficient` rules out `ValidInputs` for the typed load when the
argument supplies only a non-null pointer. `OrderedChild.typed` covers
both orders of the read and owner write. Only the read-first order admits
a borrow proof, which ends the loan between the load and destination write.
In `OrderedNested.compatible`, block zero borrows the second field of a
Boolean pair mutably and reborrows it shared. Block one loads through the
shared child, ends both loans, writes the loaded value through the owner,
and returns it. Lean checks the linked lowering and proves a possible
entry, `BorrowSafe`, and `Checker.Safe` for the same function. This
two-block example uses hand-constructed Rust MIR.

Permission to write comes from the original parameter's type together
with checked mutability. Rattle can still execute an owner write that violates the
source's loan order. [`OrderedChild.write_first`](../tests/Checks/Resources.lean)
rules out every borrow graph for one such safe execution.

## Stack transfers across dispatch arms

[`Layouts.program`](../Rust/Proofs/Compatibility/Storage/Frame.lean)
constructs the stack program from a type for each MIR local. MIR slot
zero becomes the result after the parameters in the borrow projection.
The derivation pairs each logical slot with the address register dictated
by the lowering. It proves the registers distinct, establishes the initial
write history from the spills and obtains the entry block and argument
bounds from the runtime check.

[`StackProgram`](../Rust/Logic/Typing/Storage/Dispatch.lean) describes each logical
slot by its source local, address register and concrete type. It checks
that the allocation and temporary registers preserve the live addresses
and that every parameter home is filled before dispatch. The
[installation proof](../Rust/Proofs/Compatibility/Storage/Homes.lean)
derives a `Home` for each allocation, including its token and disjoint
remainder. [`StackProgram.setup`](../Rust/Proofs/Compatibility/Storage/Dispatch.lean)
uses the same construction for plain arguments and reference inputs.
It derives the arm obligations on every reachable visit, including
loop iterations, and recovers the storage and allocation tokens on exit.

1. [`checked_reads` and `written_after`](../Rust/Proofs/Compatibility/Storage/Transfers.lean)
   connect each checked block to its visible source accesses. A slot may
   contain uninitialized bytes until its first write. A move leaves
   those bytes in place. The borrow judgment controls subsequent reads.
   Inserting loan ends leaves this history of physical writes unchanged.
2. [`Gather`](../Rust/Proofs/Compatibility/Storage/Arguments.lean) loads
   whole values, projected fields and literals left to right. It preserves
   earlier arguments and installed addresses across cursor reuse. [`StackOps.run`](../Rust/Proofs/Compatibility/Storage/Operations.lean)
   uses the resulting tuple for a pure expression or a declared call.
   Pure expressions must evaluate to a typed result for every typed
   argument tuple. A result may be stored or returned directly.
3. The [scalar proofs](../Rust/Proofs/Compatibility/References/Scalars.lean)
   justify storing `u32` and non-null pointers. Re-reading a pointer
   recovers its address and provenance in either byte order.
   [`product_roundtrip`](../Rust/Proofs/Compatibility/References/Products.lean)
   lifts field round trips to untagged products with disjoint, in-bounds
   fields. It allows padding and arbitrary bytes outside each field.
4. Each direct jump writes an in-range block number to the `u32` program
   counter. Tests check every branch compatible with the selector's
   type and recorded value. With an unrestricted Boolean this includes
   both branches. A reporting call
   with cleanup checks the intervening source row for each outcome.
   Only success writes the result home. The proof preserves the updated
   write history and composes progress across both edges of a split row.
5. A normal return can load the result home and construct the success
   variant. Failure can propagate without reading that home. The result
   representation and the caller's postcondition must admit these values.

[`UntilZero.safe`](../tests/Checks/RustCompatibility.lean) exercises the
open lowering of a hand-written MIR `SwitchInt`. Zero reaches the return
block. A nonzero argument takes a back edge forever. This example uses
the partial claim and ledger. For a Boolean `SwitchInt`, the
[open embedding](rust-embedding.md#semantic-discrepancies-and-remaining-obligations)
first casts the selector to an integer. [`BoolTest.run`](../Rust/Proofs/Compatibility/Storage/Operations.lean)
proves the cast and branch selection, including the register update.
The same rule covers direct and negated assertions. Literals carry their
exact values, so [`Guards`](../tests/Checks/RustCompatibility.lean) can
exclude a trapping default for a known switch key. An impossible arm
still appears in the structural graph.

The [identity proof](../tests/Checks/RustCompatibility.lean) uses
`type_soundness` for the actual structural lowering. It also checks a
two-block variant that jumps after storing the result. A decreasing
rank permits total claims in both cases. The [concrete checker example](../tests/Checks/Resources.lean)
`Structural.safe_transfer` proves both judgments and exhibits a possible
entry with an empty heap for both shapes. The compiler fixtures exercise
[`echo(bool)`](../tests/rust/borrow.rs) with `Copy` and
[`identity<T>`](../tests/rust/core.rs) with `Move`. The structural
interface interprets `T` as `bool` for this example. Deleting the
assignment still allows lowering. [`return_without_assignment`](../tests/Checks/RustCompatibility.lean)
rules out every borrow witness for the resulting uninitialized read.

### Spilled reference parameters

For `fn field_write(x: &mut (bool, bool)) -> bool`, the lowered body
stores `x` on the stack. It reloads the pointer into a scratch register
twice, first to write `x.1` and then to read `x.0`. A decodable non-null
pointer alone would give no way to match those accesses to the input
holder.

1. [`StackOps`](../Rust/Logic/Typing/Storage/Operations.lean) starts with each reference
   parameter pointing to its own root. An assignment replaces the
   destination's origin with the fact proved for the new value.
   [`Compute.copyFrom`](../Rust/Proofs/Compatibility/Storage/Operations.lean)
   retains the source's origin on a copy or move. Other operations can
   discard it. A move leaves the bytes intact while `BorrowSafe` prevents
   reuse. At a join, [`Rows`](../Rust/Logic/Typing/Storage/Dispatch.lean) can admit multiple
   maps of slots to origins. Every incoming edge establishes an admitted
   map, and the arm must type check for each one. These maps are proof
   data. Only the original holder supplies the permissions and bytes.
2. [`encode_home`](../Rust/Proofs/Compatibility/Storage/Transfers.lean)
   uses the non-null pointer round trip to remember both the address and
   provenance. [`Through.locate`](../Rust/Proofs/Compatibility/Storage/References.lean)
   recovers that pointer, follows the declared field offsets and extracts
   the corresponding cell from the input footprint. Reads use its share.
   A store requires an exclusive cell. Writing a pointee leaves the
   pointer slot and its initialization bit unchanged.
3. A [`CellCall`](../Rust/Logic/Typing/References/Contracts.lean) lists pairs of callee
   argument positions and caller roots. [`Gather.run`](../Rust/Proofs/Compatibility/Storage/Arguments.lean)
   proves that these arguments still contain the recovered pointers.
   [`lend_roots`](../Rust/Proofs/Compatibility/Storage/References.lean)
   extracts the declared cells of the selected roots in argument order.
   The roots must be distinct. Other holders, private resources and all
   stack allocations stay with the caller. The callee must return the
   shares at the same addresses on success and unwind. The values in
   exclusive cells may have changed.

The [call tests](../tests/Checks/RustCompatibility.lean) allow reordered
arguments and reject duplicate roots. A reassignment test reads through
the new shared root and rules out reuse of the old exclusive one. The [field test](../tests/rust/OpenFields.lean.in)
rejects a missing footprint or a discarded origin. These conditions
belong to the typing proof. They add no dynamic checks to Rattle.

### References in stack products

[`Compute.product`](../Rust/Proofs/Compatibility/Storage/Operations.lean)
records the typed operands and their origins in the assembled value.
Storing this value requires a byte round trip, which
[`Write.product_roundtrip`](../Rust/Proofs/Compatibility/References/Products.lean)
derives from the layouts of an untagged product's fields.
[`PartOf.product`](../Rust/Proofs/Compatibility/Storage/Products.lean)
recovers a field from the product decoder. It checks fit, alignment,
the declared offset and the field decoder's dependence on bytes inside
the field. For pointers that includes provenance as well as address bits.
[`PartOf.trans`](../Rust/Proofs/Compatibility/Storage/Components.lean)
composes these facts for nested products.

A whole-slot read and a projected read both use `Selection.read`.
The proof splits off just the selected interval, invokes Rattle's load
rule and restores the whole allocation with the same bytes. The
[`packed` test](../tests/rust/OpenProduct.lean.in) checks the full
lowering on x86-64, including the eight-byte offset to the second
pointer and the source route that connects it to the second input.

For an aggregate parameter, [`Parameters.Matches`](../Rust/Logic/Typing/Storage/Parameters.lean)
requires distinct parameter indices and distinct component paths.
Each component must match the source mutability, and all reference
components of the parameter must be accounted for.
[`prepare_values`](../Rust/Proofs/Compatibility/References/Safety.lean)
opens each selected Rattle holder once at the actual register value.
The input type supplies an entailment from these assertions to a bundle
of reference footprints and pure facts about the corresponding values.
[`StackProgram.structured`](../Rust/Proofs/Compatibility/Storage/Dispatch.lean)
uses the spill proof to carry those facts into dispatch.

When the footprint depends on the inputs, a
[`ParameterFamily`](../Rust/Logic/Typing/Storage/Parameters.lean) specifies a common
list of holders. Opening them supplies an existential case and its
bundle. [`structured_cases`](../Rust/Proofs/Compatibility/Storage/Dispatch.lean)
requires typing and call contracts for every case of the same body and
uses a single checked graph and progress proof. The case is chosen from
the inputs before executing the first instruction. `ParameterInput` is
the specialization with a single case.

The [`unpacked` fixture](../tests/rust/typing.rs) derives this entailment
for a pair of pointers. Its type interpretation identifies the two
values in the tuple and supplies one readable share for each. The two
roots are distinct indices. Their machine addresses may coincide when
their shares are compatible.

### Slice indexing

For a dynamic index immediately after dereference, the open interface
identifies the slice representation with Rattle's shared or mutable slice
language item. [`Structural.path`](../Rust/Translation/Structural.lean)
keeps the two-word reference intact for `in_slice`. A thin pointer load
would lose the length and read the header from the wrong place.

[`SliceAccess.Typed`](../Rust/Logic/Typing/Storage/Slices.lean) requires that the
actual index and length determine a valid cell of the data pointer's
footprint. [`slice_check_iff`](../Rust/Proofs/Compatibility/References/Bounds.lean)
proves that the two strict unsigned subtractions succeed exactly for
`index < length`, including the empty case. [`Typed.locate`](../Rust/Proofs/Compatibility/Storage/Slices.lean)
runs the loads and arithmetic, uses the footprint to rule out address
wraparound and reassembles the required resources. The rules preserve
the other arguments and the stack homes across scratch register writes.

[`OpenSlices.read_safe`](../tests/rust/OpenSlices.lean.in) proves
`BorrowSafe` and Rattle entry `Safe` for the complete imported read.
The slice holder supplies its actual data pointer, length and cells
for every offset below the length. A separate integer holder supplies
the index. Neither has to know the other argument. The proof of
`inputs` combines them into a `ParameterFamily` indexed by the pair.
The metadata primitive has
a [result contract](../Rust/Logic/Typing/References/Contracts.lean) returning field 1 of
argument 0. [`Returned.holds`](../Rust/Proofs/Compatibility/Storage/Arguments.lean)
recovers the length from that actual argument. The
[`usizeLt` and `assertLt` rules](../Rust/Proofs/Compatibility/Storage/Operations.lean)
prove the comparison, preserve its result across the Boolean spill
and carry the strict bound only to the access arm. Empty slices and
out-of-range indices take the panic exit. The type interpretation and
the external metadata contract are premises. No index bound is assumed.

[`Store.write_safe`](../tests/rust/OpenSlices.lean.in) checks the full
mutable write with the same index and length conditions. Rustc first
takes a temporary raw pointer solely to inspect the metadata. The
[projection](../Rust/Translation/Projection/Access.lean) records
`inspect` for this use, so the exclusive reference requires no `Copy`
permission. The structural interface gives the temporary the same
two-word representation as the input. The store uses the input's
exclusive footprint. Returning `()` constructs the unit constant
without loading an uninitialized result slot. A negative test rejects
an index equal to the length even with a cell at that offset.

### Returned references

The [`read_echo` test](../tests/rust/OpenReturned.lean.in) uses the
exported MIR for `*echo_ref(x)`. Two independent facts are needed.
The source call summary routes the borrow from `x` to the temporary.
The [callee contract](../Rust/Logic/Typing/References/Contracts.lean) proves that a
successful payload equals the actual argument, including provenance.
[`Reported.holds`](../Rust/Proofs/Compatibility/Storage/Arguments.lean)
combines that equality with the gathered origin. The success edge
initializes the temporary, and the next arm dereferences it using the
restored share. Unwind leaves the destination untouched. A plain
`report` contract or the wrong argument index cannot justify this read.

[`StackForward`](../tests/Checks/Resources.lean) supplies a concrete
contract satisfying `reportAlias` on success and failure. Direct calls
can use `alias` for an unwrapped result.

[`ResultRule.project`](../Rust/Logic/Typing/References/Contracts.lean) describes
a pointer at a byte offset from an argument with the same provenance.
The [register rule](../Rust/Logic/Typing/References/Operations.lean) advances
the caller's known offset and permits a mutable reference to become
shared. The footprint still has to justify each load or write.
[`Returned.product` and `Returned.choice`](../Rust/Proofs/Compatibility/Storage/Arguments.lean)
recover field origins and facts common to every allowed return. A
`reporting` contract transfers these facts on success. A custom relation
can justify a stored origin only with a proof for every matching result.

## Calls that change ownership

[`TransferAt`](../Rust/Logic/Typing/References/Contracts.lean) checks the callee's actual
Rattle contract, its argument values, call measure and obligation ledger.
The postcondition specifies what the caller owns for each possible result.
`CallAt` specializes this rule to calls that restore the original resources.
[`TransferAt.frame`](../Rust/Proofs/Compatibility/References/Operations.lean)
keeps unrelated caller resources separate throughout the call.

[`effectContracts`](../Rust/Logic/Typing/Boundary.lean) lets one contract
instance describe the old resources, returned value and new resources.
[`Effect.transfer`](../Rust/Proofs/Compatibility/Boundary.lean) derives
the instruction's call premise from a registered instance and typed
arguments. The [examples](../tests/Checks/RustEffects.lean) cover
returning a reborrow of the installed value and returning one argument
while storing the other. They assume the corresponding callee contracts.
An ordinary type signature cannot establish these relations.

[`WellTyped.exchange`](../Rust/Logic/Typing/Function.lean) checks replacement
and swap for reference-valued cells on the normal return path. The
typing rule matches the complete source route, including all installations,
against the lowered call or the intrinsic's loads and stores.
`ExchangeOwnership` supplies the input
holders. The result entailment names the new cell contents and retains
both referents. For a call instruction, `SoundCalls` requires the exact
result pointer or unit and the exact cell updates. The callee borrows
the cell ownership. The caller frames out the referents.

The [non-inlined fixtures](../tests/rust/ExchangeCalls.lean.in) prove
`WellTyped`, `BorrowSafe`, and conditional Rattle entry safety for
imported Rust calls to replacement and swap implementations.
[`exchange_sound_calls`](../Rust/Proofs/Compatibility/Boundary.lean)
instantiates `SoundCalls` from explicitly registered exchange
contracts. [`exchange_meets`](../Rust/Proofs/Compatibility/Boundary.lean)
checks a registry row against the actual callee denotation, including
argument checking, frame reservation and the return type check.
The linked fixture discharges every registered row for the two
wrappers and their two implementations. Rattle adequacy then gives
`NoFault` for any invocation with the required initial resources.
Removing the installation from a source route fails the typing rule
with the same call and return instructions.

The [instruction rules](../Rust/Proofs/Compatibility/Instructions/Ownership.lean)
apply directly to `Instructions.body`, the arm judgment in
`Instructions.Conditions`. The destination register selects the result
and its resources. For a reporting call, `body_report` checks the tag and
extracts the payload only on success. `body_init` turns writable storage
into a typed cell. `body_load` preserves that cell for the next operation.

[`OwnedResult.safe`](../tests/Checks/RustFresh.lean) checks a hand-built
two-arm Rattle caller. Its first arm calls an allocator, which either
fails or returns a pointer with uninitialized storage and a release token.
Failure returns false. A successful jump carries ownership at the actual
pointer into arm one. That arm initializes the cell, reads it, transfers
the cell and token to a release call, then returns the value. The proof
constructs the dispatch invariant and a decreasing rank. A missing payload
register contradicts the second arm's invariant.

The example assumes a matching checked graph and contracts for both
external functions. It proves entry safety of this caller. The separate
`Fresh.covered` example in the same file checks the borrow projection of
a `Box::leak` pattern. A fresh origin in a borrow summary alone supplies
neither bytes nor a release token.

### Replacing a reference

The [`replace_counter` example](../tests/rust/typing.rs) redirects a
mutable counter reference. Its [Lean proof](../tests/rust/Replace.lean.in)
supplies the source lifetimes and final moves for `BorrowSafe`.
The linked implementation uses ordinary Rattle instructions.

[`NestedReference`](../Rust/Logic/Typing/References/Types.lean) interprets
`&mut &'a mut u32` as an exclusive pointer cell together with ownership
of the `u32` at the stored pointer. The incoming argument owns a separate
`u32`. [`body_replace`](../Rust/Proofs/Compatibility/Instructions/Ownership.lean)
checks the load and store at the same address. It keeps the old pointer
including its provenance, proves that the cell holds the new pointer,
and preserves both referents. [`NestedReference.frame`](../Rust/Proofs/Compatibility/References/Operations.lean)
reassembles the receiver with the new referent. Ownership of the old
referent goes to the result.

`CounterExchange.entry_safe` derives Rattle entry `Safe` given a matching
frame, the two typed argument holders and a postcondition that accepts
the restored receiver and returned reference. It uses the
`WellTyped.exchange` derivation and the general type soundness
theorem. The static rule consumes the outer receiver.

For a plain link from an exclusive payload inside a borrowed cell,
[`DirectTransfer`](../Rust/Logic/BorrowSafety/Routes.lean) requires either
the receiver returned with that payload in place or a simultaneous
replacement. The [open call test](../tests/rust/Replace.lean.in)
removes just the installation from the `mem::replace` summary and
refutes `BorrowSafe`. A single returned view of a moved receiver may
point at a field of the original referent. In this case
[`ProjectedCell`](../Rust/Logic/BorrowSafety/Routes.lean) checks the declared
projection and the rest of the nested path. The projection cannot cross
another pointer or detach the payload from the returned receiver.
When a call reborrows a payload in place, the receiver lifetime limits
later uses of the view, including a transfer to another named slot.

In [`swap_slot`](../tests/rust/SliceUpdates.lean.in), rustc first borrows
the selected element and passes this temporary to `mem::replace`. The
[`ProjectedReceiver` rule](../Rust/Logic/BorrowSafety/Routes.lean) requires
one live exclusive loan from an input, matching component types and
regions, and a separate destination for the result. The call returns the
previous origin and installs the incoming reference in the parent view.
[`installed_after_expiry`](../Rust/Proofs/BorrowSafety/Routes.lean) proves
that ending the temporary loan preserves the installation. An expired
receiver or an insufficient input lifetime fails the call rule.
The [in-bounds arm proof](../tests/rust/SliceUpdates.lean.in) checks the
actual address calculation and strict index subtractions, then applies
the same replacement rule to the selected cell. The displaced reference
reaches the result register, and all resources outside the cell stay
in the frame. Whole-function typing still needs a proof connecting the
guard and its panic edge to that arm.

### Exchanging references

A [call](../Rust/Logic/BorrowSafety/Routes.lean) reads every component
before any update. Through a temporary receiver, each destination is
relative to its loan's path in the parent. The parent must be separate
from the result and input operands. An exclusive source must move by
value or receive a replacement in the same call. An installation needs
a matching inner lifetime and an effect for each reference component
below the destination. One live receiver loan can span several
dereferences of input references. A further outstanding loan requiring
another parent writeback is outside this rule.
[`checked_writeback`](../Rust/Proofs/BorrowSafety/Routes.lean) proves
that a checked installation through a live receiver gives the selected
parent slot the source's pre-call origin. Ending any list of loans
outside `Regions.lasting` preserves that origin. An installed reference
may depend only on those lasting loans. The swap proof applies this theorem to both
receivers in the same pre-call environment.

The [swap proofs](../tests/rust/Swap.lean.in) cover exclusive and shared
payloads, a nested receiver and a read after both loans expire. In the
read case only the right input may supply the result. The negative
control omits one write and fails even with both loans still live.

`SwapEntry.entry_safe` derives Rattle entry `Safe` for `exchange_handles`.
Its `WellTyped.exchange` derivation checks both writes and the unit
return. The assumptions are a matching frame, two `NestedReference`
argument holders owning the declared payloads, and a postcondition
that accepts both reassembled holders and the unit result. The
[instruction proofs](../Rust/Proofs/Compatibility/Instructions/Ownership.lean)
load both exact pointers before either store. Each store changes one
cell while preserving both referents. The continuation pairs each
pointer with its original payload in the opposite cell. This argument
uses the same load and store rules as `body_replace`. The shared-payload
fixture lowers to the same body. The nested and post-swap read cases
have separate borrow proofs and still need their own entry arguments.

## Calls with two outcomes

[`call_report`](../Rust/Proofs/Compatibility/Control/Calls.lean)
uses a resolved callee, typed registers, `CanCall`, the ledger condition
and a Rattle ownership contract. The contract describes which resources
return on each outcome. Lean derives the call, tag read, switch and
success payload extraction. The two continuations may require different
resources. This rule covers calls that need no late method table reservation.

For register dispatch, [`Arm.report`](../Rust/Logic/Typing/References/Dispatch.lean)
checks the two intermediate source rows. [`Arm.run`](../Rust/Proofs/Compatibility/References/Arm.lean)
reads the arguments on both paths and writes the payload only on
success. Each continuation receives its own checked state. On a jump,
the [dispatch proof](../Rust/Proofs/Compatibility/References/Dispatch.lean)
follows the intermediate row and composes the rank decreases along the
path. [`Cleanup`](../tests/Checks/Resources.lean) proves typing and borrow
safety for a call whose failure path returns its original argument. A
cleanup path claiming the success-only destination write is rejected.

[`Cleanup.safe`](../tests/Checks/RustCompatibility.lean) checks the
open lowering of a hand-built MIR call with two `u32` arguments. Success
stores the result and jumps to the return block. Failure jumps to a
cleanup block that resumes unwinding. Each path decreases the rank on
both edges, including the jump from its intermediate source row. The
negative test rejects a cleanup row that claims the destination write.

[`External.forward_entry`](../tests/Checks/RustCompatibility.lean)
proves `BorrowSafe` and `Checker.Safe` for the whole open lowering of
[`forward_ref(x: &bool) -> &bool`](../tests/rust/borrow.rs) at a fixed
interface. Its premises are a valid shared input, a representation for
successful returns and a contract for the declared call. Lean derives
the allocation and spill obligations from the local types. The example
types both arms and gives a rank that decreases from one to zero.
Success stores the returned reference before the jump. Unwinding propagates failure without writing the result home.

[`StackForward.verified`](../tests/Checks/Resources.lean) instantiates
these premises in a concrete Rattle scene and exhibits a possible entry
with a readable Boolean. The [compiler fixture](../tests/rust/Borrow.lean.in)
isolates the freshly imported caller. The external contract requires
read permission for the argument and restores it when returning the
argument or unwinding. The proof rejects using a different root to meet
that requirement. The borrow summary records the origin of a returned
reference. Removing the summary refutes open borrow coverage. Removing
the contract leaves `SoundCalls` false.

The external contract is an assumption about `echo_ref`. Verifying a
linked implementation and proving a functional specification for the
returned pointer are separate tasks. Bodies outside the stack typing
rules can use the [instruction and invariant conditions](#runtime-entry-soundness).

## Reusing a borrow proof

The [rebinding proofs](../Rust/Proofs/Coverage/Rebinding.lean) fix the source
crate, index and evidence. Given a checked graph, `witness_compatibility`
shows that the same graph checks against a new target of equal arity
exactly when its reachable events fit the target's local count.
Arguments come first in the logical numbering, followed by the result
and remaining locals. Emission, borrow projection and frame typing share
[`MIR.logicalLocal` and `MIR.sourceLocal`](../Rust/Translation/MIR.lean).
For a two-argument function, MIR slots `_1`, `_2`, `_0` map to logical
locals `0`, `1`, `2`. Lean [proves both round trips](../Rust/Proofs/Embedding/Lowering.lean)
at every arity. The local count alone says nothing about the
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
  safety for a lowered self-loop with one checked graph. It proves the
  stack scope and dispatch arm assuming matching frame locals, a partial
  claim and an empty ledger. The empty row exercises control flow only.
* [`External.coverage` and `External.needs_summary`](../tests/Checks/RustCompatibility.lean)
  use a caller forwarding a shared reference through an unlinked symbol.
  Open coverage holds for every interface with the supplied result
  summary. Removing just that summary refutes coverage. For arbitrary
  interfaces, `External.forward_safe` still requires resources. The
  [fixed interface example](#calls-with-two-outcomes) discharges them.
* [`open_drops`](../tests/Checks/RustUniversal.lean) reuses the linked
  `drop_two` borrow proof for every interface in both panic modes.

Run `lake build Rust.Proofs.Coverage.Rebinding Checks.RustCompatibility Checks.Resources Checks.RustTyping Checks.RustUniversal`
to check the comparison and examples. `make rust-check` also instantiates
`verified_read`, `StackForward.verified` and both forms of `safe_identity` with fresh compiler
output in the [borrow fixtures](../tests/rust/Borrow.lean.in) and
[generic identity check](../tools/check_rust_mir.py).
