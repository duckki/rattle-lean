<!-- Local: Comparison of the Lean safety judgment with the pinned Rattle sources. -->
# Rattle’s safety judgment

[`Rattle.Checker.Safe`](../Rattle/Logic/Checker/Invariant.lean) states the proof
obligation at one MIR position. It follows [`checker/src/Invariant.antt`][safe]
at Rattle revision `3237c14`. It can be used directly in Lean without running
a checker. Execution reads no proof, loan state or borrow checker verdict.

```lean
import Rattle

#check Rattle.Checker.Safe
#check Rattle.Checker.safe_iff
#check Rattle.Checker.safe_return
#check Rattle.Checker.not_safe_unreachable
#check Rattle.Checker.Safe.request_defined
#check Rattle.Ownership.Stored.setting
#check Rattle.Checker.whole_laws
#check Rattle.Checker.Planting.holder_laws
#check Rattle.Typing.Holders.variant_laws
#check Rattle.Typing.Holders.pinned_laws
#check Rattle.Typing.Holders.array_laws
#check Rattle.Typing.Holders.Borrows
#check Rattle.Typing.Holders.Borrows.referring
#check Rattle.Checker.Safe.body
#check Rattle.Checker.Safe.call
#check Rattle.Checker.CheckedProgram.adequate
#check Rattle.Sep.Adequate.adequate
#check Rattle.Sep.Adequate.stored_keeps
#check Rattle.Sep.Adequate.total_call_returns
#check Rattle.Sep.Adequate.limited_call_is_within
#check Rattle.Sep.Adequate.Proved.adequacy
```

## What a proof must establish

For fixed declarations, a resource interpretation and a function scene,
the definition has the following form. Lean infers the scene `Z` from the
holder witnesses `laws`.

```text
Safe laws s around Goal position =
  ∀ W, Holds laws s around W →
       Always W Goal →
       Derivation Z.typing (context_of Z s around W []) (W.assigned, position)
```

* `Holds` supplies a witness for every bound variable. A witness selects a
  listed case and connects its value or stack address to MIR locals. It
  checks drop flags, conditional ties, damage and loan compatibility at
  every projection. The variable must own the corresponding holding in
  the world. Extra entries in the world are allowed.
* `Always` requires the outstanding goal for every assignment of final
  values satisfying the world's facts. The caller must establish that
  the actual world satisfies these premises.
* [`Derivation`](../Rattle/Logic/Typing/Context.lean) requires a proof for
  **every** list of ended atoms. Its hypotheses are lifetime tools,
  variables, operands, facts, thread resources, other resources including
  frame and storage, and the shares left after accounting for guards.
  The checker position starts with an empty operand list.

[`safe_iff`](../Rattle/Logic/Checker/Proofs.lean) expands this obligation into a
separation logic triple. For each started frame and each concrete local
environment consistent with the assignments, a well-typed focus must
satisfy the triple for [`code_at`](../Rattle/Logic/Sep/Statements/Control.lean).
This uses the existing MIR statement denotation and resumes the enclosing
stack. A function return must meet the result type and postcondition,
including the returned token and thread resources. Loop and join cut
points use their own assertions.

The [triple](../Rattle/Logic/Triples/Triple.lean) requires a derivation from
the entry tree to a return. A fault requires an impossible assertion,
choice covers every branch, and [operations](../Rattle/Logic/Triples/Rule.lean)
have explicit rules. For example, a world request must be defined for
every machine choice and restore the required resources for each eligible
reply. Calls use contracts. A partial loop can repeat only under the
corresponding rule for outstanding obligations.

## Using the concrete resources

[`Stored.setting`](../Rattle/Logic/Ownership/Setting.lean) constructs the
resource interpretation for a scene. Give it the meaning of any client
atoms, MIR declarations, claims about the run and contracts for calls.
For a program with no client atoms, use `C := Empty` and `Empty.elim`.
The setting builds the machine assertion, ownership world, lifetime
tokens and lender rights together. The interpreter uses none of them.

The [ghost tables](../Rattle/Logic/Assertions/Ghost.lean) store fractional
ownership and permanent registry entries. Lean proves the
[table and registry laws](../Rattle/Logic/Assertions/GhostLaws.lean),
including that two shares of a cell must agree on its value. This connects
the two sides of a memory proof. The machine owns a share describing the
actual block or byte, and the program must supply a compatible share.

* [`machine_state`](../Rattle/Logic/Triples/State.lean) combines the
  [heap and access history](../Rattle/Logic/Triples/State/Heap.lean),
  sleeping threads, the permitted trace and remaining setbacks.
* [`Stored.world`](../Rattle/Logic/Ownership/Stored/World.lean) records
  loans, their phases, outstanding rights to recover resources, invariants
  and the [thread ledger](../Rattle/Logic/Triples/State/Ledger.lean).
  [Lifetime marks and observations](../Rattle/Logic/Ownership/Alive.lean)
  record what threads have seen and which equations constrain final values.
* The [agreement theorems](../Rattle/Logic/Ownership/Agreement.lean)
  connect rights to the machine. `allocation_live` identifies a live block,
  its kind and its range. `byte_agrees` identifies a live byte and its
  contents. A full share also implies that the block is writable.
  `live_token_excludes_dead` rules out claiming that a lifetime has ended
  while holding a token for all its atoms.

## Correspondence with Rattle

The quantifiers in `Safe` are the same as in [the original][safe]. Every
realization of the checker state that satisfies the goal must admit a
derivation at the given position, starting with no operands. The main
specializations concern what those quantifiers range over. AnTT can use
a type whose inhabitants carry evidence as a goal. Lean uses a proposition
and keeps any data needed for execution in the world or the scene.

| Upstream component | Lean representation |
|---|---|
| [State and scene][scene] | [State](../Rattle/Logic/Checker/State.lean) keeps the fields the judgment reads. Lookups replace the checker's keyed tables. |
| [Ownership and holders][holder] | [Holder](../Rattle/Logic/Typing/Holder.lean) uses the meanings of formulas as assertions. It includes all four stances and the nine holder laws. [Fits](../Rattle/Logic/Typing/Fits.lean) tracks loans, expired atoms and guard shares. |
| [Typing context][context] | [Context](../Rattle/Logic/Typing/Context.lean) constructs the hypotheses and activation. The general proof scripting interface is specialized to executing MIR. |
| [Tree derivations][leads] | [Leads](../Rattle/Logic/Triples/Triple.lean) specializes the rules to execution trees. The upstream jump type is empty for this system. |
| [Assertions][assertion] | [Assertion](../Rattle/Logic/Assertions/Assertion.lean) uses a partial resource composition, growing thread views and frame-preserving updates. Logical claims use Lean `Prop`. |
| [Ghost resources][ghost] | [Ghost](../Rattle/Logic/Assertions/Ghost.lean) implements the tables and registries in one product indexed by table name. Dyadic shares have rational weights. |
| [Machine state][machine] | [State](../Rattle/Logic/Triples/State.lean) provides the machine assertions used by the operation rules. [RunClaims](../Rattle/Logic/Triples/State/Model.lean) supplies the program-specific assumptions. |
| [Stored ownership][world] | [World](../Rattle/Logic/Ownership/Stored/World.lean) interprets loans and invariants. A law family is represented by the relation of its premise and conclusion pairs. |

The judgment remains parametric in `Setting` and the scene. An arbitrary
setting need not model the machine. The concrete setting uses a small
[formula language](../Rattle/Logic/Triples/State/Model.lean) for stored
resources. It includes separation, alternatives, observations, live atoms
and existential models. A lender must exhibit a stored formula with the
required meaning. The client supplies the interpretation of additional
atoms, type meanings and contracts. This leaves much of Rattle's
[crate specification language][formula] outside the port.

### Using a holder for a field

The [cursor](../Rattle/Logic/Typing/Cursor.lean) saves the resources needed
to rebuild its enclosing place. For a pair it keeps the sibling, the
parent's predicted value and the fact that putting the original component
back reconstructs the parent. `enter_pair` requires a present value.
`leave_pair` combines the resulting holdings. On a read, `IsKept` forces
the returned component to agree with the original. On a change, the lens
puts the replacement into the parent. The [nested field example](../tests/Checks/ByRules.lean)
applies both projections to read the second field.

For a variant, [`in_fields`](../Rattle/Logic/Typing/Rules/Places.lean)
combines the known tag with a proof from the shell that the variant exists.
That proof remains available when the shell is lent. The return route
replaces the loans of that variant and keeps the parent's marks.
`part_way_back` uses `IsKept` to restore the invariant after a read.
For a change, `StaysValid` requires the invariant for every replacement
unless the loan marks already permit it to be broken. The
[`read_variant` example](../tests/Checks/ByRules.lean) selects the second
variant, reads its first field and reconstructs the parent.

A predicted value can depend on loans that have yet to end.
[`make_promise`](../Rattle/Logic/Typing/Holders/Pledges.lean) registers the
prediction and proves that each such dependency precedes the new entry.
[`split_promise`](../Rattle/Logic/Typing/Holders/Stored/Basic.lean) retains
the two parts of the stored formula so each can be recovered separately.
This justifies [copying and combining predictions](../Rattle/Logic/Typing/Proofs/Context.lean)
without duplicating arbitrary ownership. [World](../Rattle/Logic/Typing/Holders/Stored/World.lean)
lifts these loan updates into the enclosing resources. These are proof
steps. They add no events to the MIR execution tree.

## Constructing holders

[Planting](../Rattle/Logic/Checker/Planting.lean) follows Rattle's
[planting algorithm][planting]. [`Descriptions`](../Rattle/Logic/Checker/Planting/Construction.lean)
supplies the type structure, region positions, pin projections and the
resources left outside each component. It is proof input. It adds no MIR fields or steps.
The [skeleton][skeleton] becomes a [tree indexed by its cell](../Rattle/Logic/Checker/Planting/Skeleton.lean).
At depth zero the tree retains the entire cell. A whole local lends
nothing. An opened mutable reference uses its referent's lending assertion.
The normal depth is the longest projection path plus two.

| Type or site | Construction |
|---|---|
| Whole places and ghosts | A [leaf](../Rattle/Logic/Typing/Holders/Shell.lean) holds the value or records its loan, remaining share and outstanding reader pledges. |
| Structs and enums | A [part](../Rattle/Logic/Typing/Holders/Part.lean) selects the variant. [Pairs](../Rattle/Logic/Typing/Holders/Pair.lean) separate the fields. Stored fields use layout offsets, while locals use aggregate values. |
| Arrays and slices | [Elements](../Rattle/Logic/Typing/Holders/Elements.lean) share one prediction and the loans below the left edge. A local array stays whole. A slice supplies its start pointer and length, with offsets determined by element size. |
| Mutable references | A [reference](../Rattle/Logic/Typing/Holders/Reference.lean) opens when the holder's lifetime ends no later than the reference lifetime. A stored pointer needs a layer for the pointer word. A parked borrow remembers the atoms and loans needed to check `Fits` on reopening. |
| Pin projections | A projected local pointer opens a pinned tree. The pin map selects pinned and ordinary field cells. A pinned variant requires a [valid placement and a tag readable independently of its fields](../Rattle/Logic/Ownership/Place.lean). |
| Trait objects | A local or stored wrapper opens an [object](../Rattle/Logic/Typing/Holders/Objects.lean). Its state contains the two words, a model tag and a predicted reference. The hidden implementation must be listed. Its reference receives the object's loans unchanged. |

The [pinned field form](../Rattle/Logic/Typing/Holders/Pinned.lean) distinguishes
an intact field from a field dropped in place. A dropped field retains its
storage and a predicted value. It has both a break mark and an exact guard.
The break blocks reads and the guard prevents a join from creating this
state. `as_dropped` introduces the holding and `dropped_room` recovers
the storage. An ordinary field of the same pinned parent starts a fresh
[full-depth traversal](../Rattle/Logic/Checker/Planting/Construction.lean).
The [tests](../tests/Checks/Planting.lean) distinguish these cases.

### What the type interpretation must prove

Rattle's [scene laws][laws] give each type entry [`TypeLaws`][typelaws].
Lean's [`EntryLaws`](../Rattle/Logic/Checker/Planting/Entries.lean) capture
the part needed here in terms of interpreted cells. They quantify over
types, region arguments, addresses and values. They mention no trees,
projection depths or safety judgments.

1. [`checked_of_entries`](../Rattle/Logic/Checker/Planting.lean) derives
   `Checked` for every depth and lifetime. Its induction keeps the current
   and previous depths together for stored references. The proof covers
   ordinary storage, pinned cells and local projections.
2. [`certify`](../Rattle/Logic/Checker/Planting/Skeleton.lean) proves all
   nine holder laws by recursion on a tree satisfying these obligations.
3. `holders_of_entries` packages the witnesses for `Checker.Safe`. The
   [reference example](../tests/Checks/Safe.lean) supplies the ownership
   and borrowing facts once for its two kinds of type entry.

For a local struct or enum, [`payload_laws`](../Rattle/Logic/Typing/Holders/Local.lean)
derives `IsPart` from opening and closing the declared ownership assertion.
It checks the [model and value shapes](../Rattle/Logic/Ownership/Builtin.lean)
and works for arbitrary lending assertions on the fields. Every
`IsPart` includes `content_is`, so building a parent and extracting its
payload must recover the same child. For an array, `one_element` returns
the indexed holding and a proof that any replacement with compatible
loans can be put back.

For stored data, [`fields_shape`](../Rattle/Logic/Typing/Holders/Storage.lean)
proves that the nested pair checks agree with a single length and shape
check on the model, both when owned and when lent. `variant_laws` and
`pinned_laws` use that fact to derive `IsPart` from the interpretation's
field assertions, invariant, remainder and rules for storage and sharing.
The pinned case also requires valid placement and separation of the tag.
`stored_laws` reconstructs a stored reference or object from its word and
payload. `array_laws` retains a placement proof and checks each element
against the same model. Both derive `IsPlainPart`.

### References and guards

[`Borrows`](../Rattle/Logic/Typing/Holders/Borrow.lean) has Rattle's four
type-specific obligations. The model must have the shape of a mutable
reference. Opening gives the tracked current value and the borrow of the
referent. Closing restores ownership. Lending the target must imply the
shared assertion. `thin_borrows` proves these obligations for the built-in
thin reference. `Borrows.own_eq` proves that every reference satisfying
them has the same ownership assertion as the corresponding built-in.

The stored interpretation uses a half share of a ghost note to track a
value. `fguard` records the spare token, its extension and how to restore
it. `guard_fits` transports that proof across a compatible change of marks.
`reference_form_eq` identifies the parked formula with the form used by
the holder. `held_open_eq` separates the open referent from its ticket
and the tools for the halved token. The stored `borrow`, `owed` and
`parked` predicates require registered formulas representing their payloads.
In the [stored model](../Rattle/Logic/Typing/Holders/Stored/Reference.lean),
`tracks_agree` uses agreement of the ghost notes and a common solution
of their observations. It gives `borrowed_at` the exact current value of
the referent. `included_twice` uses the registry entry and visibility to
duplicate an inclusion proof while leaving the live token unchanged.
`way_out_lasts` then makes the inclusion available without consuming
the resources needed to close the borrow.

[`stored_access`](../Rattle/Logic/Typing/Holders/Stored/Parking.lean)
proves the six fields of [`AccessRules`](../Rattle/Logic/Typing/Holders/Reference.lean).
The proof follows the resources through a complete cycle.

1. [Marking](../Rattle/Logic/Typing/Holders/Stored/Marking.lean) and
   [inclusion](../Rattle/Logic/Typing/Holders/Stored/Inclusion.lean) split
   a registered fraction and extend the caller's token. A return ticket
   records how to undo that extension.
2. [Exchange](../Rattle/Logic/Typing/Holders/Stored/Exchange.lean) removes
   a registry entry temporarily. [Loan updates](../Rattle/Logic/Typing/Holders/Stored/Loans.lean)
   check the two halves of the phase, replace the deposit and restore
   the entry. A recovered loan cannot be opened again.
3. [Opening](../Rattle/Logic/Typing/Holders/Stored/Opening.lean) takes the
   current referent from a full or parked reference. The caller gives up
   its tools during this step. `use_token` frames the ticket around a
   step using the halved token. `shorten` restricts sharing to the meet
   of the requested and reference lifetimes.
4. `reference_rejoin` resets both note halves, pays the debt and restores
   the caller's token. Alternatively, `park_again` stores the referent
   with its tracking note. `contents_return` uses the referent's return
   proof when unguarded. With a guard, a live token excludes the death
   of its bound. `reference_returns` recovers the predicted model and
   the ownership assertion when the enclosing lifetime ends.

[Loans without a visible payload](../Rattle/Logic/Typing/Holders/Stored/Unseen.lean)
retain the exact syntactic formula. `unseen_open` provides it at the
recorded view. `unseen_close` returns the live token first and leaves an
obligation to restore the contents at the join of the old and additional
views. This order allows the contents themselves to use the token.
[`ended_loan`](../Rattle/Logic/Typing/Holders/Stored/Names.lean) registers
an already recovered row with both side keys. Opening it would require
a live token for a lifetime known to have ended.

### Remaining differences from Rattle

Rattle stores syntactic formulas. The Lean holder interface works with
interpreted assertions. `stored_referring` requires a formula whose
interpretation is the particular guarded payload being parked. It
also requires the four `Borrows` laws, lifetime restriction for the shared
interpretation, a holder for the child and the outlives relation.
[`Tree.form`](../Rattle/Logic/Checker/Planting/Skeleton.lean) determines
that payload independently of its proof. [`stored_reference`](../Rattle/Logic/Checker/Planting.lean)
discharges a reference node's obligations using those inputs. No encoding
of arbitrary Lean predicates as formulas is assumed. The generic
`Entries` interface also accepts protocols that support every payload.

The [name allocation rules](../Rattle/Logic/Typing/Holders/Stored/Names.lean)
store predicates with values in `Prop`. For user-defined resource
algebras, `new_element` takes the element interpretation and the
`Algebras.add` law used in Rattle. Lean does not construct a universal
model of user-defined algebras here.

The storage declarations still take the meaning of typed bytes, the
resources recovered on discard and the pack and share updates as premises.
Upstream derives them from its type names, builtins and memory model.
For trait objects, Lean takes the table resource,
the listing predicate and a proof that the table resource can be copied
from the interpretation. The upstream proof uses the contract for the
dynamic pointer. Lean also omits the checker's `Follows` and outline
correspondence proofs.

[`Holders.Stored.loan_rules`](../Rattle/Logic/Typing/Holders/Stored.lean)
proves the structural and loan rules in the concrete stored model.
[Issuing a pledge](../Rattle/Logic/Typing/Holders/Pledges.lean) allocates a
fresh loan entry. [Recovery](../Rattle/Logic/Typing/Holders/Stored/Recovery.lean)
temporarily removes its deposit while recovering nested loans. A dependency
has greater age or the same age and a smaller registry index. The oldest
age in the table bounds this recursion. The [earliest view](../Rattle/Logic/Typing/Holders/Stored/Earliest.lean)
at which the lifetime is dead lets both sides recover their values with
the necessary visibility.

A client still supplies the ownership interpretation and its lending and
storage laws.
[`whole_laws`](../Rattle/Logic/Checker/Whole.lean) works directly in the
stored model for whole MIR places where sharing preserves full ownership.

## Whole-program adequacy

A single `Checker.Safe` position can be vacuous if no world satisfies its
hypotheses. [`CallEntry`](../Rattle/Logic/Checker/Function.lean) supplies a
world satisfying `Holds` and `Always`, the ended atoms and known argument
locals. It connects the generic arguments, frame, thread and claim to the
actual invocation. The call precondition must entail the hypotheses of
this world and the return resources must entail the call postcondition.

At the start of a function, [`Safe.call`](../Rattle/Logic/Checker/Function.lean)
derives the triple for Rattle's [`denotation`](../Rattle/Logic/Semantics/Denotation/Denotation.lean).
The proof reserves the frame and optional tables, checks the type arguments,
and handles type overflow. When execution proceeds, it derives the started
frame from the layout checks. The statement and callee trees run the same
body. A [transport proof](../Rattle/Logic/Triples/Transport.lean) preserves
each operation, choice and reply until the callee checks the returned value.
The general [`Safe.body`](../Rattle/Logic/Checker/Body.lean) still accepts an
explicit relation for other positions.

[`CheckedProgram`](../Rattle/Logic/Checker/Function.lean) requires each
contract row to identify the actual MIR function, type entries, a call
entry and a proof of `Safe` at that body's first position. It computes
the holders with `holders_of_entries`. Lean derives `Bodies` from these
proofs and `CheckedProgram.adequate` combines them with initialization.
This route covers all-MIR programs. Foreign contracts can supply triples
directly through `Bodies`. Constructing contracts and their entry resources
from linked crate specifications remains separate work.

[`Sep.Adequate.adequate`](../Rattle/Logic/Sep/Adequate/Runs.lean) takes
two proofs for the chosen machine interpretation.

* `Bodies` checks target and platform agreement. Each contract row must
  prove a triple for the actual `enter program invocation` tree, including
  its prologue. Body proofs can also use the triple rules directly.
* `Initialized` excludes an undefined load at every placement. Each
  successful load must supply the entry contract, world, thread resources
  and reserves for any finite number of setbacks.

[`support`](../Rattle/Logic/Sep/Adequate/State.lean) proves the machine
resource rules for `Stored.setting`. The [run invariant][runs] associates
each thread with its remaining derivation and its callers' resources.
The proof preserves this invariant over `Machine.Step`, including waits,
wakeups, both spawn outcomes, cleanup and calls. For each finite run it
counts setbacks backwards, then replays the proof forwards. No fairness
assumption is needed. Every reachable trace is permitted, every awake
thread respects the program's operation restrictions, and every finite
outcome satisfies the contract. A fault is never permitted.

### Initial memory and ownership

The [loader proof](../Rattle/Logic/Sep/Adequate/Loading.lean) starts from
`initial_memory p z = .done mem` for one placement `z`. It recovers the
layout, alignment and encoded contents of each static, proves that the
blocks are disjoint and connects each static ID to its pointer. This
uses the final bytes from the second pass, including references to
statics declared later. The [byte proof](../Rattle/Logic/Sep/Adequate/Statics.lean)
splits ownership by address. A writable static supplies a whole share of
each byte and a read-only static supplies half.

[`Endowment.state_initial`](../Rattle/Logic/Sep/Adequate/Endowment.lean)
allocates the machine state, reserves for future threads, the retry
credit supply and the program's initial resources. These include the
ledger, static bytes, initial log, main thread resources, a setback bound,
the first requested credits and main's share. When `retires_main` is
true, the join gate starts closed and main receives a vacant stake.
Otherwise the gate starts open and main receives the running share,
which is empty when the program does not count running threads.

The client supplies `Proved` for that placement. Its ghost resources
must coexist with a fresh machine, and together with the initial
resources must establish the world and the call to main.
[`Proved.standard`](../Rattle/Logic/Sep/Adequate/Adequacy.lean) constructs
the default ownership world when the client can return the ledger and
establish that call. Lean takes `Bodies` separately. The [upstream proof][adequacy]
requires a complete pointer map. Lean checks every pointer claimed by
`RunClaims.static_pointer` and permits an unknown entry. Setting the map
to `static_from p z` gives the full correspondence.

`Proved.adequacy` proves `Keeps` from the specific loaded state.
This lets contracts name placement-dependent addresses. For all
placements with the same contracts, `started_of_proved` takes a proof for
each successful load and a separate proof that no placement produces
`.undefined`. An impossible placement starts no run. The
[`started` helper](../Rattle/Logic/Sep/Adequate/Start.lean) remains a
shortcut for programs without statics that start with a closed gate.

### Progress from the ledger

[`stored_keeps`](../Rattle/Logic/Sep/Adequate/Conclusion.lean) proves
Rattle's [whole-program conclusions][conclusion] for `Stored.setting`.
It takes `Bodies` and [`Started`](../Rattle/Logic/Sep/Adequate/Runs.lean).
The loader must justify the [first call to main][adequacy] with `calls`,
including the step down from the program's measure to the selected row.
The weaker `starts` rule allows a partial child under a total parent.
It suffices for finite safety. `Started.initialized` recovers that proof.

| Program claim | Conclusion on fair runs with finitely many setbacks |
|---|---|
| `may_deadlock = false` | `EndsFairly` rules out an infinite execution. |
| `joins_all = true` | `OthersReturn` rules out a child remaining unfinished forever after an awake main returns. |
| Both | `ThreadsReturn` rules out any thread remaining unfinished forever. |

The last two statements allow the scheduler to leave returned threads
alone, so they also cover runs that linger after main returns.
[`IsFair`](../Rattle/Logic/Semantics/Machine/Fairness.lean) concerns both
thread scheduling and visibility of writes. The proof also respects
the platform's declared exceptions for calls that may hang.

1. [Call measures](../Rattle/Logic/Sep/Adequate/Measure.lean) are
   well-founded, including the depth order and countably branching bounds.
   [Plans](../Rattle/Logic/Sep/Adequate/Plans.lean) annotate a tree derivation
   with its remaining work. A measured call spends a smaller bound.
   An unmeasured call or unrestricted loop requires a non-total caller
   and an empty obligation account.
2. [Each moment](../Rattle/Logic/Sep/Adequate/Timeline.lean) pairs a real
   state with a compatible proof state. The proof keeps wait tickets,
   enrollment receipts and news across [machine steps](../Rattle/Logic/Sep/Adequate/Advance.lean).
   Write fairness lets it [advance the visibility frontier](../Rattle/Logic/Sep/Adequate/Visibility.lean).
3. A [trap](../Rattle/Logic/Sep/Adequate/Traps.lean) is a nonempty set
   of moments closed under the permitted transitions. Within a trap,
   each [retry credit](../Rattle/Logic/Sep/Adequate/Excuses.lean) can name
   only one milestone. Once the thread has heard the relevant news,
   that credit cannot justify another retry. An [untimed wait](../Rattle/Logic/Sep/Adequate/Blocked.lean)
   must likewise account for a covering promise or show why the thread
   is allowed to block indefinitely.
4. [Induction on the obligation's level and place](../Rattle/Logic/Sep/Adequate/Scheduler.lean)
   rules out a trap in which a debt stays outstanding. A debtor can
   depend only on earlier obligations. The same argument forces progress
   for a strict main and for [departing children](../Rattle/Logic/Sep/Adequate/Retirement.lean)
   after the join gate closes.

These annotations live entirely in the proof. The generic
[`keeps`](../Rattle/Logic/Sep/Adequate/Fair.lean) theorem remains
available for other resource interpretations that supply their own
`Liveness` certificate.

### Guarantees for one call

A caller may rely on a weaker contract than the callee can meet.
[`CanSelect`](../Rattle/Logic/Sep/Adequate/Observe.lean) requires that
every admissible precondition can establish a row with the requested
property whose operations are included in the original row. The proof
tracks the caller's continuation and stack until that caller resumes.
The two [call guarantees][calls] have different scheduling assumptions.

* [`total_call_returns`](../Rattle/Logic/Sep/Adequate/Returns.lean)
  takes `AlwaysTotal`. On a fair run with finitely many setbacks, once
  the scheduler takes that call the caller eventually resumes or the
  program ends. Neither the caller nor other threads need a total row.
* [`limited_call_is_within`](../Rattle/Logic/Sep/Adequate/Limits.lean)
  takes `AlwaysWithin`. On any finite schedule, while the caller has
  yet to resume, the calling thread and its newly spawned descendants
  can perform only operations allowed by the limit. Existing siblings
  are unaffected. As in Rattle, the interval must exclude the resumed
  caller even at its first state. If the continuation already looks
  like the same call on the same stack, this claim is vacuous.

Each theorem takes `Bodies` and `Started`. The corresponding
`Proved.total_call_returns` and `Proved.limited_call_is_within` apply at a
single successful placement.

## What Lean checks

* [Safe](../tests/Checks/Safe.lean) constructs holders for a Boolean and
  mutable references in a one-element algebra. [Planting](../tests/Checks/Planting.lean)
  checks region substitution, field addresses, recursion limits, array
  loan paths, indexed access, slices, dynamic objects and pin projection.
  It also rules out a part that discards its payload when rebuilding.
* [Resources](../tests/Checks/Resources.lean) binds a non-null pointer to
  block 0 in a machine with no blocks. Lean proves `Safe` for `return true`
  and refutes it for `unreachable` and a load through that pointer.
  The [Rust comparison](rust.md#when-borrowsafe-implies-checkersafe)
  uses the same world to pass a pointer through generic identity and
  distinguish an uninitialized read from a second move.
  For [a translated Boolean dereference](rust.md#reading-through-a-reference),
  Lean proves `Safe` when the type interpretation supplies a readable
  reference. A half share of a static from Rattle's loader witnesses
  that the stronger entry contract is satisfiable. The same share
  allows a world where a [store](rust.md#stores-and-subsequent-reads)
  faults. A full share proves `Safe` for the store and subsequent load.
  The [live loan](rust.md#last-use-across-locals) and
  [nested field](rust.md#nested-field-reborrows) examples give possible
  entries where `Safe` holds and the borrow judgment fails.
* [RustEntry](../tests/Checks/RustEntry.lean) uses both paths through
  a generic conditional to derive `Safe` for the lowered dispatch loop.
  [RustStorage](../tests/Checks/RustStorage.lean) derives `Safe` for a
  borrowed local through the entire [storage scope](rust.md#fresh-stack-storage).
  The [request proofs](../Rust/Proofs/Compatibility/Storage/Stack.lean) issue and recover its
  permissions. `Tests.Resources.safe_stack` exhibits a possible entry on
  the empty heap. The two-slot proof keeps both allocations live through
  their loads and releases the inner slot first.
* [RustEdges](../tests/Checks/RustEdges.lean) proves `Safe` for a load
  and a store on different branches after a reborrow. [RustControl](../tests/Checks/RustControl.lean)
  uses a partial claim with an empty ledger for a cyclic Rust body.
  It also checks a callee's Boolean contract and a measured caller's
  return to the next dispatch block. [The two invariants](rust.md#loops-and-calls)
  separate borrow coverage from Rattle's execution proof.
* [Adequacy](../tests/Checks/Adequacy.lean) derives a concrete function
  contract from `Checker.Safe` with the stored holder rules, initializes the machine
  and proves `Rust.NoFault`, that every normal return is `true`, and fair
  termination. The same contract proves both join conclusions without
  a separate progress certificate. The example has one thread. Additional
  checks reject equal-measure recursion, a partial call from total code,
  a reversed wait dependency and two debts charged to one credit.
  Replacing the body with `unreachable` preserves initialization. A
  three-step faulting execution then refutes the body contract.
  A second program loads one writable and one read-only Boolean static.
  Its main contract receives the bytes and three retry credits. The
  call starts with a partial row that permits aborting. Lean selects
  a different row for both guarantees. Additional checks reject a
  mismatched placement and duplicate static IDs, and show that a
  spawned child inherits the limit while an existing sibling does not.

The [equation audit](rattle-verification.md#normalized-equation-comparison) covers execution semantics. The
[Logic audit](logic-audit.md) records which typing interfaces were checked,
the loan comparisons with AnTT and the remaining gaps. The correspondence
of these Lean proofs with AnTT has not been mechanically verified. The
proof-producing checker is outside this port. The [Rust comparison](rust.md#comparing-loan-judgments)
derives `Safe` for typed local transfers with [finite branches](rust.md#the-dispatch-loop)
and for straight-line [reborrows](rust.md#reborrowing-and-repeated-reads)
and [field accesses](rust.md#memory-access-through-product-fields)
under entry contracts. The examples also derive it for a
[branching loan and returned field](rust.md#branches-and-returned-references),
a potentially infinite loop and a direct call. A general source-to-machine
theorem still needs translation correctness, resource proofs for effects,
body contracts and program initialization.

[safe]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/checker/src/Invariant.antt#L58-L184
[scene]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/checker/src/Meaning.antt
[laws]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/checker/src/Meaning.antt#L787-L795
[typelaws]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/checker/src/Meaning.antt#L400-L438
[holder]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/typing/src/Holder.antt
[context]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/typing/src/Context.antt
[leads]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/triples/src/Leading.antt
[assertion]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/assertions/src/Assertion.antt
[ghost]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/assertions/src/Ghost.antt
[machine]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/triples/src/State.antt
[world]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/ownership/src/Stored/World.antt
[formula]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/ownership/src/Formula.antt
[planting]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/checker/src/Proofs/Planting.antt
[skeleton]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/typing/src/Skeleton.antt
[runs]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/sep/src/Adequate/Runs.antt
[conclusion]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/sep/src/Conclusion.antt
[adequacy]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/sep/src/Proofs/Adequacy.antt#L218-L244
[calls]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/sep/src/Conclusion.antt#L136-L205
