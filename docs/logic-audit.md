<!-- Local: Audit of Rattle Logic against the upstream revision linked below. -->
# How much of Rattle's logic is in Lean?

At [Rattle revision 3237c14][logic], **the execution definitions are covered,
the typing library is partial, and the full logic has not been ported**.
The Lean development follows the path from a safety judgment at a MIR
position to a machine guarantee under explicit hypotheses. It does not
yet provide all the rules for deriving that judgment from a typed body.

## Execution

All 54 non-proof modules of [`logic/semantics`][semantics] have Lean
counterparts, across integers, IEEE arithmetic, language, trees, memory,
denotation and machine. The [equation audit](rattle-verification.md#normalized-equation-comparison) accounts for 684
public declarations, 345 constructors, 177 fields and 1,289 equations.
Of those equations, 1,273 match after normalization, five use Lean notation
checked by reduction, and eleven require individually reviewed translations.
The 41 source files named `Proofs.antt` or under `Proofs/` are outside this
comparison, including proof index modules.

The [test inventory](rattle-verification.md#upstream-test-coverage) covers 450 named semantics statements.
Of these, 430 have executable cases, eight have kernel checks, two are
sampled and ten are proof-only. Live comparisons include 950 generated
inputs. These checks found no execution discrepancy. They cannot establish
equivalence for every program or infinite run. In particular, Lean's
[`AnTT.M`](../Rattle/AnTT/M.lean) implements coinductive trees using finite
observations and a cache. Its observation laws are checked separately.

## Safety and typing

The following comparisons concern the [safety judgment](rattle-safe.md).
The review compared definitions and assumptions by hand. Lean checks the
local proofs. No theorem translates arbitrary AnTT derivations to Lean.

| Upstream definition | Lean counterpart and limits |
|---|---|
| [`checker/src/Invariant`][invariant] | [`Safe`](../Rattle/Logic/Checker/Invariant.lean) quantifies over every world satisfying `Holds` and `Always`, then requires a derivation with empty operands. Lookups use functions and goals use `Prop`. The subsequent `IsSound` obligation for checker steps and the proof-producing checker are outside the port. |
| [`typing/src/Context`][context] | [`Derivation`](../Rattle/Logic/Typing/Context.lean) quantifies over every list of ended atoms. Its seven hypotheses keep the upstream order of tools, variables, operands, facts, thread, others and reserves. Reserve accounting counts each key once per guard. |
| [`typing/src/Holder`][holder] | [`Holder`](../Rattle/Logic/Typing/Holder.lean) retains the four stances and nine laws. Formulas here are interpreted as assertions. `Bare` packages a cell, its form and the holder proof. [Planting](../Rattle/Logic/Checker/Planting.lean) derives holders for all depths from [interpreted type entries](rattle-safe.md#what-the-type-interpretation-must-prove). |
| [`typing/src/Loans`][loans] | [Loans](../Rattle/Logic/Typing/Loans.lean) and [Fits](../Rattle/Logic/Typing/Fits.lean) expose all 59 public names. [Lean proofs](../Rattle/Logic/Typing/Proofs/Loans.lean) connect searches, referent integrity and settlement to their predicates for every loan tree. `live_keys_iff` justifies the use of list membership in `IsSpare`. |
| [`triples/src`][triples] | [`Triple`](../Rattle/Logic/Triples/Triple.lean) specializes `Leads` to execution trees, whose jump type is empty. A fault demands an impossible assertion. The Lean logic bundles target and machine parameters. |
| [`sep/src/Adequate`][adequate] | [`Proved.adequacy`](../Rattle/Logic/Sep/Adequate/Adequacy.lean) proves a machine guarantee given successful initial memory placement, starting resources and [`Bodies`](../Rattle/Logic/Sep/Adequate/Pool.lean) for the program. This leaves the obligations for the actual contracts and bodies to the client. |

Two distinctions matter when using these results.

* [`safe_iff`](../Rattle/Logic/Checker/Proofs.lean) expands `Safe` to a triple
  under the frame, locals and focus premises. A state with no realizing
  world can satisfy `Safe` vacuously. [`Safe.body`](../Rattle/Logic/Checker/Body.lean)
  requires a realized world, entry and return entailments and a relation
  preserving the transition from statement code to the function tree.
  At the outermost body position, [`Safe.call`](../Rattle/Logic/Checker/Function.lean)
  proves this relation and handles the prologue. `CheckedProgram.bodies`
  combines the resulting triples for every contracted MIR invocation.
  Upstream's [`IsVerified`][verified] interface for linking crate specifications
  remains outside the port.
* `loans_fit L K` can succeed even if a target node introduces a guard.
  The [regression example](../tests/Checks/Safe.lean) refutes `Fits` in that
  case. Following [upstream's proof][loanproofs], `fits_computed` requires
  both `loans_fit L K = true` and `with_exact L K = K` to derive `Fits E L E K`.
  It proves the sufficient direction for a common atom environment.

## Inventory and remaining work

The pinned tree has 24 libraries, 1,314 AnTT source files including proofs
and indexes, and 707 AnTT test files. Lean has 181 files in `Rattle/Logic`.
These are file counts. The Lean organization combines definitions from
multiple libraries, so dividing the counts would give a misleading measure
of coverage.

| Upstream library | AnTT source | AnTT tests | Lean files under the corresponding directory |
|---|---:|---:|---:|
| assertions | 8 | 0 | 4 |
| checker | 206 | 17 | 10 |
| ownership | 44 | 0 | 8 |
| semantics | 95 | 50 | 54 |
| sep | 190 | 0 | 45 |
| triples | 24 | 0 | 12 |
| typing | 95 | 6 | 48 |

The other 17 libraries have no dedicated Lean directory.

* Parts of `specs`, `types` and `guarantees` appear elsewhere, including
  [stored ownership](../Rattle/Logic/Ownership/Stored/World.lean),
  [loan recovery](../Rattle/Logic/Typing/Holders/Stored/Recovery.lean)
  and [trace filtering](../Rattle/Logic/Triples/Rule.lean).
* `contracts`, `descriptions`, `generated`, `glue` and `statements` include
  the infrastructure for specifications, generated proofs and linking.
* `assembly`, `coroutines`, `floats`, `foreign`, `futures`, `linux`,
  `reordering`, `routines` and `swapping` provide specialized reasoning.
  MIR can already execute features such as coroutine operations and
  floating-point arithmetic independently of those proof libraries.

## Typing rules

The Rust comparison needs [`Safe`](rattle-safe.md) and the ownership
interpretation for the programs under study. The [typing rules](../Rattle/Logic/Typing/Rules.lean)
are reusable ways to prove that judgment. We port them as individual
proofs need them. The declaration counts below measure library coverage.

[`Derivation`](../Rattle/Logic/Typing/Context.lean) requires a proof of
[statement execution](../Rattle/Logic/Sep/Statements/Control.lean) for
every list of ended atoms. A proof can establish the corresponding triple
directly via [`safe_iff`](../Rattle/Logic/Checker/Proofs.lean). For example,
[`transfer_safety`](../Rust/Proofs/Compatibility/Transfers/Safety.lean) uses this route to prove
`Safe` for straight-line local transfers. Adding a derived rule leaves
both the judgment and MIR execution unchanged.

The first example from [`ByRules.antt`][byrules] is a function that returns
`3u8` when its Boolean argument is true and panics otherwise.
[The Lean proof](../tests/Checks/ByRules.lean) covers both inputs.
`run_check` starts with the caller's token and thread resources in the
stored model. It defines a local, begins and ends a lifetime, copies the
argument through a cursor and applies the branch, return and abort rules.
The read route preserves the original value. A separate path in
`via_local` proves that moving the operand leaves the local marked as moved
out. The lifetime and cursor steps manipulate proof resources only.

The conclusion is `Executes` at the body position. The caller supplies a
frame with the byte result type, an interpreted result contract, equality
of the carried and returned thread resources and permission to abort on
false input. Upstream derives these premises from a function specification
via `by_entry`. The general `GoalOf` proof and the two remaining examples,
`settle` and `main`, still require entry and invocation rules.

### Review of the [upstream rules][rules]

Four source files have a Lean counterpart for every public declaration.
The counts include helpers and predicates. The qualifications in the last
column matter when applying a rule.

| File | Public declarations mapped | Representation in Lean |
|---|---:|---|
| [Calls](../Rattle/Logic/Typing/Rules/Calls.lean) | 6 of 6 | Operand types and result contracts are interpreted assertions. This file covers argument packing and return. Invocation lives elsewhere. |
| [Control](../Rattle/Logic/Typing/Rules/Control.lean) | 21 of 21 | The rules consume explicit ownership laws. Lean proves the join and iteration rules by transporting proofs through execution trees. |
| [Lifetimes](../Rattle/Logic/Typing/Rules/Lifetimes.lean) | 6 of 6 | Splitting, combining, creating and ending atoms use explicit token laws. [Tokens](../Rattle/Logic/Typing/Proofs/Tokens.lean) supplies them for the stored model. |
| [Operators/Chars](../Rattle/Logic/Typing/Rules/Operators/Chars.lean) | 3 of 3 | Character ownership requires the scalar model and a valid Unicode scalar value. The byte bound follows from the MIR encoding. |

For example, `by_weakening_to` checks the exact marks as well as the loan
fit before it removes or reorders variables. A [join or loop](../Rattle/Logic/Sep/Statements/Cuts.lean)
rechecks the local values and types at every entry. The loop proof permits
a decreasing measure, a partial claim with no outstanding thread obligations,
or a mixture of these in `loop_with_progress`. The [examples](../tests/Checks/ByRules.lean)
include two branches that meet, a loop that exits, and a loop that repeats
without decreasing.

The [symbolic assignment test](../Rattle/Logic/Sep/Statements/Symbolic.lean)
follows the pinned `Symbolic.antt` even for `read_constant`. Its destination
falls through to `false`, although the instruction can write a local. The
paired probes check this behavior. A proof still has to supply `Knows` for
the actual locals at the cut. Keeping a stale value can prevent a derivation.

### Partial files and dependencies

| Part of [upstream Rules][rules] | What the Lean port covers | Remaining differences |
|---|---|---|
| [Variables](../Rattle/Logic/Typing/Rules/Variables.lean) and [Stated](../Rattle/Logic/Typing/Rules/Stated.lean) | Operands, observations, unreachable code, constants, coercion, local definition, assignment and known flags | Scalar ownership records a model equality. [Symbolic reads](../Rattle/Logic/Sep/Statements/Symbolic.lean) check copies and scalar literals. Assignment takes a [computation proof](../Rattle/Logic/Sep/Statements/Steps.lean), supplied for operands. General symbolic evaluation and stack storage rules remain open. |
| [Places](../Rattle/Logic/Typing/Rules/Places.lean) and [Accesses](../Rattle/Logic/Typing/Rules/Accesses.lean) | [Cursor](../Rattle/Logic/Typing/Cursor.lean) entry and exit for owned variables, whole and empty cells, moves and copies | `at_stated` weakens loans on entry. `in_fields` selects a known variant, and `this_field` and `later_fields` traverse pairs. `way_back_through` supports different scopes and tokens given proofs of widening and reconstruction. Mutable referents and loads and stores through memory still need rules. |
| [Lifetimes](../Rattle/Logic/Typing/Rules/Lifetimes.lean) and [Lending/Guards](../Rattle/Logic/Typing/Rules/Lending/Guards.lean) | Begin and end, loan changes along every path, guard checks and reordering with multiplicities. [Stored proofs](../Rattle/Logic/Typing/Proofs/Tokens.lean) supply the token operations. | Issuing and removing guards behind mutable references and general lending remain open. |
| [Control](../Rattle/Logic/Typing/Rules/Control.lean) and [Switches](../Rattle/Logic/Typing/Rules/Switches.lean) | Boolean branches, flag tests and switches on a local `u32` tag, including default arms | Variant field counts replace type names. The tag and validity fact are inputs. Reading a discriminant from memory remains open. |
| [Calls](../Rattle/Logic/Typing/Rules/Calls.lean) and [Goals](../Rattle/Logic/Typing/Rules/Goals.lean) | Argument packing, ordinary by-value returns, postconditions and user aborts | Proofs take interpreted contract premises directly. Callee selection, recursion and general contracts remain open. |

The [Rust examples](rust.md) still build selected derivations directly.
The remaining files include other operators, trait objects, casts, lanes
and pinning. A rule with an interpreted type can lose distinctions between
names that have the same interpretation. For instance, `Scalar` records a
model equality and the instruction proof separately checks the MIR type.
These interfaces do not establish equivalence of the two type systems.

## Reproduce the audit

Follow the [verification setup](rattle-verification.md#running-the-checks). `make audit`
writes `logic.tsv` and `logic-files.tsv` in `build/verify/` for the entire
inventory. It also checks that importing `Rattle` loads every Lean Logic
module and rejects dependencies on axioms beyond `propext`, `Classical.choice`
and `Quot.sound`. This check leaves explicit theorem hypotheses intact.

The [interface audit](../tools/verify/logic.py) lists 464 public declarations
from 27 selected upstream files in `logic-api.tsv`. It checks 362 Lean names
and 53 ordered field or constructor lists. The other 102 declarations include
inlined and missing definitions. It covers all public names for
`ownership/src/{Model,Ends,Lifetime,Tokens}`, `typing/src/Context/{Pieces,Reserves}`,
`typing/src/Holders/{Elements,Local,Pair,Part}` and
`types/src/Stored/{World,Loans,Inclusion}`. The [loan](../Rattle/Logic/Typing/Holders/Stored/Loans.lean)
and [inclusion](../Rattle/Logic/Typing/Holders/Stored/Inclusion.lean)
interfaces have Lean counterparts for all 33 and 16 public declarations,
respectively. The table records representation differences. For instance,
closing an interpreted loan returns a receipt carrying the registered
formula and its interpretation. The [allocation rules](../Rattle/Logic/Typing/Holders/Stored/Names.lean)
take an element assertion and the allocation law of the client's algebra.
The name checks do not certify equality of theorem statements.

For `typing/src/Holders/Objects` the audit checks the object cell and form,
the holder proof and the entry and exit rules. The implementation names
and table resources come from the type interpretation. For
`typing/src/Holders/Pinned` the audit covers the pin field form and holder,
the dropped state, its introduction and storage recovery, the placement
condition and the pinned part. [Storage](../Rattle/Logic/Typing/Holders/Storage.lean)
derives the part laws from interpreted storage, including stored and pinned
variants, stored words and arrays. The audit also covers the four fields
of [`Borrows`](../Rattle/Logic/Typing/Holders/Borrow.lean), the reference
guard and its extension, parked contents and open-reference resources.
The [stored reference proof](../Rattle/Logic/Typing/Holders/Stored/Parking.lean)
derives the access rules, including opening, parking, reopening and
rejoining. [Planting](../Rattle/Logic/Checker/Planting.lean) can use those
rules with a formula for the actual child payload. The [remaining
assumptions](rattle-safe.md#remaining-differences-from-rattle) concern
that encoding, the type interpretation and its sharing and storage laws.

Separately, `logic-rules.tsv` lists every public declaration in the 38 files
under `typing/src/Rules`. **99 of 501** are mapped across 11 files. The
other 402 are marked `unmapped`. The report gives both line numbers, the
Lean declaration kind and representation notes for each mapped rule. The
audit checks the source attribution, definition or theorem kind, Lean name
and ordered members of records and inductives. It rejects a missing name
in any of the four files listed above. These checks cannot detect every
change to a premise or prove that two definitions mean the same thing.

`make verify` also runs the [AnTT](../tests/reference/Loans.antt) and
[Lean](../tests/reference/Loans.lean) loan probes, comparing 122 Boolean
observations and five lists across projections, moves, guards, duplicate
keys, loan expiry, joins and spare tokens. The [AnTT](../tests/reference/Rules.antt)
and [Lean](../tests/reference/Rules.lean) rules probes compare another
18 Booleans and nine lists for lifetime, guard and switch decisions,
nested assignments, model projections and token accounting.

[logic]: https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic
[semantics]: https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/semantics
[invariant]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/checker/src/Invariant.antt
[context]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/typing/src/Context.antt
[holder]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/typing/src/Holder.antt
[loans]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/typing/src/Loans.antt
[loanproofs]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/typing/src/Proofs/Loans.antt
[triples]: https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/triples/src
[adequate]: https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/sep/src/Adequate
[verified]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/guarantees/src/Verified.antt
[rules]: https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/typing/src/Rules
[byrules]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/typing/tests/src/ByRules.antt
