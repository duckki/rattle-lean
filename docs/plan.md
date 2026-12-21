<!-- Local: Verification protocol for this Lean port. -->
# Verifying the Rattle port

The reference is [Rattle at 3237c14](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/semantics).
Keep the Lean definitions handwritten and follow the [x86 translation conventions](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/x86-model/x86/antt/README.md)
in reverse. Keep test programs, evaluators and file adapters outside those definitions.

A passing `make verify` means the checks below succeeded for the pinned version.
It leaves the outstanding cases visible. Finite observations cannot establish
equivalence for every input, schedule or infinite run.

## Mandatory fidelity checks

1. Automatically compare normalized AnTT and Lean definition bodies, including
   patterns and clause order. Report differences per declaration and require
   explicit review of every translation that needs a special rule.
2. Independently validate the observation laws of `AnTT.M` against
   [the AnTT interface](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/lib/src/M.antt).
   Cover construction, corecursion, dependent branches and cache boundaries.
3. Investigate evaluation limits and preserve reproductions as regression
   tests. Distinguish resource exhaustion from a semantic result, and check
   both kernel reduction and bounded execution.

All three checks must run under `make verify`. Keep each independent of any
claim of full equivalence.

## Running the checks

Run from the project root. The Python scripts use the standard library and
require Python 3.9 or later. Set `RATTLE_ROOT` to the root of a clean upstream
Git checkout at the pinned revision. It defaults to `../rattle`.

| Command | What it runs | Additional inputs |
|---|---|---|
| `make test` | Lean build, observation laws, evaluation limits, semantic examples, decoder tests and dump round trips | None |
| `make audit` | Logic inventory, imports and axioms, selected typing interfaces, normalized execution equations and Lean elaboration | Rattle checkout |
| `make coverage` | Inventory of named test statements and their status | Rattle checkout |
| `make reference-tests` | AnTT checks of the six upstream test libraries | Rattle checkout and AnTT |
| `make differential` | Lean tests, fixed and generated semantic comparisons, loan trees, typing rule conditions, packed MIR and the frontend | Rattle checkout, AnTT and the named core module |
| `make verify` | All of the above | Same as `make differential` |
| `make compiler-check` | Separate check of files emitted by `mir` and `verdict --mir` | Rattle checkout and self-hosted compiler on x86-64 Linux |

Use the Rust AnTT executable built from the pinned checkout, either on
`PATH` or via `ANTT`. Set `RATTLE_CORE` to an AnTT module exporting
`abbrev pub value : Named` for the same revision's `rattle/library/core`.
The [stage 0 naming step](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/reference/stage0/stage0.sh)
produces `src/Crate_core.antt` in its work directory. The local build used
here calls this module `Named_core.antt`. The scripts check the Git revision
and working tree. The executable and precomputed core are supplied separately.

```sh
make verify ANTT=/path/to/antt RATTLE_CORE=/path/to/Named_core.antt
```

For persistent local settings, use the ignored `build/verify.mk` with
`export ANTT ?= /path/to/antt` and `export RATTLE_CORE ?= /path/to/Named_core.antt`.
Generated drivers, logs, and TSV reports go in `build/verify/`.

## 1. Structural correspondence

[The audit](../tools/verify/audit.py) inventories the pinned source in both
directions against [the Lean modules](../Rattle/Logic/Semantics). It checks
the seven library indexes, source attributions, declaration names and kinds,
and the count of outer equations. It resolves names through `import Rattle`
and queries Lean's environment for constructor and field order.

| Source inventory | Count |
|---|---:|
| Non-proof modules, including indexes | 54 |
| Declarations | 684 |
| AnTT equations | 1,289 |
| Constructors | 345 |
| Record fields | 177 |

See `definitions.tsv` for the mapping and `api.log` for elaborated Lean types.
Of the 684 declarations, 679 have a Lean name. The audit checks the five
remaining equations by reduction in Lean. They cover two reversed
comparisons, body sequencing, option bind and memory result sequencing.

### Normalized equation comparison

[The comparator](../tools/verify/bodies.py) reads both source trees on each
run. It compares the ordered patterns and right-hand sides of the 578
definitions and abbreviations. The other 106 declarations are data types
and records covered by the structural checks. Inspect `bodies.tsv` for both
sides of every equation. The report uses the module, source name and
one-based clause number.

| Result | Equations | Check |
|---|---:|---|
| Matched | 1,273 | Equal after source normalization |
| Notation | 5 | Expected AnTT equation and corresponding Lean reduction |
| Reviewed | 11 | Both normalized equations match a [reviewed pair](../tools/verify/translations.tsv) |

Normalization accounts for section arguments, unused binders, tuple
projections, list lookup, record syntax, eliminators, notation and native
operations. For `Machine.atomic_answer`, all five Lean non-store branches
must return the original bytes before they can match the AnTT wildcard.
Three reviewed equations use Lean decidable equality. Eight express machine
or fairness conditions using Lean propositions. New, changed or stale
exceptions fail the check. Review the source and translation together before
editing a pair. [Regression tests](../tools/verify/test_bodies.py) exercise
changed projections, patterns, recursive arguments, grouping and clause order.

The [review record](../tools/verify/reviewed.tsv) fingerprints the Lean
semantics, the root module and the two AnTT support modules. It detects
changes to previously reviewed text, including formatting. The comparator
is specific to the pinned syntax. It normalizes namespace qualifiers and
does not resolve overloaded names or establish type or semantic equivalence.
Keep the independent text check and source review in place.

For each change, review the changed definitions side by side with the source.
Check parameter order, types, implicit and section arguments, pattern and
branch order, recursive calls, tuple projections, list operations, and result
expressions. Check logical claims in `Prop` separately from step and run
witnesses in `Type`. Review native primitives and `AnTT.M` against their source
interfaces. Inspect the candidate `build/verify/reviewed.tsv` diff and update
only the reviewed entries. For an upstream update, also review the source
diff, adjust the pin and inventory, and rerun every check.

### File provenance

`make audit` writes `build/verify/provenance.tsv`. Look up a path in the
first column to find its reference files and revision or its local role.
The [header audit](../tools/verify/provenance.py) resolves abbreviated
paths such as `typing/src/Rules/Control.antt` under `rattle/logic/` and
expands brace lists. Every Lean file under `Rattle/Logic` must cite a
source file in the pinned checkout. A citation identifies the comparison
target. It can also refer to a proof adapted for Lean.

The two vendored MIR syntax files carry their lean-miri revision and
repository paths. The audit checks the headers against the pin. For formats
that cannot carry a comment, including JSON and binary MIR fixtures, the
audit keeps the origin in a separate table in the script. It compares
Rattle's license and notice byte for byte. The inventory checks every
tracked path when run in a Git checkout.

### Logic beyond execution

The [Logic audit](logic-audit.md) reports the scope of the typing and
safety port. `logic.tsv` counts the files in `logic-files.tsv` by library.
`logic-api.tsv` lists the names and member lists checked in selected
interfaces and marks the declarations without a standalone check.
`logic-rules.tsv` inventories the public declarations under `typing/src/Rules`
and pairs [mapped rules](logic-audit.md#typing-rules) with their Lean source
locations, declaration kinds, and representation differences. The generated
`api.log` shows the full Lean types for manual comparison.
The audit checks the imports and axiom dependencies of each Lean Logic
module. Equation normalization remains specific to execution semantics.

## 2. Differential execution

[The paired drivers](../tests/reference) evaluate fixed and generated inputs
in AnTT and Lean. The comparison preserves values, constructor names, field order,
argument grouping and list tails while accounting for namespaces and the
two printers' syntax. Inspect `output.txt` and `lean.txt` in each check's
directory on a mismatch. Keep each counterexample as a regression test.

`CheckLoans` compares observations on twelve loan trees against
`RattleTyping.Loans`, including shallow and deep access, field and referent
projections, guard preservation, settlement and loan expiry. It also checks
live keys and the order of atoms in a spare token.
`CheckRules` compares decisions about beginning and ending lifetimes,
guard limits and reorderings, the resulting lists of live and ended atoms,
and the variant numbers left to a default switch arm.

| Layer | Fixed observations in `CheckSemantics` | Generated observations in `CheckGenerated` |
|---|---|---|
| Integer arithmetic | Signed division, remainder and floor division | 270 inputs across signed and unsigned 8–128-bit types, strict, wrapping and saturating operations, shifts and rotations |
| IEEE | Binary32 addition, zeros, subnormals, infinities and NaN bits | 136 inputs covering binary32 and binary64 arithmetic, fused multiply-add, five rounding modes and narrowing to binary32 |
| Language | Struct layout on three targets | 252 inputs covering integer encoding, generic arguments, witness terms, layouts and enum tags on three targets |
| Trees | Distinct answers to a request and both branches of a corecursive `M` | No direct probes |
| Denotation | Coroutine label lookup, call requests and their continuations | No direct probes |
| Memory | Stored value and mapped pages around a hole | 163 inputs covering overlapping accesses, allocation, free and reuse, remapping, exposed addresses and split pointer provenance |
| Machine | Calls, faults, vectors, generics, provenance, competing schedules, rejected choices, atomic outcomes, deadlocks and a refusal trace | 129 inputs covering schedules, read hints, intermediate states and atomic operations |

### Replaying generated inputs

[The generator](../tools/verify/generated.py) enumerates 950 distinct input
expressions in a fixed order. Each expression goes to both
[AnTT](../tests/reference/Generated.antt) and [Lean](../tests/reference/Generated.lean).
AnTT supplies the expected result. One input can produce a list of results,
such as the 15 combinations of arithmetic operation and overflow mode.
The generator constructs floating-point bit patterns with integer arithmetic.
It tests large array counts through instantiation alone and uses small counts
for layouts, including `Ring<T, N>`.

Inspect `build/verify/CheckGenerated/cases.tsv` for the group, input and
both results. To rerun a subset, pass a substring of the input column.
The command replaces the generated report with the selected rows.

```sh
lake test
ANTT=/path/to/antt python3 tools/verify/generated.py 'integer_ops i8 (negsuc 127) (negsuc 0)'
```

Omit the substring to rerun all 950 inputs. This check needs the pinned
checkout and AnTT. The named core module is only needed for the frontend.

### Execution observations and limits

The denotation drivers inspect a call to function 7 and resume the caller
with five different replies. They compare the callee, arguments, expected
result type and the next return or fault. The caller adds one to the reply.
Values 0, 41 and 254 yield 1, 42 and 255. Overflow and a reply of type
`unit` both fault.

Whole-program comparisons use the upstream test placement, target, 2,000 units
of fuel, and matching schedules and hints. The toy Linux platform exists only
in tests. Vector comparisons include masked scatter and gather, a race
that depends on the active lanes and a generic 128-bit operation on three
targets. The drivers also compare polymorphic recursion and copying a
pointer through pointer and integer types.

For store buffering, the drivers compare the complete lists of outcomes
that the [litmus tests](../tests/Logic/Semantics/Machine/Litmus.lean)
enumerate for acquire/release and sequentially consistent operations.
They also compare a futex handshake, a wait with and without a timeout,
and a child that can wake its parent. The
[deadlock driver](../tests/Logic/Semantics/Machine/Deadlock.lean)
stops a thread's turn when it sleeps and checks each thread for blocking
or completion after the prescribed turns.

The generated machine inputs include 40 schedules with thread IDs and
hints, 12 litmus programs and 77 snapshots. The schedules include all six
interleavings of two reads and two writes, each with four pairs of read
hints. The litmus programs include swap and compare-exchange. Snapshots
use the deadlock driver's thread IDs and step budgets with hint zero.
They compare thread counts, access locations and flags, both threads'
views and the fence view at recorded accesses, sleepers, traces and any
terminal outcome. The observations cover selected prefixes of message
passing and futex programs and omit the full memory and continuations.

A fault is an outcome. Both whole-program runners can give `none` for
exhausted fuel or an impossible choice. The memory probes distinguish
`undefined` from `impossible` directly. Remaining work includes separating
the causes of `none` in whole-program runs, longer tree prefixes, choices,
faults and divergence, memory effects within functions and platform exchanges.

### Independent validation of `AnTT.M`

[Lean checks](../tests/Checks/M.lean) prove `out_hold`, `hold_out`,
`out_corec`, `corec_hold`, uniqueness and a bisimulation principle for the
operations used by this port. The proofs quantify over arbitrary shapes
and dependent child positions in the Lean implementation. They also show
that any two cache depths give equal trees for the same seed and transition.
These proofs live in the test suite and assume no AnTT theorems.

The [AnTT driver](../tests/reference/Observations.antt) and
[Lean driver](../tests/reference/Observations.lean) independently observe
the root, both children and all four grandchildren of a branching tree after
`hold` and `out`. This comparison checks the two implementations on a concrete
example. The proofs establish the laws for Lean's representation.

## 3. Upstream test coverage

[The inventory](../tools/verify/coverage.py) covers all 44 non-index test
modules. It counts 445 top-level statements and five inside parameterized
sections. Public helpers, data declarations and abbreviations are supporting
code. The report counts named statements, so one row may cover many inputs.

| Status in `coverage.tsv` | Count | Meaning |
|---|---:|---|
| `case` | 430 | Lean checks the stated observation with `#guard` |
| `kernel` | 8 | Lean proves two size equations, four tree equalities, a loop law and a system call equation |
| `sample` | 2 | Finite instances of a more general claim |
| `proof` | 10 | Upstream proofs about the driver, fairness, termination or alignment, checked only by AnTT |
| `pending` | 0 | Unclassified statements fail `make coverage` |

All 34 named [denotation statements](../tests/Logic/Semantics/Denotation)
have Lean counterparts. The [tree tests](../tests/Logic/Semantics/Denotation/Trees.lean)
use `hold_out` to prove equality of entire trees for returns and faults,
which have no children. The [loop test](../tests/Logic/Semantics/Denotation/Clauses.lean)
checks `after_iteration` for arbitrary locals.

The [machine tests](../tests/Logic/Semantics/Machine) cover 246 executable
statements and one [kernel equality](../tests/Logic/Semantics/Machine/Lists.lean)
for calls without a header or buffer list. For `Ends` and `Scheduled`, the
[test helpers](../tests/Logic/Semantics/Machine/Build.lean) run the supplied
example and compare its outcome and full event trace. Lean observes
computation trees directly. AnTT also checks the proofs that its scripts
witness possible runs. In [Parts](../tests/Logic/Semantics/Machine/Parts.lean),
Lean checks the concrete deadlock schedule. The proof that a schedule
witnesses an ending (`in_turns`) and the nontermination argument
(`so_it_need_not_terminate`) remain upstream.

The two sampled statements are `a_small_constant_needs_no_target` and
`an_operation_has_a_child_for_each_answer`. Keep their general claims
distinct from the tested instances.

### Evaluation limits

[Array and vector shapes](../Rattle/Logic/Semantics/Language/Layout/Shapes.lean)
contain a list of fields. The Lean evaluator constructs one field per
element before [the size check](../Rattle/Logic/Semantics/Language/Layout.lean)
can reject an oversized layout. The original eager evaluation of the
[x86-64 size boundary](../tests/Logic/Semantics/Language/Enums.lean) exhausted
the interpreter stack in `elements`. Kernel reduction can project the size
without building that list. An exhausted evaluator gives no semantic result.

[The regression checks](../tests/Checks/Evaluation.lean) prove the field
count for arbitrary lengths. They use kernel reduction at the 32-bit and
64-bit size limits, including oversized vectors and multibyte elements.
The interpreter and compiled test executable check every field offset,
size and aggregate alignment in bounded examples through 8,192 elements.
They also follow an alternating path eight steps beyond the 65,536-node
cache and exercise smaller caches, including depth zero.

The largest passing input gives no guarantee about available memory or
stack space. Keep huge layouts in kernel checks. Eager execution of those
layouts remains impractical. For a new limit, record the failing evaluator and operation,
check the expected result independently and add a bounded executable case.

For new upstream examples, use [tests/Logic/Semantics](../tests/Logic/Semantics), mirroring
the upstream library and module. Import each file in [Tests.lean](../tests/Tests.lean).
Put `-- case upstream_name` directly above the corresponding `#guard`.
Use `-- sample` for a finite observation or `-- kernel` above a proved
`example`. Keep proof-only declarations explicit in `PROOF`. Coverage
checks every module for missing and duplicate markers. Run `make test`
to execute the tests.

## 4. MIR pipeline

### Packed values

[The grammar check](../tools/verify/grammar.py) compares Lean reader
acceptance with AnTT's shape predicates on 646 inputs. For each of the
225 alternatives and 10 records it includes a valid example and a truncated
one. Additional inputs exercise distinct arguments of the same type,
nonempty lists, nested bodies, options, padding, counts, repeat encodings,
unknown tags and integer widths.

For all 381 accepted inputs, the [AnTT probe](../tests/reference/Grammar.antt)
runs the upstream parser and converts its result to semantic syntax. The
[Lean probe](../tests/reference/Grammar.lean) decodes the same bytes. For
projections and entries, the probes apply the result to a common place or
function. The comparison preserves constructors, field order, argument
grouping and values. It accounts for the printers' notation and the four
declaration wrapper names. The [regression tests](../tools/verify/test_differential.py)
include valid shapes with deliberately wrong constructors and swapped fields.

The checkout omits the generated `Rattle.mir.types` module. The
[test harness](../tools/verify/mir_types.py) reconstructs its data and record
declarations from the AnTT grammar and type aliases, and checks tag and
field order against the compiler's `.rt` sources. AnTT checks and runs the
unmodified `Grammar`, `Meaning`, `Bodies`, `Constants` and `Items` modules
and the upstream `declared_as` definition. See `build/verify/CheckShapes/`
and `build/verify/CheckValues/` for inputs and outputs.

### Files and frontend

[The frontend probe](../tests/reference/Frontend.antt) runs parsing, naming
and translation in the AnTT frontend, omitting the backend. It compares
the full function and repeated-array static against hand-encoded MIR
decoded in Lean, then compares the outcome and trace. Lean also checks
the ordinary file adapter and compiles the dumped source. Checksums and
outer framing are covered by [file regressions](../tests/Tests.lean).

**Pending first compiler run.** The checked-in fixtures are synthetic.
On x86-64 Linux, use a self-hosted compiler built from the pinned checkout.
The [compiler check](../tools/verify/compiler.py) defaults to
`$RATTLE_ROOT/rattle/build/rattle`. Override the path when needed.

```sh
make compiler-check RATTLE_COMPILER=/path/to/rattle
```

The [two-crate example](../tests/reference/compiler) follows upstream's
`tests/prover/files/damaged.sh`. The application calls `lib::status`.
Both contracts specify a return value of 7. The check compiles both crates
with `mir`, checks `rattle interpret` for `returned 7` and empty stdout,
and links `app.rtm` with `lib.rtm` in Lean. It also runs `verdict --mir` on
the library and application theorems. Lean must return `u8 7` with an empty
event trace for both `app::main` and the whole program's `@main`, before
and after compiling each dump.

Each run gets a fresh `build/verify/compiler-*/` directory with the source
revision, input files, library hashes, exact compiler commands and any
outputs produced. After `interpret`, it records the compiler ID from the
crate header separately from the source revision. The executable is supplied
separately. Run
`python3 tools/verify/compiler.py --prepare` to inspect the inputs and
commands without a compiler. Preparation alone supplies no evidence about
compiler-emitted files.

Use the following command for a supplied file. It links dependencies, runs
the entry, compiles the dumped Lean module, and checks both structural
equality and the second execution against the first. Compare the printed
result with the independently recorded expectation.

```sh
lake exe rattleTests demo::main 64 tests/fixtures/missing.rtm tests/fixtures/lib.rtm
lake exe rattleTests @main 64 tests/fixtures/whole.mir
```

## 5. Repeatable checks

Keep `lake build` and `lake test` independent of the reference toolchain.
A missing reference input or different source revision fails the checks
that depend on it. Run the same targets in CI once the pinned toolchain
and fixtures are available there. Preserve the reports on failures.

## 6. Optional stronger guarantees

Further proofs could establish correspondence of native primitives and
simulations of steps in both directions. Infinite behaviors require
reasoning beyond bounded observation.
Upstream proof libraries remain outside the port.
