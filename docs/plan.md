# Verifying the Rattle port

The reference is [Rattle at 3237c14](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/semantics).
Keep the Lean definitions handwritten and follow the [x86 translation conventions](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/x86-model/x86/antt/README.md)
in reverse. Keep test programs, evaluators and file adapters outside those definitions.

A passing `make verify` means the checks below succeeded for the pinned version.
It leaves the outstanding cases visible. Finite observations cannot establish
equivalence for every input, schedule or infinite run.

## Running the checks

Run from the project root. The Python scripts use the standard library and
require Python 3.9 or later. Set `RATTLE_ROOT` to the root of a clean upstream
Git checkout at the pinned revision. It defaults to `../rattle`.

| Command | What it runs | Additional inputs |
|---|---|---|
| `make test` | Lean build, semantic examples, decoder tests and dump round trips | None |
| `make audit` | Structural checks and Lean elaboration | Rattle checkout |
| `make coverage` | Inventory of named test statements and their status | Rattle checkout |
| `make reference-tests` | AnTT checks of the six upstream test libraries | Rattle checkout and AnTT |
| `make differential` | Lean tests and live comparisons of semantics, packed MIR and the frontend | Rattle checkout, AnTT and the named core module |
| `make verify` | All of the above | Same as `make differential` |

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
Of the 684 declarations, 679 have a Lean name. The audit elaborates uses of
the other five, covering two reversed comparisons, body sequencing,
option bind and memory result sequencing. The five non-store alternatives
of `Machine.atomic_answer` share a wildcard in AnTT and are explicit in Lean.

The [review record](../tools/verify/reviewed.tsv) fingerprints the Lean
semantics, the root module and the two AnTT support modules. It detects
changes to previously reviewed text, including formatting. The audit does
not mechanically compare the meaning of function bodies or types.

For each change, review the changed definitions side by side with the source.
Check parameter order, types, implicit and section arguments, pattern and
branch order, recursive calls, tuple projections, list operations, and result
expressions. Check logical claims in `Prop` separately from step and run
witnesses in `Type`. Review native primitives and `AnTT.M` against their source
interfaces. Inspect the candidate `build/verify/reviewed.tsv` diff and update
only the reviewed entries. For an upstream update, also review the source
diff, adjust the pin and inventory, and rerun every check.

## 2. Differential execution

[The paired drivers](../tests/reference) evaluate fixed inputs in AnTT and
Lean. The comparison preserves values, constructor names, field order,
argument grouping and list tails while accounting for namespaces and the
two printers' syntax. Inspect `output.txt` and `lean.txt` in each check's
directory on a mismatch. Keep each counterexample as a regression test.

| Layer | Live observations in `CheckSemantics` | Next comparisons |
|---|---|---|
| Integers | Signed division, remainder and floor division | Generated sign and width boundaries |
| IEEE | Binary32 addition, zeros, subnormals, infinities and NaN bits | Other operations, binary64 and rounding modes |
| Language | Struct layout on three targets | Type instantiation, encodings and operator results |
| Trees | Distinct answers to a request | Longer prefixes, choices, faults and divergence |
| Denotation | Coroutine label lookup inside a block | Intermediate effects and continuations |
| Memory | Stored value and mapped pages around a hole | Provenance, aliasing and impossible choices |
| Machine | Calls, faults, competing schedules, rejected choices and a refusal trace | Per-step state, more schedules and platform exchanges |

Machine comparisons use the upstream test placement, target, 2,000 units
of fuel, and matching schedules and hints. The toy Linux platform exists only
in tests. A fault is an outcome. Both runners can give `none` for exhausted
fuel or an impossible choice. Separating those causes requires more detailed
observations. Add deterministic generated cases with reproducible seeds.

## 3. Upstream test coverage

[The inventory](../tools/verify/coverage.py) covers all 44 non-index test
modules. It counts 445 top-level statements and five inside parameterized
sections. Public helpers, data declarations and abbreviations are supporting
code. The report counts named statements, so one row may cover many inputs.

| Status in `coverage.tsv` | Count | Meaning |
|---|---:|---|
| `case` | 194 | Lean checks the stated observation with `#guard` |
| `kernel` | 2 | Lean checks the exact size equation by reduction |
| `sample` | 2 | Finite instances of a more general claim |
| `proof` | 8 | Proofs about the driver, fairness or alignment |
| `pending` | 244 | 31 denotation and 213 machine statements still to port |

The two [array size boundaries](../tests/Logic/Semantics/Language/Enums.lean)
use `rfl` so the kernel can project the size without allocating a field for
each of 2⁶³ elements. Evaluating the full layout eagerly still exhausts the
interpreter stack for such inputs.

Continue under [tests/Logic/Semantics](../tests/Logic/Semantics), mirroring
the upstream library and module. Import each file in [Tests.lean](../tests/Tests.lean).
Put `-- case upstream_name` directly above the corresponding `#guard`.
Use `-- sample` for a finite observation or `-- kernel` above a reduction
example. Mark finished modules in `COVERED` to catch lost tests. Coverage
checks the mapping. Run `make test` to execute the tests. Prioritize the
remaining denotation trees, vectors, generics, pointers and memory-model cases.

## 4. MIR pipeline

- [Packed MIR](../tools/verify/grammar.py) compares Lean reader acceptance with
  AnTT's executable shape predicates for 503 inputs. These include one valid
  and one truncated representative for each of 225 alternatives and 10 records,
  unknown tags, padding, counts, repeat encodings, options and primitive widths.
  Acceptance alone cannot detect a tag mapped to the wrong constructor.
  Extend this to compare decoded values for every tag. Keep checksums and
  outer framing in the file-level regression suite.
- [The frontend probe](../tests/reference/Frontend.antt) runs parsing, naming
  and translation in the AnTT frontend, omitting the backend. It compares
  the full function and repeated-array static against hand-encoded MIR
  decoded in Lean, then compares the outcome and trace. Lean also checks
  the ordinary file adapter and compiles the dumped source.
- **Pending**. Collect real crate and whole-program files from the self-hosted
  compiler. Record the compiler revision, source, commands, dependencies
  and expected outcome and trace. The checked-in fixtures are synthetic.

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

If proofs become desirable, prioritize correspondence of native primitives
and the observation laws of `AnTT.M`, then simulations of steps in both
directions. Infinite behaviors require reasoning beyond bounded observation.
Upstream proof libraries remain outside the port.
