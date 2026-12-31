<!-- Local: Milestones for Rust projection, safety coverage and Rattle verification. -->
# Project plan

## 1. Completed Rust MIR projection corpus

**Complete for parameterized projection on Rust 1.100.1.** The
[open projection](rust-coverage.md#parameterized-projection) covers
all 7,027 imported bodies and 51,094 rows with zero local gaps under
the scoped profile. Unresolved effects remain explicit parameters.

In the [measured profiles](rust-coverage.md#measured-coverage-with-explicit-contracts),
supplying more effect summaries raised concrete projection coverage from
4,630 to 5,810 bodies. The other 1,217 bodies had 2,226 sites with
explicit effect parameters. Retain these counts as the baseline for the
pinned corpus.

## 2. Completed typing and borrow-safety corpus

**Complete for the archived positive-corpus replays.** Every body labeled
`pass` has kernel proofs of both judgments with its recorded caller evidence
and explicit external contracts. Corpus validation ends with this pinned
set. Keep the 61-body sample as a regression test.

The suite compares `WellTyped` and `BorrowSafe` with accepted Rust
programs and representative rejected patterns. The coverage theorem takes
checked source evidence as a premise. [Source coverage criterion](rust-coverage.md#what-lean-proves-for-all-source-checked-programs)

The [first judgment sample](rust-coverage.md#judgment-sample) exercises both
judgments. The [judgment checks](rust-judgments.md) scan all 7,027 bodies and replay
individual proofs on a 61-body risk sample. Dispatch typing checks register
initialization and stack slots across branches and back edges. Reference escapes
still require projected lifetime evidence.

The default corpus run proves both judgments for 1,793 of 7,027 bodies.
Another 173 pairs require explicit result lifetime bounds. Run
`make rust-corpus-proofs` and `make rust-corpus-proofs REPLAY_ARGS=--bounds`
to replay the two groups separately in Lean's kernel.
The [caller-only scan](rust-judgments.md#caller-interfaces) adds 5,007 pairs,
including 735 with result lifetime bounds and 21 with store bounds. That brings the total to 6,973.
In that scan, 54 bodies were unpaired, including 49 labeled `pass` and five
labeled `known-bug`.
All 7,027 callers lower. These are scan counts. Kernel replay with
`--source-rows` takes the projected source rows as evidence. It checks
both judgments against those rows and leaves projection fidelity to the driver.
The [compiler expectations](rust-judgments.md#compiler-expectations-and-expired-loans)
include three known lifetime counterexamples. Track these as negative
controls within the corpus and preserve their failed borrow checks.

Archived kernel replays cover all 6,990 bodies labeled `pass`
across several revisions. The replay for `2584:0` uses driver-supplied
projection rows, an explicit vector length contract and a checked
restriction of the bounds assertion's normal edge. Lean checked all 43
visits in its borrow graph. The replay for `2585:0` also uses supplied
rows, and Lean independently compared its table with the importer.
The replay for `1713:0` uses supplied projection rows and explicit call
contracts. Lean checked 1,326 typing obligations, 58 lending-permission
checks and 1,413 loan-flow visits, then combined them into a proof of both
judgments.

Run `make rust-judgment-validation` to reproduce the source comparison.
The pinned replay proves both judgments for 44 of 61 bodies under the
original comparison assumptions. The [original open obligations](rust-judgments.md#open-obligations-in-the-original-comparison)
record the other 17. With the enriched caller evidence, all 61 have
kernel proofs, including 14 with result lifetime bounds. Replay them with
`make rust-corpus-proofs REPLAY_ARGS="--sample --rattle"`.

## 3. Completed RefCell library contracts

**Complete for the shared-reader and single-writer contracts and their
lowered-caller regressions.** The
[premise audit](rust-compatibility.md#what-the-compiler-supplies) separates
information in runtime MIR, facts from earlier compiler stages, and
explicit call contracts. The [Borrow Calculus comparisons](rust-compatibility.md#borrow-calculus-comparison-cases)
include a `RefCell` caller that replays from runtime MIR with its guard and
exclusive-view requirements visible. Its linked safety proof checks
all five specialized library imports and restores the stack cell on both
paths. The [single-guard library proof](../Rust/Proofs/Compatibility/Library/RefCell.lean)
takes the instantiated payload layout and import bindings as inputs.
The `u8` and `u16` regressions use the same proof with their emitted
layouts. This provides a pattern for verifying explicit library effects
independently of the caller's `WellTyped` and `BorrowSafe` proofs.

The [shared-guard contracts](rust-compatibility.md#shared-refcell-guards)
prove that the reader count tracks one permit per live guard. A second
lowered caller verifies that writer acquisition fails with two and then
one live reader, succeeds after the final reader drops, and leaves the
stack cell ready to free after dropping the writer.

## 4. Deferred compiler-produced Rattle MIR validation

**Deferred.** When this milestone resumes, run `make compiler-check` with
the pinned self-hosted compiler on x86-64 Linux. Verify that Lean can
decode, link and re-encode the compiler's crate and whole-program outputs
and that execution agrees on the return value and trace. Preserve the
compiler identity and outputs with the run.
[Compiler check procedure](rattle-verification.md#compiler-produced-files)

## 5. Deferred extended Rattle execution comparisons

**Deferred.** When this milestone resumes, distinguish exhausted fuel
from impossible choices in whole-program runs. Extend the differential
checks to longer tree prefixes, divergence, function-level memory effects
and platform exchanges. Run the reference checks in CI when the pinned
toolchain and fixtures are available there.
[Execution observations](rattle-verification.md#execution-observations-and-limits)

The [Rattle verification guide](rattle-verification.md) records established
checks, their evidence and how to reproduce them.
