<!-- Local: Milestones for Rust projection, safety coverage and Rattle verification. -->
# Project plan

## 1. Complete Rust MIR projection coverage

**Complete for parameterized projection on Rust 1.100.1.** The
[open projection](rust-coverage.md#parameterized-projection) covers
all 7,027 imported bodies and 51,094 rows with zero local gaps under
the scoped profile. Unresolved effects remain explicit parameters.

A body reaches full projection with concrete summaries only when every
row resolves with the supplied effects. The [measured profiles](rust-coverage.md#measured-coverage-with-explicit-contracts)
raised this count from 4,630 to 5,810 (+1,180). The other 1,217 bodies
require interpretations for 2,226 sites. The scan reports remaining
sites by callee and checks that no unresolved local dispatch, function
pointer or assembly site disappears. Validating the supplied effects
and establishing borrow safety remain separate obligations.

## 2. Prove typing and borrow safety for the positive corpus

**Complete for the archived positive-corpus replays.** Every body labeled
`pass` has kernel proofs of both judgments with its recorded caller evidence
and explicit external contracts. The 61-body sample is a regression test.

Compare `WellTyped` and `BorrowSafe` with accepted Rust programs and
representative rejected patterns. Use the projected MIR to identify missing
evidence and use concrete examples to distinguish projection failures
from gaps in the judgments. Keep the definition independent of a particular
borrow checker. The current coverage theorem takes checked source evidence
as a premise. [Source coverage criterion](rust-coverage.md#what-lean-proves-for-all-source-checked-programs)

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

## 3. Check compiler-produced Rattle MIR

Run `make compiler-check` with the pinned self-hosted compiler on x86-64
Linux. Verify that Lean can decode, link and re-encode the compiler's
crate and whole-program outputs and that execution agrees on the return
value and trace. Preserve the compiler identity and outputs with the run.
[Compiler check procedure](rattle-verification.md#compiler-produced-files)

## 4. Extend Rattle execution comparisons

Distinguish exhausted fuel from impossible choices in whole-program runs.
Extend the differential checks to longer tree prefixes, divergence,
function-level memory effects and platform exchanges. Run the reference
checks in CI when the pinned toolchain and fixtures are available there.
[Execution observations](rattle-verification.md#execution-observations-and-limits)

The [Rattle verification guide](rattle-verification.md) records established
checks, their evidence and how to reproduce them.
