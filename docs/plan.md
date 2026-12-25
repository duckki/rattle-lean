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

## 2. Validate Rust typing and borrow safety against source evidence

Compare `WellTyped` and `BorrowSafe` with accepted Rust programs and
representative rejected patterns. Use the projected MIR to identify missing
evidence and use concrete examples to distinguish projection failures
from gaps in the judgments. Keep the definition independent of a particular
borrow checker. The current coverage theorem takes checked source evidence
as a premise. [Source coverage criterion](rust-coverage.md#what-lean-proves-for-all-source-checked-programs)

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
