<!-- Local: Open milestones for Rust projection, safety coverage and Rattle verification. -->
# Project plan

## 1. Complete Rust MIR projection coverage

Use the pinned Rust 1.100.1 corpus as the regression baseline. All 7,027
imported bodies have local projections. Of those, 4,630 project fully and
2,397 have pending call or assembly effects. The baseline and ranked
coverage estimates are in [Rust projection coverage](rust-coverage.md#automated-projection-coverage).

- Start with the most frequent callees. Supply explicit effects for
  supported instances and keep unresolved trait dispatch, function
  pointers and assembly parameterized.
- Use compiler types, bounds and control-flow edges to constrain each
  contract. Record return origins, writebacks and unwind effects where
  the projection needs them.
- Rerun the full automated scan after each batch. Check for zero local
  gaps and report complete bodies and remaining sites by callee. A body
  reaches full projection when every row resolves with the supplied effects.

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
