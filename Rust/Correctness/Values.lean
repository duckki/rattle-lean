-- Local: Coverage using only raw Rust value accesses and source conflicts.
module

public import Rust.Correctness.Function
public import Rust.Correctness.RustCoverage

@[expose] public section
namespace Rust.Correctness

open Rattle.Language (Function local_types)
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow Rust.Translation

/-- Copy, move or replace a value or field, without crossing a reference.
    Accesses need not be to whole locals. -/
def ValueEvent (src : Source) (f : Function) (e : Event) :=
  e.1 < (local_types f).length
  ∧ src.contains e.1 e.2.path = false
  ∧ Rattle.Typing.Side.behind ∉ e.2.path
  ∧ (e.2.action = .copy ∨ e.2.action = .move ∨ e.2.action = .write)

/-- This fragment is defined on the original projection. It imposes no
    shape or finiteness restriction on walks through the graph. -/
def ValueBody (src : Source) (f : Function) :=
  src.contains f.parameters.length [] = false
  ∧ ∃ live : Nat → Prop,
      live 0
      ∧ ∀ b,
          live b
          → ∃ xs next,
              src.accesses f b = some (xs,next)
              ∧ src.routes b = some []
              ∧ (∀ j ∈ next, live j)
              ∧ ∀ e ∈ xs, ValueEvent src f e

def ValueTraces (src : Source) (f : Function) :=
  ∀ xs,
    Walk (src.accesses f) 0 xs
    → ∀ i,
        i < (local_types f).length
        → TraceConditions (src.permissions i) (decide (i < f.parameters.length))
            (onLocal i xs)

def ValueCharacterization : Prop :=
  ∀ src f, ValueBody src f → (Rust.BorrowSafe src f ↔ ValueTraces src f)

/-- No annotated graph, placement of loan ends or flow invariant is
    supplied by the caller. The trace obligations use only raw MIR events. -/
def ValueCoverage : Prop :=
  ∀ {Program : Type} (accepted : Program → Prop)
    (read : Program → Option MIR.Crate) (facts : Program → Nat → BorrowEvidence),
    (∀ p,
      accepted p
      → ∃ crate,
          read p = some crate
          ∧ (Rust.translate crate).isOk = true
          ∧ ∀ i,
              i < crate.size
              → ∃ f,
                  linkedFunction crate i = some f
                  ∧ ValueBody ((facts p i).source crate i) f
                  ∧ ValueTraces ((facts p i).source crate i) f)
    → RustCoverage accepted read facts

end Rust.Correctness
