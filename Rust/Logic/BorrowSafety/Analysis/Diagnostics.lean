-- Local: Source diagnostics on Rust access rows before choosing any Rattle body.
module

public import Rust.Logic.BorrowSafety.Function
public import Rust.Logic.BorrowSafety.Analysis.Conflicts

@[expose] public section
namespace Rust.Borrow.Flow
open Places

-- A plan supplies only the local grouping of events, including loan ends.
-- It cannot supply successors, decide reachability, or alter the route table.
abbrev Plan := Nat → List Step

inductive Visit (rows : Graph Event) (plan : Plan) : Nat → List Step → Prop where
  | start : Visit rows plan 0 []
  | next {i j prior xs js}
    : Visit rows plan i prior → rows i = some (xs,js) → j ∈ js
      → Visit rows plan j (prior ++ plan i)

def DescribesRow (src : Source) (arity slots b : Nat) (steps : List Step)
    (xs : List Event) (js : List Nat) :=
  xs = steps.flatMap Step.source
  ∧ (∀ i u, (i,u) ∈ steps.flatMap Step.events → i < slots)
  ∧ (∀ i, .giveBack i ∈ steps → js = [] ∧ steps.getLast? = some (.giveBack i))
  ∧ src.routes b = some (routing steps 0)
  ∧ (js = [] ∧ src.returnsAt b = true
      → src.contains arity []
      → steps.getLast? = some (.giveBack arity))

-- Each error has a finite location. A visit to a missing row fails
-- even if the path uses no locals. Origin checks use just the past.
inductive Diagnostic (src : Source) (rows : Graph Event) (arity slots : Nat) (plan : Plan)
    : Prop where
  | missing {b prior}
    : Visit rows plan b prior → rows b = none → Diagnostic src rows arity slots plan
  | mismatch {b prior xs js}
    : Visit rows plan b prior → rows b = some (xs,js)
      → ¬ DescribesRow src arity slots b (plan b) xs js
      → Diagnostic src rows arity slots plan
  | origin {b prior pre s rest}
    : Visit rows plan b prior → plan b = pre ++ s :: rest
      → ¬ JointStep src arity ((prior ++ pre).foldl update (initialAt src arity)) s
      → Diagnostic src rows arity slots plan
  | place {b prior i}
    : Visit rows plan b prior → i < slots
      → ¬ (∃ ys,
            fromEntry (decide (i < arity)) (uses (prior ++ plan b) i) = some ys
            ∧ (∀ u ∈ ys, Typed (src.permissions i) u)
            ∧ ¬ Conflict ys)
      → Diagnostic src rows arity slots plan

def NoErrors (src : Source) (rows : Graph Event) (arity slots : Nat) :=
  ∃ plan, ¬ Diagnostic src rows arity slots plan

end Rust.Borrow.Flow
