-- Local: Correctness statements for the Rust adaptation of Rattle.
module

public import Rust.BorrowSafety.LastUse

@[expose] public section
namespace Rust.Correctness
open Rust.Borrow.Places

/-- The inserted end follows the last use, or the assignment for an
    unused child. Erasing that one event recovers the original order. -/
def DirectEnd (a : Loan) (tail annotated : List Event) :=
  a.owner ≠ a.child
  ∧ (∀ e ∈ tail, directUse a e = true)
  ∧ ∃ live rest,
      tail = live ++ rest
      ∧ annotated = a.issue :: a.bindChild :: (live ++ a.finish :: rest)
      ∧ (live = [] ∨ ∃ pre e, live = pre ++ [e] ∧ e.1 = a.child)
      ∧ ∀ e ∈ rest, e.1 ≠ a.child

def LastUse : Prop :=
  ∀ a tail annotated, loanTrace a tail = some annotated → DirectEnd a tail annotated

/-- Each parent ends after its last direct use or the end of a
    reborrow, whichever comes later. -/
inductive NestedEnds : Loan → List Event → List Event → Prop where
  | direct {a tail out} : DirectEnd a tail out → NestedEnds a tail out
  | nested {a b rest inner live later}
    : follows a b rest = true → NestedEnds b rest inner → inner = live ++ later
      → b.finish ∈ live → (∃ pre e, live = pre ++ [e] ∧ e.1 = a.child)
      → (∀ e ∈ later, e.1 ≠ a.child)
      → NestedEnds a (b.issue :: b.bindChild :: rest)
          (a.issue :: a.bindChild :: (live ++ a.finish :: later))

def original (e : Event) : Bool :=
  match e.2.action with
  | .endLoan _ => false
  | _ => true

def NestedLastUse :=
  ∀ raw annotated,
    firstBorrow raw = some annotated
    → annotated.filter original = raw
      ∧ ∃ a tail, raw = a.issue :: a.bindChild :: tail ∧ NestedEnds a tail annotated

def BranchEnds :=
  ∀ paths out,
    branchLoans paths = some out
    → out.map (·.filter original) = paths
      ∧ ∀ annotated ∈ out, ∃ a tail, NestedEnds a tail annotated

/-- No early release. Each dependency remains in the state of its
    owner at return, so a write at the borrowed place is still blocked. -/
def ReturnedLive :=
  ∀ result input raw loans,
    returnedLoans result input raw = some loans
    → (∃ root,
        loans.head? = some root
        ∧ root.owner < result
        ∧ input root.owner root.mutable = true
        ∧ root.path.head? = some .behind
        ∧ loans.map Loan.owner ++ [result] = root.owner :: loans.map Loan.child)
      ∧ (∃ leaf, loans.getLast? = some leaf ∧ leaf.child = result)
      ∧ raw = loans.flatMap (fun a => [a.issue,a.bindChild]) ++ [(result,⟨[],.move⟩)]
      ∧ ∀ a ∈ loans,
          let final := (onLocal a.owner raw).foldl advance (fun _ => Borrow.available)
          a.key ∈ (if a.mutable then (final a.path).exclusive else (final a.path).shared)
          ∧ ¬ Allowed final ⟨a.path,.write⟩

end Rust.Correctness
