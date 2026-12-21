-- Local: Correctness statements for the Rust adaptation of Rattle.
module

public import Rust.BorrowSafety
public import Rust.Logic

@[expose] public section
namespace Rust.Correctness

open Rust.Borrow Rattle.Typing

/-- The Rattle guards imply Rust's whole-local rules given type permissions. -/
def LoanSoundness : Prop :=
  ∀ {L : Loans} {xs : List Access} {p : Permissions},
    Admits L xs → (∀ x ∈ xs, Authorized p x) → Accepts p (facts L) xs

/-- A live loan excludes incompatible owner accesses until its end. -/
def ConflictFreedom : Prop :=
  ∀ {p : Permissions} {s : Facts} {k : Key} {exclusive : Bool}
    {before rest : List Access},
    Accepts p s (before ++ rest)
    → Live s exclusive k
    → .endLoan k ∉ before
    → ∀ a ∈ before, Compatible exclusive a

/-- Both judgments concern the same Rattle body, local and source evidence.
    Begin with an initialized local and no outstanding loans. -/
def SafetyEquivalence : Prop :=
  ∀ (describes : Accesses) (body : Rattle.Language.Body) (i : Rattle.Language.Local)
    (p : Permissions),
    (∀ xs, describes body i xs → ∀ x ∈ xs, Authorized p x)
    → (Borrow.BorrowSafe describes body i p available ↔ LoanSafe describes body i clean)

end Rust.Correctness
