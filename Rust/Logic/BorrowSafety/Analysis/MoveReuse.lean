-- Local: Exclude reads that overlap a move since the last whole assignment.
module

public import Rust.Logic.BorrowSafety.Places

@[expose] public section
namespace Rust.Borrow.Places

/-- Between whole assignments, a read must avoid all previously moved
    places, their ancestors and their descendants. Siblings remain usable.
    This condition alone allows a first read of an uninitialized local. -/
def NoReuse (moved : List Path) : List Use → Prop
  | [] => True
  | ⟨[], .write⟩ :: xs => NoReuse [] xs
  | ⟨p, .copy⟩ :: xs =>
      (∀ q ∈ moved, ¬ q <+: p ∧ ¬ p <+: q) ∧ NoReuse moved xs
  | ⟨p, .move⟩ :: xs =>
      (∀ q ∈ moved, ¬ q <+: p ∧ ¬ p <+: q) ∧ NoReuse (p :: moved) xs
  | _ => False

end Rust.Borrow.Places
