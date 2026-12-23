-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rattle.Logic.Triples.Bind

@[expose] public section
namespace Rust.Proofs

export Rattle.Triples.Bind (
  generated rebuild bind_return bind_operation bind_triple bind_when consequence with_fact
)

open Rattle Rattle.Assertions Rattle.Triples

theorem unpack {A B : Type} {R : Resources.{0}} {L : Logic R} {claim : Claim}
    {t : Code B} {P : A → Assertion R} {post : B → Assertion R}
    (cases : ∀ a, Triple L claim (P a) t post)
    : Triple L claim (someA P) t post := by
  constructor
  apply Leads.by_cases A (fun a => at_tree t (P a))
  · rintro _ _ _ ⟨eq,a,h⟩
    exact ⟨a,eq,h⟩
  exact fun a => (cases a).leads

end Rust.Proofs
