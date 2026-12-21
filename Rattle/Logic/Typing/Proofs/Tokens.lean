-- Reference: rattle/logic/types/src/Alive.antt
-- Reference: rattle/logic/types/src/Stored/Loans.antt
-- Reference: rattle/logic/typing/src/Proofs/Context.antt
-- Reference: rattle/logic/typing/src/Values.antt
-- Lifetime operations for the stored model, from types/src/Stored
-- and typing/src/Proofs/Context.antt.
module

public import Rattle.Logic.Typing.Rules.Lifetimes
public import Rattle.Logic.Typing.Holders.Stored.Marking

@[expose] public section
namespace Rattle.Typing
open Rattle.Assertions Rattle.Ownership Rattle.Triples.State

theorem starting_tools {R : Resources.{0}} {S : Setting R} (split : Rules.Splits S)
    (τ : Token)
    : Entails (alive S τ) ((alive S (halved τ) ∗ emp) ∗ alive S (halved τ)) := by
  rw [sep_emp]
  rcases τ with ⟨α,q⟩
  induction α generalizing q with
  | nil => exact fun _ r _ => ⟨r,_,R.right_unit _,trivial,trivial⟩
  | cons a rest ih =>
      exact (frame (split a (q 0)) (ih fun i => q (i+1))).then' Holders.interchange

namespace Holders.Stored
open Rattle.Ownership.Stored
variable {C : Type} {interpret : C → Pred C} {D : Language.Declarations}
  {m : RunClaims} {contracts : Contracts C}
local notation "S" => setting interpret D m contracts

theorem atom_split : Rules.Splits S := split_portion

theorem new_atom : Rules.NewAtom S := by
  exact more_atoms (more_atoms loan_atom)

theorem combine_atoms : Combines S := merge_portion
theorem expire_atom : Rules.Expires S := fun a => end_atom a []

-- The stored formula records the equality with the same future value
-- that occurs in the holding, even when it depends on an ending.
theorem promise_model (scope : Scope) : PromisesModel S scope := by
  intro E σ v
  exact promise scope.age scope.bound (.some_model fun n => .both .truth (.observed (fun π => v π = n)))

theorem split_model (scope : Scope) : SplitsModel S scope := by
  intro E σ v w
  let told := fun v : Later => Formula.some_model (C := C) fun n =>
    .both .truth (.observed (fun π => v π = n))
  exact loan_step (split_promise (told v) (told w))

end Holders.Stored
end Rattle.Typing
