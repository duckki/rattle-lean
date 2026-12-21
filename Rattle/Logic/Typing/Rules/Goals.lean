-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From typing/src/Rules/Goals.antt. We take the consequences of the
-- caller's contract directly, without assuming a generated Givens table.
module

public import Rattle.Logic.Typing.Rules.Calls

@[expose] public section
namespace Rattle.Typing.Rules
open Rattle.Assertions Rattle.Language Rattle.Ownership Rattle.Sep.Statements
variable {D : Declarations} {R : Resources.{0}} {S : Setting R}
  {X : Typing D R} {Γ : Context S} {g : Assigned × Position R}
  {A : Assigned} {s : Stack R}

theorem by_prove (laws : Holders.Rules S) (P : Ends → Prop) (shows : Shows Γ P)
    (next : Derivation X (with_fact P Γ) g)
    : Derivation X Γ g :=
  knowing laws (fun π => Γ.Facts π ∧ P π) (fun π f => ⟨f,shows π f⟩) next

-- Reachable paths must satisfy the caller's panic allowance. A path
-- whose facts are inconsistent discharges any obligation.
theorem if_may_panic (possible : ∀ P, Entails (S.observed P) (given (∃ π, P π) emp))
    (allowed : Shows Γ (fun _ => X.fold.may_abort = true))
    (next : X.fold.may_abort = true → Derivation X Γ g)
    : Derivation X Γ g := by
  by_cases h : X.fold.may_abort = true
  · exact next h
  · exact by_unreachable possible fun π f => h (allowed π f)

theorem by_abort (possible : ∀ P, Entails (S.observed P) (given (∃ π, P π) emp))
    (allowed : Shows Γ (fun _ => X.fold.may_abort = true))
    : Before X Γ A (.abort .user_abort) s :=
  if_may_panic possible allowed fun may => ⟨fun _ => ⟨aborting (X := activation S X) may⟩⟩

-- By-value receiver, with the result contract already interpreted.
def IsReturning (X : Typing D R) (Γ : Context S) (T : Model → Value → Assertion R)
    (r : Value) (v : Later) :=
  IsOnTop Γ T r v [] ∧ (Γ.token,Γ.live,Γ.guards) = (X.token,[],[])

theorem by_result {T : Model → Value → Assertion R} {r : Value} {v : Later}
    (laws : Holders.Rules S) (merge : Combines S) (Ensures : Model → Ends → Prop)
    (ending : IsReturning X Γ T r v) (post : X.post r = fresult S T Ensures r)
    (thread : X.carried = X.returned) (ensures : Shows Γ fun π => Ensures (v π) π)
    : Derivation X Γ (A,.about (.to_return r) .in_function) :=
  by_return laws merge Ensures ending.1 ending.2 post thread ensures

end Rattle.Typing.Rules
