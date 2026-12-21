-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From typing/src/Rules/Stated.antt.
module

public import Rattle.Logic.Typing.Rules.Control

@[expose] public section
namespace Rattle.Typing.Rules
open Rattle.Assertions Rattle.Language Rattle.Ownership Rattle.Sep.Statements
variable {D : Declarations} {R : Resources.{0}} {S : Setting R}
  {X : Typing D R} {Γ : Context S} {g : Assigned × Position R}

theorem by_coerce_to {T : Model → Value → Assertion R} {r : Value} {v : Later}
    {rest : List (Evaluated R)} (U : Model → Value → Assertion R)
    (top : IsOnTop Γ T r v rest) (subtype : ∀ m a, Entails (T m a) (U m a))
    (next : Derivation X (with_operand U r v (with_operands rest Γ)) g)
    : Derivation X Γ g :=
  by_coerce top subtype next

theorem by_known_flag {A : Assigned} {s : Stack R} {src : Operand} {t f : Body}
    (flag : Bool) (code : operand_in X.frame A src = some (.scalar .bool,.bool flag))
    (next : Past X Γ A (.before_body (cond flag t f) s))
    : Before X Γ A (.cond src t f) s :=
  ⟨fun ended =>
    ⟨branching (X := activation S X) (t := t) (f := f) (s := s) code
      (next.executes ended)⟩⟩

end Rattle.Typing.Rules
