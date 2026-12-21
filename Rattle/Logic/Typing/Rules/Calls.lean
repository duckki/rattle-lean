-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From typing/src/Rules/Calls.antt, ownership/src/Builtin.antt and
-- statements/src/Clauses.antt. Operand types are interpreted ownership predicates.
module

public import Rattle.Logic.Typing.Rules.Variables
public import Rattle.Logic.Typing.Holders.Pair

@[expose] public section
namespace Rattle.Typing.Rules
open Rattle.Assertions Rattle.Language Rattle.Ownership Rattle.Sep.Statements
variable {D : Declarations} {R : Resources.{0}} {S : Setting R}
  {X : Typing D R} {Γ : Context S} {A : Assigned} {r : Value}
  {T : Model → Value → Assertion R} {v : Later}

def operand_types (args : List (Evaluated R)) := args.map (·.type)

def operand_values : List (Evaluated R) → Values
  | [] => .no_values
  | e :: rest => .next_value e.value (operand_values rest)

def operand_models : List (Evaluated R) → Later
  | [], _ => .number 0
  | e :: rest, π => .pair (e.model π) (operand_models rest π)

def fields : List (Model → Value → Assertion R) → Model → Values → Assertion R
  | [], _, _ => emp
  | a :: rest, m, .next_value x xs =>
      a (Holders.left_of m) x ∗ fields rest (Holders.right_of m) xs
  | a :: rest, m, .no_values =>
      a (Holders.left_of m) .unit ∗ fields rest (Holders.right_of m) .no_values

theorem arguments_out (laws : Holders.Rules S) (args : List (Evaluated R))
    : Entails (operands S args)
        (valued S (fun m => fields (operand_types args) m (operand_values args))
          (operand_models args)) := by
  induction args with
  | nil => exact Holders.valued_at laws (fun _ => emp) (.number 0)
  | cons e rest ih =>
      rintro u z ⟨a,b,j,⟨m,p⟩,h⟩
      obtain ⟨n,q⟩ := ih u b h
      refine ⟨.pair m n,?_⟩
      have pair := laws.both (p := fun π => e.model π = m)
        (q := fun π => operand_models rest π = n)
        (r := fun π => operand_models (e :: rest) π = .pair m n)
        (fun π x y => by rw [operand_models,x,y])
      exact (Holders.interchange.then' (frame (entails_refl _) pair)) u z ⟨a,b,j,p,q⟩

theorem leave_function {s : Stack R} {src : Operand}
    (code : operand_in X.frame A src = some (X.frame.result,r))
    (next : Derivation X Γ (A,settled (.to_return r) s))
    : Before X Γ A (.«return» src) s :=
  ⟨fun ended => ⟨returning (X := activation S X) (s := s) code (next.executes ended)⟩⟩

def fresult (S : Setting R) (T : Model → Value → Assertion R)
    (Ensures : Model → Ends → Prop) (r : Value) :=
  someA fun m => T m r ∗ S.observed (Ensures m)

theorem by_return (laws : Holders.Rules S) (merge : Combines S)
    (Ensures : Model → Ends → Prop)
    (top : IsOnTop Γ T r v [])
    (tokens : (Γ.token, Γ.live, Γ.guards) = (X.token, [], []))
    (post : X.post r = fresult S T Ensures r) (thread : X.carried = X.returned)
    (ensures : Shows Γ (fun π => Ensures (v π) π))
    : Derivation X Γ (A,.about (.to_return r) .in_function) := by
  have result : Entails (operands S Γ.operands ∗ S.observed Γ.Facts) (X.post r) := by
    rw [top,operands,operands,sep_emp,post]
    rintro u z ⟨a,b,j,⟨m,h⟩,facts⟩
    refine ⟨m,?_⟩
    have obs := laws.both (p := fun π => v π = m) (q := Γ.Facts)
      (r := Ensures m) (fun π e f => e ▸ ensures π f)
    exact ((Holders.same (sep_assoc _ _ _)).then' (frame (entails_refl _) obs)) u z
      ⟨a,b,j,h,facts⟩
  obtain ⟨token,live,guards⟩ : Γ.token = X.token ∧ Γ.live = [] ∧ Γ.guards = [] := by
    simpa using tokens
  constructor
  intro ended
  constructor
  apply finishing
  let half := alive S (halved X.token)
  have keep : Entails ((half ∗ half) ∗ X.carried ∗ (operands S Γ.operands ∗ S.observed Γ.Facts))
      ((activation S X).post r) :=
    frame (whole_token merge X.token) (frame (Holders.same thread) result)
  let extra := all_dead S ended ∗ variables S (atoms_of Γ ended) Γ.variables ∗ held Γ.others
  apply Entails.then' _ ((discard (Q := extra)).then' keep)
  apply Holders.same
  simp only [hypotheses,besides_variables,held,tools,live,guards,token,with_atoms,
    reserves,tally,in_reserve, sep_emp,extra,half,halved,of_token,atoms_of]
  ac_rfl

end Rattle.Typing.Rules
