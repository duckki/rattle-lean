-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From typing/src/Rules/Accesses.antt and ownership/src/Builtin.antt.
module

public import Rattle.Logic.Ownership.Builtin
public import Rattle.Logic.Typing.Holders.Pair
public import Rattle.Logic.Typing.Cursor
public import Rattle.Logic.Typing.Proofs.Loans

@[expose] public section
namespace Rattle.Typing.Rules
open Rattle.Assertions Rattle.Language Rattle.Ownership Rattle.Sep.Statements
variable {R : Resources.{0}} {S : Setting R} {ϝ : Lifetime}

def Lacking (ts : List Trouble) (L : Loans) := any_of true ts L = false
def Free := Lacking [.a_writer,.a_reader,.a_move,.a_break]

abbrev trimmed := Builtin.trimmed

def IsOfVariant (variants : List Nat) (k : Nat) (m : Model) :=
  m = .pair (.number k) (trimmed (variants[k]?.getD 0) (Holders.right_of m))

theorem take_whole (laws : Holders.Rules S) (H : Bare S ϝ) (E : Atoms) (scope : Scope)
    (σ : Token) (L : Loans) (v : Later) (use : σ.lifetime ⊑ ϝ) (free : Free L)
    : Steps S E σ (held_variable S E scope (held_by H L v)) (valued S H.cell.full v) :=
  Holders.then_step (Holders.pure_step discard)
    (Holders.rejoin laws H.holder use ((any_of_false ..).mp free))

private theorem with_model {scope : Scope} {E : Atoms} {σ : Token}
    (laws : Holders.Rules S) (promise : PromisesModel S scope) (v : Later) (m : Model)
    : Steps S E σ (ends_as S v (fun _ => m)) (foreseen S scope v) := by
  let same := ends_as S v (fun _ => m)
  have model : Entails same (has_model S v) := by
    intro u r h
    exact ⟨m, (Holders.same (emp_sep same).symm) u r h⟩
  have copy : Entails same (same ∗ has_model S v) :=
    (laws.copy _).then' (frame (entails_refl _) model)
  refine Holders.then_step (Holders.pure_step copy) ?_
  apply Holders.finish
    (Holders.on_each (Holders.pure_step (entails_refl same))
      (Holders.then_step (Holders.pure_step laws.already) (promise v)))
  exact fun _ _ h => ⟨fun _ => m,⟨[],fun _ => m,fun _ => rfl,fun _ _ _ => rfl⟩,h⟩

private theorem put {scope : Scope} {E : Atoms} {σ : Token} {L : Loans}
    (laws : Holders.Rules S) (promise : PromisesModel S scope)
    (H : Bare S ϝ) (v : Later) (m : Model) (P : Assertion R)
    (stance : Entails (P ∗ ends_as S v (fun _ => m)) (holding S H.form E scope L v))
    : Steps S E σ (P ∗ ends_as S v (fun _ => m))
        (held_variable S E scope (held_by H L v)) := by
  have copy := laws.copy (fun π => v π = m)
  apply Holders.then_step (Holders.pure_step (frame (entails_refl P) copy))
  rw [← sep_assoc]
  exact Holders.on_each (Holders.pure_step stance) (with_model laws promise v m)

theorem put_whole {scope : Scope} {E : Atoms} {σ : Token}
    (laws : Holders.Rules S) (promise : PromisesModel S scope)
    (H : Bare S ϝ) (v : Later) (m : Model)
    : Steps S E σ (H.cell.full m ∗ ends_as S v (fun _ => m))
        (held_variable S E scope (held_by H clean v)) := by
  apply put laws promise H v m
  rintro _ _ ⟨a,b,j,h,e⟩
  have free : IsUnguarded clean := (any_of_false ..).mp rfl
  exact ⟨.at_rest m,a,b,j,⟨free,h⟩,e⟩

theorem put_empty {scope : Scope} {E : Atoms} {σ : Token}
    (laws : Holders.Rules S) (promise : PromisesModel S scope)
    (H : Bare S ϝ) (v : Later) (m : Model)
    : Steps S E σ (H.cell.empty ∗ ends_as S v (fun _ => m))
        (held_variable S E scope (held_by H moved_out v)) := by
  apply put laws promise H v m
  rintro _ _ ⟨a,b,j,h,e⟩
  exact ⟨.emptied (fun _ => m),a,b,j,⟨rfl,h⟩,e⟩

theorem push (T : Model → Value → Assertion R) (r : Value) (v : Later) (m : Model)
    (P : Assertion R)
    : Entails (T m r ∗ ends_as S v (fun _ => m) ∗ P)
        (valued S (fun n => T n r) v ∗ P) := by
  rw [← sep_assoc]
  exact frame (fun _ _ h => ⟨m,h⟩) (entails_refl _)

variable {D : Declarations} {X : Typing D R} {Γ : Context S}
  {g : Assigned × Position R} {purpose : Purpose} {route : Route S}
  {T : Model → Value → Assertion R} {r : Value} {v : Later}
  {H : Bare S ϝ} {L K : Loans}

-- Both operations first recover a whole value. A move leaves an empty
-- cell. A read requires a proof that ownership of the value can be copied.
private theorem local_operand (laws : Holders.Rules S) (world : S.logic.world = S.world)
    (shape : H.cell.full = fun m => T m r) (free : Free L) (use : all_alive Γ ⊑ ϝ)
    (P : Model → Assertion R)
    (duplicate : ∀ m, Entails (H.cell.full m) (P m ∗ H.cell.full m))
    (putBack
      : ∀ {E σ} (scope : Scope) m,
          Steps S E σ (P m ∗ ends_as S v (fun _ => m))
            (held_variable S E scope (held_by H K v)))
    (next : Reached X (with_operand T r v Γ) purpose route (held_by H K v) g)
    : Reached X Γ purpose route (held_by H L v) g := by
  constructor
  intro ended spot
  let E := atoms_of Γ ended
  let σ := spot.token
  let scope := scope_at spot
  let place := fun l => held_variable S E scope (held_by H l v)
  let result := valued S (fun m => T m r) v
  have within : σ.lifetime ⊑ ϝ := fun a e => spot.extends_token a (use a e)
  have access : Steps S E σ (place L) (place K ∗ result) := by
    apply Holders.then_step (take_whole laws H E scope σ L v within free)
    apply Holders.cases_step
    intro m
    have split := (frame (duplicate m) (laws.copy (fun π => v π = m))).then' Holders.interchange
    apply Holders.then_step (Holders.pure_step split)
    apply Holders.finish (Holders.keep (putBack scope m) _)
    apply frame (entails_refl _)
    rw [shape]
    exact fun _ _ p => ⟨m,p⟩
  let I := included S route.behind spot.bound
  let B := way_back E (with_atoms Γ.live Γ.token) σ scope purpose route (held_by H L v)
  let tail := I ∗ B ∗ held (besides_variables X Γ)
  constructor
  apply (next.it ended spot).it.update
  rw [world]
  change Entails (S.world ∗ tools S E σ ∗ place L ∗ tail) (upd (S.world ∗ _))
  rw [← sep_assoc,← sep_assoc]
  apply upd_then (upd_frame access)
  apply preserve
  change Entails (((S.world ∗ tools S E σ) ∗ place K ∗ result) ∗ tail)
    (S.world ∗ tools S E σ ∗ place K ∗ I ∗ B ∗ held (besides_variables X (with_operand T r v Γ)))
  apply Holders.same
  simp only [tail,besides_variables,held,with_operand,with_operands,operands,result]
  ac_rfl

theorem take_local (laws : Holders.Rules S) (world : S.logic.world = S.world)
    (promise : ∀ scope, PromisesModel S scope)
    (shape : H.cell.full = fun m => T m r) (empty : H.cell.empty = emp)
    (free : Free L) (use : all_alive Γ ⊑ ϝ)
    (next : Reached X (with_operand T r v Γ) .to_change route (held_by H moved_out v) g)
    : Reached X Γ .to_change route (held_by H L v) g :=
  local_operand laws world shape free use (fun _ => H.cell.empty)
    (fun _ => Holders.same (by rw [empty,emp_sep]))
    (fun scope => put_empty laws (promise scope) H v) next

theorem read_local (laws : Holders.Rules S) (world : S.logic.world = S.world)
    (promise : ∀ scope, PromisesModel S scope)
    (shape : H.cell.full = fun m => T m r)
    (copies : ∀ m, Entails (H.cell.full m) (H.cell.full m ∗ H.cell.full m))
    (free : Free L) (use : all_alive Γ ⊑ ϝ)
    (next : Reached X (with_operand T r v Γ) purpose route (held_by H clean v) g)
    : Reached X Γ purpose route (held_by H L v) g :=
  local_operand laws world shape free use H.cell.full copies
    (fun scope => put_whole laws (promise scope) H v) next

end Rattle.Typing.Rules
