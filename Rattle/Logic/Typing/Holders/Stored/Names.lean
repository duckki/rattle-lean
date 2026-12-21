-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/types/src/Stored/Loans.antt
-- Reference: rattle/logic/assertions/src/Algebra.antt
-- Reference: rattle/logic/types/src/Tracking.antt
-- Reference: rattle/logic/typing/src/Values.antt
module

public import Rattle.Logic.Typing.Holders.Stored.Opening

@[expose] public section
namespace Rattle.Typing.Holders.Stored
open Rattle.Assertions Rattle.Triples.State Rattle.Ownership Rattle.Ownership.Stored
variable {C : Type} {interpret : C → Pred C} {m : RunClaims} {κ α β : Lifetime}
  {P Q X : Pred C} {D : Language.Declarations} {contracts : Contracts C}

local notation "L" => loan_world interpret m
local notation "S" => setting interpret D m contracts
local notation "M" => stored_model interpret D m contracts

theorem Update.in_right {W : Pred C} (F : Pred C) (h : Update W P Q)
    : Update (F ∗ W) P Q := by rw [sep_comm F]; exact h.in_left _

private theorem on_names (h : Update (unused_names C m) P Q) : Update L P Q :=
  h.in_left _

theorem on_ledger (h : Update (ledger C m) P Q) : Update L P Q :=
  on_names ((((h.in_right _).in_right _).in_right _).in_right _)

private theorem allocate (t : Table) (element : Nat → Pred C)
    (add : ∀ n, Entails (unused C t n) (upd (element n ∗ unused C t (n + 1))))
    : Update (someA (unused C t)) emp (someA element) := by
  unfold Update
  rw [sep_emp]
  rintro v r ⟨n,h⟩
  apply upd_then (add n) _ v r h
  apply preserve
  rw [sep_comm]
  exact frame (fun _ _ p => ⟨_,p⟩) (fun _ _ p => ⟨n,p⟩)

theorem save (Φ : Model → Prop) : Update L emp (someA fun i => entry C .predicates i Φ) :=
  on_names
    ((((allocate .predicates (fun i => entry C .predicates i Φ)
          (fun n => Ghost.add (F := schema C) (i := .predicates) n Φ)).in_right
        _).in_left
        _).in_right
      _)

-- Only Algebras.add is used here. The element assertion is supplied by
-- the interpretation and need not be a persistent registry entry.
theorem new_element {A : Type} (element : Nat → A → Pred C)
    (add
      : ∀ n a,
          Entails (unused C .algebras n) (upd (element n a ∗ unused C .algebras (n + 1))))
    (a : A)
    : Update L emp (someA fun i => element i a) :=
  on_names
    (((((allocate .algebras (fun i => element i a) (fun n => add n a)).in_right _).in_left
        _).in_right
        _).in_right
      _)

private theorem allocate_var (t : Table) (old x : payload C t) (floor : Nat)
    : Update (someA (supply C t old)) emp
        (someA fun n => given (floor < n) (var C t n .whole x)) := by
  unfold Update
  rw [sep_emp]
  rintro v r ⟨i,h⟩
  let n := max i (floor+1)
  have thin : Entails (supply C t old i) (supply C t old n) := by
    intro _ _ p j u k
    by_cases le : n ≤ j
    · simpa [le,show i ≤ j by unfold n at le; omega] using p j u k
    · simp [le,Ghost.fragment]; exact ⟨_,.right _⟩
  have split : Entails (supply C t old n)
      (var C t n .whole old ∗ supply C t old (n+1)) := by
    apply Ghost.split
    intro j _ _
    by_cases e : j = n
    · subst j; simp [show ¬ n+1 ≤ n by omega]; exact .to_first _
    · by_cases le : n ≤ j
      · simp [e,le,show n+1 ≤ j by omega]; exact .to_second _
      · simp [e,le,show ¬ n+1 ≤ j by omega]; exact .to_second _
  have write : Entails (var C t n .whole old) (upd (var C t n .whole x)) := by
    apply Ghost.change
    intro j _ _
    by_cases e : j = n <;> simp [e] <;> first | exact .becomes _ _ | exact .stays _
  apply upd_then (upd_frame write) _ v r (split v r (thin v r h))
  apply preserve
  rw [sep_comm]
  exact frame (fun _ _ p => ⟨n + 1,p⟩) (fun _ _ p => ⟨n,by unfold n; omega,p⟩)

theorem new_variable (x : Model)
    : Update L emp (someA fun i => var C .cells i .whole x) := by
  have h := ((allocate_var (C := C) .cells (.number 0) x 0).map
    (X := someA fun i => var C .cells i .whole x) (fun _ _ ⟨i,_,p⟩ => ⟨i,p⟩))
  exact on_names ((((h.in_left _).in_left _).in_right _).in_right _)

theorem new_phase (x : Phase)
    : Update L emp (someA fun i => var C .phases i .whole x) := by
  have h := ((allocate_var (C := C) .phases (.closed (fun _ => false)) x 0).map
    (X := someA fun i => var C .phases i .whole x) (fun _ _ ⟨i,_,p⟩ => ⟨i,p⟩))
  exact on_names ((((h.in_left _).in_right _).in_right _).in_right _)

theorem new_tracker_after (floor : Nat) (x : Model)
    : Update L emp
        (someA fun i => given (floor < i) (tracks M S i x ∗ tracks M S i x)) := by
  apply (on_names
          ((((allocate_var (C := C) .notes (.value_is (.number 0)) (.value_is x)
                floor).in_left
              _).in_left
              _).in_right
            _)).map
  rintro v r ⟨i,bound,h⟩
  have split : Entails (var C .notes i .whole (.value_is x))
      (var C .notes i (.half .whole) (.value_is x) ∗ var C .notes i (.half .whole) (.value_is x)) := by
    apply Ghost.split
    intro j _ _
    by_cases e : j = i <;> simp [e] <;> first | exact .in_halves _ _ | exact .to_first _
  exact ⟨i,bound,(split.then' (frame (tracks_value _ _) (tracks_value _ _))) v r h⟩

theorem new_tracker (x : Model)
    : Update L emp (someA fun i => tracks M S i x ∗ tracks M S i x) :=
  (new_tracker_after (D := D) (contracts := contracts) 0 x).map (fun _ _ ⟨i,_,h⟩ => ⟨i,h⟩)

-- Register an already recovered row. Its dead lifetime prevents a
-- borrower from using the handle. Both side keys stay in the registry.
theorem ended_loan (κ : Lifetime) (F : Formula C) : Update L (dead C κ) (loan κ F) := by
  let V : Machine.View := fun _ => false
  let K := someA (slot_key C)
  have keys : Update L emp (K ∗ K) := by
    have step : Update L emp K := new_phase (.closed V)
    exact (step.both step).pre (same (sep_emp _).symm)
  have start := (keys.keep (dead C κ))
  rw [emp_sep] at start
  apply start.seq
  let N := unused_names C m
  let T := fun age => slots C .loans (loan_slot interpret age) emp
  change Entails ((N ∗ someA (fun age => someA (T age))) ∗ _)
    (upd ((N ∗ someA (fun age => someA (T age))) ∗ _))
  rw [sep_assoc N,sep_assoc N,sep_comm N,sep_comm N]
  apply upd_frame
  rintro v r ⟨a,d,j,⟨age,n,h⟩,w,b,k,⟨x,y,l,⟨i,state⟩,t,right⟩,dead'⟩
  let z : Site := ⟨n,i,t,age,V⟩
  let X := Phase.closed V
  let slot := loan_slot interpret age n (κ,F,z)
  have halves : Entails (slot_key C z.state) (in_phase C z X) := by
    apply Entails.then' _ (discard (Q := in_phase C z X))
    apply Ghost.split
    intro j _ _
    by_cases e : j = z.state <;> simp [e,X,V] <;> first | exact .in_halves _ _ | exact .to_first _
  have sides : Entails (slot_key C z.right) (side_key C z true ∗ side_key C z false) := by
    apply Ghost.split
    intro j _ u
    by_cases e : j = z.right <;> cases u <;> simp [e] <;>
      first | exact .to_first _ | exact .to_second _
  have pack : Entails (slot_key C z.right ∗ dead C κ) slot := by
    rintro u _ ⟨a,b,g,p,q⟩
    obtain ⟨x,y,l,left,right⟩ := sides u a p
    exact ⟨Nat.le_refl _,false,b,a,(space C).comm g,⟨u,q⟩,x,y,l,⟨true,left⟩,true,right⟩
  have next : Entails (T age n ∗ (slot_key C i ∗ slot_key C t) ∗ dead C κ)
      ((T age n ∗ slot) ∗ in_phase C z X) :=
    (same (by dsimp [z]; ac_rfl)).then' (frame (frame (entails_refl _) pack) halves)
  have add := register (C := C) (t := .loans) (loan_slot interpret age) n (κ,F,z)
  apply upd_then (upd_frame add) _ v r
    (next v r ⟨a,d,j,h,w,b,k,⟨x,y,l,state,right⟩,dead'⟩)
  apply preserve
  rw [sep_assoc]
  refine frame (fun _ _ p => ⟨age,n+1,p⟩) ?_
  intro _ r p
  exact ⟨z,X,r,_,(space C).right_unit _,p,fun _ e => nomatch e⟩

end Rattle.Typing.Holders.Stored
