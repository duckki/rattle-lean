-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/types/src/Stored/Loans.antt
-- Reference: rattle/logic/types/src/Alive.antt
module

public import Rattle.Logic.Typing.Holders.Stored.Marking
public import Rattle.Logic.Typing.Holders.Stored.Recovery

@[expose] public section
namespace Rattle.Typing.Holders.Stored
open Rattle.Assertions Rattle.Triples.State Rattle.Ownership Rattle.Ownership.Stored
variable {C : Type} {P Q X W : Pred C} {κ : Lifetime} {interpret : C → Pred C}
  {m : RunClaims} {τ : Token}

theorem Update.seq (h : Update W P Q) (k : Update W Q X) : Update W P X :=
  upd_then h k

theorem Update.pre (h : Update W P Q) (e : Entails X P) : Update W X Q :=
  (Update.pure e).seq h

theorem deposited (τ : Token) (z : Site) (Q : Pred C) (le : τ.lifetime ⊑ κ)
    : Entails (Q ∗ live C τ)
        (someA
          fun V =>
            (at_view Q V ∗ Rattle.Ownership.Stored.foreseen C κ z V)
            ∗ seen V
            ∗ live C τ) := by
  rintro v r ⟨a,b,j,g,h⟩
  obtain ⟨x,y,k,hx,hy⟩ := mark (C := C) τ v le v b
    ⟨b,_,(space C).right_unit _,h,fun _ => id⟩
  obtain ⟨s,l,t⟩ := (space C).assoc k ((space C).comm j)
  exact ⟨v,s,x,(space C).comm t,⟨a,y,(space C).comm l,g,v,
    (fun _ e => Bool.or_eq_true_iff.mpr (.inr e)),hy⟩,
    _,x,(space C).comm ((space C).right_unit _),(fun _ => id),hx⟩

private theorem reset (z : Site) (x y : Phase)
    : Entails (in_phase C z x ∗ in_phase C z x)
        (upd (in_phase C z y ∗ in_phase C z y)) := by
  have join : Entails (in_phase C z x ∗ in_phase C z x) (var C .phases z.state .whole x) := by
    apply Ghost.combine
    intro i _ _
    by_cases e : i = z.state <;> simp [e] <;> first | exact .in_halves _ _ | exact .to_first _
  have write : Entails (var C .phases z.state .whole x) (upd (var C .phases z.state .whole y)) := by
    apply Ghost.change
    intro i _ _
    by_cases e : i = z.state <;> simp [e] <;> first | exact .becomes _ _ | exact .stays _
  apply join.then' (upd_then write (preserve _))
  apply Ghost.split
  intro i _ _
  by_cases e : i = z.state <;> simp [e] <;> first | exact .in_halves _ _ | exact .to_first _

private theorem phase_agree (z : Site) (x y : Phase)
    : Entails (in_phase C z x ∗ in_phase C z y) (given (x = y) emp) := by
  rintro _ _ ⟨_,_,j,h,k⟩
  obtain ⟨_,eq,_⟩ := (j Table.phases z.state 0 0).sub (h z.state 0 0) (k z.state 0 0)
  simp only [Ghost.fragment,ite_true] at eq
  cases eq
  exact ⟨rfl,trivial⟩

private theorem at_dead (h : τ.lifetime ⊑ κ)
    : Entails (live C τ ∗ someA (at_view (dead C κ))) never := by
  rintro v r ⟨a,b,j,alive,U,d⟩
  have left : Grows v (Machine.join v U) := fun _ e => Bool.or_eq_true_iff.mpr (.inl e)
  have right : Grows U (Machine.join v U) := fun _ e => Bool.or_eq_true_iff.mpr (.inr e)
  exact False.elim (token_excludes_dead (C := C) τ κ h (Machine.join v U) r
    ⟨a,b,j,(live C τ).mono left ((space C).right_unit _) alive,
      (dead C κ).mono right ((space C).right_unit _) d⟩)

-- The permanent entry identifies the row. Remove only that row while
-- updating the phase, then put it back under the same index and age bound.
theorem remove_row {t : Table} (B : Nat → payload C t → Pred C) (n i : Nat)
    (l : payload C t)
    : ∃ R,
        Entails (slots C t B emp n ∗ entry C t i l) (R ∗ B i l)
        ∧ Entails (R ∗ B i l) (slots C t B emp n ∗ entry C t i l) := by
  let H := fun j y => if j = i then emp else B j y
  have neq : ∀ j y, j ≠ i → B j y = H j y := by
    intro j y ne
    simp [H,ne]
  have e : H i l = emp := by simp [H]
  have get := trade (C := C) (n := n) (t := t) (x := l) neq
  have put := trade (C := C) (n := n) (t := t) (i := i) (x := l)
    (B := H) (H := B) (fun j y ne => (neq j y ne).symm)
  rw [e,sep_emp] at get put
  exact ⟨_,get,put⟩

def restore_slot (interpret : C → Pred C) (m : RunClaims) (κ : Lifetime)
    (F : Formula C) (z : Site) :=
  allA
    fun y =>
      wand (deposit interpret κ F z y)
        (upd (loan_world interpret m ∗ listed_as κ F z ∗ in_phase C z y))

-- Removing a row leaves a linear obligation to reinstall a deposit in
-- the very same row. The phase can change only using both matching halves.
theorem withdraw (τ : Token) (F : Formula C) (z : Site) (x : Phase) (h : τ.lifetime ⊑ κ)
    : Entails (loan_world interpret m ∗ (listed_as κ F z ∗ in_phase C z x) ∗ live C τ)
        (live C τ ∗ deposit interpret κ F z x ∗ restore_slot interpret m κ F z) := by
  let A := listed_as κ F z
  let D := deposit interpret κ F z
  let I := in_phase C z
  let N := unused_names C m
  let T := fun age => slots C .loans (loan_slot interpret age) emp
  rintro v r ⟨a,b,j,⟨u,t,k,names,age,n,table⟩,p⟩
  let B := loan_slot interpret age
  let row : payload C .loans := (κ,F,z)
  obtain ⟨R,get,put⟩ := remove_row (C := C) (t := .loans) B n z.index row
  let J := R ∗ N
  have start : Entails ((N ∗ T age n) ∗ (A ∗ I x) ∗ live C τ)
      (B z.index row ∗ J ∗ I x ∗ live C τ) := by
    have take : Entails ((T age n ∗ A) ∗ N ∗ I x ∗ live C τ)
        ((R ∗ B z.index row) ∗ N ∗ I x ∗ live C τ) := frame get (entails_refl _)
    exact (same (by ac_rfl)).then' (take.then' (same (by unfold J; ac_rfl)))
  obtain ⟨c,d,l,⟨bound,choice,g⟩,rest⟩ := start v r ⟨a,b,j,⟨u,t,k,names,table⟩,p⟩
  cases choice with
  | false =>
      have bad : Entails (recovered interpret κ F z ∗ J ∗ I x ∗ live C τ) never := by
        apply Entails.then' _ (at_dead h)
        rw [sep_comm]
        exact frame
          ((same (sep_comm _ _)).then'
            (discard.then' ((same (sep_comm _ _)).then' discard)))
          discard
      exact False.elim (bad v r ⟨c,d,l,g,rest⟩)
  | true =>
      obtain ⟨y,g⟩ := g
      have arrange : Entails ((I y ∗ D y) ∗ J ∗ I x ∗ live C τ)
          ((I y ∗ I x) ∗ J ∗ live C τ ∗ D y) := same (by ac_rfl)
      obtain ⟨e,f,q,keys,h'⟩ := arrange v r ⟨c,d,l,g,rest⟩
      have eq := (phase_agree (C := C) z y x v e keys).choose
      subst y
      have close : Entails ((I x ∗ I x) ∗ J) (restore_slot interpret m κ F z) := by
        intro v' s held y w grow b' t' join dep
        have pack : Entails (R ∗ I y ∗ D y) (T age n ∗ A) :=
          (frame (Q := R) (G := B z.index row) (entails_refl _) (fun _ _ g => ⟨bound,true,y,g⟩)).then' put
        have finish
            : Entails ((I y ∗ I y) ∗ J ∗ D y) (loan_world interpret m ∗ A ∗ I y) := by
          have send := frame pack (entails_refl (N ∗ I y))
          apply (same (by unfold J; ac_rfl)).then' (send.then' _)
          have restore : Entails (N ∗ T age n) (loan_world interpret m) :=
            frame (entails_refl _) (fun _ _ t => ⟨age,n,t⟩)
          exact (same (by ac_rfl)).then' (frame restore (entails_refl _))
        have write
            : Entails (((I x ∗ I x) ∗ J) ∗ D y)
                (upd (loan_world interpret m ∗ A ∗ I y)) := by
          rw [sep_assoc]
          exact upd_then (upd_frame (reset z x y)) (preserve finish)
        exact write w t'
          ⟨s,b',join,((I x ∗ I x) ∗ J).mono grow ((space C).right_unit _) held,dep⟩
      have done : Entails ((I x ∗ I x) ∗ J ∗ live C τ ∗ D x)
          (live C τ ∗ D x ∗ restore_slot interpret m κ F z) :=
        (same (by ac_rfl)).then' (frame (entails_refl _) (frame (entails_refl _) close))
      exact done v r ⟨e,f,q,keys,h'⟩

theorem exchange (τ : Token) (F : Formula C) (z : Site) (x y : Phase) (h : τ.lifetime ⊑ κ)
    : Update (loan_world interpret m)
        ((listed_as κ F z ∗ in_phase C z x) ∗ live C τ ∗ deposit interpret κ F z y)
        ((listed_as κ F z ∗ in_phase C z y) ∗ live C τ ∗ deposit interpret κ F z x) := by
  let D := deposit interpret κ F z
  let H := fun p => listed_as κ F z ∗ in_phase C z p
  let L := loan_world interpret m
  have get : Entails ((L ∗ H x ∗ live C τ) ∗ D y)
      ((live C τ ∗ D x ∗ restore_slot interpret m κ F z) ∗ D y) :=
    frame (withdraw τ F z x h) (entails_refl _)
  have pay : Entails (restore_slot interpret m κ F z ∗ D y) (upd (L ∗ H y)) :=
    fun v _ ⟨a,b,j,k,d⟩ => k y v (fun _ => id) b _ j d
  change Entails (L ∗ H x ∗ live C τ ∗ D y) (upd (L ∗ H y ∗ live C τ ∗ D x))
  rw [← sep_assoc L (H y)]
  exact (same (by ac_rfl)).then'
    (get.then' ((same (by ac_rfl)).then' (upd_frame (F := live C τ ∗ D x) pay)))

end Rattle.Typing.Holders.Stored
