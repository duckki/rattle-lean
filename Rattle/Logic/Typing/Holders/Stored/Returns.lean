-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From types/src/Stored/Returns.antt.
module

public import Rattle.Logic.Typing.Holders.Stored.Earliest

@[expose] public section
namespace Rattle.Typing.Holders.Stored
open Rattle.Assertions Rattle.Triples.State Rattle.Ownership Rattle.Ownership.Stored
variable {C : Type} {P Q X W : Pred C} {κ α : Lifetime} {interpret : C → Pred C}
  {D : Language.Declarations} {m : RunClaims} {contracts : Contracts C}

variable {ok : Site → Prop} {F : Formula C} {z : Site}

theorem Update.keep (h : Update W P Q) (X : Pred C) : Update W (P ∗ X) (Q ∗ X) := by
  unfold Update
  rw [← sep_assoc,← sep_assoc]
  exact upd_frame h

theorem Update.both {P' Q' : Pred C} (h : Update W P Q) (g : Update W P' Q')
    : Update W (P ∗ P') (Q ∗ Q') := by
  apply upd_then (h.keep P')
  rw [sep_comm Q P',sep_comm Q Q']
  exact g.keep Q

theorem Update.atView (objective : Objective W) (v : Machine.View) (h : Update W P Q)
    : Update W (at_view P v) (at_view Q v) := by
  rintro w r ⟨a,b,j,x,y⟩ f good
  obtain ⟨t,⟨a',b',k,x',y'⟩,valid⟩ := h v r ⟨a,b,j,objective w v _ x,y⟩ f good
  exact ⟨t,⟨a',b',k,objective v w _ x',y'⟩,valid⟩

def ticket (z : Site) (b : Bool) := side_key C z b ∗ seen z.start

def Returns (interpret : C → Pred C) (W : Pred C) (ok : Site → Prop) :=
  ∀ κ F z b,
    ok z
    → Update W ((listed_as κ F z ∗ ticket z b) ∗ dead C κ) (mean interpret (side b F))

theorem bundles (each : Returns interpret W ok) (κ : Lifetime) (b : Bundle C)
    : Update W (rights ok κ b ∗ dead C κ) (returned interpret b) := by
  induction b with
  | no_loans => exact .pure forget
  | one_side b F =>
      rintro v _ ⟨x,y,j,w,a,d,k,⟨α,z,⟨le,yes⟩,h⟩,dead'⟩
      exact each α F z b yes v _ ⟨x,y,j,w,a,d,k,h,dead_shorter le v d dead'⟩
  | two_bundles a b ha hb =>
      apply Entails.then' _ (ha.both hb)
      apply Entails.then' (frame (entails_refl _)
        (frame (entails_refl (rights ok κ a ∗ rights ok κ b)) copy_dead))
      exact same (by ac_rfl)

theorem settle_pending (each : Returns interpret W ok)
    : Update W (pending interpret ok κ Q ∗ dead C κ) Q := by
  rintro v r ⟨x,y,j,w,a,d,k,⟨b,h⟩,dead'⟩
  let F := wand (dead C κ ∗ returned interpret b) (upd Q)
  have return' := (bundles each κ b).keep (F ∗ dead C κ)
  have start : Entails ((rights ok κ b ∗ F) ∗ dead C κ)
      ((rights ok κ b ∗ dead C κ) ∗ F ∗ dead C κ) :=
    (frame (entails_refl _) copy_dead).then' (same (by ac_rfl))
  have use : Entails (W ∗ (returned interpret b ∗ F ∗ dead C κ)) (upd (W ∗ Q)) := by
    rw [show W ∗ (returned interpret b ∗ F ∗ dead C κ) =
      (F ∗ dead C κ ∗ returned interpret b) ∗ W by ac_rfl,sep_comm W]
    exact upd_frame apply_wand
  exact upd_then return' use v r ⟨x,y,j,w,start v y ⟨a,d,k,h,dead'⟩⟩

theorem recover (each : Returns interpret W (Before z.age z.index)) (x : Phase)
    : Update W (contents interpret κ F z x ∗ dead C κ) (mean interpret F) := by
  cases x with
  | closed => exact .pure discard
  | open_by τ =>
      apply Update.pure
      rintro v r ⟨a,b,j,⟨le,t⟩,d⟩
      exact False.elim (token_excludes_dead (C := C) τ κ le v r ⟨a,b,j,t,d⟩)
  | lent_on α =>
      apply Entails.then' _ (settle_pending (κ := α) each)
      apply frame (entails_refl _)
      rintro v _ ⟨a,b,j,⟨le,t⟩,d⟩
      exact ⟨a,b,j,t,dead_shorter le v b d⟩
  | parked_on y α =>
      apply Entails.then' _ (settle_pending (κ := α) each)
      apply frame (entails_refl _)
      rintro v _ ⟨a,b,j,⟨G,⟨le,p⟩,u,s,k,_,g⟩,d⟩
      exact ⟨a,b,j,p v a ((mean interpret G).mono (fun _ => id) ((space C).comm k) g),
        dead_shorter le v b d⟩

private theorem mark_le {U V : Machine.View}
    : Entails (marked C κ V ∗ at_view (dead C κ) U) (given (Grows V U) emp) := by
  rintro v _ ⟨a,b,j,h,d⟩
  exact h U (fun _ => false) (fun _ => id) _ _ j d

private theorem make_leftover (κ : Lifetime) (z : Site) (D : Machine.View) (b : Bool)
    : Entails
        (at_view (mean interpret (side b F)) (Machine.join z.start D) ∗ marked C κ D)
        (left_over interpret κ F z b) := by
  rintro _ _ ⟨a,d,j,x,y⟩
  exact ⟨false,Machine.join z.start D,a,d,j,x,D,(fun _ => id),y⟩

private theorem start_recovery (κ : Lifetime) (F : Formula C) (z : Site) (x : Phase)
    : Entails (deposit interpret κ F z x ∗ dead C κ)
        (someA
          fun D =>
            at_view (contents interpret κ F z x ∗ dead C κ) (Machine.join z.start D)
            ∗ at_view (dead C κ) D
            ∗ marked C κ D
            ∗ marked C κ D) := by
  rintro v r ⟨a,b,j,⟨u,s,k,t,m,le,h⟩,d⟩
  obtain ⟨D,l,w,f,y,marks⟩ := earliest κ v b d
  have inside := (mark_le (C := C) (κ := κ) (V := m) (U := D) v r
    ⟨a,b,j,(marked C κ m).mono (fun _ => id) ((space C).comm k) h,
      (at_view (dead C κ) D).mono (fun _ => id) f y⟩).choose
  let V := Machine.join z.start D
  have later : Grows (view_of x) V := by
    intro i e
    rcases Bool.or_eq_true_iff.mp (le i e) with g | g
    · exact Bool.or_eq_true_iff.mpr (.inl g)
    · exact Bool.or_eq_true_iff.mpr (.inr (inside _ g))
  have grow : Grows D V := fun _ e => Bool.or_eq_true_iff.mpr (.inr e)
  obtain ⟨l',l'',eq,now,again⟩ := copy_dead (C := C) (κ := κ) D l y
  refine ⟨D,?_⟩
  dsimp only
  rw [at_sep,sep_assoc,← sep_assoc (at_view (dead C κ) V)]
  exact ⟨a,b,j,(contents interpret κ F z x).mono later k t, l,w,f,
    ⟨l',l'',eq,(dead C κ).mono grow ((space C).right_unit _) now,again⟩,marks⟩

theorem recover_sides (objective : Objective W)
    (each : Returns interpret W (Before z.age z.index)) (x : Phase)
    : Update W (deposit interpret κ F z x ∗ dead C κ) (recovered interpret κ F z) := by
  rintro v r ⟨a,b,j,w,h⟩
  obtain ⟨D,t⟩ := start_recovery κ F z x v b h
  let V := Machine.join z.start D
  have step := Update.atView objective V (recover (κ := κ) (F := F) each x)
  refine (step.keep (at_view (dead C κ) D ∗ marked C κ D ∗ marked C κ D)).map ?_ v r
    ⟨a,b,j,w,t⟩
  have save : Entails (at_view (dead C κ) D) (someA (at_view (dead C κ))) :=
    fun _ _ p => ⟨D,p⟩
  apply Entails.then' _ (frame save
    (frame (make_leftover (interpret := interpret) (F := F) κ z D true)
      (make_leftover κ z D false)))
  rw [← both_sides (interpret := interpret) F,at_sep]
  exact same (by ac_rfl)

private theorem unique_key (z : Site) (b : Bool)
    : Entails (side_key C z b ∗ side_key C z b) never := by
  rintro _ _ ⟨_,_,j,h,k⟩
  let i := if b then 0 else 1
  obtain ⟨_,bad,_⟩ := (j Table.phases z.right 0 i).sub (h z.right 0 i) (k z.right 0 i)
  have eq : (b == (i == 0)) = true := by cases b <;> rfl
  simp only [ite_true,eq,Ghost.fragment] at bad
  have empty := bad.remaining
  contradiction

private theorem take_side (b : Bool)
    : Entails (left_over interpret κ F z b ∗ ticket z b ∗ dead C κ)
        (left_over interpret κ F z b ∗ mean interpret (side b F)) := by
  rintro v r ⟨a,d,j,⟨which,s⟩,c,e,k,⟨l,t,q,key,start⟩,expired⟩
  cases which with
  | true =>
      exact False.elim (unique_key (C := C) z b v r ⟨a,d,j,s,
        (side_key C z b).mono (fun _ => id) k
          ((side_key C z b).mono (fun _ => id) q key)⟩)
  | false =>
      obtain ⟨u,f,g,t',p,m,le,h⟩ := s
      have inside := (mark_le (C := C) (κ := κ) (V := m) (U := v) v r
        ⟨a,d,j,(marked C κ m).mono (fun _ => id) ((space C).comm t') h,
          (dead C κ).mono (fun _ => id) ((space C).comm k) expired⟩).choose
      have later : Grows u v := by
        intro i e
        exact (Bool.or_eq_true_iff.mp (le i e)).elim (start i) (inside i)
      exact ⟨
        d,
        a,(space C).comm j,
        ⟨
          true,(side_key C z b).mono (fun _ => id) k
                ((side_key C z b).mono (fun _ => id) q key)
        ⟩,(mean interpret (side b F)).mono later t' p
      ⟩

private theorem withdraw (b : Bool)
    : Entails (recovered interpret κ F z ∗ ticket z b ∗ dead C κ)
        (recovered interpret κ F z ∗ mean interpret (side b F)) := by
  have h := frame (entails_refl (someA (at_view (dead C κ))))
    (frame (entails_refl (left_over interpret κ F z (!b))) (take_side (z := z) (κ := κ)
      (interpret := interpret) (F := F) b))
  unfold recovered
  cases b <;> simp only [Bool.not_false,Bool.not_true] at h <;>
    exact (same (by ac_rfl)).then' (h.then' (same (by ac_rfl)))

theorem side_returns (objective : Objective W) {oldest : Nat}
    (each : z.age ≤ oldest → Returns interpret W (Before z.age z.index)) (b : Bool)
    : Update W (loan_slot interpret oldest z.index (κ,F,z) ∗ ticket z b ∗ dead C κ)
        (loan_slot interpret oldest z.index (κ,F,z) ∗ mean interpret (side b F)) := by
  rintro v r ⟨a,d,j,w,c,e,k,⟨bound,t⟩,out⟩
  let item := either (someA fun x => in_phase C z x ∗ deposit interpret κ F z x)
    (recovered interpret κ F z)
  have settle : Update W (item ∗ dead C κ) (recovered interpret κ F z) := by
    rintro v r ⟨a,d,j,w,c,e,k,⟨which,s⟩,expired⟩
    cases which with
    | false =>
        exact preserve (frame (entails_refl _) discard) v r ⟨a,d,j,w,c,e,k,s,expired⟩
    | true =>
        obtain ⟨x,u,l,q,_,deposited⟩ := s
        exact recover_sides (κ := κ) (F := F) objective (each bound) x v r ⟨a,d,j,w,c,e,k,
          (deposit interpret κ F z x).mono (fun _ => id) ((space C).comm q) deposited,expired⟩
  have pack : Entails (recovered interpret κ F z) (loan_slot interpret oldest z.index (κ,F,z)) :=
    fun _ _ h => ⟨bound,false,h⟩
  have use := (settle.keep (ticket z b ∗ dead C κ)).map
    ((withdraw b).then' (frame pack (entails_refl _)))
  have extra : Entails (item ∗ ticket z b ∗ dead C κ)
      ((item ∗ dead C κ) ∗ ticket z b ∗ dead C κ) :=
    (frame (entails_refl _) (frame (entails_refl _) copy_dead)).then' (same (by ac_rfl))
  exact use v r ⟨a,d,j,w,extra v d ⟨c,e,k,t,out⟩⟩

end Rattle.Typing.Holders.Stored
