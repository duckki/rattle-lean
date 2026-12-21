-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From types/src/Alive.antt, through dead_earliest.
module

public import Rattle.Logic.Typing.Holders.Stored.Basic

@[expose] public section
namespace Rattle.Typing.Holders.Stored
open Rattle.Assertions Rattle.Triples.State Rattle.Ownership Rattle.Ownership.Stored
variable {C : Type} {P Q X W : Pred C} {κ α : Lifetime} {interpret : C → Pred C}
  {D : Language.Declarations} {m : RunClaims} {contracts : Contracts C}

private theorem number (a b : Nat) : ∃ i, numbered_pair i = (a,b) := by
  match a,b with
  | 0,0 => exact ⟨0,rfl⟩
  | a + 1,0 =>
      obtain ⟨i,h⟩ := number 0 a
      exact ⟨i + 1,by rw [numbered_pair,h]⟩
  | a,b + 1 =>
      obtain ⟨i,h⟩ := number (a+1) b
      exact ⟨i + 1,by rw [numbered_pair,h]⟩
termination_by (a + b,b)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · rw [show a+1+b = a+(b+1) by omega]; exact Prod.Lex.right _ (by omega)

private theorem number_of (κ : Lifetime) : ∃ i, atoms_at κ.length i = κ := by
  induction κ with
  | nil => exact ⟨0,rfl⟩
  | cons a κ ih =>
      obtain ⟨i,h⟩ := ih
      obtain ⟨j,k⟩ := number a i
      exact ⟨j,by simp [atoms_at,k,h]⟩

private theorem encodes (κ : Lifetime) (i : Nat)
    : ∃ j, ∀ m, is_seen (numbers_of m) j = view_for κ m i := by
  obtain ⟨l,e⟩ := number_of κ
  obtain ⟨k,h⟩ := number κ.length l
  obtain ⟨j,g⟩ := number i k
  exact ⟨j+1,fun m => by simp [is_seen,numbers_of,g,h,e]⟩

private theorem one_behind {a V} (h : a ∈ α)
    : Entails (each_behind C α V) (left_behind C a V) := by
  induction h with
  | head => exact discard
  | tail _ _ ih => exact (same (sep_comm _ _)).then' (discard.then' ih)

theorem all_marked (κ : Lifetime) (m : Ownership.Marks)
    : Entails (marks_made C m) (marked C κ (view_for κ m)) := by
  induction m with
  | no_marks =>
      exact fun _ _ _ _ _ _ _ _ _ _ => ⟨(fun _ h => nomatch h),trivial⟩
  | two_marks m n ih jh =>
      rintro _ _ ⟨x,y,j,hx,hy⟩ u w grow a b k hd
      obtain ⟨xa,t,_⟩ := (space C).assoc ((space C).comm j) k
      obtain ⟨ya,s,_⟩ := (space C).assoc j k
      have f := (ih _ x hx u w grow a xa t hd).choose
      have g := (jh _ y hy u w grow a ya s hd).choose
      refine ⟨fun i e => ?_,trivial⟩
      exact (Bool.or_eq_true_iff.mp e).elim (f i) (g i)
  | one_mark α v =>
      rintro w r h u _ _ d b j ⟨a,ha,z,f,x,y,k,names,_,_,_,_,seen⟩
      refine ⟨fun i e => seen i ?_,trivial⟩
      have le := (Bool.and_eq_true_iff.mp e).1
      have inside := (List.all_eq_true.mp le) a ha
      obtain ⟨g,t⟩ := one_behind (C := C) (V := numbers_of (.one_mark α v))
        (by simpa using inside : a ∈ α) w r h
      obtain ⟨l,s⟩ := encodes κ i
      obtain ⟨_,agree,_⟩ := (j Table.atoms a 0 l).sub (t a 0 l)
        ((names a 0 l).extend (k Table.atoms a 0 l))
      simp only [ite_true,s,e,Ghost.fragment] at agree
      cases q : view_for κ z i
      · rw [q] at agree; cases agree
      · rfl

private theorem marks_objective (m : Ownership.Marks) : Objective (marks_made C m) := by
  induction m with
  | no_marks => exact fun _ _ _ => id
  | two_marks _ _ ih jh => exact Objective.pair ih jh
  | one_mark α v =>
      suffices ∀ β W, Objective (each_behind C β W) from this _ _
      intro β W
      induction β with
      | nil => exact fun _ _ _ => id
      | cons a as ih => exact Objective.pair (fun _ _ _ => id) ih

theorem earliest (κ : Lifetime)
    : Entails (dead C κ)
        (someA fun v => at_view (dead C κ) v ∗ marked C κ v ∗ marked C κ v) := by
  rintro w r ⟨a,ha,m,f,x,y,j,hx,u,t,k,hm,_⟩
  let v := view_for κ m
  have multiple := (copy_marks (C := C) m).then'
    (frame (entails_refl _) ((copy_marks m).then' (frame (all_marked κ m) (all_marked κ m))))
  obtain ⟨a',b',h,p,q⟩ := multiple w y ((marks_made C m).mono (fun _ => id) k hm)
  obtain ⟨xa,s,g⟩ := (space C).assoc ((space C).comm h) ((space C).comm j)
  exact ⟨v,xa,b',(space C).comm g,⟨a,ha,m,f,x,a',(space C).comm s,hx,a',_,
    (space C).right_unit _,marks_objective m w v _ p,fun _ => id⟩,q⟩

end Rattle.Typing.Holders.Stored
