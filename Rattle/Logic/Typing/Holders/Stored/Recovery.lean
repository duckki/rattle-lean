-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From types/src/Stored/Returns.antt.
-- Reference: rattle/logic/types/src/Stored/Loans.antt
module

public import Rattle.Logic.Typing.Holders.Stored.Trade

@[expose] public section
namespace Rattle.Typing.Holders.Stored
open Rattle.Assertions Rattle.Triples.State Rattle.Ownership Rattle.Ownership.Stored
variable {C : Type} {P Q X W : Pred C} {κ α : Lifetime} {interpret : C → Pred C}
  {D : Language.Declarations} {m : RunClaims} {contracts : Contracts C}

private abbrev Mask := Nat → Nat → Bool

private def unless_out (interpret : C → Pred C) (oldest : Nat) (out : Mask)
    (i : Nat) (l : payload C .loans)
    : Pred C :=
  if out l.2.2.age i then emp else loan_slot interpret oldest i l

private def other (interpret : C → Pred C) (oldest n : Nat) (out : Mask) :=
  slots C .loans (unless_out interpret oldest out) emp n

private theorem objective (oldest n : Nat) (out : Mask)
    : Objective (other interpret oldest n out) := by
  apply Objective.slots
  rintro i ⟨α,F,z⟩
  unfold unless_out
  split
  · exact fun _ _ _ => id
  apply Objective.some
  intro _
  apply Objective.eitherA (fun _ _ _ => id)
  exact Objective.pair (fun _ _ _ => id)
    (Objective.pair (Objective.eitherA (fun _ _ _ => id) (fun _ _ _ => id))
      (Objective.eitherA (fun _ _ _ => id) (fun _ _ _ => id)))

private def more (z : Site) (out : Mask) : Mask :=
  fun age i => (age == z.age && i == z.index) || out age i

variable {oldest n : Nat}

private theorem one {out : Mask} (κ : Lifetime) (F : Formula C) (z : Site) (b : Bool)
    (inside : out z.age z.index = false)
    (each
      : z.age ≤ oldest
        → Returns interpret (other interpret oldest n (more z out))
            (Before z.age z.index))
    : Update (other interpret oldest n out) ((listed_as κ F z ∗ ticket z b) ∗ dead C κ)
        (mean interpret (side b F)) := by
  let I := other interpret oldest n out
  let J := other interpret oldest n (more z out)
  let A := listed_as κ F z
  let L := loan_slot interpret oldest z.index (κ,F,z)
  let B := unless_out interpret oldest out
  let H := unless_out interpret oldest (more z out)
  have neq : ∀ i y, i ≠ z.index → B i y = H i y := by
    intro i y different
    simp [B,H,unless_out,more,different]
  have add : H z.index (κ,F,z) = emp := by simp [H,unless_out,more]
  have remove : B z.index (κ,F,z) = L := by simp [B,unless_out,inside,L]
  have get : Entails (I ∗ A) ((J ∗ A) ∗ L) := by
    have h := trade (C := C) (n := n) (t := .loans) (x := (κ,F,z)) neq
    rw [add,remove,sep_emp] at h
    exact h
  have put : Entails ((J ∗ A) ∗ L) (I ∗ A) := by
    have h := trade (C := C) (n := n) (t := .loans) (i := z.index) (x := (κ,F,z))
      (B := H) (H := B) (fun j y e => (neq j y e).symm)
    rw [add,remove,sep_emp] at h
    exact h
  have take := side_returns (F := F) (κ := κ) (objective _ _ _) each b
  change Entails (I ∗ (A ∗ ticket z b) ∗ dead C κ) (upd (I ∗ _))
  rw [sep_assoc A,← sep_assoc]
  apply Entails.then' (frame get (entails_refl _))
  apply Entails.then' _ (upd_then (upd_frame (F := A) take) _)
  · exact same (by unfold J L; ac_rfl)
  · apply preserve
    have done := frame (put.then' discard) (entails_refl (mean interpret (side b F)))
    exact (same (by unfold J L; ac_rfl)).then' done

-- Dependencies have strictly greater age or the same age and a
-- smaller registry index. The table's oldest age bounds the first.
private theorem back (oldest n : Nat) (out : Mask) (z : Site)
    (inside : out z.age z.index = false)
    (earlier : ∀ y, Before z.age z.index y → out y.age y.index = false)
    (κ : Lifetime) (F : Formula C) (b : Bool)
    : Update (other interpret oldest n out) ((listed_as κ F z ∗ ticket z b) ∗ dead C κ)
        (mean interpret (side b F)) := by
  apply one κ F z b inside
  intro bound α G y side' h
  have keep (a : Site) (less : Before z.age z.index a) :
      more z out a.age a.index = false := by
    simp [more,earlier a less]
    unfold Before at less
    omega
  refine back oldest n (more z out) y (keep y h) ?_ α G side'
  intro a less
  apply keep
  unfold Before at *
  omega
termination_by (oldest + 1 - z.age,z.index)
decreasing_by
  unfold Before at h
  by_cases le : z.age < y.age
  · exact Prod.Lex.left _ _ (by omega)
  · rw [show y.age = z.age by omega]
    exact Prod.Lex.right _ (by omega)

private theorem all_return (age n : Nat) (ok : Site → Prop)
    : Returns interpret (slots C .loans (loan_slot interpret age) emp n) ok := by
  intro κ F z b _
  exact back age n (fun _ _ => false) z rfl (fun _ _ => rfl) κ F b

theorem returns_for (interpret : C → Pred C) (m : RunClaims) (ok : Site → Prop)
    : Returns interpret (loan_world interpret m) ok := by
  intro κ G z b _
  unfold Update loan_world
  simp only [sep_assoc (unused_names C m)]
  rintro v r ⟨a,d,j,h,u,t,k,⟨oldest,n,loans⟩,ticket'⟩
  have take := all_return (interpret := interpret) oldest n (fun _ => True) κ G z b trivial
  have step := upd_frame (F := unused_names C m) take
  intro f valid
  obtain ⟨_,⟨x,y,g,⟨u,t,s,after,p⟩,names⟩,ok⟩ :=
    step v r ⟨d,a,(space C).comm j,⟨u,t,k,loans,ticket'⟩,h⟩ f valid
  exact ⟨_,⟨y,x,(space C).comm g,names,u,t,s,⟨oldest,n,after⟩,p⟩,ok⟩

theorem collect {m : RunClaims} (age : Nat) (κ : Lifetime) (P : Pred C)
    : Update (loan_world interpret m) (eventually interpret age κ P ∗ dead C κ) P :=
  settle_pending (returns_for interpret m (fun z => age ≤ z.age))

theorem recovery (interpret : C → Pred C) (m : RunClaims) : Recovery interpret m := by
  intro age α F
  apply Entails.then' _ (collect age α (mean interpret F))
  apply frame (entails_refl _)
  rw [sep_comm]
  apply frame _ (entails_refl _)
  intro v r h
  exact waits (interpret := interpret) (age := age) (α := α) (κ := α)
    (P := mean interpret F) (fun _ => id) v r ⟨F,rfl,h⟩

end Rattle.Typing.Holders.Stored
