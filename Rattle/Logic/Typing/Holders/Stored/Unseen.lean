-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/types/src/Stored/Loans.antt
-- Reference: rattle/logic/ownership/src/Stored/Setting.antt
module

public import Rattle.Logic.Typing.Holders.Stored.Loans

@[expose] public section
namespace Rattle.Typing.Holders.Stored
open Rattle.Assertions Rattle.Triples.State Rattle.Ownership Rattle.Ownership.Stored
variable {C : Type} {P Q X : Pred C} {κ α : Lifetime} {interpret : C → Pred C}
  {m : RunClaims} {τ : Token} {age : Nat}
local notation "W" => loan_world interpret m
local notation "fore" => Rattle.Ownership.Stored.foreseen

def unseen_loan (κ : Lifetime) (F : Formula C) :=
  someA fun z => someA fun u => listed_as κ F z ∗ in_phase C z (.closed u)

def owed_at (κ : Lifetime) (F : Formula C) (τ : Token) (U : Machine.View) :=
  someA
    fun z =>
      someA
        fun v =>
          given (τ.lifetime ⊑ κ)
            ((listed_as κ F z ∗ in_phase C z (.open_by (halved τ) v))
              ∗ seen v
              ∗ live C (halved τ)
              ∗ fore C κ z U)

theorem unseen_open (τ : Token) (F : Formula C) (h : τ.lifetime ⊑ κ)
    : Update W (unseen_loan κ F ∗ live C τ)
        (someA fun U => owed_at κ F τ U ∗ at_view (mean interpret F) U) := by
  rintro v r ⟨w,b,j,world,a,t,k,⟨z,U,p⟩,q⟩
  apply (pledge_handle τ F z (.closed U) h).map _ v r ⟨w,b,j,world,a,t,k,p,q⟩
  rintro v r ⟨x,y,l,⟨u,g⟩,d⟩
  refine ⟨U,?_⟩
  let A := at_view (mean interpret F) U
  let R := fore C κ z U
  have rearrange : Entails (pledge_key κ F z τ u ∗ A ∗ R)
      ((pledge_key κ F z τ u ∗ R) ∗ A) := same (by ac_rfl)
  have pack : Entails (pledge_key κ F z τ u ∗ R) (owed_at κ F τ U) := by
    unfold pledge_key
    rw [sep_assoc,sep_assoc (seen u)]
    exact fun _ _ p => ⟨z,u,h,p⟩
  exact (rearrange.then' (frame pack (entails_refl _))) v r ⟨x,y,l,g,d⟩

private theorem pay_unseen (F : Formula C) (z : Site) (u : Machine.View)
    (h : τ.lifetime ⊑ κ)
    : Update W (pledge_key κ F z τ u ∗ mean interpret F)
        (unseen_loan κ F ∗ live C τ) := by
  apply (settle_handle F z u h .closed (mean interpret F) (fun _ => entails_refl _)).map
  apply frame _ (entails_refl _)
  rintro v r ⟨V,p⟩
  exact ⟨z,V,discard v r p⟩

theorem loan_unseen (τ : Token) (F : Formula C) (h : τ.lifetime ⊑ κ)
    : Update W (loan κ F ∗ live C τ) (unseen_loan κ F ∗ live C τ) := by
  rintro v r ⟨w,b,j,world,a,t,k,⟨z,x,data⟩,token⟩
  let O := someA (pledge_key κ F z τ)
  have step := (pledge_handle (m := m) (interpret := interpret) τ F z x h).keep (ready C x)
  rw [sep_assoc O] at step
  have use := step.seq ((Update.pure (entails_refl O)).both (usable κ F z x))
  rw [sep_assoc,sep_comm (live C τ),← sep_assoc] at use
  apply use.seq _ v r ⟨w,b,j,world,a,t,k,data,token⟩
  rintro v r ⟨w,b,j,world,x,y,l,⟨u,g⟩,d⟩
  exact pay_unseen F z u h v r ⟨w,b,j,world,x,y,l,g,d⟩

private theorem marked_both (κ : Lifetime) (U V : Machine.View)
    : Entails (marked C κ U ∗ marked C κ V) (marked C κ (Machine.join U V)) := by
  rintro _ _ ⟨x,y,j,p,q⟩ A v grow d t k dead'
  obtain ⟨_,left,_⟩ := (space C).assoc ((space C).comm j) k
  obtain ⟨_,right,_⟩ := (space C).assoc j k
  have a := (p A v grow d _ left dead').choose
  have b := (q A v grow d _ right dead').choose
  exact ⟨fun i h => (Bool.or_eq_true_iff.mp h).elim (a i) (b i),trivial⟩

private theorem covered (κ : Lifetime) (z : Site) (U V : Machine.View)
    : Entails (fore C κ z U ∗ marked C κ V) (fore C κ z (Machine.join U V)) := by
  rintro v r ⟨x,y,j,⟨A,g,p⟩,q⟩
  refine ⟨Machine.join A V,?_,marked_both κ A V v r ⟨x,y,j,p,q⟩⟩
  intro i h
  rw [Machine.join,Bool.or_eq_true_iff]
  rcases Bool.or_eq_true_iff.mp h with u|w
  · exact (Bool.or_eq_true_iff.mp (g i u)).imp_right (fun t => Bool.or_eq_true_iff.mpr (.inl t))
  · exact .inr (Bool.or_eq_true_iff.mpr (.inr w))

-- The token is returned before the contents, which may themselves use
-- it. The continuation requires a mark covering the additional view.
theorem unseen_close (κ : Lifetime) (F : Formula C) (τ : Token) (U : Machine.View)
    : Entails (W ∗ owed_at κ F τ U)
        (live C τ
          ∗ allA
              fun V =>
                wand (at_view (mean interpret F) (Machine.join U V) ∗ marked C κ V)
                  (upd (W ∗ unseen_loan κ F))) := by
  rintro v r ⟨w,b,j,world,z,u,h,g⟩
  let R := restore_slot interpret m κ F z
  let D := deposit interpret κ F z
  let H := fun x => listed_as κ F z ∗ in_phase C z x
  let G := fore C κ z U
  let half := halved τ
  let old := Phase.open_by half u
  have get : Entails (D old ∗ seen u) (live C half) :=
    (acquire F z old).then' fun _ _ ⟨_,f⟩ => f
  have pay : Entails (live C half ∗ D old ∗ seen u) (live C τ) :=
    (frame (entails_refl _) get).then' (alive_join τ)
  have take : Entails (W ∗ H old ∗ seen u ∗ live C half ∗ G) (live C τ ∗ R ∗ G) := by
    have out := frame (withdraw (interpret := interpret) (m := m) half F z old h)
      (entails_refl (seen u ∗ G))
    exact (same (by unfold H; ac_rfl)).then' (out.then'
      ((same (by unfold R D; ac_rfl)).then' (frame pay (entails_refl _))))
  obtain ⟨x,y,k,alive,close⟩ := take v r ⟨w,b,j,world,g⟩
  refine ⟨x,y,k,alive,?_⟩
  intro V a grow d t l rest
  let A := at_view (mean interpret F) (Machine.join U V)
  let X := Phase.closed (Machine.join U V)
  have put : Entails (R ∗ D X) (upd (W ∗ H X)) :=
    fun v _ ⟨c,e,i,f,p⟩ => f X v (fun _ => id) e _ i p
  have ready : Entails ((R ∗ G) ∗ A ∗ marked C κ V) (R ∗ D X) := by
    rw [sep_assoc,sep_comm G,sep_assoc A,sep_comm (marked C κ V)]
    exact frame (entails_refl _) (frame (entails_refl _) (covered κ z U V))
  exact (ready.then'
          (upd_then put
            (preserve
              (frame (G := unseen_loan κ F) (entails_refl _)
                (fun _ _ p => ⟨z,Machine.join U V,p⟩)))))
    a t ⟨y,d,l,(R ∗ G).mono grow ((space C).right_unit _) close,rest⟩

end Rattle.Typing.Holders.Stored
