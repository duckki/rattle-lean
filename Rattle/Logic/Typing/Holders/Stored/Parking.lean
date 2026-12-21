-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/typing/src/Holders/Reference.antt
-- Reference: rattle/logic/types/src/Stored/Borrows.antt
-- Reference: rattle/logic/types/src/Tracking.antt
module

public import Rattle.Logic.Typing.Holders.Stored.Opening

@[expose] public section
namespace Rattle.Typing.Holders.Stored
open Rattle.Assertions Rattle.Triples.State Rattle.Ownership Rattle.Ownership.Stored
variable {C : Type} {interpret : C → Pred C} {m : RunClaims} {κ α β : Lifetime}
  {P Q X : Pred C} {D : Language.Declarations} {contracts : Contracts C}
  {E : Atoms} {L : Loans} {s : Scope} {σ : Token}

local notation "B" => borrow_world interpret m
local notation "S" => setting interpret D m contracts
local notation "M" => stored_model interpret D m contracts

variable (it : ReferenceType (space C))
local notation "b" => it.view M S

theorem contents_return (z : Parked)
    (back
      : has .a_guard (marks z.loans) = false
        → Entails P
            (eventually interpret (behind s z.access).age (behind s z.access).bound
              (valued S it.target.full z.referent)))
    : Entails (fcontents M S s z P)
        (eventually interpret (z.access.age + 1) (behind s z.access).bound
          (fborrowed M S it.target z.access.name)) := by
  let inner := behind s z.access
  let T := ftracking M S z.access.name z.referent
  change Entails (fguard M S z.atoms inner.bound (marks z.loans).exact.guard ∗ P ∗ T) _
  cases e : (marks z.loans).exact.guard with
  | some keys =>
      apply discard.then'
      rintro v r ⟨t,h⟩
      refine ⟨.no_loans,_,r,(space C).comm ((space C).right_unit _),trivial,?_⟩
      intro w grow d y j p
      have bad := token_excludes_dead (C := C) t.token inner.bound t.reaches
      exact False.elim (bad w y ⟨r,d,j,(live C t.token).mono grow ((space C).right_unit _)
        (discard _ _ h),discard _ _ p⟩)
  | none =>
      change Entails (emp ∗ P ∗ T) _
      rw [emp_sep]
      have no : has .a_guard (marks z.loans) = false := by
        change (marks z.loans).exact.guard.isSome = false
        rw [e]; rfl
      have older : Entails P (eventually interpret (z.access.age+1) inner.bound
          (valued S it.target.full z.referent)) :=
        (back no).then' (eventually_younger (by
          change z.access.age + 1 ≤ s.age + z.access.age + 1
          omega))
      apply (frame older (entails_refl _)).then'
      apply eventually_then
      rw [sep_comm]
      apply discard.then'
      rintro v r ⟨a,d,j,⟨x,h⟩,p⟩
      refine ⟨x,?_⟩
      have track :=
        tracking_model (interpret := interpret) (D := D) (contracts := contracts)
          (m := m) z.access.name z.referent x
      exact ((same (sep_assoc _ _ T)).then' (frame (entails_refl _)
        ((same (sep_comm _ _)).then' track))) v r ⟨a,d,j,h,p⟩

/-- Only the actual contents of the slot have to be expressible as a formula. -/
def coded (interpret : C → Pred C) (D : Language.Declarations) (m : RunClaims)
    (contracts : Contracts C) (s : Scope) (z : Parked) (P : Pred C) :=
  ∃ F,
    mean interpret F
    = fcontents (stored_model interpret D m contracts)
        (setting interpret D m contracts) s z P

theorem park_again {F : Atoms} {a : Access} {v : Later} (o : Opening σ a)
    (atoms : F = E ∨ (F = {E with ended := []} ∧ IsUnguarded L))
    (code : coded interpret D m contracts s ⟨a,F,L,v⟩ P)
    (back
      : has .a_guard (marks L) = false
        → Entails P
            (eventually interpret (behind s a).age (behind s a).bound
              (valued S it.target.full v)))
    : Transfer S (key b S s a E L σ o v ∗ P)
        (tools S E σ ∗ at_rest M S it s ⟨a,F,L,v⟩ P) := by
  apply transfer_iff.mpr
  apply on_borrows emp
  let inner := behind s a
  let z : Parked := ⟨a,F,L,v⟩
  let A := all_dead S E.ended
  let I := included S it.lifetime a.lifetime
  let X := fborrowed M S it.target a.name
  let N := note C a.name
  let T := ftracking M S a.name v
  let H := live C (halved o.token)
  let J := step_to B (live C o.token) (live C σ)
  let O := owed interpret a.age a.lifetime X (halved o.token)
  let G := fguard M S F inner.bound (marks L).exact.guard
  let V := Typing.foreseen S inner v
  have guard : fguard M S E inner.bound (marks L).exact.guard = G := by
    rcases atoms with rfl|⟨_,free⟩
    · rfl
    have no : (marks L).exact.guard.isSome = false := (free.at_path [] trivial).1
    unfold G
    cases e : (marks L).exact.guard with
    | none => rfl
    | some => rw [e] at no; contradiction
  let R := H ∗ A ∗ I ∗ O ∗ J ∗ G ∗ P
  have prep : Entails (key b S s a E L σ o v ∗ P) (((N ∗ N) ∗ V) ∗ R) := by
    change Entails (((H ∗ A) ∗ (I ∗ O ∗ (N ∗ N) ∗ J) ∗
      fguard M S E inner.bound (marks L).exact.guard ∗ V) ∗ P) _
    rw [guard]
    exact same (by unfold R; ac_rfl)
  have track : Update B ((N ∗ N) ∗ V) ((T ∗ T) ∗ V) := start_tracking a.name inner v
  apply ((track.keep R).pre prep).seq
  obtain ⟨formula,eq⟩ := code
  have owedBack : Entails (mean interpret formula)
      (eventually interpret (a.age+1) inner.bound X) := by
    rw [eq]; exact contents_return it z back
  have reset := park (m := m) (κ := a.lifetime) a.age X formula (halved o.token)
    (fun _ g => List.mem_append.mpr (.inr g)) owedBack
  rw [eq] at reset
  let K := parked interpret a.age inner.bound a.lifetime X (fcontents M S s z P)
  have close : Update B (O ∗ G ∗ P ∗ T) (K ∗ H) := on_loans reset
  apply ((close.keep (H ∗ J ∗ A ∗ I ∗ T ∗ V)).pre (same (by unfold R; ac_rfl))).seq
  have finish := (restore (interpret := interpret) (m := m) (σ := σ) o.token).keep
    (A ∗ I ∗ K ∗ T ∗ V)
  apply (finish.pre (same (by unfold H J; ac_rfl))).map
  exact same (sep_assoc _ _ _).symm

theorem reference_returns (laws : Borrows M S it) (s : Scope) (z : Parked) (P : Pred C)
    : Entails (at_rest M S it s z P)
        (eventually interpret s.age s.bound (valued S it.own (current z))) := by
  let a := z.access
  let inner := behind s a
  let T := ftracking M S a.name z.referent
  let X := fborrowed M S it.target a.name
  let R := fcontents M S s z P
  let I := included S it.lifetime a.lifetime
  let K := parked interpret a.age inner.bound a.lifetime X R
  have le : inner.bound ⊑ s.bound := fun _ h => List.mem_append.mpr (.inl h)
  have told : Entails (Typing.foreseen S inner z.referent)
      (eventually interpret s.age s.bound (has_model S z.referent)) := by
    rintro u r ⟨_,_,h⟩
    have wait : Entails (lender interpret inner.age inner.bound (has_model S z.referent))
        (eventually interpret s.age s.bound (has_model S z.referent)) :=
      (waits le).then' (eventually_younger (by
        change s.age ≤ s.age + a.age + 1
        omega))
    rw [sep_comm] at h
    exact wait u r (discard _ _ h)
  have cash : Entails (K ∗ dead C s.bound) (receipt interpret a.lifetime X) :=
    (frame (entails_refl _) (dead_shorter le)).then' (parked_ends a.age inner.bound a.lifetime X R)
  have back : Entails (I ∗ K ∗ dead C s.bound) (borrow interpret S it.lifetime X) :=
    (frame (entails_refl _) cash).then' as_borrow
  change Entails (I ∗ K ∗ T ∗ Typing.foreseen S inner z.referent) _
  apply (same
          (show (I ∗ K ∗ T ∗ Typing.foreseen S inner z.referent) =
            Typing.foreseen S inner z.referent ∗ I ∗ K ∗ T by ac_rfl)).then'
  apply (frame told (entails_refl _)).then'
  apply eventually_then
  rw [sep_comm,sep_assoc]
  rintro u r ⟨d,y,j,⟨x,p⟩,f⟩
  let D' := ends_as S z.referent (fun _ => x)
  have observe : Entails D' (ends_as S (current z) (fun _ => mut_model a.name x)) := by
    rintro _ _ ⟨es,⟨ok,g⟩,obs⟩
    exact ⟨es,⟨ok,fun π e => congrArg (mut_model a.name) (g π e)⟩,obs⟩
  have dup : Entails (emp ∗ D') (D' ∗ D') := (same (emp_sep _)).then' (copy _)
  have own : Entails ((T ∗ D') ∗ I ∗ K ∗ dead C s.bound) (it.own (mut_model a.name x)) :=
    (frame (tracking_model a.name z.referent x) back).then' (laws.closes a.name x)
  have pack : Entails ((emp ∗ D') ∗ (I ∗ K ∗ T) ∗ dead C s.bound)
      (it.own (mut_model a.name x) ∗ ends_as S (current z) (fun _ => mut_model a.name x)) :=
    (frame dup (entails_refl _)).then' ((same (by ac_rfl)).then' (frame own observe))
  exact ⟨mut_model a.name x,pack u r ⟨d,y,j,p,f⟩⟩

/-- The shared interpretation has its ordinary lifetime restriction law. -/
def SharedIncluded (setting : Setting (space C)) (t : ReferenceType (space C)) :=
  ∀ α β x, Entails (included setting α β ∗ t.shared β x) (t.shared α x)

theorem shorten (laws : Borrows M S it) (restrict : SharedIncluded S it)
    {a : Access} {v : Later} {x : Model} (o : Opening σ a)
    : Transfer S (key b S s a E L σ o v ∗ it.target.lent (a.lifetime ++ α) x)
        (key b S s a E L σ o v ∗ flent_referent it α (mut_model a.name x)) := by
  let I := included S it.lifetime a.lifetime
  let W := way_out M S it σ a o.token
  let H := tools S E (halved o.token)
  let G := fguard M S E (behind s a).bound (marks L).exact.guard ∗
    Typing.foreseen S (behind s a) v
  have dup : Entails (H ∗ W ∗ G) ((H ∗ W ∗ G) ∗ I) :=
    (frame (entails_refl H) (frame (way_out_lasts interpret D m contracts it σ a o)
      (entails_refl G))).then' (same (by unfold W I; ac_rfl))
  have lend : Entails (I ∗ it.target.lent (a.lifetime ++ α) x)
      (flent_referent it α (mut_model a.name x)) := by
    have le : meet α it.lifetime ⊑ it.lifetime := by
      rw [meet_eq_append]; exact fun _ h => List.mem_append.mpr (.inr h)
    have within : meet α it.lifetime ⊑ α := by
      rw [meet_eq_append]; exact fun _ h => List.mem_append.mpr (.inl h)
    apply (frame ((included_shorter a.lifetime le).then' (included_both _ within)) (laws.lends _ _)).then'
    exact fun u r p => ⟨rfl,restrict _ _ x u r p⟩
  exact pure_step ((frame dup (entails_refl _)).then' ((same (sep_assoc _ _ _)).then'
    (frame (entails_refl _) lend)))

theorem stored_access (laws : Borrows M S it) (restrict : SharedIncluded S it)
    : AccessRules b S (coded interpret D m contracts) where
  begin_borrow := fun use free => open_any it laws _ use free
  unpark := fun use fit => open_parked it _ use fit
  close := fun o _ => reference_rejoin it laws o
  park := fun o atoms code back => park_again it o atoms code back
  later := reference_returns it laws
  shorten := fun o => shorten it laws restrict o

theorem stored_referring (laws : Borrows M S it) (restrict : SharedIncluded S it)
    {ϝ : Lifetime} {form : Form it.target} (child : Holder S ϝ form)
    (le : ϝ ⊑ it.lifetime)
    (store : ∀ s z, coded interpret D m contracts s z (referent b S form s z))
    : Holder S ϝ (borrowing_form M S it form) :=
  referring_with (loan_rules_of_recovery (recovery interpret m)).toRules
    (stored_access it laws restrict) child le store

end Rattle.Typing.Holders.Stored
