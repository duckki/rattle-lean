-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/typing/src/Holders/Reference.antt
-- Reference: rattle/logic/types/src/Stored/Borrows.antt
-- Reference: rattle/logic/types/src/Tracking.antt
-- Reference: rattle/logic/typing/src/Values.antt
module

public import Rattle.Logic.Typing.Holders.Stored.Inclusion

@[expose] public section
namespace Rattle.Typing.Holders.Stored
open Rattle.Assertions Rattle.Triples.State Rattle.Ownership Rattle.Ownership.Stored
variable {C : Type} {interpret : C → Pred C} {m : RunClaims} {κ α β : Lifetime}
  {P Q X : Pred C} {D : Language.Declarations} {contracts : Contracts C}
  {E : Atoms} {L : Loans} {s : Scope} {σ : Token}

local notation "B" => borrow_world interpret m
local notation "S" => setting interpret D m contracts
local notation "M" => stored_model interpret D m contracts

private theorem with_extended (h : σ.lifetime ⊑ κ)
    (step
      : ∀ τ : Token,
          τ.lifetime ⊑ β
          → τ.lifetime ⊑ σ.lifetime
          → Update B
              (live C (halved τ)
                ∗ live C (halved τ)
                ∗ step_to B (live C τ) (live C σ)
                ∗ included S κ β
                ∗ P)
              Q)
    : Update B (live C σ ∗ included S κ β ∗ P) Q := by
  let I := included S κ β
  have ready : Entails (live C σ ∗ I ∗ P) ((I ∗ live C σ) ∗ I ∗ P) :=
    (frame (entails_refl _) (frame (included_twice interpret D m contracts κ β)
      (entails_refl _))).then' (same (by unfold I; ac_rfl))
  apply (((extend (interpret := interpret) (D := D) (contracts := contracts) β σ h).keep
    (I ∗ P)).pre ready).seq
  rintro v r ⟨w,b,j,world,x,y,k,⟨τ,⟨reach,le⟩,t⟩,p⟩
  have split := frame (alive_split (C := C) τ) (entails_refl (step_to B (live C τ) (live C σ)))
  have use := (step τ reach le).pre ((frame split (entails_refl (I ∗ P))).then'
    (same (by unfold I; ac_rfl)))
  exact use v r ⟨w,b,j,world,x,y,k,t,p⟩

def note (C : Type) (γ : Nat) :=
  someA (var C .notes γ (.half .whole))

private theorem tracking_note (γ : Nat) (v : Later)
    : Entails (ftracking M S γ v) (note C γ) := by
  rintro u r ⟨names,f,h⟩
  exact ⟨.follows_names names f,discard u r h⟩

private theorem tracks_note (γ : Nat) (x : Model)
    : Entails (tracks M S γ x) (note C γ) := by
  rintro u r ⟨e,h⟩
  exact ⟨e,discard u r h⟩

private theorem foreseen_model (s : Scope) (x : Model)
    : Update B emp (Typing.foreseen S s (fun _ => x)) := by
  let v : Later := fun _ => x
  let F := Formula.some_model (C := C) fun n => .both .truth (.observed (fun π => v π = n))
  have refl' : Entails emp (ends_as S v v) :=
    fun _ _ _ => ⟨[],⟨trivial,fun _ _ => rfl⟩,trivial⟩
  have present : Entails emp (mean interpret F) :=
    fun u r p => ⟨x,r,_,(space C).right_unit _,trivial,refl' u _ p⟩
  apply ((on_loans (make_loan s.age s.bound F)).pre present).map
  rw [sep_comm]
  apply discard.then'
  intro u r h
  exact ⟨v,⟨[],fun _ => x,fun _ => rfl,fun _ _ _ => rfl⟩,_,r,
    (space C).comm ((space C).right_unit _),refl' u _ trivial,F,rfl,h⟩

variable (it : ReferenceType (space C))
local notation "b" => it.view M S

theorem open_parked (z : Parked) (use : σ.lifetime ⊑ it.lifetime)
    (fit : Fits z.atoms z.loans E L)
    : Transfer S (tools S E σ ∗ at_rest M S it s z P)
        (opened b S s z.access E L σ z.referent P) := by
  apply transfer_iff.mpr
  apply on_borrows emp
  let a := z.access
  let inner := behind s a
  let X := fborrowed M S it.target a.name
  let Y := fcontents M S s z P
  let K := parked interpret a.age inner.bound a.lifetime X Y
  let G := fguard M S E inner.bound (marks L).exact.guard
  let N := note C a.name
  let T := ftracking M S a.name z.referent
  let V := Typing.foreseen S inner z.referent
  let A := all_dead S E.ended
  let I := included S it.lifetime a.lifetime
  have prep : Entails (tools S E σ ∗ at_rest M S it s z P)
      (live C σ ∗ I ∗ K ∗ A ∗ T ∗ V) := by
    change Entails ((live C σ ∗ A) ∗ I ∗ K ∗ T ∗ V) _
    exact same (by ac_rfl)
  apply Update.pre _ prep
  apply with_extended use
  intro τ reach le
  let o : Opening σ a := ⟨τ,reach,le⟩
  let H := live C (halved τ)
  let J := step_to B (live C τ) (live C σ)
  let O := owed interpret a.age a.lifetime X (halved τ)
  have unpack : Entails Y (G ∗ P ∗ N) :=
    frame (guard_fits M S z.atoms E inner.bound (marks z.loans) (marks L) (fit.at_path []))
      (frame (entails_refl _) (tracking_note _ _))
  have take : Update B (K ∗ H) (O ∗ G ∗ P ∗ N) :=
    (on_loans (unpark a.age inner.bound X Y (halved τ) reach)).map
      (frame (entails_refl O) unpack)
  have step := (take.keep (H ∗ J ∗ I ∗ A ∗ T ∗ V)).map
    (frame (entails_refl _) (frame (entails_refl _) (frame (entails_refl _)
      (frame (entails_refl _) (frame (entails_refl _)
        (frame (tracking_note (interpret := interpret) (m := m) (D := D)
          (contracts := contracts) a.name z.referent) (entails_refl _)))))))
  apply (step.pre (same (by unfold H J I; ac_rfl))).map
  have pack : Entails (((H ∗ A) ∗ ((I ∗ O ∗ (N ∗ N) ∗ J) ∗ G ∗ V)) ∗ P)
      (opened b S s z.access E L σ z.referent P) := fun _ _ h => ⟨o,h⟩
  exact (same (by unfold N; ac_rfl)).then' pack

theorem open_full (laws : Borrows M S it) (γ : Nat) (x : Model)
    (use : σ.lifetime ⊑ it.lifetime) (free : IsUnguarded L)
    : Transfer S (tools S E σ ∗ it.own (mut_model γ x))
        (someA
          fun a : Access =>
            given (a.name = γ)
              (opened b S s a E L σ (fun _ => x) (it.target.full x))) := by
  apply transfer_iff.mpr
  apply on_borrows emp
  let A := all_dead S E.ended
  let T := tracks M S γ x
  let X := fborrowed M S it.target γ
  let N := note C γ
  let V := fun a => Typing.foreseen S (behind s a) (fun _ => x)
  have initial : Entails (tools S E σ ∗ it.own (mut_model γ x))
      (borrow interpret S it.lifetime X ∗ live C σ ∗ T ∗ A) := by
    apply (frame (entails_refl _) (laws.opens γ x)).then'
    change Entails ((live C σ ∗ A) ∗ T ∗ borrow interpret S it.lifetime X) _
    exact same (by ac_rfl)
  apply Update.pre _ initial
  rintro u r ⟨w,d,j,world,y,t,k,⟨F,eq,β,loan'⟩,rest⟩
  let I := included S it.lifetime β
  have arrange : Entails ((I ∗ loan β F) ∗ live C σ ∗ T ∗ A)
      (live C σ ∗ I ∗ loan β F ∗ T ∗ A) := same (by ac_rfl)
  apply with_extended (interpret := interpret) (m := m) (D := D) (contracts := contracts)
    (β := β) (P := loan β F ∗ T ∗ A) use _ u r
    ⟨w,d,j,world,arrange u d ⟨y,t,k,loan',rest⟩⟩
  intro τ reach le
  let H := live C (halved τ)
  let J := step_to B (live C τ) (live C σ)
  let O := fun age => owed interpret age β X (halved τ)
  have take : Update B (loan β F ∗ H) (someA O ∗ X) := by
    unfold O
    rw [← show mean interpret F = X from eq]
    exact on_loans (loan_open (halved τ) F reach)
  have body : Entails (X ∗ T) (it.target.full x ∗ N ∗ N) :=
    (borrowed_at interpret D m contracts it γ x).then'
      (frame (entails_refl _) (frame (tracks_note _ _) (tracks_note _ _)))
  have prepare : Update B (H ∗ H ∗ J ∗ I ∗ loan β F ∗ T ∗ A)
      (someA O ∗ (it.target.full x ∗ N ∗ N) ∗ H ∗ J ∗ I ∗ A) := by
    apply ((take.keep (T ∗ H ∗ J ∗ I ∗ A)).pre (same (by ac_rfl))).map
    rw [sep_assoc,← sep_assoc X]
    exact frame (entails_refl _) (frame body (entails_refl _))
  apply prepare.seq
  rintro u r ⟨w,d,j,world,y,t,k,⟨age,owed'⟩,rest⟩
  let a : Access := ⟨γ,β,age⟩
  let o : Opening σ a := ⟨τ,reach,le⟩
  let R := O age ∗ (it.target.full x ∗ N ∗ N) ∗ H ∗ J ∗ I ∗ A
  have acquire : Update B R (V a ∗ R) := by
    have h := (foreseen_model (interpret := interpret) (D := D) (contracts := contracts)
      (m := m) (behind s a) x).keep R
    rw [sep_comm emp,sep_emp] at h
    exact h
  apply acquire.map _ u r ⟨w,d,j,world,y,t,k,owed',rest⟩
  have guard : fguard M S E (behind s a).bound (marks L).exact.guard = emp := by
    have no : (marks L).exact.guard.isSome = false := (free.at_path [] trivial).1
    cases e : (marks L).exact.guard with
    | none => rfl
    | some => rw [e] at no; contradiction
  have pack : Entails (((H ∗ A) ∗ (I ∗ O age ∗ (N ∗ N) ∗ J) ∗ V a) ∗ it.target.full x)
      (opened b S s a E L σ (fun _ => x) (it.target.full x)) := by
    intro v p h
    refine ⟨o,?_⟩
    change (((H ∗ A) ∗ (I ∗ O age ∗ (N ∗ N) ∗ J) ∗
      fguard M S E (behind s a).bound (marks L).exact.guard ∗ V a) ∗ it.target.full x).holds v p
    rw [guard,sep_comm emp,sep_emp]; exact h
  exact ((same (by unfold R; ac_rfl)).then' pack).then' fun _ _ h => ⟨a,rfl,h⟩

theorem open_any (laws : Borrows M S it) (x : Model)
    (use : σ.lifetime ⊑ it.lifetime) (free : IsUnguarded L)
    : Transfer S (tools S E σ ∗ it.own x)
        (someA
          fun a : Access =>
            someA
              fun y =>
                given (x = mut_model a.name y)
                  (opened b S s a E L σ (fun _ => y) (it.target.full y))) := by
  have shape : Entails (it.own x) (given (IsMut x) (it.own x)) :=
    fun u r p => ⟨(laws.shape x u r p).choose,p⟩
  apply then_step (pure_step (frame (entails_refl _) shape))
  rw [sep_comm]
  apply cases_left
  intro eq
  rw [sep_comm,show x = _ from eq]
  apply finish (open_full (s := s) it laws _ _ use free)
  rintro _ _ ⟨a,e,h⟩
  exact ⟨a,_,congrArg (fun i => mut_model i (mut_now x)) e.symm,h⟩

-- Reset the two halves only after their common note has been identified.
private theorem reset_note (γ : Nat) (e : Note)
    : Update B (note C γ ∗ note C γ)
        (var C .notes γ (.half .whole) e ∗ var C .notes γ (.half .whole) e) := by
  let N := var C .notes γ (.half .whole)
  rintro v r ⟨w,d,j,world,x,y,k,⟨f,h⟩,g,t⟩
  obtain ⟨_,eq,_⟩ := (k Table.notes γ 0 0).sub (h γ 0 0) (t γ 0 0)
  simp only [Ghost.fragment,ite_true] at eq
  have same : f = g := by cases eq; rfl
  subst g
  have join : Entails (N f ∗ N f) (var C .notes γ .whole f) := by
    apply Ghost.combine
    intro i _ _
    by_cases e : i = γ <;> simp [e] <;> first | exact .in_halves _ _ | exact .to_first _
  have write : Entails (var C .notes γ .whole f) (upd (var C .notes γ .whole e)) := by
    apply Ghost.change
    intro i _ _
    by_cases e : i = γ <;> simp [e] <;> first | exact .becomes _ _ | exact .stays _
  have split : Entails (var C .notes γ .whole e) (N e ∗ N e) := by
    apply Ghost.split
    intro i _ _
    by_cases e : i = γ <;> simp [e] <;> first | exact .in_halves _ _ | exact .to_first _
  have use : Update B (N f ∗ N f) (N e ∗ N e) := by
    unfold Update
    rw [sep_comm B,sep_comm B]
    exact upd_frame (join.then' (upd_then write (preserve split)))
  exact use v r ⟨w,d,j,world,x,y,k,h,t⟩

theorem tracks_value (γ : Nat) (x : Model)
    : Entails (var C .notes γ (.half .whole) (.value_is x)) (tracks M S γ x) :=
  fun _ r h =>
    ⟨.value_is x,r,_,(space C).right_unit _,h,[],⟨trivial,fun _ _ => rfl⟩,trivial⟩

theorem as_borrow
    : Entails (included S κ β ∗ receipt interpret β P) (borrow interpret S κ P) := by
  rintro v r ⟨a,d,j,h,F,eq,p⟩
  exact ⟨F,eq,β,a,d,j,h,p⟩

theorem restore (τ : Token)
    : Update B ((live C (halved τ) ∗ live C (halved τ)) ∗ step_to B (live C τ) (live C σ))
        (live C σ) :=
  resuming.pre ((frame (alive_join τ) (entails_refl _)).then' (same (sep_comm _ _)))

theorem reference_rejoin (laws : Borrows M S it) {a : Access} {v : Later} {x : Model}
    (o : Opening σ a)
    : Transfer S (key b S s a E L σ o v ∗ it.target.full x ∗ ends_as S v (fun _ => x))
        (tools S E σ ∗ it.own (mut_model a.name x) ∗ ends_as S v (fun _ => x)) := by
  apply transfer_iff.mpr
  apply on_borrows emp
  let A := all_dead S E.ended
  let I := included S it.lifetime a.lifetime
  let X := fborrowed M S it.target a.name
  let N := note C a.name
  let T := tracks M S a.name x
  let H := live C (halved o.token)
  let J := step_to B (live C o.token) (live C σ)
  let O := owed interpret a.age a.lifetime X (halved o.token)
  let D' := ends_as S v (fun _ => x)
  let F := it.target.full x
  have unpack : Entails (key b S s a E L σ o v) ((H ∗ A) ∗ I ∗ O ∗ (N ∗ N) ∗ J) :=
    frame (entails_refl _) discard
  have track : Update B (N ∗ N) (T ∗ T) :=
    (reset_note a.name (.value_is x)).map (frame (tracks_value _ _) (tracks_value _ _))
  have pack : Entails (F ∗ T) X := fun _ _ g => ⟨x,g⟩
  have close : Update B ((N ∗ N) ∗ F ∗ O) (T ∗ receipt interpret a.lifetime X ∗ H) := by
    have pay : Update B (O ∗ F ∗ T) (receipt interpret a.lifetime X ∗ H) :=
      (on_loans (loan_close a.age a.lifetime X (halved o.token))).pre
        (frame (entails_refl O) pack)
    exact (track.keep (F ∗ O)).seq
      (((Update.pure (entails_refl T)).both pay).pre (same (by ac_rfl)))
  have own : Entails (T ∗ I ∗ receipt interpret a.lifetime X) (it.own (mut_model a.name x)) :=
    (frame (entails_refl T) as_borrow).then' (laws.closes a.name x)
  let R := H ∗ A ∗ I ∗ J ∗ D'
  have start : Entails (key b S s a E L σ o v ∗ F ∗ D') (((N ∗ N) ∗ F ∗ O) ∗ R) :=
    (frame unpack (entails_refl _)).then' (same (by unfold R; ac_rfl))
  apply ((close.keep R).pre start).seq
  have finish := (restore (interpret := interpret) (m := m) (σ := σ) o.token).keep
    (A ∗ (T ∗ I ∗ receipt interpret a.lifetime X) ∗ D')
  apply (finish.pre (same (by unfold R H J; ac_rfl))).map
  rw [← sep_assoc]
  exact frame (entails_refl _) (frame own (entails_refl _))

theorem tracking_model (γ : Nat) (v : Later) (x : Model)
    : Entails (ftracking M S γ v ∗ ends_as S v (fun _ => x)) (tracks M S γ x) := by
  rintro u r ⟨a,d,j,⟨names,f,y,t,k,n,p⟩,q⟩
  obtain ⟨s,l,g⟩ := (space C).assoc k j
  exact ⟨.follows_names names f,y,s,g,n,both
    (p := fun π => v π = f (names.map π)) (q := fun π => v π = x)
    (fun _ h e => e.symm.trans h) u s ⟨t,d,l,p,q⟩⟩

theorem start_tracking (γ : Nat) (s : Scope) (v : Later)
    : Update B ((note C γ ∗ note C γ) ∗ Typing.foreseen S s v)
        ((ftracking M S γ v ∗ ftracking M S γ v) ∗ Typing.foreseen S s v) := by
  rintro u r ⟨w,d,j,world,a,t,k,notes,f,h,body⟩
  obtain ⟨names,g,eq,later⟩ := h
  let e := Note.follows_names names g
  let E := ends_as S v f
  let Y := (S).lender s.age s.bound (has_model S v)
  have dup : Entails E ((E ∗ E) ∗ E) := (copy _).then' (frame (copy _) (entails_refl _))
  have prep : Entails (E ∗ Y) ((E ∗ E) ∗ Typing.foreseen S s v) := by
    apply (frame dup (entails_refl _)).then'
    rw [sep_assoc (E ∗ E)]
    exact frame (entails_refl _) (fun _ _ p => ⟨f,⟨names,g,eq,later⟩,p⟩)
  have pack : Entails (var C .notes γ (.half .whole) e ∗ E) (ftracking M S γ v) := by
    intro _ _ p
    refine ⟨names,g,?_⟩
    have e' : f = fun π => g (names.map π) := funext eq
    unfold E at p
    rw [e'] at p
    exact p
  have step := (reset_note (interpret := interpret) (m := m) γ e).both (Update.pure prep)
  exact step.map ((same (by ac_rfl)).then' (frame (frame pack pack) (entails_refl _))) u r
    ⟨w,d,j,world,a,t,k,notes,body⟩

end Rattle.Typing.Holders.Stored
