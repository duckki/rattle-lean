-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/types/src/Stored/Inclusion.antt
-- Reference: rattle/logic/assertions/src/Derived.antt
-- Reference: rattle/logic/sep/src/Script.antt
module

public import Rattle.Logic.Typing.Holders.Stored.Loans

@[expose] public section
namespace Rattle.Typing.Holders.Stored
open Rattle.Assertions Rattle.Triples.State Rattle.Ownership Rattle.Ownership.Stored
variable {C : Type} {interpret : C → Pred C} {m : RunClaims} {κ α β : Lifetime}
  {τ σ : Token} {P Q X W : Pred C} {D : Language.Declarations} {contracts : Contracts C}

local notation "L" => loan_world interpret m
local notation "B" => borrow_world interpret m
local notation "S" => setting interpret D m contracts

structure Fractional (interpret : C → Pred C) (Φ : Share → Formula C) : Prop where
  split
    : ∀ r,
        Entails (mean interpret (Φ r))
          (mean interpret (Φ (.half r)) ∗ mean interpret (Φ (.half r)))
  join
    : ∀ r,
        Entails (mean interpret (Φ (.half r)) ∗ mean interpret (Φ (.half r)))
          (mean interpret (Φ r))

def some_loan (κ : Lifetime) (Φ : Share → Formula C) :=
  someA fun r => loan κ (Φ r)

variable {Φ : Share → Formula C}

private theorem halve_loan (τ : Token) (laws : Fractional interpret Φ)
    (h : τ.lifetime ⊑ κ)
    : Update L (some_loan κ Φ ∗ live C τ) (some_loan κ Φ ∗ some_loan κ Φ ∗ live C τ) := by
  rintro v r ⟨w,b,j,world,x,y,k,⟨s,handle⟩,token⟩
  apply (loan_open (interpret := interpret) (m := m) τ (Φ s) h).seq _ v r
    ⟨w,b,j,world,x,y,k,handle,token⟩
  rintro v r ⟨w,b,j,world,x,y,k,⟨age,owed'⟩,g⟩
  let F := Φ (.half s)
  let H := loan κ F
  let O := owed interpret age κ (mean interpret (Φ s)) τ
  let R := lender_for (age+1) κ F
  have issue := make_loan (interpret := interpret) (m := m) (age+1) κ F
  have pair : Update L (O ∗ mean interpret (Φ s)) ((O ∗ R ∗ R) ∗ H ∗ H) :=
    ((Update.pure (entails_refl O)).both ((issue.both issue).pre (laws.split s))).map
      (same (by unfold R H; ac_rfl))
  have wait : Entails R (eventually interpret (age+1) κ (mean interpret F)) :=
    lender_waits F
  have back := (frame wait wait).then' (later (laws.join s))
  have close : Update L (O ∗ R ∗ R) (live C τ) :=
    ((loan_close_late age (mean interpret (Φ s)) τ (fun _ => id : κ ⊑ κ)).pre
      (frame (entails_refl _) back)).map ((same (sep_comm _ _)).then' discard)
  have hide : Entails H (some_loan κ Φ) := fun _ _ p => ⟨.half s,p⟩
  exact (pair.seq (close.keep _)).map
    ((same (by ac_rfl)).then' (frame hide (frame hide (entails_refl _)))) v r
    ⟨w,b,j,world,x,y,k,owed',g⟩

-- Run the update at the view in the registry. Only the new share and
-- the caller's token may depend on the current view.
theorem at_old_view {F : Pred C} (τ : Token) (V : Machine.View) (obj : Objective W)
    (input : Objective F)
    (step
      : ∀ q,
          Update W (P ∗ F ∗ token_alive C τ.lifetime q)
            (P ∗ Q ∗ token_alive C τ.lifetime q))
    : Update W (at_view P V ∗ seen V ∗ F ∗ live C τ) (at_view P V ∗ Q ∗ live C τ) := by
  rintro v r ⟨w,b,j,world,a,d,k,p,c,y,l,seen',e,t,j',i,alive⟩
  obtain ⟨q,f⟩ := alive_anywhere (C := C) τ V v t alive
  let A := token_alive C τ.lifetime q
  let R := wand A (live C τ)
  have old := Update.atView obj V (step q)
  rw [at_sep,at_sep F,at_sep,at_sep Q] at old
  have acquire : Entails (at_view Q V ∗ at_view A V ∗ seen V) (Q ∗ A) := by
    rintro _ _ ⟨u,d,j',g,s,y,l',x,grow⟩
    exact ⟨u,d,j',Q.mono grow ((space C).right_unit _) g,A.mono grow l' x⟩
  have restore : Entails ((Q ∗ A) ∗ R) (Q ∗ live C τ) := by
    rw [sep_assoc,sep_comm A]; exact frame (entails_refl _) apply_wand
  have done : Entails (at_view P V ∗ (at_view Q V ∗ at_view A V ∗ seen V) ∗ R)
      (at_view P V ∗ Q ∗ live C τ) :=
    frame (entails_refl _) ((frame acquire (entails_refl R)).then' restore)
  have use : Update W (at_view P V ∗ seen V ∗ at_view F V ∗ at_view A V ∗ R) (at_view P V ∗ Q ∗ live C τ) :=
    ((old.keep (seen V ∗ R)).pre (same (by unfold A; ac_rfl))).map
      ((same (by unfold A; ac_rfl)).then' done)
  exact use v r ⟨w,b,j,world,a,d,k,p,c,y,l,seen',e,t,j',input v V _ i,f⟩

theorem carve (τ : Token) (laws : Fractional interpret Φ) (h : τ.lifetime ⊑ κ)
    : Update B (fractured_loan C κ Φ ∗ live C τ) (some_loan κ Φ ∗ live C τ) := by
  let T := slots C .fractions fraction_slot emp
  change Entails ((L ∗ someA T) ∗ _) (upd ((L ∗ someA T) ∗ _))
  rw [sep_assoc,sep_assoc]
  rintro v r ⟨w,b,j,world,a,d,k,⟨n,table⟩,x,t,l,⟨i,V,entry'⟩,token⟩
  let E := entry C .fractions i (κ,Φ,V)
  let F := at_view (some_loan κ Φ) V
  obtain ⟨R,get,put⟩ := remove_row (C := C) (t := .fractions)
    fraction_slot n i (κ,Φ,V)
  have take : Update L (F ∗ seen V ∗ live C τ) (F ∗ some_loan κ Φ ∗ live C τ) := by
    have use := at_old_view (F := emp) (P := some_loan κ Φ) (Q := some_loan κ Φ) τ V
      (loan_world_objective interpret m) (fun _ _ _ _ => trivial)
      (fun q => (halve_loan ⟨τ.lifetime,q⟩ laws h).pre (same (by rw [emp_sep])))
    rw [emp_sep] at use
    exact use
  have start : Entails (T n ∗ (E ∗ seen V) ∗ live C τ) (R ∗ F ∗ seen V ∗ live C τ) := by
    rw [sep_assoc E,← sep_assoc,← sep_assoc R]
    exact frame get (entails_refl _)
  have finish : Entails (R ∗ F) (someA T) :=
    (put.then' discard).then' fun _ _ g => ⟨n,g⟩
  have use : Update L (T n ∗ (E ∗ seen V) ∗ live C τ) (someA T ∗ some_loan κ Φ ∗ live C τ) :=
    ((take.keep R).pre (start.then' (same (by ac_rfl)))).map
      ((same (by ac_rfl)).then' (frame finish (entails_refl _)))
  exact use v r ⟨w,b,j,world,a,d,k,table,x,t,l,entry',token⟩

theorem fracture_loan (κ : Lifetime) (Φ : Share → Formula C) (q : Share)
    : Update B (loan κ (Φ q)) (fractured_loan C κ Φ) := by
  let T := slots C .fractions fraction_slot emp
  change Entails ((L ∗ someA T) ∗ _) (upd ((L ∗ someA T) ∗ _))
  rw [sep_assoc,sep_assoc]
  rintro v r ⟨w,b,j,world,a,d,k,⟨n,table⟩,p⟩
  have add := register (C := C) (t := .fractions) fraction_slot n (κ,Φ,v)
  have next : Entails ((T n ∗ at_view (some_loan κ Φ) v) ∗ seen v)
      (upd (someA T ∗ fractured_loan C κ Φ)) := by
    apply upd_then (upd_frame add)
    apply preserve
    rw [sep_assoc]
    rintro u _ ⟨x,y,l,g,h⟩
    exact ⟨x,y,l,⟨n+1,g⟩,n,v,h⟩
  rw [sep_comm L]
  exact upd_frame next v r
    ⟨
      b,
      w,(space C).comm j,
      ⟨b,_,(space C).right_unit _,⟨a,d,k,table,q,p⟩,fun _ => id⟩,
      world
    ⟩

theorem included_statically (le : κ ⊑ β) : Entails emp (included S κ β) :=
  fun _ _ _ => ⟨[],le,trivial⟩

private theorem by_shorter (rs : List Nat) (le : α ⊑ κ)
    : Entails (included_by S rs κ β) (included_by S rs α β) := by
  induction rs generalizing κ α with
  | nil => exact fun _ _ ⟨h,_⟩ => ⟨fun _ e => le _ (h _ e),trivial⟩
  | cons i rs ih =>
      have step : Entails (propped C κ i) (propped C α i) :=
        fun _ _ ⟨τ,q,h,z⟩ => ⟨τ,q,fun _ e => le _ (h _ e),z⟩
      exact frame step (ih (fun j e => List.mem_cons.mpr ((List.mem_cons.mp e).imp_right (le j))))

theorem included_shorter (β : Lifetime) (le : α ⊑ κ)
    : Entails (included S κ β) (included S α β) := by
  rintro u r ⟨rs,h⟩
  exact ⟨rs,by_shorter rs le u r h⟩

theorem included_trans (κ β γ : Lifetime)
    : Entails (included S κ β ∗ included S β γ) (included S κ γ) := by
  have walk (rs : List Nat) (δ : Lifetime)
      : Entails (included_by S rs δ β ∗ included S β γ) (included S δ γ) := by
    induction rs generalizing δ with
    | nil =>
        rintro u r ⟨x,y,j,⟨le,_⟩,rest,h⟩
        exact ⟨rest,(included_by S rest δ γ).mono (fun _ => id) ((space C).comm j)
          (by_shorter (β := γ) rest le u y h)⟩
    | cons i rs ih =>
        rw [included_by,sep_assoc]
        apply (frame (entails_refl _) (ih (i::δ))).then'
        rintro _ _ ⟨x,y,j,step,rest,h⟩
        exact ⟨i::rest,x,y,j,step,h⟩
  rintro u r ⟨x,y,j,⟨rs,a⟩,d⟩
  exact walk rs κ u r ⟨x,y,j,a,d⟩

private theorem by_meet (rs : List Nat) (le : κ ⊑ α)
    : Entails (included_by S rs κ β) (included_by S rs κ (meet α β)) := by
  rw [meet_eq_append]
  induction rs generalizing κ with
  | nil =>
      rintro _ _ ⟨h,_⟩
      exact ⟨fun i e => (List.mem_append.mp e).elim (le i) (h i),trivial⟩
  | cons i rs ih =>
      exact frame (entails_refl _) (ih (fun j e => List.mem_cons_of_mem _ (le j e)))

theorem included_meet (κ β : Lifetime)
    : Entails (included S κ β) (included S κ (meet κ β)) := by
  rintro u r ⟨rs,h⟩
  exact ⟨rs,by_meet rs (fun _ => id) u r h⟩

-- The static right-hand inclusion can be combined without consuming
-- an extra token. This also handles permuting the two lifetimes.
theorem included_both (β : Lifetime) (le : κ ⊑ α)
    : Entails (included S κ β) (included S κ (β ++ α)) := by
  have perm : meet κ β ⊑ β ++ α := by
    rw [meet_eq_append]
    intro i e
    exact List.mem_append.mpr ((List.mem_append.mp e).elim Or.inr (fun g => .inl (le _ g)))
  apply (included_meet κ β).then'
  refine Entails.then' ?_ (included_trans κ (meet κ β) (β ++ α))
  exact (same (sep_emp _).symm).then' (frame (entails_refl _) (included_statically perm))

theorem lasts_as_long (Δ κ : Lifetime)
    : Entails (included S [] Δ) (included S κ (Δ ++ κ)) :=
  (included_shorter Δ (κ := []) (fun _ e => False.elim (List.not_mem_nil e))).then'
    (included_both Δ (fun _ => id))

theorem nothing_ends : Entails P (included S [] [] ∗ P) :=
  (same (emp_sep _).symm).then'
    (frame (included_statically (fun _ => id)) (entails_refl _))

theorem immortal_both (Δ Γ : Lifetime)
    : Entails (included S [] Γ ∗ included S [] Δ) (included S [] (Δ ++ Γ)) :=
  (frame (entails_refl _) (lasts_as_long Δ Γ)).then' (included_trans _ _ _)

theorem prop_up (κ : Lifetime) (a : Nat) (q : Portion)
    : Update B (loan κ (.alive a q)) (included S κ (a :: κ)) := by
  apply (fracture_loan κ (fun s => .alive a (share_of s q)) .whole).map
  intro _ r p
  exact ⟨[a],r,_,(space C).right_unit _,⟨κ,q,fun _ => id,p⟩,fun _ => id,trivial⟩

def step_to (W P Q : Pred C) := wand (W ∗ P) (upd (W ∗ Q))

theorem putting_off (h : Update W (P ∗ Q) X) : Entails P (step_to W Q X) := by
  intro v a p w g b r j rest
  have e : Entails (P ∗ W ∗ Q) (W ∗ P ∗ Q) := same (by ac_rfl)
  exact h w r (e w r ⟨a,b,j,P.mono g ((space C).right_unit _) p,rest⟩)

theorem resuming : Update W (step_to W P Q ∗ P) Q := by
  unfold Update
  exact (same (show W ∗ step_to W P Q ∗ P = step_to W P Q ∗ W ∗ P by ac_rfl)).then'
    apply_wand

def extended (W : Pred C) (τ : Token) (β : Lifetime) :=
  someA
    fun σ : Token =>
      given (σ.lifetime ⊑ β ∧ σ.lifetime ⊑ τ.lifetime)
        (live C σ ∗ step_to W (live C σ) (live C τ))

private theorem restore_atom (a : Nat) (q : Portion) (age : Nat) (α : Lifetime)
    (τ σ : Token)
    : Entails
        (step_to B (live C σ) (live C (with_atom a q (halved τ)))
          ∗ owed interpret age α (atom_alive C a q) (halved τ))
        (step_to B (live C σ) (live C τ)) := by
  let O := owed interpret age α (atom_alive C a q) (halved τ)
  let A := live C (halved τ)
  let T := step_to B (live C σ) (live C (with_atom a q (halved τ)))
  have resume : Update B (T ∗ live C σ) (atom_alive C a q ∗ A) := resuming
  have repay : Update B (O ∗ atom_alive C a q) A :=
    (on_loans (loan_close age α (atom_alive C a q) (halved τ))).map
      ((same (sep_comm _ _)).then' discard)
  apply putting_off
  exact ((resume.keep O).pre (same (by unfold T O; ac_rfl))).seq
    (((repay.keep A).pre (same (by ac_rfl))).map (alive_join τ))

private theorem extend_by (reasons : List Nat) (κ β : Lifetime) (τ : Token)
    (h : τ.lifetime ⊑ κ)
    : Update B (included_by S reasons κ β ∗ live C τ) (extended B τ β) := by
  induction reasons generalizing κ τ with
  | nil =>
      apply Update.pure
      rintro v r ⟨x,y,j,⟨le,_⟩,token⟩
      have back : Entails emp (step_to B (live C τ) (live C τ)) :=
        putting_off (.pure ((same (sep_comm _ _)).then' discard))
      exact ⟨τ,⟨fun i g => h i (le i g),fun _ => id⟩,y,x,(space C).comm j,token,back v x trivial⟩
  | cons a rest ih =>
      rintro v r ⟨w,b,j,world,x,t,k,⟨u,d,l,⟨α,q,le,frac⟩,more⟩,token⟩
      let Φ := fun s => Formula.alive (C := C) a (share_of s q)
      let R := included_by S rest (a :: κ) β
      have laws : Fractional interpret Φ :=
        ⟨fun s => split_portion a (share_of s q),fun s => merge_portion a (share_of s q)⟩
      have lasts : τ.lifetime ⊑ α := fun i g => h i (le i g)
      have cut := (carve (m := m) τ laws lasts).keep R
      rw [sep_assoc (fractured_loan ..),sep_comm (live C τ) R,← sep_assoc] at cut
      apply cut.seq _ v r ⟨w,b,j,world,x,t,k,⟨u,d,l,frac,more⟩,token⟩
      rintro v r ⟨w,b,j,world,x,d,k,⟨u,t,l,⟨s,loan'⟩,alive⟩,more⟩
      let p := share_of s q
      let wider := with_atom a p (halved τ)
      let A := live C (halved τ)
      let O := fun age => owed interpret age α (atom_alive C a p) (halved τ)
      have take : Update B ((loan α (Φ s) ∗ live C τ) ∗ R)
          (someA O ∗ R ∗ live C wider) := by
        have open' : Update B (loan α (Φ s) ∗ A) (someA O ∗ atom_alive C a p) :=
          on_loans (loan_open (halved τ) (Φ s) lasts)
        have prep := frame (frame (entails_refl (loan α (Φ s))) (alive_split (C := C) τ))
          (entails_refl R)
        change Update B _ (someA O ∗ R ∗ atom_alive C a p ∗ A)
        exact ((open'.keep (A ∗ R)).pre (prep.then' (same (by unfold A; ac_rfl)))).map (same (by ac_rfl))
      apply take.seq _ v r ⟨w,b,j,world,x,d,k,⟨u,t,l,loan',alive⟩,more⟩
      rintro v r ⟨w,b,j,world,x,d,k,⟨age,owed'⟩,next⟩
      have child : wider.lifetime ⊑ (a :: κ) := by
        intro i inside
        cases inside with
        | head => exact .head _
        | tail _ mem => exact .tail _ (h i mem)
      have finish : Entails (extended B wider β ∗ O age) (extended B τ β) := by
        rintro v r ⟨x,d,k,⟨σ,⟨reaches,extends'⟩,u,t,l,alive,back⟩,pay⟩
        obtain ⟨s,f,g⟩ := (space C).assoc l k
        exact ⟨σ,⟨reaches,fun i e => extends' i (.tail a e)⟩,u,s,g,alive,
          restore_atom a p age α τ σ v s ⟨t,d,f,back,pay⟩⟩
      exact ((ih (a::κ) wider child).keep (O age)).map finish v r
        ⟨w,b,j,world,d,x,(space C).comm k,next,owed'⟩

theorem extend (β : Lifetime) (τ : Token) (h : τ.lifetime ⊑ κ)
    : Update B (included S κ β ∗ live C τ) (extended B τ β) := by
  rintro v r ⟨w,b,j,world,x,y,k,⟨reasons,p⟩,t⟩
  exact extend_by (D := D) (contracts := contracts) reasons κ β τ h v r
    ⟨w,b,j,world,x,y,k,p,t⟩

end Rattle.Typing.Holders.Stored
