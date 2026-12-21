-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/types/src/Stored/Loans.antt
-- Reference: rattle/logic/ownership/src/Stored/Setting.antt
module

public import Rattle.Logic.Typing.Holders.Stored.Exchange
public import Rattle.Logic.Typing.Holders.Stored.Reference

@[expose] public section
namespace Rattle.Typing.Holders.Stored
open Rattle.Assertions Rattle.Triples.State Rattle.Ownership Rattle.Ownership.Stored
variable {C : Type} {P Q X : Pred C} {κ α : Lifetime} {interpret : C → Pred C}
  {m : RunClaims} {τ : Token} {age : Nat}

local notation "W" => loan_world interpret m

theorem acquire (F : Formula C) (z : Site) (x : Phase)
    : Entails (deposit interpret κ F z x ∗ seen (view_of x))
        (contents interpret κ F z x) := by
  rintro _ _ ⟨_,_,j,⟨_,_,k,p,_⟩,g⟩
  exact (contents interpret κ F z x).mono g j
    ((contents interpret κ F z x).mono (fun _ => id) k p)

-- Keep the syntactic handle for operations that must return this
-- precise formula, before passing to the interpreted holder interface.
def pledge_key (κ : Lifetime) (F : Formula C) (z : Site) (τ : Token) (u : Machine.View) :=
  (listed_as κ F z ∗ in_phase C z (.open_by (halved τ) u)) ∗ seen u ∗ live C (halved τ)

theorem pledge_handle (τ : Token) (F : Formula C) (z : Site) (x : Phase)
    (h : τ.lifetime ⊑ κ)
    : Update W ((listed_as κ F z ∗ in_phase C z x) ∗ live C τ)
        (someA (pledge_key κ F z τ) ∗ deposit interpret κ F z x) := by
  let H := fun p => listed_as κ F z ∗ in_phase C z p
  let D := deposit interpret κ F z
  let half := halved τ
  let Q := given (half.lifetime ⊑ κ) (live C half)
  have prep : Entails (live C τ) (Q ∗ live C half) :=
    (alive_split τ).then' (frame (fun _ _ g => ⟨h,g⟩) (entails_refl _))
  rintro v r ⟨w,b,j,world,a,t,k,handle,token⟩
  obtain ⟨u,data⟩ := (prep.then' (deposited half z Q h)) v t token
  have send := (exchange (interpret := interpret) (m := m) half F z x (.open_by half u) h).keep (seen u)
  have pack : Entails ((H (.open_by half u) ∗ seen u ∗ live C half) ∗ D x)
      (someA (pledge_key κ F z τ) ∗ D x) :=
    frame (fun _ _ g => ⟨u,g⟩) (entails_refl _)
  have step : Update W (H x ∗ D (.open_by half u) ∗ seen u ∗ live C half)
      (someA (pledge_key κ F z τ) ∗ D x) :=
    (send.pre (same (by unfold H D; ac_rfl))).map ((same (by unfold H D; ac_rfl)).then' pack)
  exact step v r ⟨w,b,j,world,a,t,k,handle,data⟩

private theorem pledge_token (τ : Token) (F : Formula C) (z : Site) (x : Phase)
    (h : τ.lifetime ⊑ κ)
    : Update W ((listed_as κ F z ∗ in_phase C z x) ∗ live C τ)
        (owed interpret z.age κ (mean interpret F) τ ∗ deposit interpret κ F z x) :=
  (pledge_handle τ F z x h).map
    (frame (fun _ _ ⟨u,g⟩ => ⟨F,z,u,⟨rfl,rfl,h⟩,g⟩) (entails_refl _))

-- The lent and parked phases can only be collected once their own
-- lifetime has ended. Recovery follows the dependencies of this slot.
theorem usable (κ : Lifetime) (F : Formula C) (z : Site) (x : Phase)
    : Update W (deposit interpret κ F z x ∗ ready C x) (mean interpret F) := by
  have get := acquire (interpret := interpret) (κ := κ) F z x
  have collect (α : Lifetime) := settle_pending (κ := α) (Q := mean interpret F)
    (returns_for interpret m (Rattle.Ownership.Stored.Before z.age z.index))
  cases x with
  | closed => exact .pure get
  | open_by => exact .pure (fun _ _ ⟨_,_,_,_,bad⟩ => False.elim bad)
  | lent_on α V =>
      rw [ready,sep_comm (dead C α),← sep_assoc]
      exact (collect α).pre (frame (get.then' fun _ _ ⟨_,p⟩ => p) (entails_refl _))
  | parked_on y α V =>
      rw [ready,sep_comm (dead C α),← sep_assoc]
      apply (collect α).pre (frame (get.then' _) (entails_refl _))
      rintro v r ⟨G,⟨_,back⟩,a,b,j,_,g⟩
      exact back v r ((mean interpret G).mono (fun _ => id) ((space C).comm j) g)

theorem loan_open (τ : Token) (F : Formula C) (le : τ.lifetime ⊑ κ)
    : Update W (loan κ F ∗ live C τ)
        ((someA fun age => owed interpret age κ (mean interpret F) τ)
          ∗ mean interpret F) := by
  rintro v r ⟨w,b,j,world,a,t,k,⟨z,x,data⟩,token⟩
  let O := owed interpret z.age κ (mean interpret F) τ
  have step := (pledge_token (m := m) (interpret := interpret) τ F z x le).keep (ready C x)
  rw [sep_assoc O] at step
  have use := step.seq ((Update.pure (entails_refl O)).both (usable κ F z x))
  have hide : Entails O (someA fun age => owed interpret age κ (mean interpret F) τ) :=
    fun _ _ h => ⟨z.age,h⟩
  rw [sep_assoc,sep_comm (live C τ),← sep_assoc] at use
  exact use.map (frame hide (entails_refl _)) v r ⟨w,b,j,world,a,t,k,data,token⟩

-- A semantic assertion may have multiple representations. The receipt
-- always retains the formula actually used in the registry.
def receipt (interpret : C → Pred C) (κ : Lifetime) (P : Pred C) :=
  someA fun F => given (mean interpret F = P) (loan κ F)

private def paid (interpret : C → Pred C) (age : Nat) (κ : Lifetime) (P : Pred C)
    (x : Machine.View → Phase) :=
  someA
    fun F =>
      someA
        fun z : Site =>
          someA
            fun v =>
              given (mean interpret F = P ∧ z.age = age)
                ((listed_as κ F z ∗ in_phase C z (x v)) ∗ seen v)

theorem settle_handle (F : Formula C) (z : Site) (u : Machine.View)
    (le : τ.lifetime ⊑ κ) (x : Machine.View → Phase) (Q : Pred C)
    (fits
      : ∀ v,
          Entails (at_view Q v ∗ Rattle.Ownership.Stored.foreseen C κ z v)
            (deposit interpret κ F z (x v)))
    : Update W (pledge_key κ F z τ u ∗ Q)
        ((someA fun v => (listed_as κ F z ∗ in_phase C z (x v)) ∗ seen v)
          ∗ live C τ) := by
  rintro v r ⟨w,b,j,world,t,q,k,h,g⟩
  let H := fun p => listed_as κ F z ∗ in_phase C z p
  let half := halved τ
  let old := Phase.open_by half u
  let D := deposit interpret κ F z
  have prep : Entails ((H old ∗ seen u ∗ live C half) ∗ Q)
      ((H old ∗ seen u) ∗ Q ∗ live C half) := same (by ac_rfl)
  obtain ⟨a,d,l,p,data⟩ := prep v b ⟨t,q,k,h,g⟩
  obtain ⟨V,ready⟩ := deposited half z Q le v d data
  have send := (exchange (interpret := interpret) (m := m) half F z old (x V) le).keep (seen u ∗ seen V)
  have put : Entails (H (x V) ∗ seen V) (someA fun v => H (x v) ∗ seen v) :=
    fun _ _ f => ⟨V,f⟩
  have get : Entails (D old ∗ seen u) (live C half) :=
    (acquire F z old).then' fun _ _ ⟨_,f⟩ => f
  have done := frame put ((frame get (entails_refl _)).then' (alive_join τ))
  have step : Update W ((H old ∗ seen u) ∗ D (x V) ∗ seen V ∗ live C half)
      ((someA fun v => H (x v) ∗ seen v) ∗ live C τ) :=
    (send.pre (same (by unfold H D; ac_rfl))).map ((same (by unfold H D; ac_rfl)).then' done)
  exact step v r ⟨w,b,j,world,a,d,l,p,frame (fits V)
    (entails_refl (seen V ∗ live C half)) v d ready⟩

private theorem settle_debt (x : Machine.View → Phase) (Q : Pred C)
    (fits
      : ∀ (F : Formula C) (z : Site) (u : Machine.View),
          mean interpret F = P
          → z.age = age
          → Entails (at_view Q u ∗ Rattle.Ownership.Stored.foreseen C κ z u)
              (deposit interpret κ F z (x u)))
    : Update W (owed interpret age κ P τ ∗ Q) (paid interpret age κ P x ∗ live C τ) := by
  rintro v r ⟨w,b,j,world,t,q,k,⟨F,z,u,⟨eq,bound,le⟩,h⟩,g⟩
  apply (settle_handle F z u le x Q (fun V => fits F z V eq bound)).map _
    v r ⟨w,b,j,world,t,q,k,h,g⟩
  exact frame (fun _ _ ⟨V,f⟩ => ⟨F,z,V,⟨eq,bound⟩,f⟩) (entails_refl _)

theorem loan_close (age : Nat) (κ : Lifetime) (P : Pred C) (τ : Token)
    : Update W (owed interpret age κ P τ ∗ P) (receipt interpret κ P ∗ live C τ) := by
  refine (settle_debt .closed P ?_).map (frame ?_ (entails_refl _))
  · rintro F z v rfl _
    exact entails_refl _
  · rintro _ _ ⟨F,z,v,⟨eq,_⟩,p⟩
    exact ⟨F,eq,z,.closed v,p⟩

theorem pending_mono {ok ok' : Site → Prop} (h : ∀ z, ok z → ok' z)
    : Entails (pending interpret ok κ Q) (pending interpret ok' κ Q) := by
  have move (b : Bundle C) : Entails (rights ok κ b) (rights ok' κ b) := by
    induction b with
    | no_loans => exact entails_refl _
    | one_side => exact fun _ _ ⟨α,z,⟨le,g⟩,p⟩ => ⟨α,z,⟨le,h z g⟩,p⟩
    | two_bundles _ _ ih jh => exact frame ih jh
  rintro v r ⟨b,l,t,k,x,y⟩
  exact ⟨b,l,t,k,move b v l x,y⟩

theorem eventually_both
    : Entails (eventually interpret age κ P ∗ eventually interpret age κ Q)
        (eventually interpret age κ (P ∗ Q)) :=
  later (entails_refl _)

theorem eventually_after (h : Entails (dead C κ ∗ P ∗ Q) (upd X))
    : Entails (eventually interpret age κ P ∗ Q) (eventually interpret age κ X) := by
  rintro u r ⟨a,d,j,⟨t,g⟩,q⟩
  let D' := dead C κ
  let R := returned interpret t
  let Resume := wand (D' ∗ R) (upd P)
  have prep : Entails ((Resume ∗ Q) ∗ D' ∗ R) ((Resume ∗ D' ∗ R) ∗ D' ∗ Q) :=
    (frame (entails_refl _) (frame copy_dead (entails_refl _))).then' (same (by unfold Resume D'; ac_rfl))
  have next : Entails (Resume ∗ Q) (wand (D' ∗ R) (upd X)) := by
    intro v y p w grow z s join f
    have run : Entails ((Resume ∗ D' ∗ R) ∗ D' ∗ Q) (upd (P ∗ D' ∗ Q)) :=
      upd_frame apply_wand
    exact (prep.then' (upd_then run ((same (by ac_rfl)).then' h)))
      w s ⟨y,z,join,(Resume ∗ Q).mono grow ((space C).right_unit _) p,f⟩
  refine ⟨t,?_⟩
  exact ((same (sep_assoc _ Resume Q)).then' (frame (entails_refl _) next)) u r
    ⟨a,d,j,g,q⟩

theorem eventually_then (h : Entails (dead C κ ∗ P ∗ Q) X)
    : Entails (eventually interpret age κ P ∗ Q) (eventually interpret age κ X) :=
  eventually_after (preserve h)

theorem eventually_mono (h : Entails P Q)
    : Entails (eventually interpret age κ P) (eventually interpret age κ Q) := by
  apply (same (sep_emp _).symm).then'
  apply eventually_then
  rw [sep_emp,sep_comm]
  exact discard.then' h

theorem eventually_younger {older : Nat} (le : age ≤ older)
    : Entails (eventually interpret older κ P) (eventually interpret age κ P) :=
  pending_mono (fun _ h => Nat.le_trans le h)

theorem eventually_longer (le : α ⊑ κ)
    : Entails (eventually interpret age α P) (eventually interpret age κ P) := by
  let ok := fun z : Site => age ≤ z.age
  have lift (t : Bundle C) : Entails (rights ok α t) (rights ok κ t) := by
    induction t with
    | no_loans => exact entails_refl _
    | one_side => exact fun _ _ ⟨β,z,⟨sub,g⟩,p⟩ => ⟨β,z,⟨fun _ h => sub _ (le _ h),g⟩,p⟩
    | two_bundles _ _ x y => exact frame x y
  rintro v r ⟨t,x,y,j,p,f⟩
  refine ⟨t,x,y,j,lift t v x p,?_⟩
  intro w grow a s k g
  exact f w grow a s k (frame (dead_shorter le) (entails_refl _) w a g)

theorem lender_waits (F : Formula C)
    : Entails (lender_for age κ F) (eventually interpret age κ (mean interpret F)) :=
  fun u r h =>
    waits (interpret := interpret) (age := age) (α := κ) (κ := κ)
      (P := mean interpret F) (fun _ => id) u r ⟨F,rfl,h⟩

private theorem older (z : Site) (eq : z.age = age)
    : Entails (eventually interpret (age + 1) α P)
        (pending interpret (Rattle.Ownership.Stored.Before z.age z.index) α P) :=
  pending_mono fun _ h => .inl (by omega)

theorem loan_close_late (age : Nat) (P : Pred C) (τ : Token) (le : α ⊑ κ)
    : Update W (owed interpret age κ P τ ∗ eventually interpret (age + 1) α P)
        (wand (dead C α) (receipt interpret κ P) ∗ live C τ) := by
  refine (settle_debt (.lent_on α) _ ?_).map (frame ?_ (entails_refl _))
  · rintro F z v rfl eq
    exact frame (fun _ _ h => ⟨le,older z eq v _ h⟩) (entails_refl _)
  · rintro w r ⟨F,z,v,⟨eq,_⟩,a,b,j,h,s⟩ t grow d e k dead'
    obtain ⟨bd,l,q⟩ := (space C).assoc j k
    exact ⟨F,eq,z,.lent_on α v,a,bd,q,
      (listed_as κ F z ∗ in_phase C z (.lent_on α v)).mono grow ((space C).right_unit _) h,
      d,b,(space C).comm l,dead',fun i g => grow i (s i g)⟩

private theorem quote (G : Formula C)
    : Update W emp (someA fun y => quoted G y ∗ quoted G y) := by
  let F := Formula.either .truth G
  have start : Entails emp (mean interpret F) := fun _ _ _ => ⟨true,trivial⟩
  apply ((make_loan (m := m) 0 [] F).pre start).map
  rw [sep_comm]
  apply discard.then'
  rintro v r ⟨y,_,p⟩
  exact ⟨y, (Ghost.twice (F := schema C) (i := .loans) y.index ([],F,y)) v r (discard v r p)⟩

theorem park (age : Nat) (P : Pred C) (G : Formula C) (τ : Token) (le : α ⊑ κ)
    (back : Entails (mean interpret G) (eventually interpret (age + 1) α P))
    : Update W (owed interpret age κ P τ ∗ mean interpret G)
        (parked interpret age α κ P (mean interpret G) ∗ live C τ) := by
  let O := owed interpret age κ P τ
  have start := (quote (interpret := interpret) (m := m) G).keep (O ∗ mean interpret G)
  rw [sep_comm emp,sep_emp] at start
  apply start.seq
  rintro v r ⟨w,b,j,world,a,t,k,⟨y,quotes⟩,g⟩
  let φ := Phase.parked_on y α
  let Q := quoted G y ∗ mean interpret G
  have settle : Update W (O ∗ Q) (paid interpret age κ P φ ∗ live C τ) := by
    apply settle_debt
    rintro F z u rfl eq
    exact frame (fun _ _ h => ⟨G,⟨le,back.then' (older z eq)⟩,h⟩) (entails_refl _)
  have pack : Entails (paid interpret age κ P φ ∗ quoted G y)
      (parked interpret age α κ P (mean interpret G)) := by
    rintro _ _ ⟨a,b,j,⟨F,z,u,⟨eq,bound⟩,h⟩,q⟩
    exact ⟨F,G,z,y,u,⟨eq,rfl,bound⟩,same (sep_assoc _ _ _) _ _ ⟨a,b,j,h,q⟩⟩
  have step : Update W ((quoted G y ∗ quoted G y) ∗ O ∗ mean interpret G)
      (parked interpret age α κ P (mean interpret G) ∗ live C τ) :=
    ((settle.keep (quoted G y)).pre (same (by unfold Q; ac_rfl))).map
      ((same (by ac_rfl)).then' (frame pack (entails_refl _)))
  exact step v r ⟨w,b,j,world,a,t,k,quotes,g⟩

theorem quotes_agree (F G : Formula C) (y : Site)
    : Entails (quoted F y ∗ quoted G y) (given (F = G) emp) := by
  apply (Ghost.entry_agree (F := schema C) (i := .loans) (n := y.index)
    (x := ([],.either .truth F,y)) (y := ([],.either .truth G,y))).then'
  rintro _ _ ⟨eq,_⟩
  exact ⟨by cases eq; rfl,trivial⟩

theorem unpark (age : Nat) (α : Lifetime) (P Q : Pred C) (τ : Token) (h : τ.lifetime ⊑ κ)
    : Update W (parked interpret age α κ P Q ∗ live C τ)
        (owed interpret age κ P τ ∗ Q) := by
  rintro v r ⟨w,b,j,world,a,t,k,⟨F,G,z,y,u,⟨rfl,rfl,rfl⟩,p⟩,token⟩
  let φ := Phase.parked_on y α u
  let H := listed_as κ F z ∗ in_phase C z φ
  have get : Entails ((deposit interpret κ F z φ ∗ seen u) ∗ quoted G y) (mean interpret G) := by
    apply (frame (acquire F z φ) (entails_refl _)).then'
    rintro w r ⟨a,b,j,⟨B,_,c,d,l,e,f⟩,g⟩
    have eq := (quotes_agree B G y w r ⟨a,b,j,(quoted B y).mono (fun _ => id) l e,g⟩).choose
    subst B
    exact (mean interpret G).mono (fun _ => id) j
      ((mean interpret G).mono (fun _ => id) ((space C).comm l) f)
  have step := (pledge_token (interpret := interpret) (m := m) τ F z φ h).keep (seen u ∗ quoted G y)
  have use := (step.pre (same (show (H ∗ seen u ∗ quoted G y) ∗ live C τ = _ by
    unfold H; ac_rfl))).map ((same (by ac_rfl)).then' (frame (entails_refl (owed interpret z.age κ (mean interpret F) τ)) get))
  exact use v r ⟨w,b,j,world,a,t,k,p,token⟩

theorem parked_ends (age : Nat) (α κ : Lifetime) (P Q : Pred C)
    : Entails (parked interpret age α κ P Q ∗ dead C α) (receipt interpret κ P) := by
  rintro v r ⟨a,b,j,⟨F,G,z,y,u,⟨eq,_⟩,c,d,l,h,s⟩,g⟩
  obtain ⟨t,k,q⟩ := (space C).assoc l j
  exact ⟨F,eq,z,.parked_on y α u,c,t,q,h,b,d,(space C).comm k,g,discard _ _ s⟩

theorem take_over (age : Nat) (P : Pred C) (τ σ : Token) (le : σ.lifetime ⊑ κ)
    : Update W (owed interpret age κ P τ ∗ live C σ)
        (owed interpret age κ P σ ∗ live C τ) := by
  let Q := given ((halved σ).lifetime ⊑ κ) (live C (halved σ))
  let φ := Phase.open_by (halved σ)
  have prep : Entails (live C σ) (Q ∗ live C (halved σ)) :=
    (alive_split σ).then' (frame (fun _ _ g => ⟨le,g⟩) (entails_refl _))
  have settle : Update W (owed interpret age κ P τ ∗ Q)
      (paid interpret age κ P φ ∗ live C τ) :=
    settle_debt φ Q (fun _ _ _ _ _ => entails_refl _)
  have pack : Entails (paid interpret age κ P φ ∗ live C (halved σ))
      (owed interpret age κ P σ) := by
    rintro _ _ ⟨a,b,j,⟨F,z,u,⟨eq,bound⟩,h⟩,t⟩
    exact ⟨F,z,u,⟨eq,bound,le⟩,same (sep_assoc _ _ _) _ _ ⟨a,b,j,h,t⟩⟩
  exact ((settle.keep _).pre
          ((frame (entails_refl _) prep).then' (same (sep_assoc _ _ _).symm))).map
    ((same (by ac_rfl)).then' (frame pack (entails_refl _)))

theorem promise_first (τ : Token) (age : Nat) (F : Formula C) (h : τ.lifetime ⊑ κ)
    : Update W (live C τ)
        (owed interpret age κ (mean interpret F) τ ∗ lender_for age κ F) := by
  have prep : Entails (live C τ)
      (given ((halved τ).lifetime ⊑ κ) (live C (halved τ)) ∗ live C (halved τ)) :=
    (alive_split τ).then' (frame (fun _ _ g => ⟨h,g⟩) (entails_refl _))
  have pack : Entails (issued age κ F (.open_by (halved τ)) ∗ live C (halved τ))
      (owed interpret age κ (mean interpret F) τ) := by
    rintro _ _ ⟨a,b,j,⟨z,bound,p⟩,t⟩
    exact ⟨F,z,z.start,⟨rfl,bound,h⟩,same (sep_assoc _ _ _) _ _ ⟨a,b,j,p,t⟩⟩
  exact (((issue_open age κ F (halved τ)).keep _).pre prep).map
    ((same (by ac_rfl)).then' (frame pack (entails_refl _)))

end Rattle.Typing.Holders.Stored
