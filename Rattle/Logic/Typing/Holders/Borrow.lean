-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/typing/src/Holders/Reference.antt
-- Reference: rattle/logic/typing/src/Values.antt
-- Reference: rattle/logic/types/src/Rules/Held.antt
-- Reference: rattle/logic/ownership/src/References.antt
-- Reference: rattle/logic/ownership/src/Builtin.antt
-- Reference: rattle/logic/ownership/src/Observations/Tracking.antt
-- Reference: rattle/logic/ownership/src/Stored/Setting.antt
-- Reference: rattle/logic/assertions/src/Derived.antt
module

public import Rattle.Logic.Typing.Holders.Reference
public import Rattle.Logic.Typing.Cursor
public import Rattle.Logic.Ownership.Setting

@[expose] public section
namespace Rattle.Ownership.Stored
open Rattle.Assertions Rattle.Triples.State Rattle.Machine
variable {C : Type} (interpret : C → Pred C)

-- As for lender, a semantic assertion must be represented by an actual
-- formula in the registered loan. An arbitrary assertion cannot be stored.
def owed (age : Nat) (κ : Lifetime) (P : Pred C) (τ : Token) :=
  someA
    fun F =>
      someA
        fun z : Site =>
          someA
            fun v =>
              given (mean interpret F = P ∧ z.age = age ∧ τ.lifetime ⊑ κ)
                ((listed_as κ F z ∗ in_phase C z (.open_by (halved τ) v))
                  ∗ seen v
                  ∗ token_alive C τ.lifetime (halved τ).portions)

def quoted (F : Formula C) := listed_as [] (.either .truth F)

def parked (age : Nat) (α κ : Lifetime) (P Q : Pred C) :=
  someA
    fun F =>
      someA
        fun G =>
          someA
            fun z : Site =>
              someA
                fun y =>
                  someA
                    fun v =>
                      given (mean interpret F = P ∧ mean interpret G = Q ∧ z.age = age)
                        ((listed_as κ F z ∗ in_phase C z (.parked_on y α v))
                          ∗ seen v
                          ∗ quoted G y)

def borrow (S : Typing.Setting (space C)) (κ : Lifetime) (P : Pred C) :=
  someA
    fun F =>
      given (mean interpret F = P) (someA fun β => Typing.included S κ β ∗ loan β F)

end Rattle.Ownership.Stored

namespace Rattle.Typing.Holders
open Rattle.Assertions Rattle.Ownership Rattle.Triples.State
variable {R : Resources.{0}} {S : Setting R}

structure BorrowModel (R : Resources) where
  note : Nat → Note → Assertion R
  borrow : Lifetime → Assertion R → Assertion R
  owed : Nat → Lifetime → Assertion R → Token → Assertion R
  parked : Nat → Lifetime → Lifetime → Assertion R → Assertion R → Assertion R
  world : Assertion R

def stored_model {C : Type} (interpret : C → Pred C) (D : Language.Declarations)
    (m : RunClaims) (contracts : Contracts C)
    : BorrowModel (space C) where
  note γ := var C .notes γ (.half .whole)
  borrow := Stored.borrow interpret (Stored.setting interpret D m contracts)
  owed := Stored.owed interpret
  parked := Stored.parked interpret
  world := Stored.borrow_world interpret m

def mut_name (m : Model) := number_of (left_of m)
def mut_now (m : Model) := left_of (right_of m)
def IsMut (m : Model) := m = mut_model (mut_name m) (mut_now m)
abbrev scope_behind := behind
abbrev parked_value := current
def MayPark (L : Loans) := has .a_guard (marks L) = false → IsIntact (below .behind L)

abbrev LentAtom := Nat × Portion × Nat × Lifetime

structure Extension (E : Atoms) (bound : Lifetime) (keys : List Key) where
  spare : Token
  is_spare : IsSpare E keys spare
  token : Token
  steps : List LentAtom
  reaches : token.lifetime ⊑ bound

variable (M : BorrowModel R) (S : Setting R)

def frestores : List LentAtom → Token → Token → Assertion R
  | [], σ, τ => given (σ = τ) emp
  | (i,q,age,κ) :: rest, σ, τ =>
      M.owed age κ (S.atom_alive i q) (halved τ)
      ∗ frestores rest σ (with_atom i q (halved τ))

def fguard (E : Atoms) (bound : Lifetime) : Option (List Key) → Assertion R
  | none => emp
  | some keys =>
      someA
        fun z : Extension E bound keys =>
          alive S z.token ∗ frestores M S z.steps z.token z.spare

theorem guard_fits (E F : Atoms) (bound : Lifetime) (m n : Typing.Marks)
    (fit : MarksFit E m F n)
    : Entails (fguard M S E bound m.exact.guard) (fguard M S F bound n.exact.guard) := by
  rw [← fit.guard]
  cases h : m.exact.guard with
  | none => exact entails_refl _
  | some keys =>
      rintro _ _ ⟨z,p⟩
      exact ⟨⟨z.spare,fit.spare keys _ h z.is_spare,z.token,z.steps,z.reaches⟩,p⟩

def tracks (γ : Nat) (x : Model) :=
  someA fun e => M.note γ e ∗ S.observed (fun π => x = note_value π e)

def ftracking (γ : Nat) (v : Later) :=
  someA
    fun names =>
      someA
        fun f =>
          M.note γ (.follows_names names f) ∗ ends_as S v (fun π => f (names.map π))

def fborrowed (target : Cell R) (γ : Nat) :=
  someA fun m => target.full m ∗ tracks M S γ m

def fcurrent : Model → Assertion R
  | .pair (.number γ) (.pair x (.number 0)) => tracks M S γ x
  | _ => never

def fmut (κ : Lifetime) (target : Cell R) (m : Model) :=
  fcurrent M S m ∗ M.borrow κ (fborrowed M S target (mut_name m))

-- Type names and the pointer have already been interpreted at this site.
structure ReferenceType (R : Resources) where
  lifetime : Lifetime
  own : Model → Assertion R
  target : Cell R
  shared : Lifetime → Model → Assertion R

structure Borrows (it : ReferenceType R) : Prop where
  shape : ∀ m, Entails (it.own m) (given (IsMut m) emp)
  opens
    : ∀ γ x,
        Entails (it.own (mut_model γ x))
          (tracks M S γ x ∗ M.borrow it.lifetime (fborrowed M S it.target γ))
  closes
    : ∀ γ x,
        Entails (tracks M S γ x ∗ M.borrow it.lifetime (fborrowed M S it.target γ))
          (it.own (mut_model γ x))
  lends : ∀ α m, Entails (it.target.lent α m) (it.shared α m)

def as_mut (κ : Lifetime) (target : Cell R) (shared : Lifetime → Model → Assertion R)
    : ReferenceType R :=
  ⟨κ,fmut M S κ target,target,shared⟩

theorem mut_borrows (κ : Lifetime) (target : Cell R)
    (shared : Lifetime → Model → Assertion R)
    (lends : ∀ α m, Entails (target.lent α m) (shared α m))
    : Borrows M S (as_mut M S κ target shared) where
  shape m := by
    rintro _ _ ⟨_,_,_,h,_⟩
    change (fcurrent M S m).holds _ _ at h
    unfold fcurrent at h
    split at h
    · exact ⟨rfl,trivial⟩
    · contradiction
  opens _ _ := entails_refl _
  closes _ _ := entails_refl _
  lends := lends

variable (it : ReferenceType R)

def flent_referent (α : Lifetime) (m : Model) :=
  given (IsMut m) (it.shared (meet α it.lifetime) (mut_now m))

def fcontents (scope : Scope) (z : Parked) (P : Assertion R) :=
  let inner := scope_behind scope z.access
  fguard M S z.atoms inner.bound (marks z.loans).exact.guard
  ∗ P
  ∗ ftracking M S z.access.name z.referent

def at_rest (scope : Scope) (z : Parked) (P : Assertion R) :=
  let a := z.access
  let inner := scope_behind scope a
  included S it.lifetime a.lifetime
  ∗ M.parked a.age inner.bound a.lifetime (fborrowed M S it.target a.name)
      (fcontents M S scope z P)
  ∗ ftracking M S a.name z.referent
  ∗ foreseen S inner z.referent

def way_out (σ : Token) (a : Access) (τ : Token) :=
  let half := someA (M.note a.name)
  included S it.lifetime a.lifetime
  ∗ M.owed a.age a.lifetime (fborrowed M S it.target a.name) (halved τ)
  ∗ (half ∗ half)
  ∗ wand (M.world ∗ alive S τ) (upd (M.world ∗ alive S σ))

def ticket (scope : Scope) (a : Access) (E : Atoms) (L : Loans) (σ τ : Token)
    (w : Later) :=
  let inner := scope_behind scope a
  way_out M S it σ a τ
  ∗ fguard M S E inner.bound (marks L).exact.guard
  ∗ foreseen S inner w

def ReferenceType.view : Borrowing R :=
  ⟨it.lifetime,it.own,flent_referent it,it.target,at_rest M S it,ticket M S it⟩

def fat_rest (form : Form it.target) (E : Atoms) (scope : Scope) (L : Loans)
    (z : Parked) :=
  given (Fits z.atoms z.loans E L)
    (at_rest M S it scope z
      (holding S form z.atoms (scope_behind scope z.access) (below .behind z.loans)
        z.referent))

def borrowing_form (form : Form it.target) : Form (ref_cell (it.view M S)) :=
  ⟨Parked,parked_value,fat_rest M S it form⟩

theorem reference_form_eq (form : Form it.target)
    : borrowing_form M S it form = ref_form (it.view M S) S form :=
  rfl

def held_open (form : Form it.target) (E : Atoms) (σ : Token) (scope : Scope)
    (L : Loans) (a : Access) (w : Later) (o : Opening σ a) :=
  let inner := scope_behind scope a
  tools S E (halved o.token)
  ∗ way_out M S it σ a o.token
  ∗ fguard M S E inner.bound (marks L).exact.guard
  ∗ holding S form E inner (below .behind L) w
  ∗ foreseen S inner w

theorem held_open_eq (form : Form it.target) (E : Atoms) (σ : Token) (scope : Scope)
    (L : Loans) (a : Access) (w : Later) (o : Opening σ a)
    : held_open M S it form E σ scope L a w o
      = key (it.view M S) S scope a E L σ o w
        ∗ holding S form E (behind scope a) (below .behind L) w := by
  dsimp only [held_open,key,ReferenceType.view,ticket,scope_behind]
  ac_rfl

-- All four type-specific laws are independent of the generic operations
-- for a live token. Ownership of an arbitrary declared reference agrees
-- with the builtin on every model, including those of the wrong shape.
theorem Borrows.own_eq (h : Borrows M S it)
    : it.own = fmut M S it.lifetime it.target := by
  funext m
  apply assertion_eq
  · intro u r p
    obtain ⟨shape,_⟩ := h.shape m u r p
    rw [show m = _ from shape] at p ⊢
    exact h.opens _ _ u r p
  · intro u r p
    obtain ⟨_,_,_,current,_⟩ := id p
    unfold fcurrent at current
    split at current
    · exact h.closes _ _ u r p
    · contradiction

theorem Borrows.access (h : Borrows M S it)
    (rules : AccessRules ((as_mut M S it.lifetime it.target it.shared).view M S) S)
    : AccessRules (it.view M S) S := by
  have eq : it = as_mut M S it.lifetime it.target it.shared := by
    have own := h.own_eq M S it
    cases it
    exact congrArg (fun f => ReferenceType.mk _ f _ _) own
  rw [eq]
  exact rules

theorem Borrows.referring {ϝ : Lifetime} {form : Form it.target}
    (h : Borrows M S it) (B : Rules S)
    (rules : AccessRules ((as_mut M S it.lifetime it.target it.shared).view M S) S)
    (child : Holder S ϝ form) (le : ϝ ⊑ it.lifetime)
    : Holder S ϝ (borrowing_form M S it form) :=
  Holders.referring B (h.access M S it rules) child le

theorem borrowed_at (γ : Nat) (x : Model)
    (agree : ∀ m, Entails (tracks M S γ m ∗ tracks M S γ x) (given (m = x) emp))
    : Entails (fborrowed M S it.target γ ∗ tracks M S γ x)
        (it.target.full x ∗ tracks M S γ x ∗ tracks M S γ x) := by
  rintro u r ⟨a,b,j,⟨m,body⟩,mine⟩
  have together := same (sep_assoc (it.target.full m) (tracks M S γ m) (tracks M S γ x))
    u r ⟨a,b,j,body,mine⟩
  obtain ⟨_,c,k,full,both⟩ := together
  obtain ⟨rfl,_⟩ := agree m u c both
  exact ⟨_,c,k,full,both⟩

theorem way_out_lasts (σ : Token) (a : Access) (o : Opening σ a)
    (twice : ∀ α β, Entails (included S α β) (included S α β ∗ included S α β))
    : Entails (way_out M S it σ a o.token)
        (included S it.lifetime a.lifetime ∗ way_out M S it σ a o.token) :=
  (frame (twice _ _) (entails_refl _)).then' (same (sep_assoc _ _ _))

end Rattle.Typing.Holders
