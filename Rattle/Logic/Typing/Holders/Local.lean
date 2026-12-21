-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/typing/src/Holders/Local.antt
-- Reference: rattle/logic/typing/src/Holders/Data.antt
-- Reference: rattle/logic/typing/src/Holders/Pinned.antt
-- Reference: rattle/logic/types/src/Builtin/Owned.antt
module

public import Rattle.Logic.Ownership.Builtin
public import Rattle.Logic.Ownership.Place
public import Rattle.Logic.Typing.Holders.Part

@[expose] public section
namespace Rattle.Typing.Holders
open Rattle.Assertions Rattle.Language Rattle.Ownership Rattle.Ownership.Builtin

-- The local fragment of a datatype declaration, after interpreting names.
structure LocalData (R : Resources) where
  concrete : Concrete
  own : Owned R
  variants : List (List (Owned R))
  IsValid : Model → Ends → Prop

abbrev Lends (R : Resources) := Nat → Value → Lifetime → Model → Assertion R

variable {R : Resources.{0}} {S : Setting R} {ϝ : Lifetime}

def no_fields (R : Resources) : Cell R :=
  let fact := fun m => given (m = nil) (emp (R := R))
  ⟨fact,emp,fun _ => fact⟩

def values_cell : List (Owned R) → Lends R → Values → Cell R
  | [], _, _ => no_fields R
  | f :: fs, lends, vs =>
      let v := first_value vs
      pair_cell ⟨fun m => f m v,emp,lends 0 v⟩
        (values_cell fs (fun i => lends (i + 1)) (other_values vs))

def payload_cell (d : LocalData R) (lends : Nat → Lends R) (v : Value) (k : Nat) :=
  values_cell (d.variants[k]?.getD []) (lends k) (values_in v)

def IsBuiltAs (d : LocalData R) (v : Value) (k : Nat) :=
  k < d.variants.length
  ∧ Value.aggregate d.concrete k (spread (d.variants[k]?.getD []).length (values_in v))
    = v

def variant_shell (P : Prop) (rest : Shell R) : Shell R :=
  ⟨given P rest.owned,fun α => given P (rest.lent α)⟩

def variant_part (count : Nat) (rest : Nat → Shell R) (valid : Model → Ends → Prop)
    : Part R Nat :=
  ⟨
    id,
    fun k => variant_shell (k < count) (rest k),
    fun k m => .pair (.number k) m,
    right_of,
    valid
  ⟩

def MayLieAt (D : Declarations) (c : Concrete) (p : Pointer) (count k : Nat) :=
  k < count ∧ IsPlace D c p ∧ TagIsApart D c k

def pinned_part (D : Declarations) (c : Concrete) (p : Pointer) (count : Nat)
    (rest : Nat → Shell R) (valid : Model → Ends → Prop)
    : Part R Nat :=
  {
    variant_part count rest valid with
      shell := fun k => variant_shell (MayLieAt D c p count k) (rest k)
  }

def payload_part (d : LocalData R) (v : Value) : Part R Nat where
  label := id
  shell k := ⟨given (IsBuiltAs d v k) emp, fun _ => given (IsBuiltAs d v k) emp⟩
  build k m := .pair (.number k) m
  content := right_of
  IsValid := d.IsValid

def lends_nothing : Lends R := fun _ _ _ _ => emp

def values_form (S : Setting R)
    : (fs : List (Owned R)) → (vs : Values) → Form (values_cell fs lends_nothing vs)
  | [], _ => leaf_form S (no_fields R)
  | f :: fs, vs =>
      pair_form S (leaf_form S ⟨fun m => f m (first_value vs),emp,fun _ _ => emp⟩)
        (values_form S fs (other_values vs))

theorem whole_values (B : LoanRules S) (fs : List (Owned R)) (vs : Values)
    : Holder S ϝ (values_form S fs vs) := by
  induction fs generalizing vs with
  | nil => exact leaf B _ (fun _ => forget) (fun _ => shares_fact _)
  | cons f fs ih =>
      exact beside B.toRules (leaf B _ (fun _ => forget) (fun _ => shares_nothing _)) (ih _)

private theorem into_values (fs : List (Owned R)) (lends : Lends R) (m : Model)
    (vs : Values)
    : Entails (ffields fs m vs)
        ((values_cell fs lends vs).full (trimmed fs.length m)) := by
  induction fs generalizing lends m vs with
  | nil => exact fun _ _ _ => ⟨rfl,trivial⟩
  | cons f fs ih =>
      exact fun u r h => ⟨rfl,frame (entails_refl _) (ih _ _ _) u r h⟩

private theorem from_values_cell (fs : List (Owned R)) (lends : Lends R) (m : Model)
    (vs : Values)
    : Entails ((values_cell fs lends vs).full m)
        (given (trimmed fs.length m = m) (ffields fs m vs)) := by
  induction fs generalizing lends m vs with
  | nil =>
      rintro _ _ ⟨e,_⟩
      exact ⟨e.symm,trivial⟩
  | cons f fs ih =>
      rintro u _ ⟨pair,a,b,j,h,rest⟩
      obtain ⟨eq,fields⟩ := ih (fun i => lends (i+1)) (right_of m) (other_values vs) u b rest
      exact ⟨(congrArg (Model.pair (left_of m)) eq).trans pair.symm,a,b,j,h,fields⟩

def own_fields (d : LocalData R) (m : Model) (v : Value) :=
  ffields (d.variants[variant_number m]?.getD []) (right_of m) (values_in v)

-- IsDeclared.opens and closes composed with data_unpack and data_pack.
-- These concern ordinary ownership, independently of how fields lend.
structure LocalDeclaration (S : Setting R) (d : LocalData R) : Prop where
  opens
    : ∀ m v,
        Entails (d.own m v)
          (S.observed (d.IsValid m)
            ∗ given (IsData d.concrete d.variants m v) (own_fields d m v))
  closes
    : ∀ m v,
        Entails
          (S.observed (d.IsValid m)
            ∗ given (IsData d.concrete d.variants m v) (own_fields d m v))
          (d.own m v)

variable {d : LocalData R}

theorem pack_value (declared : LocalDeclaration S d) (m : Model) (v : Value)
    (is : IsData d.concrete d.variants m v)
    : Entails (S.observed (d.IsValid m) ∗ own_fields d m v) (d.own m v) := by
  apply Entails.then' _ (declared.closes m v)
  exact frame (entails_refl _) (fun _ _ h => ⟨is,h⟩)

theorem payload_laws (declared : LocalDeclaration S d) (lends : Nat → Lends R) (v : Value)
    : IsPart (payload_part d v) S ⟨fun m => d.own m v,emp,fun _ _ => emp⟩
        (payload_cell d lends v) where
  can_share k := shares_fact (IsBuiltAs d v k)
  content_is _ _ := rfl
  take_apart m := by
    intro u r h
    obtain ⟨a,b,j,obs,is,fs⟩ := declared.opens m v u r h
    let k := variant_number m
    let fields := d.variants[k]?.getD []
    have eq := (congrArg (Model.pair (.number k)) is.is_trimmed).trans is.model_is
    exact ⟨a,b,j,obs,k,trimmed fields.length (right_of m),eq.symm,R.unit,b,R.comm (R.right_unit _),
      ⟨⟨is.in_range,is.value_is⟩,trivial⟩,
      into_values fields (lends k) (right_of m) (values_in v) u b fs⟩
  put_together k y := by
    rintro u r ⟨a,b,j,obs,c,e,l,⟨built,_⟩,payload⟩
    obtain ⟨trim,fs⟩ := from_values_cell (d.variants[k]?.getD []) (lends k) y (values_in v) u e payload
    exact pack_value declared (.pair (.number k) y) v ⟨built.1,rfl,trim,built.2⟩ u r
      ⟨a,b,j,obs,(own_fields d (.pair (.number k) y) v).mono (fun _ => id) (R.comm l) fs⟩
  emptied_together _ := forget
  lent_together k y α σ _ := by
    apply preserve
    apply frame (entails_refl _)
    unfold lent_apart
    rw [← sep_assoc,← sep_assoc]
    exact frame forget (entails_refl _)

end Rattle.Typing.Holders
