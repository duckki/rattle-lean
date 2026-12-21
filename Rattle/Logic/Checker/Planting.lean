-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/checker/src/Proofs/Planting.antt
-- Reference: rattle/logic/checker/src/Proofs/Planting/Pinned.antt
-- Reference: rattle/logic/typing/src/Holders/Arrays.antt
-- Reference: rattle/logic/typing/src/Holders/Reference.antt
module

public import Rattle.Logic.Checker.Planting.Entries
public import Rattle.Logic.Typing.Holders.Stored

@[expose] public section
namespace Rattle.Checker.Planting
open Rattle.Assertions Rattle.Language Rattle.Ownership Rattle.Typing
  Rattle.Typing.Holders
variable {D : Declarations} {R : Resources.{0}} {S : Setting R} {ϝ : Lifetime}

section
open Rattle.Triples.State Rattle.Ownership.Stored Rattle.Typing.Holders.Stored
variable {C : Type} {interpret : C → Pred C} {m : RunClaims} {contracts : Contracts C}
local notation "W" => setting interpret D m contracts
local notation "M" => stored_model interpret D m contracts

/-- A stored reference node in a checked planting tree. The child determines
    the formula to encode independently of its holder proof. -/
theorem stored_reference (it : ReferenceType (space C)) (child : Tree (space C) it.target)
    (laws : Borrows M W it) (restrict : SharedIncluded W it)
    (code
      : ∀ s z,
          coded interpret D m contracts s z (referent (it.view M W) W (child.form W) s z))
    (le : ϝ ⊑ it.lifetime) (ok : Laws W ϝ child)
    : Laws W ϝ (.ref (it.view M W) child) :=
  ⟨⟨_,stored_access it laws restrict,code⟩,le,ok⟩
end

theorem fields_laws (fs : List Scheme) (child : Nat → Scheme → Packed R)
    (h : ∀ i f, Laws S ϝ (child i f).2)
    : Laws S ϝ (fields fs child).2 := by
  induction fs generalizing child with
  | nil => exact nil_laws _
  | cons f fs ih => exact ⟨h 0 f,ih (fun i => child (i+1)) (fun i => h (i+1))⟩

theorem fields_are (fs : List Scheme) (child : Nat → Scheme → Packed R)
    : (fields fs child).1 = fields_cell fs (fun i f => (child i f).1) := by
  induction fs generalizing child with
  | nil => rfl
  | cons f fs ih => exact congrArg (pair_cell _) (ih (fun i => child (i+1)))

variable {Z : Scene D S} {T : Descriptions R} {t : Nat} {κ : Regions}
  {next shallower : Planter Z}

def Good (ϝ : Lifetime) (next : Planter Z) :=
  ∀ t κ s, Laws S ϝ ((next t κ).tree s)

theorem whole_at (laws : Entries Z T) (ϝ : Lifetime) : Good ϝ (whole Z) := by
  intro t κ site
  cases site with
  | at_pointer p => exact (laws t).memory κ p
  | in_value v => exact ⟨fun _ => forget,fun _ => shares_nothing _⟩

private def field_lends (next : Planter Z) (κ : Regions) (fs : List Scheme) : Lends R :=
  fun i =>
    let f := fs[i]?.getD ⟨0,[]⟩
    (next f.type (picked κ f)).lent

private theorem held_fields (next : Planter Z) (κ : Regions) (fs : List Scheme)
    (vs : Values)
    : (fields fs
        (fun i f => ⟨_,(next f.type (picked κ f)).tree (.in_value (field_value i vs))⟩)).1
      = values_cell (fs.map (fun f => (Z.types f.type).own (picked κ f)))
          (field_lends next κ fs) vs := by
  induction fs generalizing vs with
  | nil => rfl
  | cons f fs ih => exact congrArg (pair_cell _) (ih (Builtin.other_values vs))

private theorem held_variant (next : Planter Z) (T : Descriptions R) (t : Nat)
    (κ : Regions) (vs : List (List Scheme)) (v : Value) (k : Nat)
    : (fields (vs[k]?.getD [])
        (fun i f =>
          ⟨
            _,(next f.type (picked κ f)).tree (.in_value (field_value i (values_in v)))
          ⟩)).1
      = payload_cell (datatype Z T t κ vs) (fun j => field_lends next κ (vs[j]?.getD []))
          v k := by
  rw [held_fields]
  unfold payload_cell datatype
  simp only [List.getElem?_map]
  cases vs[k]? <;> rfl

theorem plant_data {vs : List (List Scheme)} (law : DataLaws Z T t vs)
    (ok : Good ϝ next) (κ : Regions) (site : Site)
    : Laws S ϝ ((data_plan Z T next t κ vs).tree site) := by
  constructor
  · cases site with
    | at_pointer p =>
        have same : (fun k => (fields (vs[k]?.getD []) (fun i f =>
            ⟨_,(next f.type (picked κ f)).tree
              (.at_pointer (field_pointer D (Z.types t).concrete k i p))⟩)).1) =
            variant_cell Z t κ vs p (fun _ _ => false) :=
          funext fun k => fields_are _ _
        exact same.symm ▸ variant_laws (law.stored κ p)
    | in_value v =>
        have same := funext (held_variant next T t κ vs v)
        exact same.symm ▸ payload_laws (law.declared κ) _ v
  · intro k
    exact fields_laws _ _ (fun _ _ => ok _ _ _)

theorem plant_array (B : Rules S) {outer : Cell R} {it : Scheme} {p : Pointer}
    {n : Nat} {address : Nat → Pointer} (law : ArrayLaws Z T outer t κ it p n address)
    (ok : Good ϝ next)
    : Laws S ϝ (array Z T next outer t κ it p n address) := by
  exact ⟨plain_part B (fun _ _ => trivial) (array_laws law),fun _ p => ok _ _ (.at_pointer p)⟩

private theorem held_wrapper {inner : Cell R} {v : Value}
    (eq : ∀ m, (Z.types t).own κ m v = inner.full m)
    : IsPlainPart (wrapper (no_shell R)) S (value_cell (Z.types t) κ v (fun _ _ => emp))
        (fun _ => inner) where
  can_share _ := shares_nothing _
  content_is _ _ := rfl
  take_apart m := by
    intro u r h
    exact ⟨(),m,rfl,R.unit,r,R.comm (R.right_unit _),trivial,
      (same (eq m)) u r h⟩
  put_together _ m := (same (emp_sep _)).then' (same (eq m).symm)
  emptied_together _ := forget
  lent_together _ _ _ _ _ := by
    apply preserve
    apply frame (entails_refl _)
    unfold lent_apart
    rw [← sep_assoc]
    exact frame forget (entails_refl _)

theorem plant_slice (B : Rules S) {it : Scheme} (law : SliceLaws Z T t it)
    (ok : Good ϝ next) (le : ϝ ⊑ κ 0) (v : Value)
    : Laws S ϝ (slice Z T next t κ it v).2 :=
  ⟨access_for (law.borrows κ v),le,plant_array B (law.array κ _ _) ok⟩

theorem plant_dyn (laws : Entries Z T) {pin : Bool}
    (law : DynLaws Z T t pin) (le : ϝ ⊑ κ 0) (v : Value)
    : Laws S ϝ (object Z T t κ pin v) := by
  refine ⟨law.table_twice κ,?_⟩
  intro x p
  refine ⟨access_for (law.borrows κ x p),le,?_⟩
  cases pin
  · exact (laws x.type).memory _ _
  · exact (laws x.type).pinned _ _

theorem deeper_ok (B : Rules S) (laws : Entries Z T)
    (a : Good ϝ next) (b : Good ϝ shallower)
    : Good ϝ (deeper Z T ϝ next shallower) := by
  intro t κ site
  have base := whole_at laws ϝ t κ site
  have law := (laws t).kind
  unfold deeper
  cases e : T.kind t <;> rw [e,KindLaws] at law
  case whole => exact base
  case data vs => exact plant_data law a κ site
  case array it n =>
    cases site with
    | in_value => exact base
    | at_pointer p => exact plant_array B (law.2 κ p) a
  case «mut» it =>
    cases h : included ϝ (κ 0)
    · exact base
    · have le := included_iff.mp h
      cases site with
      | in_value v => exact ⟨access_for (law.borrows κ v),le,a _ _ _⟩
      | at_pointer p =>
          exact ⟨plain_part B (fun _ _ => trivial) (stored_laws (law.stored κ p)),
            fun q => ⟨access_for (law.borrows κ (.ptr q)),le,b _ _ _⟩⟩
  case slice it =>
    cases h : included ϝ (κ 0)
    · exact base
    · have child := plant_slice B law a (included_iff.mp h)
      cases site with
      | in_value v =>
          exact ⟨plain_part B (fun _ _ => trivial) (held_wrapper (law.ownership κ v)),fun _ => child v⟩
      | at_pointer p =>
          exact ⟨plain_part B (fun _ _ => trivial) (stored_laws (law.stored κ p)),child⟩
  case dyn pin =>
    cases h : included ϝ (κ 0)
    · exact base
    · have child := plant_dyn laws law (included_iff.mp h)
      cases site with
      | in_value v =>
          exact ⟨plain_part B (fun _ _ => trivial) (held_wrapper (law.ownership κ v)),fun _ => child v⟩
      | at_pointer p =>
          exact ⟨plain_part B (fun _ _ => trivial) (stored_laws (law.stored κ p)),child⟩

theorem planters_ok (B : Rules S) (laws : Entries Z T) (ϝ : Lifetime) (n : Nat)
    : Good ϝ (planters Z T ϝ n).1 ∧ Good ϝ (planters Z T ϝ n).2 := by
  induction n with
  | zero => exact ⟨whole_at laws ϝ,whole_at laws ϝ⟩
  | succ n ih => exact ⟨deeper_ok B laws ih.1 ih.2,ih.1⟩

theorem planted_ok (B : Rules S) (laws : Entries Z T) (ϝ : Lifetime) (n t : Nat)
    (κ : Regions) (s : Site)
    : Laws S ϝ (planted Z T ϝ n t κ s) :=
  (planters_ok B laws ϝ n).1 t κ s

theorem pinned_ok (B : Rules S) (laws : Entries Z T) (ϝ : Lifetime) (t : Nat)
    (κ : Regions) (p : Pointer)
    : Laws S ϝ (pinned_tree Z T ϝ t κ p) := by
  unfold pinned_tree
  cases e : T.pins t with
  | none => cases T.kind t <;> exact (laws t).pinned κ p
  | some pin =>
      obtain ⟨vs,kind⟩ := (laws t).pins pin e
      have law := (laws t).kind
      rw [kind,KindLaws] at law
      rw [kind]
      constructor
      · have same : (fun k => (fields (vs[k]?.getD []) (fun i f => ⟨_,field_tree Z T ϝ κ f
            (field_pointer D (Z.types t).concrete k i p) (pin k i)⟩)).1) =
            variant_cell Z t κ vs p pin := funext fun k => fields_are _ _
        exact same.symm ▸ pinned_laws (law.pinned pin e κ p)
      · intro k
        apply fields_laws
        intro i f
        dsimp only
        cases pin k i
        · exact planted_ok B laws _ _ _ _ _
        · exact ⟨rfl,(laws f.type).pinned _ _⟩

theorem local_ok (B : Rules S) (laws : Entries Z T) (ϝ : Lifetime) (t : Nat)
    (κ : Regions) (v : Value)
    : Laws S ϝ (local_tree Z T ϝ t κ v) := by
  unfold local_tree local_plan
  cases proj : T.projects t with
  | none => exact planted_ok B laws _ _ _ _ _
  | some it =>
      cases v <;> try exact planted_ok B laws _ _ _ _ _
      rename_i p
      cases yes : included ϝ (κ 0) with
      | false => exact planted_ok B laws _ _ _ _ _
      | true =>
          exact ⟨access_for (((laws t).projects it proj).2 κ p),included_iff.mp yes,pinned_ok B laws _ _ _ _⟩

variable (Z T)

structure Checked : Prop where
  stored : ∀ ϝ depth t κ p, Laws S ϝ (planted Z T ϝ depth t κ (.at_pointer p))
  pinned : ∀ ϝ t κ p, Laws S ϝ (pinned_tree Z T ϝ t κ p)
  local_value : ∀ ϝ t κ v, Laws S ϝ (local_tree Z T ϝ t κ v)

theorem checked_of_entries (B : Rules S) (laws : Entries Z T) : Checked Z T where
  stored ϝ n t κ p := planted_ok B laws ϝ n t κ (.at_pointer p)
  pinned := pinned_ok B laws
  local_value := local_ok B laws

theorem undivided_checked
    (memory : ∀ t κ p, CellLaws S (in_memory (Z.types t) κ p))
    (pinned : ∀ t κ p, CellLaws S (pinned_cell (Z.types t) κ p))
    : Checked Z (.undivided R) where
  stored := by
    intro _ n t κ p
    cases n <;> exact memory t κ p
  pinned := by
    intro _ t κ p
    exact pinned t κ p
  local_value := by
    intro _ _ _ v
    cases v <;> exact ⟨fun _ => forget,fun _ => shares_nothing _⟩

def holder_laws (B : LoanRules S) (checked : Checked Z T) : HolderLaws Z where
  planted ϝ n t κ p := certify B ϝ _ (checked.stored ϝ n t κ p)
  pinned_bare ϝ t κ p := certify B ϝ _ (checked.pinned ϝ t κ p)
  local_tree ϝ t κ v := ⟨_,certify B ϝ _ (checked.local_value ϝ t κ v)⟩
  ghost_holder _ _ _ _ := leaf B _ (fun _ => forget) (fun _ => shares_nothing _)

def holders_of_entries (B : LoanRules S) (laws : Entries Z T) : HolderLaws Z :=
  holder_laws Z T B (checked_of_entries Z T B.toRules laws)

end Rattle.Checker.Planting
