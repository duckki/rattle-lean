-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/typing/src/Holders/Data.antt
-- Reference: rattle/logic/typing/src/Holders/Pinned.antt
-- Reference: rattle/logic/typing/src/Holders/Arrays.antt
-- Reference: rattle/logic/typing/src/Holders/Objects.antt
module

public import Rattle.Logic.Typing.Holders.Elements

@[expose] public section
namespace Rattle.Typing.Holders
open Rattle.Assertions Rattle.Ownership Rattle.Ownership.Builtin
variable {R : Resources.{0}} {S : Setting R} {I : Type}

-- Interpret field ownership with a single list-shape fact, as in the
-- declaration of a datatype. A pair holder instead checks shape at every
-- node. The two presentations must agree for both ownership and lending.
def field_cells : List (Cell R) → Cell R
  | [] => no_fields R
  | c :: cs => pair_cell c (field_cells cs)

def read_cell (α : Option Lifetime) (c : Cell R) :=
  match α with
  | none => c.full
  | some a => c.lent a

def field_claims (α : Option Lifetime) : List (Cell R) → Model → Assertion R
  | [], _ => emp
  | c :: cs, m => read_cell α c (left_of m) ∗ field_claims α cs (right_of m)

def rooms : List (Cell R) → Assertion R
  | [] => emp
  | c :: cs => c.empty ∗ rooms cs

theorem fields_empty (cs : List (Cell R)) : (field_cells cs).empty = rooms cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg (sep c.empty) ih

theorem fields_shape (α : Option Lifetime) (cs : List (Cell R)) (m : Model)
    : read_cell α (field_cells cs) m
      = given (trimmed cs.length m = m) (field_claims α cs m) := by
  induction cs generalizing m with
  | nil =>
      cases α <;> apply assertion_eq <;> rintro _ _ ⟨h,p⟩ <;> exact ⟨h.symm,p⟩
  | cons c cs ih =>
      have pair : read_cell α (field_cells (c :: cs)) m =
          given (IsPair m) (read_cell α c (left_of m) ∗
            read_cell α (field_cells cs) (right_of m)) := by cases α <;> rfl
      rw [pair,ih]
      apply assertion_eq
      · rintro _ _ ⟨eq,a,b,j,first,trim,rest⟩
        exact ⟨(congrArg (Model.pair (left_of m)) trim).trans eq.symm,a,b,j,first,rest⟩
      · rintro _ _ ⟨eq,a,b,j,first,rest⟩
        have trim : trimmed cs.length (right_of m) = right_of m :=
          congrArg right_of eq
        exact ⟨eq.symm.trans (congrArg (Model.pair _) trim),a,b,j,first,trim,rest⟩

-- The memory model supplies byte ownership, the room obtained on
-- discarding a value and the operation that packs a shared value. The
-- contents need not uniquely determine the stored pointer or fat pointer.
structure StoredValue (S : Setting R) (outer : Cell R) (word : I → Shell R)
    (value : I → Cell R)
    : Prop where
  readable : ∀ i, CanShare S (word i).owned (word i).lent
  place : ∀ m, outer.full m = someA fun i => (word i).owned ∗ (value i).full m
  room : ∀ i, Entails (word i).owned outer.empty
  shared
    : ∀ i m α (σ : Token),
        σ.lifetime ⊑ α
        → Entails (S.world ∗ (word i).lent α ∗ (value i).lent α m ∗ alive S σ)
            (upd (S.world ∗ outer.lent α m ∗ alive S σ))

def stored_part (word : I → Shell R) : Part R I :=
  ⟨fun _ => 0,word,fun _ => id,id,fun _ _ => True⟩

theorem stored_laws {C : Cell R} {word : I → Shell R} {value : I → Cell R}
    (h : StoredValue S C word value)
    : IsPlainPart (stored_part word) S C value where
  can_share := h.readable
  content_is _ _ := rfl
  take_apart m := by
    rw [h.place]
    rintro _ _ ⟨i,p⟩
    exact ⟨i,m,rfl,p⟩
  put_together i m := by
    change Entails _ (C.full m)
    rw [h.place]
    exact fun _ _ p => ⟨i,p⟩
  emptied_together i := discard.then' (h.room i)
  lent_together := h.shared

-- For ordinary variants the guard is the tag bound. For pinned
-- variants it also records placement and separation of the tag.
def stored_fields (guard : Nat → Prop) (rem : Nat → Shell R)
    (cs : Nat → List (Cell R)) (α : Option Lifetime) (m : Model)
    : Assertion R :=
  let k := variant_number m
  let shell :=
    match α with
    | none => (rem k).owned
    | some a => (rem k).lent a
  given
    (guard k
      ∧ m = .pair (.number k) (right_of m)
      ∧ trimmed (cs k).length (right_of m) = right_of m)
    (shell ∗ field_claims α (cs k) (right_of m))

structure StoredData (S : Setting R) (outer : Cell R) (valid : Model → Ends → Prop)
    (guard : Nat → Prop) (rem : Nat → Shell R) (cs : Nat → List (Cell R))
    : Prop where
  readable
    : ∀ k,
        CanShare S (variant_shell (guard k) (rem k)).owned
          (variant_shell (guard k) (rem k)).lent
  place : ∀ m, outer.full m = S.observed (valid m) ∗ stored_fields guard rem cs none m
  room : ∀ k, guard k → Entails ((rem k).owned ∗ rooms (cs k)) outer.empty
  shared
    : ∀ m α (σ : Token),
        σ.lifetime ⊑ α
        → Entails
            (S.world
              ∗ S.observed (valid m)
              ∗ stored_fields guard rem cs (some α) m
              ∗ alive S σ)
            (upd (S.world ∗ outer.lent α m ∗ alive S σ))

variable {C : Cell R} {valid : Model → Ends → Prop} {guard : Nat → Prop}
  {rem : Nat → Shell R} {cs : Nat → List (Cell R)}

private theorem pack_fields (k : Nat) (x : Model) (α : Option Lifetime)
    : Entails
        (given (guard k)
            (match α with
              | none => (rem k).owned
              | some a => (rem k).lent a)
          ∗ read_cell α (field_cells (cs k)) x)
        (stored_fields guard rem cs α (.pair (.number k) x)) := by
  rw [fields_shape]
  rintro _ _ ⟨a,b,j,⟨bound,word⟩,shape,fields⟩
  exact ⟨⟨bound,rfl,shape⟩,a,b,j,word,fields⟩

private theorem storage_laws (h : StoredData S C valid guard rem cs)
    : IsPart
        ⟨
          id,
          fun k => variant_shell (guard k) (rem k),
          fun k x => .pair (.number k) x,
          right_of,
          valid
        ⟩
        S C (fun k => field_cells (cs k)) where
  can_share := h.readable
  content_is _ _ := rfl
  take_apart m := by
    rw [h.place]
    apply frame (entails_refl _)
    rintro _ _ ⟨⟨bound,eq,trim⟩,a,b,j,word,fields⟩
    refine ⟨variant_number m,right_of m,eq,a,b,j,⟨bound,word⟩,?_⟩
    exact (same (fields_shape none _ _).symm) _ _ ⟨trim,fields⟩
  put_together k x := by
    rw [h.place]
    exact frame (entails_refl _) (pack_fields k x none)
  emptied_together k := by
    rintro u r ⟨a,b,j,⟨bound,word⟩,empty⟩
    exact h.room k bound u r ⟨a,b,j,word,same (fields_empty _) u b empty⟩
  lent_together k x α σ le := by
    refine Entails.then' ?_ (h.shared (.pair (.number k) x) α σ le)
    apply frame (entails_refl _)
    apply frame (entails_refl _)
    exact (same (sep_assoc _ _ _).symm).then' (frame (pack_fields k x (some α)) (entails_refl _))

theorem variant_laws {n : Nat} (h : StoredData S C valid (· < n) rem cs)
    : IsPart (variant_part n rem valid) S C (fun k => field_cells (cs k)) :=
  storage_laws h

theorem pinned_laws {n : Nat} {D : Rattle.Language.Declarations}
    {c : Rattle.Language.Concrete} {p : Rattle.Language.Pointer}
    (h : StoredData S C valid (MayLieAt D c p n) rem cs)
    : IsPart (pinned_part D c p n rem valid) S C (fun k => field_cells (cs k)) :=
  storage_laws h

open Rattle.Language

def element_cells (cell : Pointer → Cell R) : Nat → (Nat → Pointer) → List (Cell R)
  | 0, _ => []
  | n + 1, p => cell (p 0) :: element_cells cell n (fun i => p (i + 1))

theorem as_fields (cell : Pointer → Cell R) (n : Nat) (p : Nat → Pointer)
    : elements_cell cell n p = field_cells (element_cells cell n p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact congrArg (pair_cell _) (ih (fun i => p (i+1)))

-- Array ownership drops the single variant tag. The location proof is
-- recovered on opening and required on every path that rebuilds storage.
structure StoredArray (S : Setting R) (outer : Cell R) (placed : Prop) (shell : Shell R)
    (elements : List (Cell R))
    : Prop where
  readable : placed → CanShare S shell.owned shell.lent
  place
    : ∀ m,
        outer.full m
        = Rattle.Assertions.given (placed ∧ trimmed elements.length m = m)
            (shell.owned ∗ field_claims none elements m)
  room : placed → Entails (shell.owned ∗ rooms elements) outer.empty
  shared
    : ∀ m α (σ : Token),
        σ.lifetime ⊑ α
        → placed
        → trimmed elements.length m = m
        → Entails (S.world ∗ shell.lent α ∗ field_claims (some α) elements m ∗ alive S σ)
            (upd (S.world ∗ outer.lent α m ∗ alive S σ))

theorem array_laws {placed : Prop} {shell : Shell R} {cell : Pointer → Cell R}
    {n : Nat} {p : Nat → Pointer}
    (h : StoredArray S C placed shell (element_cells cell n p))
    : IsPlainPart (stored_part (fun _ : PLift placed => shell)) S C
        (fun _ => elements_cell cell n p) := by
  rw [as_fields]
  let es := element_cells cell n p
  constructor
  · exact fun i => h.readable i.down
  · exact fun _ _ => rfl
  · intro m
    rw [h.place]
    rintro u _ ⟨⟨found,shape⟩,a,b,j,word,fields⟩
    exact ⟨⟨found⟩,m,rfl,a,b,j,word,same (fields_shape none es m).symm u b ⟨shape,fields⟩⟩
  · intro i m
    change Entails _ (C.full m)
    rw [h.place]
    rintro u _ ⟨a,b,j,word,body⟩
    obtain ⟨shape,fields⟩ := same (fields_shape none es m) u b body
    exact ⟨⟨i.down,shape⟩,a,b,j,word,fields⟩
  · intro i
    exact (frame (entails_refl _) (same (fields_empty es))).then' (h.room i.down)
  · intro i m α σ le
    rintro u r ⟨w,s,j,world,a,b,j',word,c,d,j'',body,token⟩
    obtain ⟨shape,fields⟩ := same (fields_shape (some α) es m) u c body
    exact h.shared m α σ le i.down shape u r ⟨w,s,j,world,a,b,j',word,c,d,j'',fields,token⟩

end Rattle.Typing.Holders
