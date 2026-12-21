-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/typing/src/Holders/Objects.antt
-- Reference: rattle/logic/specs/src/Objects.antt
-- Reference: rattle/logic/contracts/src/Proofs/Dyn.antt
module

public import Rattle.Logic.Typing.Holders.Pair

@[expose] public section
namespace Rattle.Typing.Holders
open Rattle.Assertions Rattle.Language Rattle.Ownership

def wide_pointer (c : Concrete) (p : Pointer) (table : Value) : Value :=
  .aggregate c 0 (.next_value (.ptr p) (.next_value table .no_values))

structure Words (c : Concrete) (v : Value) where
  address : Pointer
  table : Value
  are : wide_pointer c address table = v

-- The index is an interpreted implementation name. Its table assertion
-- includes proof that the implementation is listed for this object.
structure ObjectView (R : Resources) (I : Type) where
  concrete : Concrete
  listed : I → Prop
  table_resource : I → Model → Value → Assertion R
  thin : I → Pointer → Cell R

variable {R : Resources.{0}} {I : Type} {S : Setting R} {ϝ : Lifetime}
  {E : Atoms} {s : Scope} {L : Loans}

-- The same listing fact also guards the hidden reference upstream.
-- Here the assertion for the table already implies that pure fact.
def ObjectView.table (d : ObjectView R I) (i : I) (tag : Model) (t : Value) :=
  given (d.listed i) (d.table_resource i tag t)

def TableTwice (d : ObjectView R I) :=
  ∀ i tag t, Entails (d.table i tag t) (d.table i tag t ∗ d.table i tag t)

variable (d : ObjectView R I) (r : Value)

def object_payload (P : Cell R → Model → Assertion R) (m : Model) :=
  someA
    fun w : Words d.concrete r =>
      someA
        fun i =>
          someA
            fun tag =>
              someA
                fun x =>
                  given (.pair tag x = m)
                    (d.table i tag w.table ∗ P (d.thin i w.address) x)

def object_cell : Cell R :=
  ⟨object_payload d r Cell.full,emp,fun α => object_payload d r (fun c => c.lent α)⟩

-- A table is persistent. The reference uses the object's loan tree
-- directly. Only the outer wrapper selects a variant.
def object_form (S : Setting R) (form : ∀ i p, Form (d.thin i p))
    : Form (object_cell d r) where
  State := Words d.concrete r × Model × Later
  value z π := .pair z.2.1 (z.2.2 π)
  apart E s L z :=
    someA
      fun i =>
        d.table i z.2.1 z.1.table ∗ holding S (form i z.1.address) E s L z.2.2

variable {d} (B : Rules S) {form : ∀ i p, Form (d.thin i p)}
include B

private theorem object_split (form : ∀ i p, Form (d.thin i p)) (m : Model)
    (g : IsUnguarded L)
    : Entails ((object_cell d r).full m)
        (holding_apart S (object_form d r S form) E s L (fun _ => m)) := by
  rintro u b ⟨w,i,tag,x,rfl,h⟩
  let z := (w,tag,fun _ : Ends => x)
  exact ⟨z,b,R.unit,R.right_unit _,⟨i,
    frame (entails_refl _) (full B (form i w.address) E s x g) u b h⟩,
    B.always (fun _ => rfl) u _ trivial⟩

private theorem object_valued (P : Cell R → Model → Assertion R)
    (i : I) (w : Words d.concrete r) (tag : Model) (v : Later)
    : Entails (d.table i tag w.table ∗ valued S (P (d.thin i w.address)) v)
        (valued S (object_payload d r P) (fun π => .pair tag (v π))) := by
  rintro u b ⟨a,c,j,t,x,h⟩
  refine ⟨.pair tag x,?_⟩
  apply (same (sep_assoc _ _ _).symm).then' _ u b ⟨a,c,j,t,h⟩
  exact frame (fun _ _ p => ⟨w,i,tag,x,rfl,p⟩)
    (observation B (fun _ e => congrArg (Model.pair tag) e))

theorem «hiding» (twice : TableTwice d) (H : ∀ i p, Holder S ϝ (form i p))
    : Holder S ϝ (object_form d r S form) := by
  let A := object_form d r S form
  have pack (E s L) (z : A.State) (i : I) :
      Entails (d.table i z.2.1 z.1.table ∗ holding S (form i z.1.address) E s L z.2.2)
        (holding_apart S A E s L (A.value z)) :=
    Entails.then' (Q := A.apart E s L z) (fun _ _ h => ⟨i,h⟩) (state_at B A.value (A.apart E s L) z)
  constructor
  · exact fun _ => forget
  · rintro E F s L K z fit u b ⟨i,h⟩
    exact ⟨i,frame (entails_refl _) (weaken (H i z.1.address) fit) u b h⟩
  · exact fun _ _ _ _ m _ g _ => pure_step (object_split r B form m g)
  · intro E σ s L z use free
    apply cases_step
    intro i
    exact finish (on_each (pure_step (entails_refl _)) (rejoin B (H i z.1.address) use free))
      (object_valued r B Cell.full i z.1 z.2.1 z.2.2)
  · exact fun _ _ _ _ _ _ => pure_step forget
  · intro E σ s L z use may
    apply cases_step
    intro i
    exact finish (on_each (pure_step (entails_refl _)) (tidy B (H i z.1.address) use may))
      (pack _ _ _ z i)
  · rintro E s L z ok u b ⟨i,h⟩
    apply (frame (B.already (age := s.age) (κ := s.bound)) (returns B (H i z.1.address) ok)).then' _ u b h
    exact B.later (object_valued r B Cell.full i z.1 z.2.1 z.2.2)
  · intro E σ s L z α may
    apply cases_step
    intro i
    apply finish (on_each (pure_step (twice i z.2.1 z.1.table)) (share B (H i z.1.address) may))
    exact interchange.then' (frame (pack _ _ _ z i)
      (object_valued r B (fun c => c.lent α) i z.1 z.2.1 z.2.2))
  · intro E σ s L z use ok
    apply cases_step
    intro i
    apply finish (on_each (pure_step (entails_refl _)) (settle B (H i z.1.address) use ok))
    rw [← sep_assoc]
    apply frame (pack _ _ _ z i)
    rintro u b ⟨x,h⟩
    exact ⟨.pair z.2.1 x,frame (entails_refl _) (observation B (p := fun π => z.2.2 π = x)
      (fun _ e => congrArg (Model.pair z.2.1) e)) u b h⟩

theorem enter_object (form : ∀ i p, Form (d.thin i p)) (E : Atoms) (σ : Token)
    (s : Scope) (L : Loans) (v : Later) (ok : IsPresent L)
    : Steps S E σ (holding S (object_form d r S form) E s L v)
        (someA
          fun w : Words d.concrete r =>
            someA
              fun tag =>
                someA
                  fun i =>
                    d.table i tag w.table
                    ∗ holding S (form i w.address) E s L (fun π => right_of (v π))
                    ∗ ends_as S v (fun π => .pair tag (right_of (v π)))) := by
  let A := object_form d r S form
  have split : Steps S E σ (holding S A E s L v) (holding_apart S A E s L v) := by
    apply present B ok
    · intro m g
      exact pure_step ((frame (object_split r B form m g) (entails_refl _)).then'
        (state_as B A.value (A.apart E s L) v (fun _ => m)))
    · exact fun z => pure_step (fun _ _ h => ⟨z,h⟩)
  apply finish split
  rintro u b ⟨⟨w,tag,x⟩,a,c,j,⟨i,h⟩,eq⟩
  let inner := fun π => right_of (v π)
  have obs : Entails (ends_as S v (fun π => .pair tag (x π)))
      (ends_as S inner x ∗ ends_as S v (fun π => .pair tag (inner π))) := by
    apply (B.copy _).then'
    exact frame (observation B (fun _ e => congrArg right_of e))
      (observation B (fun _ e => e.trans (congrArg (Model.pair tag) (congrArg right_of e.symm))))
  refine ⟨w,tag,i,?_⟩
  apply (frame (entails_refl _) obs).then' _ u b ⟨a,c,j,h,eq⟩
  rw [sep_assoc,← sep_assoc (holding _ _ _ _ _ _)]
  exact frame (entails_refl _)
    (frame
      (state_as B (stance_value (form i w.address)) (stance S (form i w.address) E s L)
        inner x)
      (entails_refl _))

theorem leave_object (form : ∀ i p, Form (d.thin i p)) (E : Atoms) (s : Scope) (L : Loans)
    (i : I) (w : Words d.concrete r) (tag : Model) (v : Later)
    : Entails (d.table i tag w.table ∗ holding S (form i w.address) E s L v)
        (holding S (object_form d r S form) E s L (fun π => .pair tag (v π))) :=
  fun u b h =>
    ⟨
      .in_parts (w,tag,v),
      b,
      R.unit,
      R.right_unit _,
      ⟨i,h⟩,
      B.always (fun _ => rfl) u _ trivial
    ⟩

end Rattle.Typing.Holders
