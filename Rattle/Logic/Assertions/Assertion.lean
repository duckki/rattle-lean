-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from rattle/logic/assertions/src/Assertion.antt and
-- rattle/logic/specs/src/Proofs/SepScript.antt.

module

public import Rattle.Logic.Semantics.Machine.History

@[expose] public section
namespace Rattle.Assertions
open Rattle.Machine (View)

universe u

-- The graph of partial composition. Incompatible resources have no join.
structure Resources where
  Carrier : Type u
  unit : Carrier
  join : Carrier → Carrier → Carrier → Prop
  unique : ∀ {a b x y}, join a b x → join a b y → x = y
  comm : ∀ {a b x}, join a b x → join b a x
  assoc : ∀ {a b c x y}, join a b x → join x c y → ∃ z, join b c z ∧ join a z y
  right_unit : ∀ a, join a unit a
  core
    : ∀ a,
        ∃ m,
          join m m m
          ∧ (∃ r, join m r a)
          ∧ ∀ i, join i i i → (∃ r, join i r a) → ∃ r, join i r m

variable {R : Resources.{u}}

def Grows (v w : View) : Prop := ∀ i, v i = true → w i = true

structure Assertion (R : Resources.{u}) where
  holds : View → R.Carrier → Prop
  mono : ∀ {v w r s t}, Grows v w → R.join r s t → holds v r → holds w t

def Entails (P Q : Assertion R) : Prop := ∀ v r, P.holds v r → Q.holds v r

def emp : Assertion R := ⟨fun _ _ => True, fun _ _ _ => trivial⟩
def never : Assertion R := ⟨fun _ _ => False, fun _ _ h => h⟩

def sep (P Q : Assertion R) : Assertion R where
  holds v r := ∃ a b, R.join a b r ∧ P.holds v a ∧ Q.holds v b
  mono := by
    rintro v w r s t grows j ⟨a,b,h,hp,hq⟩
    obtain ⟨bs,hbs,ht⟩ := R.assoc h j
    exact ⟨a, bs, ht, P.mono grows (R.right_unit a) hp, Q.mono grows hbs hq⟩

def wand (P Q : Assertion R) : Assertion R where
  holds v r := ∀ w, Grows v w → ∀ s t, R.join r s t → P.holds w s → Q.holds w t
  mono := by
    intro v w r s t grows j h x more a b k hp
    obtain ⟨ra,hra,hb⟩ := R.assoc (R.comm j) k
    exact Q.mono (fun _ => id) (R.comm hb) (h x (fun i e => more i (grows i e)) a ra hra hp)

-- An update preserves compatibility with every possible frame.
def upd (P : Assertion R) : Assertion R where
  holds v r := ∀ f, (∃ x, R.join r f x) → ∃ b, P.holds v b ∧ ∃ y, R.join b f y
  mono := by
    rintro v w r s t grows j h f ⟨x,k⟩
    obtain ⟨sf,hsf,hx⟩ := R.assoc j k
    obtain ⟨b,hb,y,hy⟩ := h sf ⟨x,hx⟩
    obtain ⟨bs,hbs,hy'⟩ := R.assoc (R.comm hsf) (R.comm hy)
    exact ⟨bs, P.mono grows (R.comm hbs) hb, y, R.comm hy'⟩

def seen (v : View) : Assertion R where
  holds w _ := Grows v w
  mono := fun grow _ h i e => grow i (h i e)

def at_view (P : Assertion R) (v : View) : Assertion R where
  holds _ := P.holds v
  mono := fun _ j => P.mono (fun _ => id) j

def Objective (P : Assertion R) := ∀ v w r, P.holds v r → P.holds w r

def someA {A : Sort _} (P : A → Assertion R) : Assertion R where
  holds v r := ∃ a, (P a).holds v r
  mono := by
    rintro _ _ _ _ _ grows j ⟨a,h⟩
    exact ⟨a,(P a).mono grows j h⟩

def allA {A : Sort _} (P : A → Assertion R) : Assertion R where
  holds v r := ∀ a, (P a).holds v r
  mono := fun grows j h a => (P a).mono grows j (h a)

def given (fact : Prop) (P : Assertion R) := someA (fun _ : fact => P)
def either (P Q : Assertion R) := someA fun b : Bool => if b then P else Q

abbrev Hypotheses (R : Resources) := List (String × Assertion R)

def held : Hypotheses R → Assertion R
  | [] => emp
  | h :: rest => sep h.2 (held rest)

end Rattle.Assertions
