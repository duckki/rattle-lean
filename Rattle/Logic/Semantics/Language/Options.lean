-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/language/src/Options.antt

module

public import Rattle.AnTT.Native

@[expose] public section
namespace Rattle.Language

-- Helpers for `Option` and `List`. Unlike those in antt's library, they always unfold.
def only_if {A : Type} : Bool → A → Option A
  | condition, a => cond condition (some a) none

def bind {A B : Type} : Option A → (A → Option B) → Option B
  | (some a), f => f a
  | none, _ => none

def is_some {A : Type} : Option A → Bool
  | some _ => true
  | none => false

def traverse {A B : Type} : (A → Option B) → List A → Option (List B)
  | _, [] => some []
  | f, (first :: rest) =>
      bind (f first) fun b => bind (traverse f rest) fun others => some (b :: others)

def «repeat» {A : Type} : Nat → A → List A
  | 0, _ => []
  | (Nat.succ n), a => a :: «repeat» n a

def all {A : Type} : (A → Bool) → List A → Bool
  | _, [] => true
  | test, (first :: rest) => test first && all test rest

def find {A : Type} : (A → Bool) → List A → Option A
  | _, [] => none
  | test, (first :: rest) =>
      let later := find test rest;
      cond (test first) (some first) later

def any {A : Type} : (A → Bool) → List A → Bool
  | _, [] => false
  | test, (first :: rest) => test first || any test rest

def without {A : Type} : (A → Bool) → List A → List A
  | _, [] => []
  | test, (first :: rest) =>
      let kept := without test rest;
      cond (test first) kept (first :: kept)

def pair_up {A B C : Type} : (A → B → C) → List A → List B → List C
  | f, (a :: left), (b :: right) => f a b :: pair_up f left right
  | _, _, _ => []

end Rattle.Language
