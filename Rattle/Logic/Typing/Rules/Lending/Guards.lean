-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From typing/src/Rules/Lending/Guards.antt.
module

public import Rattle.Logic.Typing.Proofs.Context
public import Rattle.Logic.Typing.Proofs.Loans

@[expose] public section
namespace Rattle.Typing.Rules
open Rattle.Assertions Rattle.Language Rattle.Sep.Statements
variable {D : Declarations} {R : Resources.{0}} {S : Setting R}
  {X : Typing D R} {Γ : Context S} {g : Assigned × Position R}

def same_keys (a b : List Key) := a == b
def has_guard (keys : List Key) (guards : List (List Key)) := guards.any (same_keys keys)
def without_guard (keys : List Key) (guards : List (List Key)) := guards.erase keys

-- A permutation of guards may move a key list as a whole. Multiplicity
-- matters, and the order inside each list is the spare token's order.
def same_guards : List (List Key) → List (List Key) → Bool
  | [], others => others.isEmpty
  | keys :: rest, others =>
      has_guard keys others && same_guards rest (without_guard keys others)

def are_live (keys : List Key) (live : List Live) :=
  keys.all (fun k => is_live_key k live)

def may_guard (most : Nat) (keys : List Key) (live : List Live)
    (guards : List (List Key)) :=
  are_live keys live && (tally guards).total < most

theorem each_live (keys : List Key) (live : List Live) (h : are_live keys live = true)
    : ∀ k ∈ keys, ∃ a, (k,a) ∈ live :=
  (live_keys_iff keys live).mp (by simpa [has_key,are_live] using h)

theorem same_guards_iff (a b : List (List Key)) : same_guards a b = true ↔ a.Perm b := by
  induction a generalizing b with
  | nil => simp [same_guards]
  | cons head tail ih =>
      have guard : has_guard head b = true ↔ head ∈ b := by simp [has_guard,same_keys]
      rw [same_guards,Bool.and_eq_true,guard,ih,without_guard]
      constructor
      · rintro ⟨mem,h⟩
        exact (h.cons head).trans (List.perm_cons_erase mem).symm
      · intro h
        have mem := h.subset (.head _)
        exact ⟨mem,List.Perm.cons_inv (h.trans (List.perm_cons_erase mem))⟩

theorem same_tally (a b : List (List Key)) (h : same_guards a b = true)
    : tally a = tally b := by
  have perm := (same_guards_iff a b).mp h
  rw [tally_counts,tally_counts]
  congr 1
  · exact perm.length_eq
  · funext k; exact (perm.filter _).length_eq

def with_guards (guards : List (List Key)) (Γ : Context S) := {Γ with guards := guards}

theorem reorder_guards (guards : List (List Key))
    (same : same_guards Γ.guards guards = true)
    (next : Derivation X (with_guards guards Γ) g)
    : Derivation X Γ g := by
  apply going_on next
  intro ended
  simp only [hypotheses,besides_variables,atoms_of,with_guards,same_tally _ _ same]
  exact entails_refl _

end Rattle.Typing.Rules
