-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From rattle/logic/typing/src/Loans.antt, including the semantic join
-- conditions on lifetimes, exact guards and spare tokens.
module

public import Rattle.Logic.Typing.Loans
public import Rattle.Logic.Ownership.Lifetime

@[expose] public section
namespace Rattle.Typing
open Rattle.Ownership

abbrev Live := Key × Nat

structure Atoms where
  live : List Live
  ended : List Nat
  token : Token
  most_guards : Nat

def without_ended (E : Atoms) := {E with ended := []}

def is_live_key (key : Key) (live : List Live) := live.any (·.1 == key)

def EndsBy : List Live → Key → Lifetime → Prop
  | [], key, _ => key = forever
  | (k,a) :: rest, key, α => (key = k ∧ α ⊑ [a]) ∨ EndsBy rest key α

inductive IsAmong (E : Atoms) (keys : List Key) (α : Lifetime) : Prop where
  | still_out (k : Key) : k ∈ keys → EndsBy E.live k α → IsAmong E keys α
  | expired (a : Nat) : a ∈ E.ended → α ⊑ [a] → IsAmong E keys α

def spare_of (most : Nat) (keys : List Key) : List Live → Token → Token
  | [], t => {t with portions := fun i => piece_of most (t.portions i)}
  | (k,a) :: rest, t =>
      let s := spare_of most keys rest t
      if k ∈ keys then with_atom a (piece_of most entire) s else s

inductive IsSpare (E : Atoms) (keys : List Key) (s : Token) : Prop where
  | current_spare
    : (∀ k ∈ keys, ∃ a, (k,a) ∈ E.live) → s = spare_of E.most_guards keys E.live E.token
      → IsSpare E keys s
  | stale_spare (a : Nat) : a ∈ E.ended → s.lifetime ⊑ [a] → IsSpare E keys s

structure MarksFit (E : Atoms) (m : Marks) (F : Atoms) (n : Marks) : Prop where
  writers : ∀ α, IsAmong E m.writers α → IsAmong F n.writers α
  readers : ∀ α, IsAmong E m.readers α → IsAmong F n.readers α
  moved : has .a_move m = true → has .a_move n = true
  broken : has .a_break m = true → has .a_break n = true
  guard : m.exact.guard = n.exact.guard
  spare : ∀ keys s, m.exact.guard = some keys → IsSpare E keys s → IsSpare F keys s

structure Fits (E : Atoms) (L : Loans) (F : Atoms) (K : Loans) : Prop where
  at_path : ∀ p, MarksFit E (marks_at p L) F (marks_at p K)

theorem fits_refl (E : Atoms) (L : Loans) : Fits E L E L :=
  ⟨fun _ => ⟨fun _ => id, fun _ => id, id, id, rfl, fun _ _ _ => id⟩⟩

structure MayTidy (L : Loans) : Prop where
  unguarded : IsUnguarded L
  is_whole : IsWholeBehind L

def may_lack_value (m : Marks) : Bool :=
  has .a_writer m || has .a_move m || (has .a_break m && has .a_guard m)

def is_settled : Loans → Bool
  | .only _ => true
  | .node m a b c =>
      (!may_lack_value m && (has .a_guard m || !(any_of true [.a_move, .a_break] c)))
      && (is_settled a && (is_settled b && is_settled c))

def IsSettled : Loans → Prop
  | .only _ => True
  | .node m a b c =>
      may_lack_value m = false
      ∧ (has .a_guard m = true ∨ IsIntact c)
      ∧ IsSettled a
      ∧ IsSettled b
      ∧ IsSettled c

end Rattle.Typing
