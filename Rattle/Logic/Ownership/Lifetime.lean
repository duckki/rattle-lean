-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From rattle/logic/ownership/src/{Model,Ends,Lifetime,Tokens}.antt,
-- assertions/src/Shares.antt and typing/src/Context/Pieces.antt.
module

@[expose] public section
namespace Rattle.Ownership

inductive Model where
  | number (n : Nat)
  | pair (a b : Model)
deriving DecidableEq

def nil : Model := .number 0

def left_of : Model → Model
  | .pair a _ => a
  | _ => nil

def right_of : Model → Model
  | .pair _ b => b
  | _ => nil

def number_of : Model → Nat
  | .number n => n
  | _ => 0

def listed : List Model → Model
  | [] => nil
  | x :: xs => .pair x (listed xs)

def unlisted : Model → List Model
  | .pair first rest => first :: unlisted rest
  | .number _ => []

def model_at : List Model → Nat → Model
  | [], _ => nil
  | x :: _, 0 => x
  | _ :: xs, i + 1 => model_at xs i

theorem unlisted_listed (xs : List Model) : unlisted (listed xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [listed,unlisted,ih]

abbrev Ends := Nat → Model
abbrev Lifetime := List Nat
abbrev Regions := Nat → Lifetime

def Among (a : Nat) : Lifetime → Prop
  | [] => False
  | b :: κ => a = b ∨ Among a κ

theorem among_iff (a : Nat) (κ : Lifetime) : Among a κ ↔ a ∈ κ := by
  induction κ with
  | nil => simp [Among]
  | cons b κ ih => simp [Among,ih]

def meet : Lifetime → Lifetime → Lifetime
  | [], β => β
  | a :: α, β => a :: meet α β

theorem meet_eq_append (α β : Lifetime) : meet α β = α ++ β := by
  induction α with
  | nil => rfl
  | cons a α ih => simp [meet,ih]

-- Every atom of β is in α. Thus α ends no later than β.
def EndsByLifetime (α β : Lifetime) : Prop := ∀ a ∈ β, a ∈ α
scoped infix:50 " ⊑ " => EndsByLifetime

theorem ends_by_atoms (α β : Lifetime) : α ⊑ β ↔ ∀ a, Among a β → Among a α := by
  simp only [EndsByLifetime,among_iff]

inductive Share where
  | whole
  | half (q : Share)
deriving DecidableEq

abbrev Portion := Nat → Share
def entire : Portion := fun _ => .whole

structure Token where
  lifetime : Lifetime
  portions : Nat → Portion

def doubled : Nat → Nat
  | 0 => 1
  | k + 1 =>
      let n := doubled k;
      n + n

theorem doubled_eq_pow (k : Nat) : doubled k = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [doubled,ih,Nat.pow_succ,Nat.mul_two]

def half_portion (q : Portion) : Portion := fun i => .half (q i)

def halved (t : Token) : Token :=
  {t with portions := fun i => half_portion (t.portions i)}

def before (q : Portion) (rest : Nat → Portion) : Nat → Portion
  | 0 => q
  | i + 1 => rest i

def with_atom (a : Nat) (q : Portion) (t : Token) : Token :=
  ⟨a :: t.lifetime,before q t.portions⟩

def halved_times : Nat → Portion → Portion
  | 0, q => q
  | n + 1, q => halved_times n (half_portion q)

def piece_of (most : Nat) (q : Portion) := halved_times most (half_portion q)

end Rattle.Ownership
