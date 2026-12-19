-- Copyright (c) 2016 Jeremy Avigad. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jeremy Avigad, Leonardo de Moura, Mario Carneiro
-- Modified by Anthropic, 2026-12-14
-- Ported from rattle/logic/semantics/integers/src/Integer.antt

module

public import Rattle.AnTT.Native

@[expose] public section
namespace Rattle.Integers

inductive ℤ where
  | pos : Nat → ℤ
  | negsuc : Nat → ℤ
deriving Repr, BEq, DecidableEq

open ℤ

def negative : Nat → ℤ
  | 0 => pos 0
  | n + 1 => negsuc n

def difference (m n : Nat) : ℤ :=
  cond (leb n m) (pos (m - n)) (negsuc (n - Nat.succ m))

def positive_part : ℤ → Nat
  | pos n => n
  | negsuc _ => 0

def negative_part : ℤ → Nat
  | pos _ => 0
  | negsuc n => n + 1

def magnitude : ℤ → Nat
  | pos n => n
  | negsuc n => n + 1

def neg_ℤ : ℤ → ℤ
  | pos n => negative n
  | negsuc n => pos (n + 1)

def add : ℤ → ℤ → ℤ
  | pos m, pos n => pos (m + n)
  | pos m, negsuc n => difference m (n + 1)
  | negsuc m, pos n => difference n (m + 1)
  | negsuc m, negsuc n => negsuc (Nat.succ (m + n))

scoped infixl:65 " +ℤ " => add

def sub (a b : ℤ) := a +ℤ neg_ℤ b

scoped infixl:65 " -ℤ " => sub

def mul : ℤ → ℤ → ℤ
  | pos m, pos n => pos (m * n)
  | pos m, negsuc n => negative (m * (n + 1))
  | negsuc m, pos n => negative ((m + 1) * n)
  | negsuc m, negsuc n => pos ((m + 1) * (n + 1))

-- Division rounds toward zero.
def div : ℤ → ℤ → ℤ
  | pos m, pos n => pos (m / n)
  | pos m, negsuc n => negative (m / (n + 1))
  | negsuc m, pos n => negative ((m + 1) / n)
  | negsuc m, negsuc n => pos ((m + 1) / (n + 1))

def rem : ℤ → ℤ → ℤ
  | pos m, b => pos (m % magnitude b)
  | negsuc m, b => negative ((m + 1) % magnitude b)

scoped infixl:70 " *ℤ " => mul
scoped infixl:70 " /ℤ " => div
scoped infixl:70 " %ℤ " => rem

-- Division that rounds down, and its remainder, which is never negative.
def floor_div : ℤ → Nat → ℤ
  | pos m, n => pos (m / n)
  | negsuc m, n => negsuc (m / n)

def modulo : ℤ → Nat → Nat
  | pos m, n => m % n
  | negsuc m, n => n - Nat.succ (m % n)

structure LE (a b : ℤ) : Prop where
  by_parts : positive_part a + negative_part b ≤ positive_part b + negative_part a

structure LT (a b : ℤ) : Prop where
  by_parts
    : Nat.succ (positive_part a + negative_part b) ≤ positive_part b + negative_part a

scoped infix:50 " ≤ℤ " => LE
scoped infix:50 " <ℤ " => LT
scoped notation:50 a:51 " ≥ℤ " b:51 => b ≤ℤ a
scoped notation:50 a:51 " >ℤ " b:51 => b <ℤ a

def eqb_ℤ (a b : ℤ) :=
  eqb (positive_part a + negative_part b) (positive_part b + negative_part a)

def leb_ℤ (a b : ℤ) :=
  leb (positive_part a + negative_part b) (positive_part b + negative_part a)

def ltb_ℤ (a b : ℤ) :=
  ltb (positive_part a + negative_part b) (positive_part b + negative_part a)

end Rattle.Integers
