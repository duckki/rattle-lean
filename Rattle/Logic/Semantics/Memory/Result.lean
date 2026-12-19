-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/memory/src/Result.antt

module

@[expose] public section
namespace Rattle.Memory

inductive Result (A : Type) where
  | done : A → Result A
  | undefined : Result A
  | impossible : Result A
  deriving Repr

open Result

def bind {A B : Type} : Result A → (A → Result B) → Result B
  | done a, next => next a
  | undefined, _ => undefined
  | impossible, _ => impossible

instance : Monad Result where
  pure := done
  bind := bind

instance {B : Type} : HAndThen (Result Unit) (Result B) (Result B) where
  hAndThen := bind

def require (holds : Bool) : Result Unit := cond holds (done ()) undefined

def required {A : Type} : Option A → Result A
  | some a => done a
  | none => undefined

def assume (holds : Bool) : Result Unit := cond holds (done ()) impossible

def assumed {A : Type} : Option A → Result A
  | some a => done a
  | none => impossible

end Rattle.Memory
