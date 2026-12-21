-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From rattle/logic/triples/src/{Fold,Measure}.antt.
module

public import Rattle.Logic.Semantics.Denotation.Denotation

@[expose] public section
namespace Rattle.Triples
open Rattle.Denotation

inductive Depth where
  | bounded (chains calls : Nat)
  | unbounded

inductive Measure where
  | no_calls
  | above_both (a b : Measure)
  | above_all (f : Nat → Measure)
  | at_depth (depth : Depth) (m : Measure)

structure Fold where
  may_abort : Bool
  only : Option (Builtin → Bool)
  measure : Option Measure
  runs_on : Bool

def partial_fold : Fold := ⟨true, none, none, false⟩
def IsTotal (f : Fold) : Prop := f.measure.isSome ∧ f.runs_on = false

def Allows (f : Fold) (o : Builtin) : Prop :=
  match o with
  | .abort .user_abort => f.may_abort = true
  | .abort .heap_overflow
  | .spawn ..
  | .system_call ..
  | .on_world (.plain (.map_pages ..))
  | .on_world (.plain (.unmap_pages ..))
  | .on_world (.remap_pages ..)
  | .on_world (.wait ..)
  | .on_world (.wake ..) => f.only.all (· o) = true
  | _ => True

def counts_as : Builtin → Builtin
  | .system_call name args =>
      if Language.is_report name then .abort .user_abort else .system_call name args
  | o => o

structure Claim where
  thread : Nat
  fold : Fold

def IsShallower : Depth → Depth → Prop
  | .unbounded, _ => False
  | .bounded .., .unbounded => True
  | .bounded a m, .bounded b n => a < b ∨ (a = b ∧ m < n)

inductive Below (Step : Measure → Measure → Prop) : Measure → Measure → Prop where
  | first_below {m n} : Below Step m (.above_both m n)
  | second_below {m n} : Below Step n (.above_both m n)
  | one_below {each : Nat → Measure} (i : Nat) : Below Step (each i) (.above_all each)
  | none_below {d m} : Below Step .no_calls (.at_depth d m)
  | by_step {m n} : Step m n → Below Step m n
  | trans {l m n} : Below Step l m → Below Step m n → Below Step l n

inductive ByDepth : Measure → Measure → Prop where
  | same_depth {d m n}
    : Below (fun _ _ => False) m n → ByDepth (.at_depth d m) (.at_depth d n)
  | shallower {d e m n} : IsShallower d e → ByDepth (.at_depth d m) (.at_depth e n)

def may_deadlock (f : Fold) := f.measure.isNone || f.runs_on

def Includes (a b : Fold) :=
  match a.only with
  | none => b.may_abort = true → a.may_abort = true
  | some _ => ∀ o, Allows b o → Allows a o

def Falls (a b : Fold) :=
  match a.measure, b.measure with
  | none, _ => True
  | some _, none => False
  | some m, some n => Below ByDepth n m ∧ (b.runs_on = true → a.runs_on = true)

def CanCall (a b : Fold) :=
  Includes a b ∧ (Falls a b ∨ (a.runs_on = true ∧ b.measure = none))

end Rattle.Triples
