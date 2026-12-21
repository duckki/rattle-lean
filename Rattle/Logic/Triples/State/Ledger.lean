-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From rattle/logic/triples/src/State/{Book,Ledger,Roll}.antt.
module

public import Rattle.Logic.Triples.State.Model

@[expose] public section
namespace Rattle.Triples.State
open Rattle.Assertions Rattle.Machine

abbrev Debts := Nat → List Obligation
abbrev Promises := Nat → Option (Futex × Stage)

def Owed (debts : Debts) (o : Obligation) := o ∈ debts (owner_of o.name)

def Stands (debts : Debts) (woken : Nat → View) (i : Nat) : Option (Futex × Stage) → Prop
  | none => True
  | some (f,.due v) => Owed debts ⟨i,f⟩ ∨ Grows v (woken f.address)
  | some (f,_) => Owed debts ⟨i,f⟩

def IsFirm : Stage → Prop
  | .quiet | .parting => False
  | _ => True

def Covered (debts : Debts) (promises : Promises) (f : Futex) :=
  (∃ i s, promises i = some (f,s) ∧ IsFirm s ∧ Owed debts ⟨i,f⟩)
  ∨ ∃ i g,
      promises i = some (g,.forsaken)
      ∧ g.level = f.level
      ∧ g.credits = f.credits
      ∧ g.place = 0
      ∧ g.sole = none

def Pays (paid : List Obligation) (i : Nat) : Option (Futex × Stage) → Prop
  | none => True
  | some (f,s) => IsFirm s → (⟨i,f⟩ : Obligation) ∈ paid

structure Book where
  debts : Debts
  promises : Promises
  relies : Reliance
  woken : Nat → View
  stands : ∀ i, Stands debts woken i (promises i)
  covered : ∀ t f, relies t = some f → Covered debts promises f
  retired : List Obligation
  absent : ∀ o ∈ retired, ¬ Owed debts o
  paid : List Obligation
  pays : ∀ i, Pays paid i (promises i)

variable (C : Type)
def entries : List Obligation → Pred C
  | [] => emp
  | o :: rest => sep (entry C .retired rest.length o) (entries rest)

def archive (os : List Obligation) := sep (unused C .retired os.length) (entries C os)

def receipt (o : Obligation) :=
  either (someA fun i => given (i < o.futex.credits) (posted C i (.is_kept o)))
    (given (o.futex.sole = some o.name) emp)

def receipts : List Obligation → Pred C
  | [] => emp
  | o :: rest => sep (receipt C o) (receipts rest)

def pages (b : Book) :=
  sep (halves C .owed b.debts)
    (sep (halves C .promises b.promises)
      (sep (reported C b.relies b.woken)
        (sep (someA (halves_from C .promises none))
          (sep (archive C b.retired) (receipts C b.paid)))))

def slot (m : RunClaims) (t : Nat) : Stake → Pred C
  | .vacant => enrolled C t
  | .held p => running C m p
  | .released => leaving C t

def all_slots (m : RunClaims) (stakes : Nat → Stake) :=
  someA
    fun n =>
      given (∀ t, n ≤ t → stakes t = .vacant)
        (sep (Ghost.each_below n fun t => slot C m t (stakes t))
          (supply C .receipts () n))

def roll (m : RunClaims) :=
  let gate :=
    either (given (m.retires_main = false) (var C .closing 0 .whole false))
      (sep (all_joined C) (running C m .whole))
  sep (someA fun stakes => sep (halves C .stakes stakes) (all_slots C m stakes)) gate

def ledger (m : RunClaims) := sep (someA (pages C)) (roll C m)

end Rattle.Triples.State
