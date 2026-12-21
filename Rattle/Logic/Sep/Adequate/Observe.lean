-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Call-specific guarantees from sep/src/Adequate/{Calls,Limits}.antt.
module

public import Rattle.Logic.Sep.Adequate.Conclusion

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Trees
  Rattle.Triples

variable {R : Resources.{0}} {L : Logic R} {p : Program} {me : Nat} {f : Fold}

open Rattle.Triples.State Rattle.Ownership
variable {C : Type} {m : RunClaims} {w : World} {n : Nat} {v : View} {F : Pred C}
  {interpret : C → Pred C} {D : Declarations} {contracts : Contracts C}
local notation "M" => Typing.Setting.logic (Stored.setting interpret D m contracts)

open Machine.Thread
variable {ts us : List Thread} {t s : Thread} {a : Plan} {b : Books} {u : World}
  {A : Logic (space C)} {i : Invocation}

variable {k : Caller} {cs : List Caller} {scope : Scope} {P G : Assertion R}

/-- Anyone who can start the call can select a row satisfying the
requested property without enlarging the permitted operations. -/
def CanSelect (L : Logic R) (i : Invocation) (claim : Fold → Prop) :=
  ∀ me z,
    Entails (L.pre me i z)
      (shift L
        (someA
          fun y =>
            given (claim (L.fold i y) ∧ Includes (L.fold i z) (L.fold i y))
              (L.pre me i y)))

def AlwaysTotal (L : Logic R) (i : Invocation) := CanSelect L i IsTotal

def AlwaysWithin (L : Logic R) (limit : Fold) (i : Invocation) :=
  CanSelect L i (Includes limit)

def thread_in : Machine.State → Nat → Option Thread
  | .running ts _, id => ts[id]?
  | .halted .., _ => none

def StaysInside (run : Run p) (me since : Nat) (k : Caller) (cs : List Caller) :=
  ∀ j v, since < j → thread_in (run.state j) me ≠ some (at_node (root (k v)) cs)

def CallReturns (L : Logic R) (p : Program) (main i : Invocation)
    (source : Machine.State → Prop := Starts p main) :=
  ∀ run : Run p,
    source (run.state 0)
    → NeverHalts run
    → IsFair (may_hang L) run
    → GoesQuiet L run
    → ∀ me since k cs,
        mover (run.step since) = some (me,at_node (.op (.inr i) k) cs)
        → ¬ StaysInside run me since k cs

-- Keep the caller's resources in the frame. The new row only has to
-- reach the continuation, so it need not establish the old postcondition.
theorem observe {claim : Fold → Prop} {scope' : Scope}
    (bodies : Bodies L p) (obj : ObjectiveState L) (select : CanSelect L i claim)
    (exit : scope'.exit = some (k,cs))
    (use : ∀ f, claim f → Within L.program_fold f → Allowed L me scope' f)
    (act : Exposed L p me scope (at_node (.op (.inr i) k) cs) a P)
    (h : AtSeat L w n me P G)
    : ∃ a P,
        Exposed L p me scope' (at_node (.op (.inr i) k) cs) a P
        ∧ AtSeat L w n me P G := by
  cases act with
  | @action f job _ K Q _ rest J _ lim action next =>
      have start : Entails Q (starts L f me i K) := by
        cases action with
        | usual => exact to_rule f me (.inr i) K
        | first => exact fun _ _ ⟨z,h,g⟩ => ⟨z,h.1,g⟩
      obtain ⟨z,hz⟩ := ((separate h).mapAt start).extractAt
      obtain ⟨inc,g⟩ := hz.factAt
      obtain ⟨y,hy⟩ := (shift_live obj ((separate g).mapAt (select me z))).extractAt
      obtain ⟨⟨yes,sub⟩,pre⟩ := hy.factAt
      have ok := use _ yes (fun o a => lim.program o (includes inc o (includes sub o a)))
      obtain ⟨j,first⟩ := first_budget bodies me scope' i
      let K' := L.post me i y
      let B := opening L (L.fold i y) me scope' i K'
      have own : Entails (L.pre me i y) B := by
        intro v r x
        have refl : Includes (L.fold i y) (L.fold i y) := by
          unfold Includes; split <;> intros <;> assumption
        refine ⟨y,⟨refl,ok.total⟩,r,R.unit,R.right_unit _,x,?_⟩
        intro value u _ a b j h
        exact (K' value).mono (fun _ => id) (R.comm j) h
      let J' := (allA fun v => wand (L.post me i z v) (K v)) ∗ J
      refine ⟨[j],B ∗ J',.action (op := .inr i) (K := K') (J := J') ok (.first first)
        (fun x => .arrived ⟨k,cs,x,exit,rfl⟩),?_⟩
      rw [show B ∗ J' = (B ∗ (allA fun v => wand (L.post me i z v) (K v))) ∗ J
        from (sep_assoc ..).symm]
      exact combine (combine (pre.mapAt own))

theorem call_taken (move : StepBy p ts w me (at_node (.op (.inr i) k) cs) (.running us u))
    : us = ts.set me (at_node (root (enter p i)) (k :: cs))
      ∧ u = w
      ∧ setback L move = false := by
  cases move with
  | moves step => cases step; exact ⟨rfl,rfl,rfl⟩

end Rattle.Sep.Adequate
