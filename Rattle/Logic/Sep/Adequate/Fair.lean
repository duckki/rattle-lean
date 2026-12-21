-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The fair-run conclusions of sep/src/Conclusion.antt.
module

public import Rattle.Logic.Sep.Adequate.Runs

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Trees
  Rattle.Triples
variable {R : Resources.{0}} {L : Logic R} {S : Support L} {p : Program}
  {i : Invocation} {a b : Machine.State} {run : Run p}

def may_hang (L : Logic R) : MayHang
  | .at_node (.op (.inl (.on_world (.await_reply call))) _) _ => L.may_hang call.request
  | _ => false

def excused (L : Logic R) : MayHang := fun t => has_returned t || may_hang L t

def GoesQuiet (L : Logic R) (run : Run p) :=
  ∃ left : Nat → Nat, ∀ k, left k = needed L (run.step k) (left (k + 1))

def Unfinished : Machine.State → Nat → Prop
  | .running ts _, id => ∃ t, ts[id]? = some t ∧ has_returned t = false
  | .halted .., _ => False

def NeverReturns (run : Run p) (id : Nat) :=
  ∃ since, ∀ k, since ≤ k → Unfinished (run.state k) id

def MainHasReturned : Machine.State → Prop
  | .running ts w => ∃ t, ts[0]? = some t ∧ has_returned t = true ∧ is_asleep w 0 = false
  | .halted .. => False

def EndsFairly (L : Logic R) (p : Program) (i : Invocation)
    (source : Machine.State → Prop := Starts p i) :=
  ∀ r : Run p, source (r.state 0) → IsFair (may_hang L) r ∧ GoesQuiet L r → ¬ NeverHalts r

def ThreadsReturn (L : Logic R) (p : Program) (i : Invocation)
    (source : Machine.State → Prop := Starts p i) :=
  ∀ run : Run p,
    source (run.state 0)
    → NeverHalts run
    → IsFair (excused L) run
    → GoesQuiet L run
    → ∀ id, ¬ NeverReturns run id

def OthersReturn (L : Logic R) (p : Program) (i : Invocation)
    (source : Machine.State → Prop := Starts p i) :=
  ∀ run : Run p,
    source (run.state 0)
    → NeverHalts run
    → IsFair (excused L) run
    → GoesQuiet L run
    → ∀ k, MainHasReturned (run.state k) → ∀ id, 0 < id → ¬ NeverReturns run id

structure Keeps (S : Support L) (p : Program) (i : Invocation)
    (source : Machine.State → Prop := Starts p i)
    : Prop
    extends Guarantees S p i source where
  ends_fairly : may_deadlock L.program_fold = false → EndsFairly L p i source
  others_return : S.joins_all = true → OthersReturn L p i source
  threads_return
    : may_deadlock L.program_fold = false → S.joins_all = true
      → ThreadsReturn L p i source

def Halted : Machine.State → Prop
  | .running .. => False
  | .halted .. => True

def FreshSince (s : Machine.State) (step : Step p a b) :=
  Language.all (fun write => Nat.ble (access_count s) write.access) (missed_writes step)
  = true

-- During a wait the chosen driver must stay runnable. A move by that
-- thread leaves this phase unless it used a setback or missed a write
-- that had already happened when the phase began.
def Stutter (keep : Machine.State → Prop) (s : Machine.State) (driver : Nat)
    (step : Step p a b) (n m : Nat) :=
  keep b ∧ (∀ t, mover step = some (driver,t) → n = m → FreshSince s step → False)

-- An inductive local progress certificate. Recursion is on phases, not
-- on machine steps. The invariant can allow arbitrary interference.
inductive Progress (S : Support L) (p : Program) (hang : MayHang)
    (goal : Machine.State → Prop)
    : Machine.State → Prop where
  | done {s} (h : goal s) : Progress S p hang goal s
  | wait {s} (driver : Nat) (keep : Machine.State → Prop) (here : keep s)
    (runnable : ∀ x, keep x → is_runnable hang x driver = true)
    (next
      : ∀ {a b n m} (step : Step p a b),
          keep a
          → Safe S n a
          → Safe S m b
          → n = needed L step m
          → ¬ Stutter keep s driver step n m
          → Progress S p hang goal b)
    : Progress S p hang goal s

private theorem decreases (step : Step p a b) (n : Nat) : n ≤ needed L step n := by
  cases step with
  | schedules _ _ _ _ _ _ move =>
      simp only [needed,before]
      split <;> omega
  | _ => exact Nat.le_refl _

private theorem minimum (left : Nat → Nat) (i : Nat) : ∃ j, ∀ k, left j ≤ left k := by
  by_cases h : ∀ k, left i ≤ left k
  · exact ⟨i,h⟩
  · obtain ⟨j,hj⟩ := Classical.not_forall.mp h
    exact minimum left j
termination_by left i
decreasing_by omega

theorem along_from (bodies : Bodies L p) {left : Nat → Nat}
    (start : Safe S (left 0) (run.state 0))
    (quiet : ∀ k, left k = needed L (run.step k) (left (k + 1))) (k : Nat)
    : Safe S (left k) (run.state k) := by
  induction k with
  | zero => exact start
  | succ k ih =>
      rw [quiet k] at ih
      exact advance bodies (run.step k) ih

theorem along (bodies : Bodies L p) (init : Initialized S p i)
    (start : Starts p i (run.state 0)) {left : Nat → Nat}
    (quiet : ∀ k, left k = needed L (run.step k) (left (k + 1))) (k : Nat)
    : Safe S (left k) (run.state k) :=
  along_from bodies (begin_run init start) quiet k

theorem Progress.reaches {hang : MayHang} {goal : Machine.State → Prop}
    (bodies : Bodies L p) (init : Initialized S p i)
    (start : Starts p i (run.state 0)) (fair : IsFair hang run)
    (quiet : GoesQuiet L run) (h : Progress S p hang goal a)
    (now : Nat) (atNow : a = run.state now)
    : ∃ k, now ≤ k ∧ goal (run.state k) := by
  obtain ⟨left,q⟩ := quiet
  have safe := along bodies init start q
  obtain ⟨least,low⟩ := minimum left 0
  have fixed (k) (hk : least ≤ k) : left k = left least := by
    induction hk with
    | refl => rfl
    | @step j _ ih =>
        have g := decreases (L := L) (run.step j) (left (j+1))
        rw [← q] at g
        exact Nat.le_antisymm (Nat.le_trans g (Nat.le_of_eq ih)) (low _)
  induction h generalizing now with
  | done h => exact ⟨now,Nat.le_refl _,atNow ▸ h⟩
  | @wait s driver keep here runnable next ih =>
      subst s
      obtain ⟨settled,fresh⟩ := fair.to_writes now
      obtain ⟨turn,late,moves⟩ := fair.to_threads driver (now+least+settled)
      apply Classical.byContradiction
      intro never
      have stay (j : Nat) (since : now ≤ j) (k : keep (run.state j))
          : Stutter keep (run.state now) driver (run.step j) (left j) (left (j + 1)) := by
        apply Classical.byContradiction
        intro leave
        obtain ⟨t,ht,last⟩ :=
          ih (run.step j) k (safe j) (safe (j + 1)) (q j) leave (j + 1) rfl
        exact never ⟨t,by omega,last⟩
      have still (j : Nat) (hj : now ≤ j) : keep (run.state j) := by
        induction hj with
        | refl => exact here
        | @step k hk h => exact (stay k hk h).1
      have here' := still turn (by omega)
      obtain ⟨t,moved⟩ := moves (runnable _ here')
      exact (stay turn (by omega) here').2 t moved
        ((fixed turn (by omega)).trans (fixed (turn + 1) (by omega)).symm)
        (fresh turn (by omega))

-- These are local progress requirements, in addition to partial
-- correctness, only for the termination properties the program claims.
structure Liveness (S : Support L) (p : Program) (i : Invocation) : Prop where
  main
    : may_deadlock L.program_fold = false
      → ∀ a, Starts p i a → Progress S p (may_hang L) Halted a
  others
    : S.joins_all = true
      → ∀ a b c,
          Starts p i a
          → Steps p a b
          → MainHasReturned b
          → Steps p b c
          → ∀ id, 0 < id → Progress S p (excused L) (fun x => ¬ Unfinished x id) c
  threads
    : may_deadlock L.program_fold = false → S.joins_all = true
      → ∀ a b,
          Starts p i a
          → Steps p a b
          → ∀ id, Progress S p (excused L) (fun x => ¬ Unfinished x id) b

theorem partial_liveness (partialCorrect : may_deadlock L.program_fold = true)
    (detached : S.joins_all = false)
    : Liveness S p i where
  main h := by rw [partialCorrect] at h; contradiction
  others h := by rw [detached] at h; contradiction
  threads h := by rw [partialCorrect] at h; contradiction

def segment (run : Run p) (k : Nat)
    : (n : Nat) → Steps p (run.state k) (run.state (k + n))
  | 0 => .no_steps _
  | n+1 => by
    rw [show k+(n+1) = k+1+n by omega]
    exact .first_step (run.step k) (segment run (k+1) n)

theorem keeps (bodies : Bodies L p) (init : Initialized S p i) (live : Liveness S p i)
    : Keeps S p i where
  toGuarantees := adequate bodies init
  ends_fairly := by
    rintro total r start ⟨fair,quiet⟩ endless
    obtain ⟨k,_,done⟩ := (live.main total _ start).reaches bodies init start fair quiet 0 rfl
    obtain ⟨ts,w,h⟩ := endless k
    rw [h] at done
    exact done
  others_return := by
    rintro joined r start _ fair quiet k returned id pos ⟨since,h⟩
    have first := segment r 0 k
    rw [Nat.zero_add] at first
    have check := live.others joined _ _ _ start first returned (segment r k since) id pos
    obtain ⟨j,late,done⟩ := check.reaches bodies init start fair quiet (k+since) rfl
    exact done (h j (by omega))
  threads_return := by
    rintro total joined r start _ fair quiet id ⟨since,h⟩
    have first := segment r 0 since
    rw [Nat.zero_add] at first
    have check := live.threads total joined _ _ start first id
    obtain ⟨j,late,done⟩ := check.reaches bodies init start fair quiet since rfl
    exact done (h j late)

end Rattle.Sep.Adequate
