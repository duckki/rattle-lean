-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Adequate/Plans.antt
-- Reference: rattle/logic/sep/src/Adequate/Thread.antt
-- A thread and its callers retain the part of the derivation used
-- to justify progress. The machine never inspects these annotations.
module

public import Rattle.Logic.Sep.Adequate.Ledger

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Trees
  Rattle.Triples

variable {R : Resources.{0}} {L : Logic R} {p : Program} {me : Nat}

open Machine.Thread

/-- The empty scope watches the entire program. A return point alone
tracks a total call. An operation limit tracks a finite prefix and passes
to spawned threads, which have no return point in their parent's stack. -/
structure Scope where
  exit : Option (Caller × List Caller) := none
  limit : Option Fold := none

def Arrived (scope : Scope) (t : Thread) :=
  ∃ k cs v, scope.exit = some (k,cs) ∧ t = at_node (root (k v)) cs

def Strict (L : Logic R) (me : Nat) (scope : Scope) :=
  scope.limit = none ∧ ((me = 0 ∧ IsTotal L.program_fold) ∨ scope.exit ≠ none)

variable {scope : Scope}

structure Allowed (L : Logic R) (me : Nat) (scope : Scope) (f : Fold) : Prop where
  program : Within L.program_fold f
  total : Strict L me scope → IsTotal f
  limited : ∀ limit, scope.limit = some limit → Within limit f

def closePlan : Nat → Plan
  | 0 => []
  | n + 1 => tick :: tick :: closePlan n

def endingJob := Job.choose closePlan

def First (L : Logic R) (p : Program) (me : Nat) (scope : Scope) (i : Invocation)
    (op : Job) :=
  ∀ z : L.Ghost i,
    (Strict L me scope → IsTotal (L.fold i z))
    → ∃ inner a,
        Budget L p me (L.fold i z) inner
        ∧ Rated L ⟨me,L.fold i z⟩ inner (at_tree (enter p i) (L.pre me i z))
            (at_return (L.post me i z)) a
        ∧ Offers op (a ++ [tick])

theorem first_budget (b : Bodies L p) (me : Nat) (scope : Scope) (i : Invocation)
    : ∃ op, First L p me scope i op := by
  obtain ⟨op,h⟩ := Classical.axiomOfChoice fun z => budget b me (L.fold i z)
  obtain ⟨a,g⟩ := Classical.axiomOfChoice fun z => rate (op z) (b.meets i me z).leads
  exact ⟨.choose (fun z => a z ++ [tick]),fun z _ => ⟨_,_,h z,g z,.inr ⟨z,rfl⟩⟩⟩

def opening (L : Logic R) (f : Fold) (me : Nat) (scope : Scope) (i : Invocation)
    (K : Value → Assertion R) :=
  someA
    fun z =>
      given (Includes f (L.fold i z) ∧ (Strict L me scope → IsTotal (L.fold i z)))
        (meets_row L me i z K)

inductive Action (L : Logic R) (p : Program) (me : Nat) (scope : Scope) (f : Fold)
    (job : Job)
    : (op : Operation) → (Answer op → Assertion R) → Assertion R → Prop where
  | usual {op K}
    : Budget L p me f job → MayDo f op
      → Action L p me scope f job op K (once_allowed L ⟨me,f⟩ op K)
  | first {i K}
    : First L p me scope i job
      → Action L p me scope f job (.inr i) K (opening L f me scope i K)
  | request {r K}
    : job = tick → Allows f (.on_world r)
      → Action L p me scope f job (.inl (.on_world r)) K (performs L ⟨me,f⟩ r K)

inductive Paced (L : Logic R) (p : Program) (me : Nat) (scope : Scope)
    : Thread → Plan → Assertion R → Prop where
  -- The proof stops at the observed continuation. Both users of
  -- prepare must exclude this case before taking another step.
  | arrived {t P} : Arrived scope t → Paced L p me scope t [] P
  | weaken {t a P Q} : Entails P Q → Paced L p me scope t a Q → Paced L p me scope t a P
  | run {f op cs I O a rest J} (t : Computation)
    : Allowed L me scope f → Budget L p me f op → Rated L ⟨me,f⟩ op I O a
      → (∀ s, Paced L p me scope (at_node (root s) cs) rest (O s ∗ J))
      → Paced L p me scope (at_node (root t) cs) (a ++ rest) (I t ∗ J)
  | ret {cs post rest J} (t : Computation)
    : (∀ x, Paced L p me scope (at_node (.ret x) cs) rest (post x ∗ J))
      → Paced L p me scope (at_node (root t) cs) rest (at_return post t ∗ J)
  | resume {x : Value} {k : Caller} {cs P rest}
    : Paced L p me scope (at_node (root (k x)) cs) rest P
      → Paced L p me scope (at_node (.ret x) (k :: cs)) (tick :: rest) P
  | end_thread {f x}
    : scope.exit = none → Allowed L me scope f
      → Paced L p me scope (at_node (.ret x) []) [endingJob] (finishes L ⟨me,f⟩ x)
  | closing {f x n}
    : scope.exit = none → Allowed L me scope f
      → Paced L p me scope (at_node (.ret x) []) (closePlan n) (finishes_in L ⟨me,f⟩ x n)
  | action {f job op K P cs rest J} {k : Answer op → Computation}
    : Allowed L me scope f → Action L p me scope f job op K P
      → (∀ x, Paced L p me scope (at_node (root (k x)) cs) rest (K x ∗ J))
      → Paced L p me scope (at_node (.op op k) cs) (job :: rest) (P ∗ J)
  | dozing {t P J rest}
    : Paced L p me scope t rest (P ∗ J) → Paced L p me scope t rest (on_waking L me P ∗ J)

  | choose {arity cs job rest J} {k : Choice arity → Computation} {I : Line R}
    : Offers job []
      → (∀ i, Paced L p me scope (at_node (root (k i)) cs) rest (I (k i) ∗ J))
      → Paced L p me scope (at_node (.choose arity k) cs) (job :: rest)
          ((allA fun i => I (k i)) ∗ J)

theorem launch {f : Fold} {i : Invocation} {op : Job} (lim : Allowed L me scope f)
    (whole : scope.exit = none) (first : First L p me scope i op)
    : Paced L p me scope (new_thread i) [op,endingJob]
        (opening L f me scope i (finishes L ⟨me,f⟩)) := by
  apply Paced.weaken (Q := opening L f me scope i (finishes L ⟨me,f⟩) ∗ emp)
  · rw [sep_emp]; exact entails_refl _
  apply Paced.action (op := .inr i) (K := finishes L ⟨me,f⟩) (J := emp) lim (.first first)
  intro x
  rw [sep_emp]
  exact Paced.end_thread whole lim

-- After waking or running ghost steps the next instruction is exposed.
inductive Exposed (L : Logic R) (p : Program) (me : Nat) (scope : Scope)
    : Thread → Plan → Assertion R → Prop where
  | resume {x : Value} {k : Caller} {cs P rest}
    : Paced L p me scope (at_node (root (k x)) cs) rest P
      → Exposed L p me scope (at_node (.ret x) (k :: cs)) (tick :: rest) P
  | closing {f x n}
    : scope.exit = none → Allowed L me scope f
      → Exposed L p me scope (at_node (.ret x) []) (closePlan (n + 1))
          (finishes_in L ⟨me,f⟩ x (n + 1))
  | action {f job op K P cs rest J} {k : Answer op → Computation}
    : Allowed L me scope f → Action L p me scope f job op K P
      → (∀ x, Paced L p me scope (at_node (root (k x)) cs) rest (K x ∗ J))
      → Exposed L p me scope (at_node (.op op k) cs) (job :: rest) (P ∗ J)
  | choose {arity cs job rest J} {k : Choice arity → Computation} {I : Line R}
    : Offers job []
      → (∀ i, Paced L p me scope (at_node (root (k i)) cs) rest (I (k i) ∗ J))
      → Exposed L p me scope (at_node (.choose arity k) cs) (job :: rest)
          ((allA fun i => I (k i)) ∗ J)

variable {a rest : Plan} {t : Thread} {P Q : Assertion R}

theorem Exposed.paced (h : Exposed L p me scope t a P) : Paced L p me scope t a P := by
  cases h with
  | resume g => exact .resume g
  | closing e g => exact .closing e g
  | action g h k => exact .action g h k
  | choose o g => exact .choose o g

end Rattle.Sep.Adequate
