-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From sep/src/Adequate/Runs.antt. Work directly over Machine.Steps.
module

public import Rattle.Logic.Sep.Adequate.Pool

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Trees
  Rattle.Triples
variable {R : Resources.{0}} {L : Logic R} {w : World} {n me : Nat} {v : View}
  {P Q F G : Assertion R} {c : Claim}

open Machine.Thread
variable {ts : List Thread} {t : Thread} {p : Program} {s : Machine.State}
  {S : Support L}

def setback (L : Logic R) : StepBy p ts w me t s → Bool
  | .performs r _ _ choice _ _ _ => is_setback L r choice
  | _ => false

theorem exhausts {k : AbortKind} (out : runs_out t = some k)
    : Allows L.program_fold (.abort k) := by
  rw [runs_out.eq_def] at out
  split at out <;> cases out <;> trivial

theorem halt {how : Outcome} (o : ObjectiveState L)
    (h : Ready L me w n F t) (ends : ending me t = some how)
    : Permitted L w.trace how := by
  rw [ending.eq_def] at ends
  split at ends
  · cases e : eqb me 0 with
    | false => rw [e] at ends; contradiction
    | true =>
        rw [e] at ends
        cases ends
        have z : me = 0 := by simpa [eqb] using e
        subst me
        obtain ⟨_,_,ok⟩ := h
        exact return_final o ok
  · cases ends
    obtain ⟨_,_,_,lim,may,_⟩ := h
    exact lim _ may
  · exact False.elim h
  · contradiction

theorem ask {name : String} {args : List Value} {k : Rattle.Integers.ℤ → Computation}
    {cs : List Caller}
    (h : Ready L me w n F (at_node (.op (.inl (.system_call name args)) k) cs))
    : ∃ f K J,
        Within L.program_fold f
        ∧ (∀ x, Handles L me (at_node (root (k x)) cs) (K x ∗ J))
        ∧ Valid
            ((given (∀ junk, started L me name args w junk ≠ .undefined)
                (allA
                  fun r : CallStart L me name args w =>
                    upd
                      (everything L r.after n
                        ∗ at_view (after_request L ⟨me,f⟩ r.after K r.call)
                            (r.after.history.views me))))
              ∗ L.mint
              ∗ at_view J (w.history.views me)
              ∗ F) := by
  obtain ⟨f,K,J,lim,may,next,x⟩ := h
  have report : is_report name = true → L.program_fold.may_abort = true := by
    intro e
    change Allows f (counts_as (.system_call name args)) at may
    simp [counts_as,e] at may
    exact lim (.abort .user_abort) may
  have y : Live L w n (w.history.views me) (asks L ⟨me,f⟩ name args K)
      (at_view J (w.history.views me) ∗ F) :=
    (separate x).mapAt (fun _ _ a => a report)
  exact ⟨f,K,J,lim,next,view_update y⟩

theorem still_safe (b : Bodies L p)
    (found : ts[me]? = some t) (awake : is_asleep w me = false)
    (step : StepBy p ts w me t s)
    (h : Safe S (before (setback L step) n) (.running ts w))
    : Safe S n s := by
  have trace := safe_trace h
  obtain ⟨rest,start,put,grow⟩ := pick L 0 found
  simp only [Nat.zero_add] at start put
  rw [Safe,start,sep_assoc] at h
  obtain ⟨P,d⟩ := h.extract
  obtain ⟨deriv,valid⟩ := d.fact
  let F := rest w.history ∗ S.reserve ts.length
  have live : Live L w (before (setback L step) n) (w.history.views me) P F := by
    unfold F
    exact Valid.permute (by ac_rfl) valid
  have cold : Cold L F := (S.cold _).more
  have ready : Ready L me w (before (setback L step) n) F t :=
    get_ready S.toObjectiveState (awake_eq awake) ⟨_,deriv,live⟩
  cases step with
  | moves m => exact reseat put grow (.refl _) (thread_step b m ready)
  | halts _ how ends => exact ⟨halt S.toObjectiveState ready ends,trace⟩
  | exhausts _ out => exact ⟨exhausts out,trace⟩
  | performs r k cs choice a u ok =>
      rw [b.target] at ok
      obtain ⟨f,K,J,_,_,next,x⟩ := ready
      apply reseat put grow (request_growth ok)
      exact do_request (K := K) (f := f) cold ok x next
  | violates r k cs choice bad =>
      rw [b.target] at bad
      obtain ⟨f,K,J,_,_,_,x⟩ := ready
      have y := start_request (r := r) (K := K) (f := f) cold.more (separate x)
      exact False.elim (y.fact.1 choice bad)
  | misuses_platform name args k cs junk bad =>
      rw [b.target,b.platform] at bad
      obtain ⟨_,_,_,_,_,x⟩ := ask ready
      exact False.elim (x.fact.1 junk bad)
  | calls_platform name args k cs junk call u ok =>
      rw [b.target,b.platform] at ok
      obtain ⟨f,K,J,lim,next,x⟩ := ask ready
      have g := platform_growth ok
      let r : CallStart L me name args w := ⟨junk,call,u,ok,g me⟩
      have z := x.fact.2.map (fun _ _ h => h r)
      have a := z.update (entails_refl _)
      rw [sep_assoc] at a
      have tr := trace_allowed S a
      have y
          : Live L u n (u.history.views me) (after_request L ⟨me,f⟩ u K call ∗ J) F := by
        apply grow_frame (g me)
        dsimp only [r,setback,before] at a
        exact Valid.permute (by ac_rfl) a
      cases e : call.row.exits with
      | true =>
          rw [after_request,e] at y
          exact ⟨(separate y).factAt.1,tr⟩
      | false =>
          rw [after_request,e] at y
          exact reseat put grow g
            ⟨
              _,
              Handles.action (op := .inl (.on_world (.await_reply call)))
                (K := K) (J := J) lim trivial next,
              y
            ⟩
  | cleans_up value id op chosen =>
      obtain ⟨_,lim,x⟩ := ready
      have e : w.memory[id]?.bind (Memory.cleanup me id) = some op := by
        cases eq : w.memory[id]? <;> rw [eq] at chosen <;> exact chosen
      exact reseat put grow (.refl _) (cleanup S.toObjectiveState lim x ⟨id,op,e⟩)
  | spawns i k cs =>
      obtain ⟨f,K,J,lim,_,next,x⟩ := ready
      have l := List.getElem?_eq_some_iff.mp found
      exact fork (K := K) put grow (Nat.lt_of_le_of_lt (Nat.zero_le _) l.choose) lim
        (next true) x
  | @spawn_fails size i k cs =>
      obtain ⟨f,K,J,_,_,next,x⟩ := ready
      have y : Live L w n (w.history.views me) (K false ∗ J) F :=
        x.mapAt (frame (fun _ _ p => p none) (entails_refl _))
      exact reseat put grow (.refl _) ⟨_,next false,change_world (S.refusal w n size) y⟩

def needed {a b : Machine.State} (L : Logic R) (move : Step p a b) (n : Nat) :=
  match move with
  | .schedules _ _ _ _ _ _ step => before (setback L step) n
  | _ => n

theorem advance (b : Bodies L p) {a : Machine.State} (step : Step p a s)
    (h : Safe S (needed L step n) a)
    : Safe S n s := by
  cases step with
  | pauses => exact h
  | schedules _ _ _ _ found awake step => exact still_safe b found awake step h
  | wakes_up ts w i _ =>
      obtain ⟨_,a,b,j,p,_,m,k,⟨u,x,l,q,r⟩,hm⟩ := h
      exact ⟨_,a,b,j,p,_,m,k,⟨u,x,l,q,S.awaken w n i _ _ r⟩,hm⟩

-- Every finite run consumes a finite number of setbacks. Initializing
-- for that number avoids a fairness hypothesis even for repeated waits.
theorem reach (b : Bodies L p) {a : Machine.State} (steps : Steps p a s) (left : Nat)
    : ∃ k, Safe S k a → Safe S left s := by
  induction steps with
  | no_steps => exact ⟨left,id⟩
  | first_step move _ ih =>
      obtain ⟨n,later⟩ := ih
      exact ⟨needed L move n,fun h => later (advance b move h)⟩

def IsWithin (f : Fold) : Thread → Prop
  | at_node (.op (.inl op) _) _ => Allows f (counts_as op)
  | _ => True

theorem safe_within (h : Safe S n (.running ts w)) (found : ts[me]? = some t)
    (awake : is_asleep w me = false)
    : IsWithin L.program_fold t := by
  obtain ⟨rest,start,_⟩ := pick L 0 found
  simp only [Nat.zero_add] at start
  rw [Safe,start,sep_assoc] at h
  obtain ⟨P,d⟩ := h.extract
  obtain ⟨deriv,valid⟩ := d.fact
  have r : Ready L me w n (rest w.history ∗ S.reserve ts.length) t :=
    get_ready S.toObjectiveState (awake_eq awake) ⟨P,deriv,Valid.permute (by ac_rfl) valid⟩
  match t with
  | at_node (.op (.inl op) _) _ =>
      obtain ⟨_,_,_,lim,may,_⟩ := r
      exact lim _ may
  | at_node (.op (.inr _) _) _
  | at_node (.ret _) _
  | at_node .fault _
  | at_node (.choose ..) _ => trivial

def entry (L : Logic R) (i : Invocation) :=
  starts L L.program_fold 0 i (finishes L ⟨0,L.program_fold⟩)

def initial (m : Memory.Memory) : World := ⟨m,empty_history,[],[]⟩

/-- Proof obligations for the loader and the main contract. -/
structure Initialized (S : Support L) (p : Program) (i : Invocation) : Prop where
  defined : ∀ z, initial_memory p z ≠ .undefined
  resources
    : ∀ z m,
        initial_memory p z = .done m
        → ∀ n, Live L (initial m) n (empty_history.views 0) (entry L i) (S.reserve 1)

-- The upstream main contract uses calls, whereas a spawned thread
-- only needs starts. Partial correctness still accepts either.
def main_call (L : Logic R) (i : Invocation) :=
  calls L L.program_fold 0 i (finishes L ⟨0,L.program_fold⟩)

structure Started {L : Logic R} (S : Support L) (p : Program) (i : Invocation)
    : Prop where
  defined : ∀ z, initial_memory p z ≠ .undefined
  resources
    : ∀ z mem,
        initial_memory p z = .done mem
        → ∀ n,
            Live L (initial mem) n (empty_history.views 0) (main_call L i) (S.reserve 1)

theorem Started.initialized {S : Support L} {i} (h : Started S p i)
    : Initialized S p i where
  defined := h.defined
  resources z mem e n :=
    (h.resources z mem e n).mapAt
      (to_rule L.program_fold 0 (.inr i) (finishes L ⟨0,L.program_fold⟩))

variable {i : Invocation}

/-- A concrete entry state, including the measure of the main call. -/
def Launched (S : Support L) (i : Invocation) (s : Machine.State) :=
  ∃ mem,
    s = .running [new_thread i] (initial mem)
    ∧ ∀ n, Live L (initial mem) n (empty_history.views 0) (main_call L i) (S.reserve 1)

theorem Started.launch (h : Started S p i) (start : Starts p i s) : Launched S i s := by
  obtain ⟨z,g⟩ := start
  cases e : initial_memory p z with
  | undefined => exact False.elim (h.defined z e)
  | impossible => rw [e] at g; contradiction
  | done mem =>
      rw [e,Machine.start] at g
      exact ⟨mem,(Option.some.inj g).symm,h.resources z mem e⟩

theorem safe_entry {mem : Memory.Memory}
    (h : Live L (initial mem) n (empty_history.views 0) (entry L i) (S.reserve 1))
    : Safe S n (.running [new_thread i] (initial mem)) := by
  rw [Safe,seats,seats,sep_emp]
  exact h.map (fun _ _ hp => ⟨entry L i,starts_thread (fun _ => id),hp⟩)

theorem Launched.safe (h : Launched S i s) : Safe S n s := by
  obtain ⟨_,rfl,g⟩ := h
  exact safe_entry ((g n).mapAt
    (to_rule L.program_fold 0 (.inr i) (finishes L ⟨0,L.program_fold⟩)))

theorem begin_run (init : Initialized S p i) (start : Starts p i s) : Safe S n s := by
  obtain ⟨z,h⟩ := start
  cases e : initial_memory p z with
  | undefined => exact False.elim (init.defined z e)
  | impossible => rw [e] at h; contradiction
  | done m =>
      rw [e,Machine.start] at h
      cases h
      exact safe_entry (init.resources z m e n)

theorem reachable (b : Bodies L p) (init : Initialized S p i)
    {a : Machine.State} (start : Starts p i a) (steps : Steps p a s)
    : Safe S 0 s := by
  obtain ⟨_,run⟩ := reach (S := S) b steps 0
  exact run (begin_run init start)

/-- Finite-run conclusions for every schedule. The default source covers
all placements. A placement-specific proof fixes one initial state. -/
structure Guarantees (S : Support L) (p : Program) (i : Invocation)
    (source : Machine.State → Prop := Starts p i)
    : Prop where
  outcome
    : ∀ how events,
        (∃ first, source first ∧ Nonempty (Steps p first (.halted how events)))
        → Permitted L events how
  trace
    : ∀ events,
        (∃ first last,
          source first ∧ Nonempty (Steps p first last) ∧ trace_of last = events)
        → S.allowed events
  within
    : ∀ a ts w,
        source a
        → Steps p a (.running ts w)
        → ∀ me t, ts[me]? = some t → is_asleep w me = false → IsWithin L.program_fold t

theorem guarantees_from {source : Machine.State → Prop}
    (b : Bodies L p) (seed : ∀ s, source s → ∀ n, Safe S n s)
    : Guarantees S p i source := by
  have go {a t} (h : source a) (steps : Steps p a t) : Safe S 0 t := by
    obtain ⟨n,f⟩ := reach (S := S) b steps 0
    exact f (seed _ h n)
  constructor
  · rintro _ _ ⟨_,start,⟨steps⟩⟩
    exact (go start steps).1
  · rintro _ ⟨_,_,start,⟨steps⟩,rfl⟩
    exact safe_trace (go start steps)
  exact fun _ _ _ start steps _ _ => safe_within (go start steps)

theorem adequate (b : Bodies L p) (init : Initialized S p i) : Guarantees S p i :=
  guarantees_from b (fun _ s _ => begin_run init s)

theorem Guarantees.no_fault (h : Guarantees S p i) (events : List Event)
    : ¬ MayEnd p i .faulted events :=
  h.outcome .faulted events

end Rattle.Sep.Adequate
