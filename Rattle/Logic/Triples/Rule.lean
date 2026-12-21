-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From rattle/logic/triples/src/{Rule,Outside,Obligations,Milestones}.antt.
module

public import Rattle.Logic.Assertions.Assertion
public import Rattle.Logic.Triples.Fold
public import Rattle.Logic.Semantics.Machine.Lib

@[expose] public section
namespace Rattle.Triples
open Rattle.Assertions Rattle.Denotation Rattle.Trees
open Rattle.Language Rattle.Machine Rattle.Integers
universe u

structure Futex where
  address : Nat
  level : Nat
  place : Nat
  sole : Option Nat
  credits : Nat

structure Obligation where
  name : Nat
  futex : Futex

inductive Milestone where
  | is_kept (o : Obligation)
  | is_visible (n : Nat)
  | is_noticed (credit : Nat) (m : Milestone)
  | is_leaving (thread : Nat)
  | are_joined
  | no_milestone

abbrev News := List Milestone
abbrev Patience := Milestone × Nat
abbrev Code := Tree (Op ⊕ₛ Call)
abbrev Operation := (Op ⊕ₛ Call).Operation
abbrev Answer := (Op ⊕ₛ Call).Answer

def MayDo (f : Fold) : Operation → Prop
  | .inl o => Allows f (counts_as o)
  | .inr _ => True

structure Sleep where
  futex : Futex
  owes : List Obligation

inductive Ending where
  | with_result (value : Value)
  | exited (status : Nat)

def calls_of (trace : List Event) :=
  trace.filterMap
    fun
    | .replied _ call => some call
    | _ => none

def ExitsAs (Final : Ending → List Exchange → Prop) (trace : List Event) :=
  ∃ earlier me name status,
    trace = earlier ++ [.requested me ⟨name,[status],[]⟩]
    ∧ Final (.exited status) (calls_of earlier)

-- The machine's resource interpretation, external platform and call contracts.
-- The rules below determine the obligations for each MIR operation.
structure Logic (R : Resources.{u}) where
  target : Target
  world : Assertion R
  outer : Assertion R
  objective : Objective (sep world outer)
  Ghost : Invocation → Type u
  fold : (i : Invocation) → Ghost i → Fold
  pre : Nat → (i : Invocation) → Ghost i → Assertion R
  post : Nat → (i : Invocation) → Ghost i → Value → Assertion R
  system_calls : String → Option SystemCall
  program_fold : Fold
  may_hang : SystemRequest → Bool
  sets_back : Exchange → Bool
  Final : Ending → List Exchange → Prop
  machine_state : World → Nat → Assertion R
  mint : Assertion R
  obligations : Nat → List Obligation → Assertion R
  posted : Nat → Milestone → Assertion R
  gone : Obligation → Assertion R
  horizon : Nat → Assertion R
  leaving : Nat → Assertion R
  all_joined : Assertion R
  has_retired : Nat → Assertion R
  ticket : Nat → Sleep → Bool → Assertion R
  thread_start : Nat → Assertion R
  vacant_stake : Nat → Assertion R
  enrolled : Nat → Assertion R

def Precedes (f g : Futex) :=
  f.level < g.level ∨ (f.level = g.level ∧ f.place < g.place)

def MayAwait (owes : List Obligation) : Milestone → Prop
  | .is_kept o => ∀ other ∈ owes, Precedes o.futex other.futex
  | .no_milestone => False
  | _ => True

def IsAwaitable : Milestone → Prop
  | .is_noticed .. | .is_leaving .. | .are_joined => False
  | _ => True

inductive Source (own : Patience) (m : Milestone) where
  | its_own : IsAwaitable m → own.1 = m → Source own m
  | paid_for (i : Nat) : IsAwaitable m → i < own.2 → Source own m
  | first_sight (i : Nat) (paid : Milestone)
    : i < own.2 → .is_noticed i paid = m → Source own m

structure Excuse (own : Patience) (news : News) where
  milestone : Milestone
  source : Source own milestone
  unheard : milestone ∉ news
  owes : List Obligation
  allowed : MayAwait owes milestone

variable {R : Resources.{u}} (L : Logic R)

def visible : Nat → Assertion R
  | 0 => emp
  | n + 1 => someA fun i => given (n ≤ i) (L.horizon i)

def reached : Milestone → Assertion R
  | .is_kept o => L.gone o
  | .is_visible n => visible L n
  | .is_noticed i m => L.posted i m
  | .is_leaving t => L.leaving t
  | .are_joined => L.all_joined
  | .no_milestone => never

def heard : News → Assertion R
  | [] => emp
  | m :: rest => sep (reached L m) (heard rest)

def payment {own m} : Source own m → Assertion R
  | .its_own .. => emp
  | .paid_for i .. => L.posted i m
  | .first_sight i paid .. => L.posted i paid

def excused (me : Nat) (own : Patience) (news : News) (P : Assertion R) :=
  someA
    fun e : Excuse own news =>
      sep (payment L e.source)
        (sep (L.obligations me e.owes) (wand (L.obligations me e.owes) P))

def free (me : Nat) (P : Assertion R) :=
  sep (L.obligations me []) (wand (L.obligations me []) P)

def everything (w : World) (n : Nat) := sep (sep L.world L.outer) (L.machine_state w n)

def shift (P : Assertion R) :=
  allA fun w => allA fun n => wand (everything L w n) (upd (sep (everything L w n) P))

def is_setback : (r : Request) → RequestChoice r → Bool
  | .await_reply call, (received, result) => L.sets_back ⟨call.request, received, result⟩
  | _, _ => false

def IsDefined (me : Nat) (r : Request) (w : World) :=
  ∀ choice, perform L.target me r choice w ≠ .undefined

structure Reply (me : Nat) (r : Request) (w : World) where
  choice : RequestChoice r
  answer : RequestAnswer r
  after : World
  performed : perform L.target me r choice w = .done (answer, after)
  grows : Grows (w.history.views me) (after.history.views me)

def fresh_replies (horizon me : Nat) (r : Request) (w : World) (n : Nat)
    (Φ : RequestAnswer r → Assertion R) :=
  given (IsDefined L me r w)
    (allA
      fun z : Reply L me r w =>
        allA
          fun _ : ∀ write ∈ passed_over w r z.choice, horizon ≤ write.access =>
            allA
              fun _ : is_setback L r z.choice = true → 0 < n =>
                upd
                  (sep
                    (everything L z.after (if is_setback L r z.choice then n - 1 else n))
                    (at_view (Φ z.answer) (z.after.history.views me))))

-- Both requests and system calls must handle every state extending the thread's view.
def from_view (me : Nat) (K : World → Nat → Assertion R) :=
  someA
    fun V =>
      sep
        (at_view
          (allA
            fun w : World =>
              allA
                fun n =>
                  allA
                    fun _ : Grows V (w.history.views me) =>
                      wand (everything L w n) (upd (K w n)))
          (fun _ => false))
        (seen V)

def acts (c : Claim) (r : Request) (Φ : RequestAnswer r → Assertion R) :=
  someA
    fun h =>
      sep (visible L h)
        (from_view L c.thread
          fun w n =>
            fresh_replies L h c.thread r w n Φ)

def may_sleep (c : Claim) :=
  someA
    fun s =>
      someA
        fun b =>
          sep (L.ticket c.thread s b)
            (if b then emp else given (may_deadlock c.fold = true ∧ s.owes = []) emp)

def on_waking (me : Nat) (P : Assertion R) :=
  allA
    fun w =>
      allA
        fun n =>
          wand (everything L w n) (upd (sep (everything L (awaken me w) n) P))

def afterwards (c : Claim) (r : Request) (P : Assertion R) : Assertion R :=
  match r with
  | .wait _ _ timeout =>
      allA
        fun side : Option (PLift (timeout = false)) =>
          match side with
          | none => on_waking L c.thread P
          | some _ => either (someA (L.obligations c.thread)) (may_sleep L c)
  | _ => P

def beforehand (c : Claim) (r : Request) (P : Assertion R) : Assertion R :=
  match r with
  | .await_reply call =>
      allA
        fun side : Option (PLift (L.may_hang call.request = true)) =>
          match side with
          | none => P
          | some _ => given (may_deadlock c.fold = true) (L.obligations c.thread [])
  | _ => P

def performs (c : Claim) (r : Request) (Φ : RequestAnswer r → Assertion R) :=
  beforehand L c r (acts L c r fun a => afterwards L c r (Φ a))

def meets_row (me : Nat) (i : Invocation) (z : L.Ghost i) (Φ : Value → Assertion R) :=
  sep (L.pre me i z) (allA fun v => wand (L.post me i z v) (Φ v))

def calls (f : Fold) (me : Nat) (i : Invocation) (Φ : Value → Assertion R) :=
  someA
    fun z : L.Ghost i =>
      given (CanCall f (L.fold i z))
        (match (L.fold i z).measure with
          | none => free L me (meets_row L me i z Φ)
          | some _ => meets_row L me i z Φ)

def starts (f : Fold) (me : Nat) (i : Invocation) (Φ : Value → Assertion R) :=
  someA fun z : L.Ghost i => given (Includes f (L.fold i z)) (meets_row L me i z Φ)

def after_request (c : Claim) (w : World) (Φ : ℤ → Assertion R) (call : OpenCall)
    : Assertion R :=
  if call.row.exits then
    given (ExitsAs L.Final w.trace) emp
  else
    performs L c (.await_reply call) Φ

def started (me : Nat) (name : String) (args : List Value) (w : World)
    (junk : Nat → Nat) :=
  start_call L.target me (L.system_calls name) name args junk w

structure CallStart (me : Nat) (name : String) (args : List Value) (w : World) where
  junk : Nat → Nat
  call : OpenCall
  after : World
  performed : started L me name args w junk = .done (call, after)
  grows : Grows (w.history.views me) (after.history.views me)

def asks (c : Claim) (name : String) (args : List Value) (Φ : ℤ → Assertion R) :=
  from_view L c.thread
    fun w n =>
      given (∀ junk, started L c.thread name args w junk ≠ .undefined)
        (allA
          fun r : CallStart L c.thread name args w =>
            upd
              (sep (everything L r.after n)
                (at_view (after_request L c r.after Φ r.call)
                  (r.after.history.views c.thread))))

def unless_spawn (c : Claim) : (o : Operation) → (Answer o → Assertion R) → Assertion R
  | .inl (.abort kind), _ => given (Allows c.fold (.abort kind)) emp
  | .inl (.system_call name args), Φ =>
      allA
        fun _ : is_report name = true → L.program_fold.may_abort = true =>
          asks L c name args Φ
  | .inl (.on_world r), Φ => performs L c r Φ
  | .inl (.reserve _), Φ => Φ ()
  | .inl (.spawn ..), _ => never
  | .inr i, Φ => calls L c.fold c.thread i Φ

structure Cleanup (me : Nat) (w : World) where
  block : Nat
  operation : MemoryOp
  chosen : w.memory[block]?.bind (Memory.cleanup me block) = some operation

def may_stop (c : Claim) (result : Value) (w : World) :=
  let may_return :=
    allA
      fun n =>
        wand (everything L w n)
          (given (L.Final (.with_result result) (calls_of w.trace)) emp)
  let may_end :=
    either (L.obligations c.thread [])
      (someA fun o => sep (L.obligations c.thread [o]) (L.has_retired c.thread))
  sep (if c.thread = 0 then sep may_return L.all_joined else emp) may_end

def stops_or_cleans (c : Claim) (result : Value) (rest : Assertion R) (w : World)
    (n : Nat)
    : Option (Cleanup c.thread w) → Assertion R
  | none => sep (L.machine_state w n) (may_stop L c result w)
  | some next =>
      upd
        (sep (L.machine_state w n)
          (shift L
            (given (Allows c.fold (on_memory next.operation))
              (unless_spawn L c (.inl (on_memory next.operation)) fun _ => rest))))

def finishes_in (c : Claim) (result : Value) : Nat → Assertion R
  | 0 => never
  | more + 1 =>
      shift L
        (allA
          fun w =>
            allA
              fun n =>
                allA
                  fun next =>
                    wand (L.machine_state w n)
                      (stops_or_cleans L c result (finishes_in c result more) w n next))

def finishes (c : Claim) (result : Value) := someA (finishes_in L c result)

def spawns (f : Fold) (i : Invocation) (Φ : Bool → Assertion R)
    : Option { child : Nat // 0 < child } → Assertion R
  | none => Φ false
  | some ⟨child,_⟩ =>
      wand (sep (L.thread_start child) (L.vacant_stake child))
        (shift L
          (sep (sep (L.enrolled child) (starts L f child i (finishes L ⟨child, f⟩)))
            (Φ true)))

def once_allowed (c : Claim) : (o : Operation) → (Answer o → Assertion R) → Assertion R
  | .inl (.spawn i _), Φ => allA (spawns L c.fold i Φ)
  | o, Φ => unless_spawn L c o Φ

end Rattle.Triples
