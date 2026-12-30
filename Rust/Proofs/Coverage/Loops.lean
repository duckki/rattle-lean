-- Local: Finite certificates for unbounded value-flow walks.
module

public import Rust.Proofs.Coverage.Automation
public import Rust.Proofs.BorrowSafety.Blocks

@[expose] public section
namespace Rust.Coverage.Loops
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow
open Rattle.Language (Function local_types)

inductive Status where
  | fresh
  | ready
  | moved
deriving DecidableEq

def Status.state : Status → Option Places.State
  | .fresh => none
  | .ready => some (fun _ => available)
  | .moved => some (advance (fun _ => available) ⟨[],.move⟩)

def step (mode : AccessMode) : Status → Access → Option Status
  | .fresh,.write => some .ready
  | .ready,.copy => if mode.1 then some .ready else none
  | .ready,.inspect => some .ready
  | .ready,.move => some .moved
  | _,.write => if mode.2 then some .ready else none
  | _,_ => none

def run (mode : AccessMode) (q : Status) : List Use → Option Status
  | [] => some q
  | ⟨[],a⟩ :: rest => (step mode q a).bind fun r => run mode r rest
  | _ => none

theorem step_sound (p : Modes) (i : Nat) {q r : Status} {a : Access}
    (h : step (p i []) q a = some r)
    : CheckAt (permissions p i) q.state [⟨[],a⟩] ∧ afterUse q.state ⟨[],a⟩ = r.state := by
  cases r <;> cases q <;> cases a <;> simp [step] at h <;>
    simp_all [Status.state,CheckAt,Places.Accepts,Typed,Authorized,permissions,
      afterUse,advance,Places.Allowed,Accessible,CanWrite,CanRead,available,
      AcceptsFrom,fromEntry,afterInitialization,Option.elim,funext_iff]
  intro tail _
  split <;> simp

theorem run_sound (p : Modes) (i : Nat) {q r : Status} {xs : List Use}
    (h : run (p i []) q xs = some r)
    : CheckAt (permissions p i) q.state xs ∧ xs.foldl afterUse q.state = r.state := by
  induction xs generalizing q with
  | nil =>
      simp [run] at h
      subst r
      cases q <;> simp [Status.state,CheckAt,Places.Accepts,AcceptsFrom,fromEntry,
        afterInitialization,Option.elim]
  | cons u xs ih =>
      obtain ⟨path,a⟩ := u
      cases path with
      | cons => contradiction
      | nil =>
          obtain ⟨t,one,more⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨ok,eq⟩ := step_sound p i one
          change CheckAt _ _ ([⟨[],a⟩] ++ xs) ∧ _
          rw [check_append]
          simp only [List.foldl_cons,List.foldl_nil,eq]
          exact ⟨⟨ok,(ih more).1⟩,(ih more).2⟩

abbrev Nodes := List (Nat × Status)

def successors (rows : Graph Event) (p : Modes) (i : Nat) (node : Nat × Status)
    : Option Nodes := do
  let (events,next) ← rows node.1
  let out ← run (p i []) node.2 (onLocal i events)
  return next.map (fun j => (j,out))

def start (arity i : Nat) : Nat × Status :=
  (0,if i < arity then .ready else .fresh)

/-- The search bound limits certificate construction only. -/
def infer (rows : Graph Event) (p : Modes) (arity i : Nat) : Nat → Nodes
  | 0 => [start arity i]
  | n + 1 =>
      let known := infer rows p arity i n
      (known ++ known.flatMap (fun x => (successors rows p i x).getD [])).eraseDups

def closed (rows : Graph Event) (p : Modes) (arity i : Nat) (nodes : Nodes) :=
  nodes.contains (start arity i)
  && nodes.all fun x => (successors rows p i x).any fun ys => ys.all nodes.contains

theorem closed_sound {rows : Graph Event} {p : Modes} {arity i : Nat} {nodes : Nodes}
    (ok : closed rows p arity i nodes) {b xs} (walk : Walk rows b xs)
    {q : Status} (mem : (b,q) ∈ nodes)
    : CheckAt (permissions p i) q.state (onLocal i xs) := by
  simp only [closed,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at ok
  have row {b events next q} (h : rows b = some (events,next)) (seen : (b,q) ∈ nodes)
      : ∃ r, run (p i []) q (onLocal i events) = some r ∧ ∀ j ∈ next, (j,r) ∈ nodes := by
    have hx := ok.2 _ seen
    cases e : run (p i []) q (onLocal i events) with
    | none => simp [successors,h,e] at hx
    | some r =>
        refine ⟨r,rfl,?_⟩
        simpa [successors,h,e,List.all_eq_true,List.contains_iff_mem] using hx
  induction walk generalizing q with
  | stop h =>
      obtain ⟨r,stepOk,_⟩ := row h mem
      exact (run_sound p i stepOk).1
  | @edge b j events next rest h edge _ ih =>
      obtain ⟨r,stepOk,post⟩ := row h mem
      have append : onLocal i (events ++ rest) = onLocal i events ++ onLocal i rest := by
        simp [onLocal]
      rw [append,check_append,(run_sound p i stepOk).2]
      exact ⟨(run_sound p i stepOk).1,ih (post j edge)⟩

def verify (s : Source) (f : Function) (p : Modes) (rounds : Nat) :=
  (List.range (local_types f).length).all
    fun i =>
      closed (s.accesses f) p f.parameters.length i
        (infer (s.accesses f) p f.parameters.length i rounds)

theorem sound {s : Source} {f : Function} (live : List Nat) (p : Modes) (rounds : Nat)
    (perms : s.permissions = permissions p) (shape : valueRows s f live)
    (ok : verify s f p rounds)
    : Rust.BorrowSafe s f := by
  apply (graph_characterization s f (valueRows_sound live shape)).mpr
  intro xs walk i bound
  apply (trace_characterization _ _ _).mp
  rw [perms]
  have h := List.all_eq_true.mp ok i (List.mem_range.mpr bound)
  have parts := h
  rw [closed,Bool.and_eq_true,List.contains_iff_mem] at parts
  have entry := parts.1
  have proof := closed_sound h walk entry
  by_cases hi : i < f.parameters.length
  · simp only [hi,ite_true] at proof
    rw [decide_eq_true hi]
    exact proof
  · simp only [hi,ite_false] at proof
    rw [decide_eq_false hi]
    exact proof

end Rust.Coverage.Loops

macro "rust_invariant" live:term:arg rounds:term:arg modes:term:arg : tactic =>
  `(tactic| exact Rust.Coverage.Loops.sound $live $modes $rounds rfl
     (by decide +kernel) (by decide +kernel))
