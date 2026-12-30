-- Local: Separate incoming loan sets without changing the observable source graph.
module

public import Rust.Proofs.Coverage.FlowGraph

@[expose] public section
namespace Rust.Coverage.LoanPaths
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow
open Rattle.Language (Function)
open Rattle.Typing (Key)

/-- The entry has index zero. All outgoing edges of a row enter the
    indicated copy of the graph. The choice of copy is untrusted. -/
abbrev Copies := List (Nat × Nat)

def copyRows (width : Nat) (copies : Copies) (base : Graph Event) : Graph Event :=
  fun i => do
    let (xs,next) ← base (i % width)
    if next.all (· < width) then
      let offset := width * (copies.lookup i).getD 0
      return (xs,next.map fun j => j + offset)
    else none

/-- Forgetting the copy number recovers the exact ordered successors
    and the original actions, even for an arbitrary proposal. -/
theorem copyRows_original {width copies base i xs next}
    (found : copyRows width copies base i = some (xs,next)) :
    base (i % width) = some (xs,next.map (· % width)) := by
  unfold copyRows at found
  cases h : base (i % width) with
  | none => simp [h] at found
  | some pair =>
    obtain ⟨events,edges⟩ := pair
    by_cases valid : edges.all (· < width) = true
    · simp [h,valid,-List.all_eq_true] at found
      obtain ⟨rfl,rfl⟩ := found
      rw [List.map_map]
      congr 2
      symm
      refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id _)
      intro j mem
      exact (Nat.add_mul_mod_self_left j width _).trans
        (Nat.mod_eq_of_lt (of_decide_eq_true (List.all_eq_true.mp valid j mem)))
    · simp [h,valid,-List.all_eq_true] at found

def copyMetadata (width : Nat) (s : Source) : Source :=
  {s with
    arm := fun i => s.arm (i % width)
    routes := fun i => s.routes (i % width)
    returnsAt := fun i => s.returnsAt (i % width)}

/-- Discard visits already covered by the current plan. The key is
    the block together with its incoming loan set. Repeated edges to
    a known state do not spend the search budget. -/
def pendingVisits (plan : Plan) (todo : List (Nat × List ScheduledLoan)) :=
  todo.dropWhile fun (i,_) => (plan.lookup i).isSome

/-- Insert by key, preserving the order of ties. The order is only
    a search hint, including for kernel-reduced schedules. -/
def insertKey (item : Key × Bool) : List (Key × Bool) → List (Key × Bool)
  | [] => [item]
  | x :: xs => if item.1 ≤ x.1 then item :: x :: xs else x :: insertKey item xs

/-- Assign small consecutive indices to the sets of active loans.
    Distinguish a reservation from its activation. Reusing an index only
    proposes a common schedule. Both incoming states still have to pass. -/
def partitionWith (s : Source) (f : Function) (width : Nat)
    (common : List (Nat × List ScheduledLoan)) :
    Nat → List (Nat × List ScheduledLoan) → List (List (Key × Bool)) →
      Plan → Copies → Option (Plan × Copies)
  | 0,todo,_,plan,copies =>
    if (pendingVisits plan todo).isEmpty then some (plan,copies) else none
  | n+1,todo,known,plan,copies => do
    let (i,live) :: todo := pendingVisits plan todo | return (plan,copies)
    let j := i % width
    let (close,keep) := match common.lookup j with
      | none => ([],live)
      | some shared => live.partition fun a => !shared.any (·.key == a.key)
    let r ← incoming keep s f j
    let (after,steps) := schedule s.storageGroups keep r.steps
    let xs := close.map (fun a => Step.finish a.owner a.key) ++ steps
    let keys := after.foldr (fun a keys => insertKey (a.key,a.exclusive) keys) []
    let k := known.idxOf keys
    let known := if k == known.length then known ++ [keys] else known
    let next := r.next.map fun j => (j + width * k,after)
    partitionWith s f width common n (next ++ todo) known ((i,xs)::plan) ((i,k)::copies)

/-- Separate incoming loans at joins while a possible holder is
    still needed. A loan can pass to another register through a
    reborrow or a component transfer. Follow those dependencies back
    to the original child. This is a scheduling hint only. All
    active keys and every proposed end are checked by the graph proof. -/
def observedLoans (rows : List (Nat × List Step × List Nat))
    (common : Std.TreeMap Nat (List ScheduledLoan)) :
    List (Nat × List ScheduledLoan) := Id.run do
  let mut issued := []
  let mut parents : Std.TreeMap Nat (List Nat) := {}
  for (_,xs,_) in rows do
    for x in xs do
      match x with
      | .borrow a | .borrowParts a .. | .borrowField a .. | .borrowProduct a .. | .reserve a =>
        issued := ScheduledLoan.mk a [] false :: issued
        parents := parents.insert a.child (a.owner :: parents.getD a.child [])
      | .route r =>
        for (s,d) in r.links do
          parents := parents.insert d.1 (s.1 :: parents.getD d.1 [])
      | _ => pure ()
  let mut result := []
  for (j,needed) in FlowCheck.Live.sweep rows do
    let mut reach := needed
    let mut todo := needed
    for _ in [:parents.size + 1] do
      let more := (todo.flatMap fun i => parents.getD i []).eraseDups.filter (!reach.contains ·)
      if more.isEmpty then break
      reach := more ++ reach
      todo := more
    let extra := issued.filter fun a => reach.contains a.child
    result := (j,common.getD j [] ++ extra) :: result
  return result

/-- A branch may need different ends on each outgoing edge. Use the
    incoming loan set to choose a copy of the successor and put any
    proposed ends there, before its first access. The graph checker
    rechecks the schedule and every use of a derived reference. -/
def byJoins (s : Source) (f : Function) (width fuel : Nat) := do
  let plan := propose s f fuel 0 [] []
  let rows ← rowsOf s f plan
  let common ← arrivals s.storageGroups rows [] fuel
  partitionWith s f width (observedLoans rows common) fuel [(0,[])] [[]] [] [] <|>
    partitionWith s f width common.toList fuel [(0,[])] [[]] [] []

def byLoans (s : Source) (f : Function) (width fuel : Nat) (joinFuel := fuel) :=
  partitionWith s f width [] fuel [(0,[])] [[]] [] [] <|> byJoins s f width joinFuel

end Rust.Coverage.LoanPaths
