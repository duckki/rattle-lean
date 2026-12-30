-- Local: Storage scopes can cross source rows in a finite dispatcher.
import Rust.Proofs.Coverage.Callers

namespace Tests.ScopedDispatch
open Rust Rust.Coverage Rust.Transfers Rust.Borrow.Flow Rust.Borrow.Places
open Rattle.Language Rust.Storage Rust.Storage.Linear

private def fixture : Rust.MIR.Function :=
  ⟨"storage",0,#[.unit],⟨.Runtime .Optimized,0,none,#[0],
    #[⟨#[],⟨⟨⟨0⟩,0⟩,.Return⟩,false⟩]⟩,#[]⟩

-- At label 3 the outer loop allocates slot 1. The inner loop takes
-- the source edge to row 1. Exit 1 leaves the loop and block, then
-- the outer dispatcher resumes with the label written in the scope.
private def checked (next := 1) (depth := 1) (label := 1)
    (before : Linear.Trace := []) (afterRow : Linear.Trace := []) (extra := false)
    (writes := false) (badDest := false) (structured := false) (shadow := false) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let trap := Body.seq .unreachable .skip
    let ret := Body.seq (.return (.constant .unit 0)) .skip
    let move := fun k => Body.seq (toBlock 0 k) .skip
    let out := Body.seq (toBlock 0 4) (.seq (.exit depth) .skip)
    let startRow := if writes then Body.seq (.store (.deref (.copy 1) .bool) (.constant .bool 1)) (move 1)
      else move 1
    let inner := dispatch 0 (.arm [3] startRow (.arm [1] out (.otherwise trap)))
    let scopedBody := Body.seq (.with_storage 1 .bool
      (.seq (.block (.seq (.loop inner) .skip)) .skip)) .skip
    let cases := Arms.arm [0] (move 3) (.arm [3] scopedBody (.arm [4] ret (.otherwise trap)))
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[],.unit,[.int .u32,if badDest then .bool else .non_null],
      .seq (toBlock 0 0) (.seq (.loop (dispatch 0 cases)) .skip)⟩
    let src : Source := {
      outlivesResult := fun _ => False
      permissions := permissions fun _ _ => (true,true)
      reference := fun _ => none
      arm := fun i => if i == 1 then label else i
      accesses := fun _ i => match i with
        | 0 => some (before,[next])
        | 1 => some (afterRow,if extra then [2] else [])
        | 3 => if shadow then some ([(1,⟨[],.copy⟩)],[]) else none
        | _ => none}
    let frame := Linked.frame image f [] (.scalar .unit)
    if structured then
      (ParameterFields.certifyLayout frame src f .empty (fun _ => none) 2 {}
        { slots := [], bindings := [], cells := [] }).isSome
    else (Linear.scopedDispatch frame src f (DirectCalls.none .empty)).isSome

example : checked := by decide +kernel
-- A dispatcher label can coincide with a reporting row from a
-- different block. Only a selected successor advances the cursor.
example : checked (shadow := true) := by decide +kernel
example : !checked (shadow := true) (next := 3) := by decide +kernel
example : !checked (shadow := true) (label := 2) := by decide +kernel
-- A component entry can use the same nested dispatch trace. The cursor must
-- still follow the source edges and check accesses before the release.
example : checked (structured := true) := by decide +kernel
example : !checked (structured := true) (next := 2) := by decide +kernel
example : !checked (structured := true) (before := [(1,⟨[],.move⟩)]) := by decide +kernel
example : checked (writes := true) (before := [(1,⟨[],.write⟩)]) := by decide +kernel
-- Dispatch checks erased cleanups against the old row. A move from
-- an uninitialized slot cannot be hidden by the jump.
example : checked (writes := true) (before := [(1,⟨[],.write⟩),(1,⟨[],.move⟩)]) :=
  by decide +kernel
example : !checked (before := [(1,⟨[],.move⟩)]) := by decide +kernel
example : !checked (writes := true) (before := [(1,⟨[],.write⟩),(1,⟨[],.copy⟩)]) :=
  by decide +kernel
example : !checked (next := 2) := by decide +kernel
example : !checked (label := 2) := by decide +kernel
-- Exiting the outer loop at depth zero also resumes it. A larger
-- depth would leave the entire function without returning a value.
example : checked (depth := 2) := by decide +kernel
example : !checked (depth := 3) := by decide +kernel
example : !checked (depth := 0) := by decide +kernel
example : !checked (before := [(1,⟨[],.copy⟩)]) := by decide +kernel
example : !checked (afterRow := [(1,⟨[],.copy⟩)]) := by decide +kernel
example : !checked (extra := true) := by decide +kernel
example : !checked (badDest := true) := by decide +kernel

-- An outer aggregate can contain a pointer into the inner slot. Its
-- sibling and its constructor observation survive the release, but a
-- subsequent allocation of slot 1 must never revive the saved pointer.
private def keepsSibling : Bool := Id.run do
  let ptr := fun a => Link.address ⟨a,0,.deref (.copy a) .bool⟩
  let fields : SavedLinks := [([(0,0)],ptr 1), ([(0,1)],ptr 2)]
  let state : Rust.Storage.Linear.State :=
    {start 0 with
      memory := .ofEntries fun _ => .saved fields [([],0)]
      links := fun i _ => some (ptr i)
      filled := fun _ => true}
  let out := state.release 1
  let .saved surviving marks := out.memory.entry 2 | return false
  return !out.filled 1 && out.filled 2 && out.links 1 [] == none &&
    out.links 2 [] == some (ptr 2) && surviving == [([(0,1)],ptr 2)] && marks == [([],0)] &&
    (out.spill 1 1).clearFor 1 [(2,2,.scalar .bool)]

example : keepsSibling := by decide +kernel

-- A reported call splits into a normal row (move, write) and an
-- unwind row (move). Only the normal edge can subsequently use row 4.
private def reported (next : List Nat) : Bool := Id.run do
  let common : Linear.Trace := [(1,⟨[],.move⟩)]
  let success := common ++ [(2,⟨[],.write⟩)]
  let cursor : Rust.Storage.Linear.Cursor := ⟨0,(fun
    | 2 => some (success,[4])
    | 3 => some (common,[5,6])
    | _ => none),id,next⟩
  let some branches := Linear.outcomes .closed (some cursor) | return false
  let some yes := branches.yes | return false
  let some no := branches.no | return false
  return branches.success == success && branches.failure == common &&
    yes.next == [4] && no.next == [5,6] && yes.pc == cursor.pc && no.pc == cursor.pc

example : reported [2,3] := by decide +kernel
example : !reported [3,2] := by decide +kernel
example : !reported [2] := by decide +kernel
example : !reported [2,3,4] := by decide +kernel
example : !reported [2,4] := by decide +kernel
example : (Linear.outcomes .closed (some ⟨0,fun _ => some ([],[]),id,[2,2]⟩)).isNone :=
  by decide +kernel

-- A direct call can have a terminal unwind effect even though
-- the instruction returns just the successful value. The losing
-- trace may omit the result write, never an argument or another read.
private def agrees (terminal : Bool) (other : Linear.Trace) (op := Borrow.Access.write) :=
  let normal : Linear.Trace := [(1,⟨[],.move⟩),(2,⟨[],op⟩)]
  decide (ExitTrace (fun i => terminal && i == 3) normal (3,other))

example : agrees true [(1,⟨[],.move⟩)] := by decide +kernel
example : !agrees false [(1,⟨[],.move⟩)] := by decide +kernel
example : !agrees true [] := by decide +kernel
example : !agrees true [(1,⟨[],.copy⟩)] := by decide +kernel
example : !agrees true [(1,⟨[],.move⟩)] .copy := by decide +kernel
example : agrees false [(1,⟨[],.move⟩),(2,⟨[],.write⟩)] := by decide +kernel

-- Inside a stack scope, rows 1 and 2 may repeat indefinitely. The
-- first store initializes the local. Later visits may overwrite it.
private def repeated (dest := 1) (lost := false) (wrong := false) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let trap := Body.seq .unreachable .skip
    let move := fun k => Body.seq (toBlock 0 k) .skip
    let store := Body.seq (.store (.deref (.copy 1) .bool) (.constant .bool 1)) (move 2)
    let cases := Arms.arm [3] (move 1) (.arm [1] store (.arm [2] (move dest) (.otherwise trap)))
    let inner := Body.seq (.loop (dispatch 0 cases)) .skip
    let scopedBody := Body.seq (.with_storage 1 .bool (.seq (.block inner) .skip)) .skip
    let outer := Arms.arm [0] (move 3) (.arm [3] scopedBody (.otherwise trap))
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[],.unit,[.int .u32,.non_null],
      .seq (toBlock 0 0) (.seq (.loop (dispatch 0 outer)) .skip)⟩
    let src : Source := {
      outlivesResult := fun _ => False
      permissions := permissions fun _ _ => (true,true)
      reference := fun _ => none
      arm := id
      accesses := fun _ i => match i with
        | 0 => some ([],[1])
        | 1 => some ([(1,⟨[],if wrong then .copy else .write⟩)],[2])
        | 2 => some (if lost then [(1,⟨[],.copy⟩)] else [],[1])
        | _ => none}
    let frame := Linked.frame image f [] (.scalar .unit)
    (Linear.scopedDispatch frame src f (DirectCalls.none .empty)).any (·.cycles)

example : repeated := by decide +kernel
example : !repeated (dest := 4) := by decide +kernel
example : !repeated (lost := true) := by decide +kernel
example : !repeated (wrong := true) := by decide +kernel

end Tests.ScopedDispatch
