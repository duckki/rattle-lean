-- Local: Recover nested storage scopes from the original Rust MIR control flow.
module

public import Rust.Translation.MIR

@[expose] public section
namespace Rust.Translation.Storage
open Miri.MIR

-- Innermost first. This tracks logical liveness for every slot.
-- Only observable allocations require a physical stack order.
abbrev Stack := List LocalId

-- rustc_middle/src/mir/syntax.rs, StatementKind::StorageLive.
-- Keep the same source position for an implicit release and restart.
def actions (live : Stack) (st : StatementKind) : List StatementKind :=
  match st with
  | .StorageLive i => if live.contains i then [.StorageDead i,st] else [st]
  | .StorageDead i => if live.contains i then [st] else []
  | _ => [st]

def next (stack : Stack) : StatementKind → Except String Stack
  | .StorageLive i => do
      if stack.contains i then throw s!"overlapping storage for _{i}"
      return i :: stack
  | .StorageDead i => do
      unless stack.contains i do
        throw s!"unmatched StorageDead(_{i})"
      return stack.erase i
  | _ => pure stack

def managed (b : Body) :=
  b.basicBlocks.toList.flatMap
    fun bb =>
      bb.statements.toList.filterMap
        fun st =>
          match st.kind with
          | .StorageLive i | .StorageDead i => some i
          | _ => none

def handler : UnwindAction → List BasicBlockId
  | .Cleanup h => [h]
  | _ => []

-- Keep imaginary edges here as the access projection also follows them.
-- Tail calls leave the original frame and have no in-frame successor.
def successors : TerminatorKind → List BasicBlockId
  | .Goto j _ => [j]
  | .SwitchInt _ arms => arms.otherwise :: arms.cases.toList.map fun (.Case _ j) => j
  | .Assert _ _ _ j u | .Drop _ j u .. | .FalseUnwind j u => j :: handler u
  | .FalseEdge j k => [j,k]
  | .Call _ _ _ target u .. => target.toList ++ handler u
  | _ => []

def scan (b : BasicBlock) (stack : Stack) (physical : LocalId → Bool)
    : Except String (Stack × List LocalId) := do
  let mut crossed := []
  let mut current := stack
  for st in b.statements do
    for action in actions current st.kind do
      if let .StorageDead i := action then
        if physical i && current.find? physical != some i then
          crossed := crossed.insert i
      current ← next current action
  return (current,crossed)

-- Visit each block once. A back edge checks the existing entry stack.
-- Disconnected code is lowered too, with an empty stack at its root.
def entries (body : Body) (hidden : List LocalId := [])
    : Except String (Array (Option Stack)) := do
  let physical := fun (i : LocalId) => !hidden.contains i
  let n := body.basicBlocks.size
  let mut found := Array.replicate n (none : Option Stack)
  let mut pending := []
  for root in [:n] do
    if found[root]?.join.isSome then continue
    found := found.set! root (some [])
    pending := [root]
    for _ in [:n] do
      let i :: rest := pending | break
      pending := rest
      let some b := body.basicBlocks[i]? | throw s!"missing bb{i}"
      let some stack := found[i]?.join | throw s!"missing entry for bb{i}"
      let (current,crossed) ← scan b stack physical
      if let i :: _ := crossed then throw s!"non-nested observable storage for _{i}"
      -- Returning or resuming unwinding closes every remaining scope.
      for j in successors b.terminator.kind do
        let some dest := found[j]? | throw s!"missing bb{j}"
        if let some old := dest then
          unless old.filter physical == current.filter physical
                  && hidden.all (fun k => old.contains k == current.contains k) do
            throw s!"inconsistent storage at bb{j}"
        else
          found := found.set! j (some current)
          pending := j :: pending
  return found

-- Look for operations that can pass the address of the slot (or a
-- subobject) to the program. Drop can expose it through &mut self.
-- Taking the address of *p only exposes the pointee, never p's home.
def mayExpose (b : Body) (i : LocalId) : Bool :=
  let rooted :=
    fun (p : Place) => p.localId == i && p.projection[0]? != some ProjectionElem.Deref
  b.basicBlocks.toList.any
    fun bb =>
      bb.statements.any
        (fun st =>
          match st.kind with
          | .Assign _ (.Ref _ _ p) | .Assign _ (.RawPtr _ p) => rooted p
          | _ => false)
      || match bb.terminator.kind with
          | .Drop p .. => rooted p
          | _ => false

-- Prefer exact lexical allocations. If that fails, a private slot can
-- use frame-local scratch storage, reset to uninitialized at every live
-- marker. The source projection still sees all the original boundaries.
def plan (body : Body) : Except String (List LocalId × Array (Option Stack)) := do
  match entries body with
  | .ok found => return ([],found)
  | .error msg =>
      let hidden := (managed body).eraseDups.filter (fun i => !mayExpose body i)
      if hidden.isEmpty then throw msg
      return (hidden,← entries body hidden)

-- Only execution splits a join. The static projection still requires one
-- entry state per source block, so a release has a unique source event.
structure Entry where
  source : BasicBlockId
  live : Stack
  targets : List (BasicBlockId × Nat) := []

-- Each distinct pair of block and incoming storage state has one label.
-- Reserve original block numbers (including the normalized tail return)
-- for their first visit. A back edge to a known state reuses its label.
def specialize (body : Body) (total : Nat) (hidden : List LocalId)
    : Except String (Array Entry × List LocalId) := do
  let mut crossed := []
  let n := body.basicBlocks.size
  let physical := fun i => !hidden.contains i
  let mut states := (Array.range total).map fun i => Entry.mk i [] []
  let mut seen := Array.replicate n ([] : List (Stack × Nat))
  -- A stack is a sequence without repetitions. Pad it with a sentinel
  -- to obtain a word of length m over an alphabet of size m + 1.
  let m := (managed body).eraseDups.length
  let bound := min (2 ^ 32) (n * (m + 1) ^ m)
  for root in [:n] do
    unless seen[root]!.isEmpty do
      continue
    seen := seen.set! root [([],root)]
    let mut pending := [root]
    for _ in [:bound] do
      let label :: rest := pending | break
      pending := rest
      let some entry := states[label]? | throw "missing storage state"
      let some block := body.basicBlocks[entry.source]? | throw "missing source block"
      let (after,more) ← scan block entry.live physical
      crossed := more.foldl (fun acc i => acc.insert i) crossed
      -- The order of private slots cannot affect later releases.
      let live := after.filter physical ++ hidden.filter after.contains
      let mut targets := []
      for j in successors block.terminator.kind do
        let some visited := seen[j]? | throw s!"missing bb{j}"
        let mut dest := j
        if let some old := visited.lookup live then
          dest := old
        else
          if visited.isEmpty then
            states := states.set! j ⟨j,live,[]⟩
          else
            dest := states.size
            if dest ≥ 2 ^ 32 then throw "dispatch label exceeds u32"
            states := states.push ⟨j,live,[]⟩
          seen := seen.set! j ((live,dest) :: visited)
          pending := dest :: pending
        if dest != j then targets := (j,dest) :: targets
      states := states.set! label {entry with targets}
    unless pending.isEmpty do
      throw "storage state space exceeds u32"
  return (states,crossed)

structure Plan where
  hidden : List LocalId := []
  mapped : List LocalId := []
  entries : Array Entry := #[]

-- At every non-LIFO release record the older slot. Removing all such
-- slots leaves a nested sequence on every path. Their individual live
-- bits remain in the state for explicit allocation and frame exit.
def execution (body : Body) (total : Nat) : Except String Plan := do
  if total < body.basicBlocks.size then throw "missing execution blocks"
  match plan body with
  | .ok (hidden,found) =>
      return {
        hidden,
        entries := (Array.range total).map fun i => ⟨i,(found[i]?.join).getD [],[]⟩
      }
  | .error _ =>
      let (entries,mapped) ← specialize body total []
      if mapped.isEmpty then return {entries}
      let hidden := (managed body).eraseDups.filter (fun i => !mayExpose body i)
      if hidden.isEmpty then return {entries,mapped}
      let (entries,mapped) ← specialize body total hidden
      return {hidden,mapped,entries}

end Rust.Translation.Storage
