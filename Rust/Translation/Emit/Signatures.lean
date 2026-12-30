-- Local: Compute generic drop witnesses across calls and recursive destructor dependencies.
module

public import Rust.Translation.Emit.Types

@[expose] public section
namespace Rust.TypedBody.Emit

open Miri.MIR
open Rust.Translation (WithContext getAt srcTy placeTy)

-- Instantiate each callee witness in the caller's parameter space.
-- A concrete instantiation needs an actual implementation of its glue.
def destructorArgs {σ : Type} (t id : Nat) : WithContext σ (List TyId) := do
  let f ← getAt (← read).functions id "functions"
  let actual :=
    ((← read).source.types.findSome?
      fun item =>
        match item with
        | .dropArgs owner ts => if owner == t then some ts else none
        | _ => none).getD
      []
  unless actual.length == f.parameters do
    throw "wrong destructor substitution"
  return actual

-- Follow ownership edges once per type. Box payloads use ordinary
-- glue functions, so a recursive edge adds a call rather than unrolling
-- the layout. Only reachable payloads need methods or type witnesses.
def requirements (needs : Array (List Nat)) (prev : List Nat)
    (imports : List (Nat × Nat) := []) (openReleases := false)
    : WithContext Unit (List Nat × List TyId) := do
  let f := (← read).source.calls
  let mut pending := []
  let mut instances := []
  for b in f.body.basicBlocks do
    match b.terminator.kind with
    | .Drop p _ _ _ none => pending := pending ++ [← placeTy p]
    | .Call (.Constant ⟨_,_,.Val .ZeroSized t⟩) .. =>
        let drops ←
          match ← srcTy t with
          | .fnDef (.direct id ts) | .fnDef (.closure id ts) => actualDrops needs id ts
          | .fnDef (.method _ _ _ ts) => methodTypes ts
          | _ => pure []
        for t in drops do
          pending := pending ++ [t]
          unless (← srcTy t) matches .param _ | .associated .. do
            instances := instances ++ [t]
    | _ => pure ()
  for target in Translation.reified f do
    if target.closure && (imports.lookup target.id).isSome then continue
    for t in ← actualDrops needs target.id target.args do
      pending := pending ++ [t]
      unless (← srcTy t) matches .param _ | .associated .. do
        instances := instances ++ [t]
  -- A call through evidence can invoke any method, even if the caller
  -- only forwards the witness. Close over the same drops as direct calls.
  for t in f.types do
    if let .implementation self evidence actual parts _ := t then
      for a in parts do
        pending := pending ++ [a]
        unless (← srcTy a) matches .param _ | .associated .. do
          instances := instances ++ [a]
      if (Translation.ownedTraits (← read).functions).contains evidence.trait then
        pending := pending ++ [self]
        unless (← srcTy self) matches .param _ | .associated .. do
          instances := instances ++ [self]
      for method in evidence.methods do
        for a in ← receiverDrops needs method actual do
          pending := pending ++ [a]
          unless (← srcTy a) matches .param _ | .associated .. do
            instances := instances ++ [a]
  let mut needed := prev
  for i in f.methodParams do
    if f.types.any
        (fun t =>
          match t with
          | .bound w .. | .constParam w _ => w == i
          | _ => false) then
      continue
    unless needed.contains i do
      needed := needed ++ [i]
  let mut visited := []
  for _ in [:f.types.size] do
    let t :: rest := pending | break
    visited := t :: visited
    let mut children := []
    match ← srcTy t with
    | .param i =>
        unless i < f.parameters do
          throw "invalid drop parameter"
        unless needed.contains i do
          needed := needed ++ [i]
    | .boxed e =>
        -- The imported release consumes the entire owner. A dynamic
        -- tail is not an additional by-value drop instance.
        if openReleases && metadataTarget f e != e then
          pure ()
        else if let .slice elem ← srcTy e then
          children := [elem]
        else
          unless (← srcTy e) matches .bool | .int _ | .float _ | .dynamic .. do
            instances := instances ++ [e]
            children := [e]
    | .array _ 0 | .aggregate .sliceRef _ => pure ()
    | .array e _ | .arrayParam e _ | .slice e => children := [e]
    | .aggregate kind fields =>
        children := fields
        if let some id := Translation.destructor (← read).functions kind then
          for a in ← actualDrops needs id (← destructorArgs t id) do
            children := a :: children
            unless (← srcTy a) matches .param _ | .associated .. do
              instances := instances ++ [a]
    | .fnDef (.direct ..) => pure ()
    | .fnDef _
    | .dynamic ..
    | .layoutOf ..
    | .checks ..
    | .threadLocal ..
    | .methodParams ..
    | .dropArgs ..
    | .bound ..
    | .projectedBound ..
    | .implementation .. =>
        throw "unsupported drop type"
    | _ => pure ()
    pending := (children ++ rest).eraseDups.filter (fun i => !visited.contains i)
  unless pending.isEmpty do
    throw "invalid drop type graph"
  return (needed,instances.eraseDups)

-- Solve all signatures before lowering calls. Each changing round adds
-- at least one (function, parameter) pair, including on recursive edges.
def signatures (crate : MIR.Crate)
    : Except String (Array (List Nat) × List (Nat × TyId)) := do
  let mut needs := Array.replicate crate.size []
  unless !(Translation.ownedTraits crate).isEmpty
          || crate.any
              (fun f =>
                !f.methodParams.isEmpty
                || f.types.any
                    (fun t =>
                      match t with
                      | .fnDef (.method _ _ _ ts) => !ts.isEmpty
                      | .implementation _ _ _ parts _ => !parts.isEmpty
                      | _ => false)
                || f.body.basicBlocks.any
                    (fun b => b.terminator.kind matches .Drop ..)) do
    return (needs,[])
  let bound := crate.foldl (fun n f => n + f.parameters) 0
  for _ in [:bound + 1] do
    let mut next := #[]
    let mut instances := #[]
    for f in crate, previous in needs, caller in [:crate.size] do
      let ((req,keys),_) ←
        (((requirements needs previous).run ⟨f,crate⟩).run ()).mapError
          (fun msg => s!"{f.name}: {msg}")
      next := next.push req
      for t in keys do
        instances := instances.push (caller,t)
    if next == needs then return (needs,instances.toList)
    needs := next
  throw "inconsistent drop requirements"

end Rust.TypedBody.Emit
