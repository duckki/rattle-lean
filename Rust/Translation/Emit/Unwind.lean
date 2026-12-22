-- Local: Rust runtime MIR cleanup edges and internal calls that can propagate panic.
module

public import Rust.Translation.MIR

@[expose] public section
namespace Rust.Translation
open Miri.MIR

/-- An unwind crosses into a cleanup block. Ordinary jumps, including
    loops within a handler, must stay on the same side of that boundary. -/
def edge (body : Body) (target : Nat) (cleanup : Bool) : Except String Unit := do
  let some dest := body.basicBlocks[target]? | throw s!"missing bb{target}"
  unless dest.cleanup == cleanup do
    throw s!"wrong cleanup flag on bb{target}"

def checkUnwind (body : Body) (cleanup : Bool) (action : UnwindAction)
    : Except String Unit := do
  match action with
  | .Cleanup target =>
      if cleanup then throw "cleanup cannot enter a second unwind handler"
      edge body target true
  | .Continue => if cleanup then throw "cleanup cannot propagate a second panic"
  | .Terminate _ | .Unreachable => pure ()

/-- Only calls whose caller needs to observe a panic require a second
    entry point. Calls through a cleanup boundary start the closure.
    A Continue in an internal body passes a panic back to its caller. -/
def fallibleCalls (f : MIR.Function) (propagate : Bool) : List Nat :=
  Id.run do
    let mut targets := []
    for b in f.calls.body.basicBlocks do
      if let .Call (.Constant ⟨_,_,.Val .ZeroSized t⟩) _ _ _ action .. :=
          b.terminator.kind then
        if (action matches .Cleanup _) || (propagate && (action matches .Continue)) then
          match f.types[t]? with
          | some (.fnDef (.direct id _)) | some (.fnDef (.closure id _)) =>
              targets := id :: targets
          | _ => pure ()
    return targets

-- The exporter reserves Drop::Name for a declared local destructor or
-- the compiler-generated cancellation body paired with a poll function.
-- Its body can panic before structural destruction of the fields begins.
def destructor (crate : MIR.Crate) (kind : MIR.Aggregate) : Option Nat := do
  let name ←
    match kind with
    | .frame poll .. => crate[poll]?.map (·.name)
    | _ => kind.nominal.map Prod.fst
  crate.findIdx? (fun f => f.name == "Drop::" ++ name)

def implementations (crate : MIR.Crate) : List MIR.Implementation :=
  (crate.toList.flatMap
    fun f =>
      f.types.toList.filterMap
        fun t =>
          match t with
          | .implementation _ evidence _ _ _ => some evidence
          | _ => none).eraseDups

-- Only these trait tables need an entry for destroying the erased owner.
def ownedTraits (crate : MIR.Crate) : List Nat :=
  (crate.toList.flatMap
    fun f =>
      f.types.toList.filterMap
        fun t => do
          let .boxed e := t | none
          let .dynamic trait _ ← f.types[e]? | none
          return trait).eraseDups

structure Reified where
  id : Nat
  args : List TyId
  closure : Bool
deriving BEq

-- A function pointer can reach an unwind edge after crossing arbitrarily
-- many calls. Reify the reporting entry uniformly. A captureless closure
-- additionally needs an adapter that supplies its empty receiver.
def reified (f : MIR.Function) : List Reified :=
  Id.run do
    unless f.types.toList.any (· matches .fnPtr ..) do
      return []
    let mut targets := []
    for b in f.body.basicBlocks do
      for st in b.statements do
        let .Assign _
              (.Cast (.PointerCoercion kind _) (.Constant ⟨_,_,.Val .ZeroSized t⟩) _) :=
          st.kind | continue
        match kind, f.types[t]? with
        | .ReifyFnPointer _, some (.fnDef (.direct id ts)) =>
            targets := ⟨id,ts,false⟩ :: targets
        | .ClosureFnPointer _, some (.aggregate (.closure id 0 ts) []) =>
            targets := ⟨id,ts,true⟩ :: targets
        | _,_ => pure ()
    return targets.eraseDups

def closureAdapters (crate : MIR.Crate) :=
  ((crate.toList.flatMap reified).filterMap
    fun target => if target.closure then some target.id else none).eraseDups

def workers (crate : MIR.Crate) : List Nat :=
  Id.run do
    let destructors :=
      (List.range crate.size).filter
        fun i =>
          crate[i]?.any (fun f => f.name.startsWith "Drop::")
    -- A local method can be called through a witness in an unwind worker.
    let methods := (implementations crate).flatMap (·.methods)
    let mut pending :=
      (destructors
        ++ methods
        ++ (crate.toList.flatMap reified).map (·.id)
        ++ crate.toList.flatMap (fallibleCalls · false)).eraseDups
    let mut done := []
    -- Each iteration removes one new function, even in a recursive cycle.
    for _ in [:crate.size] do
      let id :: rest := pending | break
      done := id :: done
      let some f := crate[id]? | break
      pending :=
        (rest ++ fallibleCalls f true).eraseDups.filter (fun j => !done.contains j)
    return done.reverse

-- Source functions retain their IDs. Reserve one slot for Range::next,
-- followed by the internal functions and then the type declarations.
def workerBase (crate : MIR.Crate) := crate.size + 1

end Rust.Translation
