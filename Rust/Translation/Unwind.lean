-- Local: Rust runtime MIR cleanup edges and internal calls that can propagate panic.
module

public import Rust.Translation.MIR

@[expose] public section
namespace Rust.Translate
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
          | some (.fnDef (.direct id _)) | some (.fnDef (.closure id)) =>
              targets := id :: targets
          | _ => pure ()
    return targets

-- The reader reserves Drop::Name for a declared local Drop implementation.
-- Its body can panic before structural destruction of the fields begins.
def destructor (crate : MIR.Crate) (kind : MIR.Aggregate) : Option Nat := do
  let .adt name _ := kind | none
  crate.findIdx? (fun f => f.name == "Drop::" ++ name)

def implementations (crate : MIR.Crate) : List MIR.Implementation :=
  (crate.toList.flatMap
    fun f =>
      f.types.toList.filterMap
        fun t =>
          match t with
          | .implementation _ evidence _ => some evidence
          | _ => none).eraseDups

def workers (crate : MIR.Crate) : List Nat :=
  Id.run do
    let destructors :=
      (List.range crate.size).filter
        fun i =>
          crate[i]?.any (fun f => f.name.startsWith "Drop::")
    -- A local method can be called through a witness in an unwind worker.
    let methods := (implementations crate).flatMap (·.methods)
    let mut pending :=
      (destructors ++ methods ++ crate.toList.flatMap (fallibleCalls · false)).eraseDups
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

end Rust.Translate
