-- Local: Trusted connection between Rust MIR, its ordered access graph and the lowered body.
module

public import Rust.Translation.Projection.Flags
public import Rust.BorrowSafety.Analysis.Alternatives
public import Rust.Translation.Link

@[expose] public section
namespace Rust.Translation

open Borrow Borrow.Places
open Rattle.Language (Local)

/-- Invert the source-to-Rattle local renumbering for reference metadata.
    Generic parameters need an instantiation-specific interpretation. -/
def referenceKind (src : MIR.Function) (i : Local) : Option Bool := do
  let n := src.body.argumentCount
  let slot := MIR.sourceLocal n i
  match ← src.types[← src.body.locals[slot]?]? with
  | .ref mutability _ => return (mutability matches .Mut)
  | .raw .Mut t =>
      guard (src.types[t]? matches some .taskContext)
      return true
  | _ => none

/-- Resolve a source index in the linked crate. Generated helpers have
    no source index and cannot substitute for a missing function. -/
def linkedFunction (crate : MIR.Crate) (index : Nat)
    : Option Rattle.Language.Function := do
  guard (index < crate.size)
  let lowered ← (Rust.translate crate).toOption
  let item ← lowered.functions[index]?
  guard (item.id = index)
  return item.item

-- Component queries and access events share the borrow projection’s temporaries.
def withReborrows (f : Option MIR.Function) (info : BorrowInfo := {}) :=
  f.bind fun src => (src.expandReborrows info.callReborrows).toOption

/-- Bind the graph to a specific target function at this crate index.
    Unsupported projections and failed lowering leave the entry absent.
    Binding mutability, Copy and lifetime bounds are source inputs. -/
def borrowSource (crate : MIR.Crate) (index : Nat)
    (permissions : Local → Path → Permissions) (outlives : Flow.OutlivesResult)
    (info : BorrowInfo := {})
    (target : Option Rattle.Language.Function := linkedFunction crate index)
    : Flow.Source where
  returnsAt bb :=
    match crate[index]?.bind (fun src => src.calls.body.basicBlocks[bb]?) with
    | some b => (b.terminator.kind matches .Return)
    | none => false
  regions := info.regions
  fields i :=
    (((withReborrows crate[index]? info).bind fun src => fieldsOf src i info.indices).getD
      []).filter
      fun f => !f.1.isEmpty
  variants s :=
    ((withReborrows crate[index]? info).bind
      fun src => variantsOf src s info.indices).getD
      []
  routes bb := crate[index]?.bind fun src => routesAt src info bb
  permissions := permissions
  outlivesResult := outlives
  reference i := (withReborrows crate[index]? info).bind fun src => referenceKind src i
  accesses f bb := do
    let src ← crate[index]?
    let linked ← target
    guard (linked = f)
    sourceEvents src info bb

/-- Source facts supplied independently of the proposed loan ends.
    These can depend on the original program, even when two programs
    produce identical optimized MIR. -/
structure BorrowEvidence where
  permissions : Local → Path → Permissions
  outlives : Flow.OutlivesResult
  info : BorrowInfo := {}
  -- Use separate static paths for references with nonuniform origins.
  distinguishOrigins : Bool := false
  -- MIR local numbers. The projection computes each flag value itself.
  flags : List Nat := []

-- Compute the static input without a lowered body. The target guard
-- is applied once, after all path specialization, including empty rows.
structure Projection where
  metadata : Flow.Source
  rows : Graph Event

def BorrowEvidence.project (e : BorrowEvidence) (crate : MIR.Crate) (index : Nat)
    : Projection :=
  let attrs := borrowSource crate index e.permissions e.outlives e.info none
  let raw := fun b => crate[index]?.bind (fun src => sourceEvents src e.info b)
  -- Include the two possible edge blocks of a call with cleanup.
  let width := 3 * ((crate[index]?).map (·.calls.body.basicBlocks.size)).getD 0
  let p : Projection :=
    if e.flags.isEmpty then
      ⟨attrs,raw⟩
    else
      match crate[index]? with
      | none => ⟨attrs,raw⟩
      | some mir => ⟨Flags.split width attrs,Flags.rows mir e.flags width raw⟩
  if e.distinguishOrigins then
    let n := width * 3 ^ e.flags.length
    ⟨p.metadata.distinguish n,p.metadata.alternatives n p.rows⟩
  else
    p

-- Each resolver supplies a complete alternative to the primary call
-- table. Operands, moves, flags and indices are identical in every row.
-- A failed alternative invalidates that block, even when the first works.
def BorrowEvidence.projectCalls (e : BorrowEvidence) (crate : MIR.Crate) (index : Nat)
    (more : List (Miri.MIR.BasicBlockId → Miri.MIR.DefId → Option CallSummary))
    : Projection :=
  let base := {e with distinguishOrigins := false}
  let p := base.project crate index
  let others :=
    more.map
      fun call =>
        ({base with info := {base.info with call}}.project crate index).metadata.routes
  let cases : Flow.Cases :=
    fun b => do
      let rows ← (p.metadata.routes :: others).mapM (· b)
      let rows := if e.distinguishOrigins then rows.flatMap Flow.choices else rows
      return rows.eraseDups
  let width := 3 * ((crate[index]?).map (·.calls.body.basicBlocks.size)).getD 0
  let count := width * 3 ^ e.flags.length
  ⟨p.metadata.branch count cases,Flow.branchRows cases count p.rows⟩

def Projection.bind (p : Projection) (target : Option Rattle.Language.Function) :=
  {
    p.metadata with
      accesses :=
        fun f b => do
          let linked ← target
          guard (linked = f)
          p.rows b
  }

def BorrowEvidence.source (e : BorrowEvidence) (crate : MIR.Crate) (index : Nat)
    (target : Option Rattle.Language.Function := linkedFunction crate index) :=
  (e.project crate index).bind target

end Rust.Translation
