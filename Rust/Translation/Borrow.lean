-- Local: Trusted connection between Rust MIR, its ordered access graph and the lowered body.
module

public import Rust.Translation.Routes
public import Rust.BorrowSafety.Alternatives
public import Rust.Translation.Translate

@[expose] public section
namespace Rust.Translation

open Borrow Borrow.Places
open Rattle.Language (Local)

/-- Invert the source-to-Rattle local renumbering for reference metadata.
    Generic parameters need an instantiation-specific interpretation. -/
def referenceKind (src : MIR.Function) (i : Local) : Option Bool := do
  let n := src.body.argumentCount
  let slot := if i < n then i + 1 else if i = n then 0 else i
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

/-- Bind the graph to the actual linked function at this crate index.
    Unsupported projections and failed lowering leave the entry absent.
    Binding mutability, Copy and lifetime bounds are source inputs. -/
def borrowSource (crate : MIR.Crate) (index : Nat)
    (permissions : Local → Path → Permissions) (outlives : Local → Prop)
    (info : BorrowInfo := {})
    : Flow.Source where
  returnsAt bb :=
    match crate[index]?.bind (fun src => src.calls.body.basicBlocks[bb]?) with
    | some b => (b.terminator.kind matches .Return)
    | none => false
  regions := info.regions
  fields i :=
    ((crate[index]?.bind fun src => fieldsOf src i).getD []).filter fun f => !f.1.isEmpty
  variants s := (crate[index]?.bind fun src => variantsOf src s).getD []
  routes bb := crate[index]?.bind fun src => routesAt src info bb
  permissions := permissions
  outlivesResult := outlives
  reference i := crate[index]?.bind fun src => referenceKind src i
  accesses f bb := do
    let src ← crate[index]?
    let linked ← linkedFunction crate index
    guard (linked = f)
    sourceEvents src info bb

/-- Source facts supplied independently of the proposed loan ends.
    These can depend on the original program, even when two programs
    produce identical optimized MIR. -/
structure BorrowEvidence where
  permissions : Local → Path → Permissions
  outlives : Local → Prop
  info : BorrowInfo := {}
  -- Use separate static paths for references with nonuniform origins.
  distinguishOrigins : Bool := false

def BorrowEvidence.source (e : BorrowEvidence) (crate : MIR.Crate) (index : Nat) :=
  let src := borrowSource crate index e.permissions e.outlives e.info
  if e.distinguishOrigins then
    -- At most two edge blocks per source block for calls with cleanup.
    src.distinguish (3 * ((crate[index]?).map (·.calls.body.basicBlocks.size)).getD 0)
  else
    src

end Rust.Translation
