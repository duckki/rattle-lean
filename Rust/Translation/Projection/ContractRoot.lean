-- Local: Check a caller against explicit imports without emitting their implementations.
module

public import Rust.Translation.Projection.LinkOpen

@[expose] public section
namespace Rust.Translation.Import

/-- A caller checked against declared interfaces. Only the root is emitted.
    Imported bodies supply signatures, never implementations of those contracts. -/
structure ContractRoot where
  crate : MIR.Crate
  info : BorrowInfo
  effects : Array CallSummary

open Rattle.Language in
def ContractRoot.signature (r : ContractRoot) (_target : Target) (id : Nat) :
    Option (List Concrete × Concrete) := do
  guard (id > 0 && id ≤ r.effects.size)
  let f ← r.crate[id]?
  let scalar := fun i => do
    match ← f.types[i]? with
    | .unit => some (Concrete.scalar .unit)
    | .bool => some (.scalar .bool)
    | .int k => some (.scalar (.int (tagType k)))
    | _ => none
  let result ← scalar (← f.body.locals[0]?)
  let params ← (List.range f.body.argumentCount).mapM fun i => do
    scalar (← f.body.locals[i+1]?)
  return (params,result)

open Rust.TypedBody Rust.TypedBody.Emit in
def ContractRoot.lower (r : ContractRoot) : Except String Rattle.Language.Function := do
  let some root := r.crate[0]? | throw "missing caller"
  let defs := layouts #[root]
  let first := workerBase r.crate + defs.size
  let (body,_) ← ((function [] false).run ⟨root.calls,r.crate⟩).run
    {layouts := defs, first, needs := Array.replicate r.crate.size [], workers := [],
      caller := 0, instances := []}
  let some f := Rattle.Typed.lower_function (languageItems first) body
    | throw "failed to lower caller"
  return f

/-- Resolve direct declarations by compiler identity. The caller explicitly
    chooses the imported contracts. Nested dependencies remain their obligations. -/
def OpenDocument.contractRoot (d : OpenDocument) (root : Nat)
    (contracts : List (String × CallSummary))
    (args : OpenItem → BorrowArgs := fun _ => {}) : Except String ContractRoot := do
  let some item := d.bodies[root]? | throw "invalid caller"
  let m ← item.borrowFunction {}
  let mut types := m.types
  let mut imports := #[]
  let mut summaries := #[]
  for h : slot in [:item.types.size] do
    let some fn := item.types[slot].function | continue
    let some idx := d.localIndex fn | throw "missing declaration"
    let some callee := d.bodies[idx]? | throw "invalid declaration"
    let some effect := contracts.lookup fn.path | throw "missing contract"
    let decl ← callee.borrowFunction (args callee)
    unless decl.parameters == 0 do throw "open signature"
    imports := imports.push decl
    summaries := summaries.push effect
    types := types.set! slot (.fnDef (.direct imports.size []))
  let crate := #[{m with types}] ++ imports
  let effects := summaries
  let info := {d.borrowInfo item with call := fun _ i => if i == 0 then none else effects[i-1]?}
  return ⟨crate,info,effects⟩

end Rust.Translation.Import
