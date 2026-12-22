-- Local: link target-specific models to lean-miri InlineAsmTerminator sites.
-- Operand and successor order follow rustc 1.100.1 rustc_middle/src/mir/pretty.rs.
module

public import Rust.Translation.Emit.Context

@[expose] public section
namespace Rust.Translation
open Miri.MIR

-- The binding is part of the trusted input. Static operands, clobbers
-- and options specialize the model. Only register inputs are arguments.
structure AssemblyBinding where
  block : BasicBlockId
  expected : InlineAsmTerminator
  callee : Operand
  result : TyId

-- A model returns its observable register outputs in operand order.
-- For asm goto a leading usize selects the successor in MIR order.
-- Collect all results before writing any destination. No result is
-- written along the unwind edge.
def linkAssembly (f : MIR.Function) (models : List AssemblyBinding)
    : Except String MIR.Function := do
  let mut body := f.body
  for model in models do
    let i := model.block
    let some b := body.basicBlocks[i]? | throw "missing assembly site"
    let .InlineAsm asm := b.terminator.kind | throw "expected unbound assembly site"
    unless asm == model.expected do
      throw s!"bb{i}: assembly binding mismatch"
    let .Constant ⟨_,_,.Val .ZeroSized t⟩ := model.callee | throw "expected function item"
    let some (.fnDef (.direct ..)) := f.types[t]? | throw "expected linked assembly model"
    let info := b.terminator.sourceInfo
    let mut inputs := #[]
    let mut outputs := #[]
    let mut labels := #[]
    for op in asm.operands do
      match op with
      | .In _ v | .InOut _ _ v _ => inputs := inputs.push (SpannedOperand.mk info.span v)
      | _ => pure ()
      match op with
      | .Out _ _ (some p) | .InOut _ _ _ (some p) => outputs := outputs.push p
      | .Label index => labels := labels.push index
      | _ => pure ()
    let normal := (!asm.options.noReturn && asm.asmMacro == .Asm).toNat
    unless asm.targets.size == normal + labels.size
            && labels == (Array.range labels.size).map (· + normal)
            && asm.targets.all (· < f.body.basicBlocks.size) do
      throw "invalid assembly successors"
    let n := outputs.size + (!labels.isEmpty).toNat
    let some result := f.types[model.result]? | throw "missing assembly result"
    let dest : Place := ⟨body.locals.size,#[]⟩
    body := {body with locals := body.locals.push model.result}
    let mut next := none
    if asm.targets.isEmpty then
      unless outputs.isEmpty && (result matches .aggregate .never []) do
        throw "diverging assembly requires a diverging model"
    else
      let mut fields := #[]
      if n == 0 then
        unless result matches .unit do
          throw "expected unit assembly result"
      else if n == 1 then
        fields := #[(dest,model.result)]
      else
        let .aggregate (.tuple count) ts := result | throw
                                                      "expected assembly result tuple"
        unless count == n && ts.length == n do
          throw "wrong assembly result arity"
        fields := ts.toArray.mapIdx fun j t => (⟨dest.localId,#[.Field j t]⟩,t)
      let mut stmts := #[]
      for p in outputs, (q,t) in fields.extract (!labels.isEmpty).toNat fields.size do
        let (ty,_) ← ((placeTy p).run ⟨f,#[]⟩).run ()
        unless ty == t do
          throw "wrong assembly output type"
        stmts := stmts.push (Statement.mk info (.Assign p (.Use (.Move q) .Yes)))
      let mut blocks := body.basicBlocks
      let mut term := TerminatorKind.Goto asm.targets[0]! #[]
      if !labels.isEmpty then
        let some (selector,t) := fields[0]? | throw "missing assembly successor index"
        let some (.int .usize) := f.types[t]? | throw "expected usize successor index"
        let cases := asm.targets.mapIdx fun j target => SwitchTarget.Case j target
        term := .SwitchInt (.Move selector) ⟨cases,blocks.size⟩
        blocks := blocks.push ⟨#[],⟨info,.Unreachable⟩,b.cleanup⟩
      next := some blocks.size
      body := {body with basicBlocks := blocks.push ⟨stmts,⟨info,term⟩,b.cleanup⟩}
    let call :=
      TerminatorKind.Call model.callee inputs dest next asm.unwind .Normal info.span
    let linked := {b with terminator := ⟨info,call⟩}
    body := {body with basicBlocks := body.basicBlocks.set! i linked}
  if body.basicBlocks.any (fun b => b.terminator.kind matches .InlineAsm _) then
    throw "unbound inline assembly"
  return {f with body}

end Rust.Translation
