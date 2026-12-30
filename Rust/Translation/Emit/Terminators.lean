-- Local: Lower terminators, unwind edges, panic reports and tail calls to typed control flow.
module

public import Rust.Translation.Emit.Singletons
public import Rust.Translation.Emit.Calls
public import Rust.Translation.Emit.Drops

@[expose] public section
namespace Rust.TypedBody.Emit

open Miri.MIR
open Rust.Translation (slotTy srcTy placeTy)

def setPc (bb : Nat) : M Rattle.Typed.Statement := do
  if bb ≥ 2 ^ 32 then throw "dispatch label exceeds u32"
  if (← get).pc.isNone then
    let t ← term (.scalar (.int .u32))
    let v ← fresh t
    modify fun s => {s with pc := some (v,t)}
  let some (v,t) := (← get).pc | throw "missing dispatch variable"
  return .assign v (.operand (.constant t bb))

def jump (bb : Nat) (unwinding : Bool := false) : M Rattle.Typed.Statement := do
  let cleanup := unwinding || (← get).cleanup
  if let .error msg := Translation.edge (← read).source.body bb cleanup then throw msg
  setPc (((← get).redirects.lookup bb).getD bb)

-- Only the internal entry point can return a panic to a Rust caller.
-- The exported entry point observes an uncaught panic as user_abort.
def resumePanic : M Rattle.Typed.Body := do
  let some outcome := (← get).outcome | return seq [.abort]
  let v ← fresh outcome
  return seq ((← releaseFrame) ++ [.assign v (.construct 0 []),.return (.move v)])

def checkAction (u : UnwindAction) : M Bool := do
  if let .error msg := Translation.checkUnwind (← read).source.body (← get).cleanup u then
    throw msg
  return (u matches .Cleanup _) || ((u matches .Continue) && (← get).outcome.isSome)

def onPanic : UnwindAction → M Rattle.Typed.Body
  | .Cleanup bb => do return seq [← jump bb true]
  | .Continue => resumePanic
  | .Terminate _ | .Unreachable => pure (seq [.abort])

def dispatchCall (dest : Place) (status : Nat) (normal : Nat) (u : UnwindAction)
    : M Unit := do
  let t ← ty (← placeTy dest)
  let prior := (← get).code
  modify fun s => {s with code := #[]}
  write dest fun v => .assign v (.take (.payload (.variable status) 1 0 t))
  emit (← jump normal)
  let success := seq (← get).code.toList
  modify fun s => {s with code := prior}
  emit (.switch (.variable status) (arms [(1,success)] (← onPanic u)))

def terminator (endOfBlock : TerminatorKind) : M Unit := do
  match endOfBlock with
  | .Return =>
      if (← get).cleanup then throw "return in cleanup"
      let result ← slotTy 0
      let f := (← read).source
      if Translation.elidedResult f then
        let constructed ← singletonValue (f.types.size + 1) result
        write ⟨0,#[]⟩ (fun v => .assign v constructed)
      let value ←
        if (← srcTy result) matches .unit then
          pure (Rattle.Typed.Operand.constant (← ty result) 0)
        else
          pure (← operand (.Move ⟨0,#[]⟩)).1
      for st in ← releaseFrame do
        emit st
      if let some outcome := (← get).outcome then
        let v ← assignTemp outcome (.construct 1 [value])
        emit (.return (.move v))
      else
        emit (.return value)
  | .UnwindResume =>
      unless (← get).cleanup do
        throw "resume outside cleanup"
      if let some outcome := (← get).outcome then
        let v ← assignTemp outcome (.construct 0 [])
        for st in ← releaseFrame do
          emit st
        emit (.return (.move v))
      else
        emit .abort
  | .UnwindTerminate _ =>
      unless (← get).cleanup do
        throw "terminate outside cleanup"
      emit .abort
  | .FalseEdge bb imaginary =>
      let _ ← jump imaginary
      emit (← jump bb)
  | .FalseUnwind bb unwind =>
      let _ ← checkAction unwind
      emit (← jump bb)
  | .Goto bb _ => emit (← jump bb)
  | .Unreachable => emit .unreachable
  | .SwitchInt x targets =>
      let (arg,id) ← operand x
      let fallback := seq [← jump targets.otherwise]
      let mut cases := []
      for .Case n bb in targets.cases do
        if (cases.lookup n).isSome then throw "duplicate switch key"
        cases := (n,seq [← jump bb]) :: cases
      match ← srcTy id with
      | .bool =>
          if cases.any (·.1 > 1) then throw "invalid boolean case"
          let arm := fun k => (cases.lookup k).getD fallback
          emit (.branch arg (arm 1) (arm 0))
      | .int _ =>
          let v ← assignTemp (← ty id) (.operand arg)
          emit (.switch (.variable v) (arms cases fallback))
      | _ => throw "unsupported switch"
  | .Assert test expected _ bb unwind =>
      let _ ← checkAction unwind
      let panic ← onPanic unwind
      let next := seq [← jump bb]
      let (yes,no) := if expected then (next,panic) else (panic,next)
      emit (.branch (← operand test).1 yes no)
  | .Call fn xs dest none unwind _ _ =>
      let recover ← checkAction unwind
      if let .Constant ⟨_,_,.Val .ZeroSized t⟩ := fn then
        match ← srcTy t with
        | .fnDef (.panic _) =>
            unless xs.isEmpty do
              throw "unexpected panic arguments"
            emit (.block (← onPanic unwind))
            return
        | .fnDef .panicFmt =>
            let #[arg] := xs | throw "expected panic argument"
            let (a,fmt) ← operand arg.operand
            let .aggregate (.adt "std::fmt::Arguments" [1]) [_] ← srcTy fmt
            | throw "expected literal format arguments"
            let _ ← assignTemp (← ty fmt) (.operand a)
            emit (.block (← onPanic unwind))
            return
        | _ => pure ()
      if let some status ← call dest fn xs recover then
        emit
          (.switch (.variable status) (arms [(0,← onPanic unwind)] (seq [.unreachable])))
      else
        emit .unreachable
  | .Call fn xs dest (some bb) unwind _ _ =>
      let recover ← checkAction unwind
      if let some status ← call dest fn xs recover then
        dispatchCall dest status bb unwind
      else
        emit (← jump bb)
  | .Drop p bb unwind _ none =>
      let recover ← checkAction unwind
      let t ← placeTy p
      let fuel := (← read).source.types.size
      let structural :=
        (← srcTy t)
        matches .aggregate .. | .array .. | .arrayParam .. | .slice _ | .boxed _
      let mut failed := none
      if (recover || (structural && (unwind matches .Continue)))
          && (← needsDrop fuel t) then
        let bit ← term (.scalar .bool)
        failed := some (← assignTemp bit (.operand (.constant bit 0)))
      for st in ← dropCode failed fuel t (← place p) do
        emit st
      let next ← jump bb
      if let some flag := failed then
        emit (.branch (.move flag) (← onPanic unwind) (seq [next]))
      else
        emit next
  | .TailCall .. => throw "expected a normalized tail call"
  | .Drop _ _ _ _ (some _) => throw "async drop requires drop elaboration"
  | .Yield .. | .CoroutineDrop =>
      throw "coroutine transformation is required before runtime MIR"
  | .InlineAsm _ =>
      throw "unbound inline assembly: link a target model with Translation.linkAssembly"

-- Every stack load, including an indirect callee, precedes the exit.
-- The saved operands are registers in the outer scope. The tail action
-- is dispatched there only after with_storage has freed the last slot.
def tailCall (i depth : Nat) (fn : Operand) (actual : Array SpannedOperand) : M Unit := do
  let dest : Place := ⟨0,#[]⟩
  let recover ← checkAction .Continue
  let (target,operands) ← prepare dest fn actual
  let saved ←
    operands.mapM
      fun (a,t) => do
        let v ← assignTemp (← ty t) (.operand a)
        return (Rattle.Typed.Operand.move v,t)
  for st in ← releaseFrame do
    emit st
  emit (← setPc i)
  emit (.exit (2 * depth + 1))
  let before ← get
  modify fun s => {s with stack := [],mapped := [],code := #[]}
  if let some status ← preparedCall dest target saved recover then
    emit (.return (.move status))
  else
    terminator .Return
  modify
    fun s =>
      {
        s with
          stack := before.stack,
          mapped := before.mapped,
          code := before.code,
          tails := (i,seq s.code.toList) :: s.tails
      }

end Rust.TypedBody.Emit
