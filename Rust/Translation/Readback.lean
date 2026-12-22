-- Local: Read control flow, call sites and return reports from MIR and typed bodies.
module

public import Miri.MIR.Syntax
public import Rattle.Compiler.Body.Syntax
public import Rattle.Logic.Semantics.Language.Syntax

@[expose] public section
namespace Rust.Embedding
open Miri.MIR Rattle

inductive Event where
  | jump (block : Nat)
  | branch
  | switch
  | arm (keys : List Nat)
  | otherwise
  | report
  | abort
  | unreachable
deriving Repr, DecidableEq

def onPanic : UnwindAction → Event
  | .Cleanup j => .jump j
  | .Continue => .report
  | .Terminate _ => .abort
  | .Unreachable => .unreachable

-- Independent of the encoding. Failure comes first for a destructor
-- and success first for a call.
def runtimeEdges : TerminatorKind → List Event
  | .Goto j _ | .FalseEdge j _ | .FalseUnwind j _ => [.jump j]
  | .SwitchInt _ ts =>
      .switch :: ts.cases.toList.flatMap (fun (.Case k j) => [.arm [k],.jump j])
      ++ [.otherwise,.jump ts.otherwise]
  | .Assert _ _ _ j u => [.branch,.jump j,onPanic u]
  | .Drop _ j u .. => [.branch,onPanic u,.jump j]
  | .Call _ _ _ dest u .. =>
      [.switch,.arm [1],(dest.map Event.jump).getD .unreachable,.otherwise,onPanic u]
  | .TailCall .. | .Return | .UnwindResume => [.report]
  | .UnwindTerminate _ => [.abort]
  | .Unreachable => [.unreachable]
  | .InlineAsm a =>
      .switch :: a.targets.toList.zipIdx.flatMap (fun (j,k) => [.arm [k],.jump j])
      ++ [.otherwise,onPanic a.unwind]
  | .Yield .. | .CoroutineDrop => []

-- Read actual assignments to the control register, including nested
-- branches. No access to a source block, source metadata or adapter state.
mutual
  def readControl (pc : Nat) : Typed.Body → List Event
    | .skip => []
    | .seq _ st rest => readStep pc st ++ readControl pc rest

  def readStep (pc : Nat) : Typed.Statement → List Event
    | .assign x (.operand (.constant _ n)) => if x = pc then [.jump n] else []
    | .branch _ y n => .branch :: readControl pc y ++ readControl pc n
    | .switch _ arms => .switch :: readArms pc arms
    | .scope _ body | .block body | .loop body => readControl pc body
    | .return _ => [.report]
    | .abort => [.abort]
    | .unreachable => [.unreachable]
    | _ => []

  def readArms (pc : Nat) : Typed.Arms → List Event
    | .otherwise b => .otherwise :: readControl pc b
    | .arm ks b rest => .arm ks :: readControl pc b ++ readArms pc rest
end

def rows : Typed.Arms → List (Nat × Typed.Body)
  | .otherwise _ => []
  | .arm ks b rest => ks.map (fun k => (k,b)) ++ rows rest

def readDispatch : Typed.Body → Option (Nat × Typed.Arms)
  | .seq _ (.write ..) rest => readDispatch rest
  | .seq _ (.assign pc (.operand (.constant _ 0)))
      (.seq _ (.loop (.seq _ (.switch (.variable test) cases) .skip)) .skip) =>
      if test = pc then some (pc,cases) else none
  | _ => none

def readRows (f : Typed.Function) : Option (Nat × List (Nat × Typed.Body)) := do
  let .seq _ (.scope _ body) .skip := f.body | none
  let (pc,cases) ← readDispatch body
  return (pc,rows cases)

def graph (f : Typed.Function) : Option (List (Nat × List Event)) := do
  let (pc,xs) ← readRows f
  return xs.map fun (i,b) => (i,readControl pc b)

def sourceGraph (b : Body) : List (Nat × List Event) :=
  b.basicBlocks.toList.zipIdx.map fun (bb,i) => (i,runtimeEdges bb.terminator.kind)

-- Data operations can use imports too. Inspect the *last* call before
-- the reporting switch or tail return rather than the first in a block.
def lastCall : Typed.Body → Option (Nat × Typed.Callee × List Typed.Operand)
  | .skip => none
  | .seq _ (.call k f xs) rest => (lastCall rest).or (some (k,f,xs))
  | .seq _ _ rest => lastCall rest

def switchKeys : Typed.Body → List Nat
  | .skip => []
  | .seq _ (.switch _ cases) _ => (rows cases).map Prod.fst
  | .seq _ _ rest => switchKeys rest

-- Classify an ABI return by the producer of the actual returned register.
inductive Report where
  | success
  | unwind
  | forwardCall
deriving Repr, DecidableEq

def producer : Typed.Statement → Typed.Body → Option Report
  | st, .seq _ (.return (.move x)) .skip =>
      match st with
      | .assign y (.construct 1 [_]) => if x = y then some .success else none
      | .assign y (.construct 0 []) => if x = y then some .unwind else none
      | .call y .. => if x = y then some .forwardCall else none
      | _ => none
  | _,_ => none

def readReport : Typed.Body → Option Report
  | .skip => none
  | .seq _ st rest => (readReport rest).or (producer st rest)

/-- A view of the lowered entry, ending at the real switch arms. -/
inductive Dispatch where
  | stack (x : Language.Local) (ty : Language.Ty) (inner : Dispatch)
  | store (p : Language.Place) (a : Language.Operand) (tail : Dispatch)
  | start (pc : Language.Local) (arms : Language.Arms)

def Dispatch.body : Dispatch → Language.Body
  | .stack x ty inner => .seq (.with_storage x ty inner.body) .skip
  | .store p a tail => .seq (.store p a) tail.body
  | .start pc arms =>
      .seq (.assign pc (.operand (.constant (.int .u32) 0)))
        (.seq (.loop (.seq (.switch (.copy pc) arms) .skip)) .skip)

end Rust.Embedding
