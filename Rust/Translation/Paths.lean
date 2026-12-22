-- Local: Translation from lean-miri syntax to Rattle typed bodies.
module

public import Rust.Translation.Access
public import Rust.Translation.Emit.Context

@[expose] public section
namespace Rust.Borrow.Places

open Miri.MIR

-- A scalar-only call cannot pass a borrowed address to the callee.
-- Calls with reference arguments or results need their own loan evidence.
def scalarPlace (src : Rust.MIR.Function) (p : Place) : Bool :=
  p.projection.isEmpty
  && match src.body.locals[p.localId]?.bind (src.types[·]?) with
      | some .unit | some .bool | some (.int _) | some (.float _) => true
      | _ => false

-- Split a fallible call into two edge blocks after its statements.
-- Both evaluate the arguments. Only the successful edge writes a result.
def sourceBlock (src : Rust.MIR.Function) (bb : Nat) : Option (Nat × Option Bool) := do
  let n := src.body.basicBlocks.size
  if bb < n then return (bb,none)
  let parent := (bb - n) / 2
  let b ← src.body.basicBlocks[parent]?
  guard (b.terminator.kind matches .Call _ _ _ (some _) (.Cleanup _) ..)
  return (parent,some ((bb - n) % 2 == 0))

def outcomes (src : Rust.MIR.Function) (b : BasicBlock) (next : Nat) (u : UnwindAction)
    : Option (List Nat) := do
  let _ ← (Translation.edge src.body next b.cleanup).toOption
  let _ ← (Translation.checkUnwind src.body b.cleanup u).toOption
  match u with
  | .Cleanup handler => return [next,handler]
  | _ => return [next]

-- The loan tree uses source capture numbers, followed by the state
-- word. Saved children are reached through their variant projections.
def statePlace (src : Rust.MIR.Function) (p : Place) : Option Place := do
  let (t,_) ← (((Translation.placeTy p).run ⟨src,#[]⟩).run ()).toOption
  let .aggregate (.frame _ n _) (state :: _) ← src.types[t]? | none
  return ⟨p.localId,p.projection.push (.Field n state)⟩

-- Only rustc's saved child is destroyed through a frame pointer. An
-- ordinary Move of the same place must still fail Places.Typed.
def savedChild (src : Rust.MIR.Function) (p : Place) : Bool :=
  Id.run do
    let #[.Deref,.Downcast _ tag,.Field 0 t] := p.projection | return false
    let some (.ref .Mut f) := src.body.locals[p.localId]?.bind (src.types[·]?)
    | return false
    let some (.aggregate (.frame _ n saved) ts) := src.types[f]? | return false
    let some slot := Rust.MIR.savedSlot saved tag 0 | return false
    let some (.aggregate .option [e]) := ts[n + 1 + slot]?.bind (src.types[·]?)
    | return false
    return e == t

def readAt {α : Type} (src : Rust.MIR.Function) (visit : Visit α)
    (key : Rattle.Typing.Key) (st : StatementKind)
    : Option (List α) := do
  if let .SetDiscriminant p _ := st then
    return ← visit ((statePlace src p).getD p) .write
  if let .Assign dst (.Discriminant p) := st then
    if let some tag := statePlace src p then
      return (← visit tag .copy) ++ (← visit dst .write)
  readStatement visit key st

def projectBlock {α : Type} (withContracts : Bool) (src : Rust.MIR.Function)
    (visit : Visit α) (bb : BasicBlockId)
    : Option (List α × List BasicBlockId) := do
  let (parent,branch) ← sourceBlock src bb
  let b ← src.body.basicBlocks[parent]?
  guard (parent != 0 || !b.cleanup)
  let offset :=
    (src.body.basicBlocks.toList.take parent).foldl
      (fun n prev => n + prev.statements.size) 0
  let before ←
    (if branch.isSome then [] else b.statements.toList).zipIdx (offset + 1)
    |>.mapM
        fun (s,k) =>
          readAt src visit k s.kind
  let (last, targets) ←
    match b.terminator.kind with
    | .Return => do
        guard (!b.cleanup)
        let result ← src.types[← src.body.locals[0]?]?
        let take ← if result matches .unit then pure [] else visit ⟨0,#[]⟩ .move
        pure (take, [])
    | .UnwindResume | .UnwindTerminate _ => do
        guard b.cleanup
        pure ([],[])
    | .Unreachable => pure ([],[])
    | .FalseEdge next imaginary => do
        let _ ← (Translation.edge src.body next b.cleanup).toOption
        let _ ← (Translation.edge src.body imaginary b.cleanup).toOption
        pure ([],[next,imaginary])
    | .FalseUnwind next unwind => do
        pure ([],← outcomes src b next unwind)
    | .Goto next _ => do
        let _ ← (Translation.edge src.body next b.cleanup).toOption
        pure ([], [next])
    | .Assert test _ _ next unwind => do
        pure (← readOperand visit test,← outcomes src b next unwind)
    | .Drop p next unwind _ none => do
        let action := if withContracts && savedChild src p then Access.destroy else .move
        pure (← visit p action,← outcomes src b next unwind)
    | .SwitchInt test arms => do
        let reads ← readOperand visit test
        let cases := arms.cases.toList.map fun (.Case _ next) => next
        for target in cases ++ [arms.otherwise] do
          let _ ← (Translation.edge src.body target b.cleanup).toOption
        pure (reads, cases ++ [arms.otherwise])
    | .Call (.Constant ⟨_,_,.Val .ZeroSized ty⟩) args dest target unwind _ _ => do
        match ← src.types[ty]? with
        | .fnDef (.direct ..) => pure ()
        | .fnDef (.pointerMethod op) =>
            guard
              (withContracts
                && !["add","sub","offset","byte_add","byte_sub","byte_offset"].contains
                      op)
        | .fnDef (.memory op) =>
            guard (withContracts && ["mem_swap","mem_replace","mem_forget"].contains op)
        | .fnDef (.method ..)
        | .fnDef .pinNew
        | .fnDef .pinGet
        | .fnDef .tryBranch
        | .fnDef .fromResidual
        | .fnDef .intoFuture
        | .fnDef (.closure _)
        | .fnDef .strLen
        | .fnDef .strBytes
        | .fnDef (.numeric ..)
        | .fnDef (.boxNew _)
        | .fnDef (.intFrom ..) => guard withContracts
        | .fnDef (.panic _) => guard (args.isEmpty && target.isNone)
        | _ => none
        let _ ← (Translation.checkUnwind src.body b.cleanup unwind).toOption
        guard (target.isNone || withContracts || scalarPlace src dest)
        let reads ←
          args.toList.mapM
            fun arg => do
              match arg.operand with
              | .Copy p | .Move p => guard (withContracts || scalarPlace src p)
              | .RuntimeChecks _ => pure ()
              | .Constant ⟨_,_,.Val .ZeroSized t⟩ =>
                  match ← src.types[t]? with
                  | .unit => pure ()
                  | .aggregate .option [never] =>
                      guard
                        (withContracts
                          && (src.types[ty]? matches some (.fnDef .fromResidual))
                          && (src.types[never]? matches some (.aggregate .never [])))
                  | _ => none
              | .Constant ⟨_,_,.Val _ t⟩ =>
                  guard
                    (src.types[t]?
                      matches some .unit | some .bool | some (.int _) | some (.float _))
              readOperand visit arg.operand
        let some next := target | do
          let targets :=
            match unwind with
            | .Cleanup handler => [handler]
            | _ => []
          pure (reads.flatten,targets)
        let targets ← outcomes src b next unwind
        match targets,branch with
        | [_,_],none =>
            let start := src.body.basicBlocks.size + 2 * parent
            pure ([],[start,start + 1])
        | [_,handler],some false => pure (reads.flatten,[handler])
        | _,_ => pure (reads.flatten ++ (← visit dest .write),[next])
    | .Call fn args dest (some next) unwind _ _ => do
        -- For scalar signatures a function pointer cannot transport a loan.
        -- Evaluate the callee before the arguments, just as in the typed body.
        guard (withContracts && scalarPlace src dest)
        let callee ←
          match fn with
          | .Copy p | .Move p => some p
          | _ => none
        guard callee.projection.isEmpty
        let .fnPtr params result ← src.types[← src.body.locals[callee.localId]?]? | none
        guard
          (params.length == args.size && src.body.locals[dest.localId]? == some result)
        let mut reads ← readOperand visit fn
        for a in args, t in params do
          guard
            (src.types[t]?
              matches some .unit | some .bool | some (.int _) | some (.float _))
          match a.operand with
          | .Copy p | .Move p =>
              guard (p.projection.isEmpty && src.body.locals[p.localId]? == some t)
          | .RuntimeChecks _ => guard (src.types[t]? matches some .bool)
          | .Constant ⟨_,_,.Val _ u⟩ => guard (t == u)
          reads := reads ++ (← readOperand visit a.operand)
        let [target] ← outcomes src b next unwind | none
        pure (reads ++ (← visit dest .write),[target])
    | _ => none
  return (before.flatten ++ last, targets)

def blockEvents {α : Type} (src : Rust.MIR.Function) (visit : Visit α) :=
  projectBlock false src visit

-- Each dispatch initializes or updates the program counter, then reads it once.
def blockUses (src : Rust.MIR.Function) (slot : LocalId) (dispatch : Bool)
    (bb : BasicBlockId)
    : Option (List Use × List BasicBlockId) := do
  let (uses,targets) ← blockEvents src (atLocal slot) bb
  if dispatch then
    -- The edge blocks only split the source events. They are never
    -- entered through the target's program counter.
    if bb >= src.body.basicBlocks.size then return ([],targets)
    return ([⟨[],.write⟩,⟨[],.copy⟩],targets)
  return (uses,targets)

-- An unsupported arm, missing target or cycle fails the entire projection.
def walk {α : Type} (block : BasicBlockId → Option (List α × List BasicBlockId))
    : Nat → BasicBlockId → Option (List (List α))
  | 0, _ => none
  | fuel + 1, bb => do
      let (here, targets) ← block bb
      if targets.isEmpty then return [here]
      let rest ← targets.mapM (walk block fuel)
      return rest.flatten.map (here ++ ·)

def pathsFrom (src : Rust.MIR.Function) (slot : LocalId) (dispatch : Bool) :=
  walk (blockUses src slot dispatch)

/-- Invert Translation.reg for source slots. The caller supplies the
    dispatch register. Other temporaries need separate evidence. -/
def localBlock (src : Rust.MIR.Function) (pc : Option Rattle.Language.Local)
    (i : Rattle.Language.Local) (bb : BasicBlockId)
    : Option (List Use × List BasicBlockId) := do
  let n := src.body.argumentCount
  let dispatch := pc == some i
  guard (n < src.body.locals.size)
  guard (dispatch == (i >= src.body.locals.size))
  let slot := if i < n then i + 1 else if i == n then 0 else i
  blockUses src slot dispatch bb

def paths (src : Rust.MIR.Function) (pc : Option Rattle.Language.Local)
    (i : Rattle.Language.Local)
    : Option (List (List Use)) :=
  walk (localBlock src pc i) (2 * src.body.basicBlocks.size) 0

/-- Preserve order across locals and through joins. A shared prefix or
    suffix uses the same issue keys on every path traversing it. -/
def orderedBlock (src : Rust.MIR.Function)
    : Nat → Option (List (Rattle.Language.Local × Use) × List Nat) :=
  fun bb => do
    let n := src.body.argumentCount
    guard (n < src.body.locals.size)
    let reg := fun i : Nat => if i == 0 then n else if i <= n then i - 1 else i
    let visit : Visit (Rattle.Language.Local × Use) :=
      fun p a => do
        guard (p.localId < src.body.locals.size)
        return [(reg p.localId,⟨← pathOf p,a⟩)]
    blockEvents src visit bb

def orderedPaths (src : Rust.MIR.Function) :=
  walk (orderedBlock src) (2 * src.body.basicBlocks.size) 0

def ordered (src : Rust.MIR.Function) : Option (List (Rattle.Language.Local × Use)) := do
  guard (src.body.basicBlocks.size == 1)
  let [xs] ← orderedPaths src | none
  return xs

/-- Rattle parameter indices backed by a Rust reference type. -/
def referenceInput (src : Rust.MIR.Function) (i : Rattle.Language.Local) (mutable : Bool)
    : Bool :=
  i < src.body.argumentCount
  && (match src.body.locals[i + 1]?.bind (src.types[·]?) with
      | some (.ref .Mut _) => true
      | some (.ref .Not _) => !mutable
      | _ => false)

end Rust.Borrow.Places
