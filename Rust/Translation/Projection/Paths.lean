-- Local: Project Rust MIR blocks and control-flow paths onto ordered access traces.
module

public import Rust.Translation.Projection.Access
public import Rust.Translation.Emit.Context
public import Rust.Translation.Emit.Storage

@[expose] public section
namespace Rust.Translation.Projection

open Miri.MIR Rust.Borrow Rust.Borrow.Places

-- A scalar-only call cannot pass a borrowed address to the callee.
-- Calls with reference arguments or results need their own loan evidence.
def scalarPlace (src : Rust.MIR.Function) (p : Place) : Bool :=
  p.projection.isEmpty
  && match src.body.locals[p.localId]?.bind (src.types[·]?) with
      | some .unit | some .bool | some (.int _) | some (.float _) => true
      | _ => false

def callOperandType (src : Rust.MIR.Function) : Operand → Option TyId
  | .Copy p | .Move p =>
      (((Translation.placeTy p).run ⟨src,#[]⟩).run ()).toOption.map Prod.fst
  | .Constant ⟨_,_,.Val _ t⟩ => some t
  | .RuntimeChecks _ => src.types.findIdx? (· == .bool)

/-- Validate the erased signature against the operands that the runtime MIR actually passes.
    The contract separately accounts for the lifetimes and effects of the selected target. -/
def indirectCall (src : Rust.MIR.Function) (fn : Operand) (args : Array SpannedOperand)
    (dst : Place) (target : Option BasicBlockId)
    : Option Unit := do
  let .fnPtr params result ← src.types[← callOperandType src fn]? | none
  guard (params.length == args.size)
  for arg in args, ty in params do
    if arg.operand matches .RuntimeChecks _ then
      guard (src.types[ty]? == some .bool)
    else
      guard (callOperandType src arg.operand == some ty)
  if target.isSome then
    guard (callOperandType src (.Copy dst) == some result)

def splitReportedUnwind (reported : Bool) (u : UnwindAction) : Bool :=
  reported && (u matches .Cleanup _ | .Continue)

-- Outcome-specific effects occur after the common statements. Both
-- edges evaluate the operands. Only a successful call writes a result.
def sourceBlock (src : Rust.MIR.Function) (bb : Nat)
    (reported : BasicBlockId → Bool := fun _ => false)
    : Option (Nat × Option Bool) := do
  let n := src.body.basicBlocks.size
  if bb < n then return (bb,none)
  let parent := (bb - n) / 2
  let b ← src.body.basicBlocks[parent]?
  let valid : Bool :=
    match b.terminator.kind with
    | .Call _ _ _ (some _) u .. =>
        (u matches .Cleanup _) || splitReportedUnwind (reported parent) u
    | .Drop _ _ u _ none => splitReportedUnwind (reported parent) u
    | _ => false
  guard valid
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

def readAt {α : Type} (src : Rust.MIR.Function) (visit : Visitor α)
    (key : Rattle.Typing.Key) (st : StatementKind)
    : Option (List α) := do
  if let .StorageLive _ := st then return []
  if let .StorageDead i := st then return ← visit ⟨i,#[]⟩ .deinit
  if let .SetDiscriminant p _ := st then
    return ← visit ((statePlace src p).getD p) .write
  if let .Assign dst (.RawPtr kind p) := st then
    -- Address formation reads indices and intermediate pointers. Preserve
    -- the dedicated metadata and pointer-transport cases of readValue.
    unless p.projection == #[.Deref] && kind != .Mut do
      return (← mention visit p) ++ (← visit dst .write)
  if let .Assign dst (.Discriminant p) := st then
    if let some tag := statePlace src p then
      return (← visit tag .copy) ++ (← visit dst .write)
    -- A tag read through a reference observes the referent's variant.
    if p.projection matches #[.Deref] then
      return (← visit p .inspect) ++ (← visit dst .write)
  if let .Assign dst (.CopyForDeref p@⟨i,#[.Deref,.Field 0 _]⟩) := st then
    if let some (.ref _ box) := src.body.locals[i]?.bind (src.types[·]?) then
      if src.types[box]? matches some (.boxed _) then
        return (← visit p .inspect) ++ (← visit dst .write)
  readStatement visit key st

def inStorage (managed live : List LocalId) (p : Place) : Bool :=
  let present := fun i => !managed.contains i || live.contains i
  present p.localId
  && p.projection.all
      fun step =>
        match step with
        | .Index i => present i
        | _ => true

def liveVisit {α : Type} (visit : Visitor α) (managed live : List LocalId) : Visitor α :=
  fun p access => do
    guard (inStorage managed live p)
    visit p access

-- Unwind paths can share a cleanup block although unrelated locals
-- have different storage. Keep only definitely live slots. A marker
-- whose effect differs between entries still requires a split.
def entryStorage (body : Body) (parent : Nat) (managed : List LocalId)
    : Option (List LocalId) := do
  if let .ok (_,scopes) := Storage.plan body then
    return (scopes[parent]?.join).getD []
  let (states,_) ←
    (Storage.specialize body body.basicBlocks.size managed.eraseDups).toOption
  let entries := (states.toList.filter (·.source == parent)).map Storage.Entry.live
  let some first := entries.head? | none
  let live := first.filter fun i => entries.all (·.contains i)
  for st in (← body.basicBlocks[parent]?).statements do
    match st.kind with
    | .StorageLive i | .StorageDead i =>
        guard (entries.all fun xs => xs.contains i == live.contains i)
    | _ => pure ()
  return live

-- A single normal output can use the same reference-flow interface
-- as a call. Preserve input order, including the input of an inout.
def assemblyOperands (a : InlineAsmTerminator)
    : Option (List Operand × Place × BasicBlockId) := do
  let #[target] := a.targets | none
  guard (!a.options.mayUnwind && !a.options.noReturn && (a.unwind matches .Unreachable))
  let mut inputs := #[]
  let mut result := none
  for op in a.operands do
    match op with
    | .In _ v | .InOut _ _ v _ => inputs := inputs.push v
    | .Label _ => none
    | _ => pure ()
    match op with
    | .Out _ _ (some p) | .InOut _ _ _ (some p) =>
        guard result.isNone
        result := some p
    | _ => pure ()
  return (inputs.toList,← result,target)

-- Storage boundaries belong to the common prefix of a call or drop.
-- Its edge blocks begin with the final stack of that prefix.
def beforeTerm {α : Type} (original : Body) (src : Rust.MIR.Function)
    (visit : Visitor α) (parent offset : Nat) (onEdge : Bool) (b : BasicBlock)
    (managed : List LocalId)
    : Option (List (List α) × Visitor α) := do
  let mut live ← entryStorage original parent managed
  let mut events := #[]
  for st in b.statements, n in [:b.statements.size] do
    let mut step := []
    for action in Translation.Storage.actions live st.kind do
      if !onEdge then
        if let .PlaceMention p := action then guard (inStorage managed live p)
        let xs ← readAt src (liveVisit visit managed live) (offset + n + 1) action
        step := step ++ xs
      live ← (Translation.Storage.next live action).toOption
    if !onEdge then events := events.push step
  return (events.toList,liveVisit visit managed live)

-- One group per source statement, including empty groups. Routes,
-- call argument offsets and two-phase activation points all use these
-- same groups after resolving implicit releases and redundant markers.
def statementEvents {α : Type} (withContracts : Bool) (src : Rust.MIR.Function)
    (visit : Visitor α) (original : Body) (parent : Nat) (b : BasicBlock) (onEdge : Bool)
    : Option (List (List α) × Visitor α) := do
  let offset :=
    (src.body.basicBlocks.toList.take parent).foldl
      (fun n prev => n + prev.statements.size) 0
  let managed := Translation.Storage.managed original
  if managed.isEmpty then do
    let before ←
      (if onEdge then [] else b.statements.toList).zipIdx (offset + 1)
      |>.mapM
          fun (s,k) => do
            readAt src visit k s.kind
    pure (before,visit)
  else do
    -- The legacy per-register trace assumes a single dispatch per block.
    guard withContracts
    beforeTerm original src visit parent offset onEdge b managed

def projectBlock {α : Type} (withContracts : Bool) (src : Rust.MIR.Function)
    (visit : Visitor α) (bb : BasicBlockId) (original : Body := src.body)
    (reported : BasicBlockId → Bool := fun _ => false)
    : Option (List α × List BasicBlockId) := do
  let (parent,branch) ← sourceBlock src bb reported
  let b ← src.body.basicBlocks[parent]?
  guard (parent != 0 || !b.cleanup)
  let (before,visit) ←
    statementEvents withContracts src visit original parent b branch.isSome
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
        let targets ← outcomes src b next unwind
        if splitReportedUnwind (reported parent) unwind then
          match branch with
          | none =>
              let start := src.body.basicBlocks.size + 2 * parent
              pure ([],[start,start + 1])
          | some normal =>
              pure (← visit p action,if normal then [next] else targets.drop 1)
        else
          pure (← visit p action,targets)
    | .InlineAsm asm => do
        guard withContracts
        let (inputs,dst,target) ← assemblyOperands asm
        let _ ← (Translation.edge src.body target b.cleanup).toOption
        let reads ← inputs.mapM (readOperand visit)
        pure (reads.flatten ++ (← visit dst .write),[target])
    | .SwitchInt test arms => do
        let reads ← readOperand visit test
        let cases := arms.cases.toList.map fun (.Case _ next) => next
        for target in cases ++ [arms.otherwise] do
          let _ ← (Translation.edge src.body target b.cleanup).toOption
        pure (reads, cases ++ [arms.otherwise])
    | .Call fn args dest target unwind _ _ => do
        let calleeReads ←
          match fn with
          | .Constant ⟨_,_,.Val .ZeroSized ty⟩ => do
              match ← src.types[ty]? with
              | .fnDef (.direct ..) => pure ()
              | .fnDef (.pointerMethod op) =>
                  guard
                    (withContracts
                      && ![
                            "add",
                            "sub",
                            "offset",
                            "byte_add",
                            "byte_sub",
                            "byte_offset"
                          ].contains
                            op)
              | .fnDef (.memory op) =>
                  guard
                    (withContracts && ["mem_swap","mem_replace","mem_forget"].contains op)
              | .fnDef (.method ..)
              | .fnDef (.storage "leak" _)
              | .fnDef .pinNew
              | .fnDef .pinGet
              | .fnDef .tryBranch
              | .fnDef .fromResidual
              | .fnDef .intoFuture
              | .fnDef (.closure ..)
              | .fnDef .strLen
              | .fnDef .strBytes
              | .fnDef (.numeric ..)
              | .fnDef (.boxNew _)
              | .fnDef (.intFrom ..) => guard withContracts
              | .fnDef (.panic _) => guard (args.isEmpty && target.isNone)
              | _ => none
              pure []
          | _ => do
              guard withContracts
              indirectCall src fn args dest target
              readOperand visit fn
        let _ ← (Translation.checkUnwind src.body b.cleanup unwind).toOption
        guard (target.isNone || withContracts || scalarPlace src dest)
        let reads ←
          args.toList.mapM
            fun arg => do
              match arg.operand with
              | .Copy p | .Move p => guard (withContracts || scalarPlace src p)
              | .RuntimeChecks _ => pure ()
              | .Constant ⟨_,_,.Val v t⟩ =>
                  let ty ← src.types[t]?
                  guard
                    (withContracts
                      || ty == .unit
                      || (!(v matches .ZeroSized)
                          && (ty matches .bool | .int _ | .float _)))
              readOperand visit arg.operand
        let reads := calleeReads ++ reads.flatten
        let some next := target | do
          let targets :=
            match unwind with
            | .Cleanup handler => [handler]
            | _ => []
          pure (reads,targets)
        let targets ← outcomes src b next unwind
        if targets.length == 2 || splitReportedUnwind (reported parent) unwind then
          match branch with
          | none =>
              let start := src.body.basicBlocks.size + 2 * parent
              pure ([],[start,start + 1])
          | some false => pure (reads,targets.drop 1)
          | some true => pure (reads ++ (← visit dest .write),[next])
        else
          pure (reads ++ (← visit dest .write),[next])
    | _ => none
  return (before.flatten ++ last, targets)

def blockEvents {α : Type} (src : Rust.MIR.Function) (visit : Visitor α)
    (bb : BasicBlockId) :=
  projectBlock false src visit bb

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
  let slot := MIR.sourceLocal n i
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
    let reg := MIR.logicalLocal n
    let visit : Visitor (Rattle.Language.Local × Use) :=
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

-- Check the original body and both possible edge rows of each fallible
-- call. A local used only on cleanup is still observable.
def checkPlaces (f : Rust.MIR.Function) (check : Visitor Unit) : Option Unit := do
  let src := f.calls
  for bb in [:3 * src.body.basicBlocks.size] do
    if (sourceBlock src bb).isSome then
      let _ ← projectBlock true src check bb f.body

-- A folded compiler temporary must be absent from every remaining use,
-- including an index operand and a use on a cleanup edge.
def unusedTemps (f : Rust.MIR.Function) (temps : Array LocalId) : Option Unit :=
  checkPlaces f
    fun p _ => do
      guard
        (!temps.contains p.localId
          && p.projection.all
              fun
              | .Index i => !temps.contains i
              | _ => true)
      return []

end Rust.Translation.Projection
