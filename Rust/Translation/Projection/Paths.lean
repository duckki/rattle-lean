-- Local: Project Rust MIR blocks and control-flow paths onto ordered access traces.
module

public import Rust.Translation.Emit.Singletons
public import Rust.Translation.Emit.Headers
public import Rust.Translation.Projection.Access
public import Rust.Translation.Projection.Extract
public import Rust.Translation.Emit.Context
public import Rust.Translation.Emit.Storage

@[expose] public section
namespace Rust.Translation
open Miri.MIR

def leavesIndex (i : LocalId) : Projection.PlaceUse → Bool
  | .borrow _ _ p | .reborrow _ _ p | .rawAddress _ p | .write p
  | .writeDiscriminant p _ | .drop p => p.localId != i
  | .storageLive j | .storageDead j => j != i
  | _ => true

/-- A unique literal assignment can account for an index even when it
    is below a length guard. Keep the original read. Definite assignment
    is checked by the ordinary register and borrow judgments. -/
def literalIndex (src : Rust.MIR.Function) (i : LocalId) : Option Nat := do
  guard (src.body.argumentCount < i)
  let mut found := none
  for b in src.body.basicBlocks do
    for st in b.statements do
      match st.kind with
      | .Assign ⟨j,#[]⟩ (.Use (.Constant ⟨_,_,.Val (.Scalar (.Int n 8)) ty⟩) _) =>
        if i == j then
          guard (found.isNone && n < 2 ^ 64 && src.body.locals[i]? == some ty &&
            src.types[ty]? == some (.int .usize))
          found := some n
      | _ =>
        for use in (Projection.statementSite st.kind).uses do
          guard (leavesIndex i use)
    let term := b.terminator.kind
    let site := Projection.terminatorSite term
    for use in site.uses ++ site.diagnosticUses do
      guard (leavesIndex i use)
    match term with
    | .Call _ _ dst .. => guard (dst.localId != i)
    | .InlineAsm .. | .Yield .. => none
    | _ => pure ()
  found

end Rust.Translation

namespace Rust.Translation.Import
open Miri.MIR

/-- Check operands, assertion diagnostics, and outputs separately.
    The latter need not occur among the input places. -/
def avoidsTerm (occurs : Projection.PlaceUse → Bool) (term : TerminatorKind) : Bool :=
  let site := Projection.terminatorSite term
  !site.uses.any occurs && !site.diagnosticUses.any occurs &&
    match term with
    | .Call _ _ dst .. => !occurs (.write dst)
    | .Yield .. | .InlineAsm .. => false
    | _ => true

/-- A cast used to inspect an address must not create a second
    untracked way to access or pass the pointee. -/
def addressBitsOnly (m : Rust.MIR.Function) (i : LocalId) : Bool := Id.run do
  if i ≤ m.body.argumentCount then return false
  let occurs := Projection.PlaceUse.mentions i
  for b in m.body.basicBlocks do
    unless avoidsTerm occurs b.terminator.kind do return false
    for st in b.statements do
      let site := Projection.statementSite st.kind
      unless (site.uses ++ site.diagnosticUses).any occurs do continue
      match st.kind with
      | .StorageLive _ | .StorageDead _ => pure ()
      | .Assign ⟨j,#[]⟩ (.Cast .PtrToPtr (.Copy ⟨k,#[]⟩) _) =>
        unless j == i && k != i do return false
      | .Assign ⟨j,#[]⟩ (.Cast .Transmute (.Copy ⟨k,#[]⟩) t)
      | .Assign ⟨j,#[]⟩ (.Cast .Transmute (.Move ⟨k,#[]⟩) t) =>
        unless k == i && j != i && m.body.locals[j]? == some t &&
            m.types[t]? == some (.int .usize) do return false
      | _ => return false
  return true

end Rust.Translation.Import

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

-- Use the logical source index for the state. The place visitor maps
-- it to field zero of the emitted frame, immediately before the captures.
def statePlace (src : Rust.MIR.Function) (p : Place) : Option Place := do
  let (t,_) ← (((Translation.placeTy p).run ⟨src,#[]⟩).run ()).toOption
  let .aggregate (.frame _ n _) (state :: _) ← src.types[t]? | none
  return ⟨p.localId,p.projection.push (.Field n state)⟩

-- Consuming a subobject through an exclusive frame reference is
-- confined to declared captures and saved payloads. Descend only
-- through statically checked products and fixed array elements.
def savedPayload (src : Rust.MIR.Function) (p : Place) : Option TyId := do
  let .ref .Mut f ← src.types[← src.body.locals[p.localId]?]? | none
  let .aggregate (.frame _ n saved) ts ← src.types[f]? | none
  let (child,rest) ← match p.projection.toList with
    | .Deref :: .Field i t :: rest => do
      guard (i < n && ts[i + 1]? == some t)
      pure (t,rest)
    | .Deref :: .Downcast _ tag :: .Field i t :: rest => do
      let slot ← Rust.MIR.savedSlot saved tag i
      let .aggregate .option [e] ← src.types[← ts[n + 1 + slot]?]? | none
      guard (e == t)
      pure (t,rest)
    | _ => none
  let mut ty := child
  for step in rest do
    match step, ← src.types[ty]? with
    | .Field i t,.aggregate (.tuple size) fields
    | .Field i t,.aggregate (.closure _ size _) fields
    | .Field i t,.aggregate (.adt _ [size]) fields =>
      guard (fields.length == size && fields[i]? == some t)
      ty := t
    | .ConstantIndex i min fromEnd,.array elem size =>
      guard (Rust.MIR.validIndex i min fromEnd (some size))
      ty := elem
    | _,_ => none
  return ty

/-- A fixed range of elements can be dropped in place when the
    enclosing array is an owned frame payload. This test is for a
    destructor. A transfer to another place still needs a route. -/
def savedChild (src : Rust.MIR.Function) (p : Place) : Bool := Id.run do
  if let some (.Subslice lo hi false) := p.projection.back? then
    let some ty := savedPayload src {p with projection := p.projection.pop} | return false
    let some (.array _ n) := src.types[ty]? | return false
    return decide (lo ≤ hi ∧ hi ≤ n)
  return (savedPayload src p).isSome

-- The next write after a destructive update must restore the same
-- borrowed subobject. Allow independent constant assignments (drop
-- flags), but no intervening read of the old value or call.
def restoresPlace (src : Rust.MIR.Function) (p : Place) (target : BasicBlockId) : Bool :=
  Id.run do
    let some block := src.body.basicBlocks[target]? | return false
    for st in block.statements do
      match st.kind with
      | .Nop => continue
      | .Assign dst (.Use (.Copy ⟨i,#[]⟩) _) | .Assign dst (.Use (.Move ⟨i,#[]⟩) _) =>
        return dst == p && i != p.localId
      | .Assign dst (.Use (.Constant _) _) =>
        if dst == p then return true
        unless dst.projection.isEmpty && dst.localId != p.localId &&
            scalarPlace src dst do return false
      | _ => return false
    return false

/-- In-place replacement through an exclusive pointer. Neither the
    replace bit nor the normal edge alone authorizes destruction.
    Every returning cleanup path must reinitialize the same place. -/
def replacesPlace (src : Rust.MIR.Function) (p : Place)
    (target : BasicBlockId) (unwind : UnwindAction) : Bool :=
  Id.run do
    let some (.ref .Mut _) := src.body.locals[p.localId]?.bind (src.types[·]?)
      | return false
    let .Deref :: fields := p.projection.toList | return false
    unless fields.all (· matches .Field .. | .Downcast ..) do return false
    unless restoresPlace src p target do return false
    match unwind with
    | .Continue => return false
    | .Unreachable | .Terminate _ => return true
    | .Cleanup handler => return restoresPlace src p handler

/-- Check the type of a stable owner using the literal value of each
    dynamic index. Use this substitution only for the type lookup. The
    emitted accesses still read the original index registers. -/
def stableOwnerType (src : Rust.MIR.Function) (p : Place) : Option TyId := do
  if !p.projection.any (· matches .Index _) then return ← ownerType src p
  let steps ← p.projection.mapM fun step => do
    if let .Index i := step then
      let k ← literalIndex src i
      return ProjectionElem.ConstantIndex k (k + 1) false
    return step
  ownerType src {p with projection := steps}

/-- A transparent owner's header contains the address of its allocation.
    Check the declared type along the entire path to the owner. -/
def isBoxHeader (src : Rust.MIR.Function) (p : Place) : Bool :=
  (p.projection.back? matches some (.Field 0 _)) &&
    ((stableOwnerType src {p with projection := p.projection.pop}).bind (src.types[·]?)
      matches some (.boxed _) | some (.borrowAllocated ..))

def readAt {α : Type} (src : Rust.MIR.Function) (visit : Visitor α)
    (key : Rattle.Typing.Key) (st : StatementKind)
    (tag : Place → List α → List α := fun _ => id) : Option (List α) := do
  if let .StorageLive _ := st then return []
  if let .StorageDead i := st then return ← visit ⟨i,#[]⟩ .deinit
  if let .SetDiscriminant p _ := st then
    return ← visit ((statePlace src p).getD p) .write
  if let .Assign dst (.RawPtr kind p) := st then
    -- A raw-to-raw transfer reads the pointer value itself. Forming
    -- an address through a reference only inspects its header.
    if kind == .FakeForPtrMetadata && p.projection == #[.Deref] then
      -- Metadata of a slice reference comes from the stored pair.
      -- The Rattle typing derivation must account for both projections.
      if let some (.ref _ t) := src.body.locals[p.localId]?.bind (src.types[·]?) then
        if src.types[t]? matches some (.slice _) then
          return (← visit ⟨p.localId,#[]⟩ .header) ++ (← visit dst .write)
    if kind != .FakeForPtrMetadata && p.projection == #[.Deref] then
      if src.body.locals[p.localId]?.bind (src.types[·]?) matches some (.raw ..) then
        return (← visit ⟨p.localId,#[]⟩ .copy) ++ (← visit dst .write)
    return (← mention visit p) ++ (← visit dst .write)
  -- A private pointer cast observed only as address bits need not
  -- read the pointee. Other copies still request the full read.
  if let .Assign ⟨i,#[]⟩ (.Cast .PtrToPtr (.Copy ⟨j,#[]⟩) t) := st then
    let source := match src.body.locals[j]?.bind (src.types[·]?) with
      | some (.raw _ e) | some (.ref _ e) => some e
      | _ => none
    if let some fromTy := source then
      if let some (.raw _ toTy) := src.types[t]? then
        let thin := fun e => (src.types[e]?).any fun ty => !(ty matches .slice _ | .dynamic ..)
        if src.body.locals[i]? == some t && thin fromTy && thin toTy && Import.addressBitsOnly src i then
          return (← visit ⟨j,#[]⟩ .header) ++ (← visit ⟨i,#[]⟩ .write)
  if let .Assign dst (.Discriminant p) := st then
    if let some tag := statePlace src p then
      return (← visit tag .copy) ++ (← visit dst .write)
    -- A discriminant observes the variant, even when the payload is
    -- neither Copy nor transferable to the destination.
    return tag p (← visit p .inspect) ++ (← visit dst .write)
  if let .Assign dst rv := st then
    if let .Cast .BoxDerefTransmute (.Copy p) _ := boxPointer src rv then
      if isBoxHeader src p then
        return (← visit p .inspect) ++ (← visit dst .write)
  if let .Assign dst (.CopyForDeref p) := st then
    if isBoxHeader src p then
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
    (managed : List LocalId) (tag : Place → List α → List α := fun _ => id)
    : Option (List (List α) × Visitor α) := do
  let mut live ← entryStorage original parent managed
  let mut events := #[]
  for st in b.statements, n in [:b.statements.size] do
    let mut step := []
    for action in Translation.Storage.actions live st.kind do
      if !onEdge then
        if let .PlaceMention p := action then guard (inStorage managed live p)
        let xs ← readAt src (liveVisit visit managed live) (offset + n + 1) action tag
        step := step ++ xs
      live ← (Translation.Storage.next live action).toOption
    if !onEdge then events := events.push step
  return (events.toList,liveVisit visit managed live)

-- One group per source statement, including empty groups. Routes,
-- call argument offsets and two-phase activation points all use these
-- same groups after resolving implicit releases and redundant markers.
def statementEvents {α : Type} (withContracts : Bool) (src : Rust.MIR.Function)
    (visit : Visitor α) (original : Body) (parent : Nat) (b : BasicBlock) (onEdge : Bool)
    (tag : Place → List α → List α := fun _ => id) : Option (List (List α) × Visitor α) := do
  let offset :=
    (src.body.basicBlocks.toList.take parent).foldl
      (fun n prev => n + prev.statements.size) 0
  let managed := Translation.Storage.managed original
  if managed.isEmpty then do
    let before ←
      (if onEdge then [] else b.statements.toList).zipIdx (offset + 1)
      |>.mapM
          fun (s,k) => do
            readAt src visit k s.kind tag
    pure (before,visit)
  else do
    -- The legacy per-register trace assumes a single dispatch per block.
    guard withContracts
    beforeTerm original src visit parent offset onEdge b managed tag

/-- Erased marker fields have unit representation. Detect a result
    reconstructed by the emitter only after restoring that representation.
    A standalone unit has no return-place store. The route checker must
    separately verify absence of every hidden component. -/
def elidedMarkerResult (src : Rust.MIR.Function) : Option TyId := do
  -- List membership keeps ordinary return projections reducible by
  -- reflexivity, including blocks with a symbolic constant payload.
  guard (src.types.toList.contains .borrowMarker && !elidedResult src)
  let values := src.types.map fun t => if t == .borrowMarker then .unit else t
  guard (elidedResult {src with types := values})
  src.body.locals[0]?

/-- Follow a place through whole local definitions in a single block.
    A tuple projection selects its actual constructor operand. Indirect
    writes, unaccounted moves and opaque statements end the search. -/
def constructorIndex (src : Rust.MIR.Function) : List Statement → Place → Option Nat
  | [],_ => none
  | st :: rest,p => do
    match st.kind with
    | .Nop => constructorIndex src rest p
    | .StorageLive i | .StorageDead i =>
      guard (i != p.localId)
      constructorIndex src rest p
    | .Assign ⟨i,#[]⟩ rhs =>
      if i != p.localId then
        let keeps : Operand → Bool := fun op => match op with
          | Operand.Move q => q.localId != p.localId
          | _ => true
        let stable : Bool := match rhs with
          | .Use op _ => keeps op
          | .Aggregate _ args => args.all keeps
          | _ => false
        guard stable
        constructorIndex src rest p
      else
        let t ← src.body.locals[i]?
        let k ← src.types[t]?
        match rhs with
        | .Aggregate (.Adt _ variant _ _ none) args =>
          guard p.projection.isEmpty
          let .aggregate kind _ := k | none
          guard (kind matches .result | .option | .adt ..)
          let fields ← (layout kind).variants[variant]?
          guard (fields.length == args.size)
          return variant
        | .Aggregate .Tuple args =>
          let .aggregate (.tuple n) types := k | none
          let .Field j ty :: tail := p.projection.toList | none
          let op ← args[j]?
          guard (args.size == n && types.length == n && types[j]? == some ty &&
            callOperandType src op == some ty)
          let q ← match op with
            | .Copy q | .Move q => some q
            | _ => none
          constructorIndex src rest {q with projection := q.projection ++ tail.toArray}
        | .Use op _ =>
          guard (callOperandType src op == some t)
          let q ← match op with
            | .Copy q | .Move q => some q
            | _ => none
          constructorIndex src rest {q with projection := q.projection ++ p.projection}
        | _ => none
    | _ => none

/-- A direct discriminator read can determine the successor without
    assuming any incoming flag or relying on a result contract. -/
def switchIndex (src : Rust.MIR.Function) (b : BasicBlock) (test : Operand) : Option Nat := do
  let x ← match test with
    | .Copy ⟨x,#[]⟩ | .Move ⟨x,#[]⟩ => some x
    | _ => none
  let st :: rest := b.statements.toList.reverse | none
  let .Assign ⟨i,#[]⟩ (.Discriminant p) := st.kind | none
  guard (x == i)
  let .int k ← src.types[← src.body.locals[i]?]? | none
  let tag ← constructorIndex src rest p
  guard (tag < 2 ^ Rattle.Language.width (tagType k))
  return tag

def projectBlock {α : Type} (withContracts : Bool) (src : Rust.MIR.Function)
    (visit : Visitor α) (bb : BasicBlockId) (original : Body := src.body)
    (reported : BasicBlockId → Bool := fun _ => false)
    (tag : Place → List α → List α := fun _ => id) : Option (List α × List BasicBlockId) := do
  let (parent,branch) ← sourceBlock src bb reported
  let b ← src.body.basicBlocks[parent]?
  guard (parent != 0 || !b.cleanup)
  let (before,visit) ←
    statementEvents withContracts src visit original parent b branch.isSome tag
  let (last, targets) ←
    match b.terminator.kind with
    | .Return => do
        guard (!b.cleanup)
        let result ← src.types[← src.body.locals[0]?]?
        let take ← if result matches .unit then pure [] else visit ⟨0,#[]⟩ .move
        let init ← if elidedResult src || (elidedMarkerResult src).isSome then
          visit ⟨0,#[]⟩ .write
        else pure []
        pure (init ++ take, [])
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
    | .Drop p next unwind replace none => do
        let inPlace := savedChild src p || (replace && replacesPlace src p next unwind)
        let action := if withContracts && inPlace then Access.destroy else .move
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
        if let some tag := switchIndex src b test then
          let next := (arms.cases.findSome? fun (.Case n target) =>
            if n == tag then some target else none).getD arms.otherwise
          pure (reads,[next])
        else pure (reads, cases ++ [arms.otherwise])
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

/-- Reservations and ordinary exclusive borrows mention the same
    places. Before activation planning, use this view only to collect
    place occurrences. It never changes the actual access events. -/
def beforeActivation (f : Rust.MIR.Function) : Rust.MIR.Function :=
  let blocks := f.body.basicBlocks.map fun b =>
    let statements := b.statements.map fun st =>
      match st.kind with
      | .Assign d (.Ref r (.Mut .TwoPhaseBorrow) p) =>
        {st with kind := .Assign d (.Ref r (.Mut .Default) p)}
      | _ => st
    {b with statements}
  {f with body := {f.body with basicBlocks := blocks}}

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
