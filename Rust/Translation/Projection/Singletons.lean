-- Local: Materialize optimized-away definitions of singleton local values.
module

public import Rust.Translation.Projection.LinkOpen

@[expose] public section
namespace Rust.Translation.Import
open Miri.MIR Projection

/-- A local may have a use and no definition after zero-sized stores
    disappear. Check the whole body, including partial definitions,
    storage boundaries and outputs from non-statement operations. -/
def elidedLocal (m : Rust.MIR.Function) (i : LocalId) : Bool := Id.run do
  let mut used := false
  for b in m.body.basicBlocks.toList do
    for st in b.statements.toList do
      match st.kind with
      | .StorageLive j | .StorageDead j => if j == i then return false
      | .Assign p _ | .SetDiscriminant p _ => if p.localId == i then return false
      | _ => pure ()
      if !used && (statementSite st.kind).uses.any (PlaceUse.mentions i) then used := true
    let term := b.terminator.kind
    match term with
    | .Call _ _ p .. | .Yield _ _ p _ => if p.localId == i then return false
    | .InlineAsm .. => return false
    | _ => pure ()
    if !used && (terminatorSite term).uses.any (PlaceUse.mentions i) then used := true
  return used

def dropLocal : BasicBlock → Option LocalId
  | ⟨_,⟨_,.Drop ⟨i,#[]⟩ _ _ false none⟩,_⟩ => some i
  | _ => none

def avoidsLocal (i : LocalId) (term : TerminatorKind) : Bool :=
  match term with
  | .Call _ _ p .. | .Yield _ _ p _ => if p.localId == i then false else unused
  | .InlineAsm .. => false
  | _ => unused
where
  unused : Bool :=
    let site := terminatorSite term
    !(site.uses ++ site.diagnosticUses).any (PlaceUse.mentions i)

/-- A zero-sized literal can be a value that the caller cannot
    construct. A union with only empty, fieldless alternatives has
    no payload bytes. This does not make the union uninhabited. -/
def argumentOnly (m : Rust.MIR.Function) (t : TyId) : Bool :=
  match m.types[t]? with
  | some (.borrowUnion fields) =>
    !fields.isEmpty && fields.all fun e =>
      match m.types[e]? with
      | some (.aggregate k []) => variantFields k [] == some []
      | _ => false
  | _ => emptyType m (m.types.size + 1) t

/-- Check the entire original body, including diagnostics, index
    operands, output places, and storage boundaries. -/
def unusedArgument (m : Rust.MIR.Function) (i : LocalId) : Bool :=
  m.body.basicBlocks.toList.all fun b =>
    avoidsLocal i b.terminator.kind &&
    b.statements.all fun st => !(statementSite st.kind).uses.any (PlaceUse.mentions i)

def elidedArgument (m : Rust.MIR.Function) (t : TyId) : Option LocalId :=
  if argumentOnly m t then
    (List.range' 1 m.body.argumentCount).find? fun i =>
      m.body.locals[i]? == some t && unusedArgument m i
  else none

theorem elidedArgument_source {m t i} (selected : elidedArgument m t = some i) :
    argumentOnly m t = true ∧ 0 < i ∧ i ≤ m.body.argumentCount ∧
    m.body.locals[i]? = some t ∧ unusedArgument m i = true := by
  unfold elidedArgument at selected
  split at selected
  · rename_i eligible
    have mem := List.mem_range'.mp (List.mem_of_find?_eq_some selected)
    have hit := List.find?_some selected
    have use := Bool.and_eq_true_iff.mp hit
    obtain ⟨j,lt,rfl⟩ := mem
    refine ⟨eligible,?_,?_,eq_of_beq use.1,use.2⟩
    · simp [Nat.add_comm]
    · rw [Nat.one_mul,Nat.add_comm]
      exact lt
  · contradiction

/-- Restore an erased argument in both projections. Use only a
    zero-sized literal with a matching unused parameter. The copy
    contributes a real read and must pass the ordinary checks. -/
def restoreArguments (m : Rust.MIR.Function) : Rust.MIR.Function := Id.run do
  unless m.body.phase == .Runtime .Optimized && m.body.argumentCount != 0 do return m
  unless ((m.body.locals.toList.drop 1).take m.body.argumentCount).any (argumentOnly m) do return m
  let restore := fun (op : Operand) => Id.run do
    let .Constant ⟨_,_,.Val .ZeroSized t⟩ := op | return op
    let some i := elidedArgument m t | return op
    return Operand.Copy ⟨i,#[]⟩
  let blocks := m.body.basicBlocks.map fun b =>
    let statements := b.statements.map fun st =>
      match st.kind with
      | .Assign dst (.Aggregate k args) =>
        {st with kind := .Assign dst (.Aggregate k (args.map restore))}
      | .Assign dst (.Use op mode) => {st with kind := .Assign dst (.Use (restore op) mode)}
      | .Assign dst (.Repeat op n) => {st with kind := .Assign dst (.Repeat (restore op) n)}
      | _ => st
    let term := b.terminator
    let terminator := match term.kind with
      | .Call fn args dst target unwind src span =>
        let ops := args.map fun a => {a with operand := restore a.operand}
        {term with kind := .Call fn ops dst target unwind src span}
      | _ => term
    {b with statements,terminator}
  return {m with body := {m.body with basicBlocks := blocks}}

/-- When the only observable uses of a local are whole, consuming
    drops, there is no value to carry between those uses. In a loop
    each visit needs a fresh definition before its drop. -/
def onlyDropped (m : Rust.MIR.Function) (i : LocalId) : Bool :=
  m.body.basicBlocks.toList.all fun b =>
    !b.statements.any (fun st => (statementSite st.kind).uses.any (PlaceUse.mentions i)) &&
      (dropLocal b == some i || avoidsLocal i b.terminator.kind)

def singletonDefinition (atSite : SourceInfo) (i : LocalId) (t : TyId) : Statement :=
  let c := Operand.Constant ⟨atSite.span,none,.Val .ZeroSized t⟩
  ⟨atSite,.Assign ⟨i,#[]⟩ (.Use c .No)⟩

/-- Inserted definitions never consume an old value. Look up the
    preexisting evidence first so the empty move table also reduces
    for symbolic block and event numbers. -/
def shiftedMove (moved : Nat → Bool) (count n : Nat) : Bool :=
  moved (n - count) && decide (n ≥ count)

theorem shiftedMove_eq (moved : Nat → Bool) (count n : Nat) :
    shiftedMove moved count n = (decide (n ≥ count) && moved (n - count)) :=
  Bool.and_comm _ _

/-- Whole-value drops consume their input on both normal and unwind
    paths. For an otherwise observed singleton, find the successors
    from which the same local is used again. The inserted write must
    still pass the ordinary initialization and permission checks. -/
def afterDrop (m : MIR.Function) (i : LocalId) : List BasicBlockId := Id.run do
  let blocks := m.body.basicBlocks.toList.zipIdx
  let sites := blocks.flatMap fun (b,_) =>
    if dropLocal b == some i then BoxBorrow.successors b.terminator.kind else []
  if sites.isEmpty then return []
  let mut live := blocks.filterMap fun (b,j) =>
    if b.statements.any (fun st => (statementSite st.kind).uses.any (PlaceUse.mentions i)) ||
      !avoidsLocal i b.terminator.kind then some j else none
  for _ in [:blocks.length] do
    let prev := live
    for (b,j) in blocks do
      if !live.contains j && (BoxBorrow.successors b.terminator.kind).any live.contains then
        live := j :: live
    if prev.length == live.length then break
  return sites.eraseDups.filter (fun j => j != 0 && live.contains j)

/-- Optimized MIR can elide a zero-sized replacement even though
    the destructor still runs. Restore only the unique value through
    an exclusive reference. The reference may be defined directly,
    but no other observation or store may use its erased destination.
    Check every returning continuation and reject shared successors. -/
def elidedReplacement (m : MIR.Function) (j : BasicBlockId) (b : BasicBlock) :
    Option (List BasicBlockId × Place × TyId) := do
  let .Drop p normal unwind true none := b.terminator.kind | none
  let .Deref :: fields := p.projection.toList | none
  guard (fields.all (· matches .Field .. | .Downcast ..))
  let .ref .Mut _ ← m.types[← m.body.locals[p.localId]?]? | none
  let t ← ownerType m p
  guard (singleton m (m.types.size + 1) t)
  let next ← match unwind with
    | .Continue => none
    | .Unreachable | .Terminate _ => some [normal]
    | .Cleanup k => some [normal,k]
  guard (next.all fun k => k != j && BoxBorrow.solePredecessor m k == some j)
  let touches := PlaceUse.mentions p.localId
  for bb in m.body.basicBlocks, k in [:m.body.basicBlocks.size] do
    for st in bb.statements do
      if let .Assign ⟨i,#[]⟩ rv := st.kind then
        if i == p.localId && !(rvalueUses rv).any touches then continue
      let site := statementSite st.kind
      guard (!(site.uses ++ site.diagnosticUses).any touches)
    if k == j then continue
    let site := terminatorSite bb.terminator.kind
    guard (!(site.uses ++ site.diagnosticUses).any touches)
    match bb.terminator.kind with
    | .Call _ _ dst .. => guard (dst.projection.isEmpty || !touches (.write dst))
    | .InlineAsm .. | .Yield .. => none
    | _ => pure ()
  return (next.eraseDups,p,t)

/-- Add the same singleton definitions to both projections. A value
    that can be observed before its drop still needs a single entry
    definition. A drop-only local is defined in the consuming block.
    Each prefix contributes one write per definition to the event
    stream, and one statement per definition to the global loan keys. -/
def materializeLocals (m : Rust.MIR.Function) (info : BorrowInfo) :
    Rust.MIR.Function × BorrowInfo := Id.run do
  let b := m.body
  unless b.phase == .Runtime .Optimized do return (m,info)
  let some entry := b.basicBlocks[0]? | return (m,info)
  -- An empty marker has unit representation at emission. Require an
  -- independent path for each inactive component in the source route.
  -- Neither abstract parameters nor real references are erased here.
  let markerLayout := if m.types.toList.contains .borrowMarker then
      some {m with types := m.types.map fun ty => if ty == .borrowMarker then .unit else ty}
    else none
  let unique := fun t => singleton m (m.types.size + 1) t || markerLayout.any fun layout =>
    singleton layout (m.types.size + 1) t && (markerFields m info.indices t).isSome
  let mut defs := #[]
  let mut drops := []
  let mut renewed := []
  for (t,i) in b.locals.toList.zipIdx do
    if i > b.argumentCount && unique t && elidedLocal m i then
      if onlyDropped m i then drops := (i,t) :: drops
      else
        defs := defs.push (singletonDefinition entry.terminator.sourceInfo i t)
        if singleton m (m.types.size + 1) t then
          for next in afterDrop m i do renewed := (next,i,t) :: renewed
  let mut replaced := []
  for block in b.basicBlocks, j in [:b.basicBlocks.size] do
    let some (next,p,t) := elidedReplacement m j block | continue
    for k in next do replaced := (k,p,t) :: replaced
  if defs.isEmpty && drops.isEmpty && replaced.isEmpty then return (m,info)
  if !defs.isEmpty && b.basicBlocks.toList.any (fun bb => (BoxBorrow.successors bb.terminator.kind).contains 0) then
    defs := #[]
    renewed := []
  let mut blocks := b.basicBlocks
  let mut key := 1
  let mut added : List (BasicBlockId × Nat × Nat) := []
  for (block,j) in b.basicBlocks.toList.zipIdx do
    let mut before := if j == 0 then defs else #[]
    for (next,i,t) in renewed do
      if next == j then before := before.push (singletonDefinition block.terminator.sourceInfo i t)
    if let some i := dropLocal block then
      if let some t := drops.lookup i then
        before := before.push (singletonDefinition block.terminator.sourceInfo i t)
    if let some (p,t) := replaced.lookup j then
      let atSite := block.terminator.sourceInfo
      let c := Operand.Constant ⟨atSite.span,none,.Val .ZeroSized t⟩
      before := #[⟨atSite,.Assign p (.Use c .No)⟩] ++ before
    unless before.isEmpty do
      added := (j,key,before.size) :: added
      blocks := blocks.set! j {block with statements := before ++ block.statements}
    key := key + block.statements.size
  if added.isEmpty then return (m,info)
  let shift := fun n => added.foldl (fun k (_,first,count) =>
    if first ≤ n then k + count else k) n
  return ({m with body := {b with basicBlocks := blocks}},{info with
    regions := {info.regions with
      lasting := info.regions.lasting.map shift
      enclosure := {info.regions.enclosure with
        guards := info.regions.enclosure.guards.map shift
        delegates := info.regions.enclosure.delegates.map fun (k,b) => (shift k,shift b)}}
    reborrows := info.reborrows.map shift
    activations := info.activations.map fun (n,k) => (shift n,k)
    moved := fun bb n =>
      let count := ((added.lookup bb).map Prod.snd).getD 0
      shiftedMove (info.moved bb) count n})

end Rust.Translation.Import
