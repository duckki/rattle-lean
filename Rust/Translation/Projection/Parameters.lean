-- Local: Outcome-specific external operations for open borrow projections.
module

public import Rust.Translation.Projection.Contracts

@[expose] public section
namespace Rust.Translation.Parameters
open Miri.MIR Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow

/-- A port names an actual component, including its full family of suffixes
    when present. Variant guards refer to the enclosing register. -/
structure Port where
  slot : Slot
  mutable : Bool
  variants : List Path
  family : Option Family.Key
  region : Option Nat
deriving DecidableEq

inductive Exit where
  | normal
  | unwind
  | terminal
deriving BEq

/-- Scoped to one instantiated body. The block identifies one operation,
    even when normal and unwind actions live on different rows. Operands
    retain constants and index expressions in addition to evaluated inputs. -/
structure Signature where
  block : BasicBlockId
  terminator : TerminatorKind
  callee : Option TyId
  operands : List (Operand × TyId)
  destination : TyId
  target : Option BasicBlockId
  unwind : UnwindAction
  tail : Bool
  inputs : List Input
  reads : List Port
  cells : List Port
  results : List Port
  address : List Input
  start : Nat
  indirectReads : Nat

structure Action where
  signature : Signature
  exit : Exit
  offset : Nat

def Action.outputs (a : Action) : List Port :=
  if a.exit == .normal then a.signature.results else []

/-- The caller supplies the origin domain. A family is one dependent value
    indexed by suffix, never a scalar constant. Guarded components may be
    absent on the selected variant. -/
abbrev Origin (Scalar : Type) (p : Port) :=
  match p.family with
  | none => Scalar
  | some _ => Path → Scalar

abbrev Value (Scalar : Type) (p : Port) :=
  if p.variants.isEmpty then Origin Scalar p else Option (Origin Scalar p)

/-- Interpret a single effect parameter on the pre-call state. Bounds,
    aliases, variant consistency and external memory effects belong to
    the caller's relation. A writeback may preserve the old cell. -/
structure Effects (State Scalar : Type) (a : Action) where
  admissible : State → Prop
  result : State → (p : Port) → p ∈ a.outputs → Value Scalar p
  update : State → (p : Port) → p ∈ a.signature.cells → Option (Value Scalar p)
  external : State → State → Prop

structure Row where
  events : List Event
  successors : List Nat
  routes : List (Nat × Route)
  action : Option Action

structure Graph where
  regions : Regions
  parameters : Array Signature
  rows : Array (Option Row)

/-- An interpretation of an origin port in a client state. Clients provide
    the frame rule for external memory, bounds and aliases through external
    and admissible. The relation below enforces the actual port assignments. -/
abbrev Observe (State Scalar : Type) := State → (p : Port) → Value Scalar p

def Effects.relates {State Scalar : Type} {a : Action}
    (e : Effects State Scalar a) (read : Observe State Scalar) (before after : State)
    : Prop :=
  e.admissible before
  ∧ e.external before after
  ∧ (∀ p (h : p ∈ a.outputs), read after p = e.result before p h)
  ∧ (∀ p (h : p ∈ a.signature.cells),
      p ∉ a.outputs → read after p = (e.update before p h).getD (read before p))

/-- Bind effects at the actual row offsets. An absent interpretation
    fails the entire binding. All rows without calls are retained. -/
structure BoundAction (State : Type) where
  action : Action
  relation : State → State → Prop

structure BoundRow (State : Type) where
  events : List Event
  successors : List Nat
  routes : List (Nat × Route)
  effect : Option (BoundAction State)

def Graph.bind {State Scalar : Type} (g : Graph) (read : Observe State Scalar)
    (supply : (a : Action) → Option (Effects State Scalar a))
    : Option (Array (Option (BoundRow State))) :=
  g.rows.mapM
    fun row => do
      let some r := row | return none
      let effect ←
        match r.action with
        | none => pure none
        | some a => do
            let e ← supply a
            pure (some (BoundAction.mk a (e.relates read)))
      return some ⟨r.events,r.successors,r.routes,effect⟩

/-- A symbolic environment supplies the interpretation at evaluation time.
    The same environment must govern both sides of a transition. -/
abbrev Environment (State Scalar : Type) :=
  (a : Action) → Effects State Scalar a

def Graph.symbolic {State Scalar : Type} (g : Graph) (read : Observe State Scalar)
    : Option (Array (Option (BoundRow (Environment State Scalar × State)))) :=
  g.bind (fun s => read s.2)
    fun a =>
      some
        {
          admissible := fun s => (s.1 a).admissible s.2
          external := fun s t => s.1 = t.1 ∧ (s.1 a).external s.2 t.2
          result := fun s => (s.1 a).result s.2
          update := fun s => (s.1 a).update s.2
        }

def port (f : Rust.MIR.Function) (info : BorrowInfo) (s : Slot) : Option Port := do
  let c ← (← registerShape f s.1 info.indices).find? (·.path == s.2)
  return ⟨s,c.mutable,c.variants,c.family,info.regions.region s⟩

def signature (original : Rust.MIR.Function) (info : BorrowInfo) (p : PendingCall)
    : Option Signature := do
  let (f,activations) ← phasePlan original.calls info p.block
  let b ← f.body.basicBlocks[p.block]?
  let visit := visitWithMetadata f info.indices info.wideTail
  let (groups,_) ← Projection.statementEvents true f visit original.body p.block b false
  let (callee,ops,dst,target,unwind,indirectReads) ←
    match b.terminator.kind with
    | .Call fn args dst target unwind .. => do
        let ty ← Projection.callOperandType f fn
        guard (!p.assembly && p.directType.all (· == ty))
        let reads ←
          if p.directType.isSome then pure [] else Projection.readOperand visit fn
        pure (some ty,args.toList.map (·.operand),dst,target,unwind,reads.length)
    | .InlineAsm asm => do
        guard p.assembly
        let (ops,dst,target) ← Projection.assemblyOperands asm
        pure (none,ops,dst,some target,asm.unwind,0)
    | _ => none
  let operands ← ops.mapM fun op => do pure (op,← Projection.callOperandType f op)
  let destination ← Projection.callOperandType f (.Copy dst)
  let start := productOffset (← productSites original info p.block) (groups.map List.length).sum +
    activations.length + indirectReads
  let shape := p.shape
  guard (shape.inputs.length == shape.arguments.length)
  let mut reads := []
  let mut cells := []
  for input in shape.inputs, paths in shape.arguments do
    for path in paths do
      let field ← port f info (extendSlot input.slot path)
      reads := field :: reads
      if path.contains .behind then cells := field :: cells
  let results ← shape.results.mapM fun q => port f info (extendSlot shape.destination q)
  let tail :=
    original.body.basicBlocks[p.block]?.any (·.terminator.kind matches .TailCall ..)
  guard (target.isSome || results.isEmpty)
  return ⟨
    p.block,
    b.terminator.kind,
    callee,
    operands,
    destination,
    target,
    unwind,
    tail,
    shape.inputs,
    reads.reverse,
    cells.reverse.eraseDups,
    results,
    shape.address,
    start,
    indirectReads
  ⟩

/-- Build the open control-flow graph in two passes. Only missing contracts
    become parameters. A failed local route or supplied effect fails the graph.
    Continue needs its own exit row so the parameter can change memory when
    unwinding without writing the normal destination. -/
def project (f : Rust.MIR.Function) (info : BorrowInfo) : Option Graph := do
  let (original,families) ← routeInput f info.indices info.callReborrows
  let src := original.calls
  let n := src.body.basicBlocks.size
  let mut table : Array (Option Signature) := Array.replicate n none
  let mut localRows : Array (List (Nat × Route)) := Array.replicate (3 * n) []
  let mut parameters := #[]
  for row in [:3 * n] do
    if (Projection.sourceBlock src row (info.splitUnwind src)).isNone then continue
    let plan ← blockRoutePlan original info row
    guard (plan.routes.all fun (_,r) => familyRoute families r)
    localRows := localRows.set! row plan.routes
    if let some p := plan.pending then
      guard (table[p.block]?.join.isNone)
      let s ← signature original info p
      table := table.set! p.block (some s)
      parameters := parameters.push s
  let extra :=
    fun b =>
      table[b]?.join.any
        fun s =>
          s.target.isSome && (s.unwind matches .Continue)
  let split := fun b => info.splitUnwind src b || extra b
  let mut rows : Array (Option Row) := Array.replicate (3 * n) none
  for row in [:3 * n] do
    let some (parent,branch) := Projection.sourceBlock src row split | continue
    let (events,next) ← sourceEventsWithSplit (fun _ => split) f info row
    let mut action := none
    if let some s := table[parent]?.join then
      if let some normal := branch then
        action := some ⟨s,if normal then .normal else .unwind,s.indirectReads⟩
      else if s.target.isNone then
        action := some ⟨s,.terminal,s.start⟩
      else if !(s.unwind matches .Continue | .Cleanup _) then
        action := some ⟨s,.normal,s.start⟩
    if let some a := action then
      guard (a.offset + a.signature.inputs.length ≤ events.length)
      if a.exit == .normal then guard (a.signature.target.toList == next)
      if a.exit == .unwind then
        match a.signature.unwind with
        | .Cleanup handler => guard (next == [handler])
        | .Continue => guard next.isEmpty
        | _ => none
    rows := rows.set! row (some ⟨events,next,← localRows[row]?,action⟩)
  for row in rows do
    if let some r := row then guard (r.successors.all fun i => rows[i]?.join.isSome)
  return ⟨info.regions,parameters,rows⟩

end Rust.Translation.Parameters
