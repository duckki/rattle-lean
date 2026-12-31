-- Local: Emit a Rattle caller and its instantiated imports without any imported code.
module

public import Rust.Translation.Projection.Unions
public import Rust.Translation.Projection.Constants
public import Rust.Translation.Projection.OwnerDrops
public import Rust.Translation.Projection.Contracts

@[expose] public section
namespace Rust.Translation.Import
open Rust.TypedBody

/-- Each occurrence records a symbol from the compiler type table, a
    distinct normal or reporting entry, and types in the caller's frame. -/
structure Declaration where
  slot : Nat
  name : String
  definition : Nat
  entry : Nat
  reporting : Bool
  /-- A site-bound assembly provider implements the entire original
      terminator. Its type slot is local to the emitted caller. -/
  assembly : Option Nat
  /-- Block, owner type and hidden component of a site-bound finalizer. -/
  allocator : Option (Nat × Nat × Nat) := none
  parameters : List Rattle.Language.Ty
  result : Rattle.Language.Ty
  pointee : Option (Nat × Rattle.Language.Ty) := none
  /-- A unique owner can provide storage for its uninitialized payload.
      Record the source type, the Rattle cell type and the field path. -/
  writable : Option (Nat × Rattle.Language.Ty × List Nat) := none
  /-- Variant and field path, source pointee slot and Rattle cell type
      and requested access for each reference below the result root. -/
  views : List (List (Nat × Nat) × Nat × Rattle.Language.Ty × Bool) := []
  /-- Candidate cell for an explicit exclusive publication contract.
      The pointer type alone cannot supply the permission. -/
  exclusiveResult : Option (Nat × Rattle.Language.Ty) := none
  /-- The successful result is a raw address converted to an owner.
      The caller requires an explicit raw storage provider. -/
  rawAllocation : Bool := false
deriving Repr

/-- The provider of a constant must implement this exact storage access
    and preserve allocation identity across accesses to the same slot. -/
structure Constant where
  entry : Nat
  slot : Nat
  storage : Storage
  literal : Miri.MIR.MirConst
  result : Rattle.Language.Ty
  /-- Source type slot and the same cell type in the caller's term table. -/
  pointee : Option (Nat × Rattle.Language.Ty) := none
  /-- A mutable allocation at its base can require a full share of a
      typed cell in the protected resources. -/
  exclusive : Option (Nat × Rattle.Language.Ty) := none

/-- Retain only known thin shared results. The provider must establish
    an explicit read share when the caller relies on this declaration. -/
def sharedPointee (m : MIR.Function) (types : Array (Option Nat))
    (lower : Rattle.Typed.Lowering) (result : Rattle.Language.Ty) (t : Nat)
    : Option (Nat × Rattle.Language.Ty) := do
  guard (result = .non_null)
  let .ref .Not cell ← m.types[t]? | none
  let some ty ← types[cell]? | none
  return (cell,lower.mir_ty ty)

/-- The pointer names a slot in this item's storage table. Its
    allocation entry retains the compiler identity, which may differ
    from the slot. Reject abstract entries and interior pointers. -/
def Constant.mutableBase (storage : Storage) (use : Emit.ConstantUse) : Option Nat := do
  let .Val (.Scalar (.Ptr (.Allocation slot 0 false false))) t := use.literal | none
  let .allocation _ := storage | none
  guard (slot = use.slot)
  return t

def Constant.ofUse (item : OpenItem) (m : MIR.Function) (types : Array (Option Nat))
    (lower : Rattle.Typed.Lowering) (use : Emit.ConstantUse)
    : Except String Constant := do
  let some storage := item.storage[use.slot]? | throw "missing constant storage"
  match storage, use.literal with
  | .allocation _, _ | _, .Val (.Indirect _ 0) _ => pure ()
  | _, _ => throw "an abstract constant has no physical allocation"
  let result := lower.mir_ty use.result
  let pointee : Option (Nat × Rattle.Language.Ty) := do
    let .Val _ t := use.literal
    sharedPointee m types lower result t
  let exclusive : Option (Nat × Rattle.Language.Ty) := do
    guard (result = .raw_pointer)
    let t ← mutableBase storage use
    let .raw .Mut cell ← m.types[t]? | none
    let some ty ← types[cell]? | none
    guard ((← shape m m.types.size cell).isEmpty)
    return (cell,lower.mir_ty ty)
  return ⟨use.entry,use.slot,storage,use.literal,result,pointee,exclusive⟩

/-- A type parameter can require a witness for the two drop entry points.
    The implementation declaration contains only the dispatch table. Both
    functions are external, with Self as their single type argument. -/
structure DropImport where
  self : Nat
  witness : Nat
  trait : Nat
  table : Nat
  normal : Nat
  reporting : Nat
deriving DecidableEq, Repr

def DropImport.impl (d : DropImport) : Rattle.Language.Impl :=
  ⟨d.trait,⟨1,[]⟩,[0],[],[(d.normal,[0]),(d.reporting,[0])]⟩

/-- Only the caller is defined in this image. The projection keeps compiler
    identities so call and unwind summaries are looked up at the source site.
    Use the emitted target, since the open crate cannot be linked on its own. -/
structure Caller where
  root : LinkedRoot
  image : Rattle.MIR
  target : Rattle.Language.Function
  imports : List Declaration
  constants : List Constant
  tables : List Emit.TableUse := []
  drops : List DropImport := []
  representations : List (Nat × Nat) := []
  threads : List (Emit.ThreadUse × Rattle.Language.Ty) := []
  releases : List (Emit.ReleaseUse × Rattle.Language.Ty) := []
  emptyReferents : List (Nat × Nat × Rattle.Language.Ty) := []
  /-- Requested nullary results, indexed by the normal provider entry.
      Merely projecting a caller makes no result-value assumption. -/
  nullary : List (Nat × Nat) := []
  /-- Pure result observations requested by the caller proof. The trail
      selects a field inside the result, independently of its referent. -/
  scalarResults : List (Nat × List (Nat × Nat) × Rattle.Language.Value) := []
  /-- Direct providers returning an argument unchanged, by input position. -/
  resultAliases : List (Nat × Nat) := []
  /-- Provider, block, argument and variant required on normal return. -/
  guards : List (Nat × Nat × Nat × Nat) := []
  /-- Provider entries and inspected constructor paths in their returned
      referents. Each site records its entire constructor count. -/
  resultTags : List (Nat × List (List (Nat × Nat) × Nat)) := []
  /-- A conditional result view lists the argument position and the
      exact tag required at each projected component of that argument. -/
  argumentTags : List (Nat × Nat × List (List (Nat × Nat) × Nat)) := []
  /-- Selected constructors for each
      immutable constant whose provider must protect the given fields. -/
  constantTags : List (Nat × List (List (Nat × Nat) × Nat)) := []
  /-- Shared targets of pointer fields reached from a result. The
      provider must protect each target at the specified trail. A
      recursive edge requires the same invariant at every successor. -/
  resultReads : List (Nat × List (Nat × Nat) × Rattle.Language.Ty × Bool) := []

/-- Require an initialized referent only for a reference parameter
    declared to point at a type with no inhabited variants. The Rattle
    checker separately verifies emptiness in the lowered environment. -/
def emptyInputs (mir : MIR.Function) (types : Array (Option Nat))
    (lower : Rattle.Typed.Lowering)
    : List (Nat × Nat × Rattle.Language.Ty) :=
  -- Do not exclude entry for a body with a possible normal return.
  if mir.body.basicBlocks.any
        (·.terminator.kind matches .Return | .TailCall .. | .Yield ..)
      || !mir.body.basicBlocks.any (·.terminator.kind matches .Unreachable) then
    []
  else
    (List.range mir.body.argumentCount).filterMap
      fun i => do
        let slot ← mir.body.locals[MIR.sourceLocal mir.body.argumentCount i]?
        let .ref _ t ← mir.types[slot]? | none
        guard (emptyType mir (mir.types.size + 1) t)
        let some idx ← types[t]? | none
        return (i,t,lower.mir_ty idx)

/-- A copyable representation can carry a linear capability. It must
    be transferred at a final use just like an ordinary non-Copy value.
    A reference does not copy the referent's components. -/
def linearValue (m : Rust.MIR.Function) (t : Nat) : Bool :=
  (shape m m.types.size t).any
    fun cs =>
      cs.any fun c => c.mutable && !c.path.contains .behind

/-- Check the selected field's type. The independent all-successor
    final-use and address-exposure checks cover the entire binding. -/
def finalValue (item : OpenItem) (m : Rust.MIR.Function) (slot : Borrow.Flow.Slot)
    (p : Miri.MIR.Place)
    : Bool :=
  -- Overlapping fields (including unions) can name the entire slot.
  let ty :=
    if slot.2.isEmpty then
      m.body.locals[MIR.sourceLocal m.body.argumentCount slot.1]?
    else
      Projection.callOperandType m (.Copy p)
  ty.any
    fun (t : Nat) =>
      match (m.types[t]? : Option Rust.MIR.Ty) with
      | some (.ref .Mut _) | some (.boxed _) | some (.borrowAllocated ..) => true
      | some (.raw .Mut _) => linearValue m t
      | some (.aggregate ..)
      | some (.array ..)
      | some (.arrayParam ..)
      | some (.maybeUninit _)
      | some (.manuallyDrop _)
      | some (.borrowUnion _) =>
          !(item.types[t]?.bind (·.copyable?)).getD false || linearValue m t
      | _ => false

open Miri.MIR in
/-- Passing a mutable binding more than once requires a new loan. The
    projected caller creates a real temporary, borrows the pointee, and
    moves the temporary into the call. The origin and place checks must
    justify its lifetime across every successor of the call. -/
def receiverLoans (m : Rust.MIR.Function) : List (BasicBlockId × Nat) :=
  Id.run do
    unless hasMutableLocal m do
      return []
    let mut sites := []
    for (b,bb) in m.body.basicBlocks.toList.zipIdx do
      if (m.swapCell b).isSome then continue
      let .Call _ args _ .. := b.terminator.kind | continue
      for a in args, k in [:args.size] do
        let .Copy ⟨i,#[]⟩ := a.operand | continue
        let some t := m.body.locals[i]? | continue
        unless m.types[t]? matches some (.ref .Mut _) do
          continue
        if (Projection.finalUse m bb i none).isNone then sites := (bb,k) :: sites
    return sites.reverse

/-- Restore a reborrow when an aggregate captures a mutable
    reference that its parent will use again. Each new reference has
    its own statement key and is moved directly into the aggregate.
    Existing evidence refers to the unexpanded statement sequence. -/
def captureLoans (m : Rust.MIR.Function) (info : BorrowInfo) : Rust.MIR.Function :=
  Id.run do
    unless hasMutableLocal m do
      return m
    let mut locals := m.body.locals
    let mut blocks := m.body.basicBlocks
    for (b,bb) in m.body.basicBlocks.toList.zipIdx do
      let mut code := #[]
      for (st,j) in b.statements.toList.zipIdx do
        let .Assign dst (.Aggregate kind ops) := st.kind | code := code.push st; continue
        let mut args := ops
        for op in ops, k in [:ops.size] do
          let .Copy ⟨i,#[]⟩ := op | continue
          let some ty := m.body.locals[i]? | continue
          unless m.types[ty]? matches some (.ref .Mut _) do
            continue
          unless i != 0
                  && dst.localId != i
                  && ((Projection.statementSite st.kind).uses.filter
                        (Projection.PlaceUse.mentions i)).length
                      == 1
                  && (Projection.finalUse m bb i (some (j + 1))).isNone do
            continue
          let tmp : Miri.MIR.Place := ⟨locals.size,#[]⟩
          locals := locals.push ty
          let borrow := Miri.MIR.Rvalue.Ref .Erased (.Mut .Default) ⟨i,#[.Deref]⟩
          code := code.push {st with kind := .Assign tmp borrow}
          args := args.set! k (.Move tmp)
        code := code.push {st with kind := .Assign dst (.Aggregate kind args)}
      if code.size > b.statements.size then
        -- There are two new events per loan before the constructor.
        -- Never change the interpretation of an explicit move index.
        let some (events,_) := sourceEventsWithSplit (fun _ _ => false) m info bb
        | return m
        let added := 2 * (code.size - b.statements.size)
        if (List.range (events.length + added)).any (info.moved bb) then return m
        blocks := blocks.set! bb {b with statements := code}
    return {m with body := {m.body with locals,basicBlocks := blocks}}

/-- The address and metadata of a reborrow of the entire referent
    equal those of the original pointer. Keep the explicit borrow in
    the access graph while copying the pointer in the emitted code. -/
def emitReborrows (m : Rust.MIR.Function) (first : Nat) : Rust.MIR.Function :=
  Id.run do
    if m.body.locals.size ≤ first then return m
    let blocks :=
      m.body.basicBlocks.map
        fun b =>
          let statements :=
            b.statements.map
              fun st =>
                match st.kind with
                | .Assign ⟨i,#[]⟩ (.Ref _ (.Mut .Default) ⟨j,#[.Deref]⟩) =>
                    if i ≥ first then
                      {st with kind := .Assign ⟨i,#[]⟩ (.Use (.Copy ⟨j,#[]⟩) .No)}
                    else
                      st
                | _ => st
          {b with statements}
    return {m with body := {m.body with basicBlocks := blocks}}

/-- Explicit statement and loan keys refer to the supplied expansion.
    Infer a new expansion only if those keys have not been selected. -/
def prepareReceivers (m : Rust.MIR.Function) (e : BorrowInfo)
    : Except String (Rust.MIR.Function × BorrowInfo) := do
  if !e.callReborrows.isEmpty
      || !e.reborrows.isEmpty
      || !e.activations.isEmpty
      || !e.regions.lasting.isEmpty
      || !e.regions.enclosure.guards.isEmpty then
    return (m,e)
  let loans := receiverLoans m
  if loans.isEmpty then return (m,e)
  let expanded ← m.expandReborrows loans
  -- Reborrowing the entire referent preserves both the address and
  -- metadata. Emit a pointer copy and keep the loan in the source graph.
  return (emitReborrows expanded m.body.locals.size,{e with callReborrows := loans})

/-- A unique write to the return register can suggest which input
    component the provider should transfer. The source projection
    recovers owner paths before looking up the assignment. Even a
    unique link is only a hint, since other statements may affect the
    value. The caller must still require the provider contract. -/
def OpenItem.resultHint (item : OpenItem) : Option Borrow.Flow.Slot := do
  let f ← accessBody (← item.borrowFunction.toOption)
  let n := f.body.argumentCount
  let mut result := none
  for bb in f.body.basicBlocks, j in [:f.body.basicBlocks.size] do
    match bb.terminator.kind with
    | .Call _ _ dst .. => guard (dst.localId != 0)
    | .InlineAsm .. | .TailCall .. | .Yield .. => none
    | _ => pure ()
    for st in bb.statements do
      let .Assign dst value := st.kind | continue
      if dst.localId != 0 then continue
      guard (dst.projection.isEmpty && result.isNone)
      -- An inline exclusive return is a view of the referent. Keep
      -- its dereference distinct from a moved input component.
      if let .Ref _ (.Mut .Default) p := value then
        let s ← slotOf f p item.borrowInfo.indices
        let .behind :: path := s.2 | none
        guard (s.1 < n && !path.isEmpty && !path.contains .behind)
        result := some s
        continue
      let routes ← assignment f item.borrowInfo j 0 dst value
      let [(s,d)] := routes.flatMap (fun (_,r) => r.links) | none
      guard (d == (n,[]) && s.1 < n && !s.2.contains .behind)
      result := some s
  result

/-- Suggest a program-lifetime obligation only when every visible write
    to the return local provides a shared reference constant. This check
    does not account for aliasing and never proves the obligation. -/
def OpenItem.programResult (item : OpenItem) : Bool :=
  (do
    let f ← (item.borrowFunction (.abstractTypes {})).toOption
    let info := item.borrowInfo
    guard (f.body.basicBlocks.any (·.terminator.kind matches .Return))
    let mut seen := false
    for bb in f.body.basicBlocks do
      match bb.terminator.kind with
      | .Call _ _ dst .. => guard (dst.localId != 0)
      | .InlineAsm .. | .TailCall .. | .Yield .. => none
      | _ => pure ()
      for st in bb.statements do
        let .Assign dst value := st.kind | continue
        if dst.localId != 0 then continue
        guard dst.projection.isEmpty
        let .Use (.Constant c) _ := value | none
        let .Val _ ty := c.value
        guard (f.body.locals[0]? == some ty)
        let .ref .Not _ ← f.types[ty]? | none
        guard (staticPaths f info c == some [[]])
        seen := true
    return seen).getD
    false

open Miri.MIR in
def closureDefinition (t : TypeRef) : Option DefId := do
  let .aggregate (.closure id ..) _ ← t.shape? | none
  return id

/-- Consult only captures declared in this item. This restriction
    lets the replay retain the same providers as the scan. -/
def OpenDocument.closureBody (doc : OpenDocument) (item : OpenItem) (id : Nat)
    : Option OpenItem :=
  if (item.types.filterMap closureDefinition).contains id then
    doc.bodies.find? (fun b => b.definition == id && !b.dropBody)
  else
    none

/-- A shared reference returned from inside a borrowed argument can
    suggest a transfer of that component. The hint is never a summary.
    A closure body can guide a call via its receiver when all sites of
    this function type agree on the same capture. -/
def OpenDocument.sharedHint (doc : OpenDocument) (item : OpenItem)
    (m : Rust.MIR.Function) (t : Nat)
    : Option Borrow.Flow.Slot := do
  let trace :=
    fun (body : OpenItem) => do
      let src ← accessBody (← body.borrowFunction.toOption)
      guard (src.body.basicBlocks.any (·.terminator.kind matches .Return))
      let slot ← body.resultSource src []
      guard (slot.2.contains Rattle.Typing.Side.behind)
      return slot
  if let some callee := doc.localBody item t then return ← trace callee
  let mut result := none
  for bb in m.body.basicBlocks do
    let .Call fn args _ _ .. := bb.terminator.kind | continue
    if Projection.callOperandType m fn != some t then continue
    let r ← Projection.callOperandType m (← args[0]?).operand
    let .ref .Not k ← m.types[r]? | none
    let .aggregate (.closure id ..) _ ← m.types[k]? | none
    let callee ← doc.closureBody item id
    let slot ← trace callee
    guard (slot.1 == 0 && result.all (· == slot))
    result := some slot
  result

/-- Opt into the same explicit library and scoped effects as the projection
    scan. An unresolved site remains unresolved, even if an ABI is available. -/
def OpenDocument.resolveEffects (doc : OpenDocument) (item : OpenItem)
    (m : Rust.MIR.Function) (info : BorrowInfo)
    (routes : Option (MIR.Function × Families))
    : BorrowInfo :=
  let info :=
    withSiteContracts m info
      (fun p =>
        item.libraryContract m p
        <|> doc.scopedCall item m p
        <|> doc.capturedOrigin item m p)
      routes
  let lender := fun (t : Nat) => (item.types[t]?.bind (·.function)).bind (·.returnLender?)
  {
    info with
      resultHint :=
        fun t =>
          (doc.localBody item t).bind OpenItem.resultHint <|> doc.sharedHint item m t
      programResult := fun t => (doc.localBody item t).any OpenItem.programResult
      markerPayload :=
        fun t => do
          let marker ← item.types[t]?
          guard (marker.shape? == some .unit && marker.copyable? == some true)
          let payload ← marker.hidden?
          let .ref .Not _ ← (← item.types[payload]?).shape? | none
          return payload
      emptyOption := item.emptyOption m.calls
      returnLender := lender
      -- A returned mutable reference obtained by copying an inner
      -- pointer cannot be detached from a borrowed holder. Leave it
      -- to the explicit provider contracts to require a view.
      inferredConstructor :=
        fun t => do
          let summary ← info.inferredConstructor t
          if let [(s,[])] := summary.returns then
            if s.2.contains .behind then
              let item ← doc.localBody item t
              let body ← item.borrowFunction.toOption
              guard (referenceKind body body.body.argumentCount != some true)
          return summary
  }

def OpenDocument.scopedInput (doc : OpenDocument) (item : OpenItem)
    (m : Rust.MIR.Function) (e : BorrowInfo)
    : BorrowInfo :=
  item.withAssertFailed m (doc.borrowInfo item e) {}

def OpenDocument.scopedEffects (doc : OpenDocument) (item : OpenItem)
    (m : Rust.MIR.Function) (e : BorrowInfo := {})
    : BorrowInfo :=
  let info := doc.scopedInput item m e
  let routes := routeInput m info.indices info.callReborrows
  doc.resolveEffects item m (info.consumeRoutes routes (some (finalValue item m))) routes

/-- The provider of a thin owning result can publish a readable
    payload. A box of uninitialized storage requires a separate
    contract and does not publish an initialized cell. -/
def readablePointee (m : MIR.Function) (types : Array (Option Nat))
    (lower : Rattle.Typed.Lowering) (result : Rattle.Language.Ty) (t : Nat)
    : Option (Nat × Rattle.Language.Ty) := do
  match ← m.types[t]? with
  | .boxed cell | .borrowAllocated cell _ =>
      guard (result = .non_null)
      let some ty ← types[cell]? | none
      if let .maybeUninit _ ← m.types[cell]? then none else return (cell,lower.mir_ty ty)
  | _ => sharedPointee m types lower result t

def writablePointee (m : MIR.Function) (types : Array (Option Nat))
    (lower : Rattle.Typed.Lowering) (t : Nat)
    : Option (Nat × Rattle.Language.Ty × List Nat) := do
  -- The reporting entry returns an outcome. Check the successful
  -- payload using the caller's own term for the destination.
  let some result ← types[t]? | none
  guard (lower.mir_ty result = .non_null)
  let .boxed inner ← m.types[t]? | none
  let .maybeUninit cell ← m.types[inner]? | none
  let some ty ← types[cell]? | none
  return (cell,lower.mir_ty ty,[1,1,0])

/-- A mutable reference or a unique owner can request an initialized
    result cell. The provider must separately establish a full share. -/
def exclusivePointee (m : MIR.Function) (types : Array (Option Nat))
    (lower : Rattle.Typed.Lowering) (result : Rattle.Language.Ty) (t : Nat)
    : Option (Nat × Rattle.Language.Ty) := do
  guard (result = .non_null)
  let cell ←
    match ← m.types[t]? with
    | .ref .Mut c | .boxed c => some c
    | _ => none
  if let .maybeUninit _ ← m.types[cell]? then
    none
  else
    let some ty ← types[cell]? | none
    return (cell,lower.mir_ty ty)

/-- Follow the same variant layouts as the emitted declarations. A
    reporting call wraps its successful result in variant one. Stop at
    each reference and keep only those erased to a single pointer. -/
def resultComponents (m : MIR.Function) (types : Array (Option Nat))
    (lower : Rattle.Typed.Lowering)
    : Nat → Nat → List (Nat × Nat)
      → List (List (Nat × Nat) × Nat × Rattle.Language.Ty × Bool)
  | 0,_,_ => []
  | fuel + 1,t,path =>
      Id.run do
        match m.types[t]? with
        | some (.ref ..) | some (.boxed _) | some (.borrowAllocated ..) =>
            if path.isEmpty then return []
            let some (some ty) := types[t]? | return []
            let pointer := lower.mir_ty ty
            if let some (slot,c) := readablePointee m types lower pointer t then
              return [(path,slot,c,false)]
            let some (slot,c) := exclusivePointee m types lower pointer t | return []
            return [(path,slot,c,true)]
        | some (.aggregate kind ts) =>
            return (Translation.layout kind).variants.zipIdx.flatMap
              fun (fields,k) =>
                fields.zipIdx.flatMap
                  fun (field,j) =>
                    Id.run do
                      let .generic n := field | return []
                      let some child := ts[n]? | return []
                      return resultComponents m types lower fuel child (path ++ [(k,j)])
        | _ => return []

/-- A raw allocation result can be converted to an owner of uninitialized
    storage. Use the direct result local and its conversion sites to
    propose one payload type. The provider must supply the storage and
    the nonzero address, and every use is checked on the Rattle terms. -/
def rawStorage (m : MIR.Function) (types : Array (Option Nat))
    (lower : Rattle.Typed.Lowering) (result : Nat)
    : Option (Nat × Rattle.Language.Ty × List Nat) := do
  let candidates : List (Nat × Rattle.Language.Ty × List Nat) :=
    m.body.basicBlocks.toList.flatMap
      fun block =>
        block.statements.toList.filterMap
          fun st =>
            match st.kind with
            | .Assign _ (.Cast .Transmute (.Copy ⟨i,#[]⟩) target)
            | .Assign _ (.Cast .Transmute (.Move ⟨i,#[]⟩) target) =>
                if result == i then writablePointee m types lower target else none
            | _ => none
  let [cell] := candidates.eraseDups | none
  return cell

def Declaration.ofUse (m : MIR.Function) (types : Array (Option Nat))
    (symbols : List (Nat × FunctionRef)) (lower : Rattle.Typed.Lowering)
    (first : Nat) (use : Emit.ImportUse)
    : Except String Declaration := do
  let some (slot,ref) := symbols[use.symbol - first]? | throw "missing import"
  let result := lower.mir_ty use.result
  let pointee := use.sourceResult.bind (readablePointee m types lower result)
  let allocation := do
    let t ← use.sourceResult
    let some term ← types[t]? | none
    guard (lower.mir_ty term = .raw_pointer)
    rawStorage m types lower (← use.resultLocal)
  let writable := use.sourceResult.bind (writablePointee m types lower) <|> allocation
  let exclusive := use.sourceResult.bind (exclusivePointee m types lower result)
  let reporting := use.entry != use.symbol
  let views :=
    use.sourceResult.toList.flatMap
      fun t =>
        resultComponents m types lower m.types.size t (if reporting then [(1,0)] else [])
  return ⟨
    slot,
    ref.path,
    ref.definition,
    use.entry,
    reporting,
    none,
    none,
    use.inputs.map lower.mir_ty,
    result,
    pointee,
    writable,
    views,
    exclusive,
    allocation.isSome
  ⟩

/-- Value positions require an actual Rattle type. An unsized value
    passed by value, or dropped through a projection, needs a provider
    for a concrete representation and its drop operation. A pointer
    alone never requests this specialization. -/
def materialized (m : MIR.Function) (i : Nat) : Bool :=
  m.body.locals.contains i
  || m.body.basicBlocks.any
      fun b =>
        match b.terminator.kind with
        | .Drop p .. => Projection.callOperandType m (.Copy p) == some i
        | _ => false

/-- Only a proper field of a materialized local requires a by-value
    representation. Unused declarations, pointer targets and a bare
    opaque argument do not prove that a field is needed. -/
def storedField (m : MIR.Function) (i : Nat) : Bool :=
  let containers := enclosingTypes m i false
  m.body.locals.any fun t => t != i && containers.contains t

/-- Keep multi-member unions and opaque families abstract when their representation
    is required. Overlapping union fields are not disjoint product fields.
    Only the value table gains a type binder. The loan table stays intact. -/
def OpenItem.representations (x : OpenItem) (m : MIR.Function) (keys : Array BinderKey)
    : MIR.Function × Array BinderKey :=
  Id.run do
    let mut ks := keys
    let mut types := m.types
    for t in m.types, i in [:m.types.size] do
      match t with
      | .borrowUnion _ => pure ()
      | .borrowFamily =>
          -- A by-value dependency can request an explicit representation
          -- even when the capture did not establish a sized opaque family.
          unless (x.types[i]?.bind (·.sizedFamily?)).getD false || storedField m i do
            continue
      | .dynamic .. | .slice _ =>
          unless materialized m i do
            continue
      | _ => continue
      let needed :=
        (t matches .dynamic .. | .slice _)
        || m.body.locals.contains i
        || m.types.any
            fun ty =>
              match ty with
              | .ref _ j | .raw _ j | .boxed j => j == i
              | _ => (Emit.layoutDependencies m ty).contains i
      if needed then
        types := types.set! i (.param ks.size)
        ks := ks.push (.representation i)
    return ({m with parameters := ks.size, types},ks)

section
open Miri.MIR

/-- The only consumer of a projected pointer must be the next
    instruction. Include indices, storage, unwind and diagnostics. -/
def chainTemporary (m : MIR.Function) (bb pos i : Nat) (consumer := pos + 1) : Bool :=
  Id.run do
    unless i > m.body.argumentCount do
      return false
    let occurs := Projection.PlaceUse.mentions i
    for (b,j) in m.body.basicBlocks.toList.zipIdx do
      unless avoidsTerm occurs b.terminator.kind do
        return false
      for (st,n) in b.statements.toList.zipIdx do
        if j == bb && (pos == n || consumer == n) then continue
        if (Projection.statementSite st.kind).uses.any occurs then return false
    return true

/-- Recover consecutive accesses through the same chain of temporary
    references. Accept only plain pointer copies from the argument or
    the immediately preceding temporary, followed by a field borrow. -/
def receiverChain (m : MIR.Function) (block : BasicBlock) (pos : Nat)
    : Option (LocalId × List (Array ProjectionElem × TyId) × LocalId × Nat) := do
  let .Assign _ (.Use (.Copy ⟨root,_⟩) .No) := (← block.statements[pos]?).kind | none
  guard (0 < root && root ≤ m.body.argumentCount)
  let .ref .Mut _ ← m.types[← m.body.locals[root]?]? | none
  let mut prior := root
  let mut chain := []
  for k in [pos:block.statements.size] do
    let st ← block.statements[k]?
    match st.kind with
    | .Assign ⟨i,#[]⟩ (.Use (.Copy p) .No) =>
        guard
          (i != prior
            && p.localId == prior
            && p.projection[0]? == some .Deref
            && (p.projection.toList.drop 1).all (· matches .Field ..))
        let t ← m.body.locals[i]?
        let .ref .Mut _ ← m.types[t]? | none
        guard (Projection.callOperandType m (.Copy p) == some t)
        chain := (p.projection,t) :: chain
        prior := i
    | .Assign ⟨i,#[]⟩ (.Ref _ (.Mut .Default) p) =>
        guard
          (i > m.body.argumentCount
            && i != prior
            && p.localId == prior
            && p.projection[0]? == some .Deref
            && 1 < p.projection.size
            && (p.projection.toList.drop 1).all
                (· matches .ConstantIndex .. | .Subslice .. | .Field ..))
        return (root,chain,prior,k)
    | _ => none
  none

/-- Storing the first borrow must leave every link in the original
    receiver untouched. Exclude any alias to the destination local.
    Uses through the stored pointer are independent of its address. -/
def receiverResultPrivate (m : MIR.Function) (i : LocalId) : Bool :=
  m.body.basicBlocks.all
    fun b =>
      b.statements.all
        fun st =>
          !(Projection.statementSite st.kind).uses.any
            fun
            | .borrow _ _ p | .reborrow _ _ p | .rawAddress _ p =>
                p.localId == i && p.projection[0]? != some .Deref
            | _ => false

/-- A read-modify-write can materialize the same receiver twice.
    Both names must be private to this statement and hold the exact
    same reference read from the same fixed field. Keep the first
    reborrow for every read and for the final write. -/
def sharedUpdate (m : MIR.Function) (bb n : Nat) : Option StatementKind := do
  let block ← m.body.basicBlocks[bb]?
  let .Assign ⟨i,#[]⟩ (.Use (.Copy p) .No) := (← block.statements[n]?).kind | none
  let .Assign ⟨j,#[]⟩ (.Use (.Copy q) .No) := (← block.statements[n + 1]?).kind | none
  guard
    (i != j
      && p == q
      && p.localId > 0
      && p.localId ≤ m.body.argumentCount
      && p.projection[0]? == some .Deref
      && (p.projection.toList.drop 1).all (· matches .Field ..))
  let .ref .Mut _ ← m.types[← m.body.locals[p.localId]?]? | none
  let t ← Projection.ownerType m p
  let .ref .Mut _ ← m.types[t]? | none
  guard (m.body.locals[i]? == some t && m.body.locals[j]? == some t)
  let .Assign dst rv := (← block.statements[n + 2]?).kind | none
  guard
    ((dst.localId == i || dst.localId == j)
      && dst.projection[0]? == some .Deref
      && !(dst.projection.any fun elem => elem == .Index i || elem == .Index j))
  let uses := (Projection.rvalueUses rv).filter (fun u => u.mentions i || u.mentions j)
  guard (uses.any (Projection.PlaceUse.mentions (if dst.localId == i then j else i)))
  for u in uses do
    let .copy s := u | none
    guard
      (s.projection[0]? == some .Deref
        && (s.localId == i || s.localId == j)
        && !(s.projection.any fun elem => elem == .Index i || elem == .Index j))
  guard (chainTemporary m bb n i (n + 2) && chainTemporary m bb (n + 1) j (n + 2))
  let replace : Projection.BoxBorrow.Rewrite :=
    fun s =>
      pure (if s.localId == j then {s with localId := i} else s)
  let (value,_) := (Projection.BoxBorrow.value replace rv).run #[]
  guard (!(Projection.rvalueUses value).any (Projection.PlaceUse.mentions j))
  return .Assign {dst with localId := i} value

/-- Use the same receiver for two adjacent borrows through identical
    private pointer copies. Keep both borrows in place and retain the
    source row numbers with Nops. The borrow check still has to establish
    disjointness and verify every later use of the results. -/
def shareReceivers (m : MIR.Function) : MIR.Function :=
  Id.run do
    unless m.body.argumentCount > 0 && hasMutableLocal m do
      return m
    let mut blocks := m.body.basicBlocks
    for (b,j) in m.body.basicBlocks.toList.zipIdx do
      let mut code := b.statements
      let mut after := 0
      for n in [:b.statements.size] do
        if n < after then continue
        if let some kind := sharedUpdate m j n then
          code := code.modify (n + 1) fun old => {old with kind := .Nop}
          code := code.modify (n + 2) fun old => {old with kind}
          after := n + 3
          continue
        let some (root,chain,prior,k) := receiverChain m b n | continue
        let some (other,next,_,last) := receiverChain m b (k + 1) | continue
        let some ⟨_,.Assign ⟨result,#[]⟩ _⟩ := b.statements[k]? | continue
        unless root == other && chain == next && receiverResultPrivate m result do
          continue
        let temps :=
          (List.range (last - n)).filterMap
            fun d => do
              let .Assign ⟨i,#[]⟩ (.Use ..) := (← b.statements[n + d]?).kind | none
              return (i,n + d)
        unless temps.all (fun (i,pos) => chainTemporary m j pos i)
                && (temps.map Prod.fst).eraseDups.length == temps.length do
          continue
        let some st := b.statements[last]? | continue
        let .Assign dest (.Ref r kind p) := st.kind | continue
        for h in [k + 1:last] do
          code := code.modify h fun old => {old with kind := .Nop}
        code :=
          code.set! last
            {st with kind := .Assign dest (.Ref r kind {p with localId := prior})}
        after := last + 1
      if after > 0 then blocks := blocks.set! j {b with statements := code}
    return {m with body := {m.body with basicBlocks := blocks}}

-- The definition is a whole-local assignment. Check every other use,
-- including diagnostic operands and call destinations on cleanup paths.
def sharedUses (m : MIR.Function) (i bb pos : Nat) : Bool :=
  Id.run do
    let occurs := Projection.PlaceUse.mentions i
    for (b,j) in m.body.basicBlocks.toList.zipIdx do
      for (st,n) in b.statements.toList.zipIdx do
        if j == bb && n == pos then continue
        for u in (Projection.statementSite st.kind).uses do
          unless occurs u do
            continue
          match u with
          | .storageLive _ | .storageDead _ => pure ()
          | .rawAddress .FakeForPtrMetadata p =>
              -- Only the slice header is observed (see Projection.readAt).
              let some (.ref _ t) := m.body.locals[i]?.bind (m.types[·]?) | return false
              unless p.localId == i
                      && p.projection == #[.Deref]
                      && (m.types[t]? matches some (.slice _)) do
                return false
          | .rawAddress .Const p =>
              unless p.localId == i && p.projection == #[.Deref] do
                return false
          | .borrow _ .Shared p | .copy p | .discriminant p =>
              unless p.localId == i
                      && p.projection[0]? == some .Deref
                      && !p.projection.contains (.Index i) do
                return false
          | _ => return false
      unless avoidsTerm occurs b.terminator.kind do
        return false
    return true

/-- An optimized read of an exclusive pointer through a shared parent
    can implement a shared reborrow. Infer this only for a temporary
    whose complete use list needs no exclusive capability. Both pointer
    types erase to the same Rattle representation. -/
def sharedTemporaries (m : MIR.Function) : MIR.Function :=
  Id.run do
    unless hasMutableLocal m do
      return m
    let mut types := m.types
    let mut locals := m.body.locals
    let mut blocks := m.body.basicBlocks
    for (b,j) in m.body.basicBlocks.toList.zipIdx do
      let mut statements := b.statements
      let mut changed := false
      for (st,n) in b.statements.toList.zipIdx do
        let .Assign ⟨i,#[]⟩ (.Use (.Copy p) .No) := st.kind | continue
        unless i > m.body.argumentCount
                && i != p.localId
                && p.projection[0]? == some .Deref
                && !p.projection.contains (.Index i) do
          continue
        let some (.ref .Not _) := m.body.locals[p.localId]?.bind (m.types[·]?) | continue
        let some t := m.body.locals[i]? | continue
        let some (.ref .Mut payload) := m.types[t]? | continue
        unless payload < m.types.size do
          continue
        unless Projection.callOperandType m (.Copy p) == some t && sharedUses m i j n do
          continue
        -- The projected type table need not already contain a shared
        -- pointer to this payload. Extend only the source metadata.
        let shared := (types.idxOf? (.ref .Not payload)).getD types.size
        if shared == types.size then types := types.push (.ref .Not payload)
        let target := {p with projection := p.projection.push .Deref}
        let kind := StatementKind.Assign ⟨i,#[]⟩ (.Ref .Erased .Shared target)
        locals := locals.set! i shared
        statements := statements.set! n {st with kind}
        changed := true
      if changed then blocks := blocks.set! j {b with statements}
    return {m with types, body := {m.body with locals, basicBlocks := blocks}}

/-- Find raw address temporaries used to recover a shared borrow.
    Require one exact, thin payload type and definitions from shared
    loans or other members of the same set. No parameter, return slot,
    address of a local, call output, or unknown pointer can seed it. -/
def sharedCarriers (m : MIR.Function) (ty : TyId) : Option MIR.Function := do
  let .raw .Not elem ← m.types[ty]? | none
  let target ← m.types[Emit.metadataTarget m elem]?
  guard
    (!(target matches .slice _ | .dynamic ..) && (← shape m m.types.size elem).isEmpty)
  let shared ← m.types.idxOf? (.ref .Not elem)
  let locals := m.body.locals
  let tracked := fun i => i > m.body.argumentCount && locals[i]? == some ty
  let slots := (List.range locals.size).filter tracked
  let mentions := fun (u : Projection.PlaceUse) => slots.any u.mentions
  let mut seeded := false
  let mut blocks := #[]
  for b in m.body.basicBlocks do
    let mut statements := #[]
    for st in b.statements do
      let site := Projection.statementSite st.kind
      unless site.uses.any mentions do
        statements := statements.push st
        continue
      match st.kind with
      | .StorageLive _ | .StorageDead _ => pure ()
      | .Assign ⟨i,#[]⟩ (.RawPtr .Const ⟨j,#[.Deref]⟩) =>
          guard (tracked i && locals[j]? == some shared)
          statements :=
            statements.push {st with kind := .Assign ⟨i,#[]⟩ (.Use (.Copy ⟨j,#[]⟩) .No)}
          seeded := true
          continue
      | .Assign ⟨i,#[]⟩ (.Use (.Copy ⟨j,#[]⟩) _)
      | .Assign ⟨i,#[]⟩ (.Use (.Move ⟨j,#[]⟩) _) =>
          guard (tracked i && tracked j)
      | .Assign ⟨i,#[]⟩ (.Ref _ .Shared ⟨j,#[.Deref]⟩) =>
          guard (tracked j && locals[i]? == some shared)
      | .Assign ⟨i,#[]⟩ (.Cast .PtrToPtr (.Copy ⟨j,#[]⟩) t) =>
          guard (tracked j && locals[i]? == some t && !tracked i)
          let .raw .Not _ ← m.types[t]? | none
          guard (addressBitsOnly m i)
      | _ => none
      statements := statements.push st
    guard (avoidsTerm mentions b.terminator.kind)
    blocks := blocks.push {b with statements}
  guard seeded
  let ids := locals.mapIdx fun i t => if tracked i then shared else t
  return {m with body := {m.body with locals := ids, basicBlocks := blocks}}

/-- Only the source rows see the reference copy. The emitted
    Rattle instruction still forms the original raw address. -/
def sharedAddresses (m : MIR.Function) : MIR.Function :=
  Id.run do
    let mut raw := []
    for b in m.body.basicBlocks.toList do
      for st in b.statements.toList do
        let .Assign _ (.Ref _ .Shared ⟨i,#[.Deref]⟩) := st.kind | continue
        let some t := m.body.locals[i]? | continue
        if m.types[t]? matches some (.raw .Not _) then raw := t :: raw
    let mut out := m
    for t in raw.eraseDups do
      out := (sharedCarriers out t).getD out
    return out

open Projection in
def privateEnds (i : LocalId) : List (List PlaceUse) :=
  [[],[.storageDead i],[.move ⟨i,#[]⟩],[.move ⟨i,#[]⟩,.storageDead i]]

open Projection in
/-- A private value is initialized in full after its storage starts.
    All uses are whole-value reads within the same block. A move is
    the final use, and the slot's address is never exposed. -/
def privateValue (i : LocalId) (xs : List PlaceUse) : Bool :=
  let copy := PlaceUse.copy ⟨i,#[]⟩
  let reads := List.replicate (xs.count copy) copy
  (privateEnds i).any
    fun last =>
      decide (xs = .storageLive i :: .write ⟨i,#[]⟩ :: (reads ++ last))

open Projection in
theorem privateValue_shape {i xs} (ok : privateValue i xs)
    : ∃ n last,
        last ∈ privateEnds i
        ∧ xs
          = .storageLive i
            :: .write ⟨i,#[]⟩
            :: (List.replicate n (.copy ⟨i,#[]⟩) ++ last) := by
  simp only [privateValue,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨last,mem,shape⟩ := ok
  exact ⟨_,last,mem,shape⟩

open Projection in
def privateBlock (i : LocalId) (b : BasicBlock) : Bool :=
  Id.run do
    let occurs := PlaceUse.mentions i
    let term := b.terminator.kind
    match term with
    | .Call _ _ dst .. | .Yield _ _ dst _ => if occurs (.write dst) then return false
    | .InlineAsm .. => return false
    | _ => pure ()
    let site := terminatorSite term
    if site.diagnosticUses.any occurs then return false
    let uses := b.statements.toList.flatMap fun s => (statementSite s.kind).uses
    let xs := (uses ++ site.uses).filter occurs
    return xs.all (· matches .storageLive _ | .storageDead _) || privateValue i xs

/-- Erase only the physical storage boundaries of a private temporary.
    Every block must be independent of the slot's incoming contents.
    Keep all definitions, reads and the original loan and lifetime rows. -/
def promotePrivateStorage (m : MIR.Function) : MIR.Function :=
  Id.run do
    let managed := (Translation.Storage.managed m.body).eraseDups
    if managed.isEmpty then return m
    let promoted :=
      managed.filter
        fun i =>
          m.body.argumentCount < i
          && i < m.body.locals.size
          && m.body.basicBlocks.all (privateBlock i)
    if promoted.isEmpty then return m
    let blocks :=
      m.body.basicBlocks.map
        fun b =>
          let statements :=
            b.statements.map
              fun st =>
                match st.kind with
                | .StorageLive i | .StorageDead i =>
                    if promoted.contains i then {st with kind := .Nop} else st
                | _ => st
          {b with statements}
    return {m with body := {m.body with basicBlocks := blocks}}

end

def OpenItem.symbolicInput (item : OpenItem) (raw : MIR.Function) : MIR.Function :=
  let raw := (ConstantArguments.recover item raw).getD raw
  elidedUnions item (ownerDrops raw)

/-- Recover the original interface even when loan analysis treats
    its erased contents as an opaque family. -/
def OpenItem.wideTail (item : OpenItem) (i : Nat) : Bool :=
  (item.types[i]?.bind (·.objectInterface?)).isSome

def OpenItem.callerInput (item : OpenItem) (env : LinkInputs)
    : Except String MIR.Function := do
  let args := env.arguments item
  let raw ← item.borrowFunction (if env.symbolic then args.abstractTypes else args)
  unless env.symbolic do
    return raw
  return item.symbolicInput raw

def OpenItem.finishEvidence (item : OpenItem) (env : LinkInputs) (raw : MIR.Function)
    : Except String (MIR.Function × MIR.Function × BorrowInfo) := do
  let (raw,evidence) := materializeLocals (restoreArguments raw) (env.evidence item)
  let first := raw.body.locals.size
  let raw :=
    if evidence.reborrows.isEmpty
        && evidence.activations.isEmpty
        && evidence.callReborrows.isEmpty
        && evidence.regions.lasting.isEmpty
        && evidence.regions.enclosure.guards.isEmpty then
      captureLoans (shareReceivers raw) evidence
    else
      raw
  let (expanded,evidence) ← prepareReceivers (emitReborrows raw first) evidence
  let source :=
    if evidence.reborrows.isEmpty && evidence.activations.isEmpty then
      sharedAddresses (sharedTemporaries raw)
    else
      raw
  let evidence :=
    match evidence.indices with
    | .whole => {evidence with indices := (SliceIndices.inferPattern source).getD .whole}
    | _ => evidence
  return (source,expanded,{evidence with wideTail := item.wideTail})

/-- Source declarations used for both projection and lowering. The emitted
    code can also be imported directly with this same evidence. -/
def OpenItem.callerEvidence (item : OpenItem) (env : LinkInputs)
    : Except String (MIR.Function × MIR.Function × BorrowInfo) := do
  let raw ← item.callerInput env
  item.finishEvidence env (if env.symbolic then closedSelections raw else raw)

/-- The output of a single-successor assembly statement can be written
    directly to its destination. Its inputs are evaluated in operand
    order, and neither the source rows nor their block numbers change.
    Use a distinct import for every site, including identical templates. -/
def assemblyImports (body : MIR.Function)
    : Except String (MIR.Function × List (Nat × FunctionRef)) := do
  if !body.body.basicBlocks.any (fun b => b.terminator.kind matches .InlineAsm _) then
    return (body,[])
  let mut blocks := body.body.basicBlocks
  let mut types := body.types
  let mut imports := #[]
  for b in body.body.basicBlocks, j in [:body.body.basicBlocks.size] do
    let .InlineAsm asm := b.terminator.kind | continue
    let some (args,dst,target) := Projection.assemblyOperands asm
    | throw s!"bb{j}: expected one register output and one normal assembly successor"
    unless target < blocks.size && asm.asmMacro == .Asm do
      throw s!"bb{j}: invalid assembly successor"
    let info := b.terminator.sourceInfo
    let slot := types.size
    let entry : FunctionRef := {definition := j, path := s!"inline assembly at bb{j}"}
    imports := imports.push (slot,entry)
    types := types.push (.fnDef (.direct j []))
    let fn := Miri.MIR.Operand.Constant ⟨info.span,none,.Val .ZeroSized slot⟩
    let ops := (args.map (Miri.MIR.SpannedOperand.mk info.span)).toArray
    let call :=
      Miri.MIR.TerminatorKind.Call fn ops dst (some target) asm.unwind .Normal info.span
    blocks := blocks.set! j {b with terminator := ⟨info,call⟩}
  return ({body with types,body := {body.body with basicBlocks := blocks}},imports.toList)

open Miri.MIR in
/-- A `Ref` or `RefMut` guard releases a dynamic borrow in its destructor. The
    fields alone do not describe that effect. Keep each runtime drop as
    an import in the emitted body, with the original cleanup action.
    The borrow projection still sees the original MIR `Drop`. -/
def guardDropImports (body : MIR.Function) : MIR.Function × List (Nat × FunctionRef) :=
  Id.run do
    let mut blocks := body.body.basicBlocks
    let mut types := body.types
    let mut locals := body.body.locals
    let mut imports := []
    for b in body.body.basicBlocks, j in [:body.body.basicBlocks.size] do
      let .Drop guard target unwind _ none := b.terminator.kind | continue
      let some t := Projection.callOperandType body (.Copy guard) | continue
      let some (.aggregate (.adt name arities) _) := body.types[t]? | continue
      unless (name,arities) == ("std::cell::Ref",[2])
              || (name,arities) == ("std::cell::RefMut",[3]) do
        continue
      let info := b.terminator.sourceInfo
      let unit := (types.findIdx? (· == .unit)).getD types.size
      if unit == types.size then types := types.push .unit
      let slot := types.size
      let dst := locals.size
      let fn := Operand.Constant ⟨info.span,none,.Val .ZeroSized slot⟩
      let arg : SpannedOperand := ⟨info.span,.Move guard⟩
      let call :=
        TerminatorKind.Call fn #[arg] ⟨dst,#[]⟩ (some target) unwind .Misc info.span
      blocks := blocks.set! j {b with terminator := ⟨info,call⟩}
      locals := locals.push unit
      types := types.push (.fnDef (.direct j []))
      imports := (slot,{definition := j, path := s!"{name} drop at bb{j}"}) :: imports
    return (
      {body with types,body := {body.body with locals,basicBlocks := blocks}},
      imports.reverse
    )

def Caller.assemblySites (c : Caller) : List (Nat × Nat) :=
  (c.imports.filterMap fun d => d.assembly.map (·,d.entry)).eraseDups

def Caller.allocatorDrops (c : Caller) : List (Nat × Nat × Nat × Nat) :=
  (c.imports.filterMap fun d => d.allocator.map (d.entry,·)).eraseDups

/-- Reserve IDs for the reporter of each imported symbol before ordinary
    entries. Keep the caller on the normal typed-body and erasure paths. -/
def OpenDocument.caller (doc : OpenDocument) (index : Nat)
    (env : LinkInputs := {symbolic := true})
    : Except String Caller := do
  let some item := doc.bodies[index]? | throw "missing caller"
  let (raw,expanded,evidence) ← item.callerEvidence env
  let (body,keys) := item.bindings env (← item.forEmission expanded)
  let (body,localViews) ←
    if env.symbolic then do
      let (values,privateViews) ←
        valueUnions (← alignedUnions item body)
          fun i =>
            (item.types[i]?.bind (·.unionLayout?)).isSome
      let (values,incomingViews) := observedUnions item values
      pure (values,privateViews ++ incomingViews)
    else
      pure (body,[])
  let (body,memberViews) := if env.symbolic then scalarUnions item body else (body,[])
  let (body,keys) := if env.symbolic then item.representations body keys else (body,keys)
  let original := body.types.size
  let (body,assemblies) ← assemblyImports body
  let (body,guardDrops) := guardDropImports body
  let sites := item.allocatorSites raw
  let allocators : List (Nat × FunctionRef) :=
    sites.map
      fun (slot,j,_,_) =>
        (slot,{definition := j, path := s!"allocator destructor at bb{j}"})
  let direct :=
    (item.types.toList.zipIdx.filterMap fun (t,i) => t.function.map (i,·))
    ++ assemblies
    ++ allocators
    ++ guardDrops
  let captures : List (Nat × FunctionRef) :=
    item.types.toList.zipIdx.filterMap
      fun (t,i) =>
        match t.shape? with
        | some (.aggregate (.closure id ..) _) | some (.aggregate (.frame id ..) _) =>
            some (i,{definition := id, path := t.display})
        | _ => none
  let symbols := direct ++ captures
  let firstImport := workerBase #[body] + symbols.length
  let ids := List.range' firstImport symbols.length
  let mut types := body.types
  for (slot,_) in direct, id in ids do
    types := types.set! slot (.fnDef (.direct id []))
  let closures :=
    captures.zipWith (fun c id => (c.2.definition,id)) (ids.drop direct.length)
  let mir := promotePrivateStorage {body with types,promotions := env.promotions item}
  let fs := #[mir]
  let base := firstImport + symbols.length
  let defs := Emit.layouts fs (!ids.isEmpty)
  let first := base + defs.size
  let ctx : Context := ⟨mir.calls,fs⟩
  let deps := Array.replicate base []
  let ((required,glue),_) ←
    ((Emit.requirements deps [] closures (openReleases := true)).run ctx).run ()
  let constantBase :=
    Emit.traitBase fs first glue.length + (Translation.implementations fs).length
  let (typed,state) ←
    ((Emit.function required false).run ctx).run
      {
        layouts := defs,
        first,
        constantBase := some constantBase,
        imports := ids,
        workers := ids,
        closures,
        localViews,
        memberViews,
        needs := deps.set! 0 required,
        instances := glue.map (0,·)
      }
  let lang := languageItems first
  let some f := Rattle.Typed.lower_function lang typed | throw "caller erasure failed"
  let lower : Rattle.Typed.Lowering :=
    {lang, f := typed, convention := Rattle.Typed.plain}
  let imports ←
    state.used.reverse.mapM (Declaration.ofUse mir state.types symbols lower firstImport)
  let imports :=
    if assemblies.isEmpty && sites.isEmpty then
      imports
    else
      imports.map
        fun d =>
          if d.slot < original then
            {d with allocator := sites.lookup d.slot}
          else
            {d with assembly := (assemblies.lookup d.slot).map (·.definition)}
  let constants ← state.constants.reverse.mapM (Constant.ofUse item mir state.types lower)
  for d in imports do
    unless imports.all
            fun x =>
              x.entry != d.entry
              || (x.parameters == d.parameters && x.result == d.result) do
      throw s!"inconsistent signature for {d.name} at type {d.slot}"
  let decls :=
    (typeDefinitions fs defs base).map
      fun (id,name,defn) =>
        Rattle.Named.mk id name (Rattle.Codec.Declaration.type_definition defn)
  let threads := state.threads.reverse.map fun (d,t) => (d,lower.mir_ty t)
  let releases := state.releases.reverse.map fun (d,t) => (d,lower.mir_ty t)
  let firstDrop := state.nextImport constantBase
  let drops ←
    state.drops.reverse.zipIdx.mapM
      fun ((i,w),k) => do
        let some param := state.order.idxOf? i | throw "missing drop type parameter"
        let entry := firstDrop + 3 * k
        return DropImport.mk param w lang.drop entry (entry + 1) (entry + 2)
  let decls :=
    decls
    ++ drops.map
        fun d =>
          Rattle.Named.mk d.table s!"external drop for parameter {d.self}" (.impl d.impl)
  let image : Rattle.MIR := ⟨none,⟨128⟩,none,[⟨0,item.name,f⟩],decls,[]⟩
  let info := doc.scopedEffects item raw evidence
  let root : LinkedRoot := ⟨fs,#[raw],#[keys],#[index],info⟩
  let mut representations := []
  for key in keys, i in [:keys.size] do
    if let .representation slot := key then
      let some binder := state.order.idxOf? i | throw "missing representation binder"
      representations := (slot,binder) :: representations
  return {
    root,
    image,
    target := f,
    imports,
    constants,
    tables := state.tables.reverse,
    drops,
    representations := representations.reverse,
    threads,
    releases,
    emptyReferents := emptyInputs mir state.types lower
  }

end Rust.Translation.Import
