-- Local: Propose explicit storage contracts for raw pointer bindings.
module

public import Rust.Translation.Projection.Caller

@[expose] public section
namespace Rust.Translation.Projection.AddressBindings
open Miri.MIR Rust.Borrow Rust.Borrow.Places Rust.Translation.Import

/-- A declaration pins storage, never the lifetime of an arbitrary
    integer or of an address derived from a loan in this frame. -/
inductive Provider where
  | parameter
  | load (source : Place)
  | product (fields : Array Operand) (updates : List (Nat × Place)) (tag : Option Nat)
  | borrowed (raw : LocalId)
  | external

def representation (m : Rust.MIR.Function) (ty : TyId) : Option (Mutability × TyId) := do
  let t ← m.types[ty]?
  match t with
    | .raw mode elem => pure (mode,elem)
    | .aggregate (.adt _ [1]) [r] => do
      let .raw mode elem ← m.types[r]? | none
      pure (mode,elem)
    | _ => none

def pointerData (m : Rust.MIR.Function) (ty : TyId) : Option (Mutability × TyId) := do
  let (mode,elem) ← representation m ty
  let payload ← m.types[elem]?
  guard (!(payload matches .slice _ | .dynamic ..))
  return (mode,elem)

/-- Follow the data operand of a pointer representation change.
    A slice keeps its data provider. Metadata contributes no provenance.
    This only proposes a conditional contract, including the target
    permissions and layout. No integer can introduce an address. -/
def dataPlace (m : Rust.MIR.Function) (dst : TyId) (rv : Rvalue) : Option Place := do
  let (p,metadata) ← match rv with
    | .Cast .PtrToPtr op t | .Cast .Transmute op t => do
      guard (t == dst && (pointerData m dst).isSome)
      pure (op,none)
    | .Aggregate (.RawPtr t k) #[data,len] => do
      guard (m.types[dst]? == some (.raw k t))
      let .slice elem ← m.types[t]? | none
      guard ((callOperandType m len).bind (m.types[·]?) == some (.int .usize))
      pure (data,some (k,elem))
    | _ => none
  let src ← match p with
    | .Move s | .Copy s => some s
    | _ => none
  let data ← pointerData m (← ownerType m src)
  guard (metadata.all (· == data))
  return src

/-- Follow representations that retain a pointer's data address.
    Permission for reading or writing the resulting storage remains
    a separate caller obligation. Never follow an integer cast. -/
def pointerSource (m : Rust.MIR.Function) (dst : TyId) (rv : Rvalue) : Option Place := do
  match rv with
  | .BinaryOp .Offset op off =>
    let .raw .. ← m.types[dst]? | none
    guard (callOperandType m op == some dst)
    let some (.int w) := (callOperandType m off).bind (m.types[·]?) | none
    guard (w matches .isize | .usize)
    match op with
    | .Copy p | .Move p => return p
    | _ => none
  | .RawPtr _ ⟨i,#[.Deref]⟩ =>
    let .raw _ t ← m.types[← m.body.locals[i]?]? | none
    let .raw _ u ← m.types[dst]? | none
    guard (t == u)
    return ⟨i,#[]⟩
  | .Cast kind op t =>
    guard (t == dst)
    let p ← match op with
      | .Copy p | .Move p => some p
      | _ => none
    let fromTy ← ownerType m p
    let a ← m.types[fromTy]?
    let b ← m.types[t]?
    match kind,a,b with
    | .PtrToPtr,.raw ..,.raw .. => return p
    | .Transmute,.raw ..,.boxed _
    | .Transmute,.boxed _,.boxed _
    | .PointerCoercion .Unsize _,.boxed _,.boxed _ => return p
    | .Transmute,_,_ =>
      let (_,srcElem) ← representation m fromTy
      let (_,dstElem) ← representation m t
      -- A wide wrapper must preserve both the slice and its metadata.
      if let some (.slice _) := m.types[srcElem]? then
        guard (srcElem == dstElem)
        return p
      dataPlace m dst rv
    | .BoxDerefTransmute,_,.raw _ elem =>
      guard (headerPointee m fromTy == some elem)
      return p
    | _,_,_ => dataPlace m dst rv
  | _ => dataPlace m dst rv

/-- A round trip through a private reference keeps the
    original data provider. Check the unique definition, its only use,
    and the identical pointee on all three registers. Only storage
    markers for other locals may separate the two operations. The intermediate
    reborrow still has to be checked in the ordinary loan trace. -/
def throughReference (m : Rust.MIR.Function) (dst tmp : LocalId) : Option Place := do
  guard (tmp > m.body.argumentCount && tmp != dst)
  let .ref .Mut t ← m.types[← m.body.locals[tmp]?]? | none
  let ty ← m.body.locals[dst]?
  guard (m.types[ty]? == some (.raw .Mut t))
  let mut fromPlace := none
  let occurs := PlaceUse.mentions tmp
  for b in m.body.basicBlocks do
    guard (avoidsTerm occurs b.terminator.kind)
    let mut pending := false
    for st in b.statements do
      if pending then
        match st.kind with
        | .StorageLive j | .StorageDead j =>
          guard (j != tmp)
          continue
        | _ => pure ()
        let .Assign ⟨i,#[]⟩ (.RawPtr .Mut ⟨j,#[.Deref]⟩) := st.kind | none
        guard (i == dst && j == tmp)
        pending := false
        continue
      let site := statementSite st.kind
      unless (site.uses ++ site.diagnosticUses).any occurs do continue
      match st.kind with
      | .StorageLive _ | .StorageDead _ => pure ()
      | .Assign ⟨j,#[]⟩ (.Ref _ (.Mut .Default) ⟨i,#[.Deref]⟩) =>
        guard (j == tmp && i != dst && fromPlace.isNone && m.body.locals[i]? == some ty)
        fromPlace := some (Place.mk i #[])
        pending := true
      | _ => none
    guard (!pending)
  fromPlace

/-- Require one whole definition. In a product, collect every field
    update for separate validation. Indirect writes affect the cell.
    Do not infer exclusive access from the pointer type alone. -/
def provider (m : Rust.MIR.Function) (i : LocalId) : Option Provider := do
  guard (i != 0)
  let mut origin := if i ≤ m.body.argumentCount then some Provider.parameter else none
  let mut updates : List (Nat × Place) := []
  for b in m.body.basicBlocks do
    for st in b.statements do
      match st.kind with
      | .Assign p value =>
        if p.localId == i && p.projection[0]? != some .Deref && !p.projection.isEmpty then
          let #[.Field j t] := p.projection | none
          let ty ← m.types[← m.body.locals[i]?]?
          guard (layoutField ty 0 j == some t)
          let src ← match value with
            | .Use (.Copy src) _ | .Use (.Move src) _ => pure src
            | _ => none
          guard (ownerType m src == some t)
          updates := (j,src) :: updates
        else if p.localId == i && p.projection.isEmpty then
          guard origin.isNone
          match value with
          | .Use (.Copy src) _ | .Use (.Move src) _ | .CopyForDeref src =>
            origin := some (.load src)
          | .ThreadLocalRef _ | .Use (.Constant ⟨_,_,.Val (.Scalar (.Ptr (.Allocation ..))) _⟩) _ =>
            origin := some .external
          | .Aggregate (.Adt _ _ _ _ none) fields | .Aggregate .Tuple fields =>
            let .aggregate kind ts ← m.types[← m.body.locals[i]?]? | none
            let tag := match value with
              | .Aggregate (.Adt _ k _ _ none) _ => k
              | _ => 0
            let arities ← match kind with
              | .adt _ ns | .tagged _ ns .. => some ns
              | .tuple n => some [n]
              | .option => some [0,1]
              | .result => some [1,1]
              | _ => none
            guard (arities.sum == ts.length && arities[tag]? == some fields.size)
            origin := some (.product fields [] (if arities.length == 1 then none else some tag))
          | .Ref _ (.Mut .Default) ⟨j,#[.Deref]⟩ =>
            let .raw .Mut t ← m.types[← m.body.locals[j]?]? | none
            let .ref .Mut u ← m.types[← m.body.locals[i]?]? | none
            guard (t == u && j > m.body.argumentCount)
            origin := some (.borrowed j)
          | .RawPtr .Mut ⟨j,#[.Deref]⟩ =>
            let ty ← m.body.locals[i]?
            origin := some (.load (← pointerSource m ty value <|> throughReference m i j))
          | _ => origin := some (.load (← pointerSource m (← m.body.locals[i]?) value))
        match value with
        | .Ref _ _ q | .Reborrow _ _ q | .RawPtr _ q =>
          guard (q.localId != i || q.projection[0]? == some .Deref)
        | _ => pure ()
      | .SetDiscriminant p _ => guard (p.localId != i || p.projection[0]? == some .Deref)
      | .Intrinsic (.CopyNonOverlapping _) => none
      | _ => pure ()
    match b.terminator.kind with
    | .Call _ _ p .. =>
      if p.localId == i then
        guard (p.projection.isEmpty && origin.isNone)
        origin := some .external
    | .InlineAsm .. | .Yield .. => none
    | _ => pure ()
  if updates.isEmpty then return ← origin
  let .product fields _ none ← origin | none
  return .product fields updates none

/-- Every update of the selected component must be a derivation from
    that very component. Closing a cycle supplies no new provider.
    A whole initializer, checked separately, is always required. -/
def fromComponent (m : Rust.MIR.Function) (target : Place) : Nat → Place → Bool
  | 0,_ => false
  | fuel+1,p =>
    if p == target then true
    else if p.projection.isEmpty then
      match provider m p.localId with
      | some (.load q) => fromComponent m target fuel q
      | _ => false
    else false

structure Provenance where
  lender : Option Flow.Slot
  varying : Bool := false

/-- Trace a single data component through fixed loads and product
    construction. Select the actual initializer of the requested field.
    A parameter needs an unambiguous projected component path. For a
    provider result the address itself is an explicit assumption. -/
def traceData (m : Rust.MIR.Function) :
    Nat → LocalId → List ProjectionElem → Option Provenance
  | 0,_,_ => none
  | fuel+1,i,path => do
    match ← provider m i with
    | .parameter =>
      guard (path.all fun q => q matches .Field .. | .Deref)
      let ([],slot) ← projectPlace m ⟨i,path.toArray⟩ | none
      return {lender := some slot}
    | .external => return {lender := none}
    | .load p =>
      guard (p.projection.all fun q => q matches .Field .. | .Deref | .Downcast ..)
      -- A moved Box header and the Box carry the same data address.
      if let #[.Field 0 h] := p.projection then
        if let some (.boxed e) := m.body.locals[p.localId]?.bind (m.types[·]?) then
          guard (headerPointee m h == some e)
          return ← traceData m fuel p.localId path
      let _ ← ownerType m p
      traceData m fuel p.localId (p.projection.toList ++ path)
    | .borrowed raw =>
      -- This grant concerns a distinct data pointer stored in an
      -- element of an external region. The load must still cross the
      -- mutable loan of the element. Do not turn the address of the
      -- loan itself into a new, independently usable permission.
      let .Deref :: fields := path | none
      guard (!fields.isEmpty && fields.all fun q => q matches .Field ..)
      let t ← ownerType m ⟨i,path.toArray⟩
      let _ ← pointerData m t
      -- Wrapper fields may encode the pointer as const. The separate
      -- caller contract supplies access, including any exclusivity.
      guard (m.types[t]? matches some (.raw .Mut _) | some (.aggregate (.adt _ [1]) [_]))
      let parent ← traceData m fuel raw []
      guard (parent.varying && parent.lender.isNone)
      return {lender := none, varying := true}
    | .product fields updates tag =>
      let suffix ← match tag,path with
        | none,_ => some path
        | some k,.Downcast _ v :: rest => if k == v then some rest else none
        | _,_ => none
      let .Field j t :: rest := suffix | none
      let ty ← m.types[← m.body.locals[i]?]?
      guard (layoutField ty (tag.getD 0) j == some t)
      let op ← fields[j]?
      let p ← match op with
        | .Move p | .Copy p => some p
        | _ => none
      guard (ownerType m p == some t &&
        p.projection.all (fun q => q matches .Field .. | .Deref | .Downcast ..))
      let seed ← traceData m fuel p.localId (p.projection.toList ++ rest)
      let writes := updates.filter (·.1 == j)
      if writes.isEmpty then return seed
      guard (rest.isEmpty && (pointerData m t).isSome)
      guard (writes.all fun (_,src) => fromComponent m ⟨i,#[.Field j t]⟩ fuel src)
      return {seed with varying := true}

def lender (m : Rust.MIR.Function) (fuel : Nat) (i : LocalId) : Option (Option Flow.Slot) := do
  let origin ← traceData m fuel i []
  guard (!origin.varying)
  return origin.lender

def request (m : Rust.MIR.Function) (u : PlaceUse) : Option (LocalId × Bool) := do
  let i ← rawBase m u
  let cap ← match u with
    | .borrow _ (.Mut _) _ | .reborrow _ .Mut _ | .write _ | .writeDiscriminant .. | .drop _ =>
      some true
    | .borrow _ .Shared _ | .reborrow _ .Not _ | .copy _ | .copyForDeref _ | .discriminant _ =>
      some false
    | _ => none
  return (i,cap)

/-- A varying address can only issue direct loans of the whole
    element. All elements share one conflict domain. A subfield
    access or an untracked write cannot reuse that permission. -/
def wholeLoan (m : Rust.MIR.Function) (i : LocalId) (u : PlaceUse) : Bool :=
  if rawBase m u != some i then true
  else match u with
    | .borrow _ _ ⟨_,#[.Deref]⟩ | .reborrow _ _ ⟨_,#[.Deref]⟩ => true
    | _ => false

structure Profile where
  bindings : Flow.AddressBindings := []
  ranges : List Rattle.Language.Local := []

/-- A proposal is a caller obligation. The pointer provider must
    establish both the stable identity of this cell and its access
    permission. The typing derivation still needs the corresponding
    share at every access. Ordinary reborrows retain their loan keys. -/
def profile (m : Rust.MIR.Function) : Profile := Id.run do
  unless m.types.any (· matches .raw ..) do return {}
  let uses := m.body.basicBlocks.toList.flatMap fun block =>
    let sites := block.statements.toList.map (statementSite ·.kind) ++ [terminatorSite block.terminator.kind]
    sites.flatMap fun site => site.uses ++ site.diagnosticUses
  let requested := uses.filterMap (request m)
  let entries := (requested.map Prod.fst).eraseDups.filterMap fun i => do
    let .raw mode elem ← m.types[← m.body.locals[i]?]? | none
    guard ((projectedStatic m i).isNone && (boxOwner m i elem).isNone &&
      (BoxBorrow.checkedOwner m i elem).isNone && (BoxBorrow.capture m (m.body.locals.size+1) i).isNone)
    let cap := requested.contains (i,true)
    guard (!cap || (mode matches .Mut))
    let fields ← shape m m.types.size elem
    let origin ← traceData m (m.body.locals.size+1) i []
    let bound := origin.lender
    let name := register m i
    if origin.varying then
      guard (i > m.body.argumentCount && bound.isNone && fields.isEmpty && uses.all (wholeLoan m i))
    -- Every potentially active reference has an independent origin.
    -- The borrow proof transfers these paths only under a reborrow.
    let children : Flow.AddressBindings := fields.map fun c =>
      let path := Rattle.Typing.Side.behind :: c.path
      ((name,path),c.mutable,bound.map fun (j,pre) => (j,pre ++ path))
    return (((name,[]),cap,bound) :: children,if origin.varying then [name] else [])
  return ⟨entries.flatMap Prod.fst,entries.flatMap Prod.snd⟩

def propose (m : Rust.MIR.Function) : Flow.AddressBindings :=
  (profile m).bindings

/-- Require a stable, exclusively supplied input pointer whose only
    value uses inspect its address. Its referent can then be tracked as
    ordinary borrowed storage for the whole frame. This does not apply
    to a local pointer or to one copied into a call or another binding. -/
def borrowedInput (m : Rust.MIR.Function) (bindings : Flow.AddressBindings)
    (slot : Flow.Slot) : Option (LocalId × TyId) := do
  let (r,[]) := slot | none
  guard (r < m.body.argumentCount)
  let [(true,some bound)] := bindings.filterMap fun (s,entry) =>
    if s == slot then some entry else none | none
  guard (bound == slot)
  let i := Rust.MIR.sourceLocal m.body.argumentCount r
  let .raw .Mut t ← m.types[← m.body.locals[i]?]? | none
  let exposed := fun u : PlaceUse => u.mentions i &&
    (u.place.localId != i || u.place.projection[0]? != some .Deref || (u matches .rawAddress ..))
  let mut store := false
  for b in m.body.basicBlocks do
    guard (avoidsTerm exposed b.terminator.kind)
    for st in b.statements do
      if let .Assign ⟨j,#[]⟩ (.Cast .PtrToPtr (.Copy ⟨k,#[]⟩) _) := st.kind then
        if k == i && addressBitsOnly m j then continue
      let site := statementSite st.kind
      guard (!(site.uses ++ site.diagnosticUses).any exposed)
      if let .Assign p _ := st.kind then
        if p.localId == i then
          let (_,path) ← slotOf m p
          if bindings.any (fun ((j,q),_) => j == r && path.isPrefixOf q) then store := true
  guard store
  return (i,t)

/-- Keep the emitted raw ABI. In the loan projection alone, require a
    complete origin transfer at every reference-bearing overwrite. -/
def borrowInputs (m : Rust.MIR.Function) (bindings : Flow.AddressBindings) : Rust.MIR.Function := Id.run do
  let mut types := m.types
  let mut locals := m.body.locals
  for (slot,cap,_) in bindings do
    unless cap && slot.2.isEmpty do continue
    let some (i,t) := borrowedInput m bindings slot | continue
    locals := locals.set! i types.size
    types := types.push (.ref .Mut t)
  return {m with types,body := {m.body with locals}}

end Rust.Translation.Projection.AddressBindings
