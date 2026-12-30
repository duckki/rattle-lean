-- Local: Expose the extra site contracts used for conditional caller proofs.
module

public import Rust.Translation.Projection.Caller

@[expose] public section
namespace Rust.Translation.Import
open Rust.Borrow.Places Rust.Borrow.Flow

/-- A site contract applies to every target at this block. On both exits
    the callee preserves the origins of references in reachable storage,
    except for the explicitly emptied receiver on normal return.
    No borrowed input escapes except via the listed result components. -/
structure Obligation where
  directType : Option Nat
  returns : List (Slot × Path)
  statics : List Path
  fresh : List Path
  inactive : List Path
  families : List (Path × Family.Key)
  views : List (Slot × List (Path × Path))
  extract : Option Slot := none
deriving DecidableEq

def Obligation.summary (o : Obligation) : CallSummary :=
  {returns := o.returns, statics := o.statics, fresh := o.fresh, extract := o.extract,
   inactive := o.inactive, families := o.families
   views := o.views.map fun (src,paths) => {source := src, returns := paths}}

/-- A shape is only a candidate for an assumption. It cannot establish
    callee behavior. Without a reference result, promise preservation and
    no escape. Otherwise consider a uniquely matching argument or referent
    with exactly the same declared type and component paths as the result. -/
def obligation (src : Rust.MIR.Function) (info : BorrowInfo) (p : PendingCall) :
    Option Obligation := do
  let block ← src.body.basicBlocks[p.block]?
  if p.assembly then
    let .InlineAsm asm := block.terminator.kind | none
    guard ((Projection.assemblyOperands asm).isSome && p.shape.scalar && p.directType.isNone)
    return ⟨none,[],[],[],[],[],[],none⟩
  let .Call _ args dst _ .. := block.terminator.kind | none
  if p.shape.results.isEmpty then return ⟨p.directType,[],[],[],[],[],[],none⟩
  let out ← Projection.callOperandType src (.Copy dst)
  let mut candidates : List Slot := []
  for arg in args, i in [:args.size] do
    let some ty := Projection.callOperandType src arg.operand | continue
    let some actual := inputSlot src info.indices arg.operand | continue
    let some fields := belowSlot src actual info.indices | continue
    if ty == out && fields == p.shape.results then
      candidates := (i,[]) :: candidates
    if let some (.ref _ target) := src.types[ty]? then
      if target == out && fields == [] :: p.shape.results.map (fun q => .behind :: q) then
        candidates := (i,[.behind]) :: candidates
  let [(i,fromPath)] := candidates | none
  -- Sharing a reference to an opaque value can erase the exclusive
  -- family behind it. The paths still agree in that case. Compare the
  -- two actual component layouts before promising a direct transfer.
  let actual ← inputSlot src info.indices (← args[i]?).operand
  let dest := p.shape.destination
  let slots ← registerShape src actual.1 info.indices
  let results ← registerShape src dest.1 info.indices
  for q in p.shape.results do
    let a ← slots.find? (·.path == actual.2 ++ fromPath ++ q)
    let b ← results.find? (·.path == dest.2 ++ q)
    guard (a.mutable == b.mutable && a.family == b.family)
  return ⟨p.directType,p.shape.results.map fun q => ((i,fromPath ++ q),q),[],[],[],[],[],none⟩

/-- Preserve the formal argument number even when constants or index
    expressions have different numbers of input events. -/
def formalComponents (src : Rust.MIR.Function) (info : BorrowInfo)
    (args : Array Miri.MIR.SpannedOperand) : Option (List (Slot × Component)) := do
  let mut fields := []
  for arg in args, i in [:args.size] do
    if let .Constant op := arg.operand then
      if let some paths := staticPaths src info op then
        let layout := (Projection.callOperandType src arg.operand).bind
          (shapeWith info.indices src src.types.size)
        for q in paths do
          let ty := layout.bind fun cs => (cs.find? (·.path == q)).bind (·.referenceType)
          fields := ((i,q),⟨q,false,[],none,ty⟩) :: fields
      continue
    let actual ← inputSlot src info.indices arg.operand
    for c in ← registerShape src actual.1 info.indices do
      if let some field := c.relative actual.2 then
        fields := ((i,field.path),field) :: fields
  return fields.reverse

def marker (src : Rust.MIR.Function) (c : Component) : Bool :=
  c.family.any fun (i,_) => src.types[i]? == some .borrowMarker

/-- A contract may transfer the enclosing borrow if every other candidate
    lies behind it. Separate arguments and siblings remain distinct. -/
def enclosingSources (xs : List (Slot × Component)) : List (Slot × Component) :=
  match xs.find? fun ((i,p),_) => xs.all fun ((j,q),_) =>
      i == j && (p == q || (p ++ [Rattle.Typing.Side.behind]).isPrefixOf q) with
  | some x => [x]
  | none => xs

/-- For a borrowed holder with one declared shared child, the outer
    lender can bound the returned view while the stored lender supplies
    references behind it. A returned copy can also come from that child
    if its declared type uniquely matches. The provider must establish
    the indicated dependencies, including independence of the transient
    holder for each transferred child. Erased types cannot select it. -/
def sharedSources (out : Component) (xs : List (Slot × Component)) : List (Slot × Component) :=
  let broad := enclosingSources xs
  if out.mutable || out.family.isSome ||
      out.referenceType.isNone || xs.any (fun x => x.2.referenceType.isNone) then broad
  else if let [(s,outer)] := broad then
    match xs.filter (fun x => x.1 != s) with
    | [(t,inner)] =>
      if out.path.contains .behind ||
          (inner.referenceType == out.referenceType && outer.referenceType != out.referenceType)
      then [(t,inner)] else broad
    | _ => broad
  else
    match xs.filter (fun x => x.2.referenceType == out.referenceType) with
    | [x] => [x]
    | _ => broad

/-- Derive the receiver projection from a nested result. Every nested
    reference under this result must preserve the same relative suffix.
    The view checker verifies all intervening pointer traversals. -/
def receiverProjection (src : Slot) (dst : Path) (links : List (Slot × Path)) : Option Path := do
  let fromRoot := src.2 ++ [Rattle.Typing.Side.behind]
  let toRoot := dst ++ [Rattle.Typing.Side.behind]
  let children := links.filter fun (_,p) => toRoot.isPrefixOf p
  let some ((_,q),p) := children.head? | none
  let tail := p.length - toRoot.length
  let projection := (q.drop fromRoot.length).take (q.length - fromRoot.length - tail)
  guard (!projection.isEmpty)
  guard (children.all fun ((i,q),p) =>
    i == src.1 && q == fromRoot ++ projection ++ p.drop toRoot.length)
  return projection

/-- Infer conditional component transfers across changes of container. A
    shared result may have alternative input origins. The flow checker
    requires these to agree in the actual environment. Never guess between
    exclusive sources. For a shared view of an exclusive input, require
    the flow check to validate a reborrow. Independently supplied families
    need an explicit contract indexed by their declaration and suffixes.
    For an opaque result with no matching input declaration, this also
    requires independence of every borrowed input, including hidden
    lifetime dependencies. The provider must establish that condition. -/
def componentObligation (src : Rust.MIR.Function) (info : BorrowInfo) (p : PendingCall) :
    Option Obligation := do
  guard (!p.assembly && !p.shape.results.isEmpty)
  let block ← src.body.basicBlocks[p.block]?
  let .Call _ args _ _ .. := block.terminator.kind | none
  let inputs ← formalComponents src info args
  let dest := p.shape.destination
  let layout ← registerShape src dest.1 info.indices
  let mut used : List Slot := []
  let mut links := []
  let mut statics := []
  let mut fresh := []
  let mut inactive := []
  let mut families := []
  let mut views : List (Slot × List (Path × Path)) := []
  let mut receivers : List (Slot × Path × Bool) := []
  -- A conditional argument may contain no lender on a particular
  -- path. If the local provider suggests a constant result, require
  -- independence from every input instead of borrowing absent fields.
  if p.shape.results == [[]] && inputs.any (fun (_,c) => !c.variants.isEmpty) &&
      inputs.all (fun (_,c) => !c.mutable && c.family.isNone) &&
      p.directType.any info.programResult then
    let out ← layout.find? (·.path == dest.2)
    if !out.mutable && out.family.isNone &&
        out.referenceType.any (fun t => src.types[t]? matches some (.ref .Not _)) then
      return ⟨p.directType,[],[[]],[],[],[],[],none⟩
  let stored := inputs.filter fun (_,c) => !marker src c
  for q in p.shape.results do
    let out ← layout.find? (·.path == dest.2 ++ q)
    -- A marker holds no reference. The contract must cover every
    -- lifetime dependency carried by raw pointers in its container.
    if marker src out then
      inactive := q :: inactive
      continue
    if stored.isEmpty then
      if let some key := out.family then
        guard (out.mutable && key.2.2.2)
        families := (q,key) :: families
      else if out.mutable then fresh := q :: fresh else statics := q :: statics
      continue
    let candidates := stored.filter fun (s,c) =>
      c.mutable == out.mutable && c.family == out.family && !used.contains s
    if candidates.isEmpty then
      if let some key := out.family then
        -- Distinct opaque type slots cannot justify a transfer. Require
        -- the provider to supply this entire family. A matching source
        -- that has already been consumed cannot justify another result.
        guard (out.mutable && key.2.2.2 && src.types[key.1]? == some .borrowFamily &&
          !stored.any (fun (_,c) => c.family == some key))
        families := (q,key) :: families
        continue
      guard (!out.mutable && out.family.isNone)
      -- When all possible lenders are behind one exclusive receiver,
      -- a shared view can be bounded by that receiver. Its alternatives
      -- remain protected for the duration of the loan. This does not
      -- authorize returning an exclusive descendant alongside the view.
      let [(s,c)] := enclosingSources stored | none
      guard (c.mutable && c.family.isNone && used.isEmpty)
      views := [(s,(q,[]) :: (views.lookup s).getD [])]
      continue
    let constrained := out.mutable || out.family.isSome
    -- A returned exclusive receiver can carry its own nested references.
    -- Require a transfer of the enclosing loan itself. Resolve each
    -- descendant separately and never reuse a transferred source.
    let receiver := out.mutable && out.family.isNone && !q.contains Rattle.Typing.Side.behind &&
      p.shape.results.any (fun r => (q ++ [Rattle.Typing.Side.behind]).isPrefixOf r)
    let sources := if constrained then
        if receiver then enclosingSources candidates else candidates
      else sharedSources out candidates
    if constrained then
      let [s] := sources.map Prod.fst | none
      guard views.isEmpty
      if receiver then receivers := (s,q,candidates.length > 1) :: receivers
      used := s :: used
    for (s,_) in sources do links := (s,q) :: links
  -- A unique receiver can still denote a proper subobject. Recover
  -- the projection from its children even if they are opaque families
  -- with different types from the receiver itself.
  for (s,q,ambiguous) in receivers do
    if let some projection := receiverProjection s q links then
      links := links.erase (s,q)
      views := (s,[(q,projection)]) :: views
    else guard (!ambiguous)
  return ⟨p.directType,links.reverse,statics.reverse,fresh.reverse,inactive.reverse,families.reverse,
    views.map fun (s,ps) => (s,ps.reverse),none⟩

/-- Decode a field number after the product's variant prefix. -/
def productIndex : Path → Option (Nat × Path)
  | .left :: xs => some (0,xs)
  | .right :: xs => (productIndex xs).map fun (i,rest) => (i+1,rest)
  | _ => none

/-- Read the declared type at a product-field path. Never search through
    a pointer, a variant payload, a union or a saved suspension slot. -/
def productType (src : Rust.MIR.Function) : Nat → Nat → Path → Option Nat
  | _,ty,[] => some ty
  | fuel+1,ty,.left :: rest => do
    if let some (.array elem count) := src.types[ty]? then
      let .left :: indices := rest | none
      let (i,tail) ← productIndex indices
      guard (i < count && fixedIndices src)
      return ← productType src fuel elem tail
    let (i,tail) ← productIndex rest
    let .aggregate kind fields ← src.types[ty]? | none
    match kind with
    | .tuple n | .closure _ n _ | .adt _ [n] | .tagged _ [n] .. =>
      guard (n = fields.length)
    | .frame _ n _ => guard (0 < i ∧ i ≤ n)
    | _ => none
    productType src fuel (← fields[i]?) tail
  | _,_,_ => none

/-- Look for a single product field containing the argument as a whole.
    All its reference components must agree at their relative offsets. -/
def embedded (src : Rust.MIR.Function) (out ty : Nat) (part : List (Slot × Component))
    (layout : List Component) (paths : List Path) : Option Path := do
  let (_,first) :: _ := part | none
  let [pre] := paths.filterMap fun q => do
    let pre := q.take (q.length - first.path.length)
    guard (!pre.isEmpty && q == pre ++ first.path)
    guard (productType src pre.length out pre == some ty)
    guard (part.all fun (_,c) =>
      layout.any fun d => d.path == pre ++ c.path && d.mutable == c.mutable &&
        d.family == c.family && d.referenceType == c.referenceType)
    return pre
    | none
  return pre

/-- Require the provider to place each argument in a distinct declared
    subobject of its result. A newly returned, unpolled frame has only
    captures. Its suspension fields are explicitly inactive. -/
def productObligation (src : Rust.MIR.Function) (info : BorrowInfo) (p : PendingCall) :
    Option Obligation := do
  guard (!p.assembly && !p.shape.results.isEmpty && p.shape.destination.2.isEmpty)
  let block ← src.body.basicBlocks[p.block]?
  let .Call _ args dest _ .. := block.terminator.kind | none
  let out ← Projection.callOperandType src (.Copy dest)
  let .aggregate kind _ ← src.types[out]? | none
  let layout ← registerShape src p.shape.destination.1 info.indices
  let inputs ← formalComponents src info args
  guard (!inputs.isEmpty && !inputs.any fun (_,x) => marker src x)
  let mut links := []
  for arg in args, i in [:args.size] do
    let part := inputs.filter fun (s,_) => s.1 == i
    if part.isEmpty then continue
    let ty ← Projection.callOperandType src arg.operand
    let pre ← embedded src out ty part layout p.shape.results
    for (s,c) in part do links := (s,pre ++ c.path) :: links
  let assigned := links.map Prod.snd
  guard (assigned.Nodup ∧ assigned.all p.shape.results.contains)
  let inactive := p.shape.results.filter (!assigned.contains ·)
  if !inactive.isEmpty then
    let .frame _ n states := kind | none
    guard (args.size == n && inactive.all fun q =>
      (savedAt n (Rust.MIR.savedCount states) q).any fun i =>
        layout.any fun d => d.path == q && d.variants.contains (field (n + 1 + i)))
  return ⟨p.directType,links.reverse,[],[],inactive,[],[],none⟩


/-- A provider may create a reference to a new aggregate whose nested
    references all denote program-lifetime storage. This is an explicit
    independence requirement for every component, even when the call
    takes borrowed inputs. It does not transfer a shared input to an
    exclusive result or choose among candidate exclusive lenders. -/
def independentReference (src : Rust.MIR.Function) (info : BorrowInfo) (p : PendingCall) :
    Option Obligation := do
  guard (!p.assembly && p.shape.results.contains [] && p.shape.results.length > 1)
  let block ← src.body.basicBlocks[p.block]?
  let .Call _ args _ _ .. := block.terminator.kind | none
  let inputs ← formalComponents src info args
  let dest := p.shape.destination
  let layout ← registerShape src dest.1 info.indices
  let outer ← layout.find? (·.path == dest.2)
  guard (outer.referenceType.isSome && outer.family.isNone)
  let fields := p.shape.results.filter (!·.isEmpty)
  for q in fields do
    let c ← layout.find? (·.path == dest.2 ++ q)
    guard (q.head? == some .behind && !c.mutable && c.family.isNone)
  if outer.mutable then
    guard (inputs.all fun (_,c) => !c.mutable && c.family.isNone)
    return ⟨p.directType,[],fields,[[]],[],[],[],none⟩
  -- A shared reference to opaque storage cannot transfer a by-value
  -- exclusive family. Require independence from all of its suffixes.
  guard (inputs.all fun (_,c) =>
    c.family.any fun key => src.types[key.1]? == some .borrowFamily)
  return ⟨p.directType,[],p.shape.results,[],[],[],[],none⟩

/-- Require transfer of a specific exclusive input field, identified
    by a local return hint and checked against the actual site's types.
    The hint cannot justify a copy, a transfer through another pointer,
    or a change in the declared reference type. -/
def fieldObligation (src : Rust.MIR.Function) (info : BorrowInfo) (p : PendingCall) :
    Option Obligation := do
  let [[]] := p.shape.results | none
  let key ← p.directType
  let field ← info.resultHint key
  guard (!field.2.contains .behind)
  let .Call _ args _ _ .. := (← src.body.basicBlocks[p.block]?).terminator.kind | none
  let slot ← inputSlot src info.indices (← args[field.1]?).operand
  guard (p.shape.inputs.any fun a => a.slot == slot && a.move)
  let input ← (← formalComponents src info args).lookup field
  let dest := p.shape.destination
  let output ← (← registerShape src dest.1 info.indices).find? (·.path == dest.2)
  guard (input.mutable && output.mutable && input.family.isNone && output.family.isNone &&
    input.referenceType.isSome && input.referenceType == output.referenceType)
  return ⟨some key,[(field,[])],[],[],[],[],[],none⟩

/-- Require views of a single consumed exclusive receiver. For several
    outputs, require disjoint parts of a slice. Their ordinal paths
    identify the pieces of the provider's partition, including any
    remaining subslice. The provider must prove this partition. -/
def viewObligation (src : Rust.MIR.Function) (info : BorrowInfo) (p : PendingCall) :
    Option Obligation := do
  guard (!p.assembly && !p.shape.results.isEmpty)
  let .Call _ args _ _ .. := (← src.body.basicBlocks[p.block]?).terminator.kind | none
  let inputs ← formalComponents src info args
  let [(s,c)] := enclosingSources inputs | none
  guard (c.mutable && c.family.isNone && !s.2.contains .behind)
  let slot ← inputSlot src info.indices (← args[s.1]?).operand
  guard (p.shape.inputs.any fun a => a.slot == slot && a.move)
  let .ref .Mut ty ← src.types[← c.referenceType]? | none
  let dest := p.shape.destination
  let layout ← registerShape src dest.1 info.indices
  -- A view through a stored reference can erase a loan-free value.
  -- The provider must establish absence of the hidden components.
  -- Include the dereference in the path so CanView checks all the
  -- intermediate loans, including their expiry and receiver bounds.
  let (nested,direct) := p.shape.results.partition (·.contains .behind)
  unless nested.isEmpty do
    let [q] := direct | none
    let root ← layout.find? (·.path == dest.2 ++ q)
    let .ref .Mut erased ← src.types[← root.referenceType]? | none
    guard (root.mutable && root.family.isNone && src.types[erased]? == some .borrowFamily)
    for path in nested do
      let out ← layout.find? (·.path == dest.2 ++ path)
      let pointee := root.path ++ [Rattle.Typing.Side.behind]
      guard (pointee.isPrefixOf out.path && out.variants.contains pointee &&
        out.family == some (erased,erased,[],true))
    let [(cell,inner)] := inputs.filter (·.1 != s) | none
    guard (cell.1 == s.1 && inner.mutable && inner.family.isNone &&
      inner.variants.isEmpty && (s.2 ++ [Rattle.Typing.Side.behind]).isPrefixOf cell.2)
    let .ref .Mut value ← src.types[← inner.referenceType]? | none
    guard (ownedOnly src value)
    let path := cell.2.drop (s.2.length + 1) ++ [Rattle.Typing.Side.behind]
    return ⟨p.directType,[],[],[],nested,[],[(s,[(q,path)])],none⟩
  let split := p.shape.results.length > 1
  let mut parts := []
  for q in direct, j in [:direct.length] do
    let out ← layout.find? (·.path == dest.2 ++ q)
    guard (out.mutable && out.family.isNone)
    let .ref .Mut t ← src.types[← out.referenceType]? | none
    if split then
      let .slice elem ← src.types[ty]? | none
      guard (t == ty || t == elem)
    parts := (q,if split then field j else []) :: parts
  return ⟨p.directType,[],[],[],[],[],[(s,parts.reverse)],none⟩

/-- A provider can construct a new family even when several arguments
    have the same opaque type. Require independent ownership of all
    returned suffixes, with no forwarding or reuse of an input. Restrict
    this proposal to consumed owners, or the element families of a
    slice view whose exclusive receiver supplies the outer lifetime. -/
def familyObligation (src : Rust.MIR.Function) (info : BorrowInfo) (p : PendingCall) :
    Option Obligation := do
  guard (!p.assembly && !p.shape.results.isEmpty)
  let .Call _ args _ _ .. := (← src.body.basicBlocks[p.block]?).terminator.kind | none
  let inputs ← formalComponents src info args
  guard (!inputs.isEmpty && p.shape.inputs.all (·.move))
  let dst := p.shape.destination
  let layout ← registerShape src dst.1 info.indices
  let mut grants := []
  let mut views := []
  let nested := p.shape.results.any (·.contains .behind)
  if nested then
    let [(s,c)] := enclosingSources inputs | none
    guard (c.mutable && c.family.isNone && !s.2.contains .behind)
    guard (inputs.any (fun (_,a) => a.family.isSome && a.mutable))
    let root ← layout.find? (·.path == dst.2)
    let .ref .Mut owner ← src.types[← root.referenceType]? | none
    let .slice elem ← src.types[owner]? | none
    guard (src.types[elem]? == some .borrowFamily && p.shape.results.contains [])
    views := [(s,[([],[])])]
  else
    guard (inputs.all fun (s,c) => !s.2.contains .behind && c.mutable && c.family.isSome)
  for q in p.shape.results do
    if nested && q.isEmpty then continue
    let out ← layout.find? (·.path == dst.2 ++ q)
    let some key := out.family | none
    guard (out.mutable && key.2.2.2)
    if nested then
      guard (q.head? == some .behind && !inputs.any (fun (_,c) => c.family == some key))
    else
      guard (src.types[key.1]? == some .borrowFamily)
    grants := (q,key) :: grants
  guard (!grants.isEmpty)
  return ⟨p.directType,[],[],[],[],grants.reverse,views,none⟩

/-- Ask for a destructive transfer only when a mutable reference
    to an optional value is consumed and the entire option is returned.
    No operation name or compiler-specific identifier is required. -/
def extractObligation (src : Rust.MIR.Function) (info : BorrowInfo) (p : PendingCall) :
    Option Obligation := do
  let block ← src.body.basicBlocks[p.block]?
  let .Call _ #[arg] dst _ .. := block.terminator.kind | none
  let [⟨slot,true⟩] := p.shape.inputs | none
  guard (slot.2.isEmpty && !p.shape.results.isEmpty)
  let .ref .Mut target ← src.types[← Projection.callOperandType src arg.operand]? | none
  let .aggregate .option [_] ← src.types[target]? | none
  guard (Projection.callOperandType src (.Copy dst) == some target)
  let fields ← registerShape src slot.1 info.indices
  guard (fields.any fun c => c.mutable && c.path.contains .behind)
  let spec ← obligation src info p
  guard (spec.returns.all fun (s,q) => s == (0,.behind :: q))
  return {spec with extract := some (0,[])}

/-- Use a projected lifetime only to propose a provider contract. A single
    shared result can depend on the origin of a shared input or on a
    view of a moved exclusive input. The provider must justify the
    chosen dependency, including independence from the other inputs
    even when several have the same erased reference type. -/
def projectedLender (src : Rust.MIR.Function) (info : BorrowInfo) (shared : Bool) (p : PendingCall) :
    Option Obligation := do
  let i ← info.returnLender (← p.directType)
  let block ← src.body.basicBlocks[p.block]?
  let .Call _ args _ _ .. := block.terminator.kind | none
  let arg := (← args[i]?).operand
  let .ref kind _ ← src.types[← Projection.callOperandType src arg]? | none
  let slot ← inputSlot src info.indices arg
  match kind with
  | .Mut => guard (p.shape.inputs.contains ⟨slot,true⟩)
  | .Not => guard (shared && p.shape.inputs.any fun a => a.slot == slot)
  let [q] := p.shape.results | none
  guard (!q.contains .behind)
  let dest := p.shape.destination
  let fields ← registerShape src dest.1 info.indices
  let out ← fields.find? (·.path == dest.2 ++ q)
  guard (!out.mutable && out.family.isNone)
  let .ref .Not _ ← src.types[← out.referenceType]? | none
  if let .Not := kind then
    return ⟨p.directType,[((i,[]),q)],[],[],[],[],[],none⟩
  return ⟨p.directType,[],[],[],[],[],[((i,[]),[(q,[])])],none⟩

/-- Conditional transfer of a shared reference copied through the
    holder. The field must exist at the call and agree with the declared
    result type. All nested shared references in the result must also
    be valid for this source and independent of the enclosing borrow. -/
def throughHolder (src : Rust.MIR.Function) (info : BorrowInfo) (p : PendingCall) :
    Option Obligation := do
  let key ← p.directType
  let field ← info.resultHint key
  guard (field.2.contains .behind && p.shape.results.contains [])
  let .Call _ args _ _ .. := (← src.body.basicBlocks[p.block]?).terminator.kind | none
  let slot ← inputSlot src info.indices (← args[field.1]?).operand
  guard (p.shape.inputs.any fun a => a.slot == slot)
  let input ← (← formalComponents src info args).lookup field
  guard (!input.mutable && input.family.isNone && input.referenceType.isSome)
  let dest := p.shape.destination
  let shape ← registerShape src dest.1 info.indices
  for q in p.shape.results do
    let output ← shape.find? (·.path == dest.2 ++ q)
    guard (!output.mutable && output.family.isNone)
    if q.isEmpty then guard (output.referenceType == input.referenceType)
    else guard (q.head? == some .behind)
  return ⟨some key,p.shape.results.map (field,·),[],[],[],[],[],none⟩

def lenderObligation (src : Rust.MIR.Function) (info : BorrowInfo) :=
  projectedLender src info false

/-- Returning the contents of a borrowed product can expose a
    mutable reference behind the receiver. In that case require the
    projection as a view and retain the nested component positions.
    Moving an entire optional payload has its own destructive contract. -/
def matchedObligation (src : Rust.MIR.Function) (info : BorrowInfo) (p : PendingCall) :
    Option Obligation := do
  let direct ← obligation src info p
  if direct.returns.any (fun (s,q) => s.2 == .behind :: q && !q.contains .behind) then
    if let some projected := componentObligation src info p then
      if projected.views.any (fun (_,ps) => ps.any (fun (_,path) => path.contains .behind)) then
        return projected
  return direct

/-- A shared borrow can expose the lifetime carried by a hidden
    reference in a product. Follow the actual type slots up to the
    borrow, then down to the marker. No raw pointer access follows. -/
def hiddenReference (src : Rust.MIR.Function) (info : BorrowInfo) (ty : Nat)
    (c : Component) : Option Nat := do
  guard (!c.mutable && c.family.isNone && c.referenceType.isNone)
  let [pre] := c.variants | none
  guard (c.path == pre ++ field 1)
  let holder := pre.takeWhile (· != Rattle.Typing.Side.behind)
  guard (holder.length < pre.length)
  let t ← productType src holder.length ty holder
  let .ref .Not elem ← src.types[t]? | none
  let path := pre.drop (holder.length + 1)
  let marker ← productType src path.length elem path
  guard (src.types[marker]? == some .borrowMarker)
  let ref ← info.markerPayload marker
  let .ref .Not _ ← src.types[ref]? | none
  return ref

/-- Propose explicit transfers of hidden shared lifetimes. A view
    through a borrowed holder can use its stored lifetimes for the
    references behind the view. A conditional payload passed through
    unchanged may also be supplied by another argument. Keep every
    matching alternative and require the provider to justify the
    dependency independently of each temporary holder. -/
def hiddenTransfers (src : Rust.MIR.Function) (info : BorrowInfo) (p : PendingCall)
    (base : Obligation) : Option Obligation := do
  guard (!base.returns.isEmpty && base.views.isEmpty && base.extract.isNone &&
    src.types.toList.contains .borrowMarker)
  let .Call _ args _ _ .. := (← src.body.basicBlocks[p.block]?).terminator.kind | none
  let fields ← formalComponents src info args
  let hidden := fields.filterMap fun (s,c) => do
    let ty ← Projection.callOperandType src (← args[s.1]?).operand
    return (s,← hiddenReference src info ty c)
  guard (!hidden.isEmpty)
  let dest := p.shape.destination
  let layout ← registerShape src dest.1 info.indices
  let mut links := []
  for (s,q) in base.returns do
    let out ← layout.find? (·.path == dest.2 ++ q)
    let input ← fields.lookup s
    let matchesType := hidden.filter fun (_,t) => out.referenceType == some t
    if !out.mutable && !input.mutable && !matchesType.isEmpty then
      let root := q.takeWhile (· != Rattle.Typing.Side.behind)
      if root.length < q.length && base.returns.contains (s,root) then
        let descendants := matchesType.filter fun ((i,path),_) =>
          i == s.1 && (s.2 ++ [Rattle.Typing.Side.behind]).isPrefixOf path
        if !descendants.isEmpty then
          for (t,_) in descendants do links := (t,q) :: links
          continue
      if !out.variants.isEmpty && !input.variants.isEmpty &&
          input.referenceType == out.referenceType then
        for (t,_) in matchesType do
          if t.1 != s.1 then links := (t,q) :: links
    links := (s,q) :: links
  return {base with returns := links.reverse.eraseDups}

def siteObligation (src : Rust.MIR.Function) (info : BorrowInfo) (p : PendingCall) :
    Option Obligation :=
  extractObligation src info p <|> lenderObligation src info p <|> matchedObligation src info p <|> (do
    let old := componentObligation src info p
    if let some o := old then
      if (o.returns.map Prod.snd).Nodup then return o
    productObligation src info p <|> old) <|> independentReference src info p <|>
    fieldObligation src info p <|> viewObligation src info p <|> familyObligation src info p

/-- Check a product path that may pass through shared references.
    Each dereference must name a declared shared reference. -/
def sharedPathType (src : Rust.MIR.Function) : Nat → Nat → Path → Option Nat
  | _,ty,[] => some ty
  | 0,_,_ => none
  | fuel+1,ty,.behind :: rest => do
    let .ref .Not elem ← src.types[ty]? | none
    sharedPathType src fuel elem rest
  | fuel+1,ty,path => do
    let part := path.takeWhile (· != Rattle.Typing.Side.behind)
    let next ← productType src part.length ty part
    sharedPathType src fuel next (path.drop part.length)

/-- A provider can lend a view into a product without shortening the
    lifetimes of the references stored inside it. Find a unique prefix
    with the declared referent type and match every relative component.
    Keep the outer loan for the view itself. The provider must establish
    the individual transfers even after that loan ends. -/
def storedView (src : Rust.MIR.Function) (info : BorrowInfo) (p : PendingCall)
    (base : Obligation) : Option Obligation := do
  guard (base.views.isEmpty && base.extract.isNone && p.shape.results.contains [])
  let [s] := base.returns.filterMap fun (t,q) => if q.isEmpty then some t else none | none
  let nested := base.returns.filter (fun (_,q) => !q.isEmpty)
  let (_,first) :: _ := nested | none
  guard (nested.all fun (t,q) => t == s && q.head? == some .behind)
  let .Call _ args _ _ .. := (← src.body.basicBlocks[p.block]?).terminator.kind | none
  let inputs ← formalComponents src info args
  let root ← inputs.lookup s
  guard (!root.mutable && root.family.isNone)
  let .ref .Not owner ← src.types[← root.referenceType]? | none
  let dest := p.shape.destination
  let outputs ← registerShape src dest.1 info.indices
  let view ← outputs.find? (·.path == dest.2)
  guard (!view.mutable && view.family.isNone)
  let .ref .Not elem ← src.types[← view.referenceType]? | none
  let head := s.2 ++ [Rattle.Typing.Side.behind]
  let [pre] := inputs.filterMap fun (t,_) => do
    guard (t.1 == s.1 && head.isPrefixOf t.2)
    let pre := t.2.take (t.2.length - first.tail.length)
    guard (head.isPrefixOf pre && t.2 == pre ++ first.tail)
    let rest := pre.drop head.length
    guard (sharedPathType src rest.length owner rest == some elem)
    return pre
    | none
  let mut links := []
  for (_,q) in nested do
    let t := (s.1,pre ++ q.tail)
    let input ← inputs.lookup t
    let output ← outputs.find? (·.path == dest.2 ++ q)
    guard (!input.mutable && !output.mutable && input.family.isNone && output.family.isNone &&
      input.referenceType == output.referenceType)
    links := (t,q) :: links
  return {base with returns := (s,[]) :: links.reverse}

/-- Only a declared optional result can omit its complete payload.
    Every affected component is listed in the external contract. -/
def emptyOptionObligation (src : Rust.MIR.Function) (info : BorrowInfo) (p : PendingCall) :
    Option Obligation := do
  guard (!p.shape.results.isEmpty && info.emptyOption p.block)
  let .Call _ _ dst _ .. := (← src.body.basicBlocks[p.block]?).terminator.kind | none
  let .aggregate .option [_] ← src.types[← Projection.callOperandType src (.Copy dst)]? | none
  return ⟨p.directType,[],[],[],p.shape.results,[],[],none⟩

/-- A returned exclusive reference can designate an inline field
    of the consumed receiver. Use the callee only to propose a path.
    Check the path in the caller's own layout and request it explicitly
    from the provider, including any fixed array indices. -/
def projectedView (src : Rust.MIR.Function) (info : BorrowInfo) (p : PendingCall) :
    Option Obligation := do
  let key ← p.directType
  let (arg,.behind :: path) ← info.resultHint key | none
  guard (!path.isEmpty && !path.contains .behind && !p.assembly && p.shape.results == [[]])
  let .Call _ args _ _ .. := (← src.body.basicBlocks[p.block]?).terminator.kind | none
  let [(s,c)] ← formalComponents src info args | none
  guard (s == (arg,[]) && c.mutable && c.family.isNone)
  let slot ← inputSlot src info.indices (← args[arg]?).operand
  guard (p.shape.inputs == [⟨slot,true⟩])
  let .ref .Mut ty ← src.types[← c.referenceType]? | none
  let elem ← productType src path.length ty path
  let dest := p.shape.destination
  let layout ← registerShape src dest.1 info.indices
  let out ← layout.find? (·.path == dest.2)
  guard (out.mutable && out.family.isNone && src.types[← out.referenceType]? == some (.ref .Mut elem))
  return ⟨some key,[],[],[],[],[],[(s,[([],path)])],none⟩

/-- Retry only unresolved proofs with stronger lender contracts.
    In particular, a locally initialized marker may be absent. Keep
    the enclosing borrow when it already suffices. -/
def lenderSite (src : Rust.MIR.Function) (info : BorrowInfo) (p : PendingCall) :
    Option Obligation :=
  projectedView src info p <|> emptyOptionObligation src info p <|>
    projectedLender src info true p <|> throughHolder src info p <|> (do
    let base ← siteObligation src info p
    return (storedView src info p base <|> hiddenTransfers src info p base).getD base)

structure ConditionalCaller where
  caller : Caller
  effects : Array (Nat × Obligation)

/-- Attach the named site assumptions to the same caller that supplies
    the input rows. Keep them available for comparison in the replay. -/
def Caller.withObligations (c : Caller) (effects : Array (Nat × Obligation)) :
    ConditionalCaller :=
  let info := applySiteContracts c.root.info (effects.map fun (b,o) => (b,o.summary))
  ⟨{c with root := {c.root with info}},effects⟩

/-- Keep the complete row order available to the kernel. Both modes
    use the same resolver for scanning and for replay. -/
def obligationRowsFrom (f : Rust.MIR.Function) (base : BorrowInfo) (lenders : Bool)
    (routes : Option (Rust.MIR.Function × Families)) :=
  -- Resolve components on the same expanded receiver that generated
  -- the request. Reborrowing can introduce a new slot with a more
  -- precise view of a recursive owner. The original body still supplies
  -- the site numbers, unwind edges and formal argument positions.
  let operands := (routes.map (fun pair => pair.1.calls)).getD f.calls
  if lenders then
    let info := {base with inferredConstructor := fun t => do
      let summary ← base.inferredConstructor t
      guard (summary.inactive.isEmpty || (base.returnLender t).isNone)
      return summary}
    siteRows f info (lenderSite operands info) routes
  else siteRows f base (siteObligation operands base) routes

def obligationRows (f : Rust.MIR.Function) (base : BorrowInfo) (lenders : Bool) :=
  obligationRowsFrom f base lenders (routeInput f base.indices base.callReborrows)

def Caller.resolveSites (c : Caller) (lenders : Bool) : ConditionalCaller :=
  match c.root.projected[0]? with
  | none => ⟨c,#[]⟩
  | some f => c.withObligations ((obligationRows f c.root.info lenders).filterMap id).toArray

def Caller.conditional (c : Caller) : ConditionalCaller := c.resolveSites false

/-- Retry with explicit site contracts proposed by projected lifetimes
    or component transfers. Only a projected lifetime can reopen an
    inferred constructor with an inactive result. Other summaries
    remain intact. The replay checks the full proposed contract. -/
def Caller.withLenders (c : Caller) : ConditionalCaller := c.resolveSites true

end Rust.Translation.Import
