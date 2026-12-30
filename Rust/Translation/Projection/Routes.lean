-- Local: Preserve typed reference flow while projecting lean-miri accesses.
module

public import Rust.Translation.Projection.Layout
public import Rust.Translation.Projection.KnownCalls
public import Rust.Translation.Projection.Reborrow

@[expose] public section
namespace Rust.Translation
open Miri.MIR Borrow Borrow.Places Borrow.Flow
open Projection (Visitor sourceBlock projectBlock statePlace statementEvents)

-- Split one input into results or stored references. Each pair names
-- the target and the path within the source referent, in that order.
-- A retained source is installed whole before lending its parts.
structure CallView where
  source : Slot
  returns : List (Path × Path) := []
  installs : List (Slot × Path) := []
  retained : Option Slot := none

-- All reads precede the simultaneous updates. The caller instantiates
-- region names and supplies a contract for the actual callee.
structure CallEffects where
  requires : List (Slot × Nat) := []
  installs : List (Slot × Slot) := []
  views : List CallView := []

-- Formal slots use zero-based argument numbers. Result paths are
-- relative to the destination.
structure CallSummary extends CallEffects where
  returns : List (Slot × Path)
  -- On normal return, the consumed receiver contains no live payload.
  extract : Option Slot := none
  -- Paths of shared result components with an independent static origin.
  statics : List Path := []
  -- Each specified result is an independent exclusive allocation. Its
  -- freshness and duration are part of the external callee contract.
  fresh : List Path := []
  -- Independent exclusive ownership at all suffixes of a family.
  families : List (Path × Family.Key) := []
  -- Reference components absent on this result variant.
  inactive : List Path := []
  -- The default contract preserves reference origins on unwind.
  unwind : Option CallEffects := none

def CallSummary.fromEffects (effects : CallEffects) : CallSummary :=
  {effects with returns := []}

-- The fields describe the dropped place as formal operand zero.
-- Without a separate unwind effect, the same effects hold on every exit.
structure DropSummary where
  normal : CallEffects
  unwind : Option CallEffects := none

/-- Return the previous contents of the first argument and put the
    second argument in its place. Both obligations use the same row. -/
def CallSummary.replace : CallSummary where
  returns := [((0,[.behind]),[])]
  installs := [((1,[]),(0,[.behind]))]

/-- Exchange the two pointees while keeping the argument roots distinct. -/
def CallSummary.swap : CallSummary where
  returns := []
  installs := [((1,[.behind]),(0,[.behind])),((0,[.behind]),(1,[.behind]))]

structure BorrowInfo where
  staticDomain : StaticDomain := {}
  addressBindings : Flow.AddressBindings := []
  addressRanges : List Rattle.Language.Local := []
  resultAddresses : List Flow.Slot := []
  -- Metadata for otherwise opaque unsized tails. This can only add a
  -- whole-referent loan alongside the precise component access.
  wideTail : TyId → Bool := fun _ => false
  indices : SliceIndices := .whole
  regions : Flow.Regions := {}
  call : BasicBlockId → DefId → Option CallSummary := fun _ _ => none
  -- Compiler type slots distinguish different instances of the same definition.
  knownCall : TyId → Option KnownCallEffect := fun _ => none
  localSummary : TyId → Option CallSummary := fun _ => none
  inferredConstructor : TyId → Option CallSummary := fun _ => none
  -- A candidate for an explicit transfer obligation. This hint cannot
  -- resolve a site or authorize an access on its own.
  resultHint : TyId → Option Slot := fun _ => none
  -- Suggest independence from conditional inputs. The provider must
  -- still establish a program-lifetime result at the actual site.
  programResult : TyId → Bool := fun _ => false
  -- The declared shared payload of a zero-sized marker. This hint can
  -- only suggest a conditional provider contract.
  markerPayload : TyId → Option TyId := fun _ => none
  -- A candidate for an explicit contract with no optional payload.
  emptyOption : BasicBlockId → Bool := fun _ => false
  -- A candidate input lifetime for an explicit result view.
  returnLender : TyId → Option Nat := fun _ => none
  -- The contract must hold for every function pointer reaching this call site.
  indirect : BasicBlockId → Option CallSummary := fun _ => none
  -- Independent of a function pointer contract, even for scalar operands.
  assembly : BasicBlockId → Option CallSummary := fun _ => none
  method : BasicBlockId → Nat → Nat → Option CallSummary := fun _ _ _ => none
  dropEffects : BasicBlockId → Option DropSummary := fun _ => none
  -- The owner has no observed reference components on this drop.
  -- A sibling release still requires its own disjoint provider contract.
  -- A replacing write still requires an exclusive loan on every path.
  silentDrop : BasicBlockId → Bool := fun _ => false
  -- A field is transferred immediately before the drop, and the
  -- emitted program performs no further read of the old owner.
  retireOwner : BasicBlockId → Bool := fun _ => false
  -- The release provider takes the allocation pointer by value or
  -- exclusive header loan, leaving transferred payloads unread.
  releaseAfter : BasicBlockId → Bool := fun _ => false
  immutableBytes : Nat → Option Nat := fun _ => none
  staticRef : Nat → TyId → Bool := fun _ _ => false
  closedValue : Nat → TyId → Bool := fun _ _ => false
  staticValue : Nat → TyId → Bool := fun _ _ => false
  staticTag : Nat → TyId → Path → Option Nat := fun _ _ _ => none
  emptyMutRef : Nat → TyId → Bool := fun _ _ => false
  -- Optimized MIR sometimes replaces a last-use move with Copy.
  -- This fact must come from source evidence, never from a loan witness.
  moved : BasicBlockId → Nat → Bool := fun _ _ => false
  -- Candidate blocks only. The source projection rechecks the
  -- complete assignment before introducing any loan.
  productBlocks : List BasicBlockId := []
  -- One-based statement keys where a Copy into a temporary
  -- represents an exclusive reborrow of the copied mutable reference.
  reborrows : List Nat := []
  -- Block and zero-based argument position of an implicit &mut *receiver.
  callReborrows : List (BasicBlockId × Nat) := []
  -- Global statement key (one-based) and activating call block.
  -- Optimized MIR can erase the distinction between implicit and
  -- explicit mutable borrows. Only source evidence may restore it.
  activations : List (Nat × BasicBlockId) := []
  -- Recover an activation only for an explicit compiler two-phase reservation.
  inferActivations : Bool := false

def BorrowInfo.callSummary (info : BorrowInfo) (b : BasicBlockId)
    : Rust.MIR.Callee → Option CallSummary
  | .direct id _ | .closure id _ => info.call b id
  | .method _ trait slot _ => info.method b trait slot
  | _ => none

def BorrowInfo.splitUnwind (info : BorrowInfo) (src : Rust.MIR.Function)
    (b : BasicBlockId)
    : Bool :=
  (do
    let block ← src.body.basicBlocks[b]?
    match block.terminator.kind with
    | .Drop _ _ _ _ none => (← info.dropEffects b).unwind
    | .Call (.Constant ⟨_,_,.Val .ZeroSized t⟩) _ _ (some _) .Continue .. =>
        let .fnDef callee ← src.types[t]? | none
        (← info.callSummary b callee).unwind
    | .Call _ _ _ (some _) .Continue .. => (← info.indirect b).unwind
    | _ => none).isSome

/-- A final indexed copy of an owned array can consume the enclosing
    projection. An unknown index keeps every candidate in the route.
    Do not turn a read through a borrowed pointer into a move. -/
def ownedIndex (p : Place) : Bool :=
  (p.projection.back? matches some (.Index _)) &&
    p.projection.pop.all (· matches .Field .. | .Downcast ..)

def operands (src : Rust.MIR.Function) (info : BorrowInfo) (bb offset : Nat)
    (ops : List Operand)
    : Option (List Input) := do
  let mut inputs := #[]
  for op in ops do
    match op with
    | .Constant _ | .RuntimeChecks _ => pure ()
    | .Copy p | .Move p =>
        if let some (base,lo,hi,_) := arrayRangeSlots src info.indices p then
          if op matches .Copy _ then
            guard (!info.moved bb (offset + inputs.size))
            inputs := inputs.push (Input.mk base false)
          else
            for j in [lo:hi] do
              inputs := inputs.push (Input.mk (extendSlot base (elementSlot j)) true)
          continue
        let (indices,slot) ← projectPlace src p (op matches .Copy _) info.indices
        inputs := inputs ++ indices.toArray
        let move := (op matches .Move _) || info.moved bb (offset + inputs.size)
        guard (!move || !p.projection.any (· matches .Index _) ||
          ((op matches .Copy _) && ownedIndex p && !slot.2.contains .behind))
        inputs := inputs.push (Input.mk slot move)
  return inputs.toList

/-- Bytes borrowed from immutable compiler memory carry a shared program-lifetime origin.
    Other reference constants require their own origin evidence. -/
def immutableByteReference (src : Rust.MIR.Function) (info : BorrowInfo)
    (c : ConstOperand)
    : Bool :=
  (do
    let .Val value ty := c.value
    let .ref .Not pointee ← src.types[ty]? | none
    let (allocation, limit, element) ←
      match value, ← src.types[pointee]? with
      | .Slice i n, .slice e => some (i,n,e)
      | .Scalar (.Ptr (.Allocation i offset _ _)), .array e n => some (i,offset + n,e)
      | _, _ => none
    return src.types[element]? == some (MIR.Ty.int .u8)
    && (info.immutableBytes allocation).any (limit ≤ ·)).getD
    false

-- The compiler must have resolved this precise slot and shared type. A
-- possible inactive variant or opaque family needs more origin evidence.
def staticPaths (src : Rust.MIR.Function) (info : BorrowInfo) (c : ConstOperand)
    : Option (List Path) := do
  if immutableByteReference src info c then return [[]]
  let .Val value ty := c.value
  let slot ←
    match value with
    | .Indirect i 0 | .Scalar (.Ptr (.Allocation i ..)) => some i
    | _ => none
  match ← src.types[ty]? with
  | .ref .Not _ => guard (info.staticRef slot ty)
  | .aggregate .. => guard (info.staticValue slot ty)
  | _ => none
  let cs ← shapeWith info.indices src src.types.size ty
  guard (cs.all (fun c => !c.mutable && c.family.isNone && c.variants.isEmpty))
  return cs.map (·.path)

-- Constructing an empty marker has no stored reference. Its conditional
-- slot still travels with an owner that uses it to represent hidden storage.
def markerFields (src : Rust.MIR.Function) (plan : SliceIndices) (t : TyId)
    : Option (List Path) := do
  let fields ← shapeWith plan src src.types.size t
  guard
    (!fields.isEmpty
      && fields.all
          fun c =>
            c.family.any fun (i,_) => src.types[i]? == some .borrowMarker)
  return fields.map (·.path)

def emptyMarkerPaths (src : Rust.MIR.Function) (plan : SliceIndices) (op : Operand)
    : Option (List Path) := do
  let .Constant ⟨_,_,.Val .ZeroSized t⟩ := op | none
  markerFields src plan t

/-- A nullary constructor of the marker itself carries the same empty
    components as a zero-sized constant. Do not extend this to wrappers
    that require fields or to a different variant. -/
def markerInitializer (src : Rust.MIR.Function) (plan : SliceIndices) (dst : Place) :
    Rvalue → Option (List Path)
  | .Use op _ => emptyMarkerPaths src plan op
  | .Aggregate (.Adt _ 0 _ _ none) #[] => do
    let t ← Projection.callOperandType src (.Copy dst)
    guard (src.types[t]? == some .borrowMarker)
    markerFields src plan t
  | _ => none

/-- One end of a shared transfer may store a finite suffix where
    the other stores a single recursive dependency. Require the
    exact same reference above the cut at the other end and keep
    every represented source under that reference. The checked
    shared join must retain all of their lenders, keys and bounds. -/
def sharedCuts (src : Rust.MIR.Function) (cs other : List Component) (base peer : Path) :
    List Path :=
  cs.filterMap fun c => do
    let (pre,t) ← c.sharedBoundary src cs
    guard (base.isPrefixOf pre.dropLast)
    let relative := pre.drop base.length
    let dst := peer ++ relative.dropLast
    guard (other.any (fun r => r.path == dst && !r.mutable && r.referenceType == some t))
    guard (other.all fun r => !(peer ++ relative).isPrefixOf r.path ||
      (!r.mutable && r.family.isNone))
    return relative

def alignedLinks (src : Rust.MIR.Function) (plan : SliceIndices) (s dest : Slot)
    (paths : List Path) : List (Slot × Slot) := Id.run do
  let direct := fun p => (extendSlot s p,extendSlot dest p)
  unless paths.any (·.contains .behind) do return paths.map direct
  let some inputs := observedShape src s.1 plan | return paths.map direct
  let some outputs := registerShape src dest.1 plan | return paths.map direct
  let compressed := sharedCuts src inputs outputs s.2 dest.2
  let folded := sharedCuts src outputs inputs dest.2 s.2
  if compressed.isEmpty && folded.isEmpty then return paths.map direct
  let members := (inputs.filterMap (Component.relative s.2)).map (·.path)
  return paths.flatMap fun p =>
    let target := extendSlot dest p
    match folded.find? (fun base => base ++ field 1 == p) with
    | some base =>
      let all := members.filter (base.isPrefixOf ·)
      if all.isEmpty then [direct p] else all.map fun q => (extendSlot s q,target)
    | none =>
      match compressed.find? (·.isPrefixOf p) with
      | some base => [(extendSlot s (base ++ field 1),target)]
      | none => [direct p]

def linksFrom (info : BorrowInfo) (src : Rust.MIR.Function) (op : Operand) (dest : Slot)
    : Option (List (Slot × Slot) × List (Slot × Duration)) := do
  let plan := info.indices
  let paths ← belowSlot (plan := plan) src dest
  if paths.isEmpty then return ([],[])
  if let .Constant c := op then
    if let some roots := staticPaths src info c then
      guard (paths == roots)
      return ([],paths.map fun p => (extendSlot dest p,.program))
  if let .Constant ⟨_,_,.Val (.Scalar (.Ptr (.Allocation i off true true))) t⟩ := op then
    let .ref .Not e ← src.types[t]? | none
    guard (Translation.promotedAt src i off e && paths == [[]])
    return ([],[(dest,.program)])
  if let .Constant ⟨_,_,.Val (.Slice i n) t⟩ := op then
    let data ← src.promotions[i]?
    let .ref .Not s ← src.types[t]? | none
    let .slice elem ← src.types[s]? | none
    let .array e len ← src.types[data.pointee]? | none
    guard (e == elem && n == len && paths == [[]])
    return ([],[(dest,.program)])
  let range :=
    match op with
    | .Copy p | .Move p => arrayRangeSlots src plan p
    | _ => none
  if let some (base,lo,hi,e) := range then
    let fields ← shapeWith plan src src.types.size e
    let pairs :=
      (List.range (hi - lo)).flatMap
        fun i =>
          fields.map
            fun c =>
              (extendSlot base (elementSlot (lo + i) ++ c.path),elementSlot i ++ c.path)
    guard (pairs.map Prod.snd == paths)
    return (pairs.map (fun (s,p) => (s,extendSlot dest p)),[])
  let (indices,s) ←
    match op with
    | .Copy p => projectPlace src p true plan
    | .Move p => projectPlace src p false plan
    | _ => none
  if !indices.isEmpty
      && (match op with
          | .Copy p | .Move p => p.projection.any (· matches .Index _)
          | _ => false) then
    -- An unspecialized index contributes all array candidates or
    -- the shared slice group. A specialized one identifies its slot.
    let alternatives ← belowSlot (plan := plan) src s
    if alternatives == paths && op matches .Copy _ then
      return (paths.map (fun p => (extendSlot s p,extendSlot dest p)),[])
    guard ((op matches .Copy _) && !alternatives.isEmpty && paths.head? == some [])
    -- A dynamic array selection of &T also selects the corresponding
    -- nested dependencies of T. Keep every candidate for Uniform.
    let roots := alternatives.filter fun q => !q.contains .behind
    guard (roots.flatMap (fun q => paths.map (q ++ ·)) == alternatives)
    let pairs :=
      roots.flatMap
        fun q =>
          paths.map fun path => (extendSlot s (q ++ path),extendSlot dest path)
    return (pairs,[])
  return (alignedLinks src plan s dest paths,[])

-- Changing an array pointer to a slice groups all possible elements
-- of a shared component. A borrow also carries the outer loan. An
-- owning pointer carries its payload under the box's storage field.
def sharedSliceLinks (src : Rust.MIR.Function) (plan : SliceIndices)
    (op : Operand) (dest : Slot) (elem : TyId) (owned := false)
    : Option (List (Slot × Slot)) := do
  guard (plan.components matches .whole)
  let array ← match owned,← src.types[← Projection.callOperandType src op]? with
    | false,.ref .Not t | true,.boxed t => some t
    | _,_ => none
  let .array a n ← src.types[array]? | none
  guard (a == elem)
  let base ← inputSlot src plan op
  let fields ← shape src src.types.size elem
  let pre : Path := if owned then field 1 else [.behind]
  let header : List Path := if owned then [] else [[]]
  let pairs :=
    (List.range n).flatMap
      fun i =>
        fields.map fun c => (pre ++ elementSlot i ++ c.path, pre ++ .left :: c.path)
  guard ((← belowSlot src base plan) == header ++ pairs.map Prod.fst)
  guard ((← belowSlot src dest plan) == header ++ fields.map (fun c => pre ++ .left :: c.path))
  -- A zero-length array has no element to supply a reference. Only a
  -- borrowed slice can use the outer loan for its empty group.
  if n == 0 then
    guard (!owned)
    return (base,dest)
    :: fields.map fun c => (base,extendSlot dest (.behind :: .left :: c.path))
  let roots := if owned then [] else [(base,dest)]
  return roots ++ pairs.map fun (p,q) => (extendSlot base p,extendSlot dest q)

-- Separate present and inactive reference fields. A nested tag is needed
-- only along the active branch of its enclosing variant.
def promotedRoute (src : Rust.MIR.Function) (info : BorrowInfo) (dest : Slot)
    (c : ConstOperand) (address : List Input)
    : Option Route := do
  let .Val value t := c.value
  let i ←
    match value with
    | .Indirect i 0 | .Scalar (.Ptr (.Allocation i 0 ..)) => some i
    | _ => none
  let fields ← shapeWith info.indices src src.types.size t
  guard (fields.map (·.path) == (← belowSlot src dest info.indices))
  if info.emptyMutRef i t then
    let .ref .Mut e ← src.types[t]? | none
    guard ((src.types[e]? matches some (.array _ 0)) && fields.map (·.path) == [[]])
    return ⟨address,dest,[],[],[],[(dest,.fresh)],none⟩
  guard (info.staticRef i t)
  let mut absent := #[]
  let mut present := #[]
  for c in fields do
    let mut active := true
    for p in c.variants do
      let tag ← info.staticTag i t p
      if !(p
            ++ List.replicate tag Rattle.Typing.Side.right
            ++ [Rattle.Typing.Side.left]).isPrefixOf
            c.path then
        active := false
        break
    if active then
      guard (!c.mutable && c.family.isNone)
      present := present.push (extendSlot dest c.path, Duration.program)
    else
      absent := absent.push (extendSlot dest c.path)
  return ⟨address,dest,[],[],absent.toList,present.toList,none⟩

def assignment (src : Rust.MIR.Function) (info : BorrowInfo) (bb offset : Nat)
    (dst : Place) (value : Rvalue)
    : Option (List (Nat × Route)) := do
  let (address,dest) ← projectPlace src dst false info.indices
  let paths ← belowSlot (plan := info.indices) src dest
  if paths.isEmpty then
    -- Metadata consumes an operand without propagating its reference.
    if let .UnaryOp .PtrMetadata op := value then
      let inputs ← operands src info bb offset [op]
      return [(offset,⟨inputs ++ address,dest,[],[],[],[],none⟩)]
    -- Reading a tag is an inspection. Its payload never enters a route.
    return []
  if let some paths := markerInitializer src info.indices dst value then
    guard (paths == (← belowSlot src dest info.indices))
    return [(offset,⟨address,dest,[],[],paths.map (extendSlot dest),[],none⟩)]
  if let .Use (.Constant c) _ := value then
    if let .Val (.Indirect k 0) t := c.value then
      if dst.projection.isEmpty
          && info.closedValue k t
          && sharedConstant src dst.localId t == some k then
        return [(
                  offset,
                  ⟨address,dest,[],[],[],[(extendSlot dest (field 1),.program)],none⟩
                )]
    if let some route := promotedRoute src info dest c address then
      return [(offset,route)]
  if let .ThreadLocalRef _ := value then
    guard dest.2.isEmpty
    return [(offset,Route.threadLocal dest.1 paths)]
  let (ops,parts,inactive) ←
    match value with
    | .Ref .. => return []
    | .CopyForDeref p => do
        pure ([.Copy p],[← linksFrom info src (.Copy p) dest],[])
    | .Repeat op count => do
        let (destTy,_) ← (((Translation.placeTy dst).run ⟨src,#[]⟩).run ()).toOption
        let .array _ n ← src.types[destTy]? | none
        match src.types.back? with
        | some (.repeatLengths counts) => guard (counts[count]? == some (some n))
        | _ => guard (count == n)
        let pairs ←
          (List.range n).mapM
            fun i => linksFrom info src op (extendSlot dest (elementSlot i))
        pure ([op],pairs,[])
    | .Cast .Transmute op t =>
        if let some (.borrowUnion fs) := src.types[t]? then
          let .raw _ e ← src.types[← Projection.callOperandType src op]? | none
          guard (fs.any (fun i => src.types[i]? == some .unit))
          guard
            (fs.all
              fun i => src.types[i]? == some .unit || src.types[i]? == some (.ref .Not e))
          -- Writing pointer bits into a union never establishes the
          -- validity of the reference view, even at equal layout.
          let absent := (← belowSlot src dest info.indices).map (extendSlot dest)
          let inputs ← operands src info bb offset [op]
          return [(offset,⟨inputs ++ address,dest,[],[],absent,[],none⟩)]
        -- Only rustc's opaque task context preserves a reference through
        -- NonNull. An arbitrary raw address cannot acquire a loan here.
        let (t,_) ← (((Translation.placeTy dst).run ⟨src,#[]⟩).run ()).toOption
        let e ←
          match ← src.types[t]? with
          | .ref .Mut e | .raw .Mut e => some e
          | _ => none
        guard (src.types[e]? matches some .taskContext)
        pure ([op],[← linksFrom info src op dest],[])
    | .Cast (.PointerCoercion .Unsize _) op t => do
        -- A shared trait-object view retains the outer loan and a group
        -- for the erased payload. A group with several sources still
        -- needs CanRoute.Uniform. Never synthesize an owned family.
        if let some (.boxed e) := src.types[t]? then
          if let some (.slice elem) := src.types[e]? then
            if sharedGroups (← shape src src.types.size elem) then
              let links ← sharedSliceLinks src info.indices op dest elem (owned := true)
              let inputs ← operands src info bb offset [op]
              let base ← inputSlot src info.indices op
              guard (inputs == [⟨base,true⟩])
              return [(offset,⟨inputs ++ address,dest,links,[],[],[],none⟩)]
          if src.types[e]? == some .borrowFamily then
            let .boxed _ ← src.types[← Projection.callOperandType src op]? | none
            let base ← inputSlot src info.indices op
            if (← belowSlot src base info.indices).isEmpty then
              let paths ← belowSlot src dest info.indices
              guard (paths == [field 1 ++ field 1])
              let inputs ← operands src info bb offset [op]
              return [(
                        offset,
                        ⟨inputs ++ address,dest,[],[],paths.map (extendSlot dest),[],none⟩
                      )]
        if let some (.ref .Not e) := src.types[t]? then
          if let some (.slice elem) := src.types[e]? then
            let cs := (← shape src src.types.size elem).map (borrowedComponent src .Not)
            if !cs.isEmpty && cs.all (fun c => !c.mutable && c.family.isNone) then
              let links ← sharedSliceLinks src info.indices op dest elem
              let inputs ← operands src info bb offset [op]
              return [(offset,⟨inputs ++ address,dest,links,[],[],[],none⟩)]
          if src.types[e]? == some .borrowFamily
              && (unsizedSource src dst.localId t).isNone then
            let base ← inputSlot src info.indices op
            let .ref .Not _ ← src.types[← Projection.callOperandType src op]? | none
            let hidden := .behind :: field 1
            guard ((← belowSlot src dest info.indices) == [[],hidden])
            let refs ← registerShape src base.1 info.indices
            let members :=
              refs.filter
                fun c => (base.2 ++ [Rattle.Typing.Side.behind]).isPrefixOf c.path
            guard
              (members.all fun c => !c.mutable && c.family.isNone && c.variants.isEmpty)
            let origins :=
              if members.isEmpty then [base] else members.map fun c => (base.1,c.path)
            let links := (base,dest) :: origins.map (·,extendSlot dest hidden)
            let inputs ← operands src info bb offset [op]
            return [(offset,⟨inputs ++ address,dest,links,[],[],[],none⟩)]
        pure ([op],[← linksFrom info src op dest],[])
    | .WrapUnsafeBinder op _
    | .Use op _
    | .Cast .Subtype op _ => do
        pure ([op],[← linksFrom info src op dest],[])
    | .Aggregate .Tuple xs
    | .Aggregate (.Closure ..) xs
    | .Aggregate (.CoroutineClosure ..) xs => do
        let pairs ←
          xs.toList.zipIdx.mapM
            fun (op,i) =>
              linksFrom info src op (extendSlot dest (field i))
        pure (xs.toList,pairs,[])
    | .Aggregate (.Array _) xs => do
        let pairs ←
          xs.toList.zipIdx.mapM
            fun (op,i) =>
              linksFrom info src op (extendSlot dest (elementSlot i))
        pure (xs.toList,pairs,[])
    | .Aggregate (.Coroutine id _) xs => do
        let t ← Projection.callOperandType src (.Copy dst)
        let .aggregate (.frame poll n states) _ ← src.types[t]? | none
        guard (id == poll && n == xs.size)
        let pairs ←
          xs.toList.zipIdx.mapM
            fun (op,i) =>
              linksFrom info src op (extendSlot dest (field (frameField n i)))
        let saved := (← belowSlot src dest info.indices).filter fun p =>
          (savedAt n (Rust.MIR.savedCount states) p).isSome
        pure (xs.toList,pairs,saved.map (extendSlot dest))
    | .Aggregate (.Adt _ 0 _ _ (some selected)) #[op] => do
        let t ← Projection.callOperandType src (.Copy dst)
        let .borrowUnion fs ← src.types[t]? | none
        let e ← fs[selected]?
        let view ← shapeWith info.indices src src.types.size e
        if view.isEmpty then
          let inactive := (← belowSlot src dest info.indices).map (extendSlot dest)
          pure ([op],[],inactive)
        else
          pure ([op],[← linksFrom info src op (extendSlot dest (field 0))],[])
    | .Aggregate (.Adt _ tag _ _ none) xs => do
        let pre := List.replicate tag Rattle.Typing.Side.right
        let mut pairs := #[]
        let mut absent :=
          (← belowSlot src dest info.indices).filterMap
            fun p =>
              if (pre ++ [Rattle.Typing.Side.left]).isPrefixOf p then
                none
              else
                some (extendSlot dest p)
        for op in xs, i in [:xs.size] do
          let child := extendSlot dest (pre ++ field i)
          if let some paths := emptyMarkerPaths src info.indices op then
            guard (paths == (← belowSlot src child info.indices))
            absent := absent ++ paths.map (extendSlot child)
          else
            pairs := pairs.push (← linksFrom info src op child)
        pure (xs.toList,pairs.toList,absent)
    | _ => none
  let inputs ← operands src info bb offset ops
  return [(
            offset,
            ⟨
              inputs ++ address,
              dest,
              parts.flatMap Prod.fst,[],
              inactive,
              parts.flatMap Prod.snd,
              none
            ⟩
          )]

/-- The caller's typed part of a call. Operand origins and the result paths are known
    before a callee contract selects returns, writebacks or unwind effects. -/
structure CallShape where
  address : List Input
  destination : Slot
  inputs : List Input
  arguments : List (List Path)
  results : List Path

def CallShape.scalar (c : CallShape) := c.arguments.all List.isEmpty && c.results.isEmpty

def callShape (src : Rust.MIR.Function) (info : BorrowInfo) (bb offset : Nat)
    (ops : List Operand) (dst : Place) (writesResult := true)
    : Option CallShape := do
  for op in ops do
    if let .Constant c@⟨_,_,.Val _ ty⟩ := op then
      -- Constants have no local slot. Attested statics are independent of local loans.
      unless (staticPaths src info c).isSome
              || (emptyMarkerPaths src info.indices op).isSome do
        guard (← shapeWith info.indices src src.types.size ty).isEmpty
  let (address,dest) ← projectPlace src dst false info.indices
  let inputs ← operands src info bb offset ops
  let refs ← inputs.mapM fun i => belowSlot (plan := info.indices) src i.slot
  let results ←
    if writesResult then belowSlot (plan := info.indices) src dest else pure []
  return ⟨address,dest,inputs,refs,results⟩

def callRoute (src : Rust.MIR.Function) (info : BorrowInfo) (bb offset : Nat)
    (evidence : Option CallSummary) (ops : List Operand) (dst : Place)
    (writesResult := true)
    : Option (List (Nat × Route)) := do
  let c ← callShape src info bb offset ops dst writesResult
  let ⟨address,dest,inputs,_,results⟩ := c
  let scalar := c.scalar
  let some summary := evidence | if scalar then return [] else none
  -- Every reference result needs an origin, and every declared origin
  -- must name a real result. Shared reads can have several alternatives.
  let returned :=
    summary.returns
    ++ summary.views.flatMap
        fun v =>
          v.returns.map fun (p,_) => (v.source,p)
  let installed :=
    summary.installs
    ++ summary.views.flatMap
        fun v =>
          (v.installs.map Prod.fst ++ v.retained.toList).map (v.source,·)
  let outputs := returned.map Prod.snd ++ summary.statics ++ summary.fresh ++ summary.families.map Prod.fst
  let absent := summary.inactive
  guard ((outputs ++ absent).all (results.contains ·))
  guard (results.all fun p => outputs.contains p || absent.contains p)
  for p in absent do
    let shape ← registerShape src dest.1 info.indices
    let component ← shape.find? (fun c => c.path == dest.2 ++ p)
    guard
      (!outputs.contains p
        && component.variants.any
            (fun v =>
              dest.2.isPrefixOf v && v.length < component.path.length))
  if scalar
      && summary.extract.isNone
      && summary.requires.isEmpty
      && summary.installs.isEmpty
      && summary.views.isEmpty then
    return []
  let actual :=
    fun (formal : Slot) => do
      let s ← inputSlot src info.indices (← ops[formal.1]?)
      guard (formal.2 ∈ (← belowSlot (plan := info.indices) src s))
      return extendSlot s formal.2
  let mut links := #[]
  let mut forwarded := #[]
  for (s,p) in returned do
    if let some (.Constant c) := ops[s.1]? then
      guard
        ((← staticPaths src info c).contains s.2 && (summary.views.all (·.source != s)))
      forwarded := forwarded.push (extendSlot dest p, Duration.program)
    else
      links := links.push (← actual s,extendSlot dest p)
  let requires ←
    summary.requires.mapM fun (s,n) => do pure (← actual s,Requirement.region n)
  let requires ← match summary.extract with
    | none => pure requires
    | some s => do
      guard writesResult
      pure ((← actual s,Requirement.extract) :: requires)
  let writes ←
    installed.mapM
      fun (i,j) => do
        let s ← actual i
        let d ← actual j
        guard (s != d && j.2.contains .behind)
        -- A concrete cell can exchange one origin. An entire family
        -- cannot be read or overwritten as a single pointer.
        for slot in [s,d] do
          let shape ← registerShape src slot.1 info.indices
          guard (shape.any fun c => c.path == slot.2 && c.family.isNone)
        return (s,Requirement.install d)
  guard (writes.map Prod.snd).Nodup
  let views ←
    summary.views.mapM
      fun v => do
        let s ← actual v.source
        let fields := v.returns.map fun (p,q) => (extendSlot dest p,q)
        let cells ← v.installs.mapM fun (t,p) => do pure (← actual t,p)
        let retained ← v.retained.mapM actual
        return (s,Requirement.views ⟨fields ++ cells,retained⟩)
  guard (views.map Prod.fst).Nodup
  let (arguments,effect) ←
    if writesResult then
      pure (inputs ++ address,none)
    else
      match inputs with
      | [] => return []
      | first :: rest => pure (rest,some first)
  let staticSlots := summary.statics.map fun p => (extendSlot dest p,Duration.program)
  let fresh := summary.fresh.map fun p => (extendSlot dest p,Duration.fresh)
  let families := summary.families.map fun (p,key) => (extendSlot dest p,Duration.family key)
  return [(
            offset,
            ⟨
              arguments,
              dest,
              links.toList,
              requires ++ writes ++ views,
              absent.map (extendSlot dest),
              staticSlots ++ fresh ++ families ++ forwarded.toList,
              effect
            ⟩
          )]

def knownCallSummary (src : Rust.MIR.Function) (plan : SliceIndices)
    (effect : KnownCallEffect) (ops : List Operand) (dest : Place)
    : Option CallSummary := do
  match effect with
  | .noReferenceFlow =>
      let base ← slotOf src dest plan
      guard (← belowSlot src base plan).isEmpty
      return {returns := []}
  | .replace | .swap =>
      let [first,_] := ops | none
      let base ← inputSlot src plan first
      match ← belowSlot src base plan, effect with
      | [[]], _ => return {returns := []}
      | [[],[.behind]], .replace => return CallSummary.replace
      | [[],[.behind]], .swap => return CallSummary.swap
      | _, _ => none
  | .derefView =>
      let [_] := ops | none
      let base ← slotOf src dest plan
      guard ((← belowSlot src base plan) == [[]])
      return {returns := [], views := [{source := (0,[]), returns := [([],[])]}]}
  | .pin | .boxNew | .forward _ =>
      let (argument, resultPath) :=
        match effect with
        | .forward i => (i, [])
        | .boxNew => (0, field 1)
        | _ => (0, field 0)
      if effect matches .boxNew then
        let ty ← Projection.callOperandType src (.Copy dest)
        let .boxed elem ← src.types[ty]? | none
        guard ((exclusiveFamily src elem).isNone && !sharedTree src elem)
      let base ← slotOf src dest plan
      if (← belowSlot src base plan).isEmpty then return {returns := []}
      let input ← inputSlot src plan (← ops[argument]?)
      let paths ← belowSlot src input plan
      return {returns := paths.map fun p => ((argument,p),resultPath ++ p)}

def terminalCallSummary (summary : CallSummary) : CallSummary :=
  match summary.unwind with
  | none => summary
  | some effects =>
      {
        summary with
          toCallEffects :=
            {effects with requires := summary.requires ++ effects.requires}
      }

def tailCallBounds (src : Rust.MIR.Function) (info : BorrowInfo) (bb offset : Nat)
    (ops : List Operand) (dest : Place) (routes : List (Nat × Route))
    : Option (List (Nat × Route)) := do
  let inputs ← operands src info bb offset ops
  let mut bounds := #[]
  for a in inputs do
    for p in ← belowSlot (plan := info.indices) src a.slot do
      bounds := bounds.push (extendSlot a.slot p,Requirement.outsideFrame)
  if bounds.isEmpty then return routes
  let r ←
    match routes with
    | [] =>
        pure (Route.mk inputs (← slotOf (plan := info.indices) src dest) [] [] [] [] none)
    | [(_,r)] => pure r
    | _ => none
  guard (inputs == r.inputs)
  return [(offset,{r with requires := r.requires ++ bounds.toList})]

-- rustc can return a mutable reborrow through a cell or a slice
-- as an unretagged pointer copy. Restore the two dereferences. The
-- result assignment can precede a cleanup or jump. The borrower
-- can itself be a temporary loan. EscapesAt checks its full
-- lender chain, including strict shortening and frame-local roots.
def reborrowReturn (src : Rust.MIR.Function) (_info : BorrowInfo) (bb : Nat)
    : Option Rust.MIR.Function := do
  let b ← src.body.basicBlocks[bb]?
  let some last := b.statements.toList.getLast? | return src
  let .Assign ⟨0,#[]⟩ (.Use (.Copy p) .No) := last.kind | return src
  let .ref .Mut outer ← src.types[← src.body.locals[p.localId]?]? | return src
  let some elem :=
    match p.projection with
    | #[.Deref] => some outer
    | #[.Deref,.Field ..] => Projection.callOperandType src (.Copy p)
    | #[.Deref,.Index ..] | #[.Deref,.ConstantIndex ..] =>
        match src.types[outer]? with
        | some (.slice t) => some t
        | _ => none
    | _ => none
  | return src
  let .ref .Mut inner ← src.types[elem]? | return src
  unless 0 < p.localId do return src
  unless (← shape src src.types.size inner).isEmpty do
    return src
  guard (src.body.locals[0]? == some elem)
  -- With no named return region, EscapesAt still requires the
  -- pointee and every enclosing lender to outlive the result.
  let place := {p with projection := p.projection.push .Deref}
  let kind := StatementKind.Assign ⟨0,#[]⟩ (.Ref .Erased (.Mut .Default) place)
  let code := b.statements.set! (b.statements.size - 1) {last with kind}
  let blocks := src.body.basicBlocks.set! bb {b with statements := code}
  return {src with body := {src.body with basicBlocks := blocks}}

-- Follow the unique normal continuation of argument evaluation. An
-- alternative predecessor could reach the call without this reservation.
def activationBlock (src : Rust.MIR.Function) (bb row : Nat) (dst : Place)
    : Option BasicBlockId := do
  let mentions := Projection.PlaceUse.mentions dst.localId
  let mut current := bb
  let mut start := row + 1
  for _ in [:src.body.basicBlocks.size] do
    let block ← src.body.basicBlocks[current]?
    let rest := block.statements.extract start block.statements.size
    guard (rest.all fun st => !(Projection.statementSite st.kind).uses.any mentions)
    let term := block.terminator.kind
    let site := Projection.terminatorSite term
    guard (!site.diagnosticUses.any mentions)
    if site.uses.any mentions then
      let .Call fn args dest .. := term | none
      guard (!(Projection.operandUses fn).any mentions && !mentions (.write dest))
      let [use] := site.uses.filter mentions | none
      match use with
      | .copy p | .move p => guard (p == dst)
      | _ => none
      guard (args.any fun a => (Projection.operandUses a.operand).any mentions)
      return current
    let next ←
      match term with
      | .Goto t _ | .Assert _ _ _ t _ | .Call _ _ _ (some t) .. => some t
      | _ => none
    guard ((Projection.BoxBorrow.solePredecessor src next) == some current)
    guard (!(← src.body.basicBlocks[next]?).cleanup)
    current := next
    start := 0
  none

/-- Infer the first call use of a compiler-marked two-phase temporary.
    Joins, branching evaluation and erased borrow kinds still require source evidence. -/
def markedActivations (src : Rust.MIR.Function) (plan : SliceIndices)
    : List (Nat × BasicBlockId) :=
  Id.run do
    let body := src.body
    let mut activations := #[]
    let mut offset := 1
    for block in body.basicBlocks, bb in [:body.basicBlocks.size] do
      for statement in block.statements, row in [:block.statements.size] do
        let .Assign dst@⟨temp,#[]⟩ (.Ref _ (.Mut .TwoPhaseBorrow) p) := statement.kind |
          continue
        unless temp > body.argumentCount do
          continue
        unless (body.locals[temp]?.bind (src.types[·]?)) matches some (.ref .Mut _) do
          continue
        unless (slotOf src p plan).isSome do
          continue
        if let some call := activationBlock src bb row dst then
          activations := activations.push (offset + row,call)
      offset := offset + block.statements.size
    return activations.toList

-- A retagging copy can also stand for a shorter exclusive reborrow
-- when it passes an incoming reference directly into the next call.
def argumentCopy (src : Rust.MIR.Function) (b : BasicBlock) (i : Nat) (p : Place)
    : Bool :=
  p.projection.isEmpty
  && p.localId != 0
  && p.localId ≤ src.body.argumentCount
  && (match b.terminator.kind with
      | .Call _ args .. =>
          args.any
            fun arg =>
              match arg.operand with
              | .Move ⟨k,#[]⟩ | .Copy ⟨k,#[]⟩ => i == k
              | _ => false
      | _ => false)

/-- Reading a mutable pointer from a field of an incoming product
    can reborrow its pointee. The projection must stay inside the
    product. The caller checks the selected reference type and the
    fresh destination separately. -/
def fieldReceiver (src : Rust.MIR.Function) (p : Place) : Bool :=
  p.localId != 0 && p.localId ≤ src.body.argumentCount &&
    !p.projection.isEmpty && p.projection.all (· matches .Field ..)

-- Prepare a projection only. The executable body always contains the
-- original mutable borrow. At a call with cleanup, the activation belongs
-- to the common block, before either edge evaluates the call arguments.
def phasePlan (src : Rust.MIR.Function) (info : BorrowInfo) (parent : Nat)
    : Option (Rust.MIR.Function × List Event) := do
  let src ← reborrowReturn src info parent
  let activations :=
    info.activations
    ++ if info.inferActivations then
          (markedActivations src info.indices).filter
            (fun (key,_) =>
              (info.activations.lookup key).isNone && !info.reborrows.contains key)
        else
          []
  if activations.isEmpty && info.reborrows.isEmpty then return (src,[])
  guard info.reborrows.Nodup
  guard (activations.map Prod.fst).Nodup
  let mut blocks := src.body.basicBlocks
  let mut offset := 1
  let mut events := #[]
  let mut seen := 0
  for b in src.body.basicBlocks, bb in [:src.body.basicBlocks.size] do
    let mut statements := b.statements
    for st in b.statements, n in [:b.statements.size] do
      let key := offset + n
      if info.reborrows.contains key then
        let .Assign ⟨i,#[]⟩ (.Use (.Copy p) mode) := st.kind | none
        guard
          ((mode matches .No) || fieldReceiver src p ||
            (n + 1 == b.statements.size && argumentCopy src b i p))
        guard (i > src.body.argumentCount && i != p.localId)
        let (t,_) ← (((Translation.placeTy p).run ⟨src,#[]⟩).run ()).toOption
        let .ref .Mut _ ← src.types[t]? | none
        guard (src.body.locals[i]? == some t)
        let place := {p with projection := p.projection.push .Deref}
        let kind := StatementKind.Assign ⟨i,#[]⟩ (.Ref .Erased (.Mut .Default) place)
        statements := statements.set! n {st with kind}
        seen := seen + 1
      else if let some call := activations.lookup key then
        let .Assign dst (.Ref r (.Mut kind) p) := st.kind | none
        guard (kind matches .TwoPhaseBorrow | .Default)
        guard dst.projection.isEmpty
        let .ref .Mut _ ← src.types[← src.body.locals[dst.localId]?]? | none
        let .Call _ args .. := (← src.body.basicBlocks[call]?).terminator.kind | none
        guard
          (args.any
            fun a =>
              match a.operand with
              | .Copy q | .Move q => decide (q = dst)
              | _ => false)
        let (i,path) ← slotOf (plan := info.indices) src p
        if call == parent then events := events.push (i,⟨path,.lend key⟩)
        statements := statements.set! n {st with kind := .Assign dst (.Ref r .Shared p)}
        seen := seen + 1
    offset := offset + b.statements.size
    blocks := blocks.set! bb {b with statements := statements}
  guard (seen == activations.length + info.reborrows.length)
  return ({src with body := {src.body with basicBlocks := blocks}},events.toList)

-- Continue contains the success value. Break contains the whole
-- residual, including the Err tag. Returning early leaves every
-- success component inactive, even if its type contains references.
def tryRoute (src : Rust.MIR.Function) (info : BorrowInfo) (bb offset : Nat)
    (branch : Bool) (op : Operand) (dst : Place)
    : Option (List (Nat × Route)) := do
  let dest ← slotOf (plan := info.indices) src dst
  let paths ← belowSlot (plan := info.indices) src dest
  let inputs ← operands src info bb offset [op]
  if paths.isEmpty then return []
  let (t,_) ← (((Translation.placeTy dst).run ⟨src,#[]⟩).run ()).toOption
  let good := field 0
  let bad := Rattle.Typing.Side.right :: field 0
  let mut links := #[]
  let mut inactive := #[]
  if branch then
    let .aggregate .result [_,residual] ← src.types[t]? | none
    let base ← inputSlot src info.indices op
    let optional := src.types[residual]? matches some (.aggregate .option [_])
    for p in paths do
      let origin ←
        if good.isPrefixOf p then
          pure ((if optional then bad else good) ++ p.drop good.length)
        else do
          guard (!optional && (bad ++ bad).isPrefixOf p)
          pure (p.drop bad.length)
      links := links.push (extendSlot base origin,extendSlot dest p)
  else
    let optional := src.types[t]? matches some (.aggregate .option [_])
    for p in paths do
      if !optional && bad.isPrefixOf p then
        links :=
          links.push (extendSlot (← inputSlot src info.indices op) p,extendSlot dest p)
      else
        inactive := inactive.push (extendSlot dest p)
  return [(offset,⟨inputs,dest,links.toList,[],inactive.toList,[],none⟩)]

-- An unretagged pointer temporary followed by its only dereference.
-- Keep both dereferences and the index read. For nested array stores
-- the other operand must be an independent whole local.
def foldDeref (src : Rust.MIR.Function) (first second : StatementKind)
    : Option (LocalId × StatementKind) := do
  let .Assign ⟨tmp,#[]⟩ (.Use (.Copy p) .No) := first | none
  guard (tmp > src.body.argumentCount)
  if let #[.Deref] := p.projection then
    let .Assign ⟨i,#[.Deref,idx]⟩ (.Use (.Copy ⟨v,#[]⟩) mode) := second | none
    guard
      (i == tmp
        && v != tmp
        && v != p.localId
        && (idx matches .Index .. | .ConstantIndex ..))
    let .ref .Mut ptr ← src.types[← src.body.locals[p.localId]?]? | none
    guard (src.body.locals[tmp]? == some ptr)
    let .ref .Mut array ← src.types[ptr]? | none
    let .array elem _ ← src.types[array]? | none
    guard (src.body.locals[v]? == some elem)
    let dst := {p with projection := #[.Deref,.Deref,idx]}
    return (tmp,.Assign dst (.Use (.Copy ⟨v,#[]⟩) mode))
  let #[.Deref,idx] := p.projection | none
  guard (idx matches .Index .. | .ConstantIndex ..)
  let .ref _ slice ← src.types[← src.body.locals[p.localId]?]? | none
  let .slice elem ← src.types[slice]? | none
  guard (src.body.locals[tmp]? == some elem)
  let .ref .Mut inner ← src.types[elem]? | none
  guard (src.types[inner]? matches some .bool | some (.int _) | some (.float _))
  let through := {p with projection := p.projection.push .Deref}
  match second with
  | .Assign ⟨dst,#[]⟩ (.Use (.Copy ⟨i,#[.Deref]⟩) mode) =>
      guard (i == tmp && src.body.locals[dst]? == some inner)
      return (tmp,.Assign ⟨dst,#[]⟩ (.Use (.Copy through) mode))
  | .Assign ⟨i,#[.Deref]⟩ (.Use (.Constant c) mode) =>
      guard (i == tmp)
      return (tmp,.Assign through (.Use (.Constant c) mode))
  | _ => none

-- Keep the same exclusive loan alive from destruction to replacement.
-- Optimized code can reload the pointer bits of a field immediately
-- after the drop. Fold only this reload and its single use. The drop
-- contract preserves the enclosing pointer on either continuation.
def replacementReload (src : Rust.MIR.Function) (parent : BasicBlockId)
    (before : Statement) (place : Place) (target : BasicBlockId)
    : Option (LocalId × BasicBlock) := do
  let .Assign ⟨i,#[]⟩ (.Use (.Copy ptr) .No) := before.kind | none
  guard (i == place.localId && i > src.body.argumentCount && i != ptr.localId)
  let .Deref :: fields := ptr.projection.toList | none
  guard (fields.all (· matches .Field .. | .ConstantIndex ..))
  let .ref .Mut _ ← src.types[← src.body.locals[ptr.localId]?]? | none
  let t ← Projection.ownerType src ptr
  let .ref .Mut _ ← src.types[t]? | none
  guard (src.body.locals[i]? == some t)
  let .Deref :: suffix := place.projection.toList | none
  guard (suffix.all (· matches .Field ..))
  let payload ← Projection.ownerType src place
  guard (Projection.BoxBorrow.solePredecessor src target == some parent)
  let b ← src.body.basicBlocks[target]?
  let reload ← b.statements[0]?
  let store ← b.statements[1]?
  let .Assign ⟨j,#[]⟩ (.Use (.Copy q) .No) := reload.kind | none
  guard (ptr == q && j != i && j != ptr.localId && j > src.body.argumentCount &&
    src.body.locals[j]? == some t)
  let .Assign dst value := store.kind | none
  guard (dst == {place with localId := j})
  let v ← match value with
    | .Use (.Copy ⟨v,#[]⟩) _ | .Use (.Move ⟨v,#[]⟩) _ => some v
    | _ => none
  guard (v != i && v != j && v != ptr.localId && src.body.locals[v]? == some payload)
  let code := (b.statements.set! 0 {reload with kind := .Nop}).set! 1
    {store with kind := .Assign place value}
  return (j,{b with statements := code})

def restoreReplacements (src : Rust.MIR.Function) : Rust.MIR.Function := Id.run do
  unless src.body.basicBlocks.toList.any (fun b =>
      b.terminator.kind matches .Drop _ _ _ true none) do return src
  let mut blocks := src.body.basicBlocks
  let mut temps := #[]
  for bb in [:blocks.size] do
    let some b := blocks[bb]? | continue
    let .Drop place next unwind true none := b.terminator.kind | continue
    let some last := b.statements.back? | continue
    if unwind matches .Continue then continue
    let current := {src with body := {src.body with basicBlocks := blocks}}
    let some (j,normal) := replacementReload current bb last place next | continue
    if let .Cleanup handler := unwind then
      let some (k,cleanup) := replacementReload current bb last place handler | continue
      blocks := blocks.set! handler cleanup
      temps := temps.push k
    blocks := blocks.set! next normal
    temps := temps.push j
  if temps.isEmpty then return src
  let result := {src with body := {src.body with basicBlocks := blocks}}
  if (Projection.BoxBorrow.unusedBeforeActivation result temps).isSome then return result
  return src

-- Preserve statement numbers and reject any remaining use of a folded
-- register, including in another block or on a call's cleanup edge.
def accessBody (src : Rust.MIR.Function) (calls : List (BasicBlockId × Nat) := [])
    : Option Rust.MIR.Function := do
  let src ← (src.expandReborrows calls).toOption
  unless src.body.basicBlocks.toList.any
          (fun b =>
            b.statements.toList.any
              fun st =>
                st.kind matches .Assign ⟨_,#[]⟩ (.Use (.Copy _) .No)) do
    return src
  let src := Projection.restoreBoxBorrows src
  -- Both replacementReload and every successful foldDeref require a
  -- mutable reference type. Avoid rebuilding all the statement arrays
  -- when this necessary condition is absent.
  unless src.types.toList.any (· matches .ref .Mut _) do return src
  let src := restoreReplacements src
  let mut temps := #[]
  let mut blocks := src.body.basicBlocks
  for (b,bb) in src.body.basicBlocks.toList.zipIdx do
    let first := temps.size
    let mut code := b.statements
    for i in [1:code.size] do
      let prev ← code[i - 1]?
      let next ← code[i]?
      if let some (tmp,kind) := foldDeref src prev.kind next.kind then
        temps := temps.push tmp
        code := (code.set! (i - 1) {prev with kind := .Nop}).set! i {next with kind}
    if first < temps.size then blocks := blocks.set! bb {b with statements := code}
  if temps.isEmpty then return src
  let result := {src with body := {src.body with basicBlocks := blocks}}
  Projection.unusedTemps result temps
  return result

/-- Index locals must be stable in the original body. For two-sided
    slice partitions check the offsets again after receiver expansion
    and dereference folding, before either consumer observes the body. -/
def checkedAccessBody (src : Rust.MIR.Function) (plan : SliceIndices)
    (calls : List (BasicBlockId × Nat)) : Option Rust.MIR.Function := do
  plan.validate src
  let normalized ← accessBody src calls
  if plan matches .ends .. then plan.validate normalized
  return normalized

-- The phase plan rewrites statements without changing the types,
-- local indices or allocation destinations used by the projection.
abbrev Families := List (Slot × Family.Key)

def routeInput (src : Rust.MIR.Function) (plan : SliceIndices := .whole)
    (calls : List (BasicBlockId × Nat) := [])
    : Option (Rust.MIR.Function × Families) := do
  let src ← checkedAccessBody src plan calls
  let normalized := src.calls
  -- Check each local before constructing the reverse-ordered family
  -- table. A missing shape still rejects the entire function.
  let shapes ← normalized.body.locals.toList.zipIdx.mapM fun (t,i) =>
    localShape normalized i t plan
  let families := shapes.zipIdx.flatMap fun (fields,i) =>
    fields.filterMap fun c => c.family.map fun id => ((register normalized i,c.path),id)
  return (src,families.reverse)

-- A scalar origin cannot stand for a family. A family contract names
-- its exact declaration and grants every suffix of that component.
-- As with a move, the whole destination must have a single source.
def familyRoute (families : Families) (r : Route) : Bool :=
  r.constants.all (fun (dst,duration) =>
    match duration with
    | .family key =>
      families.lookup dst == some key && key.2.2.2 &&
      r.links.all (fun (_,d) => d != dst) &&
      (r.constants.filter fun (d,_) => d == dst).length == 1
    | _ => (families.lookup dst).isNone) &&
  (families.isEmpty || r.links.all fun (s,d) =>
    let ty := families.lookup s
    ty == families.lookup d
    && (ty.isNone
        || (r.inputs.any (fun a => a.move && decide (Under a.slot s))
            && r.links.all fun (u,v) => (s == u) == (d == v))))

/-- A pending call keeps the original block number used by BorrowInfo.call or .indirect.
    The normal edge of a split call can have a different row number. -/
structure PendingCall where
  block : BasicBlockId
  directType : Option TyId
  shape : CallShape
  assembly : Bool := false

structure RoutePlan where
  routes : List (Nat × Route)
  pending : Option PendingCall := none

-- Only a missing effect can be suspended. An invalid supplied summary,
-- an unsupported operand or a bad local transfer must still fail.
def pendingCall (src : Rust.MIR.Function) (info : BorrowInfo) (parent offset : Nat)
    (ty : Option TyId) (ops : List Operand) (dst : Place) (writes : Bool)
    (summary : Option CallSummary)
    : Option (Option PendingCall) := do
  if summary.isSome then return none
  let c ← callShape src info parent offset ops dst writes
  if c.scalar then return none
  return some ⟨parent,ty,c,false⟩

/-- A provider can consume a stack owner's allocation through a final
    exclusive header loan. Each reporting edge consumes the receiver
    and retires the owner, including the edge with no result write. -/
structure HeaderCall where
  owner : Nat
  receiver : Nat
  result : Nat
  slot : Nat
  provider : Nat
  target : Nat
  cleanup : Option Nat
  ownerPath : Path := []
  -- A raw register obtained from an enclosing owner contributes one
  -- extra read. Its machine projection starts below the outer payload.
  pointer : Option Slot := none

/-- Resolve a fixed product field in owned storage. When a raw
    pointer carries an allocation address, require the projection to
    have traced it to the header of a different, enclosing owner.
    A borrowed or unknown pointer cannot retire the owner's fields. -/
def releaseOwner (m : Rust.MIR.Function) (info : BorrowInfo) (p : Place) :
    Option (Slot × Option Slot) := do
  let (reads,slot) ← projectPlace m p false info.indices true
  guard (!slot.2.contains .behind)
  let base := register m p.localId
  let (pre,steps) ← match reads,p.projection.toList with
    | [],steps => do
      guard (slot.1 == base)
      pure ([],steps)
    | [⟨(ptr,[]),false⟩],.Deref :: steps => do
      guard (ptr == base && ptr != slot.1)
      let root := Rust.MIR.sourceLocal m.body.argumentCount slot.1
      let pre ← match Projection.BoxBorrow.capture m (m.body.locals.size+1) p.localId with
        | some a => do
          guard (a.header && a.place.localId == root)
          let ([],(j,pre)) ← projectPlace m a.place false info.indices true | none
          guard (j == slot.1 && !pre.isEmpty && !pre.contains .behind)
          pure pre
        | none => do
          match ← m.types[← m.body.locals[root]?]? with
          | .boxed _ => pure (field 1)
          | .borrowAllocated .. => pure (field 2)
          | _ => none
      pure (pre,steps)
    | _,_ => none
  let tail ← steps.flatMapM fun step => do
    let .Field j _ := step | none
    pure (field j)
  guard (slot.2 == pre ++ tail)
  return (slot,if pre.isEmpty then none else some (base,tail))

def headerCall (m : Rust.MIR.Function) (info : BorrowInfo) (j : Nat) : Option HeaderCall := do
  let b ← m.body.basicBlocks[j]?
  let .Call (.Constant ⟨_,_,.Val .ZeroSized t⟩) #[⟨_,.Move ⟨arg,#[]⟩⟩]
      ⟨dst,#[]⟩ (some target) unwind .Misc _ := b.terminator.kind | none
  guard (!info.splitUnwind m j)
  let .fnDef (.direct provider _) ← m.types[t]? | none
  let st ← b.statements.back?
  let .Assign ⟨tmp,#[]⟩ (.Ref _ (.Mut .Default) p) := st.kind | none
  let ((i,path),ptr) ← releaseOwner m info p
  guard (tmp == arg && tmp > m.body.argumentCount && p.localId != tmp && p.localId != dst &&
    i != register m tmp && i != register m dst && dst != tmp)
  let ty ← Projection.ownerType m p
  let .boxed _ ← m.types[ty]? | none
  let .ref .Mut referent ← m.types[← m.body.locals[tmp]?]? | none
  let .unit ← m.types[← m.body.locals[dst]?]? | none
  guard (ty == referent && (← fieldsOf m i info.indices).all (fun f =>
    (!path.isPrefixOf f.1 && !f.1.isPrefixOf path) || (path ++ field 1).isPrefixOf f.1))
  let cleanup := match unwind with | .Cleanup k => some k | _ => none
  return ⟨i,register m tmp,register m dst,t,provider,target,cleanup,path,ptr⟩

def HeaderCall.events (site : HeaderCall) (branch : Option Bool) (xs : List Event) :
    Option (List Event) := do
  let consume : Event := (site.receiver,⟨[],.move⟩)
  let success := [consume,(site.result,⟨[],.write⟩)]
  let retire : Event := (site.owner,⟨site.ownerPath,.deinit⟩)
  if let some written := branch then
    guard (site.cleanup.isSome && xs == (if written then success else [consume]))
    return xs ++ [retire]
  let tail := if site.cleanup.isSome then [] else success
  let start := xs.length - (2 + tail.length)
  let (i,⟨path,.lend k⟩) :: (x,⟨[],.write⟩) :: rest := xs.drop start | none
  guard (i == site.owner && path == site.ownerPath && x == site.receiver && rest == tail)
  if let some (ptr,_) := site.pointer then
    guard ((xs.take start).getLast? == some (ptr,⟨[],.copy⟩))
  let before := xs.take start ++ [(i,⟨path ++ field 0,.lend k⟩),(x,⟨[],.write⟩)]
  if site.cleanup.isSome then return before
  return before ++ success ++ [retire]

/-- The unit write can follow the consuming effect separately. Require
    the original route to have precisely this receiver and no other
    constraints or transfers. The provider still needs the receiver
    itself, even when every reference in the payload has moved. -/
def headerRoute (src : Rust.MIR.Function) (info : BorrowInfo) (j offset : Nat)
    (normal : Bool) (routes : List (Nat × Route)) : Option (List (Nat × Route)) := do
  if !info.releaseAfter j then return routes
  let site ← headerCall src info j
  let base : Slot := (site.receiver,[])
  let nested := (← belowSlot src base info.indices).filter (!·.isEmpty)
  if nested.isEmpty then return routes
  guard (nested.all fun p => (Rattle.Typing.Side.behind :: field 1).isPrefixOf p)
  let actual : Input := ⟨base,true⟩
  let prior : Route := {
    arguments := if normal then [actual] else [], dest := (site.result,[]), links := []
    effectInput := if normal then none else some actual }
  guard (routes == [(offset,prior)] || (!normal && routes.isEmpty))
  let consume : Route := {
    arguments := [], dest := base, links := [], effectInput := some actual
    requires := nested.map fun p => (extendSlot base p,.unread) }
  return [(offset,consume)]

def originalRoutePlan (src : Rust.MIR.Function) (info : BorrowInfo) (bb : Nat)
    : Option RoutePlan := do
  let original := src.body
  let src := src.calls
  let split := info.splitUnwind src
  let (parent,branch) ← sourceBlock src bb split
  let (src,activations) ← phasePlan src info parent
  let b ← src.body.basicBlocks[parent]?
  let mut routes := #[]
  let mut offset := 0
  let (groups,_) ←
    statementEvents true src (visitWithMetadata src info.indices info.wideTail) original parent b false
  for st in b.statements, uses in groups do
    if branch.isNone then
      if let .Assign p v := st.kind then
        routes := routes ++ (← assignment src info parent offset p v).toArray
      if let .SetDiscriminant p tag := st.kind then
        if (statePlace src p).isNone then
          let ctor := Rvalue.Aggregate (.Adt 0 tag #[] none none) #[]
          routes := routes ++ (← assignment src info parent offset p ctor).toArray
    offset := offset + uses.length
  offset := offset + activations.length
  if let .Return := b.terminator.kind then
    if let some t := Projection.elidedMarkerResult src then
      let c := Operand.Constant ⟨b.terminator.sourceInfo.span,none,.Val .ZeroSized t⟩
      let _ ← emptyMarkerPaths src info.indices c
      routes := routes ++ (← assignment src info parent offset ⟨0,#[]⟩ (.Use c .No)).toArray
  if let .InlineAsm asm := b.terminator.kind then
    let (ops,dst,_) ← Projection.assemblyOperands asm
    let some effect := info.assembly parent
    | return ⟨
        routes.toList,
        some ⟨parent,none,← callShape src info parent offset ops dst,true⟩
      ⟩
    guard effect.unwind.isNone
    let rs ← callRoute src info parent offset (some effect) ops dst
    return {routes := routes.toList ++ rs}
  if let .Drop p target unwind replace none := b.terminator.kind then
    if info.releaseAfter parent then
      guard (branch.isNone && (info.dropEffects parent).isNone &&
        groups[0]?.any fun xs => (xs.length == 2 || xs.length == 3) && info.moved parent (xs.length - 2))
      return {routes := routes.toList}
    if info.silentDrop parent then
      guard (branch.isNone && (info.dropEffects parent).isNone)
      if !p.projection.isEmpty then
        guard (replace && Projection.replacesPlace src p target unwind && !info.retireOwner parent)
        return {routes := routes.toList}
      if info.retireOwner parent then
        guard (offset == 2 && info.moved parent 0)
        return {routes := routes.toList}
      let base ← slotOf src p info.indices
      let nested := (← belowSlot src base info.indices).filter (!·.isEmpty)
      guard (!nested.isEmpty)
      let consume : Route := {
        arguments := [], dest := base, links := [], effectInput := some ⟨base,true⟩
        requires := nested.map fun q => (extendSlot base q,.unread) }
      return {routes := routes.toList ++ [(offset,consume)]}
    if let some summary := info.dropEffects parent then
      guard (!Projection.savedChild src p)
      if branch.isNone && Projection.splitReportedUnwind (split parent) unwind then
        return {routes := routes.toList}
      let effects :=
        if branch == some false then
          summary.unwind.getD summary.normal
        else
          summary.normal
      let drop ←
        callRoute src info parent offset (some (.fromEffects effects)) [.Move p] p false
      return {
        routes :=
          routes.toList ++ (if branch.isSome then drop.map fun (_,r) => (0,r) else drop)
      }
  let tail :=
    original.basicBlocks[parent]?.any
      fun block => block.terminator.kind matches .TailCall ..
  if let .Call (.Constant ⟨_,_,.Val .ZeroSized t⟩) args dest target u .. :=
      b.terminator.kind then
    let ops := args.toList.map (·.operand)
    let .fnDef callee ← src.types[t]? | none
    let summary := info.callSummary parent callee
    if target.isNone then
      if let some request ←
          pendingCall src info parent offset (some t) ops dest false summary then
        return ⟨routes.toList,some request⟩
      let terminal ←
        callRoute src info parent offset (summary.map terminalCallSummary) ops dest false
      return {routes := routes.toList ++ terminal}
    if ((u matches .Cleanup _) || split parent) && branch != some true then
      if branch.isNone then return {routes := routes.toList}
      let call ← match summary.bind (·.unwind) with
        | some effects => callRoute src info parent offset (some (.fromEffects effects)) ops dest false
        | none => pure []
      let call ← headerRoute src info parent offset false call
      return {routes := call.map fun (_,r) => (0,r)}
    let complete :=
      fun (call : List (Nat × Route)) => do
        let call ←
          if tail then tailCallBounds src info parent offset ops dest call else pure call
        return {
          routes :=
            routes.toList ++ (if branch.isSome then call.map fun (_,r) => (0,r) else call)
        }
    if let some (.fnDef (.storage "leak" e)) := src.types[t]? then
      -- The box is consumed. Its storage survives the call, but any
      -- references in its payload retain their own lifetime constraints.
      let [arg] := args.toList | none
      let .Move p := arg.operand | none
      let (box,_) ← (((Translation.placeTy p).run ⟨src,#[]⟩).run ()).toOption
      let (ty,_) ← (((Translation.placeTy dest).run ⟨src,#[]⟩).run ()).toOption
      guard (src.types[box]? == some (.boxed e) && src.types[ty]? == some (.ref .Mut e))
      let owner ← slotOf (plan := info.indices) src p
      let dst ← slotOf (plan := info.indices) src dest
      let payload := extendSlot owner (field 1)
      let paths ← belowSlot (plan := info.indices) src payload
      let links := paths.map fun q => (extendSlot payload q,extendSlot dst (.behind :: q))
      let inputs ← operands src info parent offset [arg.operand]
      return ← complete [(offset,⟨inputs,dst,links,[],[],[(dst,.fresh)],none⟩)]
    if let some (.fnDef (.boxNew e)) := src.types[t]? then
      let [arg] := args.toList | none
      let slot ← slotOf (plan := info.indices) src dest
      if !(← belowSlot (plan := info.indices) src slot).isEmpty then
        let inputs ← operands src info parent offset [arg.operand]
        let payload := extendSlot slot (field 1)
        let (links,statics) ←
          if sharedTree src e then do
            let base ← inputSlot src info.indices arg.operand
            let paths ← belowSlot (plan := info.indices) src base
            guard (!paths.isEmpty)
            pure (paths.map (fun p => (extendSlot base p,payload)),[])
          else
            linksFrom info src arg.operand payload
        return ← complete [(offset,⟨inputs,slot,links,[],[],statics,none⟩)]
      return ← complete []
    if src.types[t]?
        matches some (.fnDef .strLen) | some (.fnDef (.numeric ..))
                | some (.fnDef (.pointerMethod _))
                | some (.fnDef (.intFrom ..)) then
      return ← complete []
    let .fnDef target ← src.types[t]? | none
    if target matches .tryBranch | .fromResidual then
      let [arg] := args.toList | none
      let call ←
        tryRoute src info parent offset (target matches .tryBranch) arg.operand dest
      return ← complete call
    let evidence ←
      match target with
      | .direct .. =>
          pure
            (summary
              <|> info.localSummary t
              -- A captured constructor describes the callee layout. Use
              -- it only if the formal paths exist at this instantiation.
              <|> ((info.inferredConstructor t).bind
                    fun candidate => do
                      let _ ← callRoute src info parent offset (some candidate) ops dest
                      return candidate)
              <|> (info.knownCall t).bind
                    (fun e => knownCallSummary src info.indices e ops dest))
      | .closure .. | .method .. => pure summary
      | .memory "mem_forget" =>
          pure (knownCallSummary src info.indices .noReferenceFlow ops dest)
      | .memory "mem_swap" => pure (knownCallSummary src info.indices .swap ops dest)
      | .memory "mem_replace" =>
          pure (knownCallSummary src info.indices .replace ops dest)
      | .pinNew => pure (some {returns := [((0,[]),field 0)]})
      | .pinGet => pure (some {returns := [((0,field 0),[])]})
      | .strBytes => pure (some {returns := [((0,[]),[])]})
      | .intoFuture => do
          let paths ←
            belowSlot (plan := info.indices) src
              (← slotOf (plan := info.indices) src dest)
          pure (some {returns := paths.map (fun p => ((0,p),p))})
      | _ => none
    if let some request ←
        pendingCall src info parent offset (some t) ops dest true evidence then
      return ⟨routes.toList,some request⟩
    let call ← callRoute src info parent offset evidence ops dest
    return ← complete (← headerRoute src info parent offset true call)
  if let .Call fn args dest target unwind .. := b.terminator.kind then
    Projection.indirectCall src fn args dest target
    let reads ← Projection.readOperand (visitWithMetadata src info.indices info.wideTail) fn
    let start := offset + reads.length
    let ops := args.toList.map (·.operand)
    let summary := info.indirect parent
    if target.isNone then
      if let some request ←
          pendingCall src info parent start none ops dest false summary then
        return ⟨routes.toList,some request⟩
      let terminal ←
        callRoute src info parent start (summary.map terminalCallSummary) ops dest false
      return {routes := routes.toList ++ terminal}
    if (unwind matches .Cleanup _) || split parent then
      if branch.isNone then return {routes := routes.toList}
      if branch == some false then
        let some effects := summary.bind (·.unwind) | return {routes := []}
        let call ←
          callRoute src info parent start (some (.fromEffects effects)) ops dest false
        return {routes := call.map fun (_,r) => (reads.length,r)}
    if let some request ←
        pendingCall src info parent start none ops dest true summary then
      return ⟨routes.toList,some request⟩
    let call ← callRoute src info parent start summary ops dest
    let call ←
      if tail then tailCallBounds src info parent start ops dest call else pure call
    return {
      routes :=
        routes.toList
        ++ (if branch.isSome then call.map fun (_,r) => (reads.length,r) else call)
    }
  return {routes := routes.toList}

/-- Only a pure register assignment or a constructor with one register
    and constant siblings can introduce a product reborrow. -/
def productInput : Rvalue → Option LocalId
  | .Use (.Copy ⟨i,#[]⟩) _ => some i
  | .Aggregate .Tuple args => do
      let [.Copy ⟨i,#[]⟩] := args.toList.filter (fun op => !(op matches .Constant _)) | none
      return i
  | _ => none

structure ProductSite where
  offset : Nat
  original : Route
  loan : Loan
  pre : Path
  dest : Path

def ProductSite.events (site : ProductSite) :=
  (Step.borrowProduct site.loan site.pre site.dest).source

/-- Recheck the actual assignment and its exact transfer. A last-use
    move, a hidden effect, or another component precludes this expansion.
    Offsets here still refer to the original, unexpanded event stream. -/
def productSite (src : Rust.MIR.Function) (info : BorrowInfo) (bb key offset : Nat)
    (st : StatementKind) (uses : List Event) : Option ProductSite := do
  let .Assign ⟨j,#[]⟩ v := st | none
  let i ← productInput v
  guard (i != j && j > src.body.argumentCount)
  let x := register src i
  let y := register src j
  guard (uses == [(x,⟨[],.copy⟩),(y,⟨[],.write⟩)] && !info.moved bb offset)
  let [⟨pre,true,[],none,_⟩] ← registerShape src x info.indices | none
  let [⟨dest,true,[],none,_⟩] ← registerShape src y info.indices | none
  guard (!dest.isEmpty && !pre.contains .behind && !dest.contains .behind)
  match v with
  | .Use .. => guard (pre == dest && src.body.locals[i]? == src.body.locals[j]?)
  | .Aggregate .Tuple _ => guard pre.isEmpty
  | _ => none
  let r : Route := ⟨[⟨(x,[]),false⟩],(y,[]),[((x,pre),(y,dest))],[],[],[],none⟩
  guard (assignment src info bb offset ⟨j,#[]⟩ v == some [(offset,r)])
  return ⟨offset,r,⟨x,y,key,pre ++ [.behind],true⟩,pre,dest⟩

/-- Statement keys include every earlier statement, even when it
    produces no events. An edge row never repeats the parent's loans. -/
def productSites (original : Rust.MIR.Function) (info : BorrowInfo) (bb : Nat)
    : Option (List ProductSite) := do
  if !info.productBlocks.contains bb then return []
  let (f,_) ← phasePlan original.calls info bb
  let b ← f.body.basicBlocks[bb]?
  let (groups,_) ← statementEvents true f (visitWithMetadata f info.indices info.wideTail) original.body bb b false
  let mut key := (f.body.basicBlocks.toList.take bb).foldl (fun n b => n + b.statements.size) 1
  let mut offset := 0
  let mut sites := #[]
  for st in b.statements, uses in groups do
    if let some site := productSite f info bb key offset st.kind uses then
      sites := sites.push site
    offset := offset + uses.length
    key := key + 1
  return sites.toList

def productOffset (sites : List ProductSite) (n : Nat) : Nat :=
  sites.foldl (fun m s => if s.offset < n then m + (s.events.length - 2) else m) n

def blockRoutePlan (src : Rust.MIR.Function) (info : BorrowInfo) (bb : Nat)
    : Option RoutePlan := do
  let plan ← originalRoutePlan src info bb
  let sites ← productSites src info bb
  if sites.isEmpty then return plan
  guard (sites.all fun s => plan.routes.lookup s.offset == some s.original)
  let routes := plan.routes.filterMap fun (n,r) =>
    if sites.any (fun s => s.offset == n) then none else some (productOffset sites n,r)
  return {plan with routes}

/-- Replace exactly the read and write at each certified offset.
    Calls and their unwind effects retain their original order. -/
def productEvents (sites : List ProductSite) (events : List Event) : Option (List Event) := do
  let mut out := #[]
  let mut n := 0
  let mut rest := events
  for site in sites do
    let count := site.offset - n
    guard (n ≤ site.offset && (rest.drop count).take 2 == site.original.events)
    out := out ++ (rest.take count).toArray ++ site.events.toArray
    rest := rest.drop (count + 2)
    n := site.offset + 2
  return out.toList ++ rest

/-- The expanded body and its families are common to every site.
    Validate each row against those same families. -/
def checkedRoutePlan (src : Rust.MIR.Function) (families : Families) (info : BorrowInfo) (bb : Nat)
    : Option RoutePlan := do
  let plan ← blockRoutePlan src info bb
  guard (plan.routes.all fun (_,r) => familyRoute families r)
  return plan

/-- A diagnostic plan can expose a contract parameter only after checking the
    local routes. Reproject with the summary to check the full row and any unwind split. -/
def routePlanAt (src : Rust.MIR.Function) (info : BorrowInfo) (bb : Nat)
    : Option RoutePlan := do
  let (src,families) ← routeInput src info.indices info.callReborrows
  checkedRoutePlan src families info bb

def blockRoutes (src : Rust.MIR.Function) (info : BorrowInfo) (bb : Nat)
    : Option (List (Nat × Route)) := do
  let plan ← blockRoutePlan src info bb
  guard plan.pending.isNone
  return plan.routes

def routesFrom (input : Option (Rust.MIR.Function × Families)) (info : BorrowInfo) (bb : Nat)
    : Option (List (Nat × Route)) := do
  let (src,families) ← input
  let rs ← blockRoutes src info bb
  guard (rs.all fun (_,r) => familyRoute families r)
  return rs

def routesAt (src : Rust.MIR.Function) (info : BorrowInfo) (bb : Nat) :
    Option (List (Nat × Route)) :=
  routesFrom (routeInput src info.indices info.callReborrows) info bb

/-- Separate an allocation payload from the containing product. Only
    direct fields of single-variant products can precede the owner.
    The remainder is relative to the allocation, never to a borrowed
    pointer reached through it. -/
def payloadOwner (m : Rust.MIR.Function) :
    Nat → Nat → Path → Option (Path × Nat × Nat × Path)
  | 0,_,_ => none
  | fuel+1,t,path => do
    match ← m.types[t]? with
    | .boxed elem =>
      guard ((field 1).isPrefixOf path && !path.contains .behind)
      return ([],t,elem,path.drop (field 1).length)
    | .aggregate kind ts =>
      guard (kind.arity == ts.length && match kind with
        | .tuple _ | .closure .. | .adt _ [_] | .tagged _ [_] .. => true
        | _ => false)
      let (u,k) ← ts.zipIdx.find? fun (_,k) => (field k).isPrefixOf path
      let (p,ty,elem,tail) ← payloadOwner m fuel u (path.drop (field k).length)
      return (field k ++ p,ty,elem,tail)
    | _ => none

structure PayloadTransfer where
  owner : Nat
  ownerPath : Path
  ty : Nat
  elem : Nat
  fieldPath : Path
  pointer : Option Nat
  dest : Nat
  following : List Event := []

def PayloadTransfer.position (t : PayloadTransfer) := t.pointer.toList.length

def PayloadTransfer.events (t : PayloadTransfer) : List Event :=
  (t.pointer.toList.map fun i => (i,⟨[],.copy⟩)) ++
    [(t.owner,⟨t.ownerPath ++ field 1 ++ t.fieldPath,.move⟩),(t.dest,⟨[],.write⟩)] ++
    t.following ++ [(t.owner,⟨t.ownerPath ++ field 0,.move⟩),(t.owner,⟨[],.deinit⟩)]

/-- A projection can retain the raw base read, or already identify
    the payload by its complete owner path. In either case consume
    exactly that payload, then the matching header, before retiring
    the product. No sibling is an argument to the release provider. -/
def payloadTransfer (src : Rust.MIR.Function) (xs : List Event) : Option PayloadTransfer := do
  let (ptr,rest) := match xs with
    | (i,⟨[],.copy⟩) :: rest => (some i,rest)
    | _ => (none,xs)
  let (i,⟨path,.copy⟩) :: (j,⟨[],.write⟩) :: rest := rest | none
  let some (k,⟨[],.move⟩) := rest.getLast? | none
  guard (i == k && i != j && ptr != some i && ptr != some j)
  guard (rest.dropLast.all fun e =>
    e.1 != i && ptr != some e.1 && !(e.1 == j && e.2.action == .write))
  let t ← src.body.locals[MIR.sourceLocal src.body.argumentCount i]?
  let (pre,ty,elem,tail) ← payloadOwner src path.length t path
  return ⟨i,pre,ty,elem,tail,ptr,j,rest.dropLast⟩

def eventInput (src : Rust.MIR.Function) (info : BorrowInfo) : Option Rust.MIR.Function := do
  guard (src.body.argumentCount < src.body.locals.size)
  checkedAccessBody src info.indices info.callReborrows

/-- The tag is the sibling following the final variant. A
    discriminant read of an inline field can therefore survive a
    partial move of any one of its payloads. Keep the index and
    pointer reads and use the type of the actual projected member.
    A whole register still uses its ordinary register observation. -/
def projectedTag (src : Rust.MIR.Function) (p : Place) (xs : List Event) : List Event := Id.run do
  if p.projection.isEmpty then return xs
  let (i,⟨path,.inspect⟩) :: pre := xs.reverse | return xs
  if path.isEmpty || path.contains .behind then return xs
  let some ty := (Projection.ownerType src p).bind (src.types[·]?) | return xs
  let count := match ty with
    | .aggregate .option _ | .aggregate .result _ => 2
    | .aggregate (.adt _ ns) _ | .aggregate (.tagged _ ns ..) _ => ns.length
    | _ => 0
  if count < 2 then return xs
  return pre.reverse ++ [(i,⟨path ++ List.replicate count .right,.inspect⟩)]

/-- An open parameter can require a separate outcome row even before a
    concrete unwind summary is available. -/
def eventsFrom (reported : Rust.MIR.Function → BasicBlockId → Bool)
    (input : Option Rust.MIR.Function) (info : BorrowInfo) (bb : Nat)
    : Option (List Event × List Nat) := do
  let src ← input
  let access := src
  let original := src.body
  let src := src.calls
  let split := reported src
  let (parent,branch) ← sourceBlock src bb split
  let (src,activations) ← phasePlan src info parent
  let (xs,next) ← projectBlock true src (visitWithMetadata src info.indices info.wideTail) bb original split
    (projectedTag src)
  let mut count := 0
  if branch.isSome || !activations.isEmpty then
    let b ← src.body.basicBlocks[parent]?
    let (groups,_) ←
      statementEvents true src (visitWithMetadata src info.indices info.wideTail) original parent b false
    count := (groups.map List.length).sum
  let offset := if branch.isSome then count + activations.length else 0
  let xs :=
    if branch.isSome || activations.isEmpty then
      xs
    else
      xs.take count ++ activations ++ xs.drop count
  let release := info.releaseAfter parent
  if release && src.body.basicBlocks[parent]?.any (·.terminator.kind matches .Drop ..) then
    guard (branch.isNone && !info.retireOwner parent && activations.isEmpty)
    let t ← payloadTransfer src xs
    guard (info.moved parent t.position &&
      xs.zipIdx.all fun (_,n) => n == t.position || !info.moved parent n)
    return (t.events,next)
  if info.retireOwner parent then
    guard (branch.isNone && info.silentDrop parent && info.moved parent 0)
    let [(i,⟨path,.copy⟩),(j,⟨[],.write⟩),(k,⟨[],.move⟩)] := xs | none
    guard (i == k && i != j && !path.isEmpty && !path.contains .behind)
    return ([(i,⟨path,.move⟩),(j,⟨[],.write⟩),(i,⟨[],.deinit⟩)],next)
  let mut events : List Event ←
    (xs.zipIdx offset).mapM
      fun ((i,u),n) => do
        if info.moved parent n then
          guard (u.action = .copy)
          return (i,{u with action := .move})
        return (i,u)
  if info.silentDrop parent then
    let b ← src.body.basicBlocks[parent]?
    if let .Drop p target unwind true none := b.terminator.kind then
      if !p.projection.isEmpty then
        guard (branch.isNone && (info.dropEffects parent).isNone &&
          Projection.replacesPlace src p target unwind)
        let some (i,⟨path,.destroy⟩) := events.getLast? | none
        guard ((i,path) == (← slotOf src p info.indices))
        events := events.dropLast
  if branch.isNone && info.productBlocks.contains parent then
    events ← productEvents (← productSites access info parent) events
  if release then
    guard (!info.silentDrop parent && !info.retireOwner parent && activations.isEmpty)
    events ← (← headerCall src info parent).events branch events
  return (events,next)

def sourceEventsWithSplit (reported : Rust.MIR.Function → BasicBlockId → Bool)
    (src : Rust.MIR.Function) (info : BorrowInfo) (bb : Nat) :
    Option (List Event × List Nat) :=
  eventsFrom reported (eventInput src info) info bb

def sourceEvents (src : Rust.MIR.Function) (info : BorrowInfo) (bb : Nat)
    : Option (List Event × List Nat) :=
  sourceEventsWithSplit info.splitUnwind src info bb

end Rust.Translation
