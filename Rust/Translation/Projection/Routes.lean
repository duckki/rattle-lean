-- Local: Preserve typed reference flow while projecting lean-miri accesses.
module

public import Rust.Translation.Projection.Indices
public import Rust.Translation.Projection.Box
public import Rust.Translation.Projection.Reborrow
public import Rust.Translation.Emit.Context
public import Rust.BorrowSafety.Analysis.Families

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
  -- Paths of shared result components with an independent static origin.
  statics : List Path := []
  -- Each specified result is an independent exclusive allocation. Its
  -- freshness and duration are part of the external callee contract.
  fresh : List Path := []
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
  indices : SliceIndices := .whole
  regions : Flow.Regions := {}
  call : BasicBlockId → DefId → Option CallSummary := fun _ _ => none
  method : BasicBlockId → Nat → Nat → Option CallSummary := fun _ _ _ => none
  dropEffects : BasicBlockId → Option DropSummary := fun _ => none
  -- Optimized MIR sometimes replaces a last-use move with Copy.
  -- This fact must come from source evidence, never from a loan witness.
  moved : BasicBlockId → Nat → Bool := fun _ _ => false
  -- One-based statement keys where an unretagged Copy into a temporary
  -- represents an exclusive reborrow of the copied mutable reference.
  reborrows : List Nat := []
  -- Block and zero-based argument position of an implicit &mut *receiver.
  callReborrows : List (BasicBlockId × Nat) := []
  -- Global statement key (one-based) and activating call block.
  -- Optimized MIR can erase the distinction between implicit and
  -- explicit mutable borrows. Only source evidence may restore it.
  activations : List (Nat × BasicBlockId) := []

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
    | _ => none).isSome

structure Component where
  path : Path
  mutable : Bool
  variants : List Path := []
  -- Recursive owners and slice elements denote families indexed by suffixes.
  -- Its type index must agree at both ends of a whole-family move.
  family : Option Family.Key := none

def Component.below (p : Path) (c : Component) : Component :=
  {c with path := p ++ c.path, variants := c.variants.map (p ++ ·)}

def Component.inVariant (tag : Nat) (c : Component) : Component :=
  let child := c.below (List.replicate tag .right ++ field 0)
  {child with variants := [] :: child.variants}

-- Keep distinct element identities for whole-array moves and returns.
-- By default a dynamic index uses one overlapping loan tree. A stable
-- index with a known value can select the corresponding array slot.
def elementSlot (i : Nat) : Path := .left :: field i

-- A recursive owner can have infinitely many payload paths. It has no
-- borrowed slots if the entire reachable type graph contains no references.
-- Revisiting a node does not settle the other fields waiting to be visited.
def ownedOnly (src : Rust.MIR.Function) (root : TyId)
    (hidden : TyId → Option TyId := fun _ => none)
    : Bool :=
  Id.run do
    let mut pending := [root]
    let mut seen := []
    for _ in [:src.types.size] do
      let t :: rest := pending | break
      seen := t :: seen
      let some kind := src.types[t]? | return false
      let children ←
        match kind with
        | .aggregate _ fields => pure fields
        | .boxed e | .array e _ | .slice e | .maybeUninit e | .raw _ e => pure [e]
        | .unit | .bool | .int _ | .float _ | .fnPtr .. => pure []
        | _ => return false
      pending :=
        ((hidden t).toList ++ children ++ rest).eraseDups.filter
          (fun i => !seen.contains i)
    return pending.isEmpty

-- Only shared references can use CanRoute's uniform representative.
def sharedTree (src : Rust.MIR.Function) (t : TyId) : Bool :=
  match src.types[t]? with
  | some (.aggregate (.adt _ [1,n]) (leaf :: children)) =>
      n > 0
      && children.length == n
      && (match src.types[leaf]? with
          | some (.ref .Not e) =>
              (src.types[e]? matches some .bool | some (.int _) | some (.float _))
          | _ => false)
      && children.all
          (fun e =>
            match src.types[e]? with
            | some (.boxed u) => u == t
            | _ => false)
  | _ => false

-- Read one nominal node completely before traversing any boxed edge.
-- Keeping the declaring type index distinguishes fields of mutually
-- recursive types even when both have the same path and erased type.
def familyNode (src : Rust.MIR.Function) (t : TyId) : Option Family.Layout := do
  let .aggregate kind ts ← src.types[t]? | none
  let (_,arities) ← kind.nominal
  guard (arities.sum == ts.length)
  let mut start := 0
  let mut fields := #[]
  let mut edges := #[]
  for n in arities, tag in [:arities.length] do
    for i in [:n] do
      let p := List.replicate tag Rattle.Typing.Side.right ++ field i
      match ← src.types[← ts[start + i]?]? with
      | .boxed u => edges := edges.push (t,p ++ field 1,u)
      | .ref m e =>
          guard (src.types[e]? matches some .bool | some (.int _) | some (.float _))
          fields := fields.push (t,p,m matches .Mut)
      | .unit | .bool | .int _ | .float _ => pure ()
      | _ => none
    start := start + n
  return ⟨fields.toList,edges.toList⟩

-- Each iteration visits a new type, independently of the depth of a
-- runtime value. Only summarize at a recursive edge. Ordinary boxes
-- retain the existing concrete field projection.
def exclusiveFamily (src : Rust.MIR.Function) (t : TyId) : Option Family.Layout := do
  -- Scalar boxes and other non-nominal owners have no graph to traverse.
  let some (.aggregate kind _) := src.types[t]? | none
  guard kind.nominal.isSome
  let mut pending := [t]
  let mut seen := []
  let mut layout : Family.Layout := ⟨[],[]⟩
  for _ in [:src.types.size] do
    let i :: rest := pending | break
    let node ← familyNode src i
    seen := i :: seen
    pending :=
      (rest ++ node.edges.map (·.2.2)).eraseDups.filter (fun k => !seen.contains k)
    layout := ⟨layout.fields ++ node.fields, layout.edges ++ node.edges⟩
  guard
    (pending.isEmpty
      && layout.edges.any (fun e => e.2.2 == t)
      && layout.fields.any (·.2.2))
  guard (layout.fields.map layout.slot).Nodup
  return layout

def familyComponents (t : TyId) (layout : Family.Layout) : List Component :=
  layout.fields.map fun label => ⟨layout.slot label,label.2.2,[],some (t,label)⟩

-- One slot per declaration in a slice element, independent of the
-- runtime length. The suffix selects an element within the family.
-- A bare shared reference has a uniform, copyable origin group.
def sliceComponents (ty : TyId) : List Component → List Component
  | [⟨[],false,[],none⟩] => [⟨[.left],false,[],none⟩]
  | elements =>
      elements.map
        fun c =>
          ⟨.left :: c.path,c.mutable,[],some (ty,ty,c.path,c.mutable)⟩

-- Distinguished indices have independent slots. All other elements
-- stay under a disjoint residual prefix with the original family rules.
def indexedComponents (plan : SliceIndices) (ty : TyId) (cs : List Component) :=
  if plan matches .whole then
    sliceComponents ty cs
  else
    (List.range plan.count).flatMap (fun i => cs.map (Component.below (elementSlot i)))
    ++ (sliceComponents ty cs).map (Component.below [.right])

def shapeWith (plan : SliceIndices) (src : Rust.MIR.Function)
    : Nat → TyId → Option (List Component)
  | 0, _ => none
  | fuel + 1, ty => do
      match ← src.types[ty]? with
      | .borrowFamily =>
          -- One exclusive root for every suffix of the hidden payload.
          -- The type slot distinguishes compiler types even if their
          -- layouts happen to coincide.
          return [⟨field 1,true,[],some (ty,ty,[],true)⟩]
      | .repeatLengths _ => none
      | .ref m t =>
          let inside ← shapeWith plan src fuel t
          -- Retain nested family slots in borrowed views. Access to a
          -- view still requires the outer reference and all parent loans.
          return ⟨[],m matches .Mut,[],none⟩ :: inside.map (Component.below [.behind])
      | .raw .Mut t =>
          if src.types[t]? matches some .taskContext then return [⟨[],true,[],none⟩]
          return []
      | .boxed t =>
          if sharedTree src t then return [⟨field 1,false,[],none⟩]
          if let some layout := exclusiveFamily src t then
            return familyComponents t layout
          -- Field zero is the compiler's pointer. Preserve all reference
          -- components in the owned payload at a distinct location.
          if src.types[t]? matches some (.aggregate ..) | some (.array ..) then
            if ownedOnly src t then return []
          return (← shapeWith plan src fuel t).map (Component.below (field 1))
      | .aggregate (.tuple _) ts | .aggregate (.closure ..) ts =>
          let fields ←
            ts.zipIdx.mapM
              fun (t,i) => do
                return (← shapeWith plan src fuel t).map (Component.below (field i))
          return fields.flatten
      | .aggregate (.adt _ arities) ts | .aggregate (.tagged _ arities ..) ts =>
          guard (arities.sum == ts.length)
          let mut start := 0
          let mut refs := #[]
          for n in arities, tag in [:arities.length] do
            for i in [:n] do
              let children ← shapeWith plan src fuel (← ts[start + i]?)
              let pre := List.replicate tag Rattle.Typing.Side.right ++ field i
              for child in children do
                let child := child.below pre
                refs :=
                  refs.push
                    (if arities.length > 1 then
                        {child with variants := [] :: child.variants}
                      else
                        child)
            start := start + n
          return refs.toList
      | .aggregate .option [t] =>
          return (← shapeWith plan src fuel t).map (Component.inVariant 1)
      | .aggregate .result [t,e] =>
          return (← shapeWith plan src fuel t).map (Component.inVariant 0)
          ++ (← shapeWith plan src fuel e).map (Component.inVariant 1)
      | .array t n =>
          let refs ← shapeWith plan src fuel t
          if refs.isEmpty then return []
          return (List.range n).flatMap
            fun i => refs.map (Component.below (elementSlot i))
      | .slice t => return indexedComponents plan ty (← shapeWith plan src fuel t)
      | .aggregate _ ts =>
          for t in ts do
            guard (← shapeWith plan src fuel t).isEmpty
          return []
      | _ => return []

abbrev shape := shapeWith .whole

def components (src : Rust.MIR.Function) (fuel : Nat) (ty : TyId)
    : Option (List (Path × Bool)) := do
  return (← shape src fuel ty).map fun c => (c.path,c.mutable)

def register (src : Rust.MIR.Function) (i : LocalId) :=
  MIR.logicalLocal src.body.argumentCount i

-- The optimized Box path has one owning binding and a fresh
-- pointer temporary per access. Keep the pointer read and charge the
-- pointee access to the owner, so a move or drop invalidates both fields.
-- Accept an incoming Box, a single allocation or a move into the
-- binding at entry (for example a consuming closure's captured Box).
def boxOwner (src : Rust.MIR.Function) (ptr elem : Nat) : Option Nat := do
  guard (ptr > src.body.argumentCount)
  guard (!sharedTree src elem && (exclusiveFamily src elem).isNone)
  let _ ← shape src src.types.size elem
  let mut owner := none
  for b in src.body.basicBlocks do
    for st in b.statements do
      if let .Assign ⟨i,#[]⟩ value := st.kind then
        if i == ptr then
          guard owner.isNone
          let .Cast .BoxDerefTransmute (.Copy ⟨ownerId,#[.Field 0 _]⟩) _ := value | none
          owner := some ownerId
  let some i := owner | none
  let .boxed e ← src.types[← src.body.locals[i]?]? | none
  guard (elem == e && i != 0)
  let mut bound := decide (i ≤ src.body.argumentCount)
  for b in src.body.basicBlocks, bb in [:src.body.basicBlocks.size] do
    for st in b.statements do
      if let .Assign p value := st.kind then
        if p.localId == i then
          guard (!bound && bb == 0 && p.projection.isEmpty)
          let .Use (.Move q) _ := value | none
          let (t,_) ← (((Translation.placeTy q).run ⟨src,#[]⟩).run ()).toOption
          guard (src.body.locals[i]? == some t)
          bound := true
        match value with
        | .Ref _ _ q | .RawPtr _ q =>
            guard
              (q.localId != i && (q.localId != ptr || (q.projection matches #[.Deref])))
        | _ => pure ()
    -- An allocation at entry must never rebind a live pointer on a back edge.
    match b.terminator.kind with
    | .Call fn _ dest target .. =>
        guard (dest.localId != ptr && target != some 0)
        if dest.localId == i then
          guard (!bound && bb == 0 && dest.projection.isEmpty)
          let .Constant ⟨_,_,.Val .ZeroSized t⟩ := fn | none
          let .fnDef (.boxNew _) ← src.types[t]? | none
          bound := true
    | .Goto target _ | .Drop _ target .. | .Assert _ _ _ target .. => guard (target != 0)
    | .SwitchInt _ arms =>
        guard (arms.otherwise != 0 && arms.cases.all fun (.Case _ target) => target != 0)
    | _ => pure ()
  guard bound
  return i

-- Without an index distinction, copy a shared reference or dereference
-- the selected element. Updating a single member needs a separate slot.
inductive SliceElement where
  | plain
  | shared
  | exclusive

def sliceSelection : List Component → Option SliceElement
  | [] => some .plain
  | [⟨[],m,[],none⟩] => some (if m then .exclusive else .shared)
  | _ => none

-- Record each dynamic index read before accessing the selected subtree.
-- Keep overlapping paths unless the plan distinguishes the elements.
def projectPlace (src : Rust.MIR.Function) (p : Place) (select : Bool := false)
    (plan : SliceIndices := .whole)
    : Option (List Input × Slot) := do
  guard (p.localId < src.body.locals.size)
  let localTy ← src.body.locals[p.localId]?
  let mut ty := localTy
  if let #[.Deref] := p.projection then
    if let .raw _ elem ← src.types[ty]? then
      let owner ← boxOwner src p.localId elem
      return ([⟨(register src p.localId,[]),false⟩], (register src owner,field 1))
  let mut indices := #[]
  let mut path : Path := []
  let mut variant := none
  let mut selected := false
  let mut element := SliceElement.plain
  for step in p.projection do
    guard (!selected)
    unless element matches .plain do
      guard (step matches .Deref)
      element := .plain
    -- A family supports whole transfers. Its logical root is never a
    -- physical MIR field and cannot be selected by a place projection.
    guard (src.types[ty]? != some .borrowFamily)
    match step with
    | .Downcast _ tag =>
        guard variant.isNone
        variant := some tag
    | .Field i t =>
        ty := t
        path := path ++ List.replicate (variant.getD 0) .right ++ field i
        variant := none
    | .Deref =>
        guard variant.isNone
        match ← src.types[ty]? with
        | .ref _ t =>
            ty := t
            path := path ++ [.behind]
        | .boxed t =>
            if path == [.behind] && (exclusiveFamily src t).isSome then
              guard
                ((src.types[localTy]? matches some (.ref .Mut _))
                  && Projection.BoxBorrow.borrowsRoot src localTy)
            else
              let refs ← shapeWith plan src src.types.size ty
              guard (!sharedTree src t && refs.all (·.family.isNone))
            ty := t
            path := path ++ field 1
        | _ => none
    | .Subslice lo hi fromEnd =>
        -- A terminal range borrows the whole underlying sequence. Do
        -- not assume disjointness, or forget any reference components.
        guard variant.isNone
        match ← src.types[ty]? with
        | .array t n =>
            guard
              (!fromEnd && lo ≤ hi && hi ≤ n && (← shape src src.types.size t).isEmpty)
        | .slice t => guard (fromEnd && (← shape src src.types.size t).isEmpty)
        | _ => none
        selected := true
    | .ConstantIndex offset minimum fromEnd =>
        guard variant.isNone
        match ← src.types[ty]? with
        | .array t n =>
            guard (MIR.validIndex offset minimum fromEnd (some n))
            let i := if fromEnd then n - offset else offset
            let refs ← shape src src.types.size t
            path := path ++ (if refs.isEmpty then [.left] else elementSlot i)
            ty := t
        | .slice t =>
            guard (MIR.validIndex offset minimum fromEnd none)
            if plan matches .whole then
              element ← sliceSelection (← shape src src.types.size t)
              path := path ++ [.left]
            else
              path := path ++ elementSlot (← plan.constant offset minimum fromEnd)
            ty := t
        | _ => none
    | .Index i =>
        match ← src.types[ty]? with
        | .array t n =>
            let refs ← shape src src.types.size t
            if let .stable values := plan then
              let k ← values.lookup i
              guard (k < n)
              path := path ++ (if refs.isEmpty then [.left] else elementSlot k)
            else
              match refs with
              | [] => pure ()
              | [⟨[],false,[],none⟩] =>
                  guard (select && n > 0)
                  selected := true
              | _ => none
              path := path ++ [.left]
            ty := t
        | .slice t =>
            if plan matches .whole then
              element ← sliceSelection (← shape src src.types.size t)
              path := path ++ [.left]
            else
              path := path ++ elementSlot (← plan.dynamic i)
            ty := t
        | _ => none
        guard variant.isNone
        let .int .usize ← src.types[← src.body.locals[i]?]? | none
        indices := indices.push (Input.mk (register src i,[]) false)
    | .OpaqueCast i | .UnwrapUnsafeBinder i => guard (ty == i)
    | _ => none
  guard variant.isNone
  unless element matches .plain do
    guard (select && (element matches .shared))
  return (indices.toList,(register src p.localId,path))

def slotOf (src : Rust.MIR.Function) (p : Place) (plan : SliceIndices := .whole)
    : Option Slot :=
  Prod.snd <$> projectPlace src p false plan

def visitPlace (src : Rust.MIR.Function) (plan : SliceIndices := .whole)
    : Visitor Event :=
  fun p action => do
    let (indices,(i,path)) ← projectPlace src p (action == .copy) plan
    guard (indices.isEmpty || action != .move)
    return indices.map Input.event ++ [(i,⟨path,action⟩)]

-- A root reborrow exposes one node for every local of the receiver type.
-- Boxes underneath that node remain whole recursive families.
def borrowedBoxRoot (src : Rust.MIR.Function) (t : TyId) : Option TyId := do
  let .ref .Mut box ← src.types[t]? | none
  let .boxed elem ← src.types[box]? | none
  guard ((exclusiveFamily src elem).isSome)
  guard (Projection.BoxBorrow.borrowsRestoredRoot src t)
  return elem

-- A newly allocated box retains distinct immediate origins.
def ordinaryLocalShape (src : Rust.MIR.Function) (i : LocalId) (t : TyId)
    (plan : SliceIndices)
    : Option (List Component) := do
  if let some (.boxed e) := src.types[t]? then
    if (exclusiveFamily src e).isSome
        && src.calls.body.basicBlocks.any
            (fun b =>
              match b.terminator.kind with
              | .Call (.Constant ⟨_,_,.Val .ZeroSized fn⟩) _ ⟨j,#[]⟩ .. =>
                  i == j && src.types[fn]? == some (.fnDef (.boxNew e))
              | _ => false) then
      return (← shapeWith plan src src.types.size e).map (Component.below (field 1))
  shapeWith plan src src.types.size t

def localShape (src : Rust.MIR.Function) (i : LocalId) (t : TyId)
    (plan : SliceIndices := .whole)
    : Option (List Component) :=
  match borrowedBoxRoot src t with
  | none => ordinaryLocalShape src i t plan
  | some elem => do
      let members ← shapeWith plan src src.types.size elem
      return ⟨[],true,[],none⟩ :: members.map (Component.below (.behind :: field 1))

def registerShape (src : Rust.MIR.Function) (i : Nat) (plan : SliceIndices := .whole)
    : Option (List Component) := do
  let n := src.body.argumentCount
  let slot := MIR.sourceLocal n i
  localShape src slot (← src.body.locals[slot]?) plan

def fieldsOf (src : Rust.MIR.Function) (i : Nat) (plan : SliceIndices := .whole)
    : Option (List (Path × Bool)) := do
  return (← registerShape src i plan).map fun c => (c.path,c.mutable)

def variantsOf (src : Rust.MIR.Function) (s : Slot) (plan : SliceIndices := .whole)
    : Option (List Path) := do
  let refs ← registerShape src s.1 plan
  return (← refs.find? (fun c => c.path == s.2)).variants

def belowSlot (src : Rust.MIR.Function) (s : Slot) (plan : SliceIndices := .whole)
    : Option (List Path) := do
  return (← fieldsOf src s.1 plan).filterMap
    fun (p,_) =>
      if s.2.isPrefixOf p then some (p.drop s.2.length) else none

def extendSlot (s : Slot) (p : Path) : Slot := (s.1,s.2 ++ p)

def inputSlot (src : Rust.MIR.Function) (plan : SliceIndices) : Operand → Option Slot
  | .Copy p | .Move p => slotOf src p plan
  | _ => none

def operands (src : Rust.MIR.Function) (info : BorrowInfo) (bb offset : Nat)
    (ops : List Operand)
    : Option (List Input) := do
  let mut inputs := #[]
  for op in ops do
    match op with
    | .Constant _ | .RuntimeChecks _ => pure ()
    | .Copy p | .Move p =>
        let (indices,slot) ← projectPlace src p (op matches .Copy _) info.indices
        inputs := inputs ++ indices.toArray
        let move := (op matches .Move _) || info.moved bb (offset + inputs.size)
        guard (indices.isEmpty || !move)
        inputs := inputs.push (Input.mk slot move)
  return inputs.toList

def linksFrom (plan : SliceIndices) (src : Rust.MIR.Function) (op : Operand) (dest : Slot)
    : Option (List (Slot × Slot) × List (Slot × Duration)) := do
  let paths ← belowSlot (plan := plan) src dest
  if paths.isEmpty then return ([],[])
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
  let (indices,s) ←
    match op with
    | .Copy p => projectPlace src p true plan
    | .Move p => projectPlace src p false plan
    | _ => none
  if !indices.isEmpty then
    -- An unspecialized index contributes all array candidates or
    -- the shared slice group. A specialized one identifies its slot.
    let alternatives ← belowSlot (plan := plan) src s
    guard ((op matches .Copy _) && paths == [[]] && !alternatives.isEmpty)
    return (alternatives.map (fun q => (extendSlot s q,dest)),[])
  return (paths.map (fun p => (extendSlot s p,extendSlot dest p)),[])

def assignment (src : Rust.MIR.Function) (info : BorrowInfo) (bb offset : Nat)
    (dst : Place) (value : Rvalue)
    : Option (List (Nat × Route)) := do
  let (address,dest) ← projectPlace src dst false info.indices
  if (← belowSlot (plan := info.indices) src dest).isEmpty then
    -- Metadata consumes an operand without propagating its reference.
    if let .UnaryOp .PtrMetadata op := value then
      let inputs ← operands src info bb offset [op]
      return [(offset,⟨inputs ++ address,dest,[],[],[],[],none⟩)]
    if let .Discriminant p := value then
      if p.projection matches #[.Deref] then return []
      let (indices,slot) ← projectPlace src p false info.indices
      if !(← belowSlot (plan := info.indices) src slot).isEmpty then
        return [(offset,⟨indices ++ [⟨slot,false⟩] ++ address,dest,[],[],[],[],none⟩)]
    return []
  if let .ThreadLocalRef _ := value then
    guard dest.2.isEmpty
    return [(offset,Route.threadLocal dest.1)]
  let (ops,parts,inactive) ←
    match value with
    | .Ref .. => return []
    | .CopyForDeref p => do
        pure ([.Copy p],[← linksFrom info.indices src (.Copy p) dest],[])
    | .Repeat op count => do
        let (destTy,_) ← (((Translation.placeTy dst).run ⟨src,#[]⟩).run ()).toOption
        let .array _ n ← src.types[destTy]? | none
        match src.types.back? with
        | some (.repeatLengths counts) => guard (counts[count]? == some (some n))
        | _ => guard (count == n)
        let pairs ←
          (List.range n).mapM
            fun i => linksFrom info.indices src op (extendSlot dest (elementSlot i))
        pure ([op],pairs,[])
    | .Cast .Transmute op _ =>
        -- Only rustc's opaque task context preserves a reference through
        -- NonNull. An arbitrary raw address cannot acquire a loan here.
        let (t,_) ← (((Translation.placeTy dst).run ⟨src,#[]⟩).run ()).toOption
        let e ←
          match ← src.types[t]? with
          | .ref .Mut e | .raw .Mut e => some e
          | _ => none
        guard (src.types[e]? matches some .taskContext)
        pure ([op],[← linksFrom info.indices src op dest],[])
    | .WrapUnsafeBinder op _
    | .Use op _
    | .Cast .Subtype op _
    | .Cast (.PointerCoercion .Unsize _) op _ => do
        pure ([op],[← linksFrom info.indices src op dest],[])
    | .Aggregate .Tuple xs
    | .Aggregate (.Closure ..) xs
    | .Aggregate (.CoroutineClosure ..) xs => do
        let pairs ←
          xs.toList.zipIdx.mapM
            fun (op,i) =>
              linksFrom info.indices src op (extendSlot dest (field i))
        pure (xs.toList,pairs,[])
    | .Aggregate (.Array _) xs => do
        let pairs ←
          xs.toList.zipIdx.mapM
            fun (op,i) =>
              linksFrom info.indices src op (extendSlot dest (elementSlot i))
        pure (xs.toList,pairs,[])
    | .Aggregate (.Adt _ tag _ none none) xs => do
        let pre := List.replicate tag Rattle.Typing.Side.right
        let pairs ←
          xs.toList.zipIdx.mapM
            fun (op,i) =>
              linksFrom info.indices src op (extendSlot dest (pre ++ field i))
        let unused :=
          (← belowSlot (plan := info.indices) src dest).filter
            fun p => !(pre ++ [Rattle.Typing.Side.left]).isPrefixOf p
        pure (xs.toList,pairs,unused.map (extendSlot dest))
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

def callRoute (src : Rust.MIR.Function) (info : BorrowInfo) (bb offset : Nat)
    (evidence : Option CallSummary) (ops : List Operand) (dst : Place)
    (writesResult := true)
    : Option (List (Nat × Route)) := do
  let (address,dest) ← projectPlace src dst false info.indices
  let inputs ← operands src info bb offset ops
  let refs ← inputs.mapM fun i => belowSlot (plan := info.indices) src i.slot
  let results ←
    if writesResult then belowSlot (plan := info.indices) src dest else pure []
  let scalar := refs.flatten.isEmpty && results.isEmpty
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
  let outputs := returned.map Prod.snd ++ summary.statics ++ summary.fresh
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
      && summary.requires.isEmpty
      && summary.installs.isEmpty
      && summary.views.isEmpty then
    return []
  let actual :=
    fun (formal : Slot) => do
      let s ← inputSlot src info.indices (← ops[formal.1]?)
      guard (formal.2 ∈ (← belowSlot (plan := info.indices) src s))
      return extendSlot s formal.2
  let links ← returned.mapM fun (s,p) => do pure (← actual s,extendSlot dest p)
  let requires ←
    summary.requires.mapM fun (s,n) => do pure (← actual s,Requirement.region n)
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
  return [(
            offset,
            ⟨
              arguments,
              dest,
              links,
              requires ++ writes ++ views,
              absent.map (extendSlot dest),
              staticSlots ++ fresh,
              effect
            ⟩
          )]

-- rustc can return a mutable reborrow through a cell or a slice
-- as an unretagged pointer copy. Restore the two dereferences. The
-- borrow judgment checks both lifetimes, including strict shortening.
def reborrowReturn (src : Rust.MIR.Function) (info : BorrowInfo) (bb : Nat)
    : Option Rust.MIR.Function := do
  let b ← src.body.basicBlocks[bb]?
  unless b.terminator.kind matches .Return do
    return src
  let some last := b.statements.toList.getLast? | return src
  let .Assign ⟨0,#[]⟩ (.Use (.Copy p) .No) := last.kind | return src
  let .ref .Mut outer ← src.types[← src.body.locals[p.localId]?]? | return src
  let some elem :=
    match p.projection with
    | #[.Deref] => some outer
    | #[.Deref,.Index ..] | #[.Deref,.ConstantIndex ..] =>
        match src.types[outer]? with
        | some (.slice t) => some t
        | _ => none
    | _ => none
  | return src
  let .ref .Mut inner ← src.types[elem]? | return src
  unless 0 < p.localId && p.localId ≤ src.body.argumentCount do
    return src
  unless (← shape src src.types.size inner).isEmpty do
    return src
  guard (src.body.locals[0]? == some elem)
  guard (info.regions.region (src.body.argumentCount,[])).isSome
  guard (info.regions.region (register src p.localId,[])).isSome
  let place := {p with projection := p.projection.push .Deref}
  let kind := StatementKind.Assign ⟨0,#[]⟩ (.Ref .Erased (.Mut .Default) place)
  let code := b.statements.set! (b.statements.size - 1) {last with kind}
  let blocks := src.body.basicBlocks.set! bb {b with statements := code}
  return {src with body := {src.body with basicBlocks := blocks}}

-- Prepare a projection only. The executable body always contains the
-- original mutable borrow. At a call with cleanup, the activation belongs
-- to the common block, before either edge evaluates the call arguments.
def phasePlan (src : Rust.MIR.Function) (info : BorrowInfo) (parent : Nat)
    : Option (Rust.MIR.Function × List Event) := do
  let src ← reborrowReturn src info parent
  if info.activations.isEmpty && info.reborrows.isEmpty then return (src,[])
  guard info.reborrows.Nodup
  guard (info.activations.map Prod.fst).Nodup
  let mut blocks := src.body.basicBlocks
  let mut offset := 1
  let mut events := #[]
  let mut seen := 0
  for b in src.body.basicBlocks, bb in [:src.body.basicBlocks.size] do
    let mut statements := b.statements
    for st in b.statements, n in [:b.statements.size] do
      let key := offset + n
      if info.reborrows.contains key then
        let .Assign ⟨i,#[]⟩ (.Use (.Copy p) .No) := st.kind | none
        guard (i > src.body.argumentCount && i != p.localId)
        let (t,_) ← (((Translation.placeTy p).run ⟨src,#[]⟩).run ()).toOption
        let .ref .Mut _ ← src.types[t]? | none
        guard (src.body.locals[i]? == some t)
        let place := {p with projection := p.projection.push .Deref}
        let kind := StatementKind.Assign ⟨i,#[]⟩ (.Ref .Erased (.Mut .Default) place)
        statements := statements.set! n {st with kind}
        seen := seen + 1
      else if let some call := info.activations.lookup key then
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
  guard (seen == info.activations.length + info.reborrows.length)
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
  let mut temps := #[]
  let mut blocks := #[]
  for b in src.body.basicBlocks do
    let mut code := b.statements
    for i in [1:code.size] do
      let prev ← code[i - 1]?
      let next ← code[i]?
      if let some (tmp,kind) := foldDeref src prev.kind next.kind then
        temps := temps.push tmp
        code := (code.set! (i - 1) {prev with kind := .Nop}).set! i {next with kind}
    blocks := blocks.push {b with statements := code}
  if temps.isEmpty then return src
  let result := {src with body := {src.body with basicBlocks := blocks}}
  Projection.unusedTemps result temps
  return result

-- The phase plan rewrites statements without changing the types,
-- local indices or allocation destinations used by the projection.
abbrev Families := List (Slot × Family.Key)

def routeInput (src : Rust.MIR.Function) (plan : SliceIndices := .whole)
    (calls : List (BasicBlockId × Nat) := [])
    : Option (Rust.MIR.Function × Families) := do
  plan.validate src
  let src ← accessBody src calls
  let normalized := src.calls
  let mut families := []
  for t in normalized.body.locals, i in [:normalized.body.locals.size] do
    for c in ← localShape normalized i t plan do
      if let some id := c.family then
        families := ((register normalized i,c.path),id) :: families
  return (src,families)

-- Check summaries before splitting possible origins. In particular,
-- a family cannot be fabricated as a fresh scalar, split by a call,
-- or merged with another family. Each link moves every suffix intact.
def familyRoute (families : Families) (r : Route) : Bool :=
  families.isEmpty
  || (r.constants.all (fun (dst,_) => (families.lookup dst).isNone)
      && r.links.all
          fun (s,d) =>
            let ty := families.lookup s
            ty == families.lookup d
            && (ty.isNone
                || (r.inputs.any (fun a => a.move && decide (Under a.slot s))
                    && r.links.all fun (u,v) => (s == u) == (d == v))))

def blockRoutes (src : Rust.MIR.Function) (info : BorrowInfo) (bb : Nat)
    : Option (List (Nat × Route)) := do
  let original := src.body
  let src := src.calls
  let split := info.splitUnwind src
  let (parent,branch) ← sourceBlock src bb split
  let (src,activations) ← phasePlan src info parent
  let b ← src.body.basicBlocks[parent]?
  let mut routes := #[]
  let mut offset := 0
  let (groups,_) ←
    statementEvents true src (visitPlace src info.indices) original parent b false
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
  if let .Drop p _ unwind _ none := b.terminator.kind then
    if let some summary := info.dropEffects parent then
      guard (!Projection.savedChild src p)
      if branch.isNone && Projection.splitReportedUnwind (split parent) unwind then
        return routes.toList
      let effects :=
        if branch == some false then
          summary.unwind.getD summary.normal
        else
          summary.normal
      let drop ←
        callRoute src info parent offset (some (.fromEffects effects)) [.Move p] p false
      return routes.toList
      ++ (if branch.isSome then drop.map fun (_,r) => (0,r) else drop)
  if let .Call (.Constant ⟨_,_,.Val .ZeroSized t⟩) args dest target u .. :=
      b.terminator.kind then
    let ops := args.toList.map (·.operand)
    let .fnDef callee ← src.types[t]? | none
    let summary := info.callSummary parent callee
    if target.isNone then
      let terminalSummary :=
        summary.map
          fun s =>
            match s.unwind with
            | none => s
            | some u =>
                {s with toCallEffects := {u with requires := s.requires ++ u.requires}}
      let terminal ← callRoute src info parent offset terminalSummary ops dest false
      return routes.toList ++ terminal
    if ((u matches .Cleanup _) || split parent) && branch != some true then
      if branch = some false then
        if let some effects := summary.bind (·.unwind) then
          let call ←
            callRoute src info parent offset (some (.fromEffects effects)) ops dest false
          return call.map fun (_,r) => (0,r)
      return routes.toList
    -- Capture tail-call preconditions from the original terminator, before
    -- the normalized call's synthetic return can discard the argument list.
    let complete :=
      fun (call : List (Nat × Route)) => do
        if branch.isSome then return call.map fun (_,r) => (0,r)
        if let some ⟨_,⟨_,.TailCall ..⟩,_⟩ := original.basicBlocks[parent]? then
          let inputs ← operands src info parent offset (args.toList.map (·.operand))
          let mut bounds := #[]
          for a in inputs do
            for p in ← belowSlot (plan := info.indices) src a.slot do
              bounds := bounds.push (extendSlot a.slot p,Requirement.outsideFrame)
          if !bounds.isEmpty then
            -- Even builtins returning only a scalar must check their inputs.
            let r ←
              match call with
              | [] =>
                  pure
                    (Route.mk inputs (← slotOf (plan := info.indices) src dest) [] [] []
                      [] none)
              | [(_,r)] => pure r
              | _ => none
            guard (inputs == r.inputs)
            return routes.toList
            ++ [(offset,{r with requires := r.requires ++ bounds.toList})]
        return routes.toList ++ call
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
            linksFrom info.indices src arg.operand payload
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
      | .direct .. | .closure .. | .method .. => pure summary
      | .memory "mem_forget" => pure (some {returns := []})
      | .memory "mem_swap" | .memory "mem_replace" => do
          let some first := args[0]? | none
          let base ← inputSlot src info.indices first.operand
          match ← belowSlot (plan := info.indices) src base, target with
          | [[]], _ => pure (some {returns := []})
          | [[],[.behind]], .memory "mem_replace" => pure (some CallSummary.replace)
          | [[],[.behind]], .memory "mem_swap" => pure (some CallSummary.swap)
          | _, _ => none
      | .pinNew => pure (some {returns := [((0,[]),field 0)]})
      | .pinGet => pure (some {returns := [((0,field 0),[])]})
      | .strBytes => pure (some {returns := [((0,[]),[])]})
      | .intoFuture => do
          let paths ←
            belowSlot (plan := info.indices) src
              (← slotOf (plan := info.indices) src dest)
          pure (some {returns := paths.map (fun p => ((0,p),p))})
      | _ => none
    let call ← callRoute src info parent offset evidence ops dest
    return ← complete call
  return routes.toList

def routesAt (src : Rust.MIR.Function) (info : BorrowInfo) (bb : Nat)
    : Option (List (Nat × Route)) := do
  let (src,families) ← routeInput src info.indices info.callReborrows
  let rs ← blockRoutes src info bb
  guard (rs.all fun (_,r) => familyRoute families r)
  return rs

def sourceEvents (src : Rust.MIR.Function) (info : BorrowInfo) (bb : Nat)
    : Option (List Event × List Nat) := do
  guard (src.body.argumentCount < src.body.locals.size)
  info.indices.validate src
  let src ← accessBody src info.callReborrows
  let original := src.body
  let src := src.calls
  let split := info.splitUnwind src
  let (parent,branch) ← sourceBlock src bb split
  let (src,activations) ← phasePlan src info parent
  let (xs,next) ← projectBlock true src (visitPlace src info.indices) bb original split
  let mut count := 0
  if branch.isSome || !activations.isEmpty then
    let b ← src.body.basicBlocks[parent]?
    let (groups,_) ←
      statementEvents true src (visitPlace src info.indices) original parent b false
    count := (groups.map List.length).sum
  let offset := if branch.isSome then count + activations.length else 0
  let xs :=
    if branch.isSome || activations.isEmpty then
      xs
    else
      xs.take count ++ activations ++ xs.drop count
  let events ←
    (xs.zipIdx offset).mapM
      fun ((i,u),n) => do
        if info.moved parent n then
          guard (u.action = .copy)
          return (i,{u with action := .move})
        return (i,u)
  return (events,next)

end Rust.Translation
