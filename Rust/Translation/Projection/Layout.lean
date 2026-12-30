-- Local: Typed component layouts, owner paths and aliasing for open and linked MIR.
module

public import Rust.Translation.Projection.Indices
public import Rust.Translation.Projection.Box
public import Rust.Translation.Emit.Places
public import Rust.Logic.BorrowSafety.Analysis.Families

@[expose] public section
namespace Rust.Translation
open Miri.MIR Borrow Borrow.Places Borrow.Flow
open Projection (Visitor)

structure Component where
  path : Path
  mutable : Bool
  variants : List Path := []
  -- Recursive owners and slice elements denote families indexed by suffixes.
  -- Its type index must agree at both ends of a whole-family move.
  family : Option Family.Key := none
  -- A concrete reference component can identify a candidate for a
  -- conditional forwarding contract. Erased origins have no type key.
  referenceType : Option TyId := none
deriving DecidableEq

def Component.below (p : Path) (c : Component) : Component :=
  {c with path := p ++ c.path, variants := c.variants.map (p ++ ·)}

/-- Restrict a component to a selected subobject. A variant test
    belonging to the subobject travels with it, including a test
    located at the very root of the selected payload. -/
def Component.relative (pre : Path) (c : Component) : Option Component := do
  guard (pre.isPrefixOf c.path)
  return {c with
    path := c.path.drop pre.length
    variants := c.variants.filterMap fun p =>
      if pre.isPrefixOf p then some (p.drop pre.length) else none}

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
        | .aggregate _ fields | .borrowUnion fields => pure fields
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
  layout.fields.map fun label => ⟨layout.slot label,label.2.2,[],some (t,label),none⟩

-- A shared reference and its unconditional shared dependencies have
-- one origin group per path. A transfer into a group must be uniform.
def sharedElement : List Component → Bool
  | ⟨[],false,[],none,_⟩ :: rest =>
      rest.all fun c => !c.mutable && c.variants.isEmpty && c.family.isNone
  | _ => false

-- Products whose references are all shared and unconditional can
-- likewise use one uniform group per declaration.
def sharedGroups (cs : List Component) : Bool :=
  !cs.isEmpty && cs.all fun c => !c.mutable && c.variants.isEmpty && c.family.isNone

-- One slot per declaration in a slice element, independent of the
-- runtime length. The suffix selects an element within the family.
def sliceComponents (ty : TyId) (elements : List Component) : List Component :=
  if sharedGroups elements then
    elements.map (Component.below [.left])
  else
    elements.map fun c => ⟨.left :: c.path,c.mutable,[],some (ty,ty,c.path,c.mutable),none⟩

-- Distinguished indices have independent slots. All other elements
-- stay under a disjoint residual prefix with the original family rules.
def indexedComponents (plan : SliceIndices) (ty : TyId) (cs : List Component) :=
  if plan matches .whole then
    sliceComponents ty cs
  else
    (List.range plan.count).flatMap (fun i => cs.map (Component.below (elementSlot i)))
    ++ (sliceComponents ty cs).map (Component.below [.right])

/-- Source projections number the captures before the logical state
    field. The Rattle product stores the state word first. -/
def frameField (captures i : Nat) := if i = captures then 0 else i + 1

/-- Each saved local has one optional field after the state and captures.
    All suspensions that use the same slot select its Some payload. -/
def savedPath (captures slot : Nat) : Path :=
  field (captures + 1 + slot) ++ [.right] ++ field 0

def savedAt (captures count : Nat) (p : Path) : Option Nat :=
  (List.range count).find? fun i => (savedPath captures i).isPrefixOf p

-- Copying &T shares the view of a hidden payload. It cannot copy the
-- owner, select a leaf or grant write access. Keep the dependency at
-- its own path. Explicit mutable element families retain their mode.
def borrowedComponent (src : Rust.MIR.Function) (m : Mutability) (c : Component)
    : Component :=
  let child := c.below [.behind]
  match m,c.family with
  | .Not,some (t,_) =>
      match src.types[t]? with
      | some .borrowFamily | some .borrowMarker =>
          {child with mutable := false, family := none}
      | some (.slice e) =>
          if src.types[e]? == some .borrowFamily then
            {child with mutable := false, family := none}
          else
            child
      | _ => child
  | _,_ => child

def shapeAux (expose : Option TyId) (plan : SliceIndices) (src : Rust.MIR.Function)
    (seen : List TyId)
    : Nat → TyId → Option (List Component)
  | 0, _ => none
  | fuel + 1, ty => do
      match ← src.types[ty]? with
      | .borrowShared => return [⟨field 1,false,[],none,none⟩]
      | .borrowMarker => return [⟨field 1,true,[[]],some (ty,ty,[],true),none⟩]
      | .borrowFamily =>
          -- One exclusive root for every suffix of the hidden payload.
          -- The type slot distinguishes compiler types even if their
          -- layouts happen to coincide.
          return [⟨field 1,true,[],some (ty,ty,[],true),none⟩]
      | .borrowUnion fields =>
          if fields.all (ownedOnly src ·) then return []
          -- All loan-bearing views must agree. A scalar view overlaps
          -- that same storage but does not install a live reference.
          let mut view := []
          let mut optional := false
          for t in fields do
            -- The views of a union can have different reference types.
            let cs := (← shapeAux expose plan src seen fuel t).map fun c =>
              {c with referenceType := none}
            if cs.isEmpty then
              optional := true
            else
              guard (view.isEmpty || view == cs)
              view := cs
          return view.map
            fun c =>
              let child := c.below (field 0)
              if optional then {child with variants := [] :: child.variants} else child
      | .maybeUninit t =>
          if ownedOnly src t then return []
          let children ← shapeAux expose plan src seen fuel t
          return children.map
            fun c =>
              let child := c.below (field 1 ++ field 0)
              {child with variants := [] :: child.variants}
      | .repeatLengths _ => none
      | .ref m t =>
          if seen.contains ty then
            let hidden : Component :=
              ⟨
                .behind :: field 1,
                m matches .Mut,[],
                (if m matches .Mut then some (ty,ty,[],true) else none),none
              ⟩
            return [⟨[],m matches .Mut,[],none,some ty⟩,hidden]
          if (m matches .Mut) && src.types[t]? == some .borrowFamily then
            -- Like an erased box, the hidden payload may be empty.
            -- The exclusive reference itself is unconditional.
            return [⟨[],true,[],none,some ty⟩,
              ⟨.behind :: field 1,true,[[.behind]],some (t,t,[],true),none⟩]
          if let .slice elem := (← src.types[t]?) then
            if (m matches .Not) && (plan.components matches .whole) then
              -- A shared slice can group dependencies only after
              -- borrowing the elements. Keep every conditional prefix.
              let cs :=
                (← shapeAux expose plan src (ty :: seen) fuel elem).map
                  (fun c => borrowedComponent src m (c.below [.left]))
              if cs.all (fun c => !c.mutable && c.family.isNone) then
                return ⟨[],false,[],none,some ty⟩ :: cs
          let inside ← shapeAux expose plan src (ty :: seen) fuel t
          return ⟨[],m matches .Mut,[],none,some ty⟩ :: inside.map (borrowedComponent src m)
      | .raw .Mut t =>
          if src.types[t]? matches some .taskContext then return [⟨[],true,[],none,none⟩]
          return []
      | .borrowAllocated t a =>
          let alloc ← shapeAux expose plan src seen fuel a
          let payload ← shapeAux expose plan src seen fuel t
          return alloc.map (Component.below (field 1))
          ++ payload.map (Component.below (field 2))
      | .boxed t =>
          if sharedTree src t then return [⟨field 1,false,[],none,none⟩]
          if let some layout := exclusiveFamily src t then
            return familyComponents t layout
          -- Field zero is the compiler's pointer. Preserve all reference
          -- components in the owned payload at a distinct location.
          if src.types[t]? matches some (.aggregate ..) | some (.array ..) then
            if ownedOnly src t then return []
          if src.types[t]? == some .borrowFamily then
            -- An erased box may hold a concrete value without loans.
            -- Only an explicit origin-free unsizing may omit the family.
            return [⟨field 1 ++ field 1,true,[field 1],some (t,t,[],true),none⟩]
          if seen.contains ty && (expose != some ty || seen.count ty > 1) then
            return [⟨field 1,true,[],some (ty,ty,[],true),none⟩]
          return (← shapeAux expose plan src (ty :: seen) fuel t).map
            (Component.below (field 1))
      | .aggregate (.frame _ n states) (state :: fields) =>
          guard (fields.length == n + Rust.MIR.savedCount states)
          guard ((← shapeAux expose plan src seen fuel state).isEmpty)
          let mut refs := #[]
          for t in fields, i in [:fields.length] do
            if i < n then
              for c in ← shapeAux expose plan src seen fuel t do
                refs := refs.push (c.below (field (frameField n i)))
            else
              let .aggregate .option [payload] ← src.types[t]? | none
              for c in ← shapeAux expose plan src seen fuel payload do
                refs := refs.push ((c.inVariant 1).below (field (i + 1)))
          return refs.toList
      | .aggregate (.tuple _) ts | .aggregate (.closure ..) ts =>
          let fields ←
            ts.zipIdx.mapM
              fun (t,i) => do
                return (← shapeAux expose plan src seen fuel t).map
                  (Component.below (field i))
          return fields.flatten
      | .aggregate (.adt _ arities) ts | .aggregate (.tagged _ arities ..) ts =>
          guard (arities.sum == ts.length)
          let mut start := 0
          let mut refs := #[]
          for n in arities, tag in [:arities.length] do
            for i in [:n] do
              let children ← shapeAux expose plan src seen fuel (← ts[start + i]?)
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
          return (← shapeAux expose plan src seen fuel t).map (Component.inVariant 1)
      | .aggregate .result [t,e] =>
          return (← shapeAux expose plan src seen fuel t).map (Component.inVariant 0)
          ++ (← shapeAux expose plan src seen fuel e).map (Component.inVariant 1)
      | .array t n =>
          let refs ← shapeAux expose plan src seen fuel t
          if refs.isEmpty then return []
          return (List.range n).flatMap
            fun i => refs.map (Component.below (elementSlot i))
      | .arrayParam t _ =>
          guard (← shapeAux expose plan src seen fuel t).isEmpty
          return []
      | .slice t =>
          return indexedComponents plan.components ty (← shapeAux expose plan src seen fuel t)
      | .aggregate _ ts =>
          for t in ts do
            guard (← shapeAux expose plan src seen fuel t).isEmpty
          return []
      | _ => return []

-- Stop at a repeated reference type, keeping the first node visible.
-- Use one pass through the type table as the usual depth bound. Retry with
-- room to traverse a non-reference prefix again before closing a cycle.
def shapeWith (plan : SliceIndices) (src : Rust.MIR.Function) (fuel ty : Nat) :=
  match shapeAux none plan src [] fuel ty with
  | some cs => some cs
  | none => shapeAux none plan src [] (fuel * 3) ty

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
  | [⟨[],true,[],none,_⟩] => some .exclusive
  | cs => if sharedElement cs then some .shared else none

-- A temporary whose only subsequent uses are whole borrows and
-- destruction never exposes a field by value. A write through a
-- mutable borrow still has to meet the projected writeback contract.
def borrowedOnly (src : Rust.MIR.Function) (i : Nat) (shared : Bool) : Bool :=
  Id.run do
    let mentions := Projection.PlaceUse.mentions i
    let mut found := false
    for b in src.body.basicBlocks do
      for st in b.statements do
        match st.kind with
        | .StorageLive _ | .StorageDead _ => continue
        | .Assign ⟨j,#[]⟩ v =>
            if i == j then
              if (Projection.rvalueUses v).any mentions then return false
              continue
            if let .Ref _ k ⟨l,#[]⟩ := v then
              if l == i then
                if shared && !(k matches .Shared) then return false
                found := true
                continue
        | _ => pure ()
        if (Projection.statementSite st.kind).uses.any mentions then return false
      let site := Projection.terminatorSite b.terminator.kind
      if let .Drop ⟨j,#[]⟩ .. := b.terminator.kind then
        if j == i then continue
      if (site.uses ++ site.diagnosticUses).any mentions then return false
      if let .Call _ _ dst .. := b.terminator.kind then
        if mentions (.write dst) then return false
    return found

-- Record the writes and address escapes relevant to a unique source
-- assignment. All locals can share this traversal of the body.
inductive LocalChange where
  | assign (v : Rvalue)
  | borrow
  | invalid

def assignmentSites : StatementKind → List (LocalId × LocalChange)
  | .Assign p v =>
    let change := if p.projection.isEmpty then LocalChange.assign v else .invalid
    (p.localId,change) :: match v with
    | .Ref _ (.Mut _) ⟨j,#[]⟩ => [(j,.borrow)]
    | .Ref _ (.Mut _) q | .RawPtr _ q | .Reborrow _ .Mut q =>
      if q.projection[0]? == some .Deref then [] else [(q.localId,.invalid)]
    | _ => []
  | .SetDiscriminant p _ => [(p.localId,.invalid)]
  | _ => []

def localChanges (src : Rust.MIR.Function) : List (LocalId × LocalChange) :=
  src.body.basicBlocks.toList.flatMap fun b =>
    (match b.terminator.kind with
    | .Call _ _ p .. => [(p.localId,.invalid)]
    | _ => []) ++ b.statements.toList.flatMap fun st => assignmentSites st.kind

def uniqueAssignment (src : Rust.MIR.Function) (i : LocalId) (framed : Bool) :
    List (LocalId × LocalChange) → Option Rvalue → Option Rvalue
  | [],v => v
  | (j,site)::rest,v =>
    if i != j then uniqueAssignment src i framed rest v else
    match site with
    | .assign w => if v.isSome then none else uniqueAssignment src i framed rest (some w)
    | .invalid => none
    | .borrow =>
      if framed && borrowedOnly src i false then uniqueAssignment src i framed rest v else none

-- Only propagate a layout through a unique assignment. Other writes,
-- address escapes and mutable borrows may replace the erased payload.
def localValue (src : Rust.MIR.Function) (i : Nat) (framed := false) : Option Rvalue := do
  guard (i == 0 || i > src.body.argumentCount)
  guard (!src.body.basicBlocks.toList.any fun b => b.terminator.kind matches .InlineAsm .. | .Yield ..)
  uniqueAssignment src i framed (localChanges src) none

-- Resolve only unique usize definitions. Keep every index access in
-- the trace. Arithmetic here is the value component of rustc's checked
-- operation and is accepted only when the mathematical result fits.
def indexValue (src : Rust.MIR.Function) : Nat → Operand → Option Nat
  | 0, _ => none
  | fuel + 1, op => do
      match op with
      | .Constant ⟨_,_,.Val (.Scalar (.Int n 8)) t⟩ =>
          guard (src.types[t]? == some (.int .usize) && n < 2 ^ 64)
          return n
      | .Copy p | .Move p =>
          let v ← localValue src p.localId
          match p.projection,v with
          | #[],.Use x _ =>
              guard
                (src.body.locals[p.localId]?.bind (src.types[·]?) == some (.int .usize))
              indexValue src fuel x
          | #[.Field 0 t],.BinaryOp op x y =>
              guard (src.types[t]? == some (.int .usize))
              let a ← indexValue src fuel x
              let b ← indexValue src fuel y
              match op with
              | .AddWithOverflow => guard (a + b < 2 ^ 64); return a + b
              | .SubWithOverflow => guard (a ≥ b); return a - b
              | _ => none
          | _,_ => none
      | _ => none

/-- Partition only if every indexed place has a stable position.
    Inspect the whole body, including cleanup, diagnostics and result
    destinations. Computing the other access events here would repeat
    the complete projection for each occurrence of an array index. -/
def fixedIndices (src : Rust.MIR.Function) : Bool :=
  let fixed := fun (p : Place) => p.projection.all fun
    | .Index i => (literalIndex src i).isSome
    | _ => true
  let check := fun (s : Projection.Site) =>
    (s.uses ++ s.diagnosticUses).all fun u => fixed u.place
  src.body.basicBlocks.toList.all fun b =>
    b.statements.all (fun st => check (Projection.statementSite st.kind)) &&
    check (Projection.terminatorSite b.terminator.kind) &&
    match b.terminator.kind with
    | .Call _ _ dst .. | .Yield _ _ dst _ => fixed dst
    | .InlineAsm asm => asm.operands.all fun
      | .Out _ _ (some dst) | .InOut _ _ _ (some dst) => fixed dst
      | _ => true
    | _ => true

/-- Partition only a stationary input. Every access to its elements must
    be a direct loan with the declared element or subslice type. In
    particular a subslice returned in a local of the same type has its
    own grouped contents, never the input's distinguished positions. -/
def splitSliceInput (src : Rust.MIR.Function) (i slice : Nat) : Option Unit := do
  guard (0 < i && i ≤ src.body.argumentCount)
  guard (src.types[← src.body.locals[i]?]? == some (.ref .Mut slice))
  let .slice elem ← src.types[slice]? | none
  guard ((localChanges src).lookup i).isNone
  Projection.checkPlaces src fun p action => do
    if p.localId != i then return []
    if p.projection.isEmpty then
      guard (action matches .header | .inspect)
      return []
    let #[.Deref,step] := p.projection | none
    guard (step matches .ConstantIndex .. | .Subslice _ _ true)
    guard (action matches .share _ | .lend _)
    return []
  let mut seen := false
  for b in src.body.basicBlocks do
    for st in b.statements do
      if let .Assign dst (.Ref _ kind ⟨j,#[.Deref,step]⟩) := st.kind then
        if i != j then continue
        guard dst.projection.isEmpty
        let target := if step matches .Subslice .. then slice else elem
        let mode ← match kind with
          | .Mut _ => some Mutability.Mut
          | .Shared => some Mutability.Not
          | _ => none
        guard (src.types[← src.body.locals[dst.localId]?]? == some (.ref mode target))
        seen := true
  guard seen

/-- Prefer one orientation of constant positions. For mixed patterns
    distinguish positions up to the last exclusive borrow on each side
    and keep a single slot for the remaining elements. The source checks
    every access against the chosen partition. -/
def SliceIndices.inferPattern (src : Rust.MIR.Function) : Option SliceIndices := do
  guard (src.types.any (· matches .slice _))
  guard (src.body.basicBlocks.toList.any fun b => b.statements.toList.any fun st =>
    match st.kind with
    | .Assign _ (.Ref _ (.Mut _) p) => p.projection.any (· matches .ConstantIndex .. | .Subslice ..)
    | _ => false)
  let visit : Visitor ProjectionElem := fun p _ => do
    unless p.projection.any (· matches .ConstantIndex .. | .Subslice .. | .Index _) do return []
    let .Deref :: step :: tail := p.projection.toList | none
    let .ref _ t ← src.types[← src.body.locals[p.localId]?]? | none
    let .slice e ← src.types[t]? | none
    unless (← shape src src.types.size e).isEmpty do
      guard tail.isEmpty
      splitSliceInput src p.localId t
    match step with
    | .Index i =>
      let n ← literalIndex src i
      guard tail.isEmpty
      return [.ConstantIndex n (n+1) false]
    | .ConstantIndex off minLen fromEnd =>
      guard (tail.all (· matches .Field .. | .Downcast ..))
      guard (MIR.validIndex off minLen fromEnd none)
    | .Subslice _ _ true => guard tail.isEmpty
    | _ => none
    return [step]
  let f := src.calls
  let mut positions := []
  for bb in [:3 * f.body.basicBlocks.size] do
    if (Projection.sourceBlock f bb).isSome then
      let (uses,_) ← Projection.projectBlock true f visit bb src.body
      positions := uses ++ positions
  let points := positions.filterMap fun
    | .ConstantIndex i _ side => some (if side then i else i+1,side)
    | _ => none
  let (_,back) :: rest := points | none
  unless rest.all (·.2 == back) do
    let mut prefixSize := 0
    let mut suffixSize := 0
    for b in src.body.basicBlocks do
      for st in b.statements do
        if let .Assign _ (.Ref _ (.Mut _) p) := st.kind then
          if let some (ProjectionElem.ConstantIndex i _ side) := p.projection[1]? then
            if side then suffixSize := max suffixSize i
            else prefixSize := max prefixSize (i+1)
    let plan := SliceIndices.ends prefixSize suffixSize
    plan.validate src
    return plan
  let count := points.foldl (fun n p => max n p.1) 0
  let intervals := positions.filterMap fun
    | .Subslice lo hi true => some (lo,hi)
    | _ => none
  guard (!intervals.isEmpty || (points.map Prod.fst).eraseDups.length > 1)
  guard (intervals.all fun (lo,hi) => residual back count lo hi)
  return .positions back count

-- Separate bindings of a static can name the same storage. A shared
-- loan must not hide a write through a different raw pointer. Check the
-- suffix and all successors (including cleanup and a loop's full prefix).
-- Calls remain subject to the explicit external storage contract.
def otherRawMutation (src : Rust.MIR.Function) (i : LocalId)
    (use : Projection.PlaceUse) : Bool :=
  match use with
  | .write p | .writeDiscriminant p _ | .drop p | .move p
  | .borrow _ (.Mut _) p | .reborrow _ .Mut p | .rawAddress .Mut p =>
    p.localId != i && p.projection[0]? == some .Deref &&
      ((src.body.locals[p.localId]?.bind (src.types[·]?)) matches some (.raw ..))
  | _ => false

def stableCellSuffix (src : Rust.MIR.Function) (i : LocalId) (b : BasicBlock)
    (start : Nat) : Option (List BasicBlockId) := do
  let conflict := otherRawMutation src i
  for st in b.statements.extract start b.statements.size do
    guard (!(st.kind matches .Intrinsic (.CopyNonOverlapping _)))
    guard (!(Projection.statementSite st.kind).uses.any conflict)
  let t := b.terminator.kind
  if let .Call _ _ p .. := t then guard (!conflict (.write p))
  guard (!(Projection.terminatorSite t).uses.any conflict)
  return Projection.BoxBorrow.successors t

def stableCell (src : Rust.MIR.Function) (i : LocalId) (b : BasicBlock)
    (start : Nat) : Option Unit := do
  let blocks := src.body.basicBlocks
  let mut pending ← stableCellSuffix src i b start
  let mut seen := []
  for _ in [:blocks.size] do
    let j :: rest := pending | break
    seen := j :: seen
    let more ← stableCellSuffix src i (← blocks[j]?) 0
    pending := (more ++ rest).eraseDups.filter (fun k => !seen.contains k)
  guard pending.isEmpty

/-- Resolve a local to a single mutable static, with no address
    exposure of the local or borrowed components in the cell. The
    contract supplying its typed storage remains a separate premise.
    No ordinary pointer assignment can introduce this interpretation. -/
def staticBinding (src : Rust.MIR.Function) (i : LocalId) (single : Bool) : Option (Nat × TyId) := do
  guard (i > src.body.argumentCount)
  let t ← src.body.locals[i]?
  let .raw .Mut cell ← src.types[t]? | none
  guard ((← shape src src.types.size cell).isEmpty)
  let mut slot := none
  for b in src.body.basicBlocks do
    for st in b.statements, n in [:b.statements.size] do
      match st.kind with
      | .Assign p v =>
        match v with
        | .Ref _ kind q =>
          if q.localId == i then
            guard (q.projection[0]? == some .Deref)
            if single then
              guard (kind matches .Shared)
              stableCell src i b n
            else guard (kind matches .Shared | .Mut _)
        | .Reborrow _ _ q | .RawPtr _ q =>
          guard (q.localId != i)
        | _ => pure ()
        if p.localId == i && p.projection[0]? != some .Deref then
          guard p.projection.isEmpty
          let .Use (.Constant ⟨_,_,.Val (.Scalar (.Ptr (.Allocation id 0 false false))) u⟩) _ := v
            | none
          guard (t == u && slot.all (· == id))
          slot := some id
      | .SetDiscriminant p _ => guard (p.localId != i)
      | _ => pure ()
    match b.terminator.kind with
    | .Call _ _ p .. | .Drop p .. => guard (p.localId != i)
    | .InlineAsm .. | .Yield .. => none
    | _ => pure ()
  return (← slot,cell)

/-- Shared loans through a single static binding need no extra
    alias metadata when no competing raw mutation is reachable. -/
def staticCell (src : Rust.MIR.Function) (i : LocalId) :=
  staticBinding src i true

def rawBase (src : Rust.MIR.Function) (u : Projection.PlaceUse) : Option LocalId := do
  let p ← match u with
    | .copy p | .move p | .copyForDeref p | .borrow _ _ p | .reborrow _ _ p
    | .rawAddress _ p | .discriminant p | .write p | .writeDiscriminant p _
    | .fakeRead p | .mention p | .ascribeUserType p | .dropHint p | .drop p => some p
    | _ => none
  guard (p.projection[0]? == some .Deref)
  let .raw .. ← src.types[← src.body.locals[p.localId]?]? | none
  return p.localId

/-- Several pointers can denote the same external storage. Collect
    every raw access, including outputs and cleanup. Only use the
    grouped interpretation when every base has a checked binding.
    No inference of disjointness from distinct allocation IDs is needed. -/
def groupedCells (src : Rust.MIR.Function) : List (LocalId × Nat × TyId) := Id.run do
  unless src.types.toList.any (· matches .raw .Mut _) do return []
  unless src.body.basicBlocks.toList.any (fun b => b.statements.toList.any fun st => match st.kind with
      | .Assign _ (.Ref r k p) => (rawBase src (.borrow r k p)).isSome
      | _ => false) do return []
  let mut bases := []
  for b in src.body.basicBlocks do
    for st in b.statements do
      if st.kind matches .Intrinsic (.CopyNonOverlapping _) then return []
      bases := (Projection.statementSite st.kind).uses.filterMap (rawBase src) ++ bases
    let term := b.terminator.kind
    let outputs ← match term with
      | .Call _ _ dst .. => pure [Projection.PlaceUse.write dst]
      | .InlineAsm .. | .Yield .. => return []
      | _ => pure []
    let site := Projection.terminatorSite term
    bases := (site.uses ++ site.diagnosticUses ++ outputs).filterMap (rawBase src) ++ bases
  let used := bases.eraseDups
  unless used.length ≥ 2 do return []
  let some cells := used.mapM (fun i => (staticBinding src i false).map (i,·)) | return []
  return cells

def cellGroups (src : Rust.MIR.Function) : List (List Slot) :=
  match groupedCells src with
  | [] => []
  | cells => [cells.map fun c => (register src c.1,field 1)]

def projectedStatic (src : Rust.MIR.Function) (i : LocalId) : Option (Nat × TyId) :=
  staticCell src i <|> (groupedCells src).lookup i

-- Record each dynamic index read before accessing the selected subtree.
-- Keep overlapping paths unless the plan distinguishes the elements.
-- Retain the type reached by the same projection. A whole range
-- inside an overlapping union view cannot certify distinct elements.
def resolvePlace (src : Rust.MIR.Function) (p : Place) (select : Bool := false)
    (plan : SliceIndices := .whole) (borrowing := false) (writing := false)
    (sharing := false) : Option (List Input × Slot × Option TyId) := do
  guard (p.localId < src.body.locals.size)
  let localTy ← src.body.locals[p.localId]?
  let mut ty := localTy
  let mut base := p.localId
  let mut steps := p.projection
  let mut indices := #[]
  let mut path : Path := []
  if steps[0]? == some .Deref then
    if let .raw _ elem ← src.types[ty]? then
      if let some owner :=
          boxOwner src p.localId elem
          <|> Projection.BoxBorrow.checkedOwner src p.localId elem then
        guard (!sharedTree src elem && (exclusiveFamily src elem).isNone)
        base := owner
        indices := indices.push (Input.mk (register src p.localId,[]) false)
        ty := elem
        let box ← src.types[← src.body.locals[owner]?]?
        path := field (if box matches .borrowAllocated .. then 2 else 1)
        steps := steps.extract 1 steps.size
      else if let some a := Projection.BoxBorrow.capture src (src.body.locals.size+1) p.localId then
        if a.header then guard (!sharedTree src elem && (exclusiveFamily src elem).isNone)
        base := a.place.localId
        ty ← src.body.locals[base]?
        steps := a.place.projection ++ steps.extract 1 steps.size
        indices := indices.push (Input.mk (register src p.localId,[]) false)
      else if (if borrowing && !sharing then ((groupedCells src).lookup p.localId).isSome
          else (sharing || select || writing) && (projectedStatic src p.localId).isSome) then
        -- A grouped exclusive loan is checked against every alias.
        -- In either case the payload and its loans use the same path.
        ty := elem
        path := field 1
        steps := steps.extract 1 steps.size
      else
        guard (!Projection.BoxBorrow.borrowedPointer src p.localId elem)
  let mut seen := []
  let mut variant := none
  let mut unionRoot : Option Path := none
  let mut overlap := false
  let mut selected := false
  let mut element := SliceElement.plain
  for step in steps do
    guard (!selected)
    unless element matches .plain do
      guard (step matches .Deref)
      element := .plain
    -- A family supports whole transfers. Its logical root is never a
    -- physical MIR field and cannot be selected by a place projection.
    guard
      (!(src.types[ty]?
          matches some .borrowFamily | some .borrowShared | some .borrowMarker))
    match step with
    | .Downcast _ tag =>
        guard variant.isNone
        variant := some tag
    | .Field i t =>
        if let some (.borrowUnion fields) := src.types[ty]? then
          -- A single declared member has an ordinary field path.
          -- With several members every view overlaps the others.
          guard variant.isNone
          let declared ← fields[i]?
          if fields.length != 1 then overlap := true
          -- A normalized associated type may give the same reference
          -- a second slot. Its mutability and pointee must still agree.
          if !Rust.TypedBody.Emit.sameField src src.types.size declared t then
            guard (fields.length != 1 &&
              (← shape src src.types.size declared) == (← shape src src.types.size t))
          if fields.length != 1 && fields.all (ownedOnly src ·) then
            unionRoot := unionRoot <|> some path
          else
            path := path ++ field 0
        else if let some (.aggregate (.frame _ n states) fields) := src.types[ty]? then
          if let some tag := variant then
            let slot ← Rust.MIR.savedSlot states tag i
            let .aggregate .option [payload] ← src.types[← fields[n + 1 + slot]?]? | none
            guard (t == payload)
            path := path ++ savedPath n slot
          else
            guard (i ≤ n && fields[frameField n i]? == some t)
            path := path ++ field (frameField n i)
        else
          path := path ++ List.replicate (variant.getD 0) .right ++ field i
        ty := t
        variant := none
    | .Deref =>
        guard variant.isNone
        match ← src.types[ty]? with
        | .raw _ t =>
            -- Keep the pointer crossing. A raw address has no reference
            -- slot, so Through cannot authorize it as a Rust loan.
            guard (src.types[t]? != some .taskContext)
            ty := t
            path := path ++ [.behind]
        | .ref _ t =>
            guard (!seen.contains ty)
            seen := ty :: seen
            ty := t
            path := path ++ [.behind]
        | .borrowAllocated t _ =>
            ty := t
            path := path ++ field 2
        | .boxed t =>
            if path == [.behind] && (exclusiveFamily src t).isSome then
              guard
                ((src.types[localTy]? matches some (.ref .Mut _))
                  && Projection.BoxBorrow.borrowsRoot src localTy)
            else
              let refs ← shapeWith plan src src.types.size ty
              guard
                (!sharedTree src t
                  && (src.types[t]? == some .borrowFamily
                      || refs.all (·.family.isNone)
                      || refs.any (fun c => c.family.any (·.1 == ty))))
            ty := t
            path := path ++ field 1
        | _ => none
    | .Subslice lo hi fromEnd =>
        -- Keep the whole sequence unless every named position is
        -- excluded and no reference components are hidden by a split.
        guard variant.isNone
        match ← src.types[ty]? with
        | .array t n =>
            guard
              (!fromEnd
                && lo ≤ hi
                && hi ≤ n
                && (borrowing || (← shape src src.types.size t).isEmpty))
        | .slice t =>
            guard (fromEnd && (borrowing || (← shape src src.types.size t).isEmpty))
            guard (!(plan matches .ends ..))
            if let .positions back count := plan then
              guard (SliceIndices.residual back count lo hi)
              unless (← shape src src.types.size t).isEmpty do
                guard (path == [.behind] && base == p.localId)
                splitSliceInput src base ty
              path := path ++ [.right]
        | _ => none
        selected := true
    | .ConstantIndex offset minimum fromEnd =>
        guard variant.isNone
        match ← src.types[ty]? with
        | .array t n =>
            guard (MIR.validIndex offset minimum fromEnd (some n))
            let i := if fromEnd then n - offset else offset
            let refs ← shape src src.types.size t
            path := path ++ (if refs.isEmpty && !fixedIndices src then [.left] else elementSlot i)
            ty := t
        | .slice t =>
            guard (MIR.validIndex offset minimum fromEnd none)
            if plan matches .whole then
              unless borrowing do
                element ← sliceSelection (← shape src src.types.size t)
              path := path ++ [.left]
            else if let .ends front back := plan then
              guard (← shape src src.types.size t).isEmpty
              path := path ++ elementSlot (Slice.position front back offset fromEnd)
            else
              if plan matches .positions .. then
                unless (← shape src src.types.size t).isEmpty do
                  guard (path == [.behind] && base == p.localId)
                  splitSliceInput src base ty
              path := path ++ elementSlot (← plan.elements.constant offset minimum fromEnd)
            ty := t
        | _ => none
    | .Index i =>
        match ← src.types[ty]? with
        | .array t n =>
            let refs ← shape src src.types.size t
            if refs.isEmpty && fixedIndices src then
              let k ← literalIndex src i
              guard (k < n)
              path := path ++ elementSlot k
            else if let .stable values := plan then
              let k ← values.lookup i
              guard (k < n)
              path := path ++ (if refs.isEmpty then [.left] else elementSlot k)
            else if !refs.isEmpty
                    && !sharedElement refs
                    && (indexValue src src.body.locals.size (.Copy ⟨i,#[]⟩)).isSome then
              let k ← indexValue src src.body.locals.size (.Copy ⟨i,#[]⟩)
              guard (k < n)
              path := path ++ elementSlot k
            else
              match refs with
              | [] => pure ()
              | _ :: _ =>
                  if borrowing then
                    pure ()
                  else do
                    -- Record all candidates even for an exclusive
                    -- reference. Uniform cannot justify copying it.
                    guard
                      (select
                        && n > 0
                        && refs.head?.any (·.path.isEmpty)
                        && refs.all (fun c => c.family.isNone))
                    selected := true
              path := path ++ [.left]
            ty := t
        | .slice t =>
            if plan matches .whole then
              unless borrowing do
                element ← sliceSelection (← shape src src.types.size t)
              path := path ++ [.left]
            else if let .positions false count := plan then
              guard (← shape src src.types.size t).isEmpty
              let k ← literalIndex src i
              guard (k < count)
              path := path ++ elementSlot k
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
  -- Reborrowing a reference-free slice through one-field wrappers
  -- copies the outer header. Use the entire referent for the loan.
  -- This overlaps all accesses to the field and its elements.
  if borrowing && (tailHeader src p ty (!sharing)).isSome then
    if let some (.slice e) := src.types[ty]? then
      if (shapeWith plan src src.types.size e).any List.isEmpty then
        return ([],(register src p.localId,[.behind]),none)
  return (indices.toList,(register src base,unionRoot.getD path),
    if overlap || selected then none else some ty)

def projectPlace (src : Rust.MIR.Function) (p : Place) (select : Bool := false)
    (plan : SliceIndices := .whole) (borrowing := false) (writing := false)
    (sharing := false) : Option (List Input × Slot) := do
  let (reads,slot,_) ← resolvePlace src p select plan borrowing writing sharing
  return (reads,slot)

def slotOf (src : Rust.MIR.Function) (p : Place) (plan : SliceIndices := .whole)
    : Option Slot :=
  Prod.snd <$> projectPlace src p false plan

-- A sized array pattern selects a finite interval. Each slot keeps its
-- own path. A read of the range can use the enclosing array as a
-- conservative access, while a drop consumes just the selected slots.
def arrayRangeSlots (src : Rust.MIR.Function) (plan : SliceIndices) (p : Place)
    : Option (Slot × Nat × Nat × TyId) := do
  let .Subslice lo hi false ← p.projection.back? | none
  let base := {p with projection := p.projection.pop}
  -- Restored owner dereferences denote the payload here, including
  -- through enclosing products. The emitted header type has no such
  -- projection. Use the checked source type and path together.
  let ([],slot,some t) ← resolvePlace src base false plan | none
  let .array e n ← src.types[t]? | none
  guard (lo ≤ hi && hi ≤ n)
  -- A dynamic index can overlap any field of a reference-free element.
  -- Use the same granularity here as for a single constant index.
  guard (!(← shapeWith plan src src.types.size e).isEmpty || fixedIndices src)
  return (slot,lo,hi,e)

def visitWithMetadata (src : Rust.MIR.Function) (plan : SliceIndices) (wide : TyId → Bool)
    : Visitor Event :=
  fun p action => do
    if let some ((i,path),lo,hi,e) := arrayRangeSlots src plan p then
      if action == .copy then return [(i,⟨path,.copy⟩)]
      let loan := (action matches .share _ | .lend _) && lo < hi &&
        (shapeWith plan src src.types.size e).any List.isEmpty
      -- Preserve the destructor action on each concrete element.
      -- Ordinary moves retain their separate transfer obligations.
      if action == .move || action == .destroy || loan then
        return (List.range (hi - lo)).map
          fun j => (i,⟨path ++ elementSlot (lo + j),action⟩)
    let (indices,(i,path)) ←
      projectPlace src p (action == .copy) plan (action matches .share _ | .lend _) (action == .write)
        (action matches .share _)
    guard (action != .move || !p.projection.any (· matches .Index _))
    -- A move through a holder needs destructive-transfer permission
    -- even if this particular field carries no reference. Preserve the
    -- ordered operands of one transfer. An in-place Drop already emits
    -- a distinct destruction event in projectBlock.
    -- Keep the actual field for issuing nested loans. Protect the
    -- entire referent as well when reusing its physical header.
    if (action matches .share _) && path != [.behind] && path.head? == some .behind then
      if let some t := Projection.callOperandType src (.Copy p) then
        -- An erased trait tail can come from a parameter or a call.
        -- Require the original type slot or a local unsizing in addition
        -- to the independently checked chain of single-field wrappers.
        let erased := src.types[t]? == some .borrowFamily &&
          (wide t || (localValue src p.localId matches some (.Cast (.PointerCoercion .Unsize _) _ _)))
        if (erased || (src.types[t]? matches some (.slice _) | some (.dynamic ..))) &&
            (tailPlace src p t false).isSome then
          guard (indices.isEmpty && i == register src p.localId)
          return [(i,⟨path,action⟩),(i,⟨[.behind],action⟩)]
    return indices.map Input.event ++ [(i,⟨path,action⟩)]

def visitPlace (src : Rust.MIR.Function) (plan : SliceIndices := .whole) : Visitor Event :=
  visitWithMetadata src plan (fun _ => false)

-- A root reborrow exposes one node for every local of the receiver type.
-- Boxes underneath that node remain whole recursive families.
def borrowedBoxRoot (src : Rust.MIR.Function) (t : TyId) : Option TyId := do
  let .ref .Mut box ← src.types[t]? | none
  let .boxed elem ← src.types[box]? | none
  guard ((exclusiveFamily src elem).isSome)
  guard (Projection.BoxBorrow.borrowsRestoredRoot src t)
  return elem

-- A pointer unsizing changes metadata but keeps the concrete payload.
-- Array-to-slice grouping and shared trait views use their own rules.
def unsizedSource (src : Rust.MIR.Function) (i t : Nat) : Option TyId := do
  let .Cast (.PointerCoercion .Unsize _) op dst ← localValue src i | none
  guard (dst == t)
  let fromTy ← Projection.callOperandType src op
  match ← src.types[t]?, ← src.types[fromTy]? with
  | .boxed e,.boxed _ =>
      if src.types[e]? == some .borrowFamily then
        guard (!(← shape src src.types.size fromTy).isEmpty)
  | .ref _ e,.ref _ a =>
      guard (!(src.types[e]? matches some (.slice _)))
      if src.types[e]? == some .borrowFamily then
        guard (!sharedGroups (← shape src src.types.size fromTy))
      else
        let .aggregate (.adt name _) _ ← src.types[e]? | none
        let .aggregate (.adt origin _) _ ← src.types[a]? | none
        guard (name == origin)
  | .aggregate (.adt name _) _,.aggregate (.adt origin _) _ => guard (name == origin)
  | _,_ => none
  return fromTy

/-- Only a repeated shared reference type can shift the finite cutoff
    of a shared cycle. A hidden exclusive family requires a separate
    account of its transfers. -/
def Component.sharedCycle (t : TyId) : List Component → Bool
  | root :: rest =>
    root.path.isEmpty && root.referenceType == some t && !root.mutable &&
      rest.any (fun c => c.referenceType == some t && !c.path.isEmpty) &&
      rest.all (fun c => !c.mutable && c.family.isNone)
  | [] => false

-- Reuse a concrete witness across whole-value forwardings and constructor
-- fields. Leave every unrelated component and enclosing variant intact.
def concreteLayout (src : Rust.MIR.Function) (plan : SliceIndices)
    : Nat → LocalId → Option (List Component)
  | 0, _ => none
  | fuel + 1, i => do
      let t ← src.body.locals[i]?
      let value ← localValue src i true
      let operand :=
        fun (op : Operand) => do
          let p ←
            match op with
            | .Copy p | .Move p => some p
            | _ => none
          let fields ← concreteLayout src plan fuel p.localId
          if p.projection.isEmpty then return fields
          let mut pre := []
          for step in p.projection do
            let .Field j _ := step | none
            pre := pre ++ field j
          return fields.filterMap (Component.relative pre)
      match value with
      | .Cast (.PointerCoercion .Unsize _) op _ =>
          let fromTy ← unsizedSource src i t
          if let some fields := operand op then return fields
          shapeWith plan src src.types.size fromTy
      | .Ref _ .Shared p =>
          -- A shared view inherits the actual holder's paths. In a
          -- recursive type the view can reach the cutoff one reference
          -- earlier than the owner. Keep every visible dependency.
          let .ref .Not e ← src.types[t]? | none
          let erased := src.types[e]? == some .borrowFamily
          -- A unique immutable holder can have a more precise layout
          -- than its nominal type. Keep the shared loan even if the
          -- concrete payload carries no reference.
          if p.projection.isEmpty && p.localId != i &&
              Projection.callOperandType src (.Copy p) == some e &&
              (localValue src p.localId).isSome then
            if let some actual := concreteLayout src plan fuel p.localId then
              return ⟨[],false,[],none,some t⟩ :: actual.map (borrowedComponent src .Not)
          guard (Projection.callOperandType src (.Copy p) == some e)
          let (_, (r,path)) ← projectPlace src p false plan true false true
          let owner := Rust.MIR.sourceLocal src.body.argumentCount r
          guard (owner != i)
          let ty ← src.body.locals[owner]?
          -- The entire box payload is borrowed. A unique coercion can
          -- retain a concrete reference-free payload under a wide tail.
          -- Keep the loan of the box even when it has no nested loans.
          if path == field 1 && src.types[ty]? == some (.boxed e) &&
              (unsizedSource src owner ty).isSome then
            if let some actual := concreteLayout src plan fuel owner then
              if actual.isEmpty then return [⟨[],false,[],none,some t⟩]
          unless erased do
            guard (Component.sharedCycle t (← shapeWith plan src src.types.size t))
          let fields ← concreteLayout src plan fuel owner <|> shapeWith plan src src.types.size ty
          let parts := fields.filterMap (Component.relative path)
          guard (!parts.isEmpty && (erased || parts.all (fun c => !c.mutable && c.family.isNone)))
          return ⟨[],false,[],none,some t⟩ :: parts.map (borrowedComponent src .Not)
      | .Ref _ (.Mut _) ⟨j,#[]⟩ =>
          guard (borrowedOnly src j false)
          let fields ← concreteLayout src plan fuel j
          guard (!fields.isEmpty)
          return ⟨[],true,[],none,none⟩ :: fields.map (borrowedComponent src .Mut)
      | .Use op _ => operand op
      | .Aggregate kind xs =>
          let paths ←
            match kind with
            | .Tuple | .Closure .. => some ((List.range xs.size).map field)
            | .Array _ => some ((List.range xs.size).map elementSlot)
            | .Adt _ tag _ _ none =>
                some
                  ((List.range xs.size).map
                    fun k =>
                      List.replicate tag Rattle.Typing.Side.right ++ field k)
            | _ => none
          let mut cs ← shapeWith plan src src.types.size t
          let mut replaced := false
          for op in xs, path in paths do
            if let some fields := operand op then
              let old := cs.filter (fun c => path.isPrefixOf c.path)
              let some first := old.head? | continue
              let outer := first.variants.filter (fun p => p.length < path.length)
              let inserted :=
                fields.map
                  fun c =>
                    let child := c.below path
                    {child with variants := outer ++ child.variants}
              let (before,rest) := cs.span (fun c => !path.isPrefixOf c.path)
              cs := before ++ inserted ++ rest.drop old.length
              replaced := true
          guard replaced
          return cs
      | _ => none

/-- A call can move a whole exclusive receiver into a result of its
    pointee type. Keep the same visible owner layer on the receiver
    as on the result. The effect and its origins are checked separately.
    A reborrow exposes this layer without changing the original input. -/
def consumedReceiver (src : Rust.MIR.Function) (i result : LocalId) : Bool := Id.run do
  let some (.ref .Mut target) := src.body.locals[i]?.bind (src.types[·]?) | return false
  unless src.body.locals[result]? == some target do return false
  return src.body.basicBlocks.any fun block =>
    match block.terminator.kind with
    | .Call _ #[arg] ⟨out,#[]⟩ (some _) .. =>
      out == result && (match arg.operand with | .Move ⟨r,#[]⟩ => r == i | _ => false)
    | _ => false

-- An owner opened through its pointer needs one visible successor
-- node. Expose the same node in the parent it moves out of, so the
-- edge below that successor still transfers as a whole family.
def openedBox (src : Rust.MIR.Function) (i t : Nat) : Bool :=
  src.body.basicBlocks.toList.any
    fun b =>
      b.statements.toList.any
        fun st =>
          match st.kind with
          | .Assign _ (.Cast .BoxDerefTransmute (.Copy ⟨j,#[.Field 0 _]⟩) _) =>
              src.body.locals[j]? == some t
              && (j == i
                  || src.body.basicBlocks.toList.any
                      fun block =>
                        block.statements.toList.any
                          fun stmt =>
                            match stmt.kind with
                            | .Assign ⟨dst,#[]⟩ (.Use (.Move p) _) =>
                                dst == j
                                && (p.localId == i || consumedReceiver src i p.localId)
                                && p.projection.all (· matches .Field .. | .Downcast ..)
                            | _ => false)
          | _ => false

-- In an opaque constant used only through &T, expose the shared
-- dependency of that view. Moving, returning, writing or projecting
-- the owner itself would require the concrete constant layout.
def sharedConstant (src : Rust.MIR.Function) (i t : Nat) : Option Nat := do
  guard (i > src.body.argumentCount && src.types[t]? == some .borrowFamily)
  let .Use (.Constant ⟨_,_,.Val (.Indirect k 0) ty⟩) _ ← localValue src i | none
  guard (t == ty && borrowedOnly src i true)
  return k

-- A stationary input slice and a newly allocated box can retain
-- distinct immediate origins even when their types normally group them.
def ordinaryLocalShape (src : Rust.MIR.Function) (i : LocalId) (t : TyId)
    (plan : SliceIndices)
    : Option (List Component) := do
  if plan matches .positions .. then
    if let some (.ref .Mut slice) := src.types[t]? then
      if let some (.slice e) := src.types[slice]? then
        let cs ← shapeAux none plan src [slice,t] (src.types.size * 3) e
        if !cs.isEmpty && (splitSliceInput src i slice).isSome then
          return ⟨[],true,[],none,some t⟩ ::
            (indexedComponents plan.elements slice cs).map (borrowedComponent src .Mut)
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

-- Refine an erased layout only where the body supplies a concrete witness.
def detailedLocalShape (src : Rust.MIR.Function) (i : LocalId) (t : TyId)
    (plan : SliceIndices)
    : Option (List Component) := do
  let declared ← ordinaryLocalShape src i t plan
  if (sharedConstant src i t).isSome then return [⟨field 1,false,[],none,none⟩]
  for c in declared do
    if let some (box,_) := c.family then
      if (src.types[box]? matches some (.boxed _)) && openedBox src i box then
        return ← shapeAux (some box) plan src [] (src.types.size * 4) t
  -- A shared borrow erases the family marker, but its reference
  -- type still identifies the erased payload inside a larger product.
  let erased := declared.any fun (c : Component) => c.referenceType.any fun (u : TyId) =>
    match src.types[u]? with
    | some (.ref _ e) => src.types[e]? == some .borrowFamily
    | _ => false
  let recursive := i > src.body.argumentCount && Component.sharedCycle t declared
  if (erased || recursive || declared.any (·.family.isSome) ||
      (src.types[t]? matches some (.ref .Not _)) && declared.length > 1)
      && (i == 0 || i > src.body.argumentCount)
      && (erased || recursive || src.body.basicBlocks.toList.any
          (fun b =>
            b.statements.toList.any
              fun st =>
                st.kind matches .Assign _ (.Cast (.PointerCoercion .Unsize _) ..))) then
    if let some layout := concreteLayout src plan src.body.locals.size i then
      return layout
  return declared

def localShape (src : Rust.MIR.Function) (i : LocalId) (t : TyId)
    (plan : SliceIndices := .whole)
    : Option (List Component) :=
  -- Keep kernel reduction of ordinary references independent of the body
  -- scan. A reference can be unsized to a trait object or a nominal
  -- wrapper. Box views also need the storage path of the opened owner.
  match borrowedBoxRoot src t with
  | none =>
      match src.types[t]? with
      | some (.ref _ e) =>
          match src.types[e]? with
          | some .borrowFamily | some (.boxed _) | some (.aggregate ..) =>
              detailedLocalShape src i t plan
          | _ => ordinaryLocalShape src i t plan
      | some (.int _) | some .unit | some .bool | some (.float _) =>
          ordinaryLocalShape src i t plan
      | _ => detailedLocalShape src i t plan
  | some elem => do
      let members ← shapeWith plan src src.types.size elem
      return ⟨[],true,[],none,none⟩ :: members.map (Component.below (.behind :: field 1))

def registerShape (src : Rust.MIR.Function) (i : Nat) (plan : SliceIndices := .whole)
    : Option (List Component) := do
  let n := src.body.argumentCount
  let slot := MIR.sourceLocal n i
  localShape src slot (← src.body.locals[slot]?) plan

/-- A shared recursive input supplies the same typed suffixes when
    viewed through a component of the original reference type. Expose
    one more copy for observations across the recursion boundary, while
    preserving the finite summary and the original transfer paths.
    Only shared references participate. An exclusive leaf or hidden
    ownership family must use its own transfer evidence. -/
def Component.sharedSuffixes (cs : List Component) : List Component := Id.run do
  let root :: fields := cs | return cs
  let some t := root.referenceType | return cs
  if !root.path.isEmpty || root.mutable || fields.isEmpty then return cs
  let children := fields.filter (fun c => c.referenceType == some t)
  if children.isEmpty || fields.any (fun c => c.mutable || c.family.isSome) then return cs
  let mut seen := cs
  for child in children do
    for c in fields do
      let extra := c.below child.path
      if !seen.any (fun a => a.path == extra.path) then
        seen := {extra with variants := child.variants ++ extra.variants} :: seen
  return seen

def observedShape (src : Rust.MIR.Function) (i : Nat) (plan : SliceIndices) :
    Option (List Component) := do
  let cs ← registerShape src i plan
  return if i < src.body.argumentCount then Component.sharedSuffixes cs else cs

/-- Identify a shared recursion boundary from the concrete reference
    immediately above the marker and an enclosing occurrence of the
    same declaration. A field at the same offset, a different reference
    type or a visible descendant is not a summary of this subtree. -/
def Component.sharedBoundary (src : Rust.MIR.Function) (cs : List Component)
    (c : Component) : Option (Path × TyId) := do
  guard (!c.mutable && c.family.isNone && c.referenceType.isNone)
  let parent := c.path.take (c.path.length - (1 + (field 1).length))
  let base := parent ++ [.behind]
  guard (c.path == base ++ field 1)
  let ref ← cs.find? fun r => r.path == parent
  let t ← ref.referenceType
  let .ref .Not _ ← src.types[t]? | none
  guard (!ref.mutable && cs.any fun r =>
    !r.mutable && r.referenceType == some t && (r.path ++ [Rattle.Typing.Side.behind]).isPrefixOf parent)
  guard (cs.all fun r => !base.isPrefixOf r.path || r.path == c.path)
  return (base,t)

/-- At a recursive reference or box, one marker represents the
    unbounded family of further components. Re-open the same type at
    that exact boundary to obtain the next finite layer. Never use a
    similarly shaped declaration, an erased payload or a visible
    component as a substitute for a missing field. -/
def Component.unfolding (src : Rust.MIR.Function) (plan : SliceIndices)
    (cs : List Component) (c : Component) : Option (Path × List Path) := do
  let (base,start,expanded) ← match c.family with
    | none => do
      let (base,t) ← c.sharedBoundary src cs
      let expanded ← shapeWith plan src src.types.size t
      guard (expanded.all fun child => !child.mutable && child.family.isNone)
      pure (base,[Rattle.Typing.Side.behind],expanded)
    | some (t,u,[],true) => do
      guard (t == u && c.mutable && c.referenceType.isNone)
      let base := c.path.take (c.path.length - (field 1).length)
      guard (base ++ field 1 == c.path)
      let start ← match src.types[t]? with
        | some (.ref .Mut _) => do
          guard (base.getLast? == some .behind &&
            cs.any fun a => a.path == base.dropLast && a.referenceType == some t && a.mutable)
          pure [Rattle.Typing.Side.behind]
        | some (.boxed _) => pure []
        | _ => none
      pure (base,start,← shapeWith plan src src.types.size t)
    | _ => none
  let members := expanded.filterMap fun child => do
    let p := (← child.relative start).path
    guard (!p.isEmpty && !cs.any (fun seen => seen.path == base ++ p))
    return p
  guard (!members.isEmpty)
  return (base,members)

/-- Only physical inline fields lead to interior storage. The path
    must enter an UnsafeCell payload before crossing another pointer.
    Remaining projections describe reference components of that payload. -/
def interiorPath (src : Rust.MIR.Function) : Nat → TyId → Path → Bool
  | 0, _, _ => false
  | fuel + 1, ty, p =>
    match src.types[ty]? with
    | some (.aggregate (.adt "std::cell::UnsafeCell" [1]) [_]) =>
      (field 0).isPrefixOf p
    | some (.aggregate (.adt _ [_]) ts) | some (.aggregate (.tuple _) ts) =>
      ts.zipIdx.any fun (child,i) =>
        let part := field i
        part.isPrefixOf p && interiorPath src fuel child (p.drop part.length)
    | _ => false

def interiorSlot (src : Rust.MIR.Function) (slot : Slot) : Bool := Id.run do
  let some t := src.body.locals[Rust.MIR.sourceLocal src.body.argumentCount slot.1]? | return false
  let some (.ref .Not ty) := src.types[t]? | return false
  let .behind :: rest := slot.2 | return false
  return interiorPath src rest.length ty rest

def familyUnfoldings (src : Rust.MIR.Function) (i : Nat) (plan : SliceIndices) :
    List (Path × List Path) :=
  let cs := (observedShape src i plan).getD []
  cs.filterMap (Component.unfolding src plan cs)

def observedFields (src : Rust.MIR.Function) (i : Nat) (plan : SliceIndices)
    : Option (List (Path × Bool)) := do
  return (← observedShape src i plan).map fun c => (c.path,c.mutable)

def fieldsOf (src : Rust.MIR.Function) (i : Nat) (plan : SliceIndices := .whole)
    : Option (List (Path × Bool)) := do
  return (← registerShape src i plan).map fun c => (c.path,c.mutable)

def variantsOf (src : Rust.MIR.Function) (s : Slot) (plan : SliceIndices := .whole)
    : Option (List Path) := do
  let refs ← observedShape src s.1 plan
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

end Rust.Translation
