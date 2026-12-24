-- Local: Typed component layouts, owner paths and aliasing for open and linked MIR.
module

public import Rust.Translation.Projection.Indices
public import Rust.Translation.Projection.Box
public import Rust.Translation.Emit.Context
public import Rust.BorrowSafety.Analysis.Families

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
deriving DecidableEq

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
  layout.fields.map fun label => ⟨layout.slot label,label.2.2,[],some (t,label)⟩

-- A shared reference and its unconditional shared dependencies have
-- one origin group per path. A transfer into a group must be uniform.
def sharedElement : List Component → Bool
  | ⟨[],false,[],none⟩ :: rest =>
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
    elements.map fun c => ⟨.left :: c.path,c.mutable,[],some (ty,ty,c.path,c.mutable)⟩

-- Distinguished indices have independent slots. All other elements
-- stay under a disjoint residual prefix with the original family rules.
def indexedComponents (plan : SliceIndices) (ty : TyId) (cs : List Component) :=
  if plan matches .whole then
    sliceComponents ty cs
  else
    (List.range plan.count).flatMap (fun i => cs.map (Component.below (elementSlot i)))
    ++ (sliceComponents ty cs).map (Component.below [.right])

-- A saved local has one identity across all suspension variants. Keep the
-- existing first suspension prefix disjoint from the captures and state word.
def savedPath (slot : Nat) : Path := [.right,.right,.right] ++ field slot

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
      | .borrowShared => return [⟨field 1,false,[],none⟩]
      | .borrowMarker => return [⟨field 1,true,[[]],some (ty,ty,[],true)⟩]
      | .borrowFamily =>
          -- One exclusive root for every suffix of the hidden payload.
          -- The type slot distinguishes compiler types even if their
          -- layouts happen to coincide.
          return [⟨field 1,true,[],some (ty,ty,[],true)⟩]
      | .borrowUnion fields =>
          if fields.all (ownedOnly src ·) then return []
          -- All loan-bearing views must agree. A scalar view overlaps
          -- that same storage but does not install a live reference.
          let mut view := []
          let mut optional := false
          for t in fields do
            let cs ← shapeAux expose plan src seen fuel t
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
                if m matches .Mut then some (ty,ty,[],true) else none
              ⟩
            return [⟨[],m matches .Mut,[],none⟩,hidden]
          if let .slice elem := (← src.types[t]?) then
            if (m matches .Not) && (plan matches .whole) then
              -- A shared slice can group dependencies only after
              -- borrowing the elements. Keep every conditional prefix.
              let cs :=
                (← shapeAux expose plan src (ty :: seen) fuel elem).map
                  (fun c => borrowedComponent src m (c.below [.left]))
              if cs.all (fun c => !c.mutable && c.family.isNone) then
                return ⟨[],false,[],none⟩ :: cs
          let inside ← shapeAux expose plan src (ty :: seen) fuel t
          return ⟨[],m matches .Mut,[],none⟩ :: inside.map (borrowedComponent src m)
      | .raw .Mut t =>
          if src.types[t]? matches some .taskContext then return [⟨[],true,[],none⟩]
          return []
      | .borrowAllocated t a =>
          let alloc ← shapeAux expose plan src seen fuel a
          let payload ← shapeAux expose plan src seen fuel t
          return alloc.map (Component.below (field 1))
          ++ payload.map (Component.below (field 2))
      | .boxed t =>
          if sharedTree src t then return [⟨field 1,false,[],none⟩]
          if let some layout := exclusiveFamily src t then
            return familyComponents t layout
          -- Field zero is the compiler's pointer. Preserve all reference
          -- components in the owned payload at a distinct location.
          if src.types[t]? matches some (.aggregate ..) | some (.array ..) then
            if ownedOnly src t then return []
          if src.types[t]? == some .borrowFamily then
            -- An erased box may hold a concrete value without loans.
            -- Only an explicit origin-free unsizing may omit the family.
            return [⟨field 1 ++ field 1,true,[field 1],some (t,t,[],true)⟩]
          if seen.contains ty && (expose != some ty || seen.count ty > 1) then
            return [⟨field 1,true,[],some (ty,ty,[],true)⟩]
          return (← shapeAux expose plan src (ty :: seen) fuel t).map
            (Component.below (field 1))
      | .aggregate (.frame _ n states) (state :: fields) =>
          guard (fields.length == n + Rust.MIR.savedCount states)
          guard ((← shapeAux expose plan src seen fuel state).isEmpty)
          let mut refs := #[]
          for t in fields, i in [:fields.length] do
            if i < n then
              for c in ← shapeAux expose plan src seen fuel t do
                refs := refs.push (c.below (field i))
            else
              let .aggregate .option [payload] ← src.types[t]? | none
              for c in ← shapeAux expose plan src seen fuel payload do
                let child := c.below (savedPath (i - n))
                refs := refs.push {child with variants := [] :: child.variants}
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
          return indexedComponents plan ty (← shapeAux expose plan src seen fuel t)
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
  | [⟨[],true,[],none⟩] => some .exclusive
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

-- Only propagate a layout through a unique assignment. Other writes,
-- address escapes and mutable borrows may replace the erased payload.
def localValue (src : Rust.MIR.Function) (i : Nat) (framed := false) : Option Rvalue := do
  guard (i == 0 || i > src.body.argumentCount)
  let mut source := none
  for b in src.body.basicBlocks do
    for st in b.statements do
      match st.kind with
      | .Assign dst value =>
          if dst.localId == i then
            guard (source.isNone && dst.projection.isEmpty)
            source := some value
          match value with
          | .Ref _ (.Mut _) ⟨j,#[]⟩ =>
              guard (j != i || (framed && borrowedOnly src i false))
          | .Ref _ (.Mut _) p | .RawPtr _ p | .Reborrow _ .Mut p =>
              guard (p.localId != i || p.projection[0]? == some .Deref)
          | _ => pure ()
      | .SetDiscriminant p _ => guard (p.localId != i)
      | _ => pure ()
    match b.terminator.kind with
    | .Call _ _ dst .. => guard (dst.localId != i)
    | .InlineAsm .. | .Yield .. => none
    | _ => pure ()
  source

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

-- Record each dynamic index read before accessing the selected subtree.
-- Keep overlapping paths unless the plan distinguishes the elements.
def projectPlace (src : Rust.MIR.Function) (p : Place) (select : Bool := false)
    (plan : SliceIndices := .whole) (borrowing := false)
    : Option (List Input × Slot) := do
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
      else
        guard (!Projection.BoxBorrow.borrowedPointer src p.localId elem)
  let mut seen := []
  let mut variant := none
  let mut unionRoot : Option Path := none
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
          -- A write to any field invalidates loans of the complete union.
          guard variant.isNone
          let declared ← fields[i]?
          if declared != t then
            guard
              ((← shape src src.types.size declared) == (← shape src src.types.size t))
          if fields.all (ownedOnly src ·) then
            unionRoot := unionRoot <|> some path
          else
            path := path ++ field 0
        else if let some (.aggregate (.frame _ n states) fields) := src.types[ty]? then
          if let some tag := variant then
            let slot ← Rust.MIR.savedSlot states tag i
            let .aggregate .option [payload] ← src.types[← fields[n + 1 + slot]?]? | none
            guard (t == payload)
            path := path ++ savedPath slot
          else
            guard (i ≤ n && fields[if i == n then 0 else i + 1]? == some t)
            path := path ++ field i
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
        -- A terminal range borrows the whole underlying sequence. Do
        -- not assume disjointness, or forget any reference components.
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
              unless borrowing do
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
  return (indices.toList,(register src base,unionRoot.getD path))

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
  let ([],slot) ← projectPlace src base false plan | none
  let t ← Projection.callOperandType src (.Copy base)
  let .array e n ← src.types[t]? | none
  guard (lo ≤ hi && hi ≤ n && !(← shapeWith plan src src.types.size e).isEmpty)
  return (slot,lo,hi,e)

def visitPlace (src : Rust.MIR.Function) (plan : SliceIndices := .whole)
    : Visitor Event :=
  fun p action => do
    if let some ((i,path),lo,hi,_) := arrayRangeSlots src plan p then
      if action == .copy then return [(i,⟨path,.copy⟩)]
      if action == .move then
        return (List.range (hi - lo)).map
          fun j => (i,⟨path ++ elementSlot (lo + j),.move⟩)
    let (indices,(i,path)) ←
      projectPlace src p (action == .copy) plan (action matches .share _ | .lend _)
    guard (action != .move || !p.projection.any (· matches .Index _))
    return indices.map Input.event ++ [(i,⟨path,action⟩)]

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
          return fields.filterMap
            fun c =>
              if pre.isPrefixOf c.path then
                some
                  {
                    c with
                      path := c.path.drop pre.length
                      variants :=
                        c.variants.filterMap
                          fun v =>
                            if pre.isPrefixOf v then some (v.drop pre.length) else none
                  }
              else
                none
      match value with
      | .Cast (.PointerCoercion .Unsize _) op _ =>
          let fromTy ← unsizedSource src i t
          if let some fields := operand op then return fields
          shapeWith plan src src.types.size fromTy
      | .Ref _ (.Mut _) ⟨j,#[]⟩ =>
          guard (borrowedOnly src j false)
          let fields ← concreteLayout src plan fuel j
          guard (!fields.isEmpty)
          return ⟨[],true,[],none⟩ :: fields.map (borrowedComponent src .Mut)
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
                                && p.localId == i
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

-- Refine an erased layout only where the body supplies a concrete witness.
def detailedLocalShape (src : Rust.MIR.Function) (i : LocalId) (t : TyId)
    (plan : SliceIndices)
    : Option (List Component) := do
  let declared ← ordinaryLocalShape src i t plan
  if (sharedConstant src i t).isSome then return [⟨field 1,false,[],none⟩]
  for c in declared do
    if let some (box,_) := c.family then
      if (src.types[box]? matches some (.boxed _)) && openedBox src i box then
        return ← shapeAux (some box) plan src [] (src.types.size * 4) t
  let erased :=
    match src.types[t]? with
    | some (.ref _ e) => src.types[e]? == some .borrowFamily
    | _ => false
  if (erased || declared.any (·.family.isSome))
      && (i == 0 || i > src.body.argumentCount)
      && src.body.basicBlocks.toList.any
          (fun b =>
            b.statements.toList.any
              fun st =>
                st.kind matches .Assign _ (.Cast (.PointerCoercion .Unsize _) ..)) then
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

end Rust.Translation
