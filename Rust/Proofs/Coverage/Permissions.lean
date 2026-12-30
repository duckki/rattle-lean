-- Local: Interpret compiler Copy facts at projected paths of Rattle locals.
module

public import Rust.Proofs.Coverage.Automation
public import Rust.Translation.Projection.Singletons

@[expose] public section
namespace Rust.Coverage
open Rust.Borrow.Places Rust.Translation Rust.Translation.Import

/-- Nominal aggregates need an explicit Copy fact. Structural tuples and
    arrays inherit it from all elements. No inference from a Copy operand. -/
def copyType (item : OpenItem) (m : MIR.Function) : Nat → Nat → Bool
  | 0,_ => false
  | fuel+1,t =>
    match m.types[t]? with
    | some (.ref .Mut _) => false
    | some (.ref .Not _) | some (.raw ..) | some (.fnPtr ..) | some .bool
    | some (.int _) | some (.float _) => true
    | some .unit => (item.types[t]?.bind (·.hidden?)).isNone
    | some (.aggregate (.tuple _) ts) => ts.all (copyType item m fuel)
    | some (.array e _) | some (.arrayParam e _) => copyType item m fuel e
    | _ => item.types[t]?.bind (·.copyable?) |>.getD false

def fieldIndex : Path → Option (Nat × Path)
  | .left :: rest => some (0,rest)
  | .right :: rest => (fieldIndex rest).map fun (n,p) => (n+1,p)
  | _ => none

abbrev projectedField := Projection.layoutField

/-- Walk the compiler type at every projection. Writes through a pointer
    require a mutable reference at each traversed dereference. -/
def pathTypeAt (m : MIR.Function) (plan : SliceIndices) (exclusive : Bool) : Nat → Nat → Path → Option Nat
  | _,t,[] => some t
  | 0,_,_ => none
  | fuel+1,t,.behind :: rest => do
    let some (.ref kind e) := m.types[t]? | none
    guard (!exclusive || (kind matches .Mut))
    pathTypeAt m plan exclusive fuel e rest
  | fuel+1,t,path => do
    let ty ← m.types[t]?
    -- MaybeUninit exposes one complete payload for initialization.
    -- Never infer a readable value or cross a pointer in that payload.
    if let .maybeUninit e := ty then
      guard (exclusive && path == field 1 ++ field 0)
      return e
    if path == [.right] then
      if let .slice e := ty then
        guard ((plan matches .positions ..) && (← shape m m.types.size e).isEmpty)
        return t
    let (k,tail) ← fieldIndex path
    if let some (e,len) := (match ty with
      | .array e len => some (e,some len)
      | .slice e => some (e,none)
      | _ => none) then
      guard (k = 0)
      -- Match the encoding chosen at projection. A dynamic index into
      -- a reference-free product keeps its field paths under one child.
      let plain := (← shape m m.types.size e).isEmpty
      let positions := if plain then plan.elements else plan.components
      let split := if len.isSome then fixedIndices m else !(positions matches .whole)
      if plain && !split then
        pathTypeAt m plan exclusive fuel e tail
      else if tail.isEmpty then
        return e
      else
        let (tag,indices) ← fieldIndex tail
        let (i,rest) ← fieldIndex indices
        guard (tag = 0 ∧ len.all (i < ·) ∧ (len.isSome ∨ (positions matches .whole) ∨ i < positions.count))
        pathTypeAt m plan exclusive fuel e rest
    else
      let (n,rest) ← fieldIndex tail
      pathTypeAt m plan exclusive fuel (← projectedField ty k n) rest

abbrev pathTypeFor (m : MIR.Function) := pathTypeAt m .whole
def pathType (m : MIR.Function) := pathTypeFor m false

/-- Select a proper by-value subobject of a saved payload. Only
    declared product fields and individual array elements are disjoint
    here. A second pointer, a sum or a partial index is insufficient. -/
def inlinePart (m : MIR.Function) : Nat → Nat → Path → Bool
  | _,_,[] => true
  | fuel+1,t,.left :: rest => Id.run do
    match m.types[t]? with
    | some (.aggregate (.tuple n) ts)
    | some (.aggregate (.adt _ [n]) ts)
    | some (.aggregate (.closure _ n _) ts) =>
      let some (i,tail) := fieldIndex rest | return false
      let some ty := ts[i]? | return false
      return ts.length == n && inlinePart m fuel ty tail
    | some (.array elem n) =>
      let .left :: indices := rest | return false
      let some (i,tail) := fieldIndex indices | return false
      return i < n && inlinePart m fuel elem tail
    | _ => return false
  | _,_,_ => false

/-- A suspended frame owns its by-value captures and saved locals.
    Removal requires an exclusive receiver and the whole capture or a
    declared by-value component of a saved payload. The optional
    container and state word are excluded. -/
def ownedCapture (m : MIR.Function) (localId : Nat) (path : Path) : Bool := Id.run do
  let .behind :: .left :: indices := path | return false
  let some (j,rest) := fieldIndex indices | return false
  let some t := m.body.locals[localId]? | return false
  let some (.ref .Mut cell) := m.types[t]? | return false
  let some (.aggregate (.frame _ n states) ts) := m.types[cell]? | return false
  if j ≤ n then return j != 0 && rest.isEmpty
  let slot := j - n - 1
  let some (.aggregate .option [t]) := ts[j]?.bind (m.types[·]?) | return false
  let pre := Rattle.Typing.Side.behind :: savedPath n slot
  return pre.isPrefixOf path && ts.length == n + 1 + MIR.savedCount states &&
    states.any (·.fields.contains slot) && inlinePart m path.length t (path.drop pre.length)

/-- A unique capture borrows the binding of a mutable reference
    exclusively. Check the exact one-based loan key in the same
    expanded statement stream used to project the access events. -/
def uniqueCapture (m : MIR.Function) (localId k : Nat) : Bool := Id.run do
  let some t := m.body.locals[localId]? | return false
  let some (.ref .Mut _) := m.types[t]? | return false
  let mut offset := 1
  for block in m.body.basicBlocks do
    if k < offset then return false
    if let some st := block.statements[k - offset]? then
      let .Assign _ (.Ref _ (.Mut .ClosureCapture) ⟨j,#[]⟩) := st.kind | return false
      return j == localId
    offset := offset + block.statements.size
  return false

def projectedModes (item : OpenItem) (m : MIR.Function)
    (source : Unit → Option MIR.Function := fun _ => some m)
    (indices : SliceIndices := .whole) : Modes := fun i path =>
  let localId := MIR.sourceLocal m.body.argumentCount i
  let protectedCell := if (field 1).isPrefixOf path then projectedStatic m localId else none
  let slot := match protectedCell with
    | some (_,ty) => pathTypeAt m indices false path.length ty (path.drop (field 1).length)
    | none => m.body.locals[localId]?.bind fun t => pathTypeAt m indices false path.length t path
  -- Binding mutability permits a second assignment to a local or its own
  -- fields. It gives no additional permission across a dereference.
  let writable :=
    if path.contains .behind then
      (path == [.behind] && referenceKind m i == some true) ||
        m.body.locals[localId]?.any (fun t => (pathTypeAt m indices true path.length t path).isSome)
    else protectedCell.isSome || item.mutableLocals?.any (·.contains localId) ||
      -- A compiler-certified initializer can reuse its stack slot for
      -- successive bindings. This supplies no field or pointer permission.
      (path.isEmpty && (item.renewedLocals?.any (·.contains localId) ||
        -- Scalar replacement can put one field of a mutable binding
        -- in a private register. Only its own integer slot is writable.
        (item.mutableFragments?.any (fun xs => xs.any (fun (i,_) => i == localId)) &&
          slot.any (fun t => m.types[t]? matches some (.int _)))))
  { copyable := slot.any (copyType item m (m.types.size + 1)), writable
    take := slot.isSome && ownedCapture m localId path
    exclusive := fun k => path.isEmpty && (source ()).any (uniqueCapture · localId k) }

/-- Only the loan that hands a header to the consuming provider can
    borrow it exclusively without a mutable binding. Recheck the key
    on the same projected row, including any receiver expansions. -/
def releaseLoan (root : LinkedRoot) (i k : Nat) (path : Path := field 0) : Bool := Id.run do
  let some m := root.projected[0]? | return false
  return (List.range m.body.basicBlocks.size).any fun j =>
    root.info.releaseAfter j && (headerCall m root.info j).any fun site =>
      site.owner == i && site.ownerPath ++ field 0 == path &&
      (sourceEvents m root.info j).any fun (events,_) =>
        (events.reverse.find? fun e => e.2.action matches .lend _) == some (i,⟨path,.lend k⟩)

/-- A generated singleton local is private to its consuming drops.
    Recheck the original use sites and the exact constructor in the
    projection before permitting a new whole-local definition. -/
def renewedDrop (item : OpenItem) (m : MIR.Function) (i : Nat) : Bool := Id.run do
  if i ≤ item.body.argumentCount || item.body.phase != .Runtime .Optimized then return false
  let some t := item.body.locals[i]? | return false
  unless m.body.locals[i]? == some t && singleton m (m.types.size + 1) t do return false
  let before := {m with body := item.body}
  unless elidedLocal before i && onlyDropped before i &&
      item.body.basicBlocks.size == m.body.basicBlocks.size do return false
  for b in m.body.basicBlocks, j in [:m.body.basicBlocks.size] do
    let some original := item.body.basicBlocks[j]? | return false
    let uses := b.statements.filter fun st =>
      (Projection.statementSite st.kind).uses.any (Projection.PlaceUse.mentions i)
    if dropLocal original == some i then
      unless dropLocal b == some i && uses.size == 1 && uses[0]?.any (fun st =>
          st.kind == (singletonDefinition b.terminator.sourceInfo i t).kind) do return false
    else
      unless uses.isEmpty && avoidsLocal i b.terminator.kind do return false
  return true

/-- A projected reborrow temporary may be reused on the next
    iteration only if one block defines it from a mutable reference
    and moves it once into an aggregate. Check all other uses,
    including call arguments, independently of the proposed index. -/
def renewedCapture (item : OpenItem) (m : MIR.Function) (i : Nat) : Bool := Id.run do
  if i < item.body.locals.size then return false
  let some t := m.body.locals[i]? | return false
  unless m.types[t]? matches some (.ref .Mut _) do return false
  let mut used := false
  for b in m.body.basicBlocks do
    unless avoidsLocal i b.terminator.kind do return false
    let uses := b.statements.filter fun st =>
      (Projection.statementSite st.kind).uses.any (Projection.PlaceUse.mentions i)
    if uses.isEmpty then continue
    if used then return false
    let #[create,consume] := uses | return false
    let .Assign ⟨dst,#[]⟩ (.Ref .Erased (.Mut .Default) ⟨base,#[.Deref]⟩) := create.kind | return false
    unless dst == i && base < item.body.locals.size && item.body.locals[base]? == some t do return false
    let .Assign _ (.Aggregate ..) := consume.kind | return false
    let [.move ⟨src,#[]⟩] :=
      (Projection.statementSite consume.kind).uses.filter (Projection.PlaceUse.mentions i) | return false
    if src != i then return false
    used := true
  return used

/-- Record places whose projected value fields share one loan path.
    Check the enclosing type at that exact path. A projection through
    an ordinary product or a single declared member stays distinct. -/
def overlappingPlaces (m : MIR.Function) : List Rust.Borrow.Flow.Slot := Id.run do
  unless m.types.any (· matches .borrowUnion (_ :: _ :: _)) do return []
  let mut places := []
  for b in m.body.basicBlocks do
    let sites := b.statements.toList.map (Projection.statementSite ·.kind) ++
      [Projection.terminatorSite b.terminator.kind]
    for site in sites do
      for u in site.uses ++ site.diagnosticUses do
        let p ← match u with
          | .copy p | .move p | .copyForDeref p | .write p | .discriminant p => pure p
          | _ => continue
        let some (_,key) := projectPlace m p | continue
        let some t := m.body.locals[MIR.sourceLocal m.body.argumentCount key.1]? | continue
        let some a := pathType m key.2.length t key.2 | continue
        if m.types[a]? matches some (.borrowUnion (_ :: _ :: _)) then
          unless places.contains key do places := key :: places
  return places

/-- Several projections can have a single storage name. A copy through
    such a name needs Copy evidence for every selected member. A whole
    copy or an unknown selection at that name blocks the inference. -/
def memberCopies (item : OpenItem) (m : MIR.Function) (indices : SliceIndices) :
    List Rust.Borrow.Flow.Slot := Id.run do
  unless m.types.any (· matches .borrowUnion _) do return []
  let mut checks := []
  for b in m.body.basicBlocks do
    let sites := b.statements.toList.map (Projection.statementSite ·.kind) ++
      [Projection.terminatorSite b.terminator.kind]
    for site in sites do
      for u in site.uses ++ site.diagnosticUses do
        let p ← match u with
          | .copy p | .copyForDeref p => pure p
          | _ => continue
        let some (_,key) := projectPlace m p (plan := indices) | return []
        let ok := (do
          let some (.Field k e) := p.projection.back? | none
          let parent := {p with projection := p.projection.pop}
          let t ← Projection.callOperandType m (.Copy parent)
          let .borrowUnion fields ← m.types[t]? | none
          guard (fields[k]? == some e)
          return copyType item m (m.types.size + 1) e).getD false
        checks := (key,ok) :: checks
  return (checks.filterMap fun (key,ok) =>
    if ok && !checks.contains (key,false) then some key else none).eraseDups

/-- Retain the allocator as a distinct component in permission
    checks. Lowering the header to a pointer otherwise makes field
    one look like the pointee and loses the real payload at field two. -/
def permissionLayout (values loans : MIR.Function) : MIR.Function := Id.run do
  unless loans.types.any (· matches .borrowAllocated ..) do return values
  let types := values.types.mapIdx fun j t =>
    match t,loans.types[j]? with
    | .boxed e,some (.borrowAllocated v a) =>
      if v == e then .borrowAllocated e a else t
    | _,_ => t
  return {values with types}

/-- A compiler-generated destructor can take an exclusive receiver
    even when its owner is immutable. Authenticate the direct import,
    the receiver type, the last statement and the actual loan key.
    This grants no reassignment, field copy or extra lifetime, and the
    provider must still meet the ordinary call obligations. -/
def destructorLoan (item : OpenItem) (src : MIR.Function) (info : BorrowInfo)
    (i k : Nat) (path : Path) : Bool := Id.run do
  if path.contains .behind then return false
  let mut last := 0
  for b in src.body.basicBlocks, j in [:src.body.basicBlocks.size] do
    last := last + b.statements.size
    if k > last then continue
    if k != last then return false
    let some ⟨_,.Assign ⟨tmp,#[]⟩ (.Ref _ (.Mut .Default) p)⟩ := b.statements.back? | return false
    let .Call (.Constant ⟨_,_,.Val .ZeroSized t⟩) #[⟨_,.Move ⟨arg,#[]⟩⟩]
        ⟨dst,#[]⟩ _ _ .Misc _ := b.terminator.kind | return false
    let some fn := item.types[t]?.bind (·.function) | return false
    let some (.fnDef (.direct id _)) := src.types[t]? | return false
    unless id == fn.definition &&
        (fn.path == "std::ops::Drop::drop" || fn.path == "core::ops::drop::Drop::drop") do return false
    let some receiver := src.body.locals[tmp]?.bind (src.types[·]?) | return false
    let .ref .Mut ty := receiver | return false
    -- Drop elaboration can reach an owned subobject through a
    -- materialized header. The same stable capture must account for
    -- the exact receiver and its event, never an arbitrary raw loan.
    let owned := p.projection.all (· matches .Field ..) ||
      (p.projection[0]? == some .Deref &&
        (p.projection.extract 1 p.projection.size).all (· matches .Field ..) &&
        (Projection.BoxBorrow.capture src (src.body.locals.size+1) p.localId).any (·.header))
    unless tmp == arg && tmp > src.body.argumentCount && tmp != dst &&
        p.localId != tmp && p.localId != dst && owned &&
        (src.body.locals[dst]?.bind (src.types[·]?)) == some .unit &&
        Projection.ownerType src p == some ty && slotOf src p info.indices == some (i,path) do
      return false
    return (sourceEvents src info j).any fun (events,_) =>
      (events.reverse.find? fun e => e.2.action matches .lend _) == some (i,⟨path,.lend k⟩)
  return false

/-- The reborrow expansion appends private registers. A loop can assign
    such a register again when it creates a new reborrow. Check the
    expanded range and grant only whole-register writes. The source
    binding and all dereferences keep their original permissions. -/
def linkedModes (root : LinkedRoot) (item : OpenItem) (m : MIR.Function) : Modes :=
  let src := root.projected[0]?
  let expanded := fun _ : Unit => src.bind fun f => accessBody f root.info.callReborrows
  let members := (src.map fun f => memberCopies item f root.info.indices).getD []
  let m := (src.map (permissionLayout m)).getD m
  fun i path =>
    let mode := projectedModes item m expanded root.info.indices i path
    -- Keep these queries in their own fields. An ordinary Copy type
    -- needs no traversal of the projected uses.
    let mode := {mode with
      exclusive := fun k => if mode.writable then mode.exclusive k else
        mode.exclusive k || src.any (fun f => destructorLoan item f root.info i k path),
      copyable := mode.copyable || members.contains (i,path)}
    let localId := MIR.sourceLocal m.body.argumentCount i
    -- A binding grants access to the named cell only. An ordinary
    -- dereference inside that cell still needs its own authorization.
    let mode := (do
      let .behind :: rest := path | none
      let (cap,_) ← root.info.addressBindings.lookup (i,[])
      let .raw kind t ← m.types[← m.body.locals[localId]?]? | none
      let part := pathTypeAt m root.info.indices false rest.length t rest
      let mutableCell := cap && (kind matches .Mut) &&
        (pathTypeAt m root.info.indices true rest.length t rest).isSome
      -- Components lent through this cell can only be accessed through
      -- the resulting reference. Do not authorize a raw overwrite,
      -- extraction or copy of any overlapping reference storage.
      let protectedPart := root.info.addressBindings.any fun ((j,p),_) =>
        i == j && !p.isEmpty && (p.isPrefixOf path || path.isPrefixOf p)
      -- A stable exclusive input can instead carry the entire loan
      -- layout. Its ordinary reference rows require the transfer and
      -- lifetime of every component overwritten by the store.
      let tracked := i < m.body.argumentCount && src.any (fun f : MIR.Function =>
        (f.body.locals[localId]?.bind (f.types[·]?)) == some (MIR.Ty.ref .Mut t))
      return {mode with writable := mutableCell && (!protectedPart || tracked),
                        exclusive := fun _ => mutableCell,
                        copyable := !protectedPart && part.any (copyType item m (m.types.size + 1))}).getD mode
    -- A tracked pointer carried by value can be reborrowed without
    -- making the wrapper writable or permitting an ordinary raw dereference.
    let product := !mode.writable && path.getLast? == some .behind && !root.info.productBlocks.isEmpty
    let release := !mode.writable && (field 0).isSuffixOf path && !path.contains .behind
    let drop := !mode.writable && path.isEmpty && src.any (renewedDrop item · localId)
    let privateLocal := path.isEmpty && localId ≥ item.body.locals.size &&
      (src.any (renewedCapture item · localId) ||
        (src.any (·.body.locals.size ≤ localId) &&
          (expanded ()).any (localId < ·.body.locals.size)))
    {mode with
      exclusive := fun k =>
        if product then mode.exclusive k || src.any (fun f =>
          (checkedAccessBody f root.info.indices root.info.callReborrows).any fun original =>
            root.info.productBlocks.any fun b =>
              (productSites original root.info b).any fun sites => sites.any fun site =>
                site.loan.owner == i && site.loan.path == path && site.loan.key == k)
        else if release then mode.exclusive k || releaseLoan root i k path
        else mode.exclusive k,
      writable := if product || release then mode.writable else drop || privateLocal || mode.writable}

end Rust.Coverage
