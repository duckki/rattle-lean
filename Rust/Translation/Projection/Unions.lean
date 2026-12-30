-- Local: Select value layouts for unions without separating overlapping loans.
module

public import Rust.Translation.Projection.Singletons

@[expose] public section
namespace Rust.Translation.Import
open Rust.TypedBody

/-- A union with one declared member has one possible active field.
    Use a nominal field for its Rattle value. Keep uninhabited and
    singleton members abstract so they cannot establish emptiness or
    synthesize a missing initializer through a union. -/
def memberLayout (m : MIR.Function) (i : Nat) : MIR.Ty → MIR.Ty
  | .borrowUnion [e] =>
    let name := s!"union#{i}"
    let taken := m.types.any fun t => match t with
      | .aggregate k _ => k.nominal.any (·.1 == name)
      | _ => false
    if e < m.types.size ∧ emptyType m (m.types.size + 1) e = false ∧
        singleton m (m.types.size + 1) e = false ∧ taken = false then
      .aggregate (.adt name [1]) [e]
    else .borrowUnion [e]
  | ty => ty

theorem memberLayout_changed {m : MIR.Function} {i : Nat} {ty : MIR.Ty}
    (changed : memberLayout m i ty ≠ ty) :
    ∃ e, ty = .borrowUnion [e] ∧ e < m.types.size ∧
      emptyType m (m.types.size + 1) e = false ∧ singleton m (m.types.size + 1) e = false ∧
      memberLayout m i ty = .aggregate (.adt s!"union#{i}" [1]) [e] := by
  unfold memberLayout at changed
  split at changed <;> try contradiction
  rename_i e
  dsimp only at changed
  split at changed
  · rename_i h
    exact ⟨e,rfl,h.1,h.2.1,h.2.2.1,by rw [memberLayout]; exact ite_eq_left h⟩
  · contradiction

/-- Distinct projection and normalization slots may name the very
    same ManuallyDrop application. Check the underlying slot exactly. -/
def sameMember (m : MIR.Function) (a b : Nat) : Bool :=
  a == b || match m.types[a]?, m.types[b]? with
  | some (.manuallyDrop x),some (.manuallyDrop y) => x == y
  | _,_ => false

/-- Validate each active field before translating the constructor.
    The loan projection keeps the original union declarations and
    paths. Multi-member views continue to overlap, even at equal types. -/
def singleMemberUnions (m : MIR.Function) : Except String MIR.Function := do
  unless m.types.any (· matches .borrowUnion [_]) do return m
  let types := m.types.mapIdx (memberLayout m)
  let blocks ← m.body.basicBlocks.mapM fun b => do
    let statements ← b.statements.mapM fun st => do
      let .Assign dst (.Aggregate kind args) := st.kind | return st
      let some t := Projection.callOperandType m (.Copy dst) | return st
      let some (.borrowUnion [e]) := m.types[t]? | return st
      let some (.aggregate ..) := types[t]? | return st
      let .Adt id 0 params ann (some 0) := kind | throw "expected the sole active union field"
      let #[arg] := args | throw "expected one union operand"
      unless Projection.callOperandType m arg == some e do throw "unexpected union operand type"
      return {st with kind := .Assign dst (.Aggregate (.Adt id 0 params ann none) args)}
    return {b with statements}
  return {m with types,body := {m.body with basicBlocks := blocks}}

-- A union with an observable address needs a member that covers its
-- other scalar alternatives. A unit alternative takes no space.
def coversMember (m : MIR.Function) (value other : Nat) : Bool :=
  value == other || m.types[other]? == some .unit ||
    ((m.types[value]?.bind Emit.scalarBytes).any fun n =>
      (m.types[other]?.bind Emit.scalarBytes).any (· ≤ n))

-- Follow enclosing storage as well as a direct reference. Do not
-- change an observable layout or generalize a raw reinterpretation.
def enclosingTypes (m : MIR.Function) (i : Nat) (throughPointers : Bool := true) : List Nat := Id.run do
  let mut stored := [i]
  for _ in [:m.types.size] do
    let next := m.types.toList.zipIdx.filterMap fun (t,k) =>
      let parts := match t with
        | .aggregate _ ts => ts
        | .array t _ | .arrayParam t _ | .maybeUninit t | .manuallyDrop t => [t]
        | .ref _ t | .raw _ t | .boxed t | .slice t => if throughPointers then [t] else []
        | .borrowAllocated t a => if throughPointers then [t,a] else []
        | _ => if throughPointers then Emit.layoutDependencies m t else []
      if stored.contains k || !parts.any stored.contains then none else some k
    if next.isEmpty then break
    stored := next ++ stored
  return stored

/-- Projecting a member requires local construction. A whole union
    can also cross a typed interface when the selected member spans
    the alternatives. Exclude observers of the physical layout. -/
def transportable (m : MIR.Function) (i : Nat) (transport : Bool) : Bool := Id.run do
  let stored := enclosingTypes m i
  if (m.body.locals.toList.take (m.body.argumentCount + 1)).any stored.contains ||
      m.promotions.any (fun p => stored.contains p.pointee) then return false
  for ty in m.types do
    match ty with
    | .layoutOf _ t _ | .raw _ t | .threadLocal _ _ t _ =>
      if stored.contains t then return false
    | .boxed t | .ref _ t | .slice t =>
      if stored.contains t && !transport then return false
    | .borrowUnion fs => if fs.any stored.contains then return false
    | _ => pure ()
  for b in m.body.basicBlocks do
    for st in b.statements do
      if let .Assign _ (.Cast .Transmute op t) := st.kind then
        if stored.contains t || (Projection.callOperandType m op).any stored.contains then return false
    if transport then continue
    match b.terminator.kind with
    | .Call _ args dst .. =>
      if (Projection.callOperandType m (.Copy dst)).any stored.contains then return false
      if args.any (fun a => (Projection.callOperandType m a.operand).any stored.contains) then return false
    | .TailCall .. | .InlineAsm .. | .Yield .. => return false
    | _ => pure ()
  return true

def availableMember (m : MIR.Function) (i e : Nat) (fields : List Nat) (whole : Bool) : Bool :=
  transportable m i (whole && fields.all (coversMember m e))

-- Check accesses in every block, including cleanup, assertion
-- diagnostics and destinations written by a call.
def otherMember (m : MIR.Function) (i : Nat) (allowed : Option (Nat × Nat)) (u : Projection.PlaceUse) : Bool := Id.run do
  let p ← match u with
    | .copy p | .move p | .copyForDeref p | .borrow _ _ p | .reborrow _ _ p
    | .rawAddress _ p | .discriminant p | .write p | .writeDiscriminant p _
    | .fakeRead p | .mention p | .ascribeUserType p | .dropHint p | .drop p => pure p
    | _ => return false
  for step in p.projection, j in [:p.projection.size] do
    let .Field index ty := step | continue
    let parent := {p with projection := p.projection.extract 0 j}
    let some t := Projection.callOperandType m (.Copy parent) | return true
    if t == i && (index != 0 || allowed != some (index,ty)) then return true
  return false

def admitsProjections (m : MIR.Function) (i : Nat) (allowed : Option (Nat × Nat)) : Bool :=
  let conflict := otherMember m i allowed
  m.body.basicBlocks.all fun b => avoidsTerm conflict b.terminator.kind &&
    !b.statements.any (fun st => (Projection.statementSite st.kind).uses.any conflict)

/-- Prefer a single nominal storage slot for an initialized union if
    every construction and every projection uses the same declaration.
    A selection on the Rattle slot must already be the canonical field.
    A different member can still be constructed and passed as a whole.
    Overlapping or reinterpreted members keep the opaque representation. -/
def uniformSelection (m : MIR.Function) (i : Nat) (fields : List Nat) :
    Option (Nat × Nat) := do
  guard (fields.length > 1)
  let mut active := none
  for b in m.body.basicBlocks do
    for st in b.statements do
      let .Assign dst rv := st.kind | continue
      unless Projection.callOperandType m (.Copy dst) == some i do continue
      if let .Use op _ := rv then
        guard ((op matches .Copy _ | .Move _) && Projection.callOperandType m op == some i)
        continue
      let .Aggregate (.Adt _ 0 _ _ (some k)) #[op] := rv | none
      let t ← fields[k]?
      let e ← Projection.callOperandType m op
      guard (sameMember m t e && (active.isNone || active == some (k,e)))
      active := some (k,e)
  let (k,e) ← active
  let whole := admitsProjections m i none
  guard (whole || admitsProjections m i (some (k,e)))
  return (k,e)

def uniformMember (m : MIR.Function) (i : Nat) (fields : List Nat) (transport := true) :
    Option (Nat × Nat) := do
  let (k,e) ← uniformSelection m i fields
  let whole := admitsProjections m i none
  guard (availableMember m i (← fields[k]?) fields (transport && whole))
  return (k,e)

def uniformUnions (m : MIR.Function) (unresolved : Nat → Bool := fun _ => false) :
    Except String MIR.Function := do
  let mut selected : List (Nat × Nat) := []
  let mut types := m.types
  for t in m.types, i in [:m.types.size] do
    let .borrowUnion fields := t | continue
    -- An explicit extent that could not be represented must not fall
    -- back to a smaller externally visible slot.
    let some (k,e) := uniformMember m i fields (!unresolved i) | continue
    let .aggregate .. := memberLayout m i (.borrowUnion [e]) | continue
    selected := (i,k) :: selected
    types := types.set! i (.borrowUnion [e])
  if selected.isEmpty then return m
  let blocks ← m.body.basicBlocks.mapM fun b => do
    let statements ← b.statements.mapM fun st => do
      let .Assign dst (.Aggregate kind args) := st.kind | return st
      let some t := Projection.callOperandType m (.Copy dst) | return st
      let some k := selected.lookup t | return st
      let .Adt id 0 params ann (some active) := kind | throw "expected active member"
      unless active == k do throw "inconsistent active member"
      return {st with kind := .Assign dst (.Aggregate (.Adt id 0 params ann (some 0)) args)}
    return {b with statements}
  return {m with types,body := {m.body with basicBlocks := blocks}}

section
open Miri.MIR

/-- Size and alignment of a scalar or padding-free product. Reject layouts
    whose field order could leave holes. This is only a bound on an access,
    never evidence that the bytes are initialized or valid at the new type. -/
def plainLayout (m : MIR.Function) : Nat → TyId → Option (Nat × Nat)
  | 0,_ => none
  | fuel+1,t => do
    let ty ← m.types[t]?
    match ty with
    | .manuallyDrop inner => plainLayout m fuel inner
    | .array e n =>
      let (size,align) ← plainLayout m fuel e
      return (n * size,align)
    | .aggregate (.tuple _) fields | .aggregate (.adt _ [_]) fields =>
      let mut n := 0
      let mut a := 1
      for f in fields do
        let (size,align) ← plainLayout m fuel f
        guard (n % align == 0)
        n := n + size
        a := max a align
      guard (n % a == 0)
      return (n,a)
    | _ =>
      let n ← Emit.scalarBytes ty
      return (n,n)

/-- If a selected field alone has insufficient alignment, append a
    zero-length array to request the compiler's exact alignment. This
    adds padding, never an initialized dummy byte. A member with a
    stronger alignment than the union cannot use this representation. -/
def unionStorage (m : MIR.Function) (i e : TyId) (fields : List Nat) (extent : Nat × Nat) :
    Option (MIR.Ty × Option MIR.Ty) := do
  let .aggregate (.adt name [1]) [_] := memberLayout m i (.borrowUnion [e]) | none
  let layout := plainLayout m (m.types.size + 1)
  let (size,align) := extent
  let (n,a) ← layout e
  guard (0 < align && a ≤ align && size == ((n + align - 1) / align) * align)
  guard (fields.all fun t => m.types[t]? == some .unit || (layout t).any (·.1 ≤ size))
  if align == a then return (.aggregate (.adt name [1]) [e],none)
  let k ← m.types.findIdx? (fun ty => Emit.scalarBytes ty == some align)
  return (.aggregate (.adt name [2]) [e,m.types.size],some (.array k 0))

/-- Check typed transports against a compiler-supplied extent. Exclude
    incoming storage, transmutations and escaping raw views as for a
    single member. The selected slot stays at offset zero. -/
def alignedUnions (x : OpenItem) (m : MIR.Function) : Except String MIR.Function := do
  let mut types := m.types
  let mut selected : List (Nat × Nat × Option Nat) := []
  for ty in m.types, i in [:m.types.size] do
    let .borrowUnion fields := ty | continue
    let some extent := x.types[i]?.bind (·.unionLayout?) | continue
    let some (k,e) := uniformSelection m i fields | continue
    unless transportable m i true do continue
    let some (shape,marker) := unionStorage {m with types} i e fields extent | continue
    selected := (i,k,marker.map fun _ => types.size) :: selected
    types := types.set! i shape
    if let some z := marker then types := types.push z
  if selected.isEmpty then return m
  let blocks ← m.body.basicBlocks.mapM fun b => do
    let statements ← b.statements.mapM fun st => do
      let .Assign dst (.Aggregate kind args) := st.kind | return st
      let some t := Projection.callOperandType m (.Copy dst) | return st
      let some (k,marker) := selected.lookup t | return st
      let .Adt id 0 params ann (some active) := kind | throw "expected a union constructor"
      unless k == active && args.size == 1 do throw "inconsistent active field"
      let ops := match marker with
        | none => args
        | some z => args.push (.Constant ⟨st.sourceInfo.span,none,.Val .ZeroSized z⟩)
      return {st with kind := .Assign dst (.Aggregate (.Adt id 0 params ann none) ops)}
    return {b with statements}
  return {m with types,body := {m.body with basicBlocks := blocks}}

def fitsView (m : MIR.Function) (carrier view : TyId) : Bool := Id.run do
  if sameMember m carrier view then return true
  let layout := plainLayout m (m.types.size + 1)
  let some (n,a) := layout carrier | return false
  let some (k,b) := layout view | return false
  return k ≤ n && b ≤ a

def outsideView (m : MIR.Function) (i carrier : Nat) (fields : List Nat)
    (u : Projection.PlaceUse) : Bool := Id.run do
  let p ← match u with
    | .copy p | .move p | .copyForDeref p | .borrow _ _ p | .reborrow _ _ p
    | .rawAddress _ p | .discriminant p | .write p | .writeDiscriminant p _
    | .fakeRead p | .mention p | .ascribeUserType p | .dropHint p | .drop p => pure p
    | _ => return false
  if p.projection.any (· == .Index i) then return true
  if p.localId != i then return false
  let some (ProjectionElem.Field k t) := p.projection[0]? | return true
  return fields[k]? != some t || !fitsView m carrier t

/-- A full read at another type can use the ordinary Rattle transmute
    operation. Its size and validity obligations apply at each instance. -/
def viewRead (m : MIR.Function) (i carrier : Nat) (fields : List Nat) (rv : Rvalue) :
    Option Rvalue := do
  let .Use op retag := rv | none
  let p ← match op with
    | .Move p | .Copy p => some p
    | _ => none
  guard (p.localId == i)
  let #[.Field k t] := p.projection | none
  guard (fields[k]? == some t)
  let base := if op matches .Move _ then Operand.Move ⟨i,#[]⟩ else .Copy ⟨i,#[]⟩
  if sameMember m carrier t then return .Use base retag
  let layout := plainLayout m (m.types.size + 1)
  guard ((m.types[carrier]? matches some (.param _)) && (m.types[t]? matches some (.param _)) ||
      (layout carrier).any fun x => (layout t).any (·.1 == x.1))
  return .Cast .Transmute base t

/-- Retain the alignment of a same-size, more strongly aligned integer
    alternative. Construction then uses a full-width transmute, which
    keeps the byte representation instead of converting the number. -/
def storageCarrier (m : MIR.Function) (fields : List Nat) (e : TyId) : TyId := Id.run do
  let some (n,a) := plainLayout m (m.types.size + 1) e | return e
  if n ≤ a then return e
  for k in fields do
    let some t@(.int _) := m.types[k]? | continue
    if Emit.scalarBytes t == some n then return k
  return e

/-- Only narrow a private storage slot whose whole definitions initialize
    the same carrier and whose uses select declared fields. Check diagnostic,
    cleanup and call output places too. No whole value or address may escape. -/
def isolatedMember (m : MIR.Function) (i : LocalId) (fields : List Nat) : Option Nat := do
  guard (i > m.body.argumentCount && fields.length > 1)
  let mut active := none
  for b in m.body.basicBlocks do
    for st in b.statements do
      let .Assign ⟨dst,#[]⟩ rv := st.kind | continue
      if dst != i then continue
      let .Aggregate (.Adt _ 0 _ _ (some k)) #[op] := rv | none
      let t ← fields[k]?
      let e ← Projection.callOperandType m op
      guard (sameMember m t e && (active.isNone || active == some e))
      active := some e
  let e ← active
  guard (e < m.types.size && !emptyType m (m.types.size + 1) e && !singleton m (m.types.size + 1) e)
  let e := storageCarrier m fields e
  let conflict := outsideView m i e fields
  for b in m.body.basicBlocks do
    guard (avoidsTerm conflict b.terminator.kind)
    for st in b.statements do
      if let .Assign dst rv := st.kind then
        if dst.localId != i || !dst.projection.isEmpty then guard (!conflict (.write dst))
        guard ((viewRead m i e fields rv).isSome || !(Projection.rvalueUses rv).any conflict)
      else guard (!(Projection.statementSite st.kind).uses.any conflict)
  return e

/-- A private union has one storage location. Normalize whole constructors
    and full reads in the value projection only. Every other view addresses
    byte zero of the same location. The loan projection keeps the union. -/
def localUnions (m : MIR.Function) : MIR.Function × List (LocalId × List TyId) := Id.run do
  let mut views := []
  let mut locals := m.body.locals
  for i in [:locals.size] do
    let some (.borrowUnion fs) := m.types[locals[i]!]? | continue
    let some e := isolatedMember m i fs | continue
    views := (i,fs) :: views
    locals := locals.set! i e
  if views.isEmpty then return (m,[])
  let blocks := m.body.basicBlocks.map fun b =>
    let statements := b.statements.map fun st => Id.run do
      let .Assign dst rv := st.kind | return st
      if dst.projection.isEmpty && (views.lookup dst.localId).isSome then
        if let .Aggregate _ #[op] := rv then
          let e := locals[dst.localId]!
          let value := if Projection.callOperandType m op == some e then Rvalue.Use op .No
            else .Cast .Transmute op e
          return {st with kind := .Assign dst value}
      for (i,fs) in views do
        if let some r := viewRead m i locals[i]! fs rv then
          return {st with kind := .Assign dst r}
      return st
    {b with statements}
  return ({m with body := {m.body with locals,basicBlocks := blocks}},views)

/-- When storage cannot be observed, a locally selected union can use a
    tagged value. A whole copy transfers the tag. Every projection must
    be dominated in its block by a matching assignment, including after
    a move or storage boundary. Never use the tag to justify a different
    view. No partial assignment, pointer or borrow can observe a member. -/
def privateSelections (m : MIR.Function) (t : TyId) (fields : List Nat) :
    Option MIR.Function := do
  guard (fields.length > 1 && m.body.locals.contains t)
  guard (fields.all (· < m.types.size) && availableMember m t t fields false)
  let name := s!"union#{t}"
  guard (!m.types.any fun ty => match ty with
    | .aggregate k _ => k.nominal.any (·.1 == name)
    | _ => false)
  let owns := fun i => m.body.locals[i]? == some t
  let slots := (List.range m.body.locals.size).filter owns
  let touches := fun (u : Projection.PlaceUse) => slots.any (Projection.PlaceUse.mentions · u)
  let mut used := false
  let mut blocks := #[]
  for b in m.body.basicBlocks do
    guard (avoidsTerm touches b.terminator.kind)
    let mut active : List (LocalId × Nat) := []
    let mut code := #[]
    for st in b.statements do
      let kind := st.kind
      if !(Projection.statementSite kind).uses.any touches then
        code := code.push st
        continue
      match kind with
      | .StorageLive i | .StorageDead i =>
        active := active.filter (·.1 != i)
        code := code.push st
      | .Assign dst rv =>
        if owns dst.localId then
          guard dst.projection.isEmpty
          let (tag,value) ← match rv with
          | .Aggregate (.Adt id 0 args user (some k)) #[op] => do
            guard (!(Projection.operandUses op).any touches)
            let f ← fields[k]?
            guard (Emit.sameField m m.types.size f (← Projection.callOperandType m op))
            pure (k,Rvalue.Aggregate (.Adt id k args user none) #[op])
          | .Use (.Move ⟨i,#[]⟩) _ | .Use (.Copy ⟨i,#[]⟩) _ => do
            guard (owns i)
            pure (← active.lookup i,rv)
          | _ => none
          if let .Use (.Move p) _ := rv then
            active := active.filter (·.1 != p.localId)
          active := (dst.localId,tag) :: active.filter (·.1 != dst.localId)
          code := code.push {st with kind := .Assign dst value}
          used := true
        else
          guard (!touches (.write dst))
          let .Use op mode := rv | none
          let p ← match op with
            | .Move p | .Copy p => some p
            | _ => none
          let #[.Field k f] := p.projection | none
          guard (active.lookup p.localId == some k && Emit.sameField m m.types.size (← fields[k]?) f)
          let view := {p with projection := #[.Downcast none k,.Field 0 f]}
          let move := op matches .Move _
          let arg := if move then Operand.Move view else .Copy view
          if move then active := active.filter (·.1 != p.localId)
          code := code.push {st with kind := .Assign dst (.Use arg mode)}
      | _ => none
    blocks := blocks.push {b with statements := code}
  guard used
  let shape := MIR.Ty.aggregate (.adt name (fields.map fun _ => 1)) fields
  return {m with types := m.types.set! t shape,body := {m.body with basicBlocks := blocks}}

def selectionIndices (m : MIR.Function) : List Nat :=
  m.types.toList.zipIdx.filterMap fun
    | (.borrowUnion (_ :: _ :: _), i) => some i
    | _ => none

def selectUnion (m : MIR.Function) (t : Nat) : MIR.Function := Id.run do
  let some (.borrowUnion fields) := m.types[t]? | return m
  if enclosingTypes m t != [t] then return m
  return (privateSelections m t fields).getD m

/-- Project privately selected members before deriving both the value
    and loan rows. Only whole initialization can change the active
    member. No outgoing edge may carry a usable field selection. Thus
    the tag records a reaching definition, never separated storage for
    two simultaneous views of an overlapping place. -/
def closedSelections (m : MIR.Function) : MIR.Function :=
  (selectionIndices m).foldl selectUnion m

/-- An incoming union or an imported constant can have one observed
    scalar representation even when several member names select it.
    Require the exact extent and check *every* use of the declaration.
    No reference to a member or whole-value escape can use this rule. -/
def observedMember (m : MIR.Function) (t : TyId) (fields : List TyId)
    (extent : Nat × Nat) : Option (TyId × List LocalId) := do
  guard (fields.length > 1)
  let layout := plainLayout m (m.types.size + 1)
  guard (fields.all fun f => (layout f).any fun (n,a) => n ≤ extent.1 && a ≤ extent.2)
  let ids := m.body.locals.toList.zipIdx.filterMap fun (k,i) => if k == t then some i else none
  guard (!ids.isEmpty && !ids.contains 0)
  let outer := enclosingTypes m t
  guard (!m.body.locals.any (fun k => k != t && outer.contains k) &&
    !m.promotions.any fun p => outer.contains p.pointee)
  let mut observed := none
  for b in m.body.basicBlocks do
    let term := b.terminator.kind
    if let .Call _ _ dst .. := term then guard (!ids.contains dst.localId)
    guard (!(term matches .InlineAsm .. | .Yield ..))
    let mut sites := [Projection.terminatorSite term]
    for st in b.statements do
      if let .Assign dst rv := st.kind then
        if ids.contains dst.localId then
          guard (dst.projection.isEmpty)
          let .Use (.Constant ⟨_,_,.Val (.Indirect ..) decl⟩) _ := rv | none
          guard (decl == t)
          continue
      sites := Projection.statementSite st.kind :: sites
    for site in sites do
      for use in site.uses ++ site.diagnosticUses do
        unless ids.any use.mentions do continue
        match use with
        | .storageLive _ | .storageDead _ => pure ()
        | .copy ⟨i,#[.Field k e]⟩ | .move ⟨i,#[.Field k e]⟩ =>
          guard (ids.contains i && fields[k]? == some e)
          guard (observed.isNone || observed == some e)
          observed := some e
        | _ => none
  let e ← observed
  guard ((m.types[e]? matches some (.int _) | some (.float _)) && layout e == some extent)
  return (e,ids)

/-- Keep the original constant identifier and allocation. Its import
    now specifies the scalar that the caller must supply. -/
def observedUnions (x : OpenItem) (m : MIR.Function) :
    MIR.Function × List (LocalId × List TyId) := Id.run do
  let mut types := m.types
  let mut locals := m.body.locals
  let mut views := []
  for ty in m.types, t in [:m.types.size] do
    let .borrowUnion fields := ty | continue
    let some extent := x.types[t]?.bind (·.unionLayout?) | continue
    let some (e,ids) := observedMember m t fields extent | continue
    let some value := m.types[e]? | continue
    types := types.set! t value
    for i in ids do
      locals := locals.set! i e
      views := (i,fields) :: views
  return ({m with types,body := {m.body with locals}},views)

/-- A scalar input can contain a union nested in a product. Retain
    one scalar of the declared size and alignment. Every observed
    member must be an entire scalar read. In particular a subfield
    borrow, assignment or diagnostic cannot be treated as a read. -/
def scalarMember (m : MIR.Function) (t : TyId) (fields : List TyId)
    (extent : Nat × Nat) : Option MIR.Ty := do
  guard (fields.length > 1)
  let layout := plainLayout m (m.types.size + 1)
  guard (fields.all fun e =>
    (m.types[e]? matches some (.int _) | some (.float _)) && layout e == some extent)
  let parents := enclosingTypes m t
  let incoming := m.body.locals.toList.zipIdx.filterMap fun (u,i) =>
    if parents.contains u then some i else none
  guard (!incoming.isEmpty && incoming.all fun i => 0 < i && i ≤ m.body.argumentCount)
  guard (!m.promotions.any fun p => parents.contains p.pointee)
  let mut seen := false
  for b in m.body.basicBlocks do
    let term := b.terminator.kind
    guard (!(term matches .InlineAsm .. | .Yield ..))
    if let .Call _ _ dst .. := term then guard (!incoming.contains dst.localId)
    for site in Projection.terminatorSite term ::
        b.statements.toList.map (fun st => Projection.statementSite st.kind) do
      for use in site.uses ++ site.diagnosticUses do
        unless incoming.any use.mentions do continue
        match use with
        | .storageLive _ | .storageDead _ => pure ()
        | .copy p | .move p | .discriminant p =>
          guard (incoming.contains p.localId)
          let mut parent ← m.body.locals[p.localId]?
          for step in p.projection, j in [:p.projection.size] do
            let .Field k e := step | none
            if parent == t then
              guard (j + 1 == p.projection.size && fields[k]? == some e &&
                (use matches .copy _ | .move _))
              seen := true
            parent := e
          guard (!parents.contains parent)
        | _ => none
  guard seen
  m.types[← fields.head?]?

/-- A one-member union has only one possible value if rustc reports no
    bytes and its sole member has one inhabited, data-free constructor.
    Reuse that constructor only for private, elided locals. In particular
    this cannot invent values for uninhabited or abstract fields. -/
def elidedUnion (m : MIR.Function) (i e : TyId) (extent : Nat × Nat) : Option MIR.Ty := do
  guard (extent == (0,1) && m.types[i]? == some (.borrowUnion [e]))
  guard (singleton m (m.types.size + 1) e && !emptyType m (m.types.size + 1) e)
  let name := s!"union#{i}"
  guard (!m.types.any fun ty => match ty with
    | .aggregate k _ => k.nominal.any (·.1 == name)
    | _ => false)
  let stored := enclosingTypes m i false
  guard (m.body.locals.contains i && !m.promotions.any fun p => stored.contains p.pointee)
  for t in m.body.locals, j in [:m.body.locals.size] do
    if stored.contains t then
      guard (j > m.body.argumentCount && t == i && elidedLocal m j)
  return .aggregate (.adt name [1]) [e]

def elidedUnions (x : OpenItem) (m : MIR.Function) : MIR.Function :=
  if m.body.phase != .Runtime .Optimized then m else
  {m with types := m.types.mapIdx fun i ty => Id.run do
    let .borrowUnion [e] := ty | return ty
    let some extent := x.types[i]?.bind (·.unionLayout?) | return ty
    return (elidedUnion m i e extent).getD ty}

/-- When a union is only transported whole after a full-width bitcast,
    keep the actual carrier, including pointer provenance. This does not
    type a read of any member. The linked caller uses the x86-64 target. -/
def castStorage (m : MIR.Function) (t : TyId) (extent : Nat × Nat) : Option MIR.Ty := do
  guard (admitsProjections m t none)
  let parents := enclosingTypes m t
  guard (!(m.body.locals.toList.take (m.body.argumentCount + 1)).any parents.contains &&
    !m.promotions.any fun p => parents.contains p.pointee)
  let ids := m.body.locals.toList.zipIdx.filterMap fun (u,i) => if t == u then some i else none
  guard (!ids.isEmpty)
  let mut result := none
  for b in m.body.basicBlocks do
    let term := b.terminator.kind
    guard (!(term matches .InlineAsm .. | .Yield ..))
    if let .Call _ _ dst .. := term then guard (!ids.contains dst.localId)
    for st in b.statements do
      let .Assign dst rv := st.kind | continue
      unless ids.contains dst.localId do continue
      let .Cast .Transmute op target := rv | none
      guard (dst.projection.isEmpty && t == target)
      let e ← Projection.callOperandType m op
      let carrier ← m.types[e]?
      guard (result.isNone || result == some carrier)
      match carrier with
      | .raw _ j =>
        let target := Rattle.Language.x86_64
        guard ((m.types[j]?.bind Emit.scalarBytes).isSome &&
          extent == (Rattle.Language.word_bytes target,target.pointer_align))
      | .int _ | .float _ =>
        guard (plainLayout m (m.types.size + 1) e == some extent)
      | _ => none
      result := some carrier
  result

def scalarUnions (x : OpenItem) (m : MIR.Function) :
    MIR.Function × List (TyId × List TyId) := Id.run do
  let mut types := m.types
  let mut views := []
  for ty in m.types, t in [:m.types.size] do
    let .borrowUnion fields := ty | continue
    let some extent := x.types[t]?.bind (·.unionLayout?) | continue
    if let some carrier := scalarMember m t fields extent then
      types := types.set! t carrier
      views := (t,fields) :: views
    else if let some carrier := castStorage m t extent then
      types := types.set! t carrier
  return ({m with types},views)

/-- Generic union fields can carry opaque loans. Preserve the common
    component at field zero of a single carrier. Every cross-type read
    uses a full bitcast on that field. No other projections or escapes
    are permitted, even through diagnostic operands or cleanup. -/
def parameterCarrier (m : MIR.Function) (t : TyId) (fields : List TyId) : Option MIR.Function := do
  guard (fields.length > 1 && fields.all fun e => m.types[e]? matches some (.param _))
  guard (enclosingTypes m t == [t] && !m.promotions.any fun p => p.pointee == t)
  let ids := m.body.locals.toList.zipIdx.filterMap fun (u,i) => if t == u then some i else none
  let i ← ids.head?
  let carrier ← isolatedMember m i fields
  guard (ids.all fun j => isolatedMember m j fields == some carrier)
  let touches := fun (use : Projection.PlaceUse) => ids.any use.mentions
  let blocks ← m.body.basicBlocks.mapM fun b => do
    guard (avoidsTerm touches b.terminator.kind)
    let statements ← b.statements.mapM fun st => do
      let site := Projection.statementSite st.kind
      if !(site.uses ++ site.diagnosticUses).any touches then return st
      match st.kind with
      | .StorageDead _ | .StorageLive _ => return st
      | .Assign dst (.Aggregate _ #[op]) =>
        guard (ids.contains dst.localId && dst.projection.isEmpty &&
          !(Projection.operandUses op).any touches)
        return {st with kind := .Assign dst (.Aggregate .Tuple #[op])}
      | .Assign dst (.Use op mode) =>
        guard (!touches (.write dst))
        let p ← match op with
          | .Copy p | .Move p => some p
          | _ => none
        let #[.Field k u] := p.projection | none
        guard (ids.contains p.localId && fields[k]? == some u)
        let view := {p with projection := #[.Field 0 carrier]}
        let arg := if op matches .Move _ then Operand.Move view else .Copy view
        let value := if u == carrier then Rvalue.Use arg mode else .Cast .Transmute arg u
        return {st with kind := .Assign dst value}
      | _ => none
    return {b with statements}
  return {m with
    types := m.types.set! t (.aggregate (.tuple 1) [carrier])
    body := {m.body with basicBlocks := blocks}}

/-- A union of unit markers and a single data member can serve as an
    output cell. Require a direct write of that member. Reject other
    projections, including intermediate places, cleanup and diagnostics.
    Reindex the write to the one physical field, just as in the overlapping
    loan projection. No active tag or initializer is inferred. -/
def outputMember (m : MIR.Function) (t : TyId) (fields : List TyId) : Option MIR.Function := do
  guard (fields.length > 1)
  let [(e,k)] := fields.zipIdx.filter (fun (u,_) => m.types[u]? != some .unit) | none
  let .aggregate kind args := memberLayout m t (.borrowUnion [e]) | none
  let stored := enclosingTypes m t false
  guard (!m.body.locals.any stored.contains)
  let conflict := otherMember m t none
  let mut blocks := #[]
  let mut changed := false
  for b in m.body.basicBlocks do
    guard (avoidsTerm conflict b.terminator.kind)
    let mut statements := #[]
    for st in b.statements do
      let site := Projection.statementSite st.kind
      guard (!site.diagnosticUses.any conflict)
      if let .Assign dst value := st.kind then
        let result ← Projection.callOperandType m (.Copy dst)
        guard (result != t)
        if conflict (.write dst) then
          let some (.Field j u) := dst.projection.back? | none
          let parent := {dst with projection := dst.projection.pop}
          guard (j == k && u == e && Projection.callOperandType m (.Copy parent) == some t &&
            !conflict (.write parent) && !(Projection.rvalueUses value).any conflict)
          let dest := {dst with projection := parent.projection.push (.Field 0 e)}
          statements := statements.push {st with kind := .Assign dest value}
          changed := true
          continue
      guard (!site.uses.any conflict)
      statements := statements.push st
    blocks := blocks.push {b with statements}
  guard changed
  return {m with types := m.types.set! t (.aggregate kind args), body := {m.body with basicBlocks := blocks}}

/-- Prefer the existing single-slot representation. Use private tagged
    values for changing active members and private byte views for
    overlapping accesses. These transformations never run on loan rows. -/
def valueUnions (m : MIR.Function) (unresolved : Nat → Bool := fun _ => false) :
    Except String (MIR.Function × List (LocalId × List TyId)) := do
  let mut current ← singleMemberUnions (← uniformUnions m unresolved)
  for ty in current.types, t in [:current.types.size] do
    let .borrowUnion fields := ty | continue
    if let some next := privateSelections current t fields then current := next
    else if let some next := parameterCarrier current t fields then current := next
    else if !unresolved t then current := (outputMember current t fields).getD current
  return localUnions current

end

end Rust.Translation.Import
