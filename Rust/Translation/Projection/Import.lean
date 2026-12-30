-- Local: Build the input to the borrow projection from a rust-mir-1 open document.
module

public import Rust.Translation.Import.Open
public import Rust.Translation.Projection.Extract
public import Rust.Translation.Projection.Consumption
public import Rust.Translation.Projection.OpenBorrow

@[expose] public section
namespace Rust.Translation.Import
open Miri.MIR

/-- One instantiation of an open item. Use rustc binder numbers, with
    `.constArg n` for a usize argument. Type indices in the supplied shapes
    refer to the item's original table followed by `extra`. -/
structure BorrowArgs where
  argument : Nat → Option Rust.MIR.Ty := fun _ => none
  -- The associated declaration ID alone does not identify its arguments.
  associated : Miri.MIR.DefId → Nat → Option Rust.MIR.Ty := fun _ _ => none
  extra : Array Rust.MIR.Ty := #[]
  abstractLengths : Bool := false

/-- Keep unresolved types as opaque loan families and retain unresolved array length binders.
    Projection can move a family intact. An array with unknown length can be projected as a
    whole value when its elements carry no loan components. -/
def BorrowArgs.abstractTypes (args : BorrowArgs := {}) : BorrowArgs :=
  {
    args with
      argument := fun binder => args.argument binder <|> some .borrowFamily
      associated :=
        fun definition slot => args.associated definition slot <|> some .borrowFamily
      abstractLengths := true
  }

-- A const binder occupies a table slot but cannot be the type of a
-- field or pointee, even if the substitution supplies a valid length.
def borrowTypeIndex (table : Array TypeRef) (extra i : Nat) : Bool :=
  i < table.size + extra && !((table[i]?.bind (·.shape?)) matches some (.constParam ..))

-- Only concrete value shapes belong here. In particular a substitution
-- cannot select a call model, substitute a linked index or invent a witness.
def checkBorrowShape (ty : Rust.MIR.Ty) (table : Array TypeRef) (extra : Nat := 0)
    : Result Unit := do
  let check (i : Nat) : Result Unit := do
    unless borrowTypeIndex table extra i do
      throw s!"invalid borrow type index {i}"
  match ty with
  | .unit | .int _ | .bool | .float _ | .borrowFamily | .taskContext => pure ()
  | .ref _ i | .raw _ i | .slice i | .array i _ | .boxed i | .maybeUninit i => check i
  | .borrowUnion fields =>
      if fields.isEmpty then throw "empty union"
      fields.forM check
  | .fnPtr args ret =>
      for i in args do
        check i
      check ret
  | .aggregate kind fields =>
      for i in fields do
        check i
      match kind with
      | .never | .tuple _ | .closure _ _ [] | .option | .result | .adt .. | .tagged .. =>
          pure ()
      | .frame _ n states =>
          unless fields.head?.isSome
                  && n < fields.length
                  && (states.flatMap (·.fields)).all (· < Rust.MIR.savedCount states) do
            throw "invalid coroutine frame"
      | _ => throw "unsupported borrow aggregate"
      unless fields.length == kind.arity do
        throw "invalid borrow field count"
  | _ => throw "unsupported borrow type"

-- Validate the original indices before appending any argument types.
def TypeRef.borrowType (t : TypeRef) (table : Array TypeRef) (i : Nat)
    (args : BorrowArgs := {})
    : Result Rust.MIR.Ty := do
  if let some id := t.associated? then
    if t.function.isSome || t.shape?.isSome || t.hidden?.isSome then
      throw "ambiguous associated type"
    let some ty := args.associated id i
    | throw s!"missing associated type {id} at slot {i}"
    checkBorrowShape ty table args.extra.size
    return ty
  if let some fn := t.function then
    if t.shape?.isSome || t.hidden?.isSome then throw "ambiguous function type"
    return .fnDef (.direct fn.definition [])
  let some ty := t.shape? | throw s!"missing borrow shape for {t.display}"
  if let some i := t.hidden? then
    unless borrowTypeIndex table 0 i && (ty matches .unit | .boxed _) do
      throw "invalid hidden payload"
  match ty with
  | .param _ => pure ()
  | .constParam _ i =>
      unless (table[i]?.bind (·.shape?)) == some (.int .usize) do
        throw "invalid const parameter type"
  | .arrayParam e n =>
      unless borrowTypeIndex table 0 e && n < table.size do
        throw "invalid array parameter"
  | _ => checkBorrowShape ty table
  return ty

def BorrowArgs.length (a : BorrowArgs) (p : Nat) : Result Nat := do
  let some (.constArg n) := a.argument p | throw s!"expected usize argument {p}"
  return n

def BorrowArgs.lengthOrBinder (a : BorrowArgs) (p : Nat) : Result (Option Nat) :=
  if a.abstractLengths && (a.argument p matches none | some .borrowFamily) then
    .ok none
  else
    some <$> a.length p

def BorrowArgs.instantiate (a : BorrowArgs) (table : Array TypeRef) (ty : Rust.MIR.Ty)
    : Result Rust.MIR.Ty := do
  match ty with
  | .param p =>
      let some actual := a.argument p | throw s!"missing type argument {p}"
      checkBorrowShape actual table a.extra.size
      return actual
  | .constParam p _ => return (← a.lengthOrBinder p).elim ty .constArg
  | .arrayParam e i =>
      let some (.constParam p _) := table[i]?.bind (·.shape?)
      | throw "missing array length binder"
      return (← a.lengthOrBinder p).elim ty (.array e)
  | _ => return ty

-- Validate every repeat, including ones with no reference components.
-- Preserve the original count IDs so structural embedding sees exactly
-- the input body. Only the projection interprets the extra table entry.
def OpenItem.checkRepeats (f : OpenItem) (args : BorrowArgs) (src : Rust.MIR.Function)
    : Result (Array Rust.MIR.Ty) := do
  let mut counts := Array.replicate f.constants.size (none : Option Nat)
  let mut used := false
  -- Walk the underlying lists in order. Indexed Array iteration
  -- makes the kernel traverse the preceding blocks at each step.
  for b in f.body.basicBlocks.toList do
    for s in b.statements.toList do
      let .Assign p (.Repeat _ i) := s.kind | continue
      let some table := f.repeatLengths? | throw "missing repeat length table"
      unless table.size == counts.size do
        throw "invalid repeat length table"
      let some (some k) := table[i]? | throw s!"unknown repeat length {i}"
      let length ←
        match k with
        | .known n => pure (some n)
        | .param p => args.lengthOrBinder p
      let (t,_) ← ((placeTy p).run ⟨src,#[]⟩).run ()
      match length, src.types[t]? with
      | some n, some (.array _ expected) =>
          unless n == expected do
            throw "repeat length mismatch"
          counts := counts.set! i (some n)
          used := true
      | none, some (.arrayParam elem index) =>
          let .param binder := k | throw "expected a repeat length binder"
          let some (.constParam p _) := src.types[index]?
          | throw "missing repeat destination binder"
          unless binder == p do
            throw "repeat length binder mismatch"
          unless (components src src.types.size elem).any (·.isEmpty) do
            throw "expected a concrete length for a borrow-bearing repeat"
      | _, _ => throw "repeat destination is not a compatible array"
  return if used then src.types.push (.repeatLengths counts.toList) else src.types

-- Follow exactly the edges that expose nested components, excluding raw
-- pointers. A cycle through a reference needs a finite summary even when
-- all of its compiler type indices are known.
def recursiveReference (types : Array Rust.MIR.Ty) (index pointee : Nat) : Bool :=
  Id.run do
    let mut pending := [pointee]
    let mut seen := []
    for _ in [:types.size] do
      let t :: rest := pending | break
      if t == index then return true
      seen := t :: seen
      let children :=
        match types[t]? with
        | some (.aggregate _ fields) | some (.borrowUnion fields) => fields
        | some (.ref _ i) | some (.boxed i) | some (.array i _) | some (.slice i) => [i]
        | _ => []
      pending := (children ++ rest).eraseDups.filter (fun i => !seen.contains i)
    return false

/-- A copyable, zero-sized marker for a shared reference can carry the
    lender of a raw pointer to the same element type. Check every record
    that uses that marker slot so a sibling in one record cannot change
    the treatment of an unrelated record. The slot grants no access to
    raw memory. The provider must justify transfers at the call boundary. -/
def OpenItem.sharedRangeMarker (f : OpenItem) (marker payload : Nat) : Bool := Id.run do
  unless f.types[marker]?.bind (·.copyable?) == some true && !f.body.locals.toList.contains marker do
    return false
  let some (.ref .Not elem) := f.types[payload]?.bind (·.shape?) | return false
  let mut paired := false
  for t in f.types do
    match t.shape? with
    | some (.aggregate kind fields) =>
      unless fields.contains marker do continue
      let .adt _ [n] := kind | return false
      let matchesPtr := fun (i : Nat) => f.types[i]?.bind (·.shape?) == some (.raw .Not elem)
      unless fields.length == n && fields.count marker == 1 &&
          fields.countP matchesPtr == 1 do return false
      paired := true
    | some (.borrowUnion fields) => if fields.contains marker then return false
    | some (.boxed i) | some (.ref _ i) | some (.raw _ i) | some (.array i _)
    | some (.arrayParam i _) | some (.slice i) | some (.maybeUninit i) =>
      if i == marker then return false
    | _ => pure ()
  return paired

def OpenItem.borrowTable (f : OpenItem) (args : BorrowArgs := {})
    : Result (Array Rust.MIR.Ty) := do
  let table ←
    f.types.mapIdxM
      fun i t => do
        let result ← args.instantiate f.types (← t.borrowType f.types i args)
        if result == .borrowFamily
            && t.copyable?.getD false
            && (t.associated?.isSome || (t.shape? matches some (.param _))) then
          return .borrowShared
        return result
  for ty in args.extra do
    checkBorrowShape ty f.types args.extra.size
  return table ++ args.extra

def OpenItem.withBorrowTypes (f : OpenItem) (types : Array Rust.MIR.Ty) : Rust.MIR.Function :=
  {name := f.name, parameters := 0, types, body := f.body}

def mapWithHidden {α β : Type} (source : Array TypeRef) (xs : Array α)
    (visit : Nat → α → Option Nat → β) :=
  let markers := source.toList.map (·.hidden?) ++ List.replicate (xs.size - source.size) none
  ((xs.toList.zip markers).zipIdx.map fun ((x,m),i) => visit i x m).toArray

/-- Pairing markers in one pass preserves all indexed lookups, including
    missing markers and additional types supplied by the caller. -/
theorem mapWithHidden_eq {α β : Type} (source : Array TypeRef) (xs : Array α)
    (visit : Nat → α → Option Nat → β) :
    mapWithHidden source xs visit = xs.mapIdx (fun i x => visit i x (source[i]?.bind (·.hidden?))) := by
  have len : xs.size ≤ source.size + (xs.size - source.size) := by omega
  apply Array.ext
  · simp [mapWithHidden, Nat.min_eq_left len]
  · intro k h h'
    simp only [Array.size_mapIdx] at h'
    by_cases hk : k < source.size
    · simp [mapWithHidden, hk, List.getElem_append_left, getElem?_pos]
    · simp [mapWithHidden, hk, List.getElem_append_right, getElem?_neg, Nat.le_of_not_lt hk]

/-- Keep the hidden marker paired with its type during the traversal.
    Lookup by index is still needed when following nested components.
    Added types beyond the source table have no hidden marker. -/
def OpenItem.markFamilies (f : OpenItem) (types : Array Rust.MIR.Ty) : Array Rust.MIR.Ty :=
  -- Traverse hidden edges before erasing any marker. A payload with
  -- possible loans is an indivisible family, including nested markers.
  let src := f.withBorrowTypes types
  let hidden := fun i => f.types[i]?.bind (·.hidden?)
  -- Keep the compiler's MaybeUninit payload path when the body
  -- reaches that storage through a pointer (e.g. Box::new_uninit).
  let exposed :=
    types.toList.filterMap
      fun ty =>
        match ty with
        | .raw _ t => some t
        | _ => none
  mapWithHidden f.types types fun i ty mark =>
    if let .borrowUnion fields := ty then
      if fields.all (fun j => ownedOnly src j hidden)
          || (shape src types.size i).isSome then
        ty
      else
        .borrowFamily
    else
      let payload :=
        match ty with
        | .maybeUninit j => if exposed.contains i then none else some j
        | _ => mark
      if payload.any (fun j => !ownedOnly src j hidden) then
        match ty, payload with
        | .unit, some j => if f.sharedRangeMarker i j then .borrowShared else .borrowMarker
        | .boxed e, some a => .borrowAllocated e a
        | _, _ => .borrowFamily
      else
        ty

def OpenItem.finishTypes (f : OpenItem) (args : BorrowArgs) (projected : Array Rust.MIR.Ty) :
    Result (Array Rust.MIR.Ty) := do
  let mut bounded := projected
  -- The finite box layouts cover specific recursive shapes. When a cycle
  -- has no such layout, retain the owning box as a whole family.
  let basis := f.withBorrowTypes projected
  for ty in projected, i in [:projected.size] do
    if let .boxed t := ty then
      if recursiveReference projected i t
          && (shape basis projected.size i).isNone then
        bounded := bounded.set! i .borrowFamily
  f.checkRepeats args {basis with types := bounded}

def OpenItem.borrowTypes (f : OpenItem) (args : BorrowArgs := {})
    : Result (Array Rust.MIR.Ty) := do
  let types ← f.borrowTable args
  f.finishTypes args (f.markFamilies types)

/-- Read the compiler's type indices without changing any part of the MIR body.
    Function IDs in call summaries refer to this compiler session. -/
def OpenItem.borrowFunction (f : OpenItem) (args : BorrowArgs := {})
    : Result Rust.MIR.Function := do
  let types ← (f.borrowTypes args).mapError fun e => s!"{f.name}: {e}"
  return f.withBorrowTypes types

/-- Attach compiler evidence for immutable allocations and library calls. Both kinds of
    indices belong to this item. An explicit call contract takes precedence. -/
def OpenItem.borrowInfo (f : OpenItem) (info : BorrowInfo := {}) : BorrowInfo :=
  {
    info with
      staticDomain := match f.clauseConflict? with
        | none => info.staticDomain
        | some (clauses,keys) => ⟨List.range clauses.size,[keys.toList]⟩
      inferActivations :=
        info.inferActivations
        || f.body.basicBlocks.toList.any
            (fun block =>
              block.statements.any
                (fun stmt =>
                  stmt.kind matches .Assign _ (.Ref _ (.Mut .TwoPhaseBorrow) _)))
      staticRef := fun i t => (f.staticRefs?.any (·.contains (i,t))) || info.staticRef i t
      closedValue :=
        fun i t =>
          ((f.storage[i]? matches some (.unevaluated _ none _))
            && (f.types[t]?.bind (·.associated?)).isSome)
          || info.closedValue i t
      staticValue :=
        fun i t => f.staticValues?.any (·.contains (i,t)) || info.staticValue i t
      emptyMutRef :=
        fun i t => f.emptyMutRefs?.any (·.contains (i,t)) || info.emptyMutRef i t
      staticTag :=
        fun i t p =>
          (f.staticVariants?.bind
            fun variants =>
              variants.findSome?
                fun fact => do
                  guard (i == fact.slot && t == fact.ty)
                  let path :=
                    fact.path.flatMap
                      fun (tag,k) =>
                        List.replicate tag Rattle.Typing.Side.right
                        ++ Borrow.Places.field k
                  guard (p == .behind :: path)
                  return fact.tag)
          <|> info.staticTag i t p
      immutableBytes :=
        fun i => (f.immutableBytes?.bind (·[i]?.join)) <|> info.immutableBytes i
      knownCall :=
        fun i =>
          info.knownCall i
          <|> (do
                let fn ← f.types[i]?.bind (·.function)
                fn.effect?)
  }

/-- A local body may branch or check assertions if no path calls unknown code,
    drops an object or writes through an input. Loan-bearing results still need
    a separate account of their origins at each return. -/
def OpenItem.localCallEffect (f : OpenItem) : Option KnownCallEffect := do
  guard (!f.dropBody && !f.body.basicBlocks.isEmpty)
  if let #[block] := f.body.basicBlocks then
    if !block.cleanup && (block.terminator.kind matches .Return) then
      if let #[⟨_,.Assign ⟨0,#[]⟩ (.Use op _)⟩] := block.statements then
        match op with
        | .Copy ⟨i,#[]⟩ | .Move ⟨i,#[]⟩ =>
            if i > 0 && i ≤ f.body.argumentCount then
              return .forward (i - 1)
        | _ => pure ()
  let keepsPointees :=
    fun
    | Projection.PlaceUse.move p => !p.projection.any (· matches .Deref)
    | _ => true
  for block in f.body.basicBlocks do
    match block.terminator.kind with
    | .Goto .. | .Return | .Unreachable | .UnwindResume | .UnwindTerminate _ => pure ()
    | .SwitchInt op _ | .Assert op .. =>
        guard ((Projection.operandUses op).all keepsPointees)
    | _ => none
    for statement in block.statements do
      match statement.kind with
      | .Assign ⟨_,#[]⟩ value =>
          guard (!(value matches .ThreadLocalRef _))
          guard ((Projection.rvalueUses value).all keepsPointees)
      | .Intrinsic (.Assume op) => guard ((Projection.operandUses op).all keepsPointees)
      | .StorageLive _
      | .StorageDead _
      | .Nop
      | .Coverage _
      | .ConstEvalCounter
      | .PlaceMention _
      | .FakeRead ..
      | .AscribeUserType ..
      | .BackwardIncompatibleDropHint .. => pure ()
      | _ => none
  return .noReferenceFlow

open Borrow.Places in
/-- Compose the actual assignment routes of a local constructor. Accept only whole
    local initializations with no side effects. Every result is traced to an argument
    path or to a field explicitly absent on the constructed variant. -/
def OpenItem.constructorSummary (item : OpenItem) : Option CallSummary := do
  let .noReferenceFlow ← item.localCallEffect | none
  let f ← item.borrowFunction.toOption
  let result := f.body.argumentCount
  let fields ← registerShape f result
  guard (!fields.isEmpty)
  let #[block] := f.body.basicBlocks | none
  guard (!block.cleanup && (block.terminator.kind matches .Return))
  if let #[⟨_,.Assign ⟨0,#[]⟩ (.Ref _ _ p)⟩] := block.statements then
    guard (fields.map (·.path) == [[]])
    let ([],(i,.behind :: path)) ← projectPlace f p | none
    guard (i < result && !path.contains .behind)
    return {returns := [], views := [{source := (i,[]), returns := [([],path)]}]}
  let mut origins : List (Borrow.Flow.Slot × Option Borrow.Flow.Slot) := []
  for st in block.statements do
    let .Assign dst@⟨i,#[]⟩ value := st.kind | none
    guard (i == 0 || i > result)
    guard
      (value
        matches .Use .. | .Aggregate .Tuple _ | .Aggregate (.Array _) _
                | .Aggregate (.Adt _ _ _ _ none) _ | .Aggregate (.Closure ..) _
                | .Aggregate (.Coroutine ..) _)
    let rs ← assignment f item.borrowInfo 0 0 dst value
    for (_,r) in rs do
      guard (r.constants.isEmpty && r.requires.isEmpty)
      -- Lookup below records one source per field. A dynamic selection
      -- with several candidate origins needs an explicit summary.
      guard ((r.links.map Prod.snd ++ r.inactive).Nodup)
      let previous := origins
      for (source,target) in r.links do
        let input ←
          if source.1 < result then some (some source) else previous.lookup source
        origins := (target,input) :: origins
      for target in r.inactive do
        origins := (target,none) :: origins
  let mut output : CallSummary := {returns := []}
  for c in fields do
    match ← origins.lookup (result,c.path) with
    | some source => output := {output with returns := (source,c.path) :: output.returns}
    | none => output := {output with inactive := c.path :: output.inactive}
  return output

def OpenDocument.localBody (d : OpenDocument) (item : OpenItem) (i : TyId)
    : Option OpenItem := do
  let fn ← item.types[i]?.bind (·.function)
  guard (fn.hasLocalBody?.getD false)
  d.bodies.find? (fun f => f.definition == fn.definition && !f.dropBody)

/-- Use captured bodies for direct calls with no reference flow or a straight-line
    constructor. An unresolved dispatch or an omitted body supplies no local effect.
    Explicit call contracts still take priority. -/
def OpenDocument.borrowInfo (d : OpenDocument) (item : OpenItem) (info : BorrowInfo := {})
    : BorrowInfo :=
  let known := item.borrowInfo info
  {
    known with
      knownCall :=
        fun i =>
          known.knownCall i <|> ((d.localBody item i).bind OpenItem.localCallEffect)
      inferredConstructor :=
        fun i => (d.localBody item i).bind OpenItem.constructorSummary
  }

/-- An open projection uses compiler identities. Access the functions
    explicitly for source analyses. There is no coercion to a linked crate. -/
structure BorrowView where
  functions : Array Rust.MIR.Function

/-- Projection input only. There are no linked function indices, library
    bodies or executable promotion data. Keep every original item in order. -/
def OpenDocument.borrowView (d : OpenDocument)
    (args : OpenItem → BorrowArgs := fun _ => {})
    : Result BorrowView := do
  let functions ← d.bodies.toList.mapM fun f => f.borrowFunction (args f)
  return ⟨functions.toArray⟩

end Rust.Translation.Import
