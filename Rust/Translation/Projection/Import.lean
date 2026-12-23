-- Local: Build the input to the borrow projection from a rust-mir-1 open document.
module

public import Rust.Translation.Import.Open
public import Rust.Translation.Projection.OpenBorrow

@[expose] public section
namespace Rust.Translation.Import

/-- One instantiation of an open item. Use rustc binder numbers, with
    `.constArg n` for a usize argument. Type indices in the supplied shapes
    refer to the item's original table followed by `extra`. -/
structure BorrowArgs where
  argument : Nat → Option Rust.MIR.Ty := fun _ => none
  -- The associated declaration ID alone does not identify its arguments.
  associated : Miri.MIR.DefId → Nat → Option Rust.MIR.Ty := fun _ _ => none
  extra : Array Rust.MIR.Ty := #[]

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
  | .unit | .int _ | .bool | .float _ | .borrowFamily => pure ()
  | .ref _ i | .raw _ i | .slice i | .array i _ | .boxed i | .maybeUninit i => check i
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

def BorrowArgs.instantiate (a : BorrowArgs) (table : Array TypeRef) (ty : Rust.MIR.Ty)
    : Result Rust.MIR.Ty := do
  match ty with
  | .param p =>
      let some actual := a.argument p | throw s!"missing type argument {p}"
      checkBorrowShape actual table a.extra.size
      return actual
  | .constParam p _ => return .constArg (← a.length p)
  | .arrayParam e i =>
      let some (.constParam p _) := table[i]?.bind (·.shape?)
      | throw "missing array length binder"
      return .array e (← a.length p)
  | _ => return ty

-- Validate every repeat, including ones with no reference components.
-- Preserve the original count IDs so structural embedding sees exactly
-- the input body. Only the projection interprets the extra table entry.
def OpenItem.checkRepeats (f : OpenItem) (args : BorrowArgs) (src : Rust.MIR.Function)
    : Result (Array Rust.MIR.Ty) := do
  let mut counts := Array.replicate f.constants.size (none : Option Nat)
  let mut used := false
  for b in f.body.basicBlocks do
    for s in b.statements do
      let .Assign p (.Repeat _ i) := s.kind | continue
      let some table := f.repeatLengths? | throw "missing repeat length table"
      unless table.size == counts.size do
        throw "invalid repeat length table"
      let some (some k) := table[i]? | throw s!"unknown repeat length {i}"
      let n ←
        match k with
        | .known n => pure n
        | .param p => args.length p
      let (t,_) ← ((placeTy p).run ⟨src,#[]⟩).run ()
      let some (.array _ expected) := src.types[t]?
      | throw "repeat destination is not an array"
      unless n == expected do
        throw "repeat length mismatch"
      counts := counts.set! i (some n)
      used := true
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
        | some (.aggregate _ fields) => fields
        | some (.ref _ i) | some (.boxed i) | some (.array i _) | some (.slice i) => [i]
        | _ => []
      pending := (children ++ rest).eraseDups.filter (fun i => !seen.contains i)
    return false

def OpenItem.borrowTypes (f : OpenItem) (args : BorrowArgs := {})
    : Result (Array Rust.MIR.Ty) := do
  let table ←
    f.types.mapIdxM
      fun i t => do
        args.instantiate f.types (← t.borrowType f.types i args)
  for ty in args.extra do
    checkBorrowShape ty f.types args.extra.size
  let types := table ++ args.extra
  -- Traverse hidden edges before erasing any marker. A payload with
  -- possible loans is an indivisible family, including nested markers.
  let src : Rust.MIR.Function :=
    { name := f.name, parameters := 0, types, body := f.body }
  let hidden := fun i => f.types[i]?.bind (·.hidden?)
  let projected :=
    types.mapIdx
      fun i ty =>
        let payload :=
          match ty with
          | .maybeUninit j => some j
          | _ => hidden i
        if payload.any (fun j => !ownedOnly src j hidden) then .borrowFamily else ty
  -- Keep the outer loan and a distinct family for each recursive
  -- reference. Regular Box recursion still uses the nominal family layout.
  let mut bounded := projected
  for ty in projected, i in [:projected.size] do
    if let .ref mode t := ty then
      if recursiveReference projected i t then
        bounded := (bounded.set! i (.ref mode bounded.size)).push .borrowFamily
  f.checkRepeats args {src with types := bounded}

/-- Read the compiler's type indices without changing any part of the MIR body.
    Function IDs in call summaries refer to this compiler session. -/
def OpenItem.borrowFunction (f : OpenItem) (args : BorrowArgs := {})
    : Result Rust.MIR.Function := do
  let types ← (f.borrowTypes args).mapError fun e => s!"{f.name}: {e}"
  return { name := f.name, parameters := 0, types, body := f.body }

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
