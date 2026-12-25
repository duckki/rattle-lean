-- Local: Scan open MIR captures with explicit library and scoped call assumptions.
import Rust.Translation.Projection.Parameters

open Lean (ToJson toJson)
open Rust.Translation Rust.Translation.Import

structure Need where
  row : Nat
  block : Nat
  scope : String
  callee : String
  typeSlot : Option Nat
  definition : Option Nat
  inputComponents : Nat
  resultComponents : Nat
  needsFamilyOrigin : Bool
deriving ToJson

structure OpenScan where
  rows : Nat
  blocks : Array Nat
  normal : Nat
  unwind : Nat
  terminal : Nat
  families : Nat
  cells : Nat
deriving ToJson

def scanOpen (f : Rust.MIR.Function) (info : BorrowInfo) : Option OpenScan := do
  let graph ← Parameters.project f info
  -- Use the port valuation itself as the client state. No value or
  -- external effect is chosen by the scanner.
  let read : Parameters.Observe ((p : Parameters.Port) → Parameters.Value Nat p) Nat :=
    fun state => state
  let bound ← graph.symbolic read
  guard ((graph.bind read (fun _ => none)).isSome == graph.parameters.isEmpty)
  guard (bound.size == graph.rows.size)
  for i in [:bound.size] do
    let some original := graph.rows[i]?.join
    | do
      guard (bound[i]?.join.isNone)
      continue
    let linked ← bound[i]?.join
    guard (linked.effect.isSome == original.action.isSome)
    if graph.parameters.isEmpty then
      let (events,successors) ← sourceEvents f info i
      guard (linked.events == events && linked.successors == successors)
      guard (linked.routes == (← routesAt f info i))
  let rows := graph.rows.filterMap id
  let actions := rows.filterMap (·.action)
  let count := fun e => (actions.filter (·.exit == e)).size
  for s in graph.parameters do
    let exits := (actions.filter (·.signature.block == s.block)).map (·.exit)
    if s.target.isNone then
      guard (exits == #[.terminal])
    else if s.unwind matches .Continue | .Cleanup _ then
      guard (exits == #[.normal,.unwind])
    else
      guard (exits == #[.normal])
  let families :=
    graph.parameters.foldl
      (fun n s =>
        n + (s.results.filter (·.family.isSome)).length)
      0
  let cells := graph.parameters.foldl (fun n s => n + s.cells.length) 0
  return ⟨
    rows.size,
    graph.parameters.map (·.block),
    count .normal,
    count .unwind,
    count .terminal,
    families,
    cells
  ⟩

structure RowScan where
  parametric : Option OpenScan := none
  rows : Nat := 0
  refusedAccess : Array Nat := #[]
  refusedTransfers : Array Nat := #[]
  contracts : Array Need := #[]
  localGaps : Array Nat := #[]
deriving ToJson

structure BodyScan extends RowScan where
  name : String
  shapeError : Option String := none
  abstractProjection : Option RowScan := none
deriving ToJson

structure CaptureScan where
  capture : String
  importError : Option String := none
  bodies : Array BodyScan := #[]
deriving ToJson

-- With zero formal arguments no link or view can feed a result family.
-- A non-variant family also cannot be inactive, static or fresh.
def needsFamilyOrigin (f : Rust.MIR.Function) (p : PendingCall) : Bool :=
  Id.run do
    let some block := f.body.basicBlocks[p.block]? | return false
    let .Call _ #[] _ (some _) .. := block.terminator.kind | return false
    let dest := p.shape.destination
    let some fields := registerShape f dest.1 | return false
    return fields.any
      fun c =>
        c.family.isSome
        && c.variants.isEmpty
        && p.shape.results.any (fun q => dest.2 ++ q == c.path)

def need (src : Rust.MIR.Function) (doc : OpenDocument) (item : OpenItem) (row : Nat)
    (p : PendingCall)
    : Need :=
  let fn := p.directType.bind fun t => item.types[t]?.bind (·.function)
  let scope :=
    match fn with
    | none => if p.assembly then "assembly" else "indirect"
    | some ref =>
        if ref.hasLocalBody?.getD false then
          if (p.directType.bind (doc.localBody item)).isSome then
            "captured"
          else
            "omitted"
        else if ref.definition < 2 ^ 32 then
          "local dispatch"
        else
          "external"
  ⟨
    row,
    p.block,
    scope,(fn.map (·.path)).getD
            (if p.assembly then "<inline assembly>" else "<function pointer>"),
    p.directType,
    fn.map (·.definition),
    p.shape.arguments.flatten.length,
    p.shape.results.length,
    needsFamilyOrigin src p
  ⟩

def scanFunction (doc : OpenDocument) (item : OpenItem) (info : BorrowInfo)
    (f : Rust.MIR.Function)
    : RowScan :=
  Id.run do
    let src := f.calls
    let reported := info.splitUnwind src
    let mut result : RowScan := {}
    for row in [:3 * src.body.basicBlocks.size] do
      if (Projection.sourceBlock src row reported).isSome then
        result := {result with rows := result.rows + 1}
        let missing := (sourceEvents f info row).isNone
        if missing then
          result := {result with refusedAccess := result.refusedAccess.push row}
        let refused := (routesAt f info row).isNone
        if refused then
          result := {result with refusedTransfers := result.refusedTransfers.push row}
        let pending := if refused then (routePlanAt f info row).bind (·.pending) else none
        if let some p := pending then
          result :=
            {result with contracts := result.contracts.push (need src doc item row p)}
        if missing || (refused && pending.isNone) then
          result := {result with localGaps := result.localGaps.push row}
    return {result with parametric := scanOpen f info}

inductive Profile where
  | baseline
  | assertions
  | library
  | scoped
deriving BEq

def scanItem (profile : Profile) (doc : OpenDocument) (item : OpenItem) : BodyScan :=
  let info := doc.borrowInfo item
  let scan :=
    fun f =>
      let base := if profile == .baseline then info else item.withAssertFailed f info {}
      let base := base.consumeFinalUses f
      let resolve :=
        fun p =>
          item.libraryContract f p
          <|> (do
                guard (profile == .scoped)
                doc.scopedCall item f p <|> doc.capturedOrigin item f p)
      let supplied :=
        if profile == .scoped || profile == .library then
          withSiteContracts f base resolve
        else
          base
      scanFunction doc item supplied f
  match item.borrowFunction with
  | .error msg =>
      {
        name := item.name,
        shapeError := some msg,
        abstractProjection :=
          (item.borrowFunction BorrowArgs.abstractTypes).toOption.map scan
      }
  | .ok f => {name := item.name, toRowScan := scan f}

def scanCapture (profile : Profile) (capture input : String) : CaptureScan :=
  match parseOpen input with
  | .error msg => {capture, importError := some msg}
  | .ok doc => {capture, bodies := doc.bodies.map (scanItem profile doc)}

def main (args : List String) : IO Unit := do
  let profile ←
    match args.head? with
    | some "baseline" => pure Profile.baseline
    | some "assertions" => pure Profile.assertions
    | some "library" => pure Profile.library
    | some "scoped" => pure Profile.scoped
    | _ =>
        throw
          (IO.userError "Expected baseline, assertions, library or scoped, then captures")
  for path in args.drop 1 do
    let result := scanCapture profile path (← IO.FS.readFile path)
    IO.println (toJson result).compress
