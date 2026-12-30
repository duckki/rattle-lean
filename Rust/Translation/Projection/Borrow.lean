-- Local: Trusted connection between Rust MIR, its ordered access graph and the lowered body.
module

public import Rust.Translation.Projection.Flags
public import Rust.Logic.BorrowSafety.Analysis.Alternatives
public import Rust.Translation.Link

@[expose] public section
namespace Rust.Translation

open Borrow Borrow.Places
open Rattle.Language (Local)

/-- Invert the source-to-Rattle local renumbering for reference metadata.
    Generic parameters need an instantiation-specific interpretation. -/
def referenceKind (src : MIR.Function) (i : Local) : Option Bool := do
  let n := src.body.argumentCount
  let slot := MIR.sourceLocal n i
  match ← src.types[← src.body.locals[slot]?]? with
  | .ref mutability _ => return (mutability matches .Mut)
  | .raw .Mut t =>
      guard (src.types[t]? matches some .taskContext)
      return true
  | _ => none

/-- Transparent owners pass the address of their payload by value.
    Keep its logical path distinct from the pointer header. -/
def ownedPath (src : MIR.Function) (i : Local) : Option Path := do
  let n := src.body.argumentCount
  let slot := MIR.sourceLocal n i
  match ← src.types[← src.body.locals[slot]?]? with
  | .boxed _ => return field 1
  | .borrowAllocated .. => return field 2
  | .raw .Mut _ =>
    guard (projectedStatic src slot).isSome
    return field 1
  | _ => none

/-- Trace the complete by-value path to each potential owner. A sum
    has separate field names for each variant. An entry only identifies
    a pointer when the projection is active. Stop at references and cycles. -/
def productOwners (m : MIR.Function) :
    Nat → List Nat → Nat → Path → List (Path × Path)
  | 0,_,_,_ => []
  | fuel+1,seen,t,path =>
    if seen.contains t then [] else
    match m.types[t]? with
    | some (.boxed u) =>
      (if path.isEmpty && seen.isEmpty then [] else [(path,field 1)]) ++
        productOwners m fuel (t :: seen) u (path ++ field 1)
    | some (.borrowAllocated u _) =>
      (if path.isEmpty && seen.isEmpty then [] else [(path,field 2)]) ++
        productOwners m fuel (t :: seen) u (path ++ field 2)
    | some (.array u n) =>
      -- Enumerate element paths only if the element has owners.
      -- The element type appears once regardless of the array length.
      let children := productOwners m fuel (t :: seen) u []
      if children.isEmpty then [] else
        (List.range n).flatMap fun j =>
          children.map fun (suffix,inner) => (path ++ elementSlot j ++ suffix,inner)
    | some (.aggregate kind ts) =>
      if kind matches .frame .. then [] else
      ((variantFields kind ts).getD []).zipIdx.flatMap fun (fields,k) =>
        fields.zipIdx.flatMap fun (u,j) =>
          productOwners m fuel (t :: seen) u (path ++ List.replicate k Rattle.Typing.Side.right ++ field j)
    | _ => []

def ownedFields (m : MIR.Function) (i : Local) : List (Path × Path) :=
  if i < m.body.argumentCount && m.types.any (· matches .boxed _ | .borrowAllocated ..) then
    (m.body.locals[MIR.sourceLocal m.body.argumentCount i]?).toList.flatMap fun t =>
      productOwners m m.types.size [] t []
  else []

/-- Resolve a source index in the linked crate. Generated helpers have
    no source index and cannot substitute for a missing function. -/
def linkedFunction (crate : MIR.Crate) (index : Nat)
    : Option Rattle.Language.Function := do
  guard (index < crate.size)
  let lowered ← (Rust.translate crate).toOption
  let item ← lowered.functions[index]?
  guard (item.id = index)
  return item.item

-- Component queries and access events share the borrow projection’s temporaries.
def withReborrows (f : Option MIR.Function) (info : BorrowInfo := {}) :=
  f.bind fun src => (src.expandReborrows info.callReborrows).toOption

namespace Projection

/-- Package the lookup function to keep allocation outside its argument
    lambda in compiled code. -/
structure RowTable (α : Type) where
  lookup : Nat → α

def routeRows (src : Option MIR.Function) (info : BorrowInfo) :
    RowTable (Option (List (Nat × Flow.Route))) :=
  ⟨fun bb => src.bind fun m => routesAt m info bb⟩

/-- All block routes share the same normalized function and component
    families. Preserve failure of the whole input and every block check. -/
def prepareRoutes (src : Option MIR.Function) (info : BorrowInfo) :
    RowTable (Option (List (Nat × Flow.Route))) :=
  let input := Thunk.mk fun _ => src.bind fun m => routeInput m info.indices info.callReborrows
  ⟨fun bb => do
    let (m,families) ← input.get
    let rs ← blockRoutes m info bb
    guard (rs.all fun (_,r) => familyRoute families r)
    return rs⟩

@[csimp] theorem routeRows_eq : routeRows = prepareRoutes := by
  funext src info
  cases src <;> rfl

end Projection

/-- Bind the graph to a specific target function at this crate index.
    Unsupported projections and failed lowering leave the entry absent.
    Binding mutability, Copy and lifetime bounds are source inputs. -/
def borrowSource (crate : MIR.Crate) (index : Nat)
    (permissions : Local → Path → Permissions) (outlives : Flow.OutlivesResult)
    (info : BorrowInfo := {})
    (target : Option Rattle.Language.Function := linkedFunction crate index)
    : Flow.Source where
  returnsAt bb :=
    match crate[index]?.bind (fun src => src.calls.body.basicBlocks[bb]?) with
    | some b => (b.terminator.kind matches .Return)
    | none => false
  regions := info.regions
  fields i :=
    (((withReborrows crate[index]? info).bind fun src => observedFields src i info.indices).getD
      []).filter
      fun f => !f.1.isEmpty
  interior s := ((withReborrows crate[index]? info).map fun src => interiorSlot src s).getD false
  unfoldings i :=
    ((withReborrows crate[index]? info).map
      fun src => familyUnfoldings src i info.indices).getD []
  variants s :=
    ((withReborrows crate[index]? info).bind
      fun src => variantsOf src s info.indices).getD
      []
  routes := (Projection.routeRows crate[index]? info).lookup
  permissions := permissions
  outlivesResult := outlives
  reference i := (withReborrows crate[index]? info).bind fun src => referenceKind src i
  addressBindings := info.addressBindings
  addressRanges := info.addressRanges
  resultAddresses := info.resultAddresses
  staticDomain := info.staticDomain
  storageGroups :=
    let external := ((withReborrows crate[index]? info).map cellGroups).getD []
    if info.addressBindings.isEmpty then external
    else
      let slots := info.addressBindings.map fun b => (b.1.1,[Rattle.Typing.Side.behind])
      let all := (slots ++ external.flatten).eraseDups
      if all.length > 1 then [all] else []
  ownedPath i := (withReborrows crate[index]? info).bind fun src => ownedPath src i
  ownedFields i := ((withReborrows crate[index]? info).map (ownedFields · i)).getD []
  accesses f bb := do
    let src ← crate[index]?
    let linked ← target
    guard (linked = f)
    sourceEvents src info bb

/-- Source facts supplied independently of the proposed loan ends.
    These can depend on the original program, even when two programs
    produce identical optimized MIR. -/
structure BorrowEvidence where
  permissions : Local → Path → Permissions
  outlives : Flow.OutlivesResult
  info : BorrowInfo := {}
  -- Use separate static paths for references with nonuniform origins.
  distinguishOrigins : Bool := false
  -- MIR local numbers. The projection computes each flag value itself.
  flags : List Nat := []

-- Compute the static input without a lowered body. The target guard
-- is applied once, after all path specialization, including empty rows.
structure Projection where
  metadata : Flow.Source
  rows : Graph Event

namespace Projection

/-- Evaluate each requested row at most once per table. A query outside
    the finite prefix performs the original computation, including any
    diagnostic failure. The thunks avoid evaluating unreachable rows. -/
def cachedPrefix {α : Type} (size : Nat) (read : Nat → α) : RowTable α :=
  let table := Array.ofFn fun i : Fin size => Thunk.mk fun _ => read i.val
  ⟨fun i => if h : i < size then (table[i]'(by simpa [table] using h)).get else read i⟩

theorem cachedPrefix_eq {α : Type} (size : Nat) (read : Nat → α) :
    (cachedPrefix size read).lookup = read := by
  funext i
  dsimp only [cachedPrefix]
  split
  · simp
    rfl
  · rfl

/-- Share ordinary rows before path, flag or origin splitting. Metadata
    indexed by local number has a separate bound. -/
def cacheRows (width locals : Nat) (p : Projection) : Projection :=
  let s := p.metadata
  ⟨{s with
    returnsAt := (cachedPrefix width s.returnsAt).lookup
    routes := (cachedPrefix width s.routes).lookup
    reference := (cachedPrefix locals s.reference).lookup
    fields := (cachedPrefix locals s.fields).lookup
    ownedFields := (cachedPrefix locals s.ownedFields).lookup
    ownedPath := (cachedPrefix locals s.ownedPath).lookup},(cachedPrefix width p.rows).lookup⟩

/-- Kernel reduction can use the original projection directly. -/
@[simp] def shareRows (_width _locals : Nat) (p : Projection) : Projection := p

@[csimp] theorem shareRows_eq : shareRows = cacheRows := by
  funext width locals p
  simp [shareRows,cacheRows,cachedPrefix_eq]

end Projection

def BorrowEvidence.project (e : BorrowEvidence) (crate : MIR.Crate) (index : Nat)
    : Projection :=
  let attrs := borrowSource crate index e.permissions e.outlives e.info none
  let raw := fun b => crate[index]?.bind (fun src => sourceEvents src e.info b)
  -- Include both possible edge blocks of a call or a drop.
  let width := 3 * ((crate[index]?).map (·.calls.body.basicBlocks.size)).getD 0
  let locals := (crate[index]?.map (·.body.locals.size)).getD 0
  let shared := Projection.shareRows width locals ⟨attrs,raw⟩
  let p : Projection :=
    if e.flags.isEmpty then
      shared
    else
      match crate[index]? with
      | none => shared
      | some mir => ⟨Flags.split width shared.metadata,Flags.rows mir e.flags width shared.rows⟩
  if e.distinguishOrigins then
    let n := width * 3 ^ e.flags.length
    ⟨p.metadata.distinguish n,p.metadata.alternatives n p.rows⟩
  else
    p

-- Each resolver supplies a complete alternative to the primary call
-- table. Operands, moves, flags and indices are identical in every row.
-- A failed alternative invalidates that block, even when the first works.
def BorrowEvidence.projectCalls (e : BorrowEvidence) (crate : MIR.Crate) (index : Nat)
    (more : List (Miri.MIR.BasicBlockId → Miri.MIR.DefId → Option CallSummary))
    : Projection :=
  let base := {e with distinguishOrigins := false}
  let p := base.project crate index
  let others :=
    more.map
      fun call =>
        ({base with info := {base.info with call}}.project crate index).metadata.routes
  let cases : Flow.Cases :=
    fun b => do
      let rows ← (p.metadata.routes :: others).mapM (· b)
      let rows := if e.distinguishOrigins then rows.flatMap Flow.choices else rows
      return rows.eraseDups
  let width := 3 * ((crate[index]?).map (·.calls.body.basicBlocks.size)).getD 0
  let count := width * 3 ^ e.flags.length
  ⟨p.metadata.branch count cases,Flow.branchRows cases count p.rows⟩

/-- Projection rows belong to exactly one function. Graph traversals
    normally pass that very value back on every edge. Lean can skip
    a structural comparison when both operands share storage. -/
@[inline] def Projection.sameEntry (a b : Rattle.Language.Function) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b (fun _ => inferInstance)

def Projection.bind (p : Projection) (target : Option Rattle.Language.Function) :=
  {
    p.metadata with
      accesses :=
        fun f b => do
          let linked ← target
          letI := Projection.sameEntry linked f
          guard (linked = f)
          p.rows b
  }

def BorrowEvidence.source (e : BorrowEvidence) (crate : MIR.Crate) (index : Nat)
    (target : Option Rattle.Language.Function := linkedFunction crate index) :=
  (e.project crate index).bind target

end Rust.Translation
