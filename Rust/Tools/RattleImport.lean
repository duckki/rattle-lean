-- Local: Reflect the emitted Rattle image and the explicit contracts of a projected caller.
module

public import Rust.Tools.Import
public import Rust.Proofs.Coverage.FamilyRows
public import Rust.Proofs.Coverage.Providers
public meta import Rust.Proofs.Coverage.Providers
public import Rust.Proofs.Coverage.Replay
public meta import Rust.Proofs.Coverage.Replay
public import Rust.Proofs.Coverage.SourceRows
public meta import Rust.Proofs.Coverage.SourceRows
public import Rust.Proofs.Coverage.GraphReplay
public meta import Rust.Proofs.Coverage.GraphReplay
public import Rust.Translation.Projection.Obligations
public meta import Rust.Tools.Import
public meta import Rust.Translation.Projection.Obligations
public meta import Lean.Elab.Term
public meta import Lean.Elab.Command
meta import Lean.Elab.Deriving.ToExpr

namespace Rust.Tools.Import
open Lean Rust.Translation Rust.Translation.Import

@[expose] public section

/-- Data supplied by the Rattle importer. The entry is always taken from
    the reflected image. Loan ends and judgment certificates are absent. -/
structure CallerImage where
  image : Rattle.MIR
  crate : Rust.MIR.Crate
  binders : Array (Array BinderKey)
  imports : List Rust.Translation.Import.Declaration
  constants : List Constant
  tables : List Rust.TypedBody.Emit.TableUse
  drops : List DropImport
  representations : List (Nat × Nat)
  threads : List (Rust.TypedBody.Emit.ThreadUse × Rattle.Language.Ty)
  releases : List (Rust.TypedBody.Emit.ReleaseUse × Rattle.Language.Ty)
  emptyReferents : List (Nat × Nat × Rattle.Language.Ty)

meta def CallerImage.ofCaller (c : Caller) : CallerImage :=
  ⟨c.image,c.root.crate,c.root.binders,c.imports,c.constants,c.tables,c.drops,
    c.representations,c.threads,c.releases,c.emptyReferents⟩

def entry (image : Rattle.MIR) : Option Rattle.Language.Function := do
  let f ← image.functions[0]?
  guard (f.id = 0)
  return f.item

/-- Only the source projection and its loan evidence feed the caller.
    The emitted program is supplied separately. -/
def originalSource (item : OpenItem) : Option (Rust.MIR.Function × BorrowInfo) :=
  (item.callerEvidence {symbolic := true}).toOption.map fun t => (t.1,t.2.2)

abbrev Routes := Option (Rust.MIR.Function × Families)

def routeEvidence (doc : OpenDocument) (item : OpenItem)
    (source : Option (Rust.MIR.Function × BorrowInfo)) : Routes := do
  let (raw,ev) ← source
  let info := doc.scopedInput item raw ev
  routeInput raw info.indices info.callReborrows

/-- Separate normalization from the site checks. The batched proof has
    to reconstruct this exact input to final-use analysis, including
    reborrow expansion, indices, the family table and any failure. -/
def CallerImage.attachRoutes (d : CallerImage) (doc : OpenDocument) (item : OpenItem)
    (i : Nat) (source : Option (Rust.MIR.Function × BorrowInfo)) (routes : Routes) : Option Caller := do
  let (raw,ev) ← source
  let facts := (doc.scopedInput item raw ev).consumeRoutes routes (some (finalValue item raw))
  let root : LinkedRoot := ⟨d.crate,#[raw],d.binders,#[i],doc.resolveEffects item raw facts routes⟩
  return {
    root,image := d.image,target := ← entry d.image,imports := d.imports,constants := d.constants,
    tables := d.tables,drops := d.drops,representations := d.representations,
    threads := d.threads,releases := d.releases,emptyReferents := d.emptyReferents}

def CallerImage.attachUsing (d : CallerImage) (doc : OpenDocument) (item : OpenItem)
    (i : Nat) (source : Option (Rust.MIR.Function × BorrowInfo)) : Option Caller :=
  d.attachRoutes doc item i source (routeEvidence doc item source)

/-- Rebuild source evidence independently of the reflected Rattle program. -/
def CallerImage.attachItem (d : CallerImage) (doc : OpenDocument) (item : OpenItem)
    (i : Nat) : Option Caller :=
  d.attachUsing doc item i (originalSource item)

def CallerImage.attach (d : CallerImage) (doc : OpenDocument) (i : Nat) : Option Caller := do
  d.attachItem doc (← doc.bodies[i]?) i

/-- Untrusted checkpoints for reconstructing the symbolic projection.
    The types in all tables, the body, and the list of selections are
    checked in order before `Candidate.source_eq` can be applied. -/
structure SourceInput where
  first : Rust.MIR.Function
  selections : List (Nat × Rust.MIR.Function)
  tables : Option (Array Rust.MIR.Ty × Array Rust.MIR.Ty × Array Rust.MIR.Ty) := none

def SourceInput.check (s : SourceInput) (item : OpenItem) : Prop :=
  match s.tables with
  | none => item.callerInput {symbolic := true} = .ok s.first
  | some (initial,projected,bounded) =>
    let args := BorrowArgs.abstractTypes {}
    item.borrowTable args = .ok initial ∧
    item.markFamilies initial = projected ∧
    item.finishTypes args projected = .ok bounded ∧
    item.symbolicInput (item.withBorrowTypes bounded) = s.first

theorem SourceInput.checked {s : SourceInput} {item : OpenItem} (h : s.check item) :
    item.callerInput {symbolic := true} = .ok s.first := by
  unfold check at h
  split at h
  · exact h
  · next initialTypes projected bounded _ =>
      obtain ⟨initial,markers,bounds,body⟩ := h
      have types : item.borrowTypes (BorrowArgs.abstractTypes {}) = .ok bounded := by
        unfold OpenItem.borrowTypes
        rw [initial]
        simp only [bind,Except.bind,markers]
        exact bounds
      unfold OpenItem.callerInput OpenItem.borrowFunction
      simp only [↓reduceIte,types,Except.mapError,bind,Except.bind,pure,Except.pure,body]

/-- Untrusted data to avoid repeating source preparation in each batch.
    The equality below checks the *entire* evidence, including any defaults. -/
structure Prepared where
  raw : Rust.MIR.Function
  loans : List (Nat × Nat)
  indices : SliceIndices
  normalized : Option (Option Miri.MIR.Body × Families)
  stages : Option SourceInput := none

/-- The caller driver starts with empty move evidence. Reuse that
    table only after the kernel compares the entire reconstructed
    source, including the move function after inserting definitions. -/
def Prepared.restore (item : OpenItem) (p : Prepared) : Rust.MIR.Function × BorrowInfo :=
  (p.raw,{callReborrows := p.loans, indices := p.indices, wideTail := item.wideTail})

/-- Keep the source item and the bodies available to direct-call lookup
    next to the emitted program. Certificates are untrusted hints. -/
structure Candidate where
  item : OpenItem
  providers : OpenDocument
  artifact : CallerImage
  strategy : Scan.Replay.Strategy
  callPlan : Option Rust.Coverage.Symbolic.CallPlan
  schedule : Rust.Coverage.LoanPaths.Plan
  copies : Rust.Coverage.LoanPaths.Copies
  /-- Assumptions used by the driver to construct the exported rows. -/
  effects : Array (Nat × Obligation)
  stores : Scan.StoreRequirements
  rows : List (Option (Nat × Obligation)) := []
  omitted : Rust.Coverage.Control.Omissions := []
  preparation : Option Prepared := none
  resultPlan : Option Rust.Coverage.Symbolic.ResultPlan := none

def Candidate.caller (b : Candidate) (i : Nat) : Option Caller :=
  b.artifact.attachItem b.providers b.item i

def Candidate.preparedSource (b : Candidate) : Option (Rust.MIR.Function × BorrowInfo) :=
  b.preparation.map (Prepared.restore b.item)

/-- Each reflected intermediate is untrusted. Check the ordered list
    of indices as well as every transformation and the final evidence.
    This bounds the kernel's working set even for many private types. -/
def Candidate.steps (b : Candidate) (m : Rust.MIR.Function) :
    List (Nat × Rust.MIR.Function) → Prop
  | [] =>
      (b.item.finishEvidence {symbolic := true} m).toOption.map (fun t => (t.1,t.2.2)) =
        b.preparedSource
  | (t,next) :: rest => selectUnion m t = next ∧ b.steps next rest

def Candidate.sourceChecks (b : Candidate) : Prop :=
  match b.preparation.bind Prepared.stages with
  | none => originalSource b.item = b.preparedSource
  | some stages => stages.check b.item ∧
      selectionIndices stages.first = stages.selections.map Prod.fst ∧ b.steps stages.first stages.selections

private theorem Candidate.finish {b : Candidate} {m xs} (ok : b.steps m xs) :
    (b.item.finishEvidence {symbolic := true} ((xs.map Prod.fst).foldl selectUnion m)).toOption.map
        (fun t => (t.1,t.2.2)) = b.preparedSource := by
  induction xs generalizing m with
  | nil => exact ok
  | cons x xs ih =>
    obtain ⟨t,next⟩ := x
    obtain ⟨step,rest⟩ := ok
    simp only [List.map_cons,List.foldl_cons,step]
    exact ih rest

theorem Candidate.source_eq {b : Candidate} (h : b.sourceChecks) :
    originalSource b.item = b.preparedSource := by
  unfold sourceChecks at h
  split at h
  · exact h
  · obtain ⟨ini,indices,progress⟩ := h
    unfold originalSource OpenItem.callerEvidence
    rw [SourceInput.checked ini]
    simp only [bind,Except.bind,↓reduceIte,closedSelections,indices]
    exact finish progress

def Candidate.normalized (b : Candidate) : Routes := do
  let p ← b.preparation
  let (body,families) ← p.normalized
  return (match body with | some m => {p.raw with body := m} | none => p.raw, families)

def Candidate.reconstruct (b : Candidate) : Routes :=
  routeEvidence b.providers b.item b.preparedSource

/-- Check the access transformation once. When the normalization
    failed, compare the entire failed result as in the direct replay. -/
def Candidate.accessResult (b : Candidate) : Routes :=
  match b.normalized with
  | none => b.reconstruct
  | some (_,fs) => do
    let (raw,ev) ← b.preparedSource
    let info := b.providers.scopedInput b.item raw ev
    return (← checkedAccessBody raw info.indices info.callReborrows,fs)

def Candidate.familyTasks (b : Candidate) : List Bool :=
  match b.normalized, b.preparedSource with
  | none,_ => []
  | some (body,fs),some (raw,ev) =>
    let info := b.providers.scopedInput b.item raw ev
    Rust.Coverage.FamilyRows.tasks body info.indices fs
  | _,_ => [false]

def Candidate.familyCount (b : Candidate) : Nat :=
  match b.normalized with
  | none => 0
  | some (body,_) => body.body.locals.size + 1

theorem Candidate.reconstruct_eq {b : Candidate}
    (access : b.accessResult = b.normalized)
    (checks : b.familyTasks.all id = true) : b.reconstruct = b.normalized := by
  unfold accessResult at access
  unfold familyTasks at checks
  cases h : b.normalized with
  | none => simpa only [h] using access
  | some row =>
    obtain ⟨body,fs⟩ := row
    unfold reconstruct routeEvidence
    cases e : b.preparedSource with
    | none => simp [h,e] at checks
    | some source =>
      obtain ⟨raw,ev⟩ := source
      let info := b.providers.scopedInput b.item raw ev
      have normal : checkedAccessBody raw info.indices info.callReborrows = some body := by
        simp only [e,h,bind,Option.bind,pure] at access
        cases eq : checkedAccessBody raw info.indices info.callReborrows with
        | none => rw [eq] at access; contradiction
        | some r =>
          rw [eq] at access
          cases access
          rfl
      simp only [e,h] at checks
      exact Rust.Coverage.FamilyRows.sound normal checks

def Candidate.preparedCaller (b : Candidate) (i : Nat) : Option Caller :=
  b.artifact.attachRoutes b.providers b.item i b.preparedSource b.normalized

theorem Candidate.prepared_eq {b : Candidate} (ok : originalSource b.item = b.preparedSource)
    (routes : b.reconstruct = b.normalized)
    (i : Nat) : b.preparedCaller i = b.caller i := by
  unfold preparedCaller caller CallerImage.attachItem CallerImage.attachUsing
  rw [ok,← routes]
  rfl

def Candidate.onCaller (b : Candidate) (site : Option Caller) (lenders cached : Bool) :
    Option (ConditionalCaller × OpenItem × Rust.MIR.Function) := do
  let c ← site
  let mir ← c.root.crate[0]?
  let selected := if cached then c.withObligations b.effects
    else if lenders then c.withLenders else c.conditional
  return (selected,b.item,mir)

/-- The input to caller replay. The direct proof uses the selected
    resolver. Each batch can reuse its reflected result after comparison. -/
def Candidate.siteInput (b : Candidate) (i : Nat) (lenders cached : Bool) :
    Option (ConditionalCaller × OpenItem × Rust.MIR.Function) :=
  b.onCaller (b.caller i) lenders cached

/-- Check the whole ordered table, including the absence of extra sites.
    A missing projection cannot justify installing a table on the caller. -/
def Candidate.checkEffects (b : Candidate) (i : Nat) (lenders : Bool) : Bool :=
  (b.caller i).any fun c =>
    c.root.projected[0]?.isSome &&
    decide ((if lenders then c.withLenders else c.conditional).effects = b.effects)

abbrev EffectRows := List (Option (Nat × Obligation))

/-- Keep the two spines aligned. Dropping a prefix of the test list
    avoids reducing those effect values in the next kernel batch. -/
def compareEffects : EffectRows → EffectRows → List Bool
  | [],[] => []
  | x :: xs,y :: ys => decide (x = y) :: compareEffects xs ys
  | _,_ => [false]

theorem compareEffects_sound {actual supplied : EffectRows}
    (ok : (compareEffects actual supplied).all id = true) : actual = supplied := by
  induction actual generalizing supplied with
  | nil => cases supplied <;> simp_all [compareEffects]
  | cons x xs ih =>
    cases supplied with
    | nil => contradiction
    | cons y ys =>
      simp only [compareEffects,List.all_cons,id_eq,Bool.and_eq_true,decide_eq_true_eq] at ok
      rw [ok.1,ih ok.2]

def callerRoutes (site : Option Caller) : Routes := do
  let c ← site
  let f ← c.root.projected[0]?
  routeInput f c.root.info.indices c.root.info.callReborrows

/-- The projection and effect resolver use the same family table when
    they start with the same function, slice plan and reborrow sites.
    Compare those inputs before sharing the batched proof. -/
abbrev RouteRequest := Option (Rust.MIR.Function × SliceIndices × List (Nat × Nat))

def Candidate.request (b : Candidate) : RouteRequest :=
  b.preparedSource.map fun (raw,ev) =>
    let info := b.providers.scopedInput b.item raw ev
    (raw,info.indices,info.callReborrows)

def routeRequest (root : LinkedRoot) : RouteRequest :=
  root.projected[0]?.map fun raw => (raw,root.info.indices,root.info.callReborrows)

def runRequest (req : RouteRequest) : Routes :=
  req.bind fun (raw,indices,calls) => routeInput raw indices calls

theorem Candidate.request_eq (b : Candidate) : runRequest b.request = b.reconstruct := by
  unfold runRequest request reconstruct routeEvidence
  cases b.preparedSource <;> rfl

def callerRequest (site : Option Caller) := site.bind fun c => routeRequest c.root

theorem Candidate.callerRoutes_eq {b : Candidate} {site}
    (normalized : b.reconstruct = b.normalized)
    (same : callerRequest site = b.request) : callerRoutes site = b.normalized := by
  rw [← normalized,← request_eq,← same]
  cases site with
  | none => rfl
  | some c =>
    change (c.root.projected[0]?.bind _) = runRequest (routeRequest c.root)
    unfold routeRequest
    cases c.root.projected[0]? <;> rfl

/-- The event computation has a separate check on the result slot.
    Compare it directly, regardless of the outcome of family analysis. -/
def eventRequest (root : LinkedRoot) :=
  (root.projected[0]?.bind fun m => eventInput m root.info,routeRequest root)

theorem Candidate.rowInputs_eq {b : Candidate} {root}
    (normalized : b.reconstruct = b.normalized)
    (same : eventRequest root = (b.normalized.map Prod.fst,b.request)) :
    Rust.Coverage.SourceRows.inputs root = (b.normalized.map Prod.fst,b.normalized) := by
  apply Prod.ext
  · have events := congrArg Prod.fst same
    exact events
  · have eq : routeRequest root = b.request := congrArg Prod.snd same
    change (root.projected[0]?.bind _) = b.normalized
    rw [← normalized,← request_eq,← eq]
    unfold routeRequest
    cases root.projected[0]? <;> rfl

/-- Check the resolver, including rows that contributed no effect.
    Independently check that compacting the proposed rows yields the
    exact ordered table used by the caller. -/
def Candidate.effectTasksFrom (b : Candidate) (site : Option Caller) (lenders : Bool)
    (routes : Routes) : List Bool :=
  match site with
  | none => [false]
  | some c =>
    match c.root.projected[0]? with
    | none => [false]
    | some f => decide ((b.rows.filterMap id).toArray = b.effects) ::
        compareEffects (obligationRowsFrom f c.root.info lenders routes) b.rows

def Candidate.effectTasks (b : Candidate) (site : Option Caller) (lenders : Bool) : List Bool :=
  b.effectTasksFrom site lenders (callerRoutes site)

def Candidate.effectChecks (b : Candidate) (i : Nat) (lenders : Bool) : List Bool :=
  b.effectTasks (b.caller i) lenders

theorem Candidate.checkEffects_of_rows {b : Candidate} {i : Nat} {lenders : Bool}
    (ok : (b.effectChecks i lenders).all id = true) : b.checkEffects i lenders = true := by
  unfold effectChecks effectTasks effectTasksFrom at ok
  split at ok
  · contradiction
  rename_i c caller
  split at ok
  · contradiction
  rename_i f proj
  simp only [List.all_cons,id_eq,Bool.and_eq_true,decide_eq_true_eq] at ok
  have agree : obligationRows f c.root.info lenders = b.rows := by
    have h := compareEffects_sound ok.2
    simp only [callerRoutes,caller,proj,Option.bind_eq_bind,Option.bind_some] at h
    exact h
  simp only [checkEffects,caller,Option.any_some,proj,Option.isSome_some,Bool.true_and,
    decide_eq_true_eq,Caller.withLenders,Caller.conditional,Caller.resolveSites]
  cases lenders <;> simp [agree,Caller.withObligations,ok.1]

/-- Cache the resolver result once across all replay batches. The
    equality restores the original caller, including its effect lookup. -/
theorem Candidate.siteInput_eq {b : Candidate} {i : Nat} {lenders : Bool}
    (ok : b.checkEffects i lenders) :
    b.siteInput i lenders true = b.siteInput i lenders false := by
  simp only [checkEffects,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨c,h,someRoot,same⟩ := ok
  obtain ⟨f,atF⟩ := Option.isSome_iff_exists.mp someRoot
  have eq : c.withObligations b.effects = (if lenders then c.withLenders else c.conditional) := by
    rw [← same]
    cases lenders <;> simp [Caller.conditional,Caller.withLenders,Caller.resolveSites,atF] <;> rfl
  simp only [siteInput,onCaller,h,Option.bind_eq_bind,Option.bind_some,Bool.false_eq_true,↓reduceIte,eq]

end

meta section
deriving instance ToExpr for Rattle.Integers.ℤ
deriving instance ToExpr for Rattle.Ieee.Rounding
deriving instance ToExpr for Rattle.Language.CompilationConfig
deriving instance ToExpr for Rattle.Language.IntTy
deriving instance ToExpr for Rattle.Language.Ty
deriving instance ToExpr for Rattle.Language.Term
deriving instance ToExpr for Rattle.Language.Generics
deriving instance ToExpr for Rattle.Language.Operand
deriving instance ToExpr for Rattle.Language.Place
deriving instance ToExpr for Rattle.Language.GenericArg
deriving instance ToExpr for Rattle.Language.FunctionRef
deriving instance ToExpr for Rattle.Language.Mode
deriving instance ToExpr for Rattle.Language.UnaryOp
deriving instance ToExpr for Rattle.Language.BinaryOp
deriving instance ToExpr for Rattle.Language.WideOp
deriving instance ToExpr for Rattle.Language.BulkOp
deriving instance ToExpr for Rattle.Language.Ordering
deriving instance ToExpr for Rattle.Language.Intrinsic
deriving instance ToExpr for Rattle.Language.Rvalue
deriving instance ToExpr for Rattle.Language.Mask
deriving instance ToExpr for Rattle.Language.VectorOp
deriving instance ToExpr for Rattle.Language.AbortKind
deriving instance ToExpr for Rattle.Language.Statement, Rattle.Language.Body, Rattle.Language.Arms
deriving instance ToExpr for Rattle.Language.Function
deriving instance ToExpr for Rattle.Language.Repr
deriving instance ToExpr for Rattle.Language.TypeDefinition
deriving instance ToExpr for Rattle.Language.ImplConstant
deriving instance ToExpr for Rattle.Language.Impl
deriving instance ToExpr for Rattle.Language.ThreadLocal
deriving instance ToExpr for Rattle.Language.Constant
deriving instance ToExpr for Rattle.Language.Static
deriving instance ToExpr for Rattle.Codec.Declaration
deriving instance ToExpr for Rattle.Named
deriving instance ToExpr for Rattle.MIR
deriving instance ToExpr for Rust.Translation.Import.Declaration
deriving instance ToExpr for Rust.Translation.Import.Constant
deriving instance ToExpr for Rust.TypedBody.Emit.TableUse
deriving instance ToExpr for DropImport
deriving instance ToExpr for Rust.TypedBody.Emit.ThreadUse
deriving instance ToExpr for Rust.TypedBody.Emit.ReleaseUse
deriving instance ToExpr for BinderKey
deriving instance ToExpr for CallerImage

deriving instance ToExpr for Rattle.Typing.Side
deriving instance ToExpr for Rust.Borrow.Access
deriving instance ToExpr for Rust.Borrow.Places.Use
deriving instance ToExpr for Rust.Borrow.Places.Loan
deriving instance ToExpr for Rust.Borrow.Flow.Input
deriving instance ToExpr for Rust.Borrow.Flow.Reborrows
deriving instance ToExpr for Rust.Borrow.Flow.Requirement
deriving instance ToExpr for Rust.Borrow.Flow.Duration
deriving instance ToExpr for Rust.Borrow.Flow.Route
deriving instance ToExpr for Rust.Borrow.Flow.Step
deriving instance ToExpr for Rust.Borrow.Flow.Root
deriving instance ToExpr for Rust.Borrow.Flow.Origin
deriving instance ToExpr for Rust.Borrow.Flow.Active
deriving instance ToExpr for Rust.Coverage.FlowCheck.Replay.SlotTable
deriving instance ToExpr for Rust.Coverage.FlowCheck.Replay.Snapshot
deriving instance ToExpr for Rust.Coverage.FlowCheck.Names.Buckets
deriving instance ToExpr for Rust.Coverage.FlowCheck.Future
deriving instance ToExpr for Rust.Coverage.FlowCheck.Replay.Guide
deriving instance ToExpr for Rust.Storage.Linear.Alias
deriving instance ToExpr for Rattle.Language.Concrete
deriving instance ToExpr for Rattle.Language.Callee
deriving instance ToExpr for Rattle.Language.Provenance
deriving instance ToExpr for Rattle.Language.Pointer
deriving instance ToExpr for Rattle.Language.Byte
deriving instance ToExpr for Rattle.Language.Value
deriving instance ToExpr for Rust.References.ElementIndexing
deriving instance ToExpr for Rust.References.ElementPosition
deriving instance ToExpr for Rust.References.RegionView
deriving instance ToExpr for Rust.Storage.Linear.Distance
deriving instance ToExpr for Rust.References.ValueFact
deriving instance ToExpr for Rust.References.CellView
deriving instance ToExpr for Rust.References.ReadCell
deriving instance ToExpr for Rust.Storage.Linear.Link
deriving instance ToExpr for Rust.Coverage.Control.RowClaim
deriving instance ToExpr for Rust.Coverage.Control.Proposal
deriving instance ToExpr for Scan.RegionSelection
deriving instance ToExpr for Scan.Replay.Rows
deriving instance ToExpr for Scan.Replay.Strategy
deriving instance ToExpr for Obligation
deriving instance ToExpr for Rust.Borrow.Flow.Enclosure
deriving instance ToExpr for Scan.StoreRequirements
deriving instance ToExpr for Rust.Coverage.Symbolic.CallPlan
deriving instance ToExpr for SliceIndices
deriving instance ToExpr for SourceInput
deriving instance ToExpr for Prepared
deriving instance ToExpr for Candidate
deriving instance ToExpr for Rust.Coverage.SourceRows.Row

/-- Read, lower and analyze a caller once. The kernel still reconstructs
    all source events, transfer contracts, loan ends and typing premises
    from the reflected data. Mode 0 uses the ordinary borrow checker,
    mode 1 requests a loan tree, mode 2 a cyclic graph, and mode 3 a
    graph with separate rows for distinct incoming loan sets. Adding
    four asks for the checked silent-drop projection. Adding eight
    requests explicit input-to-storage lifetime bounds. Adding sixteen
    requests lender contracts for conditional results. Adding 32
    requests a proposal for unreachable dispatcher edges. Adding 64
    requests the stable address contracts. Adding 128 requires the
    eligible bindings through the result's lifetime. Backing levels
    one through three add constants, whole results and result fields.
    Four and five add exclusive publication to levels two and three.
    Six selects just indexed regions. Adding sixteen to a backing
    level combines that level with indexed regions. Adding 32 requests
    nullary constructors, 64 requests normal-return conditions, and
    128 requests the case split on returned storage. 256 selects
    protected constructor facts from immutable constants, 512 selects
    pointer reads, 1024 selects scalar observations and 2048 selects
    direct argument returns. -/
private def prepareCandidate (path : TSyntax `str) (index : Nat) (split : Bool)
    (backing mode : Nat) (flags : List Nat) (batch := false) : Lean.Elab.Term.TermElabM (Candidate × Projection × Projection) := do
  let doc ← readDoc parseOpen path
  let .ok opened := doc.caller index | throwError "missing caller"
  let confined := mode >= 256
  let mode := mode % 256
  let throughResult := mode >= 128
  let mode := mode % 128
  let anchored := mode >= 64
  let mode := mode % 64
  let narrow := mode >= 32
  let mode := mode % 32
  let (conditioned,rows) := match opened.root.projected[0]? with
    | none => (opened.conditional,[])
    | some f =>
      let rows := obligationRows f opened.root.info (mode >= 16)
      (opened.withObligations (rows.filterMap id).toArray,rows)
  let c := if anchored then Scan.withAddresses conditioned.caller else conditioned.caller
  let c := if throughResult then Scan.withResultAddresses c else c
  let c := if mode % 8 >= 4 then Scan.withDiscards c else c
  let storesRequested := mode % 16 >= 8
  let mode := mode % 4
  let some item := doc.bodies[index]? | throwError "missing source"
  let c := if backing >= 2048 then Scan.withResultAliases doc item c else c
  let backing := backing % 2048
  let c := if backing >= 1024 then Scan.withScalarResults c else c
  let backing := backing % 1024
  let resultReads := backing >= 512
  let backing := backing % 512
  let constantCases := backing >= 256
  let backing := backing % 256
  let resultCases := backing >= 128
  let backing := backing % 128
  let c := if backing >= 64 then Scan.withNormalGuards c else c
  let backing := backing % 64
  let c := if backing >= 32 then Scan.withConstructors doc item c else c
  let backing := backing % 32
  let some m := c.root.crate[0]? | throwError "missing body"
  let p := Rust.Coverage.linkedModes c.root item m
  let omitted := if narrow then
      let raw := Scan.ResultBounds.project c.root p (fun _ => False)
      Scan.branchOmissions (Scan.branchContracts item c) m (raw.bind (some c.target))
    else []
  let stores ← if storesRequested then do
      let some (needed,_) := Scan.proposeStores c p m.body.basicBlocks.size (mode >= 2) (mode == 3) flags omitted
        | throwError "no matching input-to-storage bounds"
      pure needed
    else pure {}
  let c := if storesRequested then Scan.withStoreBounds c stores.bounds stores.lasting else c
  let (proposal,copies) ← if mode == 3 then do
      let some result := Scan.proposeCopies c.root p c.target flags omitted | throwError "no loan partition"
      pure result
    else pure ([],[])
  let (c,stores) ← if confined then do
      let raw := (Scan.baseProjection split c.root p (fun _ => False) omitted).bind (some c.target)
      let scope := Scan.proposeEnclosure raw proposal
      if scope.guards.isEmpty || scope.holders.isEmpty then throwError "missing private storage contract"
      pure (Scan.withEnclosure c scope,{stores with enclosure := scope})
    else pure (c,stores)
  let base := Scan.baseProjection split c.root p (fun _ => False) omitted
  let source := Scan.refineRows c.root flags copies base
  let s := source.bind (some c.target)
  let regions := backing == 6 || 16 ≤ backing
  let backing := if backing == 6 then 0 else backing % 16
  let backed := backing > 0
  let returned := backing > 1
  let caller := if returned then
    Scan.resultProfile c (backing % 2 == 1) (backing >= 4) (backing >= 8) else c
  let caller := if resultCases then Scan.withResultCases caller else caller
  let caller := if constantCases then Scan.withConstantCases item caller else caller
  let caller := if resultReads then Scan.withResultReads caller else caller
  let hints := Scan.flagHints c.root flags
  let callPlan := if batch && m.parameters > 0 then
      Rust.Coverage.Symbolic.proposeCalls c.image s c.target (Scan.callerTypes c)
        m.body.basicBlocks.size (Scan.callerMethods c) hints
    else none
  let resultPlan := if batch && m.parameters > 0 && backed && callPlan.isNone then
      Rust.Coverage.Symbolic.proposeResults c.image s c.target (Scan.callerTypes c)
        m.body.basicBlocks.size (Scan.callerMethods c) hints (Scan.callerActuals c)
        (Scan.publishedRules caller returned)
    else none
  let strategy := if m.parameters > 0 then Scan.Replay.Strategy.closed
    else Scan.Replay.choose backed returned caller m s hints regions
  let strategy := match batch,strategy with
    | true,.control plan =>
      let candidate := plan.enrich backed returned caller m s hints
      Scan.Replay.Strategy.control (candidate.getD plan)
    | _,other => other
  let plan ← if mode == 0 then pure [] else if mode == 3 then pure proposal else do
    let fuel := (if split then 6 else 3) * (m.body.basicBlocks.size + 1)
    let graph := mode == 2
    let search := if graph then Rust.Coverage.FlowCheck.solutions else Rust.Coverage.LoanPaths.solutions
    let some plan := search s c.target fuel fun plan =>
        ((Scan.pathBounds split c.root p c.target m.body.basicBlocks.size (fun _ => False)
          flags (some plan) graph (omitted := omitted)).map fun _ => plan) | throwError "no matching loan schedule"
    pure plan
  let prep ← if batch then do
      let .ok (raw,_,ev) := item.callerEvidence {symbolic := true} | throwError "missing source evidence"
      let base := (doc.providers item).scopedInput item raw ev
      let normalized := (routeInput raw base.indices base.callReborrows).map fun (f,fs) =>
        (if raw.body == f.body then none else some f.body,fs)
      let stages := (do
        let first ← (item.callerInput {symbolic := true}).toOption
        let indices := selectionIndices first
        let tables := if item.types.any (·.hidden?.isSome) then do
            let args := BorrowArgs.abstractTypes {}
            let initial ← (item.borrowTable args).toOption
            let projected := item.markFamilies initial
            let bounded ← (item.finishTypes args projected).toOption
            some (initial,projected,bounded)
          else none
        guard (!indices.isEmpty || tables.isSome)
        let mut m := first
        let mut steps := []
        for k in indices do
          m := selectUnion m k
          steps := (k,m) :: steps
        return ⟨first,steps.reverse,tables⟩ : Option SourceInput)
      pure (some (Prepared.mk raw ev.callReborrows ev.indices normalized stages))
    else pure none
  return (⟨item,doc.providers item,.ofCaller c,strategy,callPlan,plan,copies,conditioned.effects,stores,
    if batch then rows else [],omitted,prep,resultPlan⟩,source,base)

-- Ask the kernel to compare closed source data, including function fields.
-- As in `decide +kernel`, the auxiliary lemma is checked synchronously.
open Lean Meta Elab Tactic in
elab "rattle_refl" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if target.hasFVar || target.hasMVar then throwError "expected a closed target"
  let some (_,_,rhs) := (← whnf target).eq? | throwError "expected equality"
  let value ← mkEqRefl rhs
  let proof ← withOptions (Elab.async.set · false) do
    mkAuxLemma [] target value
  closeMainGoalUsing `rattle_refl fun _ _ => pure (mkConst proof)

elab "rattle_candidate% " path:str index:num split:num backing:num mode:num "[" flags:num,* "]" :
    term => do
  return toExpr (← prepareCandidate path index.getNat (split.getNat != 0) backing.getNat
    mode.getNat (flags.getElems.toList.map (·.getNat))).1

private def exportRow (p : Projection) (i : Nat) : Except String Rust.Coverage.SourceRows.Row := do
  let some (events,next) := p.rows i | throw s!"missing accesses in row {i}"
  let some routes := p.metadata.routes i | throw s!"missing routes in row {i}"
  return ⟨p.metadata.arm i,p.metadata.returnsAt i,events,next,routes⟩

/-- Export every reachable row in the candidate graph. A proposed
    omission is checked by the dispatcher against the Rattle program. -/
private partial def exportRows (p : Projection) (pending : List Nat)
    (rows : Rust.Coverage.SourceRows.Table := []) : Except String Rust.Coverage.SourceRows.Table := do
  let i :: todo := pending | return rows.reverse
  if (rows.lookup i).isSome then return ← exportRows p todo rows
  let r ← exportRow p i
  exportRows p (r.next ++ todo) ((i,r) :: rows)

elab "rattle_rows% " path:str index:num split:num backing:num mode:num "[" flags:num,* "]" :
    term => do
  let split := split.getNat != 0
  let flags := flags.getElems.toList.map (·.getNat)
  let (b,p,_) ← prepareCandidate path index.getNat split backing.getNat mode.getNat flags
  match exportRows p [0] with
  | .ok rows => return toExpr (b,rows)
  | .error msg => throwError "{msg}"

private inductive GuidedRows where
  | none
  | full
  | base

/-- For large control-flow graphs the driver can also suggest where to close
    each path. Only the graph replay proof can certify these suggestions. -/
private def guidedCandidate (path : TSyntax `str) (index : Nat) (split : Bool)
    (backing mode : Nat) (flags : List Nat) (supplyRows : GuidedRows) : Lean.Elab.Term.TermElabM Expr := do
  let (b,p,base) ← prepareCandidate path index split backing mode flags true
  let some fn := b.artifact.image.functions[0]? | throwError "missing Rattle entry"
  match exportRows p [0] with
  | .ok rows =>
    let s := (Rust.Coverage.SourceRows.cache p rows).bind (some fn.item)
    -- Path search can leave the default schedule implicit. A batch must
    -- be able to reconstruct its input without decoding earlier rows.
    let mut plan := b.schedule
    for (i,_) in rows do
      if (plan.lookup i).isSome then continue
      let some row := Rust.Coverage.LoanPaths.row s fn.item i
        | throwError "no loan steps in row {i}"
      plan := (i,row.steps) :: plan
    let b := {b with schedule := plan}
    let guide := Rust.Coverage.FlowCheck.Replay.propose s fn.item
      plan (Rust.Coverage.FlowCheck.visits (rows.length + 1)) (compact := mode % 4 == 3)
    match supplyRows with
    | .none => return toExpr (b,guide)
    | .full => return toExpr (b,rows,guide)
    | .base =>
      -- Reconstruct every reachable copy from the original row. Its
      -- unrefined successors are checked before the split is replayed.
      let mut originals : Rust.Coverage.SourceRows.Table := []
      for i in (rows.map (·.2.arm)).eraseDups do
        match exportRow base i with
        | .error msg => throwError "{msg}"
        | .ok r => originals := (i,r) :: originals
      return toExpr (b,originals.reverse,guide)
  | .error msg => throwError "{msg}"

/-- The guide is a proposal. No source rows are included in this term.
    Graph replay compares every step with the caller projection. -/
elab "rattle_guided% " path:str index:num split:num backing:num mode:num "[" flags:num,* "]" :
    term => do
  guidedCandidate path index.getNat (split.getNat != 0) backing.getNat mode.getNat
    (flags.getElems.toList.map (·.getNat)) .none

elab "rattle_guided_rows% " path:str index:num split:num backing:num mode:num "[" flags:num,* "]" :
    term => do
  guidedCandidate path index.getNat (split.getNat != 0) backing.getNat mode.getNat
    (flags.getElems.toList.map (·.getNat)) .full

/-- A cache for direct kernel replay. The caller checks these original
    rows and uses the proven equality under both refinement functions. -/
elab "rattle_guided_base% " path:str index:num split:num backing:num mode:num "[" flags:num,* "]" :
    term => do
  guidedCandidate path index.getNat (split.getNat != 0) backing.getNat mode.getNat
    (flags.getElems.toList.map (·.getNat)) .base

elab "rattle_strategy% " path:str index:num split:num backing:num "[" flags:num,* "]" : term => do
  let (b,_) ← prepareCandidate path index.getNat (split.getNat != 0) backing.getNat 0
    (flags.getElems.toList.map (·.getNat))
  return toExpr b.strategy

elab "rattle_schedule% " path:str index:num split:num graph:num "[" flags:num,* "]" : term => do
  let (b,_) ← prepareCandidate path index.getNat (split.getNat != 0) 0 (if graph.getNat == 0 then 1 else 2)
    (flags.getElems.toList.map (·.getNat))
  return toExpr b.schedule

/-- Import the Rattle syntax and declarations generated by the Rust test
    driver. A theorem about these data does not certify the driver itself. -/
elab "rattle_caller% " path:str index:num : term => do
  let doc ← readDoc parseOpen path
  match doc.caller index.getNat with
  | .ok c => return toExpr (CallerImage.ofCaller c)
  | .error msg => throwError "invalid Rattle caller {path}: {msg}"

elab "rattle_linked% " path:str index:num : term => do
  let doc ← readDoc parseOpen path
  match (doc.linkRoot index.getNat {symbolic := true}).bind (fun r => Rust.translate r.crate) with
  | .ok m => return toExpr m
  | .error msg => throwError "invalid linked image {path}: {msg}"

open Lean.Elab Lean.Elab.Command in
/-- Elaborate independent kernel proofs for consecutive batches of
    Boolean obligations. The count is only a scheduling hint. Every
    batch proves its prefix and the final proof checks exhaustion. -/
elab "rattle_batches " cert:ident " := " pending:ident " [" width:num ", " count:term "]" : command => do
  if width.getNat == 0 then throwErrorAt width "expected a positive batch size"
  let total ← liftTermElabM do
    let e ← Term.elabTermEnsuringType count (mkConst ``Nat)
    let e ← instantiateMVars e
    let .lit (.natVal n) ← Meta.whnf e | throwErrorAt count "expected a concrete row count"
    pure n
  let mut pieces := #[]
  let mut offset := 0
  for i in [:((total + width.getNat - 1) / width.getNat)] do
    let part := mkIdent (cert.getId.appendAfter s!"Part{i}")
    let start := Syntax.mkNumLit (toString offset)
    elabCommand (← `(theorem $part : ((($pending).drop $start).take $width).all id = true :=
      by decide +kernel))
    pieces := pieces.push (start,part)
    offset := offset + width.getNat
  let stop := Syntax.mkNumLit (toString offset)
  let finished := mkIdent (cert.getId.appendAfter "End")
  elabCommand (← `(theorem $finished : (($pending).drop $stop).isEmpty = true :=
    by decide +kernel))
  let mut proof ← `(Scan.Replay.done $finished)
  for (start,part) in pieces.reverse do
    proof ← `(Scan.Replay.batchAt (xs := $pending) $start $width $part $proof)
  elabCommand (← `(theorem $cert : ($pending).all id = true := $proof))

end
end Rust.Tools.Import
