-- Local: Independently check proposed derivations on the emitted Rattle caller.
module

public import Rust.Proofs.Coverage.RegionInputs

@[expose] public section
namespace Scan.Replay
open Rust Rust.Coverage Rust.Translation Rust.Translation.Import Rust.Borrow.Flow
open Rattle.Language Rattle.Sep.Statements Rust.References

/-- The driver may propose an entry layout, an invariant for each
    dispatch row and local numeric bounds. All of these proposals
    must hold initially and be preserved by each incoming edge. -/
structure Rows where
  table : Control.Table
  links : Control.Links
  /-- No component layout, a direct layout, or a nested layout. -/
  components : Option Bool := none
  bounds : Option (List (Nat × Control.Links)) := none
  trackOrigins : Bool := false
  proposal : Option Control.Proposal := none
  selection : Option RegionSelection := none

def Rows.hints (p : Rows) (base : Control.Hints) : Control.Hints :=
  let h := {base with table := some p.table, links := p.links, trackOrigins := p.trackOrigins}
  match p.bounds with
  | none => h
  | some links => {h with trackBounds := true,localLinks := fun j => (links.lookup j).getD []}

def contracts {D : Declarations} (regions backed returned : Bool) (F : Frame D)
    (c : Caller) (m : Rust.MIR.Function) (pick : Option RegionSelection := none) : RegisterTypes :=
  if regions then (callerRegions c pick).contracts F c m returned
  else callerContracts F m c backed returned

def layout {D : Declarations} (regions nested : Bool) (F : Frame D)
    (s : Source) (c : Caller) (m : Rust.MIR.Function) (cells : RegisterTypes) :=
  if regions then ParameterFields.infer F s c.target (regions := cells.regions)
  else ParameterFields.infer F s c.target (parameterLimits m) nested

/-- Identify the actual protected component, independently of the
    synthetic key that the dispatcher uses for the slot. -/
abbrev ExcludedField := Rust.Borrow.Flow.Slot × Nat × Rust.Storage.Linear.Trail × List Bool

def restrictions (a : ParameterFields.Layout) (excluded : Rust.Storage.FieldExclusions) :
    List ExcludedField :=
  a.variants.flatMap fun g => g.payloads.flatMap fun x =>
    excluded.filterMap fun ((key,trail),vs) => do
      guard (key = x.key)
      return (a.slot g.holder,x.offset,trail,vs.filterMap Rattle.Denotation.as_bool)

/-- Entry and edge validation use the same interfaces when proposing
    row invariants and when checking the serialized data. -/
def Rows.prepare {D : Declarations} (p : Rows) (F : Frame D) (backed returned : Bool)
    (c : Caller) (m : Rust.MIR.Function) (s : Source) (base : Control.Hints) :
    Option (Control.Batch (∃ inputs, WellTyped F s c.target inputs)) := do
  let cells := contracts p.bounds.isSome backed returned F c m p.selection
  let sig := importedSignature c F
  let count := m.body.basicBlocks.size
  let hints := p.hints base
  match p.components with
  | none =>
    let plan ← Control.registerBatch F s c.target (signatures cells sig) count hints p.proposal
    return ⟨plan.tests,plan.proposal,plan.omissions,fun h => ⟨_,plan.finish h⟩⟩
  | some nested =>
    let a ← layout p.bounds.isSome nested F s c m cells
    ParameterFields.prepare F s c.target cells sig count hints a p.proposal

def Rows.tests (p : Rows) (backed returned : Bool) (c : Caller) (m : Rust.MIR.Function)
    (s : Source) (hints : Control.Hints) : List Bool :=
  Linked.frameTests c.image c.target fun F =>
    match p.prepare F backed returned c m s hints with
    | none => [false]
    | some plan => plan.tests

theorem Rows.sound {p : Rows} {backed returned c m s hints}
    (ok : (p.tests backed returned c m s hints).all id = true) : Linked.Typed c.image c.target s := by
  apply Linked.checkFrame_sound (Linked.frameTests_sound ok)
  intro F h
  split at h
  · simp at h
  · next plan _ => exact plan.finish h

/-- These are search hints. No branch can introduce a new typing rule,
    new address equality, loan event or permission. -/
inductive Strategy where
  | closed
  | dispatch
  | straight
  | finite
  | components
  | region
  | control (plan : Rows)

/-- Expose exactly the provider requirements used for replay so the
    client can compare them with the independently recorded interface. -/
def Strategy.regionRequirements (choice : Strategy) (c : Caller) : RegionRequests :=
  match choice with
  | .control p => callerRegions c p.selection
  | _ => callerRegions c

/-- Index a guarded reference by the source component, its enclosing
    field offset and the exact path within that field. Its target type
    is computed from the checked Rattle loads. -/
abbrev CapturedField :=
  Rust.Borrow.Flow.Slot × Nat × Rust.Storage.Linear.Trail × Nat × Bool

def captures (a : ParameterFields.Layout) : List CapturedField :=
  a.variants.flatMap fun g => g.payloads.flatMap fun x =>
    a.savedPointers.filterMap fun ((key,trail),off,cap,_) => do
      guard (x.key = key)
      return (a.slot g.holder,x.offset,trail,off,cap)

def inputFields {α : Type} (fields : ParameterFields.Layout → List α) (choice : Strategy) (backed returned : Bool) (c : Caller)
    (m : Rust.MIR.Function) (s : Source) (hints : Control.Hints) :
    Option (List α) := do
  let D := Linked.declarations c.image
  let env ← instantiate D c.target.generics []
  let result ← concrete_type D.target env c.target.result
  let F := Linked.frame c.image c.target env result
  let cells := contracts false backed returned F c m
  match choice with
  | .control p => do
    guard p.bounds.isNone
    return fields (← layout false (← p.components) F s c m cells)
  | .components => do
    let (profile,_) ← ParameterFields.certify F s c.target cells (importedSignature c F)
      m.body.basicBlocks.size hints (parameterLimits m)
    return fields profile.layout
  | _ => return []

def inputCaptures := inputFields captures

/-- The publication key is local to a reconstructed layout. Compare
    the holder, its byte offset and the two exact paths in the
    protected value, together with the offered element access. -/
abbrev InputHeader :=
  Rust.Borrow.Flow.Slot × Nat × Rust.Storage.Linear.Trail × Rust.Storage.Linear.Trail × Ty × Nat × Bool

def headers (a : ParameterFields.Layout) : List InputHeader :=
  a.headers.map fun r =>
    (a.slot r.slot.1,r.slot.2,r.data,r.length,r.target,r.minimum,r.exclusive)

/-- Only component search can introduce an extra header. Check
    even an empty report so deleting all slot markers cannot hide it. -/
def inputHeaders (choice : Strategy) (backed returned : Bool) (c : Caller)
    (m : Rust.MIR.Function) (s : Source) (hints : Control.Hints) : Option (List InputHeader) :=
  match choice with
  | .components => inputFields headers choice backed returned c m s hints
  | _ => some []

/-- The direct importer has no recorded strategy. Follow the same
    order as `callerCheckWith`, including its finite fallback. -/
def callerHeaders (backed returned : Bool) (c : Caller) (m : Rust.MIR.Function)
    (s : Source) (hints : Control.Hints) : Option (List InputHeader) := do
  if typing c.image m s c.target then return []
  let D := Linked.declarations c.image
  let env ← instantiate D c.target.generics []
  let result ← concrete_type D.target env c.target.result
  let F := Linked.frame c.image c.target env result
  let cells := callerContracts F m c backed returned
  if directCallerFrame c m s hints F cells then return []
  let some (profile,_) := ParameterFields.certify F s c.target cells (importedSignature c F)
    m.body.basicBlocks.size hints (parameterLimits m) | return []
  return headers profile.layout

/-- Reconstruct the entry exclusions reported by the driver. A
    proposal for the incoming rows cannot change the input layout. -/
def inputExclusions (choice : Strategy) (backed returned : Bool) (c : Caller)
    (m : Rust.MIR.Function) (s : Source) (hints : Control.Hints) :
    Option (List ExcludedField) := do
  let pins := hints.fieldPins 0
  if pins.isEmpty then return []
  let D := Linked.declarations c.image
  let env ← instantiate D c.target.generics []
  let result ← concrete_type D.target env c.target.result
  let F := Linked.frame c.image c.target env result
  let cells := contracts false backed returned F c m
  let sig := importedSignature c F
  let a ← match choice with
    | .control p => do
      guard p.bounds.isNone
      layout false (← p.components) F s c m cells
    | .components => do
      let (profile,_) ← ParameterFields.certify F s c.target cells sig
        m.body.basicBlocks.size hints (parameterLimits m)
      pure profile.layout
    | _ => none
  let needed := restrictions a (a.exclusions F c.target (a.links F c.target cells sig) hints)
  guard (pins.length = needed.length)
  return needed

/-- The replay client checks this bit against the recorded interface.
    A numeric proof hint cannot silently add a region contract. -/
def Strategy.regions : Strategy → Bool
  | .region => true
  | .control p => p.bounds.isSome
  | _ => false

/-- Size replay jobs from the frame, holder and execution checks.
    A dispatcher with proposed invariants checks every row separately. -/
def Strategy.taskCount : Strategy → Nat
  | .control p => p.table.length + 3
  | .straight => 3
  | _ => 1

def check (choice : Strategy) (backed returned : Bool) (c : Caller) (m : Rust.MIR.Function)
    (s : Source) (hints : Control.Hints) : Bool :=
  match choice with
  | .closed => typing c.image m s c.target
  | .dispatch =>
    Linked.checkFrame c.image c.target fun F =>
      let sig := importedSignature c F
      let args := callerInputs m c.target
      checkDispatch F s c.target (withCalls args sig) m.body.basicBlocks.size (signatures args sig)
  | .finite =>
    Linked.checkFrame c.image c.target fun F =>
      let cells := contracts false backed returned F c m
      Linear.finite F s c.target (signatures cells (importedSignature c F))
  | .straight =>
    Linked.checkFrame c.image c.target fun F =>
      let sig := importedSignature c F
      let cells := callerContracts F m c backed returned
      let boundary := withCalls cells sig
      holdersMatch F s c.target boundary && Linear.check F s c.target boundary (signatures cells sig)
  | .components =>
    Linked.checkFrame c.image c.target fun F =>
      let cells := callerContracts F m c backed returned
      (ParameterFields.certify F s c.target cells (importedSignature c F)
        m.body.basicBlocks.size hints (parameterLimits m)).isSome
  | .region => regionCheck c m s hints returned
  | .control p => (p.tests backed returned c m s hints).all id

theorem sound {choice backed returned c m s hints}
    (ok : check choice backed returned c m s hints) : Linked.Typed c.image c.target s := by
  cases choice <;> simp only [check] at ok
  case closed => exact typing_sound ok
  case dispatch => exact Linked.checkFrame_sound ok fun _ h => ⟨_,dispatchWithCalls_sound h⟩
  case finite => exact Linked.checkFrame_sound ok fun _ h => ⟨_,Linear.finite_sound h⟩
  case straight => exact Linked.checkFrame_sound ok fun _ h => ⟨_,Linear.withImports h⟩
  case components => exact Linked.checkFrame_sound ok fun _ h => ParameterFields.sound h
  case region => exact regionCheck_sound ok
  case control => exact Rows.sound ok

/-- Replay the ordinary proof using separate kernel checks for groups of
    control-flow rows. The final proof also checks the length of the list. -/
def tests (choice : Strategy) (backed returned : Bool) (c : Caller) (m : Rust.MIR.Function)
    (s : Source) (hints : Control.Hints) : List Bool :=
  match choice with
  | .control p => p.tests backed returned c m s hints
  | .straight =>
    Linked.frameTests c.image c.target fun F =>
      let sig := importedSignature c F
      let cells := callerContracts F m c backed returned
      let boundary := withCalls cells sig
      [holdersMatch F s c.target boundary, Linear.check F s c.target boundary (signatures cells sig)]
  | _ => [check choice backed returned c m s hints]

theorem tests_sound {choice backed returned c m s hints}
    (ok : (tests choice backed returned c m s hints).all id = true) : Linked.Typed c.image c.target s := by
  cases choice <;> simp only [tests,List.all_cons,List.all_nil,id_eq,Bool.and_true] at ok
  case control => exact Rows.sound ok
  case straight =>
    apply Linked.checkFrame_sound (Linked.frameTests_sound ok)
    intro F checked
    simp only [List.all_cons,List.all_nil,id_eq,Bool.and_true] at checked
    exact ⟨_,Linear.withImports checked⟩
  all_goals exact sound ok

theorem batch {xs : List Bool} (n : Nat) (head : (xs.take n).all id = true)
    (tail : (xs.drop n).all id = true) : xs.all id = true := by
  rw [← List.take_append_drop n xs, List.all_append,head,tail]
  rfl

/-- Prove the interval starting at an absolute offset. Each kernel
    reduction can address the original list in one traversal. -/
theorem batchAt {xs : List Bool} (i n : Nat)
    (head : ((xs.drop i).take n).all id = true)
    (tail : (xs.drop (i + n)).all id = true) : (xs.drop i).all id = true := by
  apply batch n head
  rwa [List.drop_drop]

theorem done {xs : List Bool} (h : xs.isEmpty = true) : xs.all id = true := by
  cases xs <;> simp_all

/-- Materialize the row invariants once at elaboration. They can be
    used only through the same entry, instruction, and edge checks. -/
def Rows.enrich (p : Rows) (backed returned : Bool) (c : Caller) (m : Rust.MIR.Function)
    (s : Source) (base : Control.Hints) : Option Rows := do
  let D := Linked.declarations c.image
  let env ← instantiate D c.target.generics []
  let result ← concrete_type D.target env c.target.result
  let F := Linked.frame c.image c.target env result
  let batch ← p.prepare F backed returned c m s base
  let (table,proposal) ← batch.proposal ()
  let candidate := {p with table,proposal := some proposal}
  guard ((candidate.tests backed returned c m s base).all id)
  return candidate

/-- Use the same finite proposal search for registers, product fields
    and indexed regions. A candidate becomes a proof only after checking
    the full list returned by `Rows.tests`. -/
def propose (regions backed returned : Bool) (c : Caller) (m : Rust.MIR.Function)
    (s : Source) (hints : Control.Hints) : Option Rows := do
  let D := Linked.declarations c.image
  let env ← instantiate D c.target.generics []
  let result ← concrete_type D.target env c.target.result
  let F := Linked.frame c.image c.target env result
  let selection := if regions then some (callerRegions c).selection else none
  let cells := contracts regions backed returned F c m
  let sig := importedSignature c F
  let count := m.body.basicBlocks.size
  let rows := (Control.initial s c.target count hints).rows
  let aliases := Control.linksFor F (withCalls cells sig) c.target
  let bounds := if regions then some (Ranges.plan F s c.target count {hints with links := aliases}) else none
  let check := fun parts links trackOrigins => Id.run do
    let short := Control.trim s c.target {hints with links,trackOrigins} rows
    for table in [short,rows] do
      let p : Rows := ⟨table,links,parts,bounds,trackOrigins,none,selection⟩
      if (p.tests backed returned c m s hints).all id then return some p
    return none
  if cells.regions.all (fun (i,_) => i ≥ c.target.parameters.length) then
    let args := withCalls cells sig
    let proposals := if regions then
        (regionOrigins args c.target aliases).map fun track => (aliases,hints.trackOrigins || track)
      else ([],false) :: Control.originPlans args c.target aliases
    for (links,trackOrigins) in proposals do
      if let some p := check none links trackOrigins then return p
  for nested in (if regions then [false] else [false,true]) do
    if let some a := layout regions nested F s c m cells then
      let links := a.links F c.target cells sig
      if let some p := check (some nested) links false then return p
      if a.maySpill c.target then
        if let some p := check (some nested) links true then return p
  none

def choose (backed returned : Bool) (c : Caller) (m : Rust.MIR.Function) (s : Source)
    (hints : Control.Hints) (regions := false) : Strategy := Id.run do
  if regions then
    if let some p := propose true backed returned c m s hints then return .control p
    return .region
  let accepts := fun branch => check branch backed returned c m s hints
  if accepts .closed then return .closed
  if accepts .dispatch then return .dispatch
  if accepts .straight then return .straight
  if let some p := propose false backed returned c m s hints then return .control p
  if accepts .components then return .components
  if accepts .finite then return .finite
  return .closed

end Scan.Replay
