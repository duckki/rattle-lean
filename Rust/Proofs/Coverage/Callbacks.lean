-- Local: Propose explicit callback contracts from indirect Rattle calls.
module

public import Rust.Proofs.Coverage.RegionInputs

@[expose] public section
namespace Scan
open Rust Rust.Coverage Rust.Translation Rust.Translation.Import Rust.References
open Rattle.Language Rattle.Sep.Statements

namespace Callbacks

/-- Origin of a callable value in an open interface. -/
inductive Provider (Holder : Type) where
  | argument (index : Local)
  | result (id : Nat)
  /-- Entries returning pointers to the same protected cell share
      its invariant, including entries used only for a store. -/
  | cells (entries : List Nat) (trail : Storage.Linear.Trail)
  | input (holder : Holder) (offset : Nat) (field : Borrow.Places.Path)
  deriving DecidableEq

structure Site (α : Type) where
  provider : Provider Local
  destination : Local
  entries : List Nat
  parameters : List α
  result : α

abbrev Request := Site Concrete
abbrev Locations := List (Local × List Nat × Provider Borrow.Flow.Slot)

structure Plan where
  layout : Option ParameterFields.Layout
  requests : List Request

/-- Each signature is the one at the indicated Rattle call site. Expose
    the binding to the supplied input component or the result provider. -/
def locationsOf {α : Type} (layout : Option ParameterFields.Layout) (requests : List (Site α)) :
    Option Locations :=
  requests.mapM fun r => do
    let site ← match r.provider with
      | .argument i => pure (Provider.argument i)
      | .result i => pure (Provider.result i)
      | .cells ids trail => pure (.cells ids trail)
      | .input h off field => do
        let a ← layout
        pure (.input (a.slot h) off field)
    return (r.destination,r.entries,site)

def Plan.locations (plan : Plan) : Option Locations :=
  locationsOf plan.layout plan.requests

/-- An input function value is passed by value. Copies of the
    same value must use the same targets and signature everywhere. -/
def observations {α : Type} (requests : List (Site α)) : Storage.Linear.Observations :=
  (requests.filterMap fun r => match r.provider with
    | .argument i => some ((i,[]),ValueFact.functions r.entries)
    | _ => none).eraseDupsBy fun x y => x.1 == y.1

/-- Assign a single contract to all calls through one provider. -/
def agree {α : Type} [DecidableEq α] (requests : List (Site α)) : Option (List (Site α)) := do
  guard (!requests.isEmpty)
  requests.mapM fun r => do
    let first ← requests.find? (fun t => decide (r.provider = t.provider))
    guard (r.parameters = first.parameters ∧ r.result = first.result)
    return {r with entries := first.entries}

def indirect (defs : List (Local × Statement)) :=
  defs.filterMap fun (_,st) => match st with
    | .call x (.indirect (.copy i)) ops => some (x,i,ops)
    | _ => none

/-- Recover the full holder projection through unique copies and
    address computations. Each step contributes its own byte offset.
    The load and the declaration are rechecked against the selected
    constructor and the original input before using this suggestion. -/
def inputProjection {D : Declarations} (F : Frame D) (defs : List (Local × Statement))
    (links : Control.Links) (a : ParameterFields.Layout) :
    Nat → Place → Option (Local × Nat × Borrow.Places.Path)
  | 0,_ => none
  | fuel+1,p => do
    let part ← Footprints.select F p
    let .behind :: path := part.path | none
    if let some (.captured i r) := links.lookup (part.root,[]) then
      guard (a.bindings.any (fun ((j,_),key) => j == i && r == key) && (a.whole r).isSome)
      return (r,part.offset,path)
    let base ← ParameterFields.producer defs (defs.length + 1) part.root
    let [(_, .assign _ (.address_of parent))] := defs.filter (·.1 == base) | none
    let (r,off,pre) ← inputProjection F defs links a fuel parent
    return (r,off + part.offset,pre ++ path)

/-- Follow only unambiguous data flow when suggesting a contract.
    The ordinary typing rules still check each executed load, transfer,
    and call through the pointer. -/
def origin {D : Declarations} (F : Frame D) (defs : List (Local × Statement)) (links : Control.Links)
    (layout : Option ParameterFields.Layout) (fuel x : Nat) (n : Nat := 0) : Option (Provider Local) := do
    let i ← ParameterFields.producer defs fuel x
    let writes := defs.filter (·.1 == i)
    if i < n && writes.isEmpty then
      guard (local_type F i = some (.scalar .non_null))
      return .argument i
    let [(_,st)] := writes | none
    match st with
    | .assign _ (.load p) =>
      let part ← Footprints.select F p
      guard (part.ty = .scalar .non_null)
      if let some (h,off,path) := layout.bind fun a => inputProjection F defs links a fuel p then
        return .input h off path
      let part ← Products.select F p
      guard (part.path.isEmpty && part.offset == 0)
      let (id,trail,0) ← (resultSlots F defs).lookup part.root | none
      return .cells [id] trail
    | .call _ (.function id []) _ => return .result id
    | _ => none

/-- Use the same protected field contracts for a callback as for
    any other observed value. -/
def fields {D : Declarations} (F : Frame D) (f : Rattle.Language.Function)
    (links : Control.Links) (a : ParameterFields.Layout) (requests : List Request) :
    Option ParameterFields.Layout :=
  ParameterFields.observeFields F f links a (requests.filterMap fun r => match r.provider with
    | .input h off _ => some ((h,off),.scalar .non_null,.functions r.entries)
    | _ => none)

/-- Retain a callback observation inside the decoded object. An
    inactive path imposes no constraint. An active path must identify
    the specified pointer field at its declared displacement. -/
def observeSelected (D : Declarations) (requests : List Request)
    (a : ParameterFields.Layout) : Option ParameterFields.Layout := do
  let mut domains := a.domains
  for req in requests do
    let .input r off field := req.provider | continue
    let parent ← a.cells.lookup r
    let path ← ParameterFields.locate D (field.length + 1) parent field
    let [cell] ← domains.lookup r | none
    guard (cell.offset = 0 ∧ cell.ty = parent)
    if cell.tags.any (fun (pre,k) => pre.isPrefixOf path &&
        path[pre.length]?.any (fun step => step.1 != k)) then continue
    let ⟨(delta,t),_⟩ ← Linear.moveProjection D parent (.tags cell.tags) path.length path
    guard (delta = off ∧ t = .scalar .non_null)
    let facts := ((path,ValueFact.functions req.entries) :: cell.fields).eraseDups
    domains := (r,[{cell with fields := facts}]) :: domains.filter (·.1 != r)
  return {a with domains}

def firstExternal (c : Caller) : Nat :=
  let ids := (c.image.declarations.map (·.id)) ++ c.imports.map (·.entry) ++
    c.constants.map (·.entry) ++ c.threads.map (·.1.entry) ++ c.releases.map (·.1.entry) ++
    c.tables.map (·.entry) ++ c.drops.flatMap fun d => [d.table,d.normal,d.reporting]
  ids.foldl max 0 + 1

/-- When a mutable allocation is materialized several times, all
    its base pointers must expose the same value invariant. A read
    through one such pointer must constrain writes through the others. -/
def providers {D : Declarations} (c : Caller) (F : Frame D) (id : Nat)
    (trail : Storage.Linear.Trail) : Option (List Nat) := do
  if !trail.isEmpty then
    let .views views := resultRules c true F ⟨id,[]⟩ | none
    guard (views.any fun (p,t,cap) => p == trail && decide (t = .scalar .non_null) && !cap)
    return [id]
  let .readable (.scalar .non_null) cap := resultRules c false F ⟨id,[]⟩ | none
  if !cap then return [id]
  let item ← c.constants.find? (·.entry == id)
  let .allocation key := item.storage | none
  let ids := c.constants.filterMap fun next => do
    let .allocation other := next.storage | none
    guard (key == other && next.exclusive.isSome)
    return next.entry
  guard (ids.contains id && ids.all fun i =>
    resultRules c false F ⟨i,[]⟩ matches .readable (.scalar .non_null) true)
  return ids

def propose (c : Caller) (s : Borrow.Flow.Source) : Option Plan := do
  let f := c.target
  let defs := Footprints.gather Control.definitions f.body
  let calls := indirect defs
  guard (!calls.isEmpty)
  let D := Linked.declarations c.image
  let env ← instantiate D f.generics []
  let result ← concrete_type D.target env f.result
  let F := Linked.frame c.image f env result
  let layout := ParameterFields.infer F s f
  let links := match layout with
    | none => []
    | some a => Control.linksFor F (a.inputs f.parameters.length .empty) f (ParameterFields.seed a.bindings)
  let names := defs.filterMap fun (_,st) => match st with
    | .assign _ (.function_pointer (.function id [])) => some id
    | _ => none
  let start := firstExternal c
  let requests := calls.zipIdx.filterMap fun ((x,i,ops),j) => do
    let source ← origin F defs links layout (defs.length + 1) i f.parameters.length
    let source ← match source with
      | .cells [id] trail => (providers c F id trail).map fun ids => Provider.cells ids trail
      | other => some other
    let ps ← ops.mapM (operandTy F)
    let ty ← local_type F x
    let ids := names.eraseDups.filter fun id =>
      decide (importedSignature c F id = some (ps,ty))
    -- A protected cell may start with an external function, even
    -- when this body later stores a known local function into it.
    let entries := if ids.isEmpty || (source matches .cells .. | .argument ..) then (start + j) :: ids else ids
    return (⟨source,x,entries,ps,ty⟩ : Request)
  let agreed ← agree requests
  let observed := observations agreed
  let layout ← match layout with
    | some a => do
      if let some simple := fields F f links a agreed then pure (some simple)
      else
        guard (!(ParameterFields.observed F f a).isEmpty)
        pure (some a)
    | none => pure (if observed.isEmpty then none else some (ParameterFields.named F s f))
  let layout := layout.map fun a => {a with observed}
  return ⟨layout,agreed⟩

/-- Keep argument signatures symbolic. In particular, an equality of
    two sample concrete types cannot justify a call for all substitutions. -/
def arguments (c : Caller) : Option (List (Site Ty)) := do
  let f := c.target
  let defs := Footprints.gather Control.definitions f.body
  let start := firstExternal c
  agree ((indirect defs).zipIdx.filterMap fun ((x,i,ops),j) => do
    let a ← ParameterFields.producer defs (defs.length + 1) i
    guard (a < f.parameters.length && Symbolic.narrow f a && !defs.any (·.1 == a))
    let ps ← ops.mapM (Symbolic.operandTy f)
    let ty ← (local_types f)[x]?
    return ⟨.argument a,x,[start+j],ps,Symbolic.normalize f.generics ty⟩)

def argumentSites (c : Caller) : Option Locations := do
  locationsOf none (← arguments c)

def argumentTypes (c : Caller) (sites : List (Site Ty)) : Symbolic.Signatures := fun id =>
  callerTypes c id <|> do
    let r ← sites.find? (·.entries.contains id)
    return (r.parameters,r.result)

/-- Follow an indirect call through copies and projections to a cell
    supplied by a call result. The sample frame only suggests the
    path. Keep the signature symbolic and require a read share
    containing one of the declared functions at every substitution. -/
def cells (c : Caller) : Option (List (Site Ty)) := do
  let f := c.target
  let defs := Footprints.gather Control.definitions f.body
  let calls := indirect defs
  guard (!calls.isEmpty)
  let z ← Symbolic.instantiateWith c.image f (callerActuals c)
  let start := firstExternal c
  agree (← calls.zipIdx.mapM fun ((x,i,ops),j) => do
    let .cells [id] trail ← origin z.frame defs [] none (defs.length + 1) i | none
    guard (!trail.isEmpty)
    let ps ← ops.mapM (Symbolic.operandTy f)
    let ty ← (local_types f)[x]?
    return ⟨.cells [id] trail,x,[start+j],ps,Symbolic.normalize f.generics ty⟩)

def cellSites (c : Caller) : Option Locations := do
  locationsOf none (← cells c)

def cellRules (sites : List (Site Ty)) : Symbolic.ResultRules := fun id =>
  sites.findSome? fun site => do
    let .cells ids trail := site.provider | none
    guard (ids.contains id)
    return .fact .non_null trail (.functions site.entries)

def UniformCells (c : Caller) (s : Borrow.Flow.Source) : Prop :=
  ∃ sites, cells c = some sites ∧
    Symbolic.UniformResults c.image s c.target (argumentTypes c sites) (callerMethods c) (cellRules sites)

def checkCells (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source)
    (hints : Control.Hints := {}) : Bool :=
  (cells c).any fun sites =>
    (Symbolic.checkResultsAt c.image s c.target (argumentTypes c sites) m.body.basicBlocks.size
      (callerMethods c) hints (callerActuals c) (cellRules sites)).isSome

theorem cells_sound {c m s hints} (ok : checkCells c m s hints) : UniformCells c s := by
  unfold checkCells at ok
  cases h : cells c with
  | none => simp [h] at ok
  | some sites =>
    rw [h] at ok
    obtain ⟨proof,_⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨sites,h,proof.down⟩

def UniformArguments (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source) : Prop :=
  ∃ sites, arguments c = some sites ∧
    Symbolic.UniformFields c.image s c.target (argumentTypes c sites) (callerMethods c)
      (parameterLimits m) (observations sites) (names := parameterPayload m)

def argumentLayout (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source)
    (hints : Control.Hints := {}) :
    Option (ParameterFields.Layout × PLift (UniformArguments c m s)) := do
  match found : arguments c with
  | some sites =>
    let proof ← Symbolic.checkFieldsAt c.image s c.target (argumentTypes c sites) m.body.basicBlocks.size
      (callerMethods c) hints (callerActuals c) (parameterLimits m) (observations sites) (names := parameterPayload m)
    return ⟨proof.1,⟨sites,found,proof.2.down⟩⟩
  | none => none

def checkArguments (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source)
    (hints : Control.Hints := {}) : Bool :=
  (argumentLayout c m s hints).isSome

theorem arguments_sound {c m s hints} (ok : checkArguments c m s hints) :
    UniformArguments c m s := by
  obtain ⟨proof,_⟩ := Option.isSome_iff_exists.mp ok
  exact proof.2.down

/-- Reuse a declared signature when available. A fresh external entry
    imposes a separate call obligation on the client. -/
def Plan.signature {D : Declarations} (plan : Plan) (c : Caller) (F : Frame D)
    (id : Nat) : Option (List Concrete × Concrete) :=
  importedSignature c F id <|> do
    let r ← plan.requests.find? (·.entries.contains id)
    return (r.parameters,r.result)

def Plan.returns {D : Declarations} (plan : Plan) (c : Caller) (F : Frame D)
    (entry : Callee) : ResultRule := Id.run do
  if entry.generic_args.isEmpty then
    if let some r := plan.requests.find? (fun r => decide (r.provider = .result entry.id)) then
      return .observed (.functions r.entries)
    for r in plan.requests do
      if let .cells ids trail := r.provider then
        if ids.contains entry.id then
          let cap := resultRules c false F entry matches .readable (.scalar .non_null) true
          return .refined ⟨0,.scalar .non_null,none,[],[([],.functions r.entries)]⟩ cap trail
  return resultRules c false F entry

/-- Reconstruct the callback facts separately for every admissible
    input case. All branches use the same declared callback locations. -/
def Plan.caseLayouts {D : Declarations} (plan : Plan) (F : Frame D)
    (f : Rattle.Language.Function) (a : ParameterFields.Layout) : Option (List ParameterFields.Layout) := do
  guard (plan.requests.any (fun r => r.provider matches .input ..))
  let layouts ← ParameterFields.splitViews a (ParameterFields.observed F f a)
  layouts.mapM (observeSelected D plan.requests)

def Plan.certify {D : Declarations} (plan : Plan) (F : Frame D) (c : Caller)
    (m : Rust.MIR.Function) (s : Borrow.Flow.Source) (hints : Control.Hints) :
    Option (PLift (∃ inputs, WellTyped F s c.target inputs)) := do
  let cells := {declaredFootprints F m c with returns := plan.returns c F}
  let sig := plan.signature c F
  let count := m.body.basicBlocks.size
  if let some a := plan.layout then
    if let some ⟨_,proof⟩ := ParameterFields.certifyLayout F s c.target cells sig count hints a then
      return ⟨_,proof.down⟩
    if let some layouts := plan.caseLayouts F c.target a then
      let check := fun selected =>
        ParameterFields.certifyLayout F s c.target cells sig count
          {hints with trackOrigins := true} selected
      if let some ⟨_,proof⟩ := (layouts.mapM check).bind ParameterFields.family then
        return ⟨_,proof.down⟩
  let args := withCalls cells sig
  let links := Control.linksFor F args c.target
  let facts := {hints with links}
  if ok : Control.check F s c.target (signatures cells sig) count facts then
    return ⟨_,Control.sound ok⟩
  else none

/-- Replay the same component family with separate row obligations.
    The callback plan, links and compact control facts are all reconstructed
    from the caller. Each branch must typecheck in its own frame. -/
def Plan.prepare {D : Declarations} (plan : Plan) (F : Frame D) (c : Caller)
    (m : Rust.MIR.Function) (s : Borrow.Flow.Source) (hints : Control.Hints) :
    Option (Control.Batch (∃ inputs, WellTyped F s c.target inputs)) := do
  let a ← plan.layout
  let layouts ← plan.caseLayouts F c.target a
  let cells := {declaredFootprints F m c with returns := plan.returns c F}
  let sig := plan.signature c F
  let count := m.body.basicBlocks.size
  let cases ← layouts.mapM fun b =>
    let links := b.links F c.target cells sig
    let h := Control.compact s c.target count {hints with links,trackOrigins := true}
    ParameterFields.prepareMember F s c.target cells sig count h b
  ParameterFields.familyBatch cases

def familyTests (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source)
    (hints : Control.Hints := {}) : List Bool :=
  Linked.frameTests c.image c.target fun F =>
    match (propose c s).bind (·.prepare F c m s hints) with
    | none => [false]
    | some batch => batch.tests

theorem familyTests_sound {c m s hints} (ok : (familyTests c m s hints).all id = true) :
    Linked.Typed c.image c.target s := by
  apply Linked.checkFrame_sound (Linked.frameTests_sound ok)
  intro F h
  split at h
  · simp at h
  · next batch _ => exact batch.finish h

def check (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source)
    (hints : Control.Hints := {}) : Bool :=
  (propose c s).any fun plan =>
    Linked.checkFrame c.image c.target fun F => (plan.certify F c m s hints).isSome

theorem sound {c m s hints} (ok : check c m s hints) :
    Linked.Typed c.image c.target s := by
  simp only [check,Option.any_eq_true] at ok
  obtain ⟨plan,_,valid⟩ := ok
  apply Linked.checkFrame_sound valid
  intro F available
  exact (Option.isSome_iff_exists.mp available).choose.down

end Callbacks
end Scan
end
