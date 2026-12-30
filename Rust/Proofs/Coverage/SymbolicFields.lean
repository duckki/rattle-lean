-- Local: Type generic control flow over the reference components of arguments.
module

public import Rust.Proofs.Coverage.ParameterFields
public import Rust.Proofs.Coverage.SymbolicControl
public import Rust.Proofs.Coverage.Instantiation

@[expose] public section
namespace Rust.Coverage.Symbolic
open Rattle Rattle.Language Rattle.Sep.Statements
open Rust.Storage Rust.Storage.Linear Rust.References Rust.Transfers Rust.Borrow.Flow

variable {D : Declarations} {f : Language.Function} {s : Source}

/-- Result permissions are part of the explicit call contract, resolved
    in each frame independently of the selected storage operations. -/
inductive Publication where
  | requiresTag (argument tag : Nat)
  | nullary (ty : Ty) (tag : Nat)
  | observed (value : ValueFact) (trail : Trail)
  | argument (i : Nat)
  | whole (ty : Ty) (exclusive : Bool)
  | fact (ty : Ty) (trail : Trail) (value : ValueFact)
  | views (fields : List (Trail × Ty × Bool))
  | pointer (target : Ty) (cap : Bool) (trail : Trail)
  | storage (ty : Ty) (path : Borrow.Places.Path) (trail : Trail)

abbrev ResultRules := Nat → Option Publication

def noResults : ResultRules := fun _ => none

def publication (rules : ResultRules) (frame : Frame D) (entry : Callee) : ResultRule := Id.run do
  if !entry.generic_args.isEmpty then return .value
  match rules entry.id with
  | some (.requiresTag i k) => return .requiresTag i k
  | some (.argument i) => return .alias i
  | some (.observed value path) => return .observed value path
  | some (.nullary t k) =>
    let some c := concrete_type D.target frame.environment t | return .value
    return .observed (.exactValue (.aggregate c k .no_values))
  | some (.fact t trail value) =>
    let some c := concrete_type D.target frame.environment t | return .value
    return .refined ⟨0,c,none,[],[([],value)]⟩ false trail
  | some (.whole t cap) =>
    let some c := concrete_type D.target frame.environment t | return .value
    return .readable c cap
  | some (.pointer t cap path) =>
    let some c := concrete_type D.target frame.environment t | return .value
    return .pointer c cap none path
  | some (.storage t path trail) =>
    let some c := concrete_type D.target frame.environment t | return .value
    return .storage c path trail
  | some (.views fields) =>
    return .views (fields.filterMap fun (path,ty,cap) =>
      (concrete_type D.target frame.environment ty).map (path,·,cap))
  | none => return .value

/-- A link names the entry and the exact projection inside its return.
    A field at the empty trail still needs a component contract. -/
def publishedType (rules : ResultRules) : Link → Option (Nat × Option Trail × Ty × Bool)
  | .returned id _ [] => do
    let .whole t cap ← rules id | none
    return (id,none,t,cap)
  | .projected id path => do
    let .views fields ← rules id | none
    let (t,cap) ← fields.lookup path
    return (id,some path,t,cap)
  | _ => none

def resultInputs (f : Language.Function) (s : Source) (sig : Signatures)
    (methods : Methods) (rules : ResultRules) (F : Frame D) : RegisterTypes :=
  {contracts f (parameters s f) sig methods F with returns := publication rules F}

/-- Recover the position from the Rattle instruction. The link that
    reaches the instruction determines which contract can supply it. -/
def cellAccesses (D : Declarations) (f : Language.Function) : List Positions.AccessAt :=
  let request : Place → Positions.Use → Option Positions.AccessAt := fun p use => do
    let (i,t,path) ← Positions.name p
    return ⟨i,t,path,p,use⟩
  (Footprints.gather (fun st => (match st with
    | .assign x (.load p) => request p (.read x)
    | .assign _ (.variant_at p) => do
        let child ← Positions.result D f.generics p
        let vs ← variants D f.generics child
        request p (.tag vs.length)
    | .assign _ (.address_of p) => request p .address
    | .store p _ => (Positions.result D f.generics p).bind fun t => request p (.write t)
    | _ => none).toList) f.body).eraseDups

/-- Propose a provider even when the register was loaded on a later
    branch. A unique whole store only suggests the origin. Recovery and
    every intervening control edge must re-establish it from live facts. -/
def resultProvider (rules : ResultRules) (links : Control.Links) (defs : List (Local × Statement))
    (stores : List (Local × Local)) (i : Local) : Option (Nat × Option Trail × Ty × Bool) := do
  if let some ref := links.lookup (i,[]) then
    if let some found := publishedType rules ref then return found
    if let .stored id trail .. := ref then return ← publishedType rules (.projected id trail)
  let (id,trail,[]) ← Control.providerPath defs stores false (defs.length + 1) i [] [] | none
  publishedType rules (.projected id trail)

def resultRequests (D : Declarations) (f : Language.Function) (s : Source) (rules : ResultRules)
    (links : Control.Links) : List Positions.Supply :=
  let defs := Footprints.gather Control.definitions f.body
  let stores := Control.wholeStores f.body
  let writes := links.filterMap fun (_,link) => do
    let .returned id _ trail := link | none
    let .storage t path expected ← rules id | none
    guard (trail = expected)
    return Positions.Supply.storage id t path trail
  writes.eraseDupsBy (fun x y => decide (x = y)) ++ (cellAccesses D f).filterMap fun r => do
    let link := links.lookup (r.base,[])
    if let some (.projected id trail) := link then
      if let some (.fact t path value) := rules id then
        let .read x := r.access | none
        guard (path = trail ∧ r.path = [] ∧ normalize f.generics t = normalize f.generics r.ty)
        return .fact ⟨r.base,x,id,trail,r.ty,value⟩
    -- Candidate only. Replay derives the location again from the
    -- current links and proves a zero displacement in each frame.
    let root := match link with
      | some (.address ref) => ref.root
      | _ => r.base
    let (id,part,ty,cap) ← resultProvider rules links defs stores root
    -- Do not identify type parameters solely because the witness
    -- instantiates both of them with the same concrete type.
    guard (normalize f.generics ty = normalize f.generics r.ty)
    guard (cap || !(r.access matches .write _))
    return .view ⟨r,root,id,part,cap,s.ownedPath root⟩

/-- Relative name under an owning pointer at the supplied input path.
    The declaration cannot change the input or the path to the pointer. -/
abbrev PayloadNames := Local → Borrow.Places.Path → Option Borrow.Places.Path
def noPayloads : PayloadNames := fun _ _ => none

/-- Names and component paths are fixed by the caller. The field types,
    offsets and sizes are resolved again for each actual argument list. -/
structure Fields where
  slots : List (Local × Borrow.Flow.Slot × Bool)
  bindings : Components
  requests : List Positions.RequestAt
  views : List (Positions.RequestAt × Positions.Domain)
  limits : ParameterFields.Limits
  guards : List (Positions.RequestAt × Positions.FieldKey × Bool)
  paths : List Control.VariantPaths
  captures : List Capture
  children : List ((Local × Nat) × Local × Local)
  targets : List ((Local × Nat) × Bool × Ty)
  observed : Observations := []
  providers : Control.Links := []
  names : PayloadNames := noPayloads
  regions : List RegionInput := []
  fixed : List FixedRead := []
  returnedSlots : List Positions.SlotAt := []
  owners : List (Local × Local × Borrow.Places.Path × Borrow.Places.Path) := []

/-- Propose a common key for repeated loads of the same place. This is
    only a search hint. The physical projections, holder identity and
    read permission are checked independently on every access. -/
def repeatedLoad (defs : List (Local × Statement)) (p : Place) : Option Local := do
  let first :: _ :: _ := defs.filterMap (fun (i,stmt) => do
    let .assign _ (.load q) := stmt | none
    guard (p = q)
    return i) | none
  return first

def fixedReads (a : ParameterFields.Layout) (f : Language.Function)
    (requests : List Positions.RequestAt) : List FixedRead :=
  let defs := Footprints.gather Control.definitions f.body
  requests.filterMap fun r => do
    let .read _ := r.access | none
    guard (r.owner < f.parameters.length && !a.cap r.slot)
    let i ← repeatedLoad defs r.place
    guard (f.parameters.length ≤ i)
    return ⟨r,i⟩

def FixedRead.cell (r : FixedRead) (F : Frame D) : Option (Local × FixedCell) := do
  let part ← Footprints.select F r.request.place
  return (r.key,⟨r.request.slot,part.offset,part.ty⟩)

def Fields.cells (p : Fields) (F : Frame D) :=
  p.fixed.filterMap fun c => c.cell F

theorem Fields.separate (p : Fields) (F : Frame D) (regions : List (Local × RegionView))
    (taken : List Local) (fresh : ∀ c ∈ p.fixed, c.key ∉ taken) :
    indexedInputs {RegisterTypes.empty with regions} taken =
      indexedInputs {RegisterTypes.empty with regions, fixedCells := p.cells F} taken := by
  have absent : ∀ i ∈ taken, (p.cells F).lookup i = none := by
    intro i mem
    apply List.lookup_eq_none_iff.mpr
    intro item hit
    obtain ⟨c,inList,someCell⟩ := List.mem_filterMap.mp hit
    unfold FixedRead.cell at someCell
    cases h : Footprints.select F c.request.place with
    | none => simp [h] at someCell
    | some part =>
      simp [h] at someCell
      cases someCell
      exact bne_iff_ne.mpr (fun eq => fresh c inList (by change i = c.key at eq; exact eq ▸ mem))
  clear fresh
  induction taken with
  | nil => simp [indexedInputs]
  | cons i is ih =>
    specialize ih (fun j hj => absent j (.tail _ hj))
    have head := absent i (.head _)
    by_cases ok : regions.isEmpty = true
    · simp [indexedInputs,ok]
    · simp only [indexedInputs,ok] at ih ⊢
      simp [RegisterTypes.empty] at ih
      simp only [RegisterTypes.empty, List.filter, head]
      simp [ih]

/-- A direct input load can name the payload of a borrowed allocation.
    Require agreement on the path for every capture of that pointer.
    The frame checks each capture against the actual field offset. -/
def borrowedPaths (n : Nat) (names : PayloadNames) (captures : List Capture) :
    List (Local × Borrow.Places.Path) :=
  (captures.filterMap fun c => do
    let r := c.request
    guard (r.base == r.owner && r.owner < n && c.target == (r.slot,0))
    guard (captures.all fun other =>
      (other.target != c.target && (other.request.owner != r.owner || other.target.2 != 0)) ||
      (other.target == c.target && other.request.owner == r.owner &&
        other.request.slot == r.slot && other.request.path == r.path))
    let path := Rattle.Typing.Side.behind :: r.path
    let inner ← names r.owner path
    guard (!inner.isEmpty && !inner.contains .behind)
    return (r.owner,path ++ inner)).eraseDups

def Fields.payloads (p : Fields) (f : Language.Function) :=
  borrowedPaths f.parameters.length p.names p.captures

def Fields.layout (p : Fields) (f : Language.Function) (F : Frame D) : ParameterFields.Layout :=
  let ptrs := (p.captures.map fun c => (c.request.base,c.request.owner,c.request.slot)) ++
    (p.views.map fun (r,_) => (r.base,r.owner,r.slot)) ++
    p.guards.map fun (r,_) => (r.base,r.owner,r.slot)
  let pairs := p.slots.filterMap fun (r,slot,cap) => do
    guard (cap && p.guards.any (fun e => e.1.slot == r))
    ParameterFields.pairedField F ptrs r (F.locals.length + r) (p.limits slot) f.body
  let domains := p.slots.filterMap fun (r,slot,cap) => do
    guard (ptrs.any (·.2.2 == r))
    if let some (_,other) := pairs.find? (·.1.holder == r) then return (r,other)
    let offsets := (p.targets.map Prod.fst ++ p.children.map Prod.fst).filterMap fun (h,d) =>
      if h == r then some d else none
    let frozen := (p.cells F).filterMap fun (_,cell) =>
      if cell.holder == r then some cell.offset else none
    let cells := ParameterFields.views F ptrs r cap (p.limits slot) f.body true (frozen ++ offsets)
    guard (!cells.isEmpty || !offsets.isEmpty)
    return (r,cells)
  let cells := p.requests.filterMap fun r =>
    if r.owner < f.parameters.length then some (r.slot,resolve F r.ty) else none
  let replacements := (p.captures.filterMap fun c => do
    let .write _ := c.request.access | none
    let part ← Footprints.select F c.request.place
    return (c.request.slot,part.offset)).eraseDups
  let targets := p.targets.map fun (key,cap,ty) => (key,cap,resolve F ty)
  {slots := p.slots,bindings := p.bindings,cells,domains,targets,children := p.children,fixed := p.cells F,
    replacements,owners := p.owners,
    variants := pairs.map Prod.fst, observed := p.observed, payloads := p.payloads f}

def headerNames (s : Source) (f : Language.Function)
    (paths : List (Local × Borrow.Places.Path) := []) (holders : List Local := []) : RegisterTypes :=
  {RegisterTypes.empty with
    contents := ParameterFields.borrowedContents f.parameters.length (parameters s f) paths holders}

/-- Preserve names of owned payloads and borrowed inputs also when
    the concrete cell layouts are recomputed for each substitution. -/
def Fields.ownerNames (p : Fields) (s : Source) (f : Language.Function) : RegisterTypes :=
  let a : ParameterFields.Layout :=
    {slots := p.slots,bindings := p.bindings,cells := [],owners := p.owners,payloads := p.payloads f}
  a.inputs f.parameters.length (parameters s f)

/-- The parent is split, and a target at offset zero is present in
    every instantiation. No equality of substituted types is needed to
    identify the holder. The instruction separately checks its type. -/
theorem Fields.nested {p : Fields} {i r : Local} (F : Frame D) (base : RegisterTypes)
    (input : i < f.parameters.length) (key : f.parameters.length ≤ r)
    (split : ∀ x ∈ p.requests, x.owner < f.parameters.length → x.slot ≠ r)
    (target : ∃ t ∈ p.targets, t.1 = (r,0)) :
    let args := (p.layout f F).inputs f.parameters.length base
    args.nested i r = none ∧ ∃ c, args.nested r 0 = some c ∧
      (p.layout f F).targets.lookup (r,0) = some c := by
  have absent : (p.layout f F).cells.lookup r = none := by
    apply List.lookup_eq_none_iff.mpr
    intro x hx
    obtain ⟨req,mem,atSlot⟩ := List.mem_filterMap.mp hx
    split at atSlot
    · rename_i lt
      cases Option.some.inj atSlot
      exact bne_iff_ne.mpr (split req mem lt).symm
    · contradiction
  have missing : (p.layout f F).whole r = none := by
    simp [ParameterFields.Layout.whole,absent]
  constructor
  · simp only [ParameterFields.Layout.inputs,input,ite_true,missing,Option.map_none]
  · simp only [ParameterFields.Layout.inputs,ite_eq_right (Nat.not_lt.mpr key)]
    cases h : (p.layout f F).targets.lookup (r,0) with
    | some x => exact ⟨x,rfl,rfl⟩
    | none =>
      obtain ⟨⟨slot,cap,ty⟩,mem,eq⟩ := target
      change slot = (r,0) at eq
      have no := List.lookup_eq_none_iff.mp h (slot,cap,resolve F ty) (List.mem_map.mpr ⟨_,mem,rfl⟩)
      exact False.elim (bne_iff_ne.mp no eq.symm)

def Fields.base (p : Fields) (f : Language.Function) (s : Source) (sig : Signatures)
    (methods : Methods) (rules : ResultRules) (F : Frame D) :=
  {resultInputs f s sig methods rules F with regions := regionInputs p.regions F}

def Fields.viaOwner (p : Fields) (D : Declarations) (f : Language.Function) (s : Source)
    (sig : Signatures) (methods : Methods) (rules : ResultRules) (q : State) (st : Statement)
    (raw : Linear.Trace) (hs : List Local) :
    Option (Σ events, PLift (∀ z : Instance D f,
      q.viaOwner ((p.layout f z.frame).inputs f.parameters.length
        (p.base f s sig methods rules z.frame)) st raw hs = some events)) := do
  let names := p.ownerNames s f
  match normalized : q.productRead st raw with
  | some events =>
    return ⟨events,⟨fun _ => by simp [State.viaOwner,normalized]⟩⟩
  | none =>
    match access : q.ownerAccess names st raw with
    | some events =>
      return ⟨events,⟨fun z => by
        let args := (p.layout f z.frame).inputs f.parameters.length (p.base f s sig methods rules z.frame)
        have hit : q.ownerAccess args st raw = some events := access
        change q.viaOwner args st raw hs = some events
        simp [State.viaOwner,normalized,hit]⟩⟩
    | none => pure ()
  match route : q.protectedPath names.contents st raw with
  | none => none
  | some (i,r,a,events) =>
    if ok : q.productRead st raw = none ∧ q.ownerAccess names st raw = none ∧
        i < f.parameters.length ∧ f.parameters.length ≤ r ∧
        (∀ x ∈ p.requests, x.owner < f.parameters.length → x.slot ≠ r) ∧
        (∃ t ∈ p.targets, t.1 = (r,0)) ∧ (p.slots.map Prod.fst).contains r = true ∧
        p.children.lookup (r,0) = none ∧
        (a ≠ .write ∨ ∀ t ∈ p.targets, t.1 = (r,0) → t.2.1 = true) then
      return ⟨events,⟨fun z => by
        obtain ⟨prod,header,lt,le,split,target,root,child,read⟩ := ok
        let base := p.base f s sig methods rules z.frame
        let args := (p.layout f z.frame).inputs f.parameters.length base
        obtain ⟨outer,⟨⟨cap,ty⟩,inner,found⟩⟩ := Fields.nested z.frame base lt le split target
        change args.nested i r = none at outer
        change args.nested r 0 = some (cap,ty) at inner
        have named : q.protectedPath args.contents st raw = some (i,r,a,events) := route
        have prior : q.ownerAccess args st raw = none := header
        have listed : r ∈ args.roots := List.contains_iff_mem.mp root
        have leaf : args.children r 0 = none := child
        change q.viaOwner args st raw hs = some events
        have path : q.protectedAccess args st raw = some events := by
          rcases read with read | write
          · simp [State.protectedAccess,named,outer,inner,listed,leaf,read,guard]
          obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp found
          have mem : ((r,0),cap,ty) ∈ (p.layout f z.frame).targets := by rw [eq]; simp
          obtain ⟨⟨key,full,t⟩,h,mapped⟩ := List.mem_map.mp mem
          change (key,full,resolve z.frame t) = ((r,0),cap,ty) at mapped
          cases mapped
          have yes : cap = true := write _ h rfl
          simp [State.protectedAccess,named,outer,inner,listed,leaf,yes,guard]
        rw [State.viaOwner,prod,prior,path]
        rfl⟩⟩
    else none

def Fields.calls (p : Fields) (D : Declarations) (f : Language.Function) (s : Source)
    (sig : Signatures) (methods : Methods) (rules : ResultRules := noResults) : Calls D f :=
  let base := imports D f (parameters s f) sig methods
  { inputs := fun z => (p.layout f z.frame).inputs f.parameters.length
      (p.base f s sig methods rules z.frame)
    regions := p.regions
    published := (p.returnedSlots.map .slot) ++
      (if p.providers.isEmpty then [] else resultRequests D f s rules p.providers)
    exclusive := fun _ => none
    cells := fun _ => none
    signature := base.signature
    declared := base.declared
    abort := base.abort
    methods := base.methods
    selected := base.selected
    paths := p.paths
    guards := p.guards
    requests := p.requests.filter fun r =>
      !(r.access matches .read _) || (Positions.requiredTags D f.generics r.place).isEmpty
    caseReads := p.requests.filterMap fun r => do
      let .read x := r.access | none
      guard (!(Positions.requiredTags D f.generics r.place).isEmpty)
      return ⟨r.place,x,r.base,r.ty,r.path⟩
    captures := p.captures
    fixed := p.fixed
    retained := fun q i refs =>
      match hit : refs [] with
      | some (.projected id trail) =>
        some ⟨q.fromSlot (p.ownerNames s f) i 0 i [] refs,⟨fun z => by
          funext path
          cases path with
          | cons => rfl
          | nil =>
            simp only [State.fromSlot,List.isEmpty_nil,ite_true,hit,Option.map_some]
            split
            · have same : ((p.layout f z.frame).inputs f.parameters.length
                  (p.base f s sig methods rules z.frame)).contents = (p.ownerNames s f).contents := rfl
              simp only [State.relocated,Link.inSlot,same]
              split
              · split <;> rfl
              · rfl
            · rfl⟩⟩
      | _ => none
    viaOwner := p.viaOwner D f s sig methods rules
    inspection := fun q y =>
      match observed : q.inspection (p.ownerNames s f) y with
      | some name => some ⟨name,⟨fun _ => observed⟩⟩
      | none => none
    views := p.views
    cleanups := (p.slots.filterMap fun (r,(i,_),cap) =>
      if cap && (p.requests.any (fun x => x.owner == i && x.slot == r) ||
          p.views.any (·.1.slot == r) || p.guards.any (·.1.slot == r)) then some (i,r) else none) ++
      (p.targets.filterMap fun (key,cap,_) => if cap then some key else none) }

/-- Layout admissibility is independent of register initialization and
    control flow. The witness below checks it at an actual substitution. -/
def Fields.admissible (p : Fields) (s : Source) (sig : Signatures) (methods : Methods)
    (rules : ResultRules) (z : Instance D f) : Prop :=
  (p.layout f z.frame).valid z.frame s f ∧ (p.calls D f s sig methods rules).Supports z

def Fields.inputs (p : Fields) (s : Source) (sig : Signatures) (methods : Methods)
    (rules : ResultRules) (z : Instance D f) : Parameters :=
  (p.layout f z.frame).parameters D f.parameters.length (p.base f s sig methods rules z.frame)

def UniformFields (image : MIR) (s : Source) (f : Language.Function) (sig : Signatures)
    (methods : Methods) (limits : ParameterFields.Limits) (observed : Observations := [])
    (rules : ResultRules := noResults) (names : PayloadNames := noPayloads) (regions : List RegionInput := []) :=
  ∃ p : Fields, p.limits = limits ∧ p.observed = observed ∧ p.names = names ∧ p.regions = regions ∧
    (∃ z : Instance image.program.declarations f, p.admissible s sig methods rules z) ∧
    ∀ z : Instance image.program.declarations f, p.admissible s sig methods rules z →
      WellTyped z.frame s f (.structured (p.inputs s sig methods rules z))

def fieldRequests (D : Declarations) (f : Language.Function) (links : Control.Links) :=
  (cellAccesses D f).filterMap fun r => do
    let .captured a d _ ← links.lookup (r.base,[]) | none
    return (⟨r,a,d⟩ : Positions.RequestAt)

/-- A result may contain the address of a protected pointer. Match
    its target with an existing input cell by symbolic type and
    permission. Every use still has to prove the result path, slot
    read and target permission for the current instantiation. -/
def returnedSlots (f : Language.Function) (args : RegisterTypes)
    (rules : ResultRules) (links : Control.Links) (requests : List Positions.RequestAt) :
    List Positions.SlotAt :=
  (Footprints.gather Control.definitions f.body).filterMap fun (x,st) => do
    let .assign _ (.load (.deref (.copy i) .non_null)) := st | none
    let .projected id path ← links.lookup (i,[]) | none
    let .pointer t cap trail ← rules id | none
    guard (path == trail)
    let r ← requests.find? fun r =>
      normalize f.generics r.ty == normalize f.generics t &&
      (!args.roots.contains r.owner || cap) &&
      (args.nested r.owner r.slot).any (fun cell => cap == cell.1 ||
        (cap && args.roots.contains r.owner && args.cap r.owner))
    return ⟨i,x,id,trail,t,cap,r.owner,r.slot⟩

/-- Follow copies of the pointer read from the slot. Inspecting the
    owner's header changes the name of the next borrow. The link
    records both that name and the protected target across an edge. -/
def slotLinks (F : Frame D) (f : Language.Function) (args : RegisterTypes)
    (known : Control.Links) (slots : List Positions.SlotAt) : Control.Links := Id.run do
  if slots.isEmpty then return []
  let defs := Footprints.gather Control.definitions f.body
  let mut links : Control.Links := slots.map fun r => ((r.dest,[]),.captured r.owner r.key)
  for (x,st) in defs do
    unless x ≥ f.parameters.length && defs.countP (·.1 == x) == 1 do continue
    if let .assign _ (.address_of (.deref (.copy y) _)) := st then
      if let some (.captured a key _) := links.lookup (y,[]) then
        links := ((x,[]),.captured a key) :: links
      continue
    let .assign _ (.operand (.copy y)) := st | continue
    let some (.captured a key src) := links.lookup (y,[]) | continue
    if (local_type F y matches some (.scalar .non_null)) &&
        (local_type F x matches some (.scalar .raw_pointer)) then
      let some (.inspected i j path) := Control.inspectionAt F args defs (links ++ known) y defs.length y | continue
      unless known.lookup (j,[]) matches some (.projected ..) | some (.returned ..) do continue
      links := ((x,[]),.captured a key (some (i,j,path))) :: links
    else
      links := ((x,[]),.captured a key src) :: links
  return links

def Fields.plan (a : ParameterFields.Layout) (reqs : List Positions.RequestAt)
    (limits : ParameterFields.Limits) (frame : Frame D) (f : Language.Function) (links : Control.Links)
    (freeze := false) : Fields :=
  let args := a.inputs f.parameters.length .empty
  let captures := reqs.filterMap fun r => do
    guard (r.access matches .read _ | .write _)
    guard (r.owner < f.parameters.length)
    let part ← Footprints.select frame r.place
    let target ← args.captureAt r.slot part.offset
    return (⟨r,target⟩ : Capture)
  let rest := reqs.filter fun r => !captures.any fun c => decide (r = c.request)
  let fixed := if freeze then fixedReads a f rest else []
  let rest := rest.filter fun r => !fixed.any fun c => decide (r = c.request)
  let (parts,whole) := rest.partition fun r =>
    r.owner < f.parameters.length && (a.domains.lookup r.slot).isSome
  let targets := whole.filterMap fun r => do
    guard (f.parameters.length ≤ r.owner)
    let (cap,_) ← a.targets.lookup (r.owner,r.slot)
    return ((r.owner,r.slot),cap,r.ty)
  let select : Positions.RequestAt → Option (Positions.FieldKey × Bool) := fun r => do
    let g ← a.variants.find? (·.holder == r.slot)
    let part ← Footprints.select frame r.place
    if part.offset = g.selector ∧ part.ty = .scalar (.int g.kind) then
      return (Positions.fieldKey g (← g.payloads.head?),true)
    let x ← g.payloads.find? fun x => !Footprints.separate D (part.offset,part.ty) (x.offset,x.ty)
    return (Positions.fieldKey g x,false)
  let guards := parts.filterMap fun r => (select r).map (r,·)
  let views := parts.filterMap fun r => do
    guard (select r).isNone
    return (r,ParameterFields.domainAt (limits (a.slot r.slot)) r.path)
  ⟨a.slots,a.bindings,whole,views,limits,guards,a.variants.flatMap (Control.variantPaths frame f links),
    captures,a.children,targets,a.observed,[],noPayloads,[],fixed,[],a.owners⟩

/-- The temporary produced by a load can be copied into a named
    register before its length is inspected. Propose the name and the
    exact input key together. Each incoming edge checks them both. -/
def Fields.retain (p : Fields) (s : Source) (f : Language.Function) (count : Nat)
    (hints : Control.Hints) : Control.Hints := Id.run do
  if p.fixed.isEmpty then return hints
  let defs := Footprints.gather Control.definitions f.body
  let loads := p.fixed.filterMap fun c => do
    let .read x := c.request.access | none
    let y := (defs.findSome? fun (y,st) => do
      let .assign _ (.operand (.copy a)) := st | none
      guard (a == x)
      return y).getD x
    return (x,y,c.key)
  let rename := fun i => ((loads.lookup i).map Prod.fst).getD i
  let names := fun j => (hints.localLinks j).filterMap fun ((i,_),_) => do
    let (y,key) ← loads.lookup i
    return ((y,[]),Link.parameter key true)
  let links := fun j => names j ++ (hints.localLinks j).map fun ((i,path),ref) =>
    ((rename i,path),match ref with
      | .distance r tr k d => .distance (rename r) tr k d
      | other => other)
  let table := (Control.initial s f count hints).rows.map fun (j,xs) =>
    (j,(xs ++ (names j).map (·.1.1)).eraseDups)
  return {hints with localLinks := links,table := some table}

/-- Field and result contracts can supply the same control-flow proof.
    A terminal sequence must have exactly one source row with no
    successors. In either case the instruction proof consumes its events. -/
def checkLinked (D : Declarations) (f : Language.Function) (s : Source) (calls : Calls D f)
    (count : Nat) (hints : Control.Hints) (links : Control.Links) (initial : State) :
    Option (PLift (∀ z : Instance D f, calls.Supports z →
      Dispatcher z.frame (calls.inputs z) f s count (homes [] z) initial f.body)) := do
  let fuel := (local_types f).length * 2 + 2
  let search := fun facts => prologue D f s calls count facts fuel [] initial f.body
  let dispatched := (Control.proposals links).findSome? fun proposed =>
    let proposal := {hints with links := proposed}
    search proposal <|> search (Control.compact s f count proposal)
  if let some proof := dispatched then return proof
  match eq : s.accesses f 0 with
  | some (xs,[]) =>
    let checked ← program D f calls (fuel + xs.length * 3) [] {initial with tracing := none} xs f.body
    return ⟨fun z support => .trace (.flat (.last eq)) (checked.down z support)⟩
  | _ => none

/-- Infer the input and result links together. Report the layout used by
    the successful proof, including any nested pointer requirements. -/
def checkFieldsUsing (nested : Bool) (image : MIR) (s : Source) (f : Language.Function) (sig : Signatures)
    (count : Nat) (methods : Methods) (hints : Control.Hints) (actuals : List Concrete)
    (limits : ParameterFields.Limits) (observed : Observations := []) (extra : Option ResultRules := none)
    (names : PayloadNames := noPayloads) (regions : List RegionInput := []) (freeze := false) :
    Option (ParameterFields.Layout × PLift (UniformFields image s f sig methods limits observed
      (extra.getD noResults) names regions)) := do
  let D := Linked.declarations image
  let z ← instantiateWith image f actuals
  let views := regionInputs regions z.frame
  let inferred ← match ParameterFields.infer z.frame s f limits nested views with
    | some a => pure a
    | none => do
      guard (!observed.isEmpty)
      pure (ParameterFields.named z.frame s f)
  let inferred := {inferred with observed}
  let input := if nested then inferred.inputs f.parameters.length (headerNames s f) else headerNames s f
  let rules := extra.getD noResults
  let indexed := indexedInputs {RegisterTypes.empty with regions := views} inferred.taken
  let all := Control.linksFor z.frame {input with returns := publication rules z.frame, regions := views}
    f ((indexed.map fun i => ((i,[]),.parameter i true)) ++ ParameterFields.seed inferred.bindings)
  let base := all.filter fun entry =>
    (entry.2 matches .captured .. | .nonzero | .inspected .. | .parameter ..) ||
      extra.isSome && (entry.2 matches .returned .. | .projected ..)
  let links := (observed.map fun (key,fact) => (key,observedLink fact)) ++ base
  let nestedArgs := inferred.inputs f.parameters.length (headerNames s f)
  let slots := if extra.isSome then returnedSlots f nestedArgs rules links (fieldRequests D f links)
    else []
  let loaded := slotLinks z.frame f nestedArgs all slots
  let links := if loaded.isEmpty then links else
    loaded ++ links.filter fun entry => (loaded.lookup entry.1).isNone
  let reqs := fieldRequests D f links
  guard (!reqs.isEmpty || !observed.isEmpty || !regions.isEmpty)
  let plan := Fields.plan inferred reqs limits z.frame f links freeze
  guard (!freeze || !plan.fixed.isEmpty)
  -- Require the same permission on entry and on a replacement.
  let targets := (plan.targets.map fun (key,cap,ty) =>
    (key,cap || slots.any (fun r => r.cap && (r.owner,r.key) == key),ty)).eraseDupsBy
      fun x y => x.1 == y.1
  let plan := {plan with targets, names, regions, returnedSlots := slots, providers := if extra.isSome then all else []}
  let calls := plan.calls D f s sig methods rules
  guard (extra.isNone || !calls.published.isEmpty)
  if valid : ((Linked.entries image).map Prod.fst).Nodup ∧
      (plan.fixed.all fun c => decide (c.key ∉ inferred.taken)) = true then
    if h : (plan.layout f z.frame).valid z.frame s f = true then
      let checked : PLift (calls.Supports z) ← calls.certify z
      let start := componentStart f.parameters.length plan.bindings indexed plan.observed
      let numeric := !regions.isEmpty || !plan.fixed.isEmpty
      let hints := if numeric then Ranges.withBounds z.frame s f count {hints with links} else hints
      let search := {calls with model := if numeric then some z.frame else none}
      let proof ← checkLinked D f s search count (plan.retain s f count hints) links start
      return ⟨plan.layout f z.frame,⟨by
        unfold UniformFields
        rw [← Linked.declarations_eq valid.1]
        refine ⟨plan,rfl,rfl,rfl,rfl,⟨z,h,checked.down⟩,?_⟩
        · intro w hw
          have entry := ParameterFields.Layout.checked
            (plan.base f s sig methods rules w.frame) hw.1
          have supp := hw.2
          have body := proof.down w ⟨supp.requests,supp.views,supp.cleanups,supp.published,
            supp.keys,supp.guards,supp.captures,supp.covered,supp.indexed,supp.fixed,supp.caseReads⟩
          unfold start indexed views at body
          rw [sameRegions regions z.frame w.frame, plan.separate w.frame _ _
            (fun c mem => of_decide_eq_true (List.all_eq_true.mp valid.2 c mem))] at body
          exact ⟨entry.1,.dispatcher (.components entry.2) body⟩⟩⟩
    else none
  else none

def checkFieldsAt (image : MIR) (s : Source) (f : Language.Function) (sig : Signatures)
    (count : Nat) (methods : Methods) (hints : Control.Hints) (actuals : List Concrete)
    (limits : ParameterFields.Limits) (observed : Observations := []) (extra : Option ResultRules := none)
    (names : PayloadNames := noPayloads) (regions : List RegionInput := []) :=
  let run := fun nested freeze => checkFieldsUsing nested image s f sig count methods hints actuals limits observed extra names regions freeze
  run false false <|> run true false <|> run false true <|> run true true

theorem fields_sound {image sig count methods hints actuals limits observed extra names regions}
    (ok : (checkFieldsAt image s f sig count methods hints actuals limits observed extra names regions).isSome) :
    UniformFields image s f sig methods limits observed (extra.getD noResults) names regions := by
  obtain ⟨p,_⟩ := Option.isSome_iff_exists.mp ok
  exact p.2.down

def resultCalls (D : Declarations) (f : Language.Function) (s : Source)
    (sig : Signatures) (methods : Methods) (rules : ResultRules)
    (requests : List Positions.Supply) : Calls D f :=
  let base := imports D f (parameters s f) sig methods
  {base with
    inputs := fun z => resultInputs f s sig methods rules z.frame
    published := requests}

/-- A concrete instance witnesses the layout requirements. Every other
    substitution satisfying them uses the same sites and result rules.
    No equality of byte offsets between instantiations is assumed. -/
def UniformResults (image : MIR) (s : Source) (f : Language.Function) (sig : Signatures)
    (methods : Methods) (rules : ResultRules) : Prop :=
  let D := image.program.declarations
  ∃ links : Control.Links,
    let requests := resultRequests D f s rules links
    let admissible := fun z : Instance D f =>
      Positions.direct z.frame f = true ∧ ∀ r ∈ requests, r.valid z.frame (resultInputs f s sig methods rules z.frame)
    (∃ z, admissible z) ∧
    ∀ z, admissible z →
      WellTyped z.frame s f (.registers (resultInputs f s sig methods rules z.frame))

/-- The list of origin hints and the proposed dispatcher invariant are
    untrusted. Neither determines the requests for the result contract. -/
abbrev ResultPlan := Control.Links × CallPlan

def prepareResults (plan : Option ResultPlan) (image : MIR) (s : Source) (f : Language.Function)
    (sig : Signatures) (count : Nat) (methods : Methods) (hints : Control.Hints)
    (actuals : List Concrete) (rules : ResultRules) :
    Option (Control.Batch (UniformResults image s f sig methods rules)) := do
  let D := Linked.declarations image
  let z ← instantiateWith image f actuals
  let args := resultInputs f s sig methods rules z.frame
  let found := Control.linksFor z.frame args f
  let requests := resultRequests D f s rules found
  guard (!requests.isEmpty)
  let calls := resultCalls D f s sig methods rules requests
  if ok : (Linked.entries image).map Prod.fst |>.Nodup then
    if h : pointers D s f = true then
      let checked : PLift (calls.Supports z) ← calls.certify z
      let initial := start f.parameters.length
      let batch ← match plan with
        | none => do
          let links := found.filter fun a =>
            a.2 matches .returned .. | .projected .. | .nonzero
          let proof ← checkLinked D f s calls count hints links initial
          pure (Control.Batch.mk [] (fun _ => none) (fun _ => []) (fun _ => proof.down))
        | some (links,p) =>
          let facts := {hints with links}
          let fuel := (local_types f).length * 2 + 2
          prepare (some p) D f s calls count facts fuel [] initial f.body
      return ⟨batch.tests,batch.proposal,batch.omissions,fun done => by
        unfold UniformResults
        rw [← Linked.declarations_eq ok]
        refine ⟨found,⟨z,checked.down.covered rfl,checked.down.published⟩,?_⟩
        · intro w admissible
          have entry := parameters_sound h sig methods w
          have support : calls.Supports w := by
            refine ⟨?_,?_,rfl,admissible.2,rfl,?_,?_,fun _ => admissible.1,?_,?_,?_⟩ <;> simp [calls,resultCalls,imports,Positions.Supports]
          exact ⟨⟨entry.direct,entry.distinct,entry.parameter,entry.represented⟩,
            .dispatcher .registers (batch.finish done w support)⟩⟩
    else none
  else none

def checkResultsAt (image : MIR) (s : Source) (f : Language.Function) (sig : Signatures)
    (count : Nat) (methods : Methods) (hints : Control.Hints) (actuals : List Concrete)
    (rules : ResultRules) :
    Option (PLift (UniformResults image s f sig methods rules)) := do
  let b ← prepareResults none image s f sig count methods hints actuals rules
  if ok : b.tests.all id then return ⟨b.finish ok⟩ else none

def resultTests (plan : Option ResultPlan) (image : MIR) (s : Source) (f : Language.Function)
    (sig : Signatures) (count : Nat) (methods : Methods) (hints : Control.Hints)
    (actuals : List Concrete) (rules : ResultRules) : List Bool :=
  match prepareResults plan image s f sig count methods hints actuals rules with
  | none => [false]
  | some batch => batch.tests

theorem resultTests_sound {plan image sig count methods hints actuals rules}
    (ok : (resultTests plan image s f sig count methods hints actuals rules).all id = true) :
    UniformResults image s f sig methods rules := by
  unfold resultTests at ok
  split at ok
  · contradiction
  · rename_i batch _
    exact batch.finish ok

/-- Propose the same alternatives as ordinary linked replay. Failure
    leaves the whole-body proof available, including linear bodies. -/
def proposeResults (image : MIR) (s : Source) (f : Language.Function) (sig : Signatures)
    (count : Nat) (methods : Methods) (hints : Control.Hints) (actuals : List Concrete)
    (rules : ResultRules) : Option ResultPlan := do
  let z ← instantiateWith image f actuals
  let args := resultInputs f s sig methods rules z.frame
  let found := Control.linksFor z.frame args f
  let links := found.filter fun a =>
    a.2 matches .returned .. | .projected .. | .nonzero
  let rows := (Control.initial s f count hints).rows
  (Control.proposals links).findSome? fun suggested => do
    [false,true].findSome? fun compact => do
      let table := if compact then Control.trim s f {hints with links := suggested} rows else rows
      [false,true].findSome? fun limited => do
        let p : CallPlan := {table,limited}
        let b ← prepareResults (some (suggested,p)) image s f sig count methods hints actuals rules
        let plan := some (suggested,p.enrich b)
        guard ((resultTests plan image s f sig count methods hints actuals rules).all id)
        plan

theorem results_sound {image sig count methods hints actuals rules}
    (ok : (checkResultsAt image s f sig count methods hints actuals rules).isSome) :
    UniformResults image s f sig methods rules := by
  obtain ⟨p,_⟩ := Option.isSome_iff_exists.mp ok
  exact p.down

end Rust.Coverage.Symbolic
