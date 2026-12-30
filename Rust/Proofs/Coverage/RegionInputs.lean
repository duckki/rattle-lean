-- Local: Infer bounded reads through data and length fields of a Rattle product.
module

public import Rust.Proofs.Coverage.ScalarInputs
public import Rust.Proofs.Coverage.RangePlan
public import Rust.Proofs.BorrowSafety.Indices

@[expose] public section
namespace Scan
open Rust Rust.Coverage Rust.Translation Rust.Translation.Import Rust.References
open Rattle.Language Rattle.Sep.Statements Rattle.Denotation

/-- Rattle's indexed address supplies the element type. These are
    proposed obligations, checked against the actual instruction
    sequence, holder components, and declarations by the dispatcher. -/
structure RegionRequests where
  inputs : List (Local × Ty × Option Bool)
  results : List (Nat × Ty × Option Bool)
  cells : List (Nat × RegionCell)
  resultPaths : List (Nat × Storage.Linear.Trail) := []
  fixedCounts : List (Nat × Nat) := []
  references : List (Nat × Local × Ty) := []
  /-- Proper result components containing the published pointer slots.
      An indexed element already has a path in its region contract. -/
  referencePaths : List (Nat × Storage.Linear.Trail) := []
  owners : List (Nat × Bool × Borrow.Places.Path) := []
  parents : List (Nat × Local × Ty) := []
  /-- The slot, intermediate pointers and terminal target, in load order. -/
  chains : List (Nat × List Ty) := []

/-- Search hints for replay. They identify passes and destination
    registers, never providers, types or permissions. Each requested
    contract is reconstructed from the caller. The regular instruction
    and edge checks must still validate all accesses, including any
    for which search supplied no hint. -/
structure RegionSelection where
  indexed : Bool
  headers : Bool
  owners : Bool
  targets : List Local

def RegionRequests.selection (req : RegionRequests) : RegionSelection :=
  { indexed := !req.inputs.isEmpty || !req.results.isEmpty
    headers := !req.cells.isEmpty
    owners := !req.owners.isEmpty
    targets := req.references.filterMap fun (id,x,_) =>
      if (req.owners.lookup id).isNone then some x else none }

def RegionRequests.empty (req : RegionRequests) :=
  req.inputs.isEmpty && req.results.isEmpty && req.cells.isEmpty && req.references.isEmpty

def RegionRequests.locations (req : RegionRequests) :=
  req.cells.map fun (id,c) => (id,c.path,c.offset,c.bound.minimum)

/-- Propose full shares only for addresses that can reach a store
    through register copies or projections. The proof checks each
    actual write against the permission on its particular origin. -/
def cursorWrites (f : Function) : List Local :=
  let stores := Footprints.gather (fun st => match st with
    | .store p _ => (Storage.Linear.pointerPath p).toList.map fun (i,_) => (i,i,0)
    | _ => []) f.body
  let links := Footprints.gather (fun st => match st with
    | .assign x (.address_of p) => (Storage.Linear.pointerPath p).toList.map fun (i,_) => (i,x)
    | .assign x (.operand (.copy i)) => [(i,x)]
    | _ => []) f.body
  (Footprints.spread links links.length stores).map Prod.fst

def regionUses (xs : List (Nat × Ty × Option Bool)) :=
  (xs.eraseDupsBy (fun x y => x.1 == y.1)).map fun (i,t,_) =>
    let caps := xs.filterMap fun ((j,_,access) : Nat × Ty × Option Bool) =>
      if j == i then access else none
    (i,t,if caps.isEmpty then none else some (caps.contains true))

def cursorUses (f : Function) (positions : Bool) : List (Local × Ty × Option Bool × Local) := Id.run do
  let cursors := Footprints.gather (fun st => match st with
    | .assign _ (.address_of (.further (.deref (.copy data) t) (.copy _))) => [(data,t)]
    | _ => []) f.body
  if cursors.isEmpty then return []
  let defs := Footprints.gather Control.definitions f.body
  -- One scratch register can hold data pointers of several unrelated
  -- products, even with different element types. Propose the most
  -- recent extraction at each use. The proof checks its actual origin.
  let mut sources : List (Local × Local) := []
  let writes := cursorWrites f
  let homes := Footprints.spilled (List.range f.parameters.length) f.body
  let mut headers : List (Local × Ty × Option Bool × Local) := []
  -- A computed index may be relative to the runtime length. This only
  -- selects the provider obligation. The proof must recover the actual
  -- index and data from the same unmodified view at the use.
  let mut distances : List Local := []
  for (x,st) in defs do
    match st with
    | .assign _ (.extract (.copy i) 0 0) => sources := (x,i) :: sources
    | .assign _ (.load (.field_of (.deref (.copy a) _) 0 0)) =>
      if let some (i,_) := homes.lookup a then sources := (x,i) :: sources
    | .assign _ (.binary (.sub .strict) .usize (.copy _) _) => distances := x :: distances
    | .assign _ (.address_of (.further (.deref (.copy data) t) (.copy idx))) =>
      if let some i := sources.lookup data then
        let dynamic := positions || distances.contains idx || idx < f.parameters.length
        let access := if writes.contains x then some true else if dynamic then some false else none
        headers := (i,t,access,idx) :: headers
    | _ => pure ()
  return headers.reverse

def cursorHeaders (f : Function) (positions : Bool) :=
  (cursorUses f positions).map fun (i,t,access,_) => (i,t,access)

/-- A subslice can be passed on without indexing it locally. Recover a
    candidate element type from the stride of the byte displacement.
    The checker still proves the actual offset and the length change
    against a live header with an explicit region contract. -/
def shiftedHeaders (f : Function) : List (Local × Ty × Option Bool) := Id.run do
  let shifts := Footprints.gather (fun st => match st with
    | .assign _ (.intrinsic .offset [.copy data,.copy delta]) => [(data,delta)]
    | _ => []) f.body
  if shifts.isEmpty then return []
  let defs := Footprints.gather Control.definitions f.body
  return shifts.filterMap fun (data,delta) => do
    let .assign _ (.extract (.copy i) 0 0) ← defs.lookup data | none
    let .assign _ (.truncating_cast .usize .isize (.copy bytes)) ← defs.lookup delta | none
    let .assign _ (.binary (.mul _) .usize x y) ← defs.lookup bytes | none
    let elem ← [x,y].findSome? fun op => do
      let .copy j := op | none
      let .assign _ (.size_of t) ← defs.lookup j | none
      return t
    return (i,elem,some false)

/-- Follow projections and copies back to the proposed provider.
    At use, the live publication must have this precise component path.
    No assumption about which variant a call returns is necessary. -/
def regionProviderFrom (defs : List (Local × Statement)) (stores : List (Local × Local))
    (fuel : Nat) (i : Local) (path : Storage.Linear.Trail) : Option (Nat × Storage.Linear.Trail) := do
  let (id,trail,_) ← Control.providerPath defs stores false fuel i path []
  return (id,trail)

def regionProvider (defs : List (Local × Statement)) := regionProviderFrom defs []

def regionRequests (f : Function) (positions := false) : RegionRequests := Id.run do
  let headers := cursorHeaders f positions
  let shifts := shiftedHeaders f
  if headers.isEmpty && shifts.isEmpty then return {inputs := [], results := [], cells := []}
  let defs := Footprints.gather Control.definitions f.body
  let stores := Control.wholeStores f.body
  let inputs := fun (xs : List (Local × Ty × Option Bool)) => xs.filter fun (i,_,_) => i < f.parameters.length
  let results := fun (xs : List (Local × Ty × Option Bool)) => xs.filterMap fun (i,t) => do
    let (id,path) ← regionProviderFrom defs stores defs.length i []
    return (id,path,t)
  -- A stride is a fallback for a provider without any indexed use.
  -- Keep the existing contract when an address already identifies it.
  let combine := fun (xs ys : List (Nat × Ty × Option Bool)) => regionUses (xs ++ ys.filter fun (i,_) => (xs.lookup i).isNone)
  let direct := results headers
  let extra := results shifts
  let paths := (direct ++ extra).map fun (id,path,_) => (id,path)
  let paths := (paths.eraseDupsBy (fun a b => a.1 == b.1)).filter (fun e => !e.2.isEmpty)
  let dropPath := fun (ps : List (Nat × Storage.Linear.Trail × Ty × Option Bool)) =>
    ps.map fun (id,_,ty) => (id,ty)
  return {inputs := combine (inputs headers) (inputs shifts)
          results := combine (dropPath direct) (dropPath extra), cells := [], resultPaths := paths}

def regionIndexing (plan : SliceIndices) : ElementIndexing :=
  match plan with
  | .positions false n => .fromStart (some n)
  | .positions true n => .fromEnd (some n)
  | .ends front back => .ends front back
  | _ => .grouped

def fieldRegion (defs : List (Local × Statement)) : Nat → Local → Option Local
  | 0,_ => none
  | fuel+1,i => do
    match ← defs.lookup i with
    | .assign _ (.operand (.copy a)) => fieldRegion defs fuel a
    | .assign _ (.load p) => Symbolic.repeatedLoad defs p
    | _ => none

/-- A symbolic element is described by its binder. Supplying this
    contract grants access only via the specified parameter header or
    the immutable field with the indicated publication key. -/
def symbolicRegions (c : Caller) : List Symbolic.RegionInput :=
  let defs := Footprints.gather Control.definitions c.target.body
  let nested := (cursorHeaders c.target true).filterMap fun (i,t,access) => do
    guard (i ≥ c.target.parameters.length && access == some false)
    let key ← fieldRegion defs defs.length i
    guard (key ≥ c.target.parameters.length)
    return (key,t,access)
  (regionUses ((regionRequests c.target true).inputs ++ nested)).filterMap fun (i,t,access) => do
    let cap ← access
    let scales := defs.filterMap fun (_,st) => do
      let .assign _ (.binary (.mul .wrapping) .usize (.constant .usize n) (.copy x)) := st | none
      let .assign _ (.size_of ty) ← defs.lookup x | none
      guard (t == ty)
      return n
    return ⟨i,t,cap,regionIndexing c.root.info.indices,scales.eraseDups⟩

def symbolicRequirements (c : Caller) : RegionRequests :=
  {inputs := (symbolicRegions c).map fun r => (r.root,r.ty,some r.exclusive)
   results := [], cells := []}

/-- The exact source slot chosen by a one-sided constant pattern is
    also the slot checked by the Rattle cursor at every allowed length. -/
theorem regionIndexing_position {back side : Bool} {count i m n a : Nat}
    (selected : (SliceIndices.positions back count).elements.constant i m side = some a)
    (bound : m ≤ n) :
    (regionIndexing (.positions back count)).path n (if side then n-i else i) =
      .behind :: elementSlot a := by
  cases back <;> cases side <;> simp [SliceIndices.elements] at selected <;>
    have facts := SliceIndices.constant_position selected bound <;> simp at facts
  · simp [regionIndexing,ElementIndexing.path,ElementIndexing.slot,elementSlot,facts.2.2,
      Nat.not_le.mpr facts.1]
  · omega
  · have eq : n - (n-i) - 1 = a := by omega
    have lt : a < count := by omega
    simp [regionIndexing,ElementIndexing.path,ElementIndexing.slot,elementSlot,eq,Nat.not_le.mpr lt]

/-- The two-sided projection and the Rattle cursor use the same slot
    for every runtime length admitted by the checked lower bound. -/
theorem regionIndexing_ends {front back i m n : Nat} {side : Bool}
    (ok : Borrow.Slice.fixed front back i m side) (bound : m ≤ n)
    (valid : if side then 0 < i ∧ i ≤ n else i < n) :
    (regionIndexing (.ends front back)).path n (if side then n-i else i) =
      .behind :: elementSlot (Borrow.Slice.position front back i side) := by
  rw [regionIndexing,ElementIndexing.path,Borrow.Slice.slot_eq ok bound valid]
  rfl

theorem regionIndexing_residual {back : Bool} {count lo hi : Nat}
    (ok : SliceIndices.residual back count lo hi) :
    (regionIndexing (.positions back count)).covers lo hi := by
  cases back <;> exact ok

def headerOrigins (f : Function) (loaded : List (Local × Local × Nat)) :
    List (Local × (Local × Nat) × Nat) := Id.run do
  if loaded.isEmpty then return []
  let defs := Footprints.gather Control.definitions f.body
  let copies := Footprints.gather Footprints.copies f.body
  let mut headers := (Footprints.spread copies copies.length loaded).map fun (x,key) => (x,key,0)
  let mut lengths : List (Local × (Local × Nat) × Nat) := []
  -- Scratch registers can be used for several metadata extractions.
  -- Propose the most recent one at each reconstruction.
  for (x,st) in defs do
    let next := match st with
      | .assign _ (.operand (.copy y)) => lengths.lookup y
      | .assign _ (.extract (.copy y) 0 1) => headers.lookup y
      | .assign _ (.binary (.sub .strict) .usize (.copy y) (.constant .usize n)) =>
        (lengths.lookup y).map fun (key,cut) => (key,cut+n)
      | _ => none
    match st with
    | .assign _ (.operand (.copy y)) =>
      if let some origin := headers.lookup y then headers := (x,origin) :: headers
    | .assign _ (.construct _ 0 [_,.copy y]) =>
      if let some origin := lengths.lookup y then headers := (x,origin) :: headers
    | _ => pure ()
    lengths := lengths.filter (fun e => e.1 != x)
    if let some origin := next then lengths := (x,origin) :: lengths
  return headers
open Rust.Storage.Linear in
/-- Track an external result through projections, copies of its pointer
    and displacement. A proposal is validated separately at every use. -/
def resultSlots {D : Declarations} (F : Frame D) (defs : List (Local × Statement)) :
    List (Local × Nat × Trail × Nat) := Id.run do
  let mut ptrs : List (Local × Nat × Trail × Nat) := defs.filterMap fun (x,st) =>
    match st with
    | .call _ (.function id []) _ => some (x,id,[],0)
    | _ => none
  let steps := defs.filterMap fun (x,st) => do
    match st with
    | .assign _ (.operand (.copy y)) => return (x,y,[],0)
    | .assign _ (.extract (.copy y) k j) => return (x,y,[(k,j)],0)
    | .assign _ (.address_of p) =>
      let part ← Footprints.select F p
      return (x,part.root,[],part.offset)
    | _ => none
  for _ in [:steps.length] do
    let n := ptrs.length
    for (x,y,part,off) in steps do
      if (ptrs.lookup x).isSome then continue
      let some (id,path,k) := ptrs.lookup y | continue
      unless part.isEmpty || k == 0 do continue
      ptrs := (x,id,path ++ part,k+off) :: ptrs
    if n == ptrs.length then break
  return ptrs

/-- A fixed index suggests a lower bound on a provider. It does not
    establish any fact about the runtime length. -/
def requiredLength (defs : List (Local × Statement)) (i : Local) : Nat :=
  match defs.filter (·.1 == i) with
  | [(_, .assign _ (.operand (.constant .usize n)))] => n + 1
  | _ => 0

/-- A published pointer may select a header inside its active result.
    Keep the result trail, displacement, decoded type and lower bound
    together. Conflicting requests leave that provider unresolved. -/
def indirectCells {D : Declarations} (F : Frame D) (f : Rattle.Language.Function)
    (indexing : ElementIndexing) : List (Nat × RegionCell) := Id.run do
  let uses := cursorUses f true
  if uses.isEmpty then return []
  let defs := Footprints.gather Control.definitions f.body
  let ptrs := resultSlots F defs
  let loads := defs.filterMap fun (x,st) => do
    let .assign _ (.load p) := st | none
    let part ← Footprints.select F p
    let (_,_,k) ← ptrs.lookup part.root
    return (x,(part.root,k+part.offset),part.ty)
  let origins := headerOrigins f (loads.map fun (x,key,_) => (x,key))
  let cells := uses.filterMap fun (i,t,access,idx) => do
    guard (access != some true)
    let ((root,off),cut) ← origins.lookup i
    let (id,path,_) ← ptrs.lookup root
    let (_,_,ty) ← loads.find? fun (_,key,_) => key == (root,off)
    let elem ← concrete (context_for F) t
    let lower := requiredLength defs idx
    guard (lower + cut < address_space D.target)
    let view : RegionView := ⟨[(0,0)],[(0,1)],elem,some false,indexing,none,[]⟩
    return (id, (⟨path,off,ty,view,.atLeast (lower+cut)⟩ : RegionCell))
  let entries := (cells.map Prod.fst).eraseDups
  return entries.filterMap fun id => do
    let first ← cells.lookup id
    let more := cells.filter (·.1 == id)
    guard (more.all fun (_,cell) => decide ({cell with bound := first.bound} = first))
    let minimum := more.foldl (fun n (_,c) => max n c.bound.minimum) 0
    return (id,{first with bound := .atLeast minimum})

/-- Trace a loaded pointer through copies and aggregate fields. The
    actual load and the subsequent use must both check in the caller. -/
def pointerPlace (defs : List (Local × Statement)) : Nat → Local → Storage.Linear.Trail → Option Place
  | 0,_,_ => none
  | fuel+1,i,path => do
    match ← defs.lookup i with
    | .assign _ (.load p) =>
      guard path.isEmpty
      return p
    | .assign _ (.operand (.copy j)) => pointerPlace defs fuel j path
    | .assign _ (.extract (.copy j) k field) => pointerPlace defs fuel j ((k,field) :: path)
    | .assign _ (.construct _ tag ops) =>
      let (k,field) :: trail := path | none
      guard (k == tag)
      let .copy j ← ops[field]? | none
      pointerPlace defs fuel j trail
    | _ => none

/-- The provider protects a pointer at its returned address. Field
    projections can select that pointer only if the concrete layout
    places a non-null cell at byte zero. -/
def pointerSlot {D : Declarations} (F : Frame D) (p : Place) : Option (Footprints.Selection F p) := do
  let part ← Footprints.select F p
  guard (part.offset == 0)
  let .scalar .non_null := part.ty | none
  return part

/-- The proposed slot must correspond to a declared reference at this
    very component. A thread-local provider must independently protect
    the slot and target. No lifetime extension is inferred. -/
def referenceProvider (c : Caller) (id : Nat) (path : Storage.Linear.Trail) (parent : Ty) : Bool :=
  if path.isEmpty then
    c.constants.any (fun d => d.entry == id && d.pointee.any (·.2 == parent)) ||
    c.imports.any (fun d => d.entry == id &&
      (d.pointee.any (·.2 == parent) ||
        (parent == .non_null && d.exclusiveResult.any (·.2 == parent)))) ||
    c.threads.any (fun (d,_) => d.entry == id && !d.mutable && parent == .non_null)
  else
    ((resultViews c).lookup id).any fun fields =>
      fields.any fun (p,_,t,full) => p == path && t == parent && !full

/-- A projection within one allocation constrains the type of its
    enclosing object. This supplies no offset, active tag or index
    evidence. Each of those is checked at the actual access. -/
def requestedObject : Place → Option (Local × Ty)
  | .deref (.copy i) t => some (i,t)
  | .field_of p .. | .element_of p _ => requestedObject p
  | _ => none

/-- Follow the uses of a pointer read from a returned component.
    Propose a target contract only for a single agreed slot, with a
    consistent pointee type across the caller's uses. The contract
    remains a separate premise on the provider in every frame. -/
def slotTargets (c : Caller) : List (Nat × Storage.Linear.Trail × Ty × Bool) := Id.run do
  let views := resultViews c
  if views.isEmpty then return []
  let steps := Footprints.gather Control.definitions c.target.body
  let fuel := steps.length + 1
  let mut defs : List (Local × Statement) := []
  let mut targets := []
  for (x,st) in steps do
    let prior := defs
    defs := (x,st) :: prior
    let some p := (match st with
      | .assign _ (.load p) | .assign _ (.variant_at p) | .assign _ (.address_of p) => some p
      | _ => none) | continue
    let some (i,t) := requestedObject p | continue
    let some (.deref (.copy base) .non_null) := pointerPlace prior fuel i [] | continue
    let some (id,path) := regionProvider prior fuel base [] | continue
    let some [(trail,_,.non_null,cap)] := views.lookup id | continue
    if trail == path then targets := (id,path,t,cap) :: targets
  return targets.eraseDups.filter fun (id,_,t,_) =>
    targets.all fun (other,_,u,_) => other != id || t == u

def slotRules (c : Caller) : Symbolic.ResultRules :=
  let targets := slotTargets c
  fun id => match targets.lookup id with
    | some (path,t,cap) => some (.pointer t cap path)
    | none => publishedRules c true id

/-- A second access can require a shared target for a pointer supplied
    by a direct return, one of its active components, or an element of
    a returned slice. Tag queries and address formation constrain the
    same type as loads. Disagreeing uses supply no proposal. -/
def referenceTargets {D : Declarations} (F : Frame D) (c : Caller) (req : RegionRequests)
    (pick : Option RegionSelection := none) : List (Nat × Storage.Linear.Trail × Local × Ty) := Id.run do
  let steps := Footprints.gather Control.definitions c.target.body
  let fuel := steps.length + 1
  let mut defs := []
  let mut refs := []
  for (x,st) in steps do
    let prior : List (Local × Statement) := defs
    defs := (x,st) :: prior
    if pick.any (fun p => !p.targets.contains x) then continue
    let some p := (match st with
      | .assign _ (.load p) | .assign _ (.variant_at p) | .assign _ (.address_of p) => some p
      | _ => none) | continue
    let some (i,t) := requestedObject p | continue
    let some slot := pointerPlace prior fuel i [] | continue
    let some part := pointerSlot F slot | continue
    let base := part.root
    if let some (id,path) := regionProvider prior fuel base [] then
      let some (_,parent,_) := Symbolic.Positions.name slot | continue
      if referenceProvider c id path parent && (req.results.lookup id).isNone then
        refs := (id,path,x,t) :: refs
      continue
    let .deref _ .non_null := slot | continue
    let some (.assign _ (.address_of (.further (.deref (.copy data) .non_null) _))) := prior.lookup base | continue
    let some (id,path) := regionProvider prior fuel data [] | continue
    unless path == (req.resultPaths.lookup id).getD [] ++ [(0,0)] do continue
    let some (.non_null,cap) := req.results.lookup id | continue
    if cap != some true then refs := (id,[],x,t) :: refs
  let good := refs.filter fun (id,path,_,t) =>
    (req.cells.lookup id).isNone && refs.all fun (j,pre,_,u) => id != j || (path == pre && t == u)
  return good.reverse.eraseDupsBy (fun a b => a.1 == b.1)

def withReferences {D : Declarations} (F : Frame D) (c : Caller) (req : RegionRequests)
    (pick : Option RegionSelection := none) : RegionRequests :=
  if pick.any (·.targets.isEmpty) then req else
  let refs := referenceTargets F c req pick
  if refs.isEmpty then req else
    {req with
      references := refs.map fun (id,_,r) => (id,r)
      referencePaths := refs.filterMap fun (id,path,_) => if path.isEmpty then none else some (id,path)
      results := req.results.map fun (id,t,cap) =>
        (id,t,if (refs.lookup id).isSome then some false else cap)}

/-- A protected slot can itself be the first field of a published
    product. Follow the pointer to all its target uses, including field
    projections. The declared owner supplies the payload name. Neither
    the offset nor the name supplies the provider's target permission. -/
def ownerReferences {D : Declarations} (F : Frame D) (c : Caller) (m : Rust.MIR.Function)
    (req : RegionRequests) : RegionRequests := Id.run do
  let f := c.target
  let defs := Footprints.gather Control.definitions f.body
  let uses := Footprints.gather (fun st => match st with
    | .assign _ (.load p) | .assign _ (.address_of p) => [(p,false)]
    | .store p _ => [(p,true)]
    | _ => []) f.body
  let targets := uses.filterMap fun (p,write) => do
    let (i,t) ← requestedObject p
    let slot ← pointerPlace defs (defs.length+1) i []
    let part ← pointerSlot F slot
    return (part.root,part.path,i,t,write)
  if targets.isEmpty then return req
  let base := {declaredFootprints F m c with returns := resultRules c true F}
  let links := Control.linksFor F (withCalls base (importedSignature c F)) f
  -- Several registers may reload the same owner field on distinct
  -- edges. Group their uses by the actual place. The link analysis
  -- must still establish the right publication at every such load.
  let reloads := links.filterMap fun ((i,trail),ref) => do
    guard (trail.isEmpty && (ref matches .stored ..))
    return (← pointerPlace defs (defs.length+1) i [],ref)
  -- A reload can be separated from its store by a branch. Use a
  -- publication at that same stack address as a candidate. The actual
  -- load still needs a live slot link on every incoming edge.
  let stored := Footprints.gather (fun st => match st with
    | .store p (.copy y) => [(p,y)]
    | _ => []) f.body
  let reloads := reloads ++ stored.filterMap fun (p,y) => do
    let ref ← links.lookup (y,[])
    let part ← Products.select F p
    let .scalar .non_null := part.child | none
    guard (ref.outside part.root)
    let name := ref.detached.inSlot base part.root part.offset part.root part.path
    guard (name matches .stored ..)
    return (p,name)
  let reloaded := fun root => do
    let load ← pointerPlace defs (defs.length+1) root []
    let ref ← reloads.lookup load
    guard (reloads.all fun (p,v) => p != load || v == ref)
    pure ref
  let candidates := targets.filterMap fun (root,path,i,t,write) => do
    let .stored id [] home (owner,pre) ← reloaded root | none
    guard (home == owner && (req.cells.lookup id).isNone && (req.results.lookup id).isNone &&
      (req.references.lookup id).isNone && c.imports.any fun d => d.entry == id && d.assembly.isNone && d.allocator.isNone)
    let .behind :: tail := path | none
    let suffix ← parameterPayload m owner (pre ++ tail)
    return (id,i,t,write,suffix)
  let good := candidates.filterMap fun (id,i,t,_,suffix) => do
    guard (candidates.all fun (j,_,u,_,p) => id != j || (t == u && suffix == p))
    let full := candidates.any fun (j,_,_,w,_) => id == j && w
    return (id,(i,t),(full,suffix))
  let good := good.eraseDupsBy fun a b => a.1 == b.1
  if good.isEmpty then return req
  -- A separate access to the enclosing cell needs an additional read
  -- share. Do not infer it from the slot, or from the target permission.
  let parents := uses.filterMap fun (p,write) => do
    guard (!write)
    let (root,t,_) ← Symbolic.Positions.name p
    let .stored id [] .. ← reloaded root | none
    guard ((good.lookup id).isSome)
    let part ← Footprints.select F p
    guard (part.offset ≠ 0 ∨ part.ty ≠ .scalar .non_null)
    return (id,root,t)
  let parents := parents.filter fun (id,_,t) => parents.all fun (j,_,u) => id != j || t == u
  return {req with
    references := req.references ++ good.map fun (id,r,_) => (id,r)
    owners := good.map fun (id,_,o) => (id,o)
    parents := parents.eraseDupsBy fun a b => a.1 == b.1}

/-- Follow copies and dereferences from a published slot. This proposes
    read-only views at successive pointer depths. Reaching definitions
    and the typed segment still check every use on its actual path. -/
def readChain (steps : List Statement) (seed : Local) (owner : Bool) : Option (List Ty) := do
  let mut live : List (Local × Nat) := []
  let mut demands : List (Nat × Ty) := [(0,.non_null),(1,.non_null)]
  let mut deepest := 1
  for st in steps do
    if let .store place _ := st then
      if let some (i,_) := requestedObject place then
        guard ((live.lookup i).isNone)
    let [(x,_)] := Control.definitions st | continue
    let use := match st with
      | .assign _ (.load p) | .assign _ (.variant_at p) | .assign _ (.address_of p) =>
        requestedObject p
      | _ => none
    if let some (i,t) := use then
      if let some depth := live.lookup i then
        guard ((demands.lookup depth).all (· == t))
        demands := (depth,t) :: demands
        deepest := max deepest depth
    let next := if x == seed && owner then some 1 else match st with
      | .assign _ (.operand (.copy i)) => live.lookup i
      | .assign _ (.load (.deref (.copy i) .non_null)) =>
        if x == seed then some 2 else (live.lookup i).map Nat.succ
      | _ => none
    live := (next.toList.map (x,·)) ++ live.filter (·.1 != x)
  guard (deepest > 1)
  (List.range (deepest+1)).mapM fun n => demands.lookup n

def withChains (f : Function) (req : RegionRequests) : RegionRequests := Id.run do
  if !req.references.any (fun (_,_,ty) => ty == .non_null) then return req
  let steps := Footprints.gather (fun st => [st]) f.body
  let chains := req.references.filterMap fun (id,seed,ty) => do
    let owner := req.owners.lookup id
    guard (ty == .non_null && !(owner.any Prod.fst) && (req.parents.lookup id).isNone &&
      (req.results.lookup id).isNone && (req.cells.lookup id).isNone)
    return (id,← readChain steps seed owner.isSome)
  return {req with chains}

/-- A slice header may be assembled locally from a returned array
    pointer. Use the provider's array size, never the length supplied
    by the caller, as the proposed count. The header proof checks the
    latter independently. Only request elements of the declared type. -/
def withArrays {D : Declarations} (F : Frame D) (c : Caller) (req : RegionRequests) :
    RegionRequests := Id.run do
  let f := c.target
  let headers := regionUses (cursorHeaders f true ++ shiftedHeaders f)
  if headers.isEmpty then return req
  let defs := Footprints.gather Control.definitions f.body
  let arrays := defs.filterMap fun (x,st) => do
    let .assign _ (.construct _ 0 [.copy ptr,_]) := st | none
    let (t,access) ← headers.lookup x
    let (id,[]) ← regionProvider defs defs.length ptr [] | none
    guard ((req.results.lookup id).isNone && access != some true)
    let .readable (.array_of elem n) false := resultRules c true F ⟨id,[]⟩ | none
    -- Concrete's derived BEq is opaque to kernel replay.
    guard (concrete (context_for F) t = some elem)
    return (id,t,n)
  let arrays := arrays.eraseDupsBy fun a b => a.1 == b.1
  return {req with
    results := req.results ++ arrays.map fun (id,t,_) => (id,t,some false)
    fixedCounts := arrays.map fun (id,_,n) => (id,n)}

def callerRegions (c : Caller) (pick : Option RegionSelection := none) : RegionRequests := Id.run do
  let f := c.target
  let indexing := regionIndexing c.root.info.indices
  let req := if pick.all (·.indexed) then regionRequests f (indexing != .grouped)
    else {inputs := [],results := [],cells := []}
  let header := pick.all (·.headers) && (cursorHeaders f true).any fun (i,_) => i ≥ f.parameters.length
  let m := c.root.crate[0]?
  let owner := pick.all (·.owners) && !c.imports.isEmpty && m.any fun m => m.types.any (· matches .boxed _ | .borrowAllocated ..)
  let D := Linked.declarations c.image
  let some env := instantiate D f.generics [] | return req
  let some result := concrete_type D.target env f.result | return req
  let F := Linked.frame c.image f env result
  let req := if pick.all (·.indexed) then withArrays F c req else req
  let req := withReferences F c req pick
  if !header && !owner then return withChains f req
  let cells := if !header then [] else (indirectCells F f indexing).filter fun (id,cell) =>
    (req.results.lookup id).isNone &&
      (c.constants.any (fun d => d.entry == id && d.exclusive.isNone) ||
        c.imports.any (fun d => d.entry == id && d.assembly.isNone && d.allocator.isNone &&
          (!d.reporting || cell.path.head? == some (1,0))))
  let req := {req with
    cells
    references := req.references.filter fun e => (cells.lookup e.1).isNone
    referencePaths := req.referencePaths.filter fun e => (cells.lookup e.1).isNone}
  if let some body := m then
    if owner then return withChains f (ownerReferences F c body req)
  return withChains f req

/-- A protected header or fixed array publication replaces the
    ordinary read share at that entry. -/
def RegionRequests.ordinaryCell (req : RegionRequests) (id : Nat) :=
  (req.cells.lookup id).isNone && (req.fixedCounts.lookup id).isNone

def RegionRequests.shared (req : RegionRequests) (c : Caller) (returned : Bool) :=
  (sharedCells c returned).filter fun (id,_) => req.ordinaryCell id

/-- Each result has its own root above the input graph keys. Reachability
    binds each edge to the pointer actually read from the preceding cell. -/
def RegionRequests.readChains {D : Declarations} (req : RegionRequests) (F : Frame D)
    (base : RegisterTypes) : List (Nat × Nat) × ReadGraph := Id.run do
  let mut graph := base.readGraph
  let mut next := (base.roots ++ graph.map Prod.fst).foldl max F.locals.length + 1
  let mut starts := []
  for (id,types) in req.chains do
    let some cells := types.mapM (concrete (context_for F)) | continue
    if cells.isEmpty then continue
    starts := (id,next) :: starts
    for (ty,j) in cells.zipIdx do
      let edges := if j+1 < cells.length then [([],next+1)] else []
      graph := (next,[{ty,edges}]) :: graph
      next := next+1
  return (starts,graph)

/-- An indexed result specifies its own footprint. Other callees can
    independently supply storage or field views to the same caller. -/
def RegionRequests.contracts {D : Declarations} (req : RegionRequests)
    (F : Frame D) (c : Caller) (m : Rust.MIR.Function) (returned := false) : RegisterTypes :=
  let view := fun (t,access) => (concrete (context_for F) t).map fun elem =>
    (⟨[(0,0)],[(0,1)],elem,access,regionIndexing c.root.info.indices,none,[]⟩ : RegionView)
  let refs := req.references.filterMap fun (id,_,ty) => (concrete (context_for F) ty).map (id,·)
  let regions := req.inputs.filterMap fun (i,t) => (view t).map (i,·)
  let derived := req.cells.zipIdx.map fun ((_,cell),j) => (c.target.parameters.length+j,cell.view)
  let arrays := req.fixedCounts.zipIdx.filterMap fun ((id,_),j) => do
    let r ← (req.results.lookup id).bind view
    let header := {r with referent := (refs.lookup id).map (id,·)}
    return (c.target.parameters.length+derived.length+j,header)
  let base := declaredFootprints F m c
  let (starts,graph) := req.readChains F base
  {base with
    readGraph := graph
    regions := regions ++ derived ++ arrays
    contents := fun a id =>
      if a == F.locals.length then (req.owners.lookup id).map Prod.snd else base.contents a id
    nested := fun a id =>
      if a == F.locals.length then
        (refs.lookup id).map fun t => ((req.owners.lookup id).any Prod.fst,t)
      else base.nested a id
    returns := fun id =>
      match id.generic_args,(req.results.lookup id.id).bind view,req.cells.lookup id.id with
      | [],some r,_ =>
        let r := {r with referent := (refs.lookup id.id).map (id.id,·)}
        .indexed (Storage.Linear.regionAt ((req.resultPaths.lookup id.id).getD []) r)
          (req.fixedCounts.lookup id.id)
      | [],none,some cell =>
        match resultRules c returned F id with
        | .value | .readable _ false => .indirect cell
        | other => other
      | [],none,none =>
        match refs.lookup id.id with
        | some t =>
          let parent := (req.parents.lookup id.id).bind fun (_,ty) => concrete (context_for F) ty
          let path := (req.referencePaths.lookup id.id).getD []
          match starts.lookup id.id with
          | some root => .graph graph root path
          | none => .pointer t ((req.owners.lookup id.id).any Prod.fst) parent path
        | none => resultRules c returned F id
      | _,_,_ => resultRules c returned F id}

/-- Indexed returns and ordinary result views can occur in the same
    body. Try the same path-dependent origins as ordinary calls while
    keeping all links used by the range calculation. -/
def regionOrigins (args : RegisterTypes) (f : Rattle.Language.Function) (links : Control.Links) :
    List Bool :=
  if !args.readGraph.isEmpty then [true,false]
  else if (Control.originPlans args f links).any Prod.snd then [false,true] else [false]

/-- Propose positions whose element tags could be tested twice.
    Each actual cursor must justify its position from the live header.
    These syntactic suggestions do not establish any index equation. -/
def requestedPositions (f : Function) (i : Local) : List ElementPosition := Id.run do
  let defs := Footprints.gather Control.definitions f.body
  let uses := cursorUses f true
  let positions := uses.filterMap fun (a,_,_,idx) => do
    guard (a = i)
    match ← defs.lookup idx with
    | .assign _ (.operand (.constant .usize n)) => some (ElementPosition.front n)
    | .assign _ (.binary (.sub .strict) .usize _ (.constant .usize d)) => some (.back d)
    | _ => none
  return positions.eraseDups

/-- Refine only read-only input regions. Enumerate all possible root
    tags independently at each position. No case can be omitted to
    satisfy the search limit or to make a failing proof go through. -/
def elementCases (D : Declarations) (f : Function) (args : RegisterTypes)
    (limit := 32) : Option (List RegisterTypes) := do
  let mut cases := [args]
  for (i,r) in args.regions do
    unless i < f.parameters.length && r.elementAccess == some false &&
        r.referent.isNone && r.tags.isEmpty do continue
    let some vs := variants_of D r.element | continue
    unless vs.length > 1 do continue
    let positions := requestedPositions f i
    for pos in positions do
      guard (cases.length * vs.length ≤ limit)
      cases := cases.flatMap fun a => (List.range vs.length).map fun k =>
        {a with regions := a.regions.map fun (j,view) =>
          (j,if j = i then {view with tags := (pos,[],k) :: view.tags} else view)}
  guard (1 < cases.length)
  return cases

/-- An entry family is a nonempty collection of proofs with the same
    arguments. Keep each check separate for kernel replay. The first
    test rejects a failed proposal, even if it produced no cases. -/
def familyTests {D : Declarations} {F : Frame D} {s : Borrow.Flow.Source} {f : Function}
    (taken : List Local) (cases : List (Option (ParameterFields.MemberProof F s f))) : List Bool :=
  (!cases.isEmpty) :: cases.map fun x => x.any fun p => decide (p.1.taken = taken)

theorem familyTests_sound {D : Declarations} {F : Frame D} {s : Borrow.Flow.Source} {f : Function}
    {taken} {cases : List (Option (ParameterFields.MemberProof F s f))}
    (ok : (familyTests taken cases).all id = true) :
    ∃ inputs, WellTyped F s f inputs := by
  cases cases with
  | nil => contradiction
  | cons first rest =>
    cases first with
    | none => contradiction
    | some p =>
      simp only [familyTests,List.all_cons,List.map_cons,Bool.and_eq_true,id_eq,Option.any_some,
        decide_eq_true_eq,List.all_map,List.all_eq_true,Function.comp_apply] at ok
      have same : ∀ q ∈ rest.filterMap id, q.1.taken = p.1.taken := by
        intro q h
        obtain ⟨x,mem,rfl⟩ := List.mem_filterMap.mp h
        exact (of_decide_eq_true (ok.2.2 _ mem)).trans ok.2.1.symm
      have complete : (ParameterFields.family (p :: rest.filterMap id)).isSome = true := by
        simpa [ParameterFields.family] using same
      obtain ⟨⟨_,proof⟩,_⟩ := Option.isSome_iff_exists.mp complete
      exact ⟨_,proof.down⟩

/-- Stabilizing a tag is an explicit provider obligation. For each
    entry record whether the tag is reached through a pointer slot and
    the number of possible variants. The choice is local to a member
    of the input family. Distinct entries choose independently. -/
abbrev StableTags := List (Nat × Bool × Nat)

namespace StableTags

def target : ResultRule → Option (Concrete × Bool × Storage.Linear.Trail)
  | .pointer t false none path => some (t,true,path)
  | rule => (ResultCases.target rule).map fun (p,t,_) => (t,false,p)

/-- Trace the enclosing pointer through copies, products and slot
    reloads. This filters the proposed obligations. It never substitutes
    for the publication and active-field checks at each use. -/
def loadedFrom (defs : List (Local × Statement)) (stores : List (Place × Local))
    (i : Local) : List (Nat × Bool × Storage.Linear.Trail) := Id.run do
  let fuel := defs.length + 1
  let some slot := pointerPlace defs fuel i [] | return []
  let some (r,trail) := Control.componentPath slot | return []
  let through := (regionProvider defs fuel r []).toList.map fun (id,path) => (id,true,path)
  let saved := stores.filterMap fun (p,y) => do
    let (a,pre) ← Control.componentPath p
    guard (a == r && pre.isPrefixOf trail)
    let (id,path) ← regionProvider defs fuel y (trail.drop pre.length)
    return (id,false,path)
  return through ++ saved

/-- Search only for tags the caller examines. Do not propose a stable
    value for unrelated invocations. In addition to one call site,
    allow repeated reads through the same source places. This check
    alone establishes no stability or purity property of the provider. -/
def candidates {D : Declarations} (F : Frame D) (f : Function) (args : RegisterTypes) :
    StableTags := Id.run do
  let reads := Footprints.gather (fun st => match st with
    | .assign _ (.variant_at p) => [p]
    | _ => []) f.body
  if reads.isEmpty then return []
  let defs := Footprints.gather Control.definitions f.body
  let stores := Footprints.gather (fun st => match st with
    | .store p (.copy i) => [(p,i)]
    | _ => []) f.body
  let seen := reads.flatMap fun p => Id.run do
    let some (i,[]) := Control.componentPath p | return []
    let some part := Footprints.select F p | return []
    return (loadedFrom defs stores i).map fun src => (src,part.ty)
  let calls := defs.filterMap fun (_,st) => match st with
    | .call _ (.function id []) ops => some (id,ops)
    | _ => none
  let place := fun op => do
    let .copy i := op | none
    let .assign _ (.address_of p) ← defs.lookup i | none
    return p
  return calls.map Prod.fst |>.eraseDups |>.filterMap fun id => do
    let (t,indirect,path) ← target (args.returns ⟨id,[]⟩)
    guard (seen.any fun (src,u) => src == (id,indirect,path) && decide (u = t))
    let vs ← variants_of D t
    guard (1 < vs.length)
    let first :: rest := calls.filterMap (fun (j,ops) => if j == id then some ops else none) | none
    unless rest.isEmpty do
      guard (indirect && !first.isEmpty)
      let ps ← first.mapM place
      guard (rest.all fun ops => ops.mapM place == some ps)
    return (id,indirect,vs.length)

/-- Specialize the exact same publication in each member. The indirect
    case protects both the slot and the pointer actually read from it.
    Extending the graph must preserve every earlier edge and root. -/
def choose (args : RegisterTypes) (id : Nat) (indirect : Bool) (k : Nat) : Option RegisterTypes := do
  let source := args.returns ⟨id,[]⟩
  let (graph,rule) ← if indirect then do
      let .pointer t false none trail := source | none
      let root := (args.roots ++ args.readGraph.map Prod.fst).foldl max 0 + 1
      let graph : ReadGraph := (root,[{ty := .scalar .non_null,edges := [([],root+1)]}]) ::
        (root+1,[{ty := t,tags := [([],k)]}]) :: args.readGraph
      pure (graph,ResultRule.graph graph root trail)
    else do
      let (trail,t,cap) ← ResultCases.target source
      pure (args.readGraph,ResultRule.refined ⟨0,t,none,[([],k)],[]⟩ cap trail)
  let returns := fun callee : Callee =>
    if callee.id == id && callee.generic_args.isEmpty then rule else
    match args.returns callee with
    | .graph _ key trail => .graph graph key trail
    | other => other
  return {args with readGraph := graph, returns}

/-- Bound the entire Cartesian product before checking it. A search
    limit cannot truncate a provider's set of alternatives. -/
def expand (sites : StableTags) (args : RegisterTypes) (limit := 32) :
    Option (List RegisterTypes) := do
  guard (!sites.isEmpty)
  let mut cases := [args]
  for (id,indirect,n) in sites do
    guard (1 < n && cases.length * n ≤ limit)
    let rows ← cases.mapM fun a => (List.range n).mapM (choose a id indirect)
    cases := rows.flatten
  return cases

end StableTags

def stableTags (c : Caller) (m : Rust.MIR.Function) : StableTags := Id.run do
  let D := Linked.declarations c.image
  let some env := instantiate D c.target.generics [] | return []
  let some result := concrete_type D.target env c.target.result | return []
  let F := Linked.frame c.image c.target env result
  StableTags.candidates F c.target ((callerRegions c).contracts F c m true)

def variantTests (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source)
    (hints : Control.Hints := {}) (returned := false) (stable := false) : List Bool :=
  let req := callerRegions c
  Linked.frameTests c.image c.target fun F =>
    let sig := importedSignature c F
    let args := req.contracts F c m returned
    let n := m.body.basicBlocks.size
    let links := Control.linksFor F (withCalls args sig) c.target
    -- Follow the saved input when its components have a stack home.
    let spills := Footprints.spilled (args.regions.map Prod.fst) c.target.body
    let h := Ranges.withBounds F s c.target n
      {hints with links,trackOrigins := hints.trackOrigins || !spills.isEmpty}
    let layout := ParameterFields.infer F s c.target (regions := args.regions)
    let layout := if stable then layout <|> some {slots := [],bindings := [],cells := []} else layout
    let choices := if stable then (StableTags.candidates F c.target args).expand args
      else elementCases (Linked.declarations c.image) c.target args
    let h := {h with trackOrigins := h.trackOrigins || stable}
    match layout,choices with
    | some layout,some cases =>
      familyTests layout.taken (cases.map fun a =>
        ParameterFields.certifyLayout F s c.target a sig n h layout)
    | _,_ => [false]

theorem variantTests_sound {c m s hints returned stable}
    (ok : (variantTests c m s hints returned stable).all id = true) : Linked.Typed c.image c.target s := by
  unfold variantTests at ok
  apply Linked.checkFrame_sound (Linked.frameTests_sound ok)
  intro F parts
  dsimp only at parts
  split at parts <;> try contradiction
  exact familyTests_sound parts

abbrev elementTests (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source)
    (hints : Control.Hints := {}) (returned := false) := variantTests c m s hints returned false

theorem elementTests_sound {c m s hints returned}
    (ok : (elementTests c m s hints returned).all id = true) : Linked.Typed c.image c.target s :=
  variantTests_sound ok

def regionCheck (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source)
    (hints : Control.Hints := {}) (returned := false) : Bool :=
  let req := callerRegions c
  !req.empty &&
    Linked.checkFrame c.image c.target fun F =>
      let sig := importedSignature c F
      let args := req.contracts F c m returned
      let n := m.body.basicBlocks.size
      let links := Control.linksFor F (withCalls args sig) c.target
      -- Follow the saved input when its components have a stack home.
      let spills := Footprints.spilled (args.regions.map Prod.fst) c.target.body
      let h := Ranges.withBounds F s c.target n
        {hints with links,trackOrigins := hints.trackOrigins || !spills.isEmpty}
      let calls := signatures args sig
      (req.inputs.isEmpty &&
        (regionOrigins (withCalls args sig) c.target links).any fun track =>
          let proposal := {h with trackOrigins := h.trackOrigins || track}
          Control.check F s c.target calls n proposal ||
            Control.check F s c.target calls n (Control.compact s c.target n proposal)) ||
      ((ParameterFields.infer F s c.target (regions := args.regions)).bind fun layout =>
        ParameterFields.certifyLayout F s c.target args sig n h layout).isSome

theorem regionCheck_sound {c m s hints returned} (ok : regionCheck c m s hints returned) :
    Linked.Typed c.image c.target s := by
  apply Linked.checkFrame_sound (Bool.and_eq_true_iff.mp ok).2
  intro F parts
  rcases Bool.or_eq_true_iff.mp parts with direct | fields
  · obtain ⟨_,_,ok⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp direct).2
    rcases Bool.or_eq_true_iff.mp ok with full | compact
    · exact ⟨_,Control.sound full⟩
    · exact ⟨_,Control.sound compact⟩
  · obtain ⟨⟨_,proof⟩,_⟩ := Option.isSome_iff_exists.mp fields
    exact ⟨_,proof.down⟩

/-- An immutable pointer slot can protect a header loaded before or
    after testing its length. Use the holder and byte offset, so two
    independently loaded headers do not share a bound. -/
structure HeaderRequest where
  holder : Local
  offset : Nat
  element : Concrete
  deriving DecidableEq

structure HeaderPlan where
  layout : ParameterFields.Layout
  requests : List HeaderRequest
  cutoff : Nat
  derived : List (Local × (Local × Nat) × Nat) := []

def HeaderPlan.locations (plan : HeaderPlan) :=
  plan.requests.map fun r =>
    let (i,path) := plan.layout.slot r.holder
    (i,path,r.offset,plan.cutoff)

/-- The cut is a search hint. Check every smaller length and the
    remaining interval, for every combination of protected slots. -/
def headerCut (f : Function) : Nat :=
  (Footprints.gather (fun st => match st with
    | .assign _ (.binary op .usize _ (.constant .usize n)) =>
      if compareOp op then [Ranges.cutoff op n] else []
    | _ => []) f.body).foldl max 1

def headerPlan (c : Caller) (s : Borrow.Flow.Source) : Option HeaderPlan := do
  let f := c.target
  let uses := cursorHeaders f true
  guard (uses.any fun (i,_,_) => i ≥ f.parameters.length)
  let D := Linked.declarations c.image
  let env ← instantiate D f.generics []
  let result ← concrete_type D.target env f.result
  let F := Linked.frame c.image f env result
  let layout ← ParameterFields.infer F s f (nested := true)
  let args := layout.inputs f.parameters.length .empty
  let links := Control.linksFor F args f (ParameterFields.seed layout.bindings)
  let loads := Footprints.gather (fun st => match st with
    | .assign x (.load p) => (do
      let part ← Footprints.select F p
      let .captured a d ← links.lookup (part.root,[]) | none
      guard (part.offset = 0 ∧ layout.targets.lookup (a,d) = some (false,part.ty))
      return (x,a,d)).toList
    | _ => []) f.body
  let headers := headerOrigins f loads
  let slots ← uses.mapM fun (i,t,access) => do
    guard (access != some true)
    let ((a,d),_) ← headers.lookup i
    let elem ← concrete (context_for F) t
    return (⟨a,d,elem⟩ : HeaderRequest)
  let requests : List HeaderRequest := slots.eraseDupsBy fun x y => decide (x = y)
  guard (!requests.isEmpty)
  let keys : List (Nat × Nat) := requests.map fun r => (r.holder,r.offset)
  guard (keys.eraseDups.length == keys.length)
  let derived := uses.filterMap fun (i,_) => do
    let (key,cut) ← headers.lookup i
    guard (0 < cut)
    return (i,key,cut)
  let removed := derived.foldl (fun n (_,_,cut) => max n cut) 0
  return ⟨layout,requests,headerCut f + removed,derived.eraseDups⟩

open Storage.Linear in
def HeaderPlan.cases (plan : HeaderPlan) (base : RegisterTypes) (n : Nat)
    (indexing : ElementIndexing) (limit : Nat := 32) : Option (List RegisterTypes) := do
  guard (!plan.requests.isEmpty)
  let mut inputs := [base]
  for req in plan.requests, j in [:plan.requests.length] do
    guard (inputs.length * (plan.cutoff + 1) ≤ limit)
    let bounds := (List.range plan.cutoff).map Distance.exact ++ [.atLeast plan.cutoff]
    let key := (req.holder,req.offset)
    let view : RegionView := ⟨[(0,0)],[(0,1)],req.element,some false,indexing,none,[]⟩
    inputs := inputs.flatMap fun a => bounds.map fun bound =>
      {a with regions := (n+j,view) :: a.regions,
              headers := (key,⟨n+j,view.length,bound⟩) :: a.headers}
  return inputs

/-- Incoming edges must establish both the publication and the
    reduced length before the dispatcher can use a derived header. -/
def HeaderPlan.hints (plan : HeaderPlan) (D : Declarations) (args : RegisterTypes)
    (h : Control.Hints) : Control.Hints :=
  let links := plan.derived.flatMap fun (x,key,cut) =>
    match args.headers.lookup key with
    | none => []
    | some header =>
      [((x,[]),Storage.Linear.Link.parameter header.publication),
       ((x,header.length),(header.bound.shorten cut).link (unsigned_word D.target))]
  {h with trackBounds := true,localLinks := fun j => links ++ h.localLinks j}

def HeaderPlan.certify {D : Declarations} (plan : HeaderPlan)
    (F : Frame D) (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source)
    (hints : Control.Hints) : Option (Σ inputs, PLift (WellTyped F s c.target inputs)) := do
  let cases ← plan.cases (declaredFootprints F m c) c.target.parameters.length
    (regionIndexing c.root.info.indices)
  let proofs ← cases.mapM fun args =>
    ParameterFields.certifyLayout F s c.target args (importedSignature c F)
      m.body.basicBlocks.size (plan.hints D args hints) plan.layout
  ParameterFields.family proofs

def headerCheck (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source)
    (hints : Control.Hints := {}) : Bool :=
  (headerPlan c s).any fun plan =>
    Linked.checkFrame c.image c.target fun F => (plan.certify F c m s hints).isSome

theorem headerCheck_sound {c m s hints} (ok : headerCheck c m s hints) :
    Linked.Typed c.image c.target s := by
  simp only [headerCheck,Option.any_eq_true] at ok
  obtain ⟨plan,_,checked⟩ := ok
  apply Linked.checkFrame_sound checked
  intro F available
  obtain ⟨⟨_,proof⟩,_⟩ := Option.isSome_iff_exists.mp available
  exact ⟨_,proof.down⟩

end Scan
