-- Local: Infer and validate holder components for a Rattle dispatch entry.
module

public import Rust.Proofs.Coverage.Control

@[expose] public section
namespace Rust.Coverage.ParameterFields
open Rattle Rattle.Language Rattle.Sep.Statements
open Rust.Storage Rust.Storage.Linear Rust.References Rust.Borrow.Flow Rust.Borrow.Places

variable {D : Declarations} {F : Frame D} {s : Source} {f : Language.Function}

abbrev SavedPointer := (Local × Trail) × Nat × Bool × Concrete

/-- An immutable header behind a protected input slot can publish
    the cells addressed through its data field. Both paths are
    relative to the same decoded aggregate. The publication id is
    internal. Reports name the source slot and the Rattle type. -/
structure HeaderRequest where
  slot : Local × Nat
  publication : Local
  data : Trail
  length : Trail
  target : Ty
  element : Concrete
  exclusive : Bool
  minimum : Nat

def HeaderRequest.view (r : HeaderRequest) : RegionView :=
  {data := r.data, length := r.length, element := r.element, elementAccess := some r.exclusive}

def HeaderRequest.header (r : HeaderRequest) : HeaderView :=
  ⟨r.publication,r.length,.atLeast r.minimum⟩

/-- All reference slots are named, including the ones that need no
    access to storage. Only the selected components are materialized. -/
structure Layout where
  slots : List (Local × Borrow.Flow.Slot × Bool)
  bindings : Components
  cells : List (Local × Concrete)
  domains : List (Local × List CellView) := []
  targets : Footprints.Targets := []
  children : List ((Local × Nat) × Local × Local) := []
  nestedTags : List ((Local × Nat) × Nat) := []
  variants : List VariantCell := []
  owners : List (Local × Local × Path × Path) := []
  observed : Observations := []
  payloads : List (Local × Path) := []
  fixed : List (Local × FixedCell) := []
  readGraph : ReadGraph := []
  replacements : List (Local × Nat) := []
  savedPointers : List SavedPointer := []
  headers : List HeaderRequest := []

def Layout.captures (a : Layout) : FieldCaptures :=
  a.savedPointers.map fun ((key,trail),off,_) => ((key,trail),key,off)

def Layout.savedTarget (a : Layout) (key off : Nat) :=
  a.savedPointers.findSome? fun ((k,_),d,contract) =>
    if key == k && off == d then some contract else none

def Layout.taken (a : Layout) := ((a.slots.map fun x => x.2.1.1) ++ a.observed.map (·.1.1)).eraseDups
def Layout.roots (a : Layout) := a.slots.map Prod.fst
def Layout.slot (a : Layout) (r : Local) := ((a.slots.lookup r).map Prod.fst).getD (0,[])
def Layout.cap (a : Layout) (r : Local) := ((a.slots.lookup r).map Prod.snd).getD false

def Layout.whole (a : Layout) (r : Local) :=
  if (a.domains.lookup r).isSome then none else a.cells.lookup r

def localContents (n : Nat) (imports : RegisterTypes) (holders : List Local) (i d : Nat) :=
  if i < n || holders.contains i then none else imports.contents i d

/-- A borrowed allocation can name its payload under the input's
    dereference. Never attach that name to a synthetic holder key. -/
def borrowedContents (n : Nat) (imports : RegisterTypes) (paths : List (Local × Path))
    (holders : List Local) (i d : Nat) : Option Path :=
  if i < n && d == 0 then paths.lookup i else localContents n imports holders i d

def Layout.inputs (a : Layout) (n : Nat) (imports : RegisterTypes) : RegisterTypes :=
  {imports with
    roots := a.roots
    fixedCells := a.fixed
    headers := a.headers.map (fun r => (r.slot,r.header)) ++ imports.headers
    regions := a.headers.map (fun r => (r.publication,r.view)) ++ imports.regions
    replacements := a.replacements ++ imports.replacements
    readGraph := a.readGraph ++ imports.readGraph
    cap := a.cap
    fields := fun r => (a.whole r).toList.map (0,·)
    views := fun r => (a.domains.lookup r).getD []
    -- The checked holder determines the path at the parameter itself.
    -- Preserve each byte offset of a saved aggregate. Synthetic
    -- input holders are separate from those temporary owners.
    contents := if a.owners.isEmpty then borrowedContents n imports a.payloads a.roots else
      fun i d => if i < n && d == 0 then
        a.roots.findSome? fun r => do
          let (owner,path,inner) ← a.owners.lookup r
          guard (i == owner && path.isEmpty)
          return inner
      else localContents n imports a.roots i d
    owners := a.owners
    children := fun i off => a.children.lookup (i,off)
    nestedTags := a.nestedTags
    variants := a.variants
    nested := fun i r => if i < n then (a.whole r).map (a.cap r,·) else
      a.targets.lookup (i,r) <|> a.savedTarget i r <|> imports.nested i r <|>
        a.headers.findSome? fun h => if i == h.publication && r == 0 then some (h.exclusive,h.element) else none}

def Layout.parameters (a : Layout) (D : Declarations) (n : Nat) (imports : RegisterTypes)
    (excluded : FieldExclusions := []) :
    Parameters :=
  let args := a.inputs n imports
  {args, excluded, captures := a.captures, taken := a.taken, component := a.slot
   sources := fun i => if i ∈ a.taken then .refined fun base v =>
     ComponentOrigin D args a.bindings i base v ∧
       ∀ path fact, a.observed.lookup (i,path) = some fact →
         ∃ w, Storage.Linear.follow (some v) path = some w ∧ fact.accept w
     else .value}

set_option synthInstance.maxSize 512 in
def Layout.valid (a : Layout) (F : Frame D) (s : Source) (f : Language.Function) : Bool :=
  let n := f.parameters.length
  let seen := a.roots.map a.slot
  decide ((a.variants.flatMap VariantCell.keys).Nodup ∧
    (∀ g ∈ a.variants, (∀ i ∈ g.keys, F.locals.length ≤ i) ∧ g.holder ∈ a.roots ∧
      a.cap g.holder = true ∧ g.values ≠ [] ∧ g.payloads ≠ [] ∧ ∀ x ∈ g.payloads, ∀ k ∈ x.requires, k ∈ g.values) ∧
    a.taken.Nodup ∧ (∀ i ∈ a.taken, i < n) ∧ a.roots.Nodup ∧ seen.Nodup ∧
    (∀ r ∈ a.roots, n ≤ r ∧ (a.slot r).1 ∈ a.taken ∧ HolderKind s (a.slot r) (a.cap r) (a.owners.lookup r)) ∧
    (∀ i ∈ List.range n, ((s.reference i).isSome → (i,[]) ∈ seen) ∧
      ∀ item ∈ s.fields i, (i,item.1) ∈ seen) ∧
    (∀ item ∈ a.bindings, item.1.1 ∈ a.taken ∧ item.2 ∈ a.roots ∧
      bindingSlot F item.1 = some (a.slot item.2))) &&
    a.taken.all fun i => (local_type F i).any (checkSpill D (D.limits.max_type_depth + 1))

theorem Layout.checked {a : Layout} (imports : RegisterTypes) (ok : a.valid F s f)
    (excluded : FieldExclusions := []) :
    let p := a.parameters D f.parameters.length imports excluded
    p.Matches F s f ∧ ComponentEntry F p f.parameters.length a.bindings a.observed := by
  intro p
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨keys,guards,nd,bound,roots,unique,kind,complete,bindings⟩,spill⟩ := ok
  constructor
  · refine ⟨nd,bound,roots,unique,keys,guards,fun r hr => (kind r hr).2,?_,?_,?_⟩
    · intro i hi path cap k
      obtain ⟨direct,parts⟩ := complete i (List.mem_range.mpr hi)
      cases path with
      | nil => exact direct (by simpa [Source.kind] using congrArg Option.isSome k)
      | cons x xs =>
        change (s.fields i).lookup (x :: xs) = some cap at k
        obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp k
        exact parts (x :: xs,cap) (by simp [eq])
    · intro i mem c ty
      have ok := spill i mem
      rw [ty] at ok
      change i ∈ a.taken at mem
      simp only [p,parameters,ite_eq_left mem]
      exact checkSpill_sound ok
    · intro i mem
      change i ∉ a.taken at mem
      simp [p,parameters,mem]
  · refine ⟨fun r hr => (kind r hr).1,?_,?_,?_⟩
    · intro item mem
      obtain ⟨take,root,slot⟩ := bindings item mem
      refine ⟨take,root,slot,?_⟩
      intro cap t rule
      simp only [p,parameters,inputs,ite_eq_left (bound _ take)] at rule
      obtain ⟨cell,h,eq⟩ := Option.map_eq_some_iff.mp rule
      cases eq
      simp [p,parameters,inputs,h]
    · intro i mem base v
      change i ∈ a.taken at mem
      simp only [p,parameters,ite_eq_left mem,Origin.Holds]
      exact And.left
    · intro i path fact hit
      have mem : i ∈ a.taken := by
        obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp hit
        simp [taken,eq]
      refine ⟨mem,?_⟩
      intro base v
      simp only [p,parameters,ite_eq_left mem,Origin.Holds]
      exact fun h => h.2 path fact hit

/-- Locate a thin pointer through variants and fields. The component
    entry contract only identifies pointers on active projections. -/
def locate (D : Declarations) : Nat → Concrete → Path → Option Trail
  | 0,_,_ => none
  | _+1,.scalar .non_null,[] | _+1,.scalar .raw_pointer,[] => some []
  | fuel+1,c,path => do
    let variants ← variants_of D c
    variants.zipIdx.findSome? fun (fields,k) =>
      fields.zipIdx.findSome? fun (child,j) => do
        let pre := componentStep c k j
        guard (pre.isPrefixOf path)
        return (k,j) :: (← locate D fuel child (path.drop pre.length))

def seed (bindings : Components) : Control.Links :=
  bindings.map fun ((i,path),r) => ((i,path),.captured i r)

/-- Restrictions on fields of the cell named by a reference component.
    A provider must establish these when splitting the argument holders.
    A selector has an input domain and, when it guards stored sums,
    the selector values that promise a particular payload is present.
    The paths are relative to the holder, before the optional payload. -/
structure Limit where
  path : Path
  kind : IntTy
  values : List Nat
  active : List (Path × List Nat) := []

abbrev Limits := Borrow.Flow.Slot → List Limit

def domainAt (limits : List Limit) (path : Path) :=
  (limits.find? (·.path == path)).map fun x => (x.kind,x.values)

def requestedViews (F : Frame D) (ptrs : Footprints.Slots) (r : Local)
    (limits : List Limit) (body : Body) (tags : Bool)
    (protectedSlots : List Nat) : List CellView :=
  let select := fun p => (Footprints.select F p).toList.filterMap fun part => do
    let (_,key) ← ptrs.lookup part.root
    guard (key = r)
    -- Do not request a second, freely writable view of a pointer slot.
    guard (protectedSlots.all fun off =>
      Footprints.separate D (off,.scalar .non_null) (part.offset,part.ty))
    let .behind :: path := part.path | none
    let domain := (domainAt limits path).filter fun (k,_) => decide (part.ty = .scalar (.int k))
    return (⟨part.offset,part.ty,domain,[],[]⟩ : CellView)
  (Footprints.gather (fun st => match st with
    | .assign _ (.load p) | .store p _ => select p
    | .assign _ (.variant_at p) => if tags then select p else []
    | _ => []) body).eraseDups

/-- Stop at an unmodified register or the producer of a unique copy
    chain. A join or cycle provides no unique origin. -/
def producer (defs : List (Local × Statement)) : Nat → Local → Option Local
  | 0,_ => none
  | fuel+1,x => do
    match defs.filter (·.1 == x) with
    | [] => return x
    | [(_, .assign _ (.operand (.copy y)))] => producer defs fuel y
    | [_] => return x
    | _ => none

/-- Attach observations to exact fields of a protected input. Only
    split a complete cell. Distinct pieces must occupy disjoint bytes,
    and each proposed fact must have a unique type and location. -/
def observeFields (F : Frame D) (f : Language.Function) (links : Control.Links)
    (a : Layout) (requests : List ((Local × Nat) × Concrete × ValueFact)) :
    Option Layout := do
  let ptrs := links.filterMap fun ((x,path),link) => do
    guard path.isEmpty
    let .captured i r := link | none
    return (x,i,r)
  let views ← (requests.map (·.1.1)).eraseDups.mapM fun r => do
    guard (a.whole r).isSome
    let xs := requestedViews F ptrs r [] f.body false []
    guard (xs.all fun x => xs.all fun y =>
      decide (x = y) || Footprints.separate D (x.offset,x.ty) (y.offset,y.ty))
    guard (requests.all fun ((holder,off),ty,fact) =>
      r != holder || (xs.any fun x => x.offset == off && decide (x.ty = ty)) &&
        decide (requests.lookup (r,off) = some (ty,fact)))
    let observed := xs.map fun cell =>
      match requests.lookup (r,cell.offset) with
      | some (ty,fact) => if cell.ty = ty then {cell with fields := [([],fact)]} else cell
      | none => cell
    return (r,observed)
  return {a with domains := views ++ a.domains}

/-- Propose a relation between a bounded state field and separately
    stored sums. The frame convention reserves states below three for
    entry, completion and poisoning. Only suspended states are proposed
    as requiring the saved value. The relation is an input obligation. -/
def pairedField (F : Frame D) (ptrs : Footprints.Slots) (r key : Local)
    (limits : List Limit) (body : Body) :
    Option (VariantCell × List CellView) := do
  guard (!limits.isEmpty)
  let cells := requestedViews F ptrs r limits body true []
  -- Match the selector by its exact path. Distinct selectors can
  -- have identical integer types and identical sets of values.
  let (control,limit) ← limits.findSome? fun l => do
    guard (!l.active.isEmpty)
    let view ← (requestedViews F ptrs r [l] body true []).find? (·.domain.isSome)
    return (view,l)
  let (kind,values) ← control.domain
  let constructors := Footprints.gather (fun st => match st with
    | .assign x (.construct _ k _) => [(x,k)]
    | _ => []) body
  let stores := Footprints.gather (fun st => match st with
    | .store p (.copy x) => (Footprints.select F p).toList.filterMap fun part => do
      let (_,holder) ← ptrs.lookup part.root
      guard (holder = r)
      let k ← constructors.lookup x
      let ⟨shape,_⟩ ← Linear.tagLayout D part.ty
      guard (1 < shape.variants.length ∧ k < shape.variants.length)
      let .behind :: path := part.path | none
      let states ← limit.active.lookup path
      return (part.offset,part.ty,k,states)
    | _ => []) body
  -- A projection strictly inside a stored sum needs its parent's
  -- decode. Ordinary whole-field reads remain fixed views.
  -- Concrete's derived BEq is opaque. Replay needs reducible equality
  -- both for removing duplicate stores and comparing their types.
  let distinct := stores.eraseDupsBy fun x y => decide (x = y)
  -- The load may use a temporary pointer into this sum. An address
  -- can suggest the enclosing guard, but contributes no storage view
  -- by itself. The reader checks the entire layout and live tag.
  let loaded := Footprints.gather (fun st => match st with
    | .assign _ (.load p) => (Footprints.select F p).toList.map fun part => part.root
    | _ => []) body
  let interior := Footprints.gather (fun st => match st with
    | .assign a (.address_of p) =>
      -- An indexed load first addresses the containing array.
      let base := match p with | .element_of base _ => base | _ => p
      if loaded.contains a then (Footprints.select F base).toList.filterMap fun part => do
        let (_,holder) ← ptrs.lookup part.root
        guard (holder = r)
        return (part.offset,part.ty)
      else []
    | _ => []) body
  let requested := cells.map (fun c => (c.offset,c.ty)) ++ interior
  let enclosing := distinct.filter fun (offset,ty,_) => requested.any fun (off,t) =>
    (off != offset || decide (t ≠ ty)) && !Footprints.separate D (offset,ty) (off,t)
  guard (!enclosing.isEmpty)
  -- Give each field its own logical index. Layout.valid checks all
  -- indices for collisions, including across separate holders.
  let payloads := enclosing.zipIdx.map fun ((offset,ty,tag,states),i) =>
    (⟨offset,ty,tag,key + i * (F.locals.length + 1),states⟩ : VariantPayload)
  let separate := fun (v : CellView) => payloads.all fun x =>
    Footprints.separate D (x.offset,x.ty) (v.offset,v.ty)
  guard (separate control && payloads.all fun x => payloads.all fun y =>
    decide (x = y) || Footprints.separate D (x.offset,x.ty) (y.offset,y.ty))
  -- Reserve the selector once for the group. Fixed views may coexist
  -- with it only outside the selector and every payload.
  let others := cells.filter fun c => decide (c ≠ control) && separate c
  guard (others.all fun c => Footprints.separate D (control.offset,control.ty) (c.offset,c.ty) &&
    others.all fun d => decide (c = d) || Footprints.separate D (c.offset,c.ty) (d.offset,d.ty))
  return (⟨r,control.offset,kind,values,payloads⟩,others)

/-- A niche tag can be disjoint from the live fields or lie inside
    a field we already require. Propose a separate word only in the
    former case. The load proof checks the displacement and the layout
    again, including the tag's fallback variant. -/
def tagWords (F : Frame D) (ptrs : Footprints.Slots) (r : Local)
    (cells : List CellView) (protectedSlots : List Nat) (body : Body) : List CellView :=
  let select := fun p => (Footprints.select F p).toList.filterMap fun part => do
    let (_,key) ← ptrs.lookup part.root
    guard (key == r)
    let s ← shape_of D part.ty
    let k ← match s.tag.size with
      | 1 => some IntTy.u8
      | 2 => some IntTy.u16
      | 4 => some IntTy.u32
      | 8 => some IntTy.u64
      | _ => none
    let t := Concrete.scalar (.int k)
    let off := part.offset + s.tag.start
    guard (tagWord D s t && cells.all (fun v => Footprints.separate D (v.offset,v.ty) (off,t)) &&
      protectedSlots.all fun d => Footprints.separate D (d,.scalar .non_null) (off,t))
    return (⟨off,t,none,[],[]⟩ : CellView)
  (Footprints.gather (fun st => match st with
    | .assign _ (.variant_at p) => select p
    | _ => []) body).eraseDupsBy fun x y => decide (x = y)

def views (F : Frame D) (ptrs : Footprints.Slots) (r : Local) (cap : Bool)
    (limits : List Limit) (body : Body) (tags := false)
    (protectedSlots : List Nat := []) (leaf := false) : List CellView := Id.run do
  if !leaf && limits.isEmpty && protectedSlots.isEmpty then return []
  let cells := requestedViews F ptrs r limits body tags protectedSlots
  if !leaf && protectedSlots.isEmpty && !cells.any (·.domain.isSome) then return []
  let cells := if tags then cells else cells ++ tagWords F ptrs r cells protectedSlots body
  if cap && !cells.all (fun x => cells.all fun y =>
      decide (x = y) || Footprints.separate D (x.offset,x.ty) (y.offset,y.ty)) then return []
  return cells

/-- When a fixed product projection is unavailable, a shared holder
    can supply individual views, including the tag and selected fields
    of a sum. Every such view requires its own read share. -/
def sharedViews (F : Frame D) (ptrs : Footprints.Slots)
    (slots : List (Local × Borrow.Flow.Slot × Bool)) (body : Body) : List Local :=
  (Footprints.gather (fun st => match st with
    | .assign _ (.load p) | .assign _ (.variant_at p) =>
      (Footprints.select F p).toList.filterMap fun part => do
        let (_,key) ← ptrs.lookup part.root
        let (_,false) ← slots.lookup key | none
        guard (Products.select F p).isNone
        return key
    | _ => []) body).eraseDups

/-- Pointer loads may reach any reference component named by the
    interface. The offset is physical, while the path picks the exact
    component of the source parameter. -/
structure PointerLoad where
  dest : Local
  root : Local
  offset : Nat
  path : Path

def pointerLoads (F : Frame D) : Statement → List PointerLoad
  | .assign x (.load p) => (Footprints.select F p).toList.filterMap fun part => do
    guard (part.ty = .scalar .non_null ∨ part.ty = .scalar .raw_pointer)
    return ⟨x,part.root,part.offset,part.path⟩
  | _ => []

abbrev Owners := List (Borrow.Flow.Slot × Path)

def PointerLoad.child (read : PointerLoad) (owned : Owners) (slots : List (Local × Borrow.Flow.Slot × Bool))
    (ptrs : Footprints.Slots) : Option (Local × Local × Local) := do
  let (i,r) ← ptrs.lookup read.root
  let ((owner,start),_) ← slots.lookup r
  guard (i = owner)
  let path ← match owned.lookup (owner,start) with
    | some payload => do
      let .behind :: tail := read.path | none
      pure (start ++ payload ++ tail)
    | none => pure (start ++ read.path)
  let (key,_,_) ← slots.find? fun (_,slot,_) => slot == (i,path)
  return (r,i,key)

/-- Saturate candidate holder identities through copies and loads.
    Each iteration adds a register. The instruction and edge checks
    independently validate every link used by the program. -/
def holders (owned : Owners) (slots : List (Local × Borrow.Flow.Slot × Bool))
    (reads : List PointerLoad) (copies : List (Local × Local)) :
    Nat → Footprints.Slots → Footprints.Slots
  | 0,known => Footprints.spread copies copies.length known
  | fuel+1,known =>
    let now := Footprints.spread copies copies.length known
    let next := reads.foldl (fun acc read =>
      if (acc.lookup read.dest).isSome then acc else
      match read.child owned slots acc with
      | some (_,i,key) => (read.dest,i,key) :: acc
      | none => acc) now
    if next.length = now.length then now else holders owned slots reads copies fuel next

/-- A pointer read from a holder can be packaged as a product field
    before use. Reuse the dispatcher transfer search on the loaded
    pointers to find later accesses through copies and projections.
    Every proposed link and the requested cell are checked by replay. -/
def loadedTargets (F : Frame D) (f : Language.Function) (first : Footprints.Slots) (exclusive : Local → Bool) :
    Footprints.Targets := Id.run do
  if first.isEmpty then return []
  let defs := Footprints.gather Control.definitions f.body
  if !defs.any (fun (_,st) => st matches .assign _ (.construct ..)) then
    return Footprints.targetsFrom F f.body first exclusive
  let seed : Control.Links := first.map fun (x,r,d) => ((x,[]),.captured r d)
  let known := Control.solveLinks F .empty defs 5 seed
  let slots := known.filterMap fun ((x,path),link) => do
    guard path.isEmpty
    let .captured r d := link | none
    return (x,r,d)
  return Footprints.targetsFrom F f.body slots exclusive

/-- Name all borrowed components of the source, even in opaque arguments.
    Names alone provide no dereference or capture permissions. -/
def sourceSlots (F : Frame D) (s : Source) (f : Language.Function) :
    List (Local × Borrow.Flow.Slot × Bool) × Owners :=
  let n := f.parameters.length
  let entries := (List.range n).flatMap fun i =>
    (s.accessKind (i,[])).toList.map (fun cap => ((i,[]),cap)) ++
    (s.fields i).map (fun (path,cap) => ((i,path),cap))
  -- Owned storage is named separately from borrowed components.
  -- A holder for it still needs a real pointer in the Rattle product.
  let owned := (List.range n).flatMap fun i =>
    (ownerSlots s i).map fun (p,inner) => ((i,p),inner)
  let entries := entries ++ owned.map fun (slot,_) => (slot,true)
  -- Keep holder keys above every register. Reusing a register number
  -- can propose an unrelated capture for an ordinary load.
  let slots := entries.zipIdx.map fun (slot,r) => (max n F.locals.length + r,slot)
  (slots,owned)

def named (F : Frame D) (s : Source) (f : Language.Function) : Layout :=
  {slots := (sourceSlots F s f).1,bindings := [],cells := []}

/-- Find the argument spills before dispatch. Whole spills preserve
    the complete set of proposed pointer trails, including fields
    below individual array elements. -/
def argumentHomes (F : Frame D) (known : Control.Links) :
    Homes → Storage.Linear.State → Body → Homes × Storage.Linear.State × Body
  | hs,q,.seq (.with_storage a ty b) .skip =>
    match Denotation.concrete (context_for F) ty with
    | some c => argumentHomes F known ((a,a,c) :: hs) q b
    | none => (hs,q,b)
  | hs,q,.seq (.store (.deref (.copy a) _) (.copy i)) b =>
    let fields := Control.forRegister known i
    let q := q.spillAs a i (if fields.isEmpty then .plain .value else .saved fields)
    argumentHomes F known hs q b
  | hs,q,b => (hs,q,b)

/-- A scratch cursor can be assigned once per element. Use the
    ordered address and store transfers to suggest holders for
    uniquely defined loads. Branch order is only a search heuristic.
    The proof must still reconstruct each address, offset and live
    component independently on every incoming path. -/
def indexedReloads (F : Frame D) (f : Language.Function) (known : Control.Links) :
    Control.Links := Id.run do
  let (hs,entry,code) := argumentHomes F known [] (start f.parameters.length) f.body
  unless hs.any (fun (a,_,c) =>
      (c matches .array_of ..) && !(entry.memory.entry a).fields.isEmpty) do return []
  let steps := Footprints.gather Control.originSteps code
  -- A unique literal may dominate a use in a lower-numbered block.
  -- Only seed the proposal here. Replay checks the index on the path.
  let initial := known.filter fun ((i,_),link) => i < f.parameters.length ||
    ((link matches .number ..) && steps.countP (·.1 == i) == 1)
  let (links,_) := Control.advanceLinks F .empty hs entry (initial,[]) steps
  return links.filter fun ((x,path),link) =>
    x ≥ f.parameters.length && (link matches .captured ..) && steps.countP (·.1 == x) == 1 &&
      !((known.lookup (x,path)).any fun v => v matches .captured ..)

/-- Discover input pointers that pass through a temporary stack
    product. Loads can be separated from the source store and can
    use an address of a field. These are requests for holder types
    only. The reaching analysis and each actual reload still have
    to establish the current component at that address. -/
def throughHomes (F : Frame D) (f : Language.Function) (known : Control.Links) : Control.Links := Id.run do
  let stores := Footprints.gather (fun st => match st with
    | .store (.deref (.copy a) _) (.copy y) => [(a,y)]
    | _ => []) f.body
  if stores.isEmpty then return known
  let defs := Footprints.gather Control.definitions f.body
  let reloads := defs.flatMap fun (x,st) => Id.run do
    let .assign _ (.load p) := st | return []
    let some (b,trail) := Control.componentPath p | return []
    let (a,pre) := match known.lookup (b,[]) with
      | some (.address ref) => (ref.root,((Control.componentPath ref.place).map Prod.snd).getD [])
      | _ => (b,[])
    let some y := stores.lookup a | return []
    unless stores.countP (·.1 == a) == 1 && defs.countP (·.1 == x) == 1 do return []
    let path := pre ++ trail
    return (Control.forRegister known y).filterMap fun (suffix,link) => do
      guard (link matches .captured ..)
      guard (path.isPrefixOf suffix && (known.lookup (x,suffix.drop path.length)).isNone)
      return ((x,suffix.drop path.length),link)
  let reloads := indexedReloads F f known ++ reloads
  if reloads.isEmpty then return known
  let unique := defs.filter fun (x,_) => x ≥ f.parameters.length && defs.countP (·.1 == x) == 1
  let precise := known.filter fun (_,link) => !(link matches .nonzero)
  return Control.solveLinks F .empty unique 5 (reloads ++ precise)

/-- Split an entry pointer out of the ordinary slot requests only after
    finding its exact projection in the guarded value. Its referent
    stays in the fixed pool. The pointer bytes belong to the payload. -/
def savedPointer (F : Frame D) (ptrs : Footprints.Slots) (f : Language.Function)
    (g : VariantCell) (x : VariantPayload) (off : Nat) (contract : Bool × Concrete) :
    Option SavedPointer := do
  let paths := Footprints.gather (fun st => match st with
    | .assign _ (.load p) => (Footprints.select F p).toList.filterMap fun part => do
      let (_,holder) ← ptrs.lookup part.root
      guard (holder = g.holder ∧ part.offset = off ∧ part.ty = .scalar .non_null)
      return VariantCells.trail p
    | _ => []) f.body
  paths.findSome? fun path => (List.range path.length).findSome? fun n => do
    let trail := path.drop n
    let ⟨(d,t),_⟩ ← Linear.moveProjection D x.ty (.selected x.tag) trail.length trail
    guard (x.offset + d = off ∧ t = .scalar .non_null)
    return ((x.key,trail),off,contract)

/-- Use the base of a projection to request a complete cell. Every
    extracted pointer and field access is checked by the ordinary
    instruction and control-flow judgments. -/
def infer (F : Frame D) (s : Source) (f : Language.Function)
    (limits : Limits := fun _ => []) (nested := false) (regions : List (Local × RegionView) := []) : Option Layout := do
  let (slots,owned) := sourceSlots F s f
  guard (!slots.isEmpty)
  let components := slots.filterMap fun (r,(i,path),_) => do
    let trail ← locate D (path.length + 1) (← local_type F i) path
    return ((i,trail),r)
  guard (!components.isEmpty || !regions.isEmpty)
  let links := Control.linksFor F .empty f (seed components)
  let links := if owned.isEmpty then links else throughHomes F f links
  let ptrs := links.filterMap fun ((x,path),link) => do
    guard path.isEmpty
    let .captured i r := link | none
    return (x,i,r)
  let requests := Footprints.gather (fun st => match st with
    | .assign _ (.address_of p) | .assign _ (.load p) | .assign _ (.variant_at p)
    | .store p _ => Footprints.referent F ptrs p
    | _ => []) f.body
  let cells := requests.map fun ((_,r),_,c) => (r,c)
  guard (!cells.isEmpty || !regions.isEmpty)
  -- Resolve through the pointer value extracted from the argument,
  -- even when several registers carry copies of the same component.
  let (ptrs,targets,children,projected) ← if nested then do
      let reads := Footprints.gather (pointerLoads F) f.body
      let known := holders owned slots reads (Footprints.gather Footprints.copies f.body) reads.length ptrs
      let first := reads.filterMap fun read =>
        (known.lookup read.root).map fun (_,r) => (read.dest,r,read.offset)
      let uses := (loadedTargets F f first (fun i => (s.address (i,[])).any Prod.fst)).eraseDupsBy fun x y => x.1 == y.1
      guard (!uses.isEmpty)
      -- When a protected slot leads to another holder, that holder
      -- supplies its own fields. Never request a second whole-cell
      -- view overlapping those fields.
      let projected := sharedViews F known slots f.body
      let children := (reads.filterMap fun read => do
        let (r,i,key) ← read.child owned slots known
        let (slot,_) ← slots.lookup key
        guard ((uses.lookup (r,read.offset)).isSome &&
          (projected.contains key || (owned.lookup slot).isSome || uses.any fun x => x.1.1 == key))
        return ((r,read.offset),i,key)).eraseDupsBy fun x y => x.1 == y.1
      pure (known,uses.filter (fun x => (children.lookup x.1).isNone),children,projected)
    else pure (ptrs,[],[],[])
  let domains := slots.filterMap fun (r,slot,cap) => do
    let offsets := (targets.map Prod.fst ++ children.map Prod.fst).filterMap fun (key,d) =>
      if key == r then some d else none
    let fields := if !cap && projected.contains r && children.any (fun e => e.2.2 == r) then
        requestedViews F ptrs r (limits slot) f.body true offsets
      else
        -- A chain may end at an owned allocation with no further
        -- protected pointers. Request just its disjoint accessed cells.
        let leaf := offsets.isEmpty && (owned.lookup slot).isSome && children.any (·.2.2 == r)
        views F ptrs r cap (limits slot) f.body false offsets leaf
    guard (!fields.isEmpty || !offsets.isEmpty)
    return (r,fields)
  let pairs := slots.filterMap fun (r,slot,cap) => do
    guard (cap && !children.any (fun t => t.1.1 == r))
    let (g,other) ← pairedField F ptrs r (F.locals.length + r) (limits slot) f.body
    let required := targets.filterMap fun ((holder,off),t) => if holder == r then some (off,t) else none
    let separate := fun off (c : CellView) => Footprints.separate D (off,.scalar .non_null) (c.offset,c.ty)
    let active ← required.mapM fun (off,t) => do
      guard (separate off (g.control g.values))
      match g.payloads.find? (fun x => !separate off (x.view true)) with
      | none => return []
      | some x =>
        guard ((slots.lookup x.key).isNone)
        return [← savedPointer F ptrs f g x off t]
    return (g,other.filter (fun c => required.all fun (off,_) => separate off c),active.flatten)
  let targets := targets.filter fun ((r,off),_) => !pairs.any fun (g,_,active) =>
    g.holder == r && active.any (fun (_,d,_) => off == d)
  let saved := pairs.flatMap (fun (_,_,active) => active)
  let domains := pairs.map (fun (g,other,_) => (g.holder,other)) ++
    domains.filter (fun item => !pairs.any (fun p => p.1.holder == item.1))
  let bindings := components.filter fun entry =>
    (cells.lookup entry.2).isSome || regions.any fun (i,r) => entry.1 == (i,r.data)
  let owners := slots.filterMap fun (r,(i,path),_) =>
    (owned.lookup (i,path)).map fun inner => (r,i,path,inner)
  return ⟨slots,bindings,cells,domains,targets,children,[],pairs.map Prod.fst,owners,[],[],[],[],[],saved,[]⟩

/-- Enumerate active pointer projections of a Rattle aggregate. A
    projection is in an alternative only when all of its enclosing
    variant selectors agree. Cap the product at proposal time. -/
def readChoices (D : Declarations) (key : Nat) (raw : Bool) : Nat → Concrete → Trail →
    Option (List ReadCell)
  | 0,_,_ => none
  | fuel+1,t,path => do
    let leaf : ReadCell := {ty := t}
    if t = .scalar .non_null ∨ (raw ∧ t = .scalar .raw_pointer) then
      return [{leaf with edges := [(path,key)]}]
    let some variants := variants_of D t | return [leaf]
    guard (variants.length ≤ 16)
    let mut cases := []
    for (fields,k) in variants.zipIdx do
      let tags := if 1 < variants.length then [(path,k)] else []
      let mut members := [{leaf with tags}]
      for (child,j) in fields.zipIdx do
        let alternatives ← readChoices D key raw fuel child (path ++ [(k,j)])
        guard (members.length * alternatives.length ≤ 16)
        members := members.flatMap fun a => alternatives.map fun b =>
          {a with tags := a.tags ++ b.tags,edges := a.edges ++ b.edges}
      cases := cases ++ members
      guard (cases.length ≤ 16)
    return cases

/-- Propose a closed, read-only recursive view when the same input
    reaches an aggregate tag and the body reads pointer slots. The
    complete graph is an entry requirement, including the type of
    each target. It is not inferred from the non-null type alone. -/
def recursiveLayout (F : Frame D) (s : Source) (f : Language.Function) : Option Layout := do
  let (slots,owned) := sourceSlots F s f
  let roots := slots.filterMap fun (r,(i,path),_) =>
    if path.isEmpty then some (i,i,r) else none
  guard (!roots.isEmpty)
  let tags := Footprints.gather (fun st => match st with
    | .assign _ (.variant_at p) => [p]
    | _ => []) f.body
  guard (!tags.isEmpty)
  guard (!(Footprints.gather (fun st => match st with
    | .assign _ (.load (.deref _ .non_null)) => [()]
    | _ => []) f.body).isEmpty)
  let copies := Footprints.gather Footprints.copies f.body
  let ptrs := Footprints.spread copies copies.length roots
  let types := (tags.flatMap (Footprints.referent F ptrs)).eraseDupsBy (fun a b => decide (a = b))
  let graph ← types.mapM fun ((_,r),_,ty) => do
    let cases ← readChoices D r false (D.limits.max_type_depth + 1) ty []
    guard (cases.any (fun c => !c.edges.isEmpty) && cases.any (·.edges.isEmpty))
    return (r,cases)
  guard (!graph.isEmpty && (graph.map Prod.fst).Nodup)
  let bindings := roots.filterMap fun (i,_,r) =>
    if (graph.lookup r).isSome then some ((i,[]),r) else none
  let owners := slots.filterMap fun (r,(i,path),_) =>
    (owned.lookup (i,path)).map fun inner => (r,i,path,inner)
  return {slots,bindings,cells := [],owners,readGraph := graph}

/-- If the program reloads a pointer after testing its target, split
    the parent's alternatives by the child's possible views. Each
    child key now fixes one view for repeated loads through that edge.
    Grandchildren still refer to the original finite set of nodes. -/
def Layout.splitChildren (a : Layout) : Option Layout := do
  let mut next := (a.roots ++ a.readGraph.map Prod.fst).foldl max 0 + 1
  let mut nodes := []
  let mut children := []
  for (r,cells) in a.readGraph do
    let ids := (List.range cells.length).map (next + ·)
    next := next + cells.length
    children := children ++ (ids.zip cells).map fun (i,c) => (i,[c])
    let mut cases := []
    for cell in cells do
      let mut alternatives := [{cell with edges := []}]
      for (path,key) in cell.edges do
        guard (key == r && alternatives.length * ids.length ≤ 16)
        alternatives := alternatives.flatMap fun c =>
          ids.map fun i => {c with edges := (path,i) :: c.edges}
      cases := cases ++ alternatives
      guard (cases.length ≤ 16)
    nodes := (r,cases) :: nodes
  return {a with readGraph := nodes ++ children}

/-- Links are proposals for the entry state. The dispatcher checks
    them again at every edge, including the initial edge. -/
def Layout.links (a : Layout) (F : Frame D) (f : Language.Function) (base : RegisterTypes)
    (sig : Nat → Option (List Concrete × Concrete)) : Control.Links :=
  let args := withCalls (a.inputs f.parameters.length base) sig
  let indexed := indexedInputs args a.taken
  let observed := a.observed.map fun (key,fact) => (key,observedLink fact)
  Control.linksFor F args f ((indexed.map fun i => ((i,[]),.parameter i true)) ++ observed ++ seed a.bindings)

/-- Translate requested entry conditions into paths relative to an
    actual protected slot. A hint never supplies a pointer or a tag. -/
def Layout.exclusions (a : Layout) (F : Frame D) (f : Language.Function)
    (links : Control.Links) (hints : Control.Hints) : FieldExclusions := Id.run do
  let fields := hints.fieldPins 0
  if fields.isEmpty then return []
  let paths := a.variants.flatMap (Control.variantPaths F f links)
  return fields.filterMap fun (slot,pin) => do
    let .excludes bit := pin | none
    return (← Control.protectedComponent paths slot,[.bool bit])

/-- A branch may leave an address in a stack slot even when there is
    no single alias shared by all branches. Only ask the dispatcher to
    reconstruct the separate paths when a spill is possible. -/
def Layout.maySpill (a : Layout) (f : Language.Function) : Bool :=
  !a.bindings.isEmpty && !(Footprints.gather (fun st => match st with
    | .store (.deref (.copy _) _) (.copy _) => [()]
    | _ => []) f.body).isEmpty

/-- Reuse the component entry proof when checking dispatch rows in
    separate kernel declarations. No partial sequence is sufficient. -/
abbrev MemberBatch (F : Frame D) (s : Source) (f : Language.Function) :=
  Σ p, Control.Batch (WellTyped F s f (.structured p))

def prepareMember (F : Frame D) (s : Source) (f : Language.Function) (base : RegisterTypes)
    (sig : Nat → Option (List Concrete × Concrete)) (count : Nat) (hints : Control.Hints)
    (a : Layout) (proposal : Option Control.Proposal := none) : Option (MemberBatch F s f) := do
  if h : a.valid F s f then
    let n := f.parameters.length
    let cells := a.inputs n base
    let indexed := indexedInputs (withCalls cells sig) a.taken
    let excluded := a.exclusions F f (a.links F f base sig) hints
    let p ← Control.prepare true F s f (signatures cells sig) count hints proposal
      (F.locals.length * 2 + 2) [] (componentStart n a.bindings indexed a.observed excluded a.captures) f.body
    let ok := a.checked (withCalls base sig) h excluded
    return ⟨a.parameters D n (withCalls base sig) excluded,
      p.tests,p.proposal,p.omissions,fun done =>
        ⟨ok.1,.dispatcher (.components ok.2) (p.finish done)⟩⟩
  else none

def prepare (F : Frame D) (s : Source) (f : Language.Function) (base : RegisterTypes)
    (sig : Nat → Option (List Concrete × Concrete)) (count : Nat) (hints : Control.Hints)
    (a : Layout) (proposal : Option Control.Proposal := none) : Option (Control.Batch (∃ inputs, WellTyped F s f inputs)) := do
  let ⟨_,p⟩ ← prepareMember F s f base sig count hints a proposal
  return ⟨p.tests,p.proposal,p.omissions,fun done => ⟨_,p.finish done⟩⟩

def certifyLayout (F : Frame D) (s : Source) (f : Language.Function) (base : RegisterTypes)
    (sig : Nat → Option (List Concrete × Concrete)) (count : Nat) (hints : Control.Hints)
    (a : Layout) : Option (Σ p, PLift (WellTyped F s f (.structured p))) := do
  if h : a.valid F s f then
    let n := f.parameters.length
    let cells := a.inputs n base
    let args := withCalls cells sig
    let indexed := indexedInputs args a.taken
    let links := a.links F f base sig
    let excluded := a.exclusions F f links hints
    let check := fun h => Control.prologue F s f (signatures cells sig) count h
      (F.locals.length * 2 + 2) [] (componentStart n a.bindings indexed a.observed excluded a.captures) f.body
    let facts := {hints with links,trackOrigins := hints.trackOrigins || !args.readGraph.isEmpty}
    let body ← check facts <|> check (Control.compact s f count facts) <|> (do
      guard (a.maySpill f)
      check (Control.compact s f count {facts with trackOrigins := true})) <|> (do
      let entry := componentStart n a.bindings indexed a.observed excluded a.captures
      let p ← Linear.certificate F s f (signatures cells sig) entry <|>
        Linear.scopedDispatch F s f (signatures cells sig) true entry
      return ⟨.trace p.initial p.body⟩)
    let ok := a.checked (withCalls base sig) h excluded
    return ⟨a.parameters D n (withCalls base sig) excluded,
      ⟨ok.1,.dispatcher (.components ok.2) body.down⟩⟩
  else none

/-- The holder, optional pointer offset and path inside the decoded
    value identify a tag. Equal byte offsets do not identify fields. -/
abbrev TagSite := Local × Option Nat × Trail

/-- Include each enclosing variant before observing one of its fields.
    The type kept with a site is the type of the entire protected cell. -/
def observedPath (D : Declarations) (r : Local) (ty : Concrete) (path : Trail)
    (result : Concrete) : Option (List (TagSite × Concrete × Nat)) := do
  let mut t := ty
  let mut pre := []
  let mut groups := []
  for (k,j) in path do
    let vs ← variants_of D t
    let fields ← vs[k]?
    t ← fields[j]?
    groups := ((r,none,pre),ty,vs.length) :: groups
    pre := pre ++ [(k,j)]
  -- Use decidable equality so kernel replay can reduce Concrete comparisons.
  guard (t = result)
  let ⟨shape,_⟩ ← Linear.tagLayout D t
  let n := shape.variants.length
  guard (1 < n)
  return (((r,none,path),ty,n) :: groups).reverse

/-- Resolve a tag observation back through copies, spills and protected
    pointer loads. A shared nested target may supply a stable variant.
    An ordinary component view keeps the original write restrictions. -/
def observed (F : Frame D) (f : Language.Function) (a : Layout) :
    List (TagSite × Concrete × Nat) := Id.run do
  let places := Footprints.gather (fun st => match st with
    | .assign _ (.variant_at p) => [p]
    | _ => []) f.body
  if places.isEmpty then return []
  let links := Control.linksFor F (a.inputs f.parameters.length .empty) f (seed a.bindings)
  return (places.filterMap fun p => do
    let part ← Footprints.select F p
    let .captured i r ← links.lookup (part.root,[]) | none
    if i < f.parameters.length then
      let (_,path) ← Control.componentPath p
      return ← observedPath D r (← a.whole r) path part.ty
    let (false,ty) ← a.targets.lookup (i,r) | none
    guard (part.offset = 0 ∧ ty = part.ty)
    let ⟨shape,_⟩ ← Linear.tagLayout D ty
    let n := shape.variants.length
    guard (1 < n)
    return [((i,some r,[]),ty,n)]).flatten.eraseDupsBy fun x y => x.1 == y.1

def activePath (tags : List (Trail × Nat)) (trail : Trail) : Bool :=
  trail.zipIdx.all fun ((k,_),j) => tags.lookup (trail.take j) == some k

/-- Enumerate all choices at every active path. An inactive branch
    remains a case with no assumptions about the missing component.
    The limit rejects the entire search if even one case would be lost. -/
def splitViews (a : Layout) (groups : List (TagSite × Concrete × Nat))
    (limit : Nat := 32) : Option (List Layout) := do
  guard (!groups.isEmpty)
  let mut layouts := [a]
  for ((r,offset,path),ty,n) in groups do
    guard (0 < n ∧ n ≤ limit)
    layouts := layouts.flatMap fun b => Id.run do
      if let some d := offset then
        return (List.range n).map fun k => {b with nestedTags := ((r,d),k) :: b.nestedTags}
      let tags := ((b.domains.lookup r).bind List.head?).map CellView.tags |>.getD []
      unless activePath tags path do return [b]
      let other := b.domains.filter fun e => e.1 != r
      return (List.range n).map fun k =>
        {b with domains := (r,[⟨0,ty,none,(path,k) :: tags,[]⟩]) :: other}
    guard (layouts.length ≤ limit)
  return layouts

abbrev MemberProof (F : Frame D) (s : Source) (f : Language.Function) :=
  Σ p, PLift (WellTyped F s f (.structured p))

theorem familyTyped {α : Type} (params : α → Parameters) (first : α) (rest : List α)
    (same : ∀ c ∈ rest, (params c).taken = (params first).taken)
    (check : ∀ c ∈ first :: rest, WellTyped F s f (.structured (params c))) :
    WellTyped F s f (.family (params first) (rest.map params)) := by
  have all : ∀ p ∈ params first :: rest.map params, p.taken = (params first).taken ∧
      WellTyped F s f (.structured p) := by
    intro p mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨rfl,check first (by simp)⟩
    obtain ⟨c,member,rfl⟩ := List.mem_map.mp tail
    exact ⟨same c member,check c (List.mem_cons_of_mem _ member)⟩
  exact ⟨fun p h => ⟨(all p h).1,(all p h).2.entry⟩,
    .family fun p h => (all p h).2.program⟩

/-- Every case has its own entry facts and call obligations. They
    describe the same argument holders, body and source graph. -/
def family (cases : List (MemberProof F s f)) :
    Option (Σ inputs, PLift (WellTyped F s f inputs)) := do
  let first :: rest := cases | none
  if same : ∀ p ∈ rest, p.1.taken = first.1.taken then
    return ⟨_,⟨familyTyped Sigma.fst first rest same fun c _ => c.2.down⟩⟩
  else none

/-- Concatenate the row tests without forgetting which entry and
    which call interface each row must establish. -/
def familyBatch (cases : List (MemberBatch F s f)) :
    Option (Control.Batch (∃ inputs, WellTyped F s f inputs)) := do
  let first :: rest := cases | none
  if same : ∀ p ∈ rest, p.1.taken = first.1.taken then
    return ⟨(first :: rest).flatMap (·.2.tests),fun _ => none,
      fun _ => (first :: rest).flatMap (·.2.omissions ()),by
        intro ok
        refine ⟨_,familyTyped Sigma.fst first rest same ?_⟩
        intro c mem
        apply c.2.finish
        exact List.all_eq_true.mpr fun v h =>
          List.all_eq_true.mp ok v (List.mem_flatMap.mpr ⟨c,mem,h⟩)⟩
  else none

/-- Search for a pointer in a chain of single-field products.
    The projected load still has to verify every step of the path. -/
def dataPath (D : Declarations) : Nat → Concrete → Option Trail
  | 0,_ => none
  | _+1,.scalar .raw_pointer | _+1,.scalar .non_null => some []
  | fuel+1,t => do
    let some [[child]] := variants_of D t | none
    return (0,0) :: (← dataPath D fuel child)

def headerLoads (F : Frame D) (parent : Concrete) : Statement → List (Local × Trail × Concrete)
  | .assign _ (.load p) => (Control.componentPath p).toList.filterMap fun (i,path) => do
    let [(_,_,t)] := Footprints.referent F [(i,0,0)] p | none
    guard (t = parent)
    let part ← Footprints.select F p
    return (i,path,part.ty)
  | _ => []

def indexTypes (F : Frame D) : Statement → List (Ty × Concrete)
  | .assign _ (.address_of (.further (.deref _ t) _)) =>
    (Denotation.concrete (context_for F) t).toList.map (t,·)
  | _ => []

/-- Try one additional header at a time, after the ordinary
    component proof has failed. A nonempty prefix and its permission
    are conditions on entry. An indexed operation merely suggests a
    target type, never an in-bounds access or a writable cell. -/
def headerLayouts (F : Frame D) (f : Language.Function) (base : RegisterTypes) (a : Layout) :
    List Layout := Id.run do
  if a.targets.isEmpty then return []
  let types := Footprints.gather (indexTypes F) f.body
  if types.isEmpty then return []
  let used := a.roots ++ a.variants.flatMap VariantCell.keys ++ a.fixed.map Prod.fst ++
    base.regions.map Prod.fst ++ base.headers.map (·.2.publication)
  let publication := used.foldl max F.locals.length + 1
  if (base.nested publication 0).isSome then return []
  let mut out := []
  for exclusive in [false,true] do
    for (slot,cap,t) in a.targets do
      if cap || (exclusive && !a.cap slot.1) then continue
      let fields := Footprints.gather (headerLoads F t) f.body
      for (i,trail,c) in fields do
        let some path := dataPath D (D.limits.max_type_depth + 1) c | continue
        for (j,length,size) in fields do
          if i != j || !decide (size = .scalar (.int (unsigned_word D.target))) then continue
          for (ty,element) in types do
            let r : HeaderRequest := ⟨slot,publication,trail ++ path,length,ty,element,exclusive,1⟩
            out := {a with headers := [r]} :: out
  return out.reverse

structure Profile where
  layout : Layout
  alternatives : List (TagSite × Concrete × Nat) := []

def certify (F : Frame D) (s : Source) (f : Language.Function) (base : RegisterTypes)
    (sig : Nat → Option (List Concrete × Concrete)) (count : Nat) (hints : Control.Hints)
    (limits : Limits := fun _ => []) :
    Option (Profile × Σ inputs, PLift (WellTyped F s f inputs)) :=
  ([false,true].findSome? fun nested => do
    let layout ← infer F s f limits nested
    let check := certifyLayout F s f base sig count hints
    if let some ⟨p,typed⟩ := check layout then return (⟨layout,[]⟩,⟨.structured p,typed⟩)
    let variants := do
      let alternatives := observed F f layout
      let layouts ← splitViews layout alternatives
      return (⟨layout,alternatives⟩,← family (← layouts.mapM check))
    variants <|> (headerLayouts F f base layout).findSome? fun a =>
      (check a).map fun ⟨p,typed⟩ => (Profile.mk a [],⟨.structured p,typed⟩)) <|> (do
      let layout ← recursiveLayout F s f
      let check := fun a => (certifyLayout F s f base sig count hints a).map fun ⟨p,typed⟩ =>
        (Profile.mk a [],⟨.structured p,typed⟩)
      check layout <|> (layout.splitChildren.bind check))

theorem sound {base sig count hints limits}
    (ok : (certify F s f base sig count hints limits).isSome) :
    ∃ inputs, WellTyped F s f inputs := by
  obtain ⟨⟨_,_,proof⟩,_⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨_,proof.down⟩

end Rust.Coverage.ParameterFields
