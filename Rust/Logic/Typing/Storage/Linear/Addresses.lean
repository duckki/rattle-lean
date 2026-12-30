-- Local: Validity of addresses, allocations and projected locations.
module

public import Rust.Logic.Typing.Storage.Linear.Operands

@[expose] public section
namespace Rust.Storage.Linear
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.References Rust.Transfers Rust.Borrow.Places

variable {D : Declarations}

/-- Only a live original owner or a reload under the owner of an
    initialized slot can name the destination of a storage transfer.
    A detached publication alone supplies no source write. -/
inductive StorageOwner (q : State) (i owner id : Local) (trail : Trail) (path : Path) : Prop where
  | original : q.links i [] = some (.returned id owner trail) →
      q.links owner [] = some (.returned id owner trail) → StorageOwner q i owner id trail path
  | saved {a pre} : q.links i [] = some (.stored id trail a (owner,pre)) →
      q.filled a = true → q.owner a = owner → pre <+: path →
      StorageOwner q i owner id trail path

/-- An address at offset zero denotes the published pointer itself. The
    storage contract supplies the writable allocation. -/
inductive AllocationAddress (F : Frame D) (q : State) (i id : Local) (trail : Trail)
    : Prop where
  | direct : Publication q i id trail → AllocationAddress F q i id trail
  | alias {ref ty}
    : q.links i [] = some (.address ref) → ref.offset = 0
      → local_type F ref.root = some ty → Publication q ref.root id trail
      → AllocationAddress F q i id trail

/-- A write requires both a resource for the actual pointer and the
    source name of the current owner. A saved allocation can be part
    of a guarded input, or can be installed during this invocation. -/
inductive StorageTarget (F : Frame D) (args : RegisterTypes) (q : State) (i owner : Local)
    : Path → Concrete → Prop where
  | published {id path trail c nz bounded}
    : StorageOwner q i owner id trail path
      → args.returns ⟨id,[]⟩ = .storage c path trail nz bounded
      → StorageTarget F args q i owner path c
  | alias {ref id path trail c nz bounded ty}
    : q.links i [] = some (.address ref) → ref.offset = 0
      → local_type F ref.root = some ty → StorageOwner q ref.root owner id trail path
      → args.returns ⟨id,[]⟩ = .storage c path trail nz bounded
      → StorageTarget F args q i owner path c
  | installed {id trail key payload c suffix nz bounded}
    : q.links i [] = some (.stored id trail key (owner,payload))
      → q.guardedOwner args owner payload (.projected id trail) = some key
      → q.live owner = true → q.hidden owner = false
      → args.returns ⟨id,[]⟩ = .storage c (field 1 ++ suffix) trail nz bounded
      → StorageTarget F args q i owner (payload ++ suffix) c
  | uninit {key off payload c}
    : q.links i [] = some (.captured key off (some (key,owner,payload)))
      → q.guardedOwner args owner payload (.captured key off) = some key
      → q.live owner = true → q.hidden owner = false
      → args.nested key off = some (true,.maybe_uninit_of c)
      → HasLayout D (.maybe_uninit_of c)
      → layout_for D (.maybe_uninit_of c) = maybe_uninit_layout c (layout_for D c)
      → StorageTarget F args q i owner (payload ++ (field 1 ++ field 0)) c
/-- A provider names the containing allocation and the exact slots
    within it. Following a reported component requires that component
    to have been published at the declared path. -/
inductive SlotObject (F : Frame D) (args : RegisterTypes) (q : State)
    (i : Local) (parent : Concrete) (fields : PointerFields) : Prop where
  | result {id trail ty} : Publication q i id trail → local_type F i = some ty →
      args.returns ⟨id,[]⟩ = .slots parent fields trail → SlotObject F args q i parent fields

/-- A stored pointer requires the provider's target permission, even
    when its machine type is just a non-null pointer. -/
inductive PublishedTarget (F : Frame D) (args : RegisterTypes) (q : State) :
    Local → Concrete → Bool → Prop where
  | whole {i id t cap} : Publication q i id [] →
      (args.returns ⟨id,[]⟩).readableCell = some (t,cap) → PublishedTarget F args q i t cap
  | field {i id trail fields t cap ty} : Publication q i id trail → local_type F i = some ty →
      args.returns ⟨id,[]⟩ = .views fields → (trail,t,cap) ∈ fields → PublishedTarget F args q i t cap
  | address {i t cap ref} : q.alias i = some ref → ref.offset = 0 →
      PublishedTarget F args q ref.root t cap → PublishedTarget F args q i t cap

/-- Prefix both components by the same projection from a published
    result. The index convention and element permission stay fixed. -/
def regionAt (path : Trail) (r : RegionView) : RegionView :=
  {r with data := path ++ r.data, length := path ++ r.length}

/-- The provider of a region is either a call or an input holder.
    A single link designates the value supplying both components. -/
inductive RegionSource (args : RegisterTypes) (q : State) (i : Local) : RegionView → Prop where
  | result {id path r} : Publication q i id path →
      args.returns ⟨id,[]⟩ = .indexed (regionAt path r) → RegionSource args q i r
  | input {a r exact} : q.links i [] = some (.parameter a exact) → (a,r) ∈ args.regions →
      RegionSource args q i r

/-- Both components of the assembled header have to match the
    provider. A coincident element type or equal length alone cannot
    justify switching between published regions. -/
structure AssembledRegion (D : Declarations) (args : RegisterTypes) (q : State)
    (x a id count : Nat) (r : RegionView) : Prop where
  source : PublicationAt q x r.data id []
  contract : args.returns ⟨id,[]⟩ = .indexed r (some count)
  size : q.links x r.length = some (.number (unsigned_word D.target) count)
  views : ∀ v, (a,v) ∈ args.regions → v = r

/-- A region remains available after removing a prefix and suffix.
    Every view of the publication must support the same shift. The
    exact length difference is separate from the source length bound. -/
structure Subregion (D : Declarations) (args : RegisterTypes) (q : State) (x i : Local)
    (a : Local) (data size : Trail) (off start cut : Nat) (bound : Distance) : Prop where
  live : q.live i
  origin : ∃ exact, q.links i [] = some (.parameter a exact)
  pointer : q.links x data = some (.advanced i data off)
  length : q.links x size = some (.distance i size (unsigned_word D.target) (.exact cut))
  known : q.links i size = some (bound.link (unsigned_word D.target))
  within : start ≤ cut
  views : ∀ view, (a,view) ∈ args.regions →
    view.data = data ∧ view.length = size ∧ view.elementAccess.isSome = true ∧
    view.tags = [] ∧ off = start * (layout_for D view.element).size

def State.restrictRegion (q : State) (x a : Local) (size : Trail) (k : IntTy) (bound : Distance) :=
  (q.record x [] (.parameter a)).record x size (bound.link k)

/-- A protected cell may come from a whole result, an active result
    component, or a region. The final index records the permission
    supplied at that exact cell. Only a full share permits a store. -/
inductive SharedResult (F : Frame D) (args : RegisterTypes) (q : State)
    (i : Local) : Concrete → Bool → Prop where
  | element {j r cap} : RegionSource args q j r → r.elementAccess = some cap → r.referent = none → r.tags = [] →
      q.links i [] = some (.element j r (unsigned_word D.target) (layout_for D r.element).size) →
      SharedResult F args q i r.element cap
  | indexed {j r count ty} : RegionSource args q j r → r.elementAccess = none →
      q.links i [] = some (.same j r.data) → local_type F i = some ty →
      q.atLeast j r.length (unsigned_word D.target) count →
      0 < count → HasLayout D (.array_of r.element count) →
      SharedResult F args q i (.array_of r.element count) false
  | whole {id c cap} : Publication q i id [] →
      (args.returns ⟨id,[]⟩).readableCell = some (c,cap) → SharedResult F args q i c cap
  | field {id path fields c ty cap} : Publication q i id path →
      args.returns ⟨id,[]⟩ = .views fields → (path,c,cap) ∈ fields →
      local_type F i = some ty → SharedResult F args q i c cap

/-- A writable publication exposes a single parent invariant. The
    proof of a partial update must restore that same invariant, whether
    it is just the machine type or a more precise decoded cell. -/
inductive UpdateBase (F : Frame D) (args : RegisterTypes) (q : State) (i : Local) :
    Nat → Concrete → Origin → (Value → Prop) → Prop where
  | plain {parent} : SharedResult F args q i parent true →
      UpdateBase F args q i 0 parent .value (HasType D parent)
  | holder {a d cell} : q.links i [] = some (.captured a d) →
      args.nested a d = none → cell ∈ args.views d → args.cap d = true →
      UpdateBase F args q i cell.offset cell.ty (.refined fun _ => cell.accept D) (cell.accept D)
  | selected {source} {cell : CellView} : q.links i [] = some (.protectedResult cell true source) →
      UpdateBase F args q i cell.offset cell.ty (.refined fun _ => cell.accept D) (cell.accept D)

/-- A read can start at the publication or at a saved displacement.
    In both cases the byte proof is relative to the original holder. -/
inductive ReadBase (F : Frame D) (args : RegisterTypes) (q : State)
    (i : Local) (parent : Concrete) (cap : Bool) : Nat → Prop where
  | direct : SharedResult F args q i parent cap → ReadBase F args q i parent cap 0
  | interior {id start nz} : q.links i [] = some (.interior id start nz) →
      (args.returns ⟨id,[]⟩).readableCell = some (parent,cap) → ReadBase F args q i parent cap start

/-- A nonzero displacement needs a witnessed extent, possibly reaching
    its end. Zero can also preserve a known non-null address. Neither
    permits a read. Aliases contribute their own displacement. -/
inductive WithinAllocation (F : Frame D) (args : RegisterTypes) (homes : Homes) (q : State) :
    Local → Nat → Prop where
  /-- Computing the address with displacement zero needs a valid pointer
      representation. Reading from the computed address still requires
      its own permission and initialized storage. -/
  | unchanged {i} : q.live i = true → local_type F i = some (.scalar .non_null) →
      WithinAllocation F args homes q i 0
  /-- Zero displacement preserves the address of a non-null field,
      even when no element of an empty region can be read. -/
  | base {i j parent k} : q.live j = true → local_type F j = some parent →
      FieldType D parent k (.scalar .non_null) → q.links i [] = some (.same j [(0,k)]) →
      WithinAllocation F args homes q i 0
  /-- A share at every element certifies the extent of the prefix,
      including the address immediately past the final element. -/
  | elements {i j r cap ty count off} : RegionSource args q j r → r.elementAccess = some cap →
      q.links i [] = some (.same j r.data) → local_type F i = some ty →
      q.atLeast j r.length (unsigned_word D.target) count →
      0 < count → off ≤ count * (layout_for D r.element).size →
      WithinAllocation F args homes q i off
  | slots {i parent fields off} : SlotObject F args q i parent fields →
      off ≤ (layout_for D parent).size → WithinAllocation F args homes q i off
  /-- Writable storage can justify pointer arithmetic without a
      readable cell. Require the provider's explicit range promise. -/
  | allocation {i off id trail c path nz actual} : Publication q i id trail →
      args.returns ⟨id,[]⟩ = .storage c path trail nz true → q.live i = true →
      local_type F i = some actual → off ≤ (layout_for D c).size →
      WithinAllocation F args homes q i off
  | published {i off c cap start} : ReadBase F args q i c cap start →
      start + off ≤ (layout_for D c).size →
      WithinAllocation F args homes q i off
  | captured {i a d cap c off source} : q.links i [] = some (.captured a d source) →
      args.nested a d = some (cap,c) → off ≤ (layout_for D c).size →
      WithinAllocation F args homes q i off
  | graph {i key off source} {cell : ReadCell} : q.links i [] = some (.graph key (some cell) source) →
      off ≤ (layout_for D cell.ty).size → WithinAllocation F args homes q i off
  | protectedResult {i off cap source} {cell : CellView} : q.links i [] = some (.protectedResult cell cap source) →
      off ≤ cell.offset + (layout_for D cell.ty).size → WithinAllocation F args homes q i off
  | view {i a d off} {cell : CellView} : q.links i [] = some (.captured a d) →
      args.nested a d = none → cell ∈ args.views d →
      off ≤ cell.offset + (layout_for D cell.ty).size →
      WithinAllocation F args homes q i off
  | guarded {i a off} {g : VariantCell} {x : VariantPayload} : q.links i [] = some (.captured a g.holder) →
      args.nested a g.holder = none → g ∈ args.variants → x ∈ g.payloads →
      off ≤ x.offset + (layout_for D x.ty).size →
      WithinAllocation F args homes q i off
  | home {a c off} : (a,a,c) ∈ homes → off ≤ (layout_for D c).size →
      WithinAllocation F args homes q a off
  | derived {i ref off} : q.alias i = some ref →
      WithinAllocation F args homes q ref.root (ref.offset + off) →
      WithinAllocation F args homes q i off

/-- An array address can be displaced inside a protected allocation
    or an initialized stack array. Both sources must establish the
    same element type and the displacement from the original base. -/
inductive ArrayBase (F : Frame D) (args : RegisterTypes) (homes : Homes) (q : State)
    (a : Local) : Concrete → Nat → Nat → Prop where
  | published {elem total cap off} : ReadBase F args q a (.array_of elem total) cap off →
      ArrayBase F args homes q a elem total off
  | home {elem total ref} : q.alias a = some ref → (ref.root,ref.root,.array_of elem total) ∈ homes →
      q.filled ref.root = true → ArrayBase F args homes q a elem total ref.offset

/-- An address may designate a protected object or a constituent
    of an initialized home. Its type fixes the stride of an array
    even when a different element type would fit in the same bytes. -/
inductive ObjectAt (F : Frame D) (args : RegisterTypes) (homes : Homes) (q : State)
    (a : Local) : Concrete → Prop where
  | whole {c cap} : ReadBase F args q a c cap 0 → ObjectAt F args homes q a c
  | home {ref parent c} : q.alias a = some ref → (ref.root,ref.root,parent) ∈ homes →
      q.filled ref.root = true → PartOf D parent (q.sources ref.root) ref.offset c .value →
      ObjectAt F args homes q a c
  /-- A slice can advance through the same array repeatedly. Check
      the element stride, logical extent and concrete byte extent. -/
  | window {elem total start count off} :
      ArrayBase F args homes q a elem total off →
      off = start * (layout_for D elem).size → start + count ≤ total →
      off + (layout_for D (.array_of elem count)).size ≤ (layout_for D (.array_of elem total)).size →
      ObjectAt F args homes q a (.array_of elem count)

/-- Preserve the source name when adjusting an address. The other
    source is the pending data component of a slice. -/
def State.shiftName (q : State) (a : Local) : Option (Local × Path) := do
  let [(x,i,path)] := q.pending | none
  guard (a == x)
  if (q.placeAlias a).isSome then return (i,path)
  guard (path == field 0)
  return (i,[.behind])

/-- Computing an address can copy a visible base, issue a shared
    reference or be internal to cleanup. Cleanup needs a named address, with
    all remaining transfers under that name. It consumes no source
    events. Each transfer still needs an independent cleanup proof,
    including exclusive access for destruction through a pointer. -/
def State.shiftEvents (q : State) (a : Local) (raw : List Borrow.Places.Event) :
    Option (List Borrow.Places.Event) := do
  if let (i,⟨p,.copy⟩) :: xs := raw then
    if q.live a && !q.hidden a && readName q.pending a == (i,p) &&
        q.pending.all (fun item => item.1 == a) && q.pending.length ≤ 1 then return xs
  let (i,path) ← q.shiftName a
  if let (j,⟨p,.share _⟩) :: xs := raw then
    guard (i == j && path == p)
    return xs
  guard (q.placeAlias a).isSome
  guard (raw.all fun (j,u) => i == j && path.isPrefixOf u.path && (u.action matches .move | .destroy))
  return raw

def State.displace (q : State) (x i : Local) (path : Path) (ref : Alias) (off : Nat) :=
  {q.prepare x [(x,i,path)] (addressLink {ref with offset := ref.offset + off}) with
    computed := enable q.computed x}

def elementAccesses (root : Local) (pre : Path) (start count : Nat) (kind : Borrow.Access) :
    List Borrow.Places.Event :=
  (List.range count).map fun j => (root,⟨pre ++ .left :: field (start + j),kind⟩)

/-- Borrowing the whole referent covers any subrange within it.
    A borrow of the residual interval must additionally exclude every
    named element. Reusing an unchanged header needs no stride. -/
def IntervalPath (D : Declarations) (args : RegisterTypes) (q : State) (i off cut : Nat) (path : Path) :=
  (path = [.behind] ∧ off = 0 ∧ cut = 0) ∨
  ∃ r lo, RegionSource args q i r ∧ r.data = [(0,0)] ∧ r.length = [(0,1)] ∧
    lo ≤ cut ∧ 0 < (layout_for D r.element).size ∧ off = lo * (layout_for D r.element).size ∧
    (path = [.behind] ∨ (path = [.behind,.right] ∧ r.indexing.covers lo (cut-lo)))

/-- Record the address independently of the register holding its old
    base. Only an offset instruction with a proved extent uses this. -/
def State.shiftLinks (q : State) (a : Local) (off : Nat) : Aliases
  | [] => some (match (q.links a []).map Link.detached with
    | some (.projected id []) => .interior id off true
    | some (.interior id start _) => .interior id (start + off) true
    | some (.address ref) => .address {ref with offset := ref.offset + off}
    | _ => .nonzero)
  | _ => none

/-- A derived pointer keeps the same allocation and source name.
    Recovering a typed subobject at the new offset requires a separate
    proof at the access. An ordinary pointer value grants no such access. -/
inductive ShiftUse (F : Frame D) (args : RegisterTypes) (q : State) (x a : Local)
    (off : Nat) (tail : Body) (raw : List Borrow.Places.Event) :
    State → List Borrow.Places.Event → Prop where
  | value {xs} (retain : Bool) : q.shiftEvents a raw = some xs →
      ShiftUse F args q x a off tail raw
        (q.prepare x [] (if retain then q.shiftLinks a off else nonzeroLink)) xs
  | share {root pre ref base elem count start len key xs} :
      q.placeAlias a = some ref → q.pending = [(a,root,pre)] → root = q.owner ref.root →
      Projection F ref.root ref.place (.behind :: pre) (.array_of elem count) base →
      ref.offset = base → off = start * (layout_for D elem).size →
      0 < len → start + len ≤ count →
      raw = elementAccesses root pre start len (.share key) ++ xs →
      ShiftUse F args q x a off tail raw (q.prepare x [] nonzeroLink) xs
  /-- The data and length of the new header must come from the same
      live source. The source event determines which interval it borrows. -/
  | interval {i path len cut h t rest act xs} :
      q.live i = true → q.pending = [(a,i,field 0)] → q.links a [] = some (.same i [(0,0)]) →
      q.links len [] = some (.distance i [(0,1)] (unsigned_word D.target) (.exact cut)) →
      q.hidden len = true → len ≠ x → IntervalPath D args q i off cut path →
      tail = .seq (.assign h (.construct t 0 [.copy x,.copy len])) rest →
      loan act → raw = (i,⟨path,act⟩) :: xs →
      ShiftUse F args q x a off tail raw (q.prepare x [] (advancedLink i [(0,0)] off)) xs
  | derived {i path ref} : q.placeAlias a = some ref → q.pending = [(a,i,path)] →
      ShiftUse F args q x a off tail raw (q.displace x i path ref off) raw

/-- Connect the physical base and cumulative offset of a read to its
    source event. A dereference through a derived register names that
    register, even if the allocation is a stack home. -/
inductive Location (F : Frame D) (q : State) (stack : Bool) :
    Place → Local → Nat → Local → Path → Concrete → Prop where
  | direct {i p path c off} : Projection F i p (.behind :: path) c off →
      Location F q stack p i off (if stack then q.owner i else i)
        (if stack then path else .behind :: path) c
  | derived {i p path c off ref} : q.alias i = some ref →
      Projection F i p path c off →
      Location F q stack p ref.root (ref.offset + off) i path c

/-- Coalesce a by-value projection only at a declared overlapping
    place. Never remove a pointer crossing or a pending base path. -/
def overlapPath (slots : List (Local × Path)) (i : Local) (pre path : Path) : Path :=
  match slots.find? fun (j,p) => i == j && pre.isPrefixOf p && p.isPrefixOf (pre ++ path) &&
      !(path.drop (p.length - pre.length)).contains .behind with
  | some (_,p) => p.drop pre.length
  | none => path

def State.stackPath (q : State) (args : RegisterTypes) (i : Local) (path : Path) : Path :=
  if args.overlapping.isEmpty then path else
  match path, q.pending.lookup i, q.placeAlias i with
  | .behind :: rest, some (root,pre), some _ =>
    .behind :: overlapPath args.overlapping root pre rest
  | _,_,_ => overlapPath args.overlapping i [] path

/-- Source place names can coalesce fields without changing which
    physical projection and allocation support a load or a store. -/
inductive StackLocation (F : Frame D) (args : RegisterTypes) (q : State) :
    Place → Local → Nat → Local → Path → Concrete → Prop where
  | ordinary {p a off i path c} : Location F q true p a off i path c →
      StackLocation F args q p a off i path c
  | view {p a off i path c} : Location F q true p a off i path c →
      StackLocation F args q p a off i (q.stackPath args i path) c

/-- Address arithmetic needs representability only. A non-null base
    and a representable displacement bound every smaller displacement.
    This fact supplies no permission to read or write a cell. -/
def coversOffset (fields : List (Nat × Concrete)) (off : Nat) :=
  fields.any fun x => decide (off ≤ x.1)

/-- A hidden cursor based on a live stack array can name the
    element in that array. Require the exact element type, stride
    and extent of the window. This supplies only the source label.
    Address formation still needs a projection and a byte bound. -/
def State.windowElement (q : State) (D : Declarations) (homes : Homes) (a : Local)
    (pre : Path) (offset : Nat) (elem : Concrete) (count k : Nat) : Option (Local × Path) := do
  guard (pre == [.behind] && offset == 0 && q.hidden a && (q.pending.lookup a).isNone && k < count)
  let ref ← q.alias a
  let (_,slot,.array_of item total) ← homes.find? (·.1 == ref.root) | none
  guard (slot == ref.root && q.filled slot && decide (item = elem))
  let stride := (layout_for D elem).size
  let first := ref.offset / stride
  guard (stride != 0 && ref.offset == first * stride && first + count ≤ total)
  return (q.owner slot,.left :: field (first + k))

/-- Projecting an input pointer requires an explicit footprint. A stack
    address uses the allocation's extent and drops the physical dereference
    from the source path. -/
inductive Address (F : Frame D) (args : RegisterTypes) (homes : Homes) (q : State) :
    Place → Local → Path → Alias → Prop where
  /-- Computing the address of a field at offset zero preserves the
      pointer itself. No ownership of the referent follows from this. -/
  | unchanged {i p path c root src}
    : q.live i = true → q.hidden i = false → q.projectPointer i path = some (root,src) →
      (local_type F i = some (.scalar .non_null) ∨
        (local_type F i = some (.scalar .raw_pointer) ∧ (q.links i []).any Link.nonNull = true)) →
      Projection F i p path c 0 →
      Address F args homes q p root src ⟨i,0,p⟩
  | input {root i p path c off name src}
    : q.live root = true → q.original root = true → local_type F root = some (.scalar .non_null) →
      Location F q false p root off i path c → q.projectPointer i path = some (name,src) →
      coversOffset (args.cellsAt root) off = true →
      Address F args homes q p name src ⟨root,off,p⟩
  | home {a p path c off storage}
    : (a,a,storage) ∈ homes → q.filled a = true →
      Projection F a p (.behind :: path) c off →
      off + (layout_for D c).size ≤ (layout_for D storage).size →
      Address F args homes q p (q.owner a) path ⟨a,off,p⟩

  /-- A nested address records its displacement from the original
      allocation. It keeps the source name of the pending pointer.
      Proving this bound alone confers no right to read the bytes. -/
  | bounded {root i p path c off name src}
    : q.live i = true → Location F q false p root off i path c →
      q.projectPointer i path = some (name,src) →
      WithinAllocation F args homes q root (off + (layout_for D c).size) →
      Address F args homes q p name src ⟨root,off,q.projectionFrom i p⟩
  | captured {i a d p path c off source}
    : q.links i [] = some (.captured a d source) → Projection F i p path c off →
      WithinAllocation F args homes q i (off + (layout_for D c).size) →
      Address F args homes q p (q.contents args i a d path).1 (q.contents args i a d path).2 ⟨i,off,p⟩
  | through {i path x ty c ref}
    : q.pending.lookup x = some (i,path) → q.alias x = some ref →
      local_type F x = some (.scalar .non_null) → concrete (context_for F) ty = some c →
      Address F args homes q (.deref (.copy x) ty) i path ref
  /-- A known array index denotes the same physical field as the
      corresponding projection. The source can group the whole element
      range or name the chosen component inside that range. -/
  | element {a place pre start elem count idx v k i path name label ref}
    : Projection F a place pre (.array_of elem count) start →
      (∀ l, q.Facts l → l idx = some v) → as_usize (context_for F) v = some k →
      Address F args homes q (.field_of place 0 k) i (path ++ field k) ref →
      ((name = i ∧ (label = path ++ [.left] ∨ label = path ++ .left :: field k)) ∨
        (i = a ∧ path = pre ∧
          q.windowElement D homes a pre start elem count k = some (name,label))) →
      Address F args homes q (.element_of place (.copy idx)) name label ref
  /-- The length justifies the index. The computed pointer needs an
      independent bound, and retains the original source access. -/
  | cursor {a i idx k ty elem count path}
    : q.pending = [(a,i,field 0)] →
      (q.headerFact i [(0,1)] = some (.number (unsigned_word D.target) count) ∨
        q.headerFact i [(0,1)] = some (.lower (unsigned_word D.target) count)) →
      q.live a = true → WithinAllocation F args homes q a (k * (layout_for D elem).size) →
      q.links idx [] = some (.number (unsigned_word D.target) k) → k < count →
      concrete (context_for F) ty = some elem → HasLayout D elem →
      k * (layout_for D elem).size + (layout_for D elem).size ≤
        (layout_for D (.array_of elem count)).size →
      (path = [.behind,.left] ∨ path = [.behind,.left] ++ field k) →
      Address F args homes q (.further (.deref (.copy a) ty) (.copy idx)) i path
        (q.displaced a (k * (layout_for D elem).size) (.further (.deref (.copy a) ty) (.copy idx)))

end Rust.Storage.Linear
