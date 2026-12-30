-- Local: Tags, protected views and reads and writes of typed cells.
module

public import Rust.Logic.Typing.Storage.Linear.Addresses

@[expose] public section
namespace Rust.Storage.Linear
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.References Rust.Transfers Rust.Borrow.Places

variable {D : Declarations}

/-- A discriminant read touches only the tag bytes. Its alignment must
    follow from the enclosing layout and the offset of those bytes. -/
def tagAlign (D : Declarations) (s : Shape) : Nat :=
  max 1 (min (int_align D.target s.tag.size) D.target.pointer_align)

structure TagLayout (D : Declarations) (c : Concrete) (s : Shape) : Prop where
  shape : shape_of D c = some s
  layout : layout_of D c = some (aggregate_layout D.target c s)
  fits : s.tag.start + s.tag.size ≤ s.size
  size : s.variants.length ≤ 2 ^ 32
  base : tagAlign D s ∣ s.align
  start : tagAlign D s ∣ s.tag.start

/-- Reading a tag either implements a source observation, or selects the
    active payload while consuming the same place. In the second case
    every possible continuation must still account for the consumption. -/
inductive TagUse (i : Local) (path : Path) :
    List Borrow.Places.Event → List Borrow.Places.Event → Prop where
  | read {xs} : TagUse i path ((i,⟨path,.inspect⟩) :: xs) xs
  | consume {a xs} : (a = .move ∨ a = .destroy) →
      TagUse i path ((i,⟨path,a⟩) :: xs) ((i,⟨path,a⟩) :: xs)

/-- The discriminant can be observed directly, through its metadata
    path, or during consumption of an enclosing component. In the last
    case require an actual ancestor in the projection trail. The move
    or destructive access stays pending on every selected branch. -/
inductive TagAccess (i : Local) (path : Path) (count : Nat) (trail : Trail) :
    List Borrow.Places.Event → List Borrow.Places.Event → Prop where
  | whole {raw xs} : TagUse i path raw xs → TagAccess i path count trail raw xs
  | metadata {xs} :
      TagAccess i path count trail ((i,⟨path ++ List.replicate count .right,.inspect⟩) :: xs) xs
  | inside {a xs depth} : (a = .move ∨ a = .destroy) →
      componentPath trail = path → depth < trail.length →
      TagAccess i path count trail
        ((i,⟨componentPath (trail.take depth),a⟩) :: xs)
        ((i,⟨componentPath (trail.take depth),a⟩) :: xs)

/-- Repeated observations constrain each other only at the same field. -/
def admitsTag (k : Nat) (o : Origin) (trail : Trail := []) : Bool :=
  o.observations.all fun (p,j) => decide (p ≠ trail ∨ k = j)

/-- A protected view may restrict the outer tag of its decoded value.
    The same condition can be transported to a projected cell. -/
def viewOrigin : Option Nat → Origin
  | some k => .selected k
  | none => .value

/-- An address rooted in a published pointer can survive removal
    of the intermediate register. Its displacement still contributes
    to the byte offset checked by the provider. -/
inductive PublishedAddress (F : Frame D) (q : State) (i : Local) : Nat → Trail → Nat → Prop where
  | component {id path ty} : Publication q i id path → local_type F i = some ty →
      PublishedAddress F q i id path 0
  | interior {id d nz} : q.links i [] = some (.interior id d nz) → PublishedAddress F q i id [] d

/-- A graph root can come from an input holder, a result projection
    or an earlier read. The same graph governs all subsequent steps. -/
inductive GraphSource (F : Frame D) (args : RegisterTypes) (q : State) (i : Local) :
    Nat → Option (Local × Local × Path) → Prop where
  | input {a r} : q.links i [] = some (.captured a r) → args.nested a r = none →
      r ∈ args.roots → GraphSource F args q i r none
  | result {id path ty key} : Publication q i id path → local_type F i = some ty →
      args.returns ⟨id,[]⟩ = .graph args.readGraph key path → GraphSource F args q i key none
  | child {key source} : q.links i [] = some (.graph key none source) →
      GraphSource F args q i key source

/-- A unique cell can be read without replacing the underlying publication
    or inspected owner. A choice of layouts still requires a checked split. -/
inductive GraphView (F : Frame D) (args : RegisterTypes) (q : State) (i : Local)
    (cell : ReadCell) : Prop where
  | selected {key source} : q.links i [] = some (.graph key (some cell) source) →
      GraphView F args q i cell
  | unique {key source} : GraphSource F args q i key source →
      args.readGraph.lookup key = some [cell] → GraphView F args q i cell

/-- The first level of a shared reference chain can be the result of
    a call or a checked element of a live region. The second level is
    identified by a lookup key and a concrete Rattle type. -/
inductive PointerSlot (F : Frame D) (args : RegisterTypes) (q : State)
    (i : Local) : Concrete → Bool → Nat → Bool → Prop where
  | field {parent fields off t cap} : SlotObject F args q i parent fields →
      (off,t,cap) ∈ fields → PointerSlot F args q i t cap off true
  | direct {id t cap parent trail ty} : Publication q i id trail → local_type F i = some ty →
      args.returns ⟨id,[]⟩ = .pointer t cap parent trail → PointerSlot F args q i t cap 0 false
  | element {j r key t} : RegionSource args q j r → r.elementAccess = some false →
      r.referent = some (key,t) → r.tags = [] →
      q.links i [] = some (.element j r (unsigned_word D.target) (layout_for D r.element).size) →
      PointerSlot F args q i t false 0 false

/-- A precise view of the bytes at this location. Both origins
    carry the same invariant on decoded values and the same separation
    between a read share and an exclusive update. -/
inductive ViewSource (F : Frame D) (args : RegisterTypes) (q : State)
    (place : Place) : Local → Path → CellView → Bool → Prop where
  | holder {i a d name path cell} :
      q.links i [] = some (.captured a d) → args.nested a d = none →
      cell ∈ args.views d → Location F q false place i cell.offset name path cell.ty →
      ViewSource F args q place name path cell (args.cap d)
  | result {i id name path cell cap trail ty} :
      Publication q i id trail → local_type F i = some ty →
      args.returns ⟨id,[]⟩ = .refined cell cap trail →
      Location F q false place i cell.offset name path cell.ty →
      ViewSource F args q place (q.publishedName args i name path).1
        (q.publishedName args i name path).2 cell cap

/-- Active input fields have a declared tag. Reads of their components
    add evidence to the same per-slot origin as saved stack values. -/
def State.payloadView (q : State) (x : VariantPayload) : CellView :=
  {x.view true with tags := ([],x.tag) :: (q.sources x.key).observations}

/-- A protected pointer supplies a view either through a whole nested
    cell or through a field of its holder. Both require the same byte
    projection and tag checks for all loads from that view. -/
inductive ProtectedView (F : Frame D) (args : RegisterTypes) (q : State) :
    Place → Local → Path → Concrete → CellView → Nat → Prop where
  | whole {i a d cap parent p off name path c source} : q.links i [] = some (.captured a d source) →
      args.nested a d = some (cap,parent) → Location F q false p i off name path c →
      ProtectedView F args q p (q.protectedName args i name a d path).1
        (q.protectedName args i name a d path).2 c (args.nestedView a d cap parent) off
  | field {i a d p name path off c} {cell : CellView} :
      q.links i [] = some (.captured a d) → args.nested a d = none → cell ∈ args.views d →
      Location F q false p i (cell.offset + off) name path c →
      ProtectedView F args q p name path c cell off
  | graph {i key source p name path c off} {cell : ReadCell} :
      q.links i [] = some (.graph key (some cell) source) →
      Location F q false p i off name path c →
      ProtectedView F args q p (q.graphName args name path).1 (q.graphName args name path).2 c cell.view off
  /-- A singleton contract stays available through copies and
      reloads. Check the selected result path and the byte location
      independently of the source name kept for the load. -/
  | publication {i id trail ty cap p name path off c} {cell : CellView} :
      Publication q i id trail → local_type F i = some ty →
      args.returns ⟨id,[]⟩ = .refined cell cap trail →
      Location F q false p i (cell.offset + off) name path c →
      ProtectedView F args q p (q.publishedName args i name path).1
        (q.publishedName args i name path).2 c cell off
  | protectedResult {i cap p name path off c source} {cell : CellView} :
      q.links i [] = some (.protectedResult cell cap source) →
      Location F q false p i (cell.offset + off) name path c →
      ProtectedView F args q p (q.publishedName args i name path).1
        (q.publishedName args i name path).2 c cell off
  | indexed {i j p name path off c pos} {r : RegionView} :
      RegionSource args q j r → r.elementAccess = some false → r.tags ≠ [] →
      q.links i [] = some (.element j r (unsigned_word D.target) (layout_for D r.element).size pos) →
      Location F q false p i off name path c →
      ProtectedView F args q p name path c (r.cell fun t => decide (pos = some t)) off
  | guarded {i a p name path off c} {g : VariantCell} {x : VariantPayload} :
      q.links i [] = some (.captured a g.holder) → args.nested a g.holder = none →
      g ∈ args.variants → x ∈ g.payloads → args.cap g.holder = true → q.filled x.key = true →
      Location F q false p i (x.offset + off) name path c →
      ProtectedView F args q p name path c (q.payloadView x) off

def observedLink : ValueFact → Link
  | .exactValue v => .literal v
  | .atMost k n => .upper k n
  | .functions ids => .functions ids
  | .nonzero => .nonzero

/-- A projection of a protected aggregate retains the fact at the
    selected path. Length and element facts are independent. Publishing
    the first element requires a positive bound for *every* allowed
    read of this header, including reads at a different instruction. -/
inductive HeaderField (D : Declarations) (args : RegisterTypes) (h : HeaderView)
    (c : Concrete) (trail path : Trail) : Link → Prop where
  | length : h.length = trail ++ path →
      HeaderField D args h c trail path (h.bound.link (unsigned_word D.target))
  | data {r : RegionView} {cap off t} :
      (h.publication,r) ∈ args.regions → r.length = h.length →
      r.data = trail ++ path → 0 < h.bound.minimum →
      r.elementAccess = some cap → r.referent = none → r.tags = [] →
      h.publication ∉ args.roots → args.nested h.publication 0 = some (cap,r.element) →
      ExactPartFrom D c .value off t path →
      HeaderField D args h c trail path (.captured h.publication 0)

def fieldLink (path : Trail) (ref : Link) : Aliases :=
  fun p => if p = path then some ref else none

/-- A read can recover facts about its result from a protected slot.
    Both a stored pointer and a header require the original address
    and a read share from the corresponding provider. -/
inductive ProtectedRead (F : Frame D) (args : RegisterTypes) (q : State) :
    Place → Local → Path → Concrete → Aliases → Prop where
  | observed {place name path c off trail fact} {cell : CellView} :
      ProtectedView F args q place name path c cell off →
      ExactPartFrom D cell.ty (.tags cell.tags) off c trail →
      (trail,fact) ∈ cell.fields →
      ProtectedRead F args q place name path c
        (fun p => if p.isEmpty then some (observedLink fact) else none)
  | graph {i place off name path trail child c} {cell : ReadCell} :
      GraphView F args q i cell →
      Location F q false place i off name path c →
      (c = .scalar .non_null ∨ c = .scalar .raw_pointer) →
      ExactPartFrom D cell.ty (.tags cell.tags) off c trail →
      (trail,child) ∈ cell.edges →
      ProtectedRead F args q place (q.graphName args name path).1 (q.graphName args name path).2 c
        (fun p => if p.isEmpty then some (.graph child none
          (q.graphOwner args F.locals.length name path)) else none)
  /-- The supplier of the slot and the holder used at a join can
      have different identifiers. Both must agree on the full target
      type and permission. A shared slot cannot promise extra input
      views on a newly acquired pointer. -/
  | reference {i place name path key t a cap off write} : PointerSlot F args q i t cap off write →
      (a ∉ args.roots ∨ cap = true) → args.nested a key = some (cap,t) →
      Location F q false place i off name path (.scalar .non_null) →
      ProtectedRead F args q place (q.publishedName args i name path).1
        (q.publishedName args i name path).2 (.scalar .non_null)
        (captureLink a key (capturedHome args a key i name path (q.links i [])))
  | pointer {a r place off j key i path t} :
      HolderBase args q a r → r ∈ args.roots →
      Location F q false place a off i path t →
      args.captureAt r off = some (j,key) →
      (t = .scalar .non_null ∨ t = .scalar .raw_pointer) →
      ProtectedRead F args q place i path t (captureLink j key)
  | fixed {i place name path k} {cell : FixedCell} :
      HolderBase args q i cell.holder → cell.holder ∈ args.roots →
      args.cap cell.holder = false → args.fixedCells.lookup k = some cell →
      Location F q false place i cell.offset name path cell.ty →
      ProtectedRead F args q place name path cell.ty (fixedLink k)
  | projection {i a d source place name path t h off c trail suffix ref} :
      q.links i [] = some (.captured a d source) → a ∈ args.roots →
      args.nested a d = some (false,t) → args.headers.lookup (a,d) = some h →
      Location F q false place i off name path c → ExactPartFrom D t .value off c trail →
      HeaderField D args h c trail suffix ref →
      ProtectedRead F args q place (q.protectedName args i name a d path).1
        (q.protectedName args i name a d path).2 c (fieldLink suffix ref)
  | header {i a d place name path t h} :
      q.links i [] = some (.captured a d) → a ∈ args.roots →
      args.nested a d = some (false,t) → args.headers.lookup (a,d) = some h →
      Location F q false place i 0 name path t →
      ProtectedRead F args q place (q.protectedName args i name a d path).1
        (q.protectedName args i name a d path).2 t (headerLinks D h)
  | indirect {i id start off place name path key} {cell : RegionCell} :
      PublishedAddress F q i id cell.path start → args.returns ⟨id,[]⟩ = .indirect cell →
      start + off = cell.offset → Location F q false place i off name path cell.ty →
      (∀ r, (key,r) ∈ args.regions → r = cell.view) →
      ProtectedRead F args q place name path cell.ty (headerLinks D (cell.header key))

/-- Select bytes only from an initialized stack home or an explicit
    footprint on an original input or declared reference result. -/
inductive CellSource (F : Frame D) (args : RegisterTypes) (homes : Homes) (q : State) :
    Place → Local → Path → Concrete → Option Nat → Prop where
  | home {a p i path c off parent} : (a,a,parent) ∈ homes → q.filled a = true →
      StackLocation F args q p a off i path c → StackPart D parent (q.sources a) off c .value →
      CellSource F args homes q p i path c none
  | input {a p i path c off} : q.live a = true → q.original a = true →
      Location F q false p a off i path c → (off,c) ∈ args.cellsAt a →
      CellSource F args homes q p i path c none
  | protectedCell {p name path off c chosen} {cell : CellView} :
      ProtectedView F args q p name path c cell off →
      PartOf D cell.ty (.tags cell.tags) off c (viewOrigin chosen) →
      CellSource F args homes q p name path c chosen
  | published {i parent p off name path c cap start} : ReadBase F args q i parent cap start →
      Location F q false p i off name path c →
      PartOf D parent .value (start + off) c .value →
      CellSource F args homes q p (q.publishedName args i name path).1 (q.publishedName args i name path).2 c none

/-- Reading an integer or pointer proves its bytes contain a number
    independently of provenance. A niche-encoded tag has a defined case
    for every such number when its fallback and table are in range. -/
def scalarWord : Concrete → Bool
  | .scalar (.int _) | .scalar .non_null | .scalar .raw_pointer => true
  | _ => false

def tagWord (D : Declarations) (s : Shape) (t : Concrete) : Bool :=
  scalarWord t && decide ((layout_for D t).size = s.tag.size ∧
    (layout_for D t).align = tagAlign D s ∧ s.tags.length ≤ s.variants.length) &&
    s.untagged.any (· < s.variants.length)

/-- A tag needs its own bytes. A typed enclosing value can supply
    them, or a protected word at exactly the tag's displacement can
    justify a total encoding. This second case grants no payload access. -/
inductive TagSource (F : Frame D) (args : RegisterTypes) (homes : Homes) (q : State) :
    Place → Local → Path → Concrete → Shape → Option Nat → Prop where
  | cell {p i path c s chosen} : CellSource F args homes q p i path c chosen →
      TagSource F args homes q p i path c s chosen
  | word {p i path c s base a d off delta t} {cell : CellView}
    : q.links base [] = some (.captured a d) → args.nested a d = none → cell ∈ args.views d →
      Location F q false p base off i path c → off + s.tag.start = cell.offset + delta →
      PartOf D cell.ty (.tags cell.tags) delta t .value → tagWord D s t = true →
      TagSource F args homes q p i path c s none

/-- Combine a load with the pending operation that produced its base.
    A computed address already names its target. A loaded pointer
    crosses a real dereference, even when the displacement is zero. -/
def State.indirectRead (q : State) (i : Local) (path : Path) (x : Local) : Option Pending := do
  let .behind :: tail := path | none
  let (root,pre) ← q.pending.lookup i
  let name ← if q.pointsIntoPlace i then some (root,pre ++ tail) else do
    guard (q.live i && !q.hidden i)
    q.projectPointer i path
  return (x,name) :: q.pending.filter (fun p => p.1 != i)

/-- A load may supply a later operand or be the source assignment
    itself. The second case checks both events and binds the named local. -/
inductive LoadUse (F : Frame D) (c : Concrete) (q : State) (i : Local) (path : Path) (x : Local) :
    Pending → List Borrow.Places.Event → List Borrow.Places.Event → Prop where
  | through {remaining xs} : q.indirectRead i path x = some remaining →
      LoadUse F c q i path x remaining xs xs
  /-- One physical load can implement a whole interval of source
      moves. Keep the aggregate pending until its operand is consumed.
      A stack home hides its physical dereference. Through a pointer
      the source path includes it. The borrow judgment still sees
      the original individual moves. -/
  | window {root pre origin ref base elem count start len xs} :
      path = [.behind] → q.pending = [(i,root,pre)] → q.placeAlias i = some ref →
      ((root = q.owner ref.root ∧ origin = .behind :: pre) ∨ (root = ref.root ∧ origin = pre)) →
      Projection F ref.root ref.place origin (.array_of elem count) base →
      c = .array_of elem len → ref.offset = base + start * (layout_for D elem).size →
      start + len ≤ count →
      LoadUse F c q i path x [(x,root,pre)] (elementAccesses root pre start len .move ++ xs)
        ((root,⟨pre,.move⟩) :: xs)
  /-- A destructive read consumes the exact subobject and supplies a
      single pending operand. Its use still has to match the source
      name. The borrow proof checks the exclusive root and lenders. -/
  | take {xs} : path.head? = some .behind → path.tail ≠ [] → q.pending = [] →
      LoadUse F c q i path x [(x,i,path)] ((i,⟨path,.destroy⟩) :: xs)
        ((i,⟨path,.move⟩) :: xs)
  | later {xs} : LoadUse F c q i path x ((x,i,path) :: q.pending) xs xs
  | bind {e xs} : q.pending = [] → OperandUse D c (i,path) false e →
      LoadUse F c q i path x [] (e :: (x,⟨[],.write⟩) :: xs) xs

/-- A saved scalar can supply an intermediate address calculation.
    The same metadata checks apply to memory and register projections.
    The actual access through the pointer is still pending in the trace. -/
inductive RestoreUse (F : Frame D) (c : Concrete) (q : State) (i : Local)
    (path : Path) (x : Local) (refs : Aliases) :
    Bool → Pending → List Borrow.Places.Event → List Borrow.Places.Event → Prop where
  | ordinary {pending raw xs} : LoadUse F c q i path x pending raw xs →
      RestoreUse F c q i path x refs false pending raw xs
  | metadata {k j raw} : q.metadata i j x k raw = true → path = componentPath [(k,j)] →
      refs [] = some (.same i [(k,j)]) →
      RestoreUse F c q i path x refs true q.pending raw raw
  | saved {p raw} : q.savedMetadata i x p (refs []) raw = true → path = componentPath p →
      RestoreUse F c q i path x refs true q.pending raw raw

/-- A reload from a protected field denotes the same pointer as a
    still-live binding of that field. Its link includes the root and
    the byte offset. Never use a temporary awaiting its own access. -/
def State.previousBinding (q : State) (i root : Local) : Option Local := do
  let .captured a d ← q.links i [] | none
  guard (a == root && q.original root && q.live root && q.live i && !q.hidden i)
  (List.range i).find? fun j =>
    q.live j && !q.hidden j && (q.pending.lookup j).isNone &&
    q.links j [] == some (.captured a d)

/-- A pending pointer reload can name the target of a store. Require
    the complete pointer still to occupy its own source home. The
    physical write permission is checked separately by the writer. -/
def State.savedPointer (q : State) (i root : Local) : Bool :=
  i != root && q.live i && !q.hidden i && q.filled root && q.owner root == root &&
    match q.memory.entry root, q.alias i with
    | .saved fields _, none =>
      -- A zero-displacement pointer can be saved directly by holder
      -- and byte offset. Require that exact complete link on reload.
      match fields.lookup [] with
      | some (.captured a d none) => decide (q.links i [] = some (.captured a d))
      | _ => false
    | .saved fields _, some ref =>
      match fields.lookup [] with
      | some (.address old) => old == ref
      | some (.inputAddress a d old) =>
        -- A reload may have reconnected the address to its holder.
        -- Require both the exact displacement and the same live base.
        old == ref && q.live ref.root && q.links ref.root [] == some (.captured a d)
      | _ => false
    | _,_ => false

/-- A write through a pending address discharges the destination
    separately from its operand. A derived address resumes the original
    path. A reload preserves the dereference of the earlier binding. -/
def State.storeAccess (q : State) (i : Local) (path : Path) : Pending × Borrow.Places.Event :=
  match path, q.pending.lookup i, q.placeAlias i with
  | .behind :: tail, some (root,pre), some _ =>
    (q.pending.filter fun p => p.1 != i, (root,⟨pre ++ tail,.write⟩))
  | .behind :: _, some (root,[]), none =>
    if q.savedPointer i root then
      (q.pending.erase (i,root,[]), (root,⟨path,.write⟩))
    else (q.pending, (i,⟨path,.write⟩))
  | .behind :: _, some (root,.behind :: _), none =>
    match q.previousBinding i root with
    | some j => (q.pending.filter fun p => p.1 != i, (j,⟨path,.write⟩))
    | none => (q.pending, (i,⟨path,.write⟩))
  | _,_,_ => (q.pending, (i,⟨path,.write⟩))

/-- The destination of a store through a reloaded publication has
    the same source name as a read. A write still needs a full share. -/
def State.publishedStore (q : State) (args : RegisterTypes) (i name : Local) (path : Path) :=
  let target := q.publishedName args i name path
  q.storeAccess target.1 target.2

/-- A direct store into a protected allocation names the same
    logical component as a read. Derived aliases keep their own names. -/
def State.protectedStore (q : State) (args : RegisterTypes) (i name root : Local) (d : Nat) (path : Path) :=
  let target := q.protectedName args i name root d path
  q.storeAccess target.1 target.2

end Rust.Storage.Linear
