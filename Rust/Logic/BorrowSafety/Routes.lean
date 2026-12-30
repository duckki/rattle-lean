-- Local: Borrow requirements for simultaneous transfers and call effects.
module

public import Rust.Logic.BorrowSafety.Environment

@[expose] public section
namespace Rust.Borrow.Flow
open Rattle.Language (Function Local local_types)
open Rattle.Typing (Side Key)
open Places

def FromInput (r : Route) (s : Slot) := ∃ a ∈ r.inputs, Under a.slot s

-- Call effects use the original environment. A consumed reborrow
-- identifies its parent's cell by the loan path and a relative suffix.
def writeBack (env : Environment) (slot : Slot) : Slot × Requirement → Option Slot
  | (s,.install (receiver,.behind :: rest)) => do
      let some ⟨root,[k],true⟩ := env.origins receiver | none
      let some ⟨a,false⟩ := env.active k | none
      guard (a.child == receiver && (a.mutable || root.isNone) && slot == (a.owner,a.path ++ rest))
      return s
  | _ => none

def installedFrom (env : Environment) (r : Route) (slot : Slot) : Option Slot := do
  guard (!slot.2.isEmpty && (!r.writesResult || r.dest.2.isEmpty))
  guard (slot ∉ r.links.map Prod.fst ∧ slot ∉ r.links.map Prod.snd)
  r.requires.findSome? (writeBack env slot)

-- Each effect must find its own writeback. Two sources for the same
-- parent would have to equal the same lookup result. The parent cannot
-- double as an argument or the result.
def ProjectedReceiver (src : Source) (env : Environment) (r : Route) (s cell : Slot) :=
  ∃ owner path k p,
    env.origins cell.1 = some ⟨some (.input p),[k],true⟩
    ∧ env.active k = some ⟨⟨owner,cell.1,k,path,true⟩,false⟩
    ∧ env.origins cell.1 = some (originOf env ⟨owner,cell.1,k,path,true⟩)
    ∧ Through src env owner true [] path
    ∧ path.contains .behind = true
    ∧ (if r.writesResult then owner ≠ r.dest.1 else True)
    ∧ (∀ a ∈ r.inputs, a.slot.1 ≠ owner)
    ∧ let target := (owner,path ++ cell.2.drop 1)
      src.kind target = src.kind cell
      ∧ src.regions.region target = src.regions.region cell
      ∧ installedFrom env r target = some s

-- Moving a mutable reference out of a borrowed cell is legal only
-- when the same operation fills the hole, as in a swap.
def Consumed (r : Route) (s : Slot) :=
  (∃ a ∈ r.inputs, a.move = true ∧ Under a.slot s ∧ Side.behind ∉ s.2)
  ∨ ∃ t, (t,Requirement.install s) ∈ r.requires

-- A receiver can itself be a field of a by-value argument.
def holder (cell : Slot) : Slot :=
  (cell.1,cell.2.takeWhile (· != .behind))

-- An exclusive output excludes every other view of an overlapping
-- part. Shared views may overlap each other. A deeper projection
-- must be the only part and separately justify the intermediate cells.
def Reborrows.Separated (v : Reborrows) (kind : Slot → Option Bool) :=
  ∀ x ∈ v.parts,
  ∀ y ∈ v.parts, x.1 ≠ y.1 → kind x.1 = some true → ¬ x.2 <+: y.2 ∧ ¬ y.2 <+: x.2

-- The receiver itself is consumed. Reconstructing it in the result
-- must forward the newly installed component at the same relative path.
def ReturnedCell (r : Route) (cell d : Slot) :=
  ∃ w ∈ r.outputs (holder cell), d = (w.1,w.2 ++ cell.2.drop (holder cell).2.length)

/-- For a single returned view of an exclusive receiver, a nested
    reference remains attached to its original cell. The source path
    includes the subobject that the result pointer now points to.
    The view and its projection are part of the explicit call contract. -/
def ProjectedCell (r : Route) (cell d : Slot) :=
  let root := holder cell
  let result := holder d
  (∃ a ∈ r.inputs, a.move = true ∧ Under a.slot root) ∧
  Side.behind ∈ d.2 ∧ r.outputs root = [result] ∧ r.writes root = [] ∧ r.writes cell = [] ∧
  ∃ view ∈ (r.views root).toList, view.retained = none ∧
    ∃ part ∈ view.parts, view.parts = [part] ∧ part.1 = result ∧
      part.2 ≠ [] ∧
      cell.2 = root.2 ++ [.behind] ++ part.2 ++ d.2.drop (result.2.length + 1)

-- An exclusive payload inside a borrowed cell cannot be detached by
-- a plain link. It stays inside the returned receiver, or a simultaneous
-- installation replaces it. Lending the payload uses CanView instead.
def DirectTransfer (r : Route) (s d : Slot) :=
  (∀ other ∈ r.outputs s, other = d)
  ∧ (Side.behind ∈ s.2 →
      ReturnedCell r s d ∨ ProjectedCell r s d ∨
      ((s.1,[]),Requirement.extract) ∈ r.requires ∨ ∃ w ∈ r.requires, w.2 = .install s)

instance (r : Route) (s d : Slot) : Decidable (DirectTransfer r s d) := by
  unfold DirectTransfer ReturnedCell ProjectedCell
  infer_instance

/-- A projected operand carries its components at the same relative
    paths. A move requires permission to remove the subobject. A copy
    of a shared reference leaves every exclusive component behind that
    very reference, even when the operand was loaded through a pointer. -/
def OperandTransfer (src : Source) (r : Route) (s d : Slot) :=
  r.outputs s = [d] ∧ r.writes s = [] ∧
  ∃ a ∈ r.inputs, Under a.slot s ∧ Side.behind ∈ a.slot.2 ∧
    d.2 = r.dest.2 ++ s.2.drop a.slot.2.length ∧
    (if a.move then (src.permissions a.slot.1 a.slot.2).mutation.take = true
     else src.kind a.slot = some false ∧ src.kind r.dest = some false ∧
       (s.2.drop a.slot.2.length).head? = some .behind ∧
       r.outputs a.slot = [r.dest] ∧ r.writes a.slot = [] ∧ r.views a.slot = none ∧
       r.links.filter (fun p => p.2 == r.dest) = [(a.slot,r.dest)])

instance (src : Source) (r : Route) (s d : Slot) : Decidable (OperandTransfer src r s d) := by
  unfold OperandTransfer
  infer_instance

-- A reborrow escaping a consumed receiver must fit the lifetime of
-- that receiver even when the stored reference itself lives longer.
def WithinReceiver (src : Source) (cell d : Slot) :=
  ∃ a b,
    src.regions.region (holder cell) = some a
    ∧ src.regions.region d = some b
    ∧ Outlives src.regions a b

def protectedPath (src : Source) (env : Environment) (r : Route) (s : Slot)
    (path : Path) : Bool :=
  (dereferences s.1 (s.2 ++ [.behind]) path).all (fun t =>
    (r.outputs t).isEmpty && (r.writes t).isEmpty && (env.lenders t src.kind).isEmpty &&
    (env.lookup s).any (fun outer => (env.lookup t).any fun inner =>
        inner.root != some .thread &&
          (outer.root.isNone || (inner.keys.all outer.keys.contains &&
            (outer.root == inner.root || inner.root == some .fresh)))))

/-- A single exclusive view may cross another mutable reference.
    Check the entire path, including the receiver. Every intermediate
    pointer must remain protected by the outer loan, carry no additional
    lifetime restriction and have no separate output or writeback.
    A local receiver carries each traversed loan key into the view.
    An escaping receiver must already cover the keys and have the same
    root as the pointer it crosses, or cross independent storage. -/
def Reborrows.guarded (src : Source) (env : Environment) (r : Route) (s : Slot)
    (v : Reborrows) (x : Slot × Path) : Prop :=
  v.parts = [x] ∧ v.retained = none ∧ Side.behind ∉ s.2 ∧ src.kind x.1 = some true ∧
  protectedPath src env r s x.2 = true ∧
  Through src env s.1 true [] (s.2 ++ [.behind] ++ x.2)

def CanView (src : Source) (env : Environment) (r : Route) (s : Slot) (v : Reborrows) :=
  let results := r.outputs s
  let targets := results ++ r.writes s
  let pieces := v.parts.map Prod.fst
  r.views s = some v
  ∧ (src.kind s).isSome
  ∧ env.absent s = false
  ∧ v.parts ≠ []
  ∧ targets.Nodup
  ∧ targets.Perm (pieces ++ v.retained.toList)
  ∧ (∀ x ∈ v.parts,
      (Side.behind ∉ x.2 ∨ v.guarded src env r s x)
      ∧ (src.kind x.1).isSome
      ∧ (src.kind x.1 = some true → src.kind s = some true))
  ∧ v.Separated src.kind
  ∧ (src.kind s = some false
      ∨ Consumed r s
      ∨ (Side.behind ∈ s.2
          ∧ ⟨(s.1,[]),true⟩ ∈ r.inputs
          ∧ (∃ p, env.lookup (holder s) = some ⟨some (.input p),[],true⟩)
          ∧ (∀ d, (holder s,d) ∉ r.links)
          ∧ ∀ d ∈ targets,
              WithinReceiver src s d
              ∧ Through src env s.1 (src.kind d == some true) [] s.2))
  ∧ match v.retained with
    | none => True
    | some cell =>
        r.writes s = [cell]
        ∧ src.kind cell = src.kind s
        ∧ (∃ p, env.lookup (holder cell) = some ⟨some (.input p),[],true⟩)
        ∧ (if (r.outputs (holder cell)).isEmpty then
              ∀ d ∈ results, WithinReceiver src cell d
            else
              ∀ x ∈ v.parts,
                x.2 = [] ∧ src.kind x.1 = src.kind cell ∧ ReturnedCell r cell x.1)

/-- A call installs a reference through a consumed mutable receiver.
    Check the source, lifetime and uniqueness against the pre-call state.
    Splitting an exclusive reference requires checked, disjoint views. -/
def InputInstall (src : Source) (env : Environment) (r : Route) (s cell : Slot) :=
  s ≠ cell
  ∧ ⟨(cell.1,[]),true⟩ ∈ r.inputs
  ∧ (if (r.views s).bind Reborrows.retained == some cell then
        ∀ d,
          (holder cell,d) ∈ r.links
          → (s,(d.1,d.2 ++ cell.2.drop (holder cell).2.length)) ∈ r.links
      else
        ∀ d, (holder cell,d) ∉ r.links)
  -- Only the outer receiver has a writeback. A second outstanding
  -- reborrow would require updating another parent as well.
  ∧ (Side.behind ∈ cell.2 ∧ ∀ o ∈ (parents env cell.1 [] cell.2).drop 1, o.keys = [])
  ∧ Through src env cell.1 true [] cell.2
  ∧ ((∃ p, env.lookup (holder cell) = some ⟨some (.input p),[],true⟩)
      ∨ (cell.2.head? = some .behind ∧ ProjectedReceiver src env r s cell))
  ∧ ∃ m n root,
      (if (r.views s).isSome then
          (src.kind cell).isSome = true
        else
          src.kind cell = some m)
      ∧ src.kind s = some m
      ∧ src.regions.region cell = some n
      ∧ (∃ ks,
          env.lookup s = some ⟨some root,ks,true⟩
          ∧ ks.all src.regions.lasting.contains = true)
      ∧ WithinRegion src env s (some root) (some n)
      ∧ (∀ t, (t,Requirement.install cell) ∈ r.requires → t = s)
      ∧ (∀ c ∈ src.components cell, ∃ t, (t,Requirement.install c.1) ∈ r.requires)
      ∧ (if (r.views s).isSome then
            True
          else
            m = true
            → Consumed r s
              ∧ (∀ d, (s,d) ∉ r.links)
              ∧ ∀ i, (s,Requirement.install i) ∈ r.requires → i = cell)

-- A callee may leave a value in a cell and return a view of it.
-- Carry the receiver bound past the first result, including subsequent
-- moves and calls. Returning the whole updated receiver lends no view.
def transferBounds (env : Environment) (r : Route) (s : Slot)
    (kind : Slot → Option Bool) :=
  let inherited := env.lenders s kind
  -- The holder slot names the receiver's region, as in WithinReceiver.
  -- The original value keeps its own provenance in Environment.lookup.
  let limit :=
    fun cell =>
      let owner := holder cell
      some (.input owner) :: env.lenders owner kind
  match r.views s with
  | none => inherited
  | some v =>
      let borrowed :=
        if s.2.contains .behind
            && kind s == some true
            && !r.requires.any (fun w => w.2 == Requirement.install s) then
          limit s
        else
          []
      let retained :=
        match v.retained with
        | some cell => if (r.outputs (holder cell)).isEmpty then limit cell else []
        | none => []
      inherited ++ borrowed ++ retained

/-- Compare the reference components of two views relative to their
    respective bases. A write must preserve the mutability and region
    of every reference field in the receiving place. -/
def storedComponents (src : Source) (dest : Slot) :=
  (src.components dest).map fun (slot,m) =>
    (slot.2.drop dest.2.length,m,src.regions.region slot)

/-- An exclusive view may have taken a field from the input, making
    its parent unusable. The active child can still write to that same
    input. Identify it by the exact slot and forbid further indirection. -/
def RetiredInput (src : Source) (env : Environment) (a : Loan) (o : Origin) :=
  let p := a.path.dropLast
  let slot := (a.owner,p)
  a.path = p ++ [.behind] ∧ Side.behind ∉ p ∧ src.kind slot = some true ∧
    env.lookup slot = none ∧ o.root = some (.input slot)

instance (src : Source) (env : Environment) (a : Loan) (o : Origin) :
    Decidable (RetiredInput src env a o) := by
  unfold RetiredInput
  infer_instance

/-- Follow an exclusive loan from its child's pointee back to the
    borrowed place. Each next parent replaces the leading dereference
    of the previous path. Keep the entire suffix, including intervening
    dereferences and field projections. -/
def ownerPrefix (active : Key → Option Active) (owner : Local) : Path → List Key → Path
  | pre,[] => pre
  | pre,k :: ks =>
    match active k with
    | none => pre
    | some entry =>
      let path := entry.loan.path ++ pre.drop 1
      if entry.loan.owner == owner then path else ownerPrefix active owner path ks

def ownerPath (env : Environment) (i owner : Local) : Path :=
  ownerPrefix env.active owner [.behind] (((env.origins i).map Origin.keys).getD [])

/-- All updates through reborrows must agree with the actual path back
    to each live parent. Check the original binding, exclusive access,
    and the reference layout at every step. The last step may use the
    exact original input of a retired owner. -/
def StoreChain (src : Source) (env : Environment) (dest : Slot) : Local → List Key → Prop
  | _,[] => True
  | child,k :: ks =>
    ∃ a o, env.active k = some ⟨a,false⟩ ∧ env.origins child = some o ∧
      a.key = k ∧ a.child = child ∧ a.owner ≠ child ∧ a.owner ≠ dest.1 ∧
      a.mutable = true ∧ a.path.contains .behind = true ∧
      (ks = [] ∨ a.path.head? = some .behind) ∧
      o.root.isSome = true ∧ o.keys = k :: ks ∧ o.valid = true ∧
      ((o = originOf env a ∧ Through src env a.owner true [] a.path) ∨
        (ks = [] ∧ RetiredInput src env a o)) ∧
      (let pre := if child == dest.1 then [.behind] else ownerPath env dest.1 child
       ownerPath env dest.1 a.owner = a.path ++ pre.drop 1) ∧
      storedComponents src (a.owner,ownerPath env dest.1 a.owner ++ dest.2.drop 1) =
        storedComponents src dest ∧
      StoreChain src env dest a.owner ks

def ProjectedStore (src : Source) (env : Environment) (dest : Slot) (o : Origin) :=
  o.keys ≠ [] ∧ env.origins dest.1 = some o ∧ StoreChain src env dest dest.1 o.keys

/-- A region-free store can use independent storage or a declared
    lifetime bound from the original input component to this exact
    receiving slot. The current holder need not be the input itself. -/
def Regions.permitsStore (regions : Regions) (dst : Slot) : Option Root → Prop
  | some .static | some .fresh => True
  | some (.input key) => (key,dst) ∈ regions.stores
  | some (.choices s rest) => ∀ p ∈ s :: rest, (p,dst) ∈ regions.stores
  | some .thread | some (.provider _) | none => False

instance (regions : Regions) (dst : Slot) (root : Option Root) :
    Decidable (regions.permitsStore dst root) := by
  cases root with
  | none => exact isFalse id
  | some r => cases r <;> unfold Regions.permitsStore <;> infer_instance

/-- A loan may be used to refer from one field of an exclusive input
    to a disjoint field of that same input. The lender and receiver
    must use the same pointer, and no extra indirection may intervene.
    Its parent loans retain their ordinary lifetime requirements. -/
def sameHolder (env : Environment) (dst : Slot) (o : Origin) (k : Key) : Bool := Id.run do
  let some ⟨a,false⟩ := env.active k | return false
  let some parent := env.origins dst.1 | return false
  let some (.input _) := parent.root | return false
  let .behind :: fromPath := a.path | return false
  let .behind :: toPath := dst.2 | return false
  return decide (a.owner = dst.1 ∧ a.key = k ∧ a.child ≠ dst.1 ∧
    Side.behind ∉ fromPath ∧ Side.behind ∉ toPath ∧
    ¬ fromPath <+: toPath ∧ ¬ toPath <+: fromPath ∧
    o.root = parent.root ∧ o.keys = k :: parent.keys)

/-- Record each possible source separately, before joining the origins.
    A component choice can keep several loans live at the same slot. -/
def publication (env : Environment) (dst : Slot) (o : Origin) : Option (Key × Option Slot) := do
  let k ← o.keys.head?
  if sameHolder env dst o k then some (k,some dst) else none

def publications (env : Environment) (r : Route) : List (Key × Option Slot) :=
  if r.dest.2.head? == some .behind then r.links.filterMap fun (s,dst) =>
    (env.lookup s).bind (publication env dst)
  else []

def writesHolder (r : Route) (i : Local) : Bool :=
  (r.writesResult && r.dest.1 == i && r.dest.2.head? != some .behind) ||
  r.inputs.any fun a => a.move && a.slot.1 == i && a.slot.2.isEmpty

def StoreLifetime (src : Source) (env : Environment) (r : Route) (d : Slot) (o : Origin) :=
  o.keys.all src.regions.lasting.contains = true ∨
    (r.writesResult = true ∧ r.dest.2.head? = some .behind ∧ src.reference d.1 = some true ∧
     writesHolder r d.1 = false ∧
     (publication env d o).isSome = true ∧ o.keys.tail.all src.regions.lasting.contains = true)

instance (src : Source) (env : Environment) (r : Route) (d : Slot) (o : Origin) :
    Decidable (StoreLifetime src env r d o) := by unfold StoreLifetime; infer_instance

/-- Stores into caller storage outlive the current frame. A named
    region is checked by the ordinary link rule. Without one, every
    alternative of both the value and its enclosing lenders needs an
    explicit bound on this destination. A supporting loan must remain live
    through exit or until the receiving field is destroyed. -/
def StoreBound (src : Source) (env : Environment) (r : Route) (s dst : Slot) :=
  ∃ o, env.lookup s = some o ∧ StoreLifetime src env r dst o ∧
    ((src.regions.region dst).isSome = true ∨
      (∀ root ∈ o.root :: transferBounds env r s src.kind, src.regions.permitsStore dst root))

/-- This write targets a place in an owned binding. Only a direct
    exclusive loan can establish that fact. Neither the path to the
    borrowed place nor the path within it may cross another pointer.
    The parent must track exactly the same reference components. -/
def LocalStore (src : Source) (env : Environment) (dest : Slot) :=
  ∃ k a, env.origins dest.1 = some ⟨none,[k],true⟩ ∧ env.active k = some ⟨a,false⟩ ∧
    a.key = k ∧ a.child = dest.1 ∧ a.owner ≠ dest.1 ∧ a.mutable = true ∧
    Side.behind ∉ a.path ∧ dest.2.head? = some .behind ∧ Side.behind ∉ dest.2.drop 1 ∧
    storedComponents src (a.owner,a.path ++ dest.2.drop 1) = storedComponents src dest

/-- A direct shared loan keeps a local place immobile. A temporary
    reborrow of an opaque cursor can use the backing loan only with a
    separate provider declaration. The checker verifies both loans,
    including the mode and the exact owner of a direct path. -/
def Enclosure.protects (c : Enclosure) (active : Key → Option Active) (k : Key) : Bool :=
  match active k with
  | some ⟨a,false⟩ =>
    a.key == k && !a.path.contains .behind && c.guards.any fun key =>
      match active key with
      | some ⟨b,false⟩ =>
        key == b.key && !b.mutable && !b.path.contains .behind &&
        ((!a.mutable && a.owner == b.owner && b.path.isPrefixOf a.path) ||
          (a.mutable && c.delegates.contains (k,key)))
      | _ => false
  | _ => false

def Enclosure.covers (c : Enclosure) (active : Key → Option Active) : Option Origin → Bool
  | some ⟨none,[k],true⟩ => c.protects active k
  | _ => false

def Enclosure.independent : Option Origin → Bool
  | some ⟨some .static,[],true⟩ => true
  | _ => false

/-- The old contents and each new value are independently covered.
    Neither an input root, a second lender, a mutable reference nor an
    unaccounted alternative can acquire a frame-local lifetime this way.
    Retaining an old view is conservative because its dependencies and
    the dependencies of its replacement all survive until teardown. -/
def EnclosedLink (src : Source) (env : Environment) (base s d : Slot) :=
  src.kind d = some false ∧ src.kind s = some false ∧
  src.regions.region d = none ∧ env.lenders d src.kind = [] ∧
  src.regions.enclosure.covers env.active (env.lookup d) = true ∧
  ((env.absent s = true ∧ env.lookup s = none ∧ src.conditional base d = true) ∨
   (env.absent s = false ∧ env.lenders s src.kind = [] ∧
    (src.regions.enclosure.covers env.active (env.lookup s) = true ∨
     Enclosure.independent (env.lookup s) = true)))

instance (src env base s d) : Decidable (EnclosedLink src env base s d) := by
  unfold EnclosedLink
  infer_instance

/-- An opaque interior write has no inline parent to update. A single
    loan still naming its original child belongs to the writeback rules. -/
def detachedReceiver (env : Environment) (i : Local) : Bool :=
  match env.origins i with
  | some ⟨none,[k],true⟩ => (env.active k).any (fun a => a.loan.child != i)
  | some ⟨none,_ :: _ :: _,true⟩ => true
  | _ => false

/-- Private payloads can be exposed by lending a guard. The guard's
    own representation is independent of the object behind the view.
    Direct local loans and caller-rooted loans still write back. -/
def privateView (env : Environment) (i : Local) :=
  env.scope.any (fun c => c.holders.contains i) && detachedReceiver env i

/-- Only a declared private holder reached through a local exclusive
    loan qualifies. Ordinary stores into caller-owned memory still
    discharge StoreBound for all alternatives. -/
def EnclosedStore (src : Source) (env : Environment) (r : Route) :=
  r.dest.1 ∈ src.regions.enclosure.holders ∧
  src.reference r.dest.1 = some true ∧ r.dest.2.head? = some .behind ∧
  Side.behind ∉ r.dest.2.drop 1 ∧
  privateView env r.dest.1 = true ∧
  r.constants = [] ∧ r.requires = [] ∧ r.inactive = [] ∧
  (∀ link ∈ r.links, EnclosedLink src env r.dest link.1 link.2)

instance (src env r) : Decidable (EnclosedStore src env r) := by
  unfold EnclosedStore
  infer_instance

/-- A write through a reborrow must be reflected at each parent when
    that loan ends. Otherwise an old reference could be used again. -/
def StoreThrough (src : Source) (env : Environment) (r : Route) :=
  Through src env r.dest.1 true [] r.dest.2
  ∧ (src.contains r.dest.1 r.dest.2 = true
      → LocalStore src env r.dest ∨ EnclosedStore src env r ∨
        ((∀ o ∈ parents env r.dest.1 [] r.dest.2,
          (o.keys = [] ∧ o.root.isSome)
          ∨ (r.dest.2.head? = some .behind
              ∧ Side.behind ∉ r.dest.2.drop 1
              ∧ ProjectedStore src env r.dest o))
        ∧ ∀ s dst,
            (s,dst) ∈ r.links
            → env.absent s = false
            → StoreBound src env r s dst))

/-- Only explicit absence can remove a component from a choice. An
    unknown component or a recorded origin (even an expired one)
    remains a dependency. -/
def Environment.omitted (env : Environment) (s : Slot) : Bool :=
  env.absent s && (env.lookup s).isNone

/-- A shared receiver can update references only in local interior
    storage. Identify its direct, active loan in the pre-call state.
    No external root, reborrow chain or reservation qualifies. -/
def localReceiver (env : Environment) (i : Local) : Option Loan := do
  let some ⟨none,[k],true⟩ := env.origins i | none
  let some ⟨a,false⟩ := env.active k | none
  guard (a.key == k && a.child == i && a.owner != i && !a.mutable && !a.path.contains .behind)
  return a

def writesReceiver (i : Local) : Slot × Requirement → Bool
  | (_,.install (j,.behind :: _)) => j == i
  | _ => false

/-- Only a complete replacement at one shared receiver can retire
    old views. Arbitrary calls and reference transfers never do. -/
def changedOwner (env : Environment) (r : Route) : Option Local :=
  if r.links.isEmpty && r.inputs.any Input.move then
    match r.requires with
    | (_,.install (i,_)) :: _ =>
      if r.requires.all (writesReceiver i) then
        (localReceiver env i).map Loan.owner
      else none
    | _ => none
  else none

/-- The effect replaces the entire set of shared components of
    the borrowed place. The parent and receiver must agree on the
    layout, including regions. No returned view or other input can
    stand in for the parent. -/
def InteriorTarget (src : Source) (env : Environment) (r : Route) (s cell : Slot) (a : Loan) :=
  let place := (a.owner,a.path)
  let base : Slot := (cell.1,[.behind])
  let target := (a.owner,a.path ++ cell.2.drop 1)
  src.interior cell = true ∧ src.kind (cell.1,[]) = some false ∧
    src.kind s = some false ∧ src.kind cell = some false ∧ src.kind target = some false ∧
    cell.2.head? = some .behind ∧ s.1 ≠ cell.1 ∧
    (r.writesResult = true → a.owner ≠ r.dest.1) ∧
    (∀ x ∈ r.inputs, x.slot.1 ≠ a.owner) ∧
    storedComponents src place = storedComponents src base ∧
    (∀ c ∈ src.components base, ∃ x ∈ r.requires, x.2 = .install c.1) ∧
    installedFrom env r target = some s ∧ changedOwner env r = some a.owner

instance (src env r s cell a) : Decidable (InteriorTarget src env r s cell a) := by
  unfold InteriorTarget
  infer_instance

/-- Shared writes to local storage retain the source loan keys and
    every lifetime bound. Subsequent uses must still find live loans.
    Inactive alternatives require evidence of absence at the source. -/
def LocalInstall (src : Source) (env : Environment) (r : Route) (s cell : Slot) :=
  ⟨(cell.1,[]),true⟩ ∈ r.inputs ∧
    ∃ a, localReceiver env cell.1 = some a ∧ InteriorTarget src env r s cell a ∧
      ((env.omitted s = true ∧ src.conditional (cell.1,[.behind]) cell = true ∧
          src.conditional (a.owner,a.path) (a.owner,a.path ++ cell.2.drop 1) = true)
        ∨ ∃ o, env.lookup s = some o ∧ Ready env o ∧
          WithinRegion src env s o.root (src.regions.region cell))

/-- A private interior effect consumes its payload. It accounts for
    every shared component and never doubles as a result-producing
    transfer of a reference or as a writeback to an inline owner. -/
def EnclosedInstall (src : Source) (env : Environment) (r : Route) (s cell : Slot) :=
  (r.inputs.any fun x => x.move && x.slot.1 == s.1 && x.slot.2.isPrefixOf s.2) = true ∧
  cell.1 ∈ src.regions.enclosure.holders ∧
  src.interior cell = true ∧ src.reference cell.1 = some false ∧
  cell.2.head? = some .behind ∧ s.1 ≠ cell.1 ∧
  (env.origins cell.1).any (fun o => o.root.isNone && !o.keys.isEmpty) = true ∧
  detachedReceiver env cell.1 = true ∧
  r.links = [] ∧ r.constants = [] ∧
  (r.inputs.any fun x => x.slot == (cell.1,[])) = true ∧
  (∀ x ∈ r.requires, writesReceiver cell.1 x = true) ∧
  (∀ c ∈ src.components (cell.1,[.behind]), ∃ x ∈ r.requires, x.2 = .install c.1) ∧
  (∀ t ∈ r.requires, t.2 = .install cell → t.1 = s) ∧
  EnclosedLink src env (cell.1,[.behind]) s cell

instance (src env r s cell) : Decidable (EnclosedInstall src env r s cell) := by
  unfold EnclosedInstall
  infer_instance

def CanInstall (src : Source) (env : Environment) (r : Route) (s cell : Slot) :=
  InputInstall src env r s cell ∨ LocalInstall src env r s cell ∨ EnclosedInstall src env r s cell

/-- A required result cannot be supplied solely by absent fields. -/
def Route.supplied (r : Route) (env : Environment) (d : Slot) : Bool :=
  r.links.any fun (s,t) => t == d && !env.inactive s && (env.lookup s).isSome

def CompatibleSources (src : Source) (env : Environment) (s t d : Slot) :=
  src.kind s = some false ∧ src.kind d = some false ∧
    (env.omitted s = true ∨
      (env.absent s = false ∧ ∃ a, env.lookup s = some a ∧
        (env.omitted t = true ∨ ∃ b, env.lookup t = some b ∧
          (a.root.map Root.group = b.root.map Root.group →
           a.root.bind src.regions.ofRoot = b.root.bind src.regions.ofRoot))))

-- All present input components of a shared read must agree on the
-- named region. Mixing different kinds of root keeps the choice local.
def Uniform (src : Source) (env : Environment) (r : Route) :=
  ∀ s t d, (s,d) ∈ r.links → (t,d) ∈ r.links → s ≠ t → CompatibleSources src env s t d

/-- Only an effect consuming one owned place without a result, storage
    updates or reference escapes can declare unobserved components. -/
def Discards (src : Source) (r : Route) (s : Slot) : Bool :=
  r.effectInput.any (fun a => a.move && !a.slot.2.contains .behind && a.slot != s) &&
    r.arguments.isEmpty && r.links.isEmpty && r.constants.isEmpty && r.inactive.isEmpty &&
    r.requires.all (fun b => b.2 == .unread) && (src.kind s).isSome

/-- A single active loan of a whole referent identifies the parent
    whose contents are exchanged. A projection, a moved child or
    a longer chain still retires all old views conservatively. -/
def extractionOwner (env : Environment) (a : Slot) : Option Local := do
  let ⟨_,[k],true⟩ ← env.lookup a | none
  let ⟨loan,false⟩ ← env.active k | none
  guard (a == (loan.child,[]) && loan.key == k && loan.mutable &&
    loan.path == [.behind] && loan.owner != loan.child)
  return loan.owner

def conditionalReferent (src : Source) (i : Local) : Bool :=
  src.reference i == some true &&
    (src.components (i,[.behind])).all fun c => src.conditional (i,[.behind]) c.1

/-- A consuming extraction exchanges the whole conditional payload
    for an empty state. The provider must make every transferred cell
    inactive. Require a single exclusive receiver, no competing effects
    and an exact correspondence of reference paths on both sides. -/
def CanExtract (src : Source) (env : Environment) (r : Route) (a : Slot) :=
  a.2 = [] ∧ r.inputs = [⟨a,true⟩] ∧ src.kind a = some true ∧ env.absent a = false ∧
  r.writesResult = true ∧ r.dest.1 ≠ a.1 ∧ Side.behind ∉ r.dest.2 ∧
  r.requires = [(a,.extract)] ∧ r.constants = [] ∧ r.inactive = [] ∧ r.links ≠ [] ∧
  (extractionOwner env a).all (conditionalReferent src) = true ∧
  (∀ c ∈ src.components (a.1,[.behind]), src.conditional (a.1,[.behind]) c.1 = true) ∧
  r.links.Perm ((src.components (a.1,[.behind])).map fun (s,_) =>
    (s,(r.dest.1,r.dest.2 ++ s.2.drop 1)))

/-- A program-lifetime shared reference can be an alternative to a
    live shared input. The route still takes its origin, keys and
    lender bounds from all the linked inputs. No local dependency
    can be replaced by the constant or declared absent. -/
def ConstantSource (src : Source) (env : Environment) (r : Route) (dst : Slot) :=
  dst ∉ r.links.map Prod.snd ∨
    (dst ∈ r.statics ∧ src.kind dst = some false ∧
      ∀ pair ∈ r.links, pair.2 = dst →
        src.kind pair.1 = some false ∧ env.inactive pair.1 = false)

/-- Every pointer enclosing a thread-bound component must itself
    come from the same thread-bound result. A stored inner reference
    can never extend the lifetime of the pointer that supplied it. -/
def Route.threadPath (r : Route) (d : Slot) : Bool :=
  (dereferences d.1 [] d.2).all r.threads.contains

def CanRoute (src : Source) (env : Environment) (r : Route) :=
  (∀ a ∈ r.inputs, Moving src env a r.unread)
  ∧ (Side.behind ∉ (if r.writesResult then r.dest.2 else []) ∨ StoreThrough src env r)
  ∧ ((r.links.map Prod.snd).Nodup ∨ Uniform src env r)
  ∧ (∀ item ∈ (if r.writesResult then src.components r.dest else []),
      if item.1 ∈ r.inactive then
        src.conditional r.dest item.1 = true
      else if item.1 ∈ r.constants.map Prod.fst then
        item.2 = decide (item.1 ∈ r.fresh)
      else
        ∃ s, (s,item.1) ∈ r.links)
  ∧ (∀ s dst,
      (s,dst) ∈ r.links
      → FromInput r s
        ∧ r.underResult dst
        ∧ (if env.inactive s then
              src.conditional r.dest dst = true ∨ (env.omitted s = true ∧ r.supplied env dst = true)
            else
              ∃ o m,
                env.lookup s = some o
                ∧ Ready env o
                ∧ src.kind s = some m
                ∧ (if (r.views s).isSome then
                      (src.kind dst).isSome = true
                    else
                      src.kind dst = some m)
                ∧ WithinRegion src env s o.root (src.regions.region dst)
                ∧ (if (r.views s).isSome then
                      True
                    else
                      m = true → DirectTransfer r s dst ∨ OperandTransfer src r s dst)))
  ∧ (∀ dst ∈ r.constants.map Prod.fst,
      r.underResult dst
      ∧ src.kind dst = some (decide (dst ∈ r.fresh))
      ∧ dst ∉ r.inactive
      ∧ ConstantSource src env r dst
      ∧ (dst ∈ r.threads
          → dst ∉ r.statics ∧ r.threadPath dst = true ∧ src.regions.region dst = none)
      ∧ (dst ∈ r.fresh → dst ∉ r.statics ∧ dst ∉ r.threads))
  ∧ (∀ s req,
      (s,req) ∈ r.requires
      → FromInput r s
        ∧ match req with
          | .extract => CanExtract src env r s
          | .unread => Discards src r s = true
          | .views spec => CanView src env r s spec
          | .install i => CanInstall src env r s i
          | .region region =>
              ∃ o,
                env.lookup s = some o
                ∧ Ready env o
                ∧ WithinRegion src env s o.root (some region)
          | .outsideFrame =>
              (env.absent s = true ∧ env.lookup s = none)
              ∨ ∃ o root, env.lookup s = some o ∧ Ready env o ∧ o.root = some root)

end Rust.Borrow.Flow
