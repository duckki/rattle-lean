-- Local: Function-wide Rust borrow safety on ordered accesses to Rattle MIR.
module

public import Rust.BorrowSafety.Regions

@[expose] public section
namespace Rust.Borrow.Flow
open Rattle.Language (Function Local local_types)
open Rattle.Typing (Side Key)
open Places

/-- Which input locals may supply a reference that outlives the result.
    The caller supplies this lifetime relation with the source permissions. -/
abbrev OutlivesResult := Local → Prop

/-- The input graph records source order. Reference types, place permissions
    and the result's permitted input lifetimes come from the typed source.
    The graph is fixed independently of any proposed loan ends. -/
structure Source where
  accesses : Function → Graph Event
  -- Multiple static rows can correspond to the same runtime arm.
  arm : Nat → Nat := id
  permissions : Local → Path → Permissions
  reference : Local → Option Bool
  outlivesResult : OutlivesResult
  -- Only a normal return transfers the result to the caller.
  returnsAt : Nat → Bool := fun _ => true
  fields : Local → List (Path × Bool) := fun _ => []
  -- Paths to enclosing sums, indexed by reference component.
  variants : Slot → List Path := fun _ => []
  regions : Regions := {}
  routes : Nat → Option (List (Nat × Route)) := fun _ => some []

-- A whole-value transfer can skip an absent payload. A downcast
-- directly to that payload must still find a live reference there.
def Source.conditional (src : Source) (base s : Slot) : Bool :=
  (src.variants s).any fun p => base.2.isPrefixOf p && p.length < s.2.length

def Source.kind (src : Source) (slot : Slot) :=
  if slot.2.isEmpty then src.reference slot.1 else (src.fields slot.1).lookup slot.2

def Source.contains (src : Source) (i : Local) (p : Path) : Bool :=
  (p.isEmpty && (src.reference i).isSome) || (src.fields i).any fun f => p.isPrefixOf f.1

def Source.components (src : Source) (s : Slot) : List (Slot × Bool) :=
  let root := (src.reference s.1).toList.map fun m => ((s.1,[]),m)
  let fields := (src.fields s.1).map fun (p,m) => ((s.1,p),m)
  (root ++ fields).filter fun item => decide (Under s item.1)

-- Loan annotations preserve the order of the underlying MIR accesses.
-- Assignment to a reference local must identify its source. A reservation
-- permits shared reads until activation and cannot itself be dereferenced.
inductive Step where
  | read (i : Local) (path : Path) (move : Bool)
  | inspect (i : Local) (path : Path)
  | deinit (i : Local)
  | destroy (i : Local) (path : Path)
  | write (i : Local) (path : Path)
  | borrow (loan : Loan)
  | borrowField (loan : Loan) (head : Side) (tail : Path)
  | reserve (loan : Loan)
  | activate (loan : Loan)
  | finish (owner : Local) (key : Key)
  | route (r : Route)
  | giveBack (i : Local)

def Step.events : Step → List Event
  | .read i path move => [(i,⟨path,readMode move⟩)]
  | .inspect i path => [(i,⟨path,.inspect⟩)]
  | .deinit i => [(i,⟨[],.deinit⟩)]
  | .destroy i path => [(i,⟨path,.destroy⟩)]
  | .write i path => [(i,⟨path,.write⟩)]
  | .borrow a => [a.issue,a.bindChild]
  | .borrowField a head tail => [a.issue,(a.child,⟨head :: tail,.write⟩)]
  | .reserve a => [(a.owner,⟨a.path,.share a.key⟩),a.bindChild]
  | .activate a => [a.finish,a.issue]
  | .finish i k => [(i,release k)]
  | .route r => r.events
  | .giveBack i => [(i,⟨[],.move⟩)]

def Step.source : Step → List Event
  | .finish .. => []
  | .activate a => [a.issue]
  | e => e.events

-- Record the position in the original block. Erasing a loan end can
-- never shift a transfer to different operands with identical accesses.
def routing : List Step → Nat → List (Nat × Route)
  | [], _ => []
  | e :: es, n =>
      let rest := routing es (n + e.source.length)
      match e with
      | .route r => (n,r) :: rest
      | _ => rest

/-- Every reachable block must agree with the ordered source projection,
    including the exact successors. Synthetic ends have no source event. -/
def Matches (src : Source) (f : Function) (g : Graph Step) :=
  ∃ reachable : Nat → Prop,
    reachable 0
    ∧ ∀ b,
        reachable b
        → ∃ xs next,
            g b = some (xs,next)
            ∧ src.accesses f b = some (xs.flatMap Step.source,next)
            ∧ (∀ j ∈ next, reachable j)
            ∧ (∀ i u, (i,u) ∈ xs.flatMap Step.events → i < (local_types f).length)
            ∧ (∀ i, Step.giveBack i ∈ xs → next = [] ∧ xs.getLast? = some (.giveBack i))
            ∧ src.routes b = some (routing xs 0)
            ∧ (next = [] ∧ src.returnsAt b = true
                → src.contains f.parameters.length []
                → xs.getLast? = some (.giveBack f.parameters.length))

-- A reference retains all parent loans. Invalidating a key invalidates
-- every dependent alias, including aliases in other locals. Re-issuing
-- the same key on a loop back edge cannot revive an old reference.
structure Origin where
  root : Option Root
  keys : List Key
  valid : Bool

structure Active where
  loan : Loan
  reserved : Bool

structure Environment where
  lookup : Slot → Option Origin
  active : Key → Option Active
  absent : Slot → Bool := fun _ => false
  -- Additional lifetime bounds travel with the reference value. Query
  -- mutability from the same fixed source as Through, even after a move.
  lenders : Slot → (Slot → Option Bool) → List (Option Root) := fun _ _ => []

def Environment.origins (env : Environment) (i : Local) := env.lookup (i,[])

def initialAt (src : Source) (arity : Nat) : Environment where
  lookup slot :=
    if slot.1 < arity then
      (src.kind slot).map fun _ => ⟨some (.input slot),[],true⟩
    else
      none
  active _ := none

def initial (src : Source) (f : Function) := initialAt src f.parameters.length

def expire (env : Environment) (k : Key) : Environment where
  lookup slot :=
    (env.lookup slot).map fun o => if k ∈ o.keys then {o with valid := false} else o
  active j := if j = k then none else env.active j
  absent := env.absent
  lenders := env.lenders

def Ready (env : Environment) (o : Origin) :=
  o.valid = true ∧ ∀ k ∈ o.keys, ∃ a, env.active k = some ⟨a,false⟩

def ViaSlot (src : Source) (env : Environment) (slot : Slot) (exclusive : Bool) :=
  ∃ o m,
    env.lookup slot = some o
    ∧ Ready env o
    ∧ src.kind slot = some m
    ∧ (exclusive = true → m = true)

def Via (src : Source) (env : Environment) (i : Local) (exclusive : Bool) :=
  ViaSlot src env (i,[]) exclusive

-- Each dereference crosses a distinct typed slot. A write behind a
-- shared reference is forbidden even when the innermost reference is mutable.
def Through (src : Source) (env : Environment) (i : Local) (exclusive : Bool) (pre : Path)
    : Path → Prop
  | [] => True
  | .behind :: tail =>
      ViaSlot src env (i,pre) exclusive
      ∧ Through src env i exclusive (pre ++ [.behind]) tail
  | side :: tail => Through src env i exclusive (pre ++ [side]) tail

def Reachable (src : Source) (env : Environment) (i : Local) (path : Path)
    (exclusive : Bool) :=
  src.contains i path = false ∧ Through src env i exclusive [] path

def dereferences (i : Local) (pre : Path) : Path → List Slot
  | [] => []
  | .behind :: tail => (i,pre) :: dereferences i (pre ++ [.behind]) tail
  | side :: tail => dereferences i (pre ++ [side]) tail

def parents (env : Environment) (i : Local) (pre path : Path) :=
  (dereferences i pre path).filterMap env.lookup

-- Taking &r borrows the local slot. Only &*r inherits r's input lifetime.
def originOf (env : Environment) (a : Loan) : Origin :=
  let chain := parents env a.owner [] a.path
  ⟨chain.getLast?.bind Origin.root,a.key :: chain.flatMap Origin.keys,true⟩

-- Reborrowing through &mut depends on access to its enclosing cell.
-- At a shared reference the value can be copied out independently.
def enclosing (env : Environment) (kind : Slot → Option Bool)
    : List Slot → List (Option Root)
  | [] => []
  | s :: rest =>
      env.lenders s kind
      ++ match rest with
          | [] => []
          | t :: _ =>
              if kind s == some true then
                ((env.lookup t).bind Origin.root) :: enclosing env kind rest
              else
                []

-- A temporary may defer a named bound. A nested reborrow escaping the
-- function needs a result region against which to check all its lenders.
def WithinRegion (src : Source) (env : Environment) (slot : Slot) (root : Option Root)
    (target : Option Nat) (returning := false)
    : Prop :=
  match env.lenders slot src.kind with
  | [] => src.regions.Satisfies root target
  | outer =>
      src.regions.Satisfies root target
      ∧ (returning = true → target.isSome)
      ∧ ∀ r ∈ outer, src.regions.Satisfies r target

-- Copying a shared reference does not copy the value behind it. A
-- reference read through a dereference still requires all outer loans.
def OperandOk (src : Source) (env : Environment) (a : Input) :=
  if src.contains a.slot.1 a.slot.2 then
    Through src env a.slot.1 false [] a.slot.2
    ∧ ∀ item ∈ src.components a.slot,
        (if env.absent item.1 then
            src.conditional a.slot item.1 = true
          else
            ViaSlot src env item.1 false)
        ∧ (a.move = false → Side.behind ∉ item.1.2.drop a.slot.2.length → item.2 = false)
  else
    Reachable src env a.slot.1 a.slot.2 false

def FromInput (r : Route) (s : Slot) := ∃ a ∈ r.inputs, Under a.slot s

-- For a chain of &mut *parent reborrows every view names the same
-- pointee. Require the original parent binding and region at each hop.
-- A moved or rebound parent cannot be reconstructed from a key alone.
def StoreChain (src : Source) (env : Environment) (root : Option Root) (dest : Slot)
    : Local → List Key → Prop
  | _,[] => root.isSome
  | child,k :: ks =>
      ∃ owner,
        env.active k = some ⟨⟨owner,child,k,[.behind],true⟩,false⟩
        ∧ env.origins owner = some ⟨root,ks,true⟩
        ∧ src.reference owner = some true
        ∧ (∀ p,
            dest.2 <+: p
            → src.kind (owner,p) = src.kind (dest.1,p)
              ∧ src.regions.region (owner,p) = src.regions.region (dest.1,p))
        ∧ StoreChain src env root dest owner ks

-- A write through an input reference can outlive the frame. Each
-- present reference being stored must meet a named destination bound
-- (checked below by CanRoute). All dependencies must last until exit.
-- For a slot reached via a reborrow, updating only the child's view
-- would leave a stale reference at the parent when the loan ends.
def StoreThrough (src : Source) (env : Environment) (r : Route) :=
  Through src env r.dest.1 true [] r.dest.2
  ∧ (src.contains r.dest.1 r.dest.2 = true
      → (∀ o ∈ parents env r.dest.1 [] r.dest.2,
          (o.keys = [] ∧ o.root.isSome)
          ∨ (r.dest.2.head? = some .behind
              ∧ Side.behind ∉ r.dest.2.drop 1
              ∧ StoreChain src env o.root r.dest r.dest.1 o.keys))
        ∧ ∀ s dst,
            (s,dst) ∈ r.links
            → env.absent s = false
            → (src.regions.region dst).isSome
              ∧ ∃ o,
                  env.lookup s = some o ∧ o.keys.all src.regions.lasting.contains = true)

-- Call effects use the original environment. A consumed reborrow
-- identifies its parent's cell by the loan path and a relative suffix.
def writeBack (env : Environment) (slot : Slot) : Slot × Requirement → Option Slot
  | (s,.install (receiver,.behind :: rest)) => do
      let some ⟨_,[k],true⟩ := env.origins receiver | none
      let some ⟨a,false⟩ := env.active k | none
      guard (a.child == receiver && a.mutable && slot == (a.owner,a.path ++ rest))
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
-- part. Shared views may overlap each other. All projections within
-- one referent stop before a further pointer traversal.
def Reborrows.Separated (v : Reborrows) (kind : Slot → Option Bool) :=
  ∀ x ∈ v.parts,
  ∀ y ∈ v.parts, x.1 ≠ y.1 → kind x.1 = some true → ¬ x.2 <+: y.2 ∧ ¬ y.2 <+: x.2

-- The receiver itself is consumed. Reconstructing it in the result
-- must forward the newly installed component at the same relative path.
def ReturnedCell (r : Route) (cell d : Slot) :=
  ∃ w ∈ r.outputs (holder cell), d = (w.1,w.2 ++ cell.2.drop (holder cell).2.length)

-- An exclusive payload inside a borrowed cell cannot be detached by
-- a plain link. It stays inside the returned receiver, or a simultaneous
-- installation replaces it. Lending the payload uses CanView instead.
def DirectTransfer (r : Route) (s d : Slot) :=
  (∀ other ∈ r.outputs s, other = d)
  ∧ (Side.behind ∈ s.2 → ReturnedCell r s d ∨ ∃ w ∈ r.requires, w.2 = .install s)

instance (r : Route) (s d : Slot) : Decidable (DirectTransfer r s d) := by
  unfold DirectTransfer ReturnedCell
  infer_instance

-- A reborrow escaping a consumed receiver must fit the lifetime of
-- that receiver even when the stored reference itself lives longer.
def WithinReceiver (src : Source) (cell d : Slot) :=
  ∃ a b,
    src.regions.region (holder cell) = some a
    ∧ src.regions.region d = some b
    ∧ Outlives src.regions a b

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
      Side.behind ∉ x.2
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
def CanInstall (src : Source) (env : Environment) (r : Route) (s cell : Slot) :=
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

-- A dynamic read can supply any of several shared references. A
-- representative is sufficient only if all alternatives have the same
-- loan dependencies, root parameter, region and enclosing lifetimes.
def Uniform (src : Source) (env : Environment) (r : Route) :=
  ∀ s t d,
    (s,d) ∈ r.links
    → (t,d) ∈ r.links
    → s ≠ t
    → src.kind s = some false
      ∧ env.absent s = false
      ∧ ∃ a b,
          env.lookup s = some a
          ∧ env.lookup t = some b
          ∧ a.keys = b.keys
          ∧ a.root.map Root.group = b.root.map Root.group
          ∧ a.root.bind src.regions.ofRoot = b.root.bind src.regions.ofRoot
          ∧ transferBounds env r s src.kind = transferBounds env r t src.kind

def CanRoute (src : Source) (env : Environment) (r : Route) :=
  (∀ a ∈ r.inputs, OperandOk src env a)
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
        ∧ (if env.absent s then
              src.conditional r.dest dst = true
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
                      m = true → DirectTransfer r s dst)))
  ∧ (∀ dst ∈ r.constants.map Prod.fst,
      r.underResult dst
      ∧ src.kind dst = some (decide (dst ∈ r.fresh))
      ∧ dst ∉ r.inactive
      ∧ dst ∉ r.links.map Prod.snd
      ∧ (dst ∈ r.threads
          → dst ∉ r.statics ∧ Side.behind ∉ dst.2 ∧ src.regions.region dst = none)
      ∧ (dst ∈ r.fresh → dst ∉ r.statics ∧ dst ∉ r.threads))
  ∧ (∀ s req,
      (s,req) ∈ r.requires
      → FromInput r s
        ∧ match req with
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

-- Always read the pre-assignment environment. Moving both halves of
-- a tuple into the opposite positions must not overwrite the second input.
def route (env : Environment) (r : Route) : Environment :=
  {
    env with
      lenders :=
        fun slot kind =>
          match r.links.find? (fun pair => pair.2 == slot) with
          | some pair => transferBounds env r pair.1 kind
          | none =>
              if r.underResult slot
                  || r.inputs.any (fun a => a.move && decide (Under a.slot slot)) then
                []
              else
                env.lenders slot kind
      absent :=
        fun slot =>
          match r.links.find? (fun pair => pair.2 == slot) with
          | some pair => env.absent pair.1
          | none =>
              if r.underResult slot then
                decide (slot ∈ r.inactive)
              else if r.inputs.any (fun a => a.move && decide (Under a.slot slot)) then
                false
              else
                env.absent slot
      lookup :=
        fun slot =>
          match r.links.find? (fun pair => pair.2 == slot) with
          | some pair => env.lookup pair.1
          | none =>
              if r.underResult slot then
                if slot ∈ r.fresh then
                  some ⟨some .fresh,[],true⟩
                else if slot ∈ r.statics then
                  some ⟨some .static,[],true⟩
                else if slot ∈ r.threads then
                  some ⟨some .thread,[],true⟩
                else
                  none
              else if r.inputs.any (fun a => a.move && decide (Under a.slot slot)) then
                none
              else
                env.lookup slot
  }

-- Write through to each view before any loan ends. Read all source
-- components from the pre-store environment, including absent variants.
def owners (env : Environment) (i : Local) : List Local :=
  (env.origins i).toList.flatMap
    fun o =>
      o.keys.filterMap fun k => (env.active k).map (·.loan.owner)

def view (env : Environment) (dest s : Slot) : Slot :=
  if s.2.isEmpty || s.1 == dest.1 then
    s
  else if dest.2.head? == some .behind
          && dest.2.isPrefixOf s.2
          && (owners env dest.1).contains s.1 then
    (dest.1,s.2)
  else
    s

def writeThrough (env : Environment) (r : Route) : Environment :=
  let next := route env r
  let resultView := if r.writesResult then view env r.dest else id
  {
    next with
      lookup :=
        fun s =>
          match installedFrom env r s with
          | some input => env.lookup input
          | none => next.lookup (resultView s)
      lenders :=
        fun s kind =>
          match installedFrom env r s with
          | some input => transferBounds env r input kind
          | none => next.lenders (resultView s) kind
      absent :=
        fun s =>
          match installedFrom env r s with
          | some _ => false
          | none => next.absent (resultView s)
  }

abbrev Root.Within (arity : Nat) : Root → Prop
  | .input s => s.1 < arity
  | .static | .fresh | .thread => True

abbrev Root.InScope (f : Function) := Root.Within f.parameters.length

abbrev Root.MayReturn (src : Source) (slot : Slot) : Root → Prop
  | .input s => src.outlivesResult s.1
  | .static => src.kind slot = some false
  | .fresh => True
  | .thread => False

def EscapesAt (src : Source) (arity : Nat) (env : Environment) (slot : Slot) :=
  ∃ o root,
    env.lookup slot = some o
    ∧ Ready env o
    ∧ o.root = some root
    ∧ Root.Within arity root
    ∧ Root.MayReturn src slot root
    ∧ WithinRegion src env slot (some root) (src.regions.region slot) true

def Escapes (src : Source) (f : Function) := EscapesAt src f.parameters.length

-- Rebinding a child replaces its entire view of the pointee. Nested
-- slots carry the origin of their own reference value. To reach them
-- through the child one must also cross its live root.
def issue (env : Environment) (a : Loan) (reserved : Bool) (dest : Path := [])
    : Environment where
  lookup slot :=
    if slot.1 = a.child ∧ dest <+: slot.2 then
      match slot.2.drop dest.length with
      | [] => some (originOf env a)
      | .behind :: rest => env.lookup (a.owner,a.path ++ rest)
      | _ => none
    else
      env.lookup slot
  active k := if k = a.key then some ⟨a,reserved⟩ else env.active k
  lenders slot kind :=
    if slot.1 = a.child ∧ dest <+: slot.2 then
      match slot.2.drop dest.length with
      | [] => enclosing env kind (dereferences a.owner [] a.path).reverse
      | .behind :: rest => env.lenders (a.owner,a.path ++ rest) kind
      | _ => []
    else
      env.lenders slot kind
  absent slot :=
    if slot.1 = a.child ∧ dest <+: slot.2 then
      match slot.2.drop dest.length with
      | .behind :: rest => env.absent (a.owner,a.path ++ rest)
      | _ => false
    else
      env.absent slot

def LoanFits (src : Source) (env : Environment) (a : Loan) (dest : Path) :=
  match src.regions.region (a.child,dest) with
  | none => True
  | some n =>
      let o := originOf env a
      WithinRegion src (issue env a false dest) (a.child,dest) o.root (some n)

def CanIssue (src : Source) (env : Environment) (a : Loan) :=
  env.active a.key = none
  ∧ a.owner ≠ a.child
  ∧ src.reference a.child = some a.mutable
  ∧ Through src env a.owner a.mutable [] a.path
  ∧ LoanFits src env a []

-- The field must be inside the local value. A write through a
-- reference needs a store contract, since it can outlive this frame.
-- The two paths may share an owner only when they are disjoint.
def CanIssueField (src : Source) (env : Environment) (a : Loan) (dest : Path) :=
  env.active a.key = none
  ∧ Side.behind ∉ dest
  ∧ (a.owner ≠ a.child ∨ (¬ dest <+: a.path) ∧ (¬ a.path <+: dest))
  ∧ src.kind (a.child,dest) = some a.mutable
  ∧ Through src env a.owner a.mutable [] a.path
  ∧ LoanFits src env a dest

def AllowedAt (src : Source) (arity : Nat) (env : Environment) : Step → Prop
  -- A standalone move consumes its value (in particular at a Drop).
  -- A move into another place is checked simultaneously by CanRoute.
  -- An unwinding call also evaluates copies, without writing a result.
  | .read i path move => OperandOk src env ⟨(i,path),move⟩
  -- A fake read needs a live place, without duplicating references.
  | .inspect i path => OperandOk src env ⟨(i,path),true⟩
  -- Storage ends can invalidate the local and its fields. A reborrow
  -- of an external pointee may continue after the reference slot dies.
  | .deinit i =>
      ∀ k a, env.active k = some a → a.loan.owner = i → Side.behind ∈ a.loan.path
  -- A compiler-owned saved field is destroyed through the original
  -- exclusive frame pointer. A reborrow could leave a stale parent view.
  -- No reference component is discarded by this operation.
  | .destroy i path =>
      Reachable src env i path true
      ∧ ∃ tail s o,
          path = .behind :: tail
          ∧ Side.behind ∉ tail
          ∧ env.origins i = some o
          ∧ o.root = some (.input s)
          ∧ o.keys = []
  | .write i path => Reachable src env i path true
  | .borrow a => CanIssue src env a
  | .borrowField a head tail => CanIssueField src env a (head :: tail)
  | .reserve a => a.mutable = true ∧ CanIssue src env a
  | .activate a =>
      env.active a.key = some ⟨a,true⟩
      ∧ env.origins a.child = some (originOf env a)
      ∧ Through src env a.owner true [] a.path
  | .finish i k =>
      ∃ a r,
        env.active k = some ⟨a,r⟩
        ∧ (if src.regions.lasting.contains k then False else a.owner = i)
  | .route r => CanRoute src env r
  | .giveBack i =>
      i = arity
      ∧ ∀ p m,
          src.kind (i,p) = some m
          → if src.conditional (i,[]) (i,p) && env.absent (i,p) then
              env.lookup (i,p) = none
            else
              EscapesAt src arity env (i,p)

def Allowed (src : Source) (f : Function) := AllowedAt src f.parameters.length

def consume (env : Environment) (s : Slot) : Environment :=
  {
    env with
      lookup := fun t => if Under s t then none else env.lookup t
      absent := fun t => if Under s t then false else env.absent t
      lenders := fun t => if Under s t then fun _ => [] else env.lenders t
  }

def update (env : Environment) : Step → Environment
  | .read i path true => consume env (i,path)
  | .deinit i => consume env (i,[])
  | .borrow a => issue env a false
  | .borrowField a head tail => issue env a false (head :: tail)
  | .reserve a => issue env a true
  | .activate a =>
      {env with active := fun k => if k = a.key then some ⟨a,false⟩ else env.active k}
  | .finish _ k => expire env k
  | .route r => writeThrough env r
  | _ => env

def Follows (src : Source) (f : Function) (env : Environment) : List Step → Prop
  | [] => True
  | e :: es => Allowed src f env e ∧ Follows src f (update env e) es

-- Expiry is the only synthetic event. In particular, activation retains
-- the exclusive access at its original position.
def actual (u : Use) : Bool :=
  match u.action with
  | .endLoan _ => false
  | _ => true

def uses (xs : List Step) (i : Local) := onLocal i (xs.flatMap Step.events)

def Coherent (src : Source) (f : Function) (g : Graph Step) :=
  Matches src f g ∧ ∀ xs, PrefixOf g 0 xs → Follows src f (initial src f) xs

def projection (f : Function) (g : Graph Step) : Describes Use :=
  fun body i trace => body = f.body ∧ ∃ xs, PrefixOf g 0 xs ∧ uses xs i = trace

/-- Check a proposed placement of loan ends, including all finite
    prefixes of unbounded executions. -/
def Checks (src : Source) (f : Function) (g : Graph Step) :=
  Coherent src f g
  ∧ ∀ xs,
      PrefixOf g 0 xs
      → ∀ i,
          i < (local_types f).length
          → AcceptsFrom (src.permissions i) (decide (i < f.parameters.length)) (uses xs i)

/-- A static result summary covers the specified component on every normal
    return, for the same placement of loan ends used to check the callee. -/
def ReturnsStatic (src : Source) (f : Function) (g : Graph Step) (p : Path) :=
  ∀ xs,
    PrefixOf g 0 (xs ++ [.giveBack f.parameters.length])
    → let env := xs.foldl update (initial src f)
      ∃ o,
        env.lookup (f.parameters.length,p) = some o
        ∧ Ready env o
        ∧ (o.root = some .static ∨ o.root = some .fresh)

end Rust.Borrow.Flow

/-- The source graph and permissions are fixed. Loan ends are witnesses
    shared across all locals. No execution or checker verdict is assumed. -/
def Rust.BorrowSafe (src : Rust.Borrow.Flow.Source) (f : Rattle.Language.Function) :=
  ∃ g, Rust.Borrow.Flow.Checks src f g
