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

-- Remember the innermost source region and every loan on the way to it.
-- Taking &r borrows the local slot. Only &*r inherits r's input lifetime.
def parents (env : Environment) (i : Local) (pre : Path) : Path → List Origin
  | [] => []
  | .behind :: tail =>
      (env.lookup (i,pre)).toList ++ parents env i (pre ++ [.behind]) tail
  | side :: tail => parents env i (pre ++ [side]) tail

def originOf (env : Environment) (a : Loan) : Origin :=
  let chain := parents env a.owner [] a.path
  ⟨chain.getLast?.bind Origin.root,a.key :: chain.flatMap Origin.keys,true⟩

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
-- (checked below by CanRoute) and be independent of frame-local loans.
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
            → (src.regions.region dst).isSome ∧ ∃ o, env.lookup s = some o ∧ o.keys = [])

-- A dynamic read can supply any of several shared references. A
-- representative is sufficient only if all alternatives have the same
-- loan dependencies, root parameter and region. Check each input below.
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

def CanRoute (src : Source) (env : Environment) (r : Route) :=
  (∀ a ∈ r.inputs, OperandOk src env a)
  ∧ (Side.behind ∉ r.dest.2 ∨ StoreThrough src env r)
  ∧ ((r.links.map Prod.snd).Nodup ∨ Uniform src env r)
  ∧ (∀ item ∈ src.components r.dest,
      if item.1 ∈ r.inactive then
        src.conditional r.dest item.1 = true
      else if item.1 ∈ r.constants.map Prod.fst then
        item.2 = decide (item.1 ∈ r.fresh)
      else
        ∃ s, (s,item.1) ∈ r.links)
  ∧ (∀ s dst,
      (s,dst) ∈ r.links
      → FromInput r s
        ∧ Under r.dest dst
        ∧ (if env.absent s then
              src.conditional r.dest dst = true
            else
              ∃ o m,
                env.lookup s = some o
                ∧ Ready env o
                ∧ src.kind s = some m
                ∧ src.kind dst = some m
                ∧ src.regions.Satisfies o.root (src.regions.region dst)
                ∧ (m = true → ∀ other, (s,other) ∈ r.links → other = dst)))
  ∧ (∀ dst ∈ r.constants.map Prod.fst,
      Under r.dest dst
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
          | .region region =>
              ∃ o,
                env.lookup s = some o
                ∧ Ready env o
                ∧ src.regions.Satisfies o.root (some region)
          | .outsideFrame =>
              (env.absent s = true ∧ env.lookup s = none)
              ∨ ∃ o root, env.lookup s = some o ∧ Ready env o ∧ o.root = some root)

-- Always read the pre-assignment environment. Moving both halves of
-- a tuple into the opposite positions must not overwrite the second input.
def route (env : Environment) (r : Route) : Environment :=
  {
    env with
      absent :=
        fun slot =>
          match r.links.find? (fun pair => pair.2 == slot) with
          | some pair => env.absent pair.1
          | none =>
              if Under r.dest slot then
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
              if Under r.dest slot then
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
  {
    next with
      lookup := fun s => next.lookup (view env r.dest s)
      absent := fun s => next.absent (view env r.dest s)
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
    ∧ src.regions.Satisfies (some root) (src.regions.region slot)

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
  absent slot :=
    if slot.1 = a.child ∧ dest <+: slot.2 then
      match slot.2.drop dest.length with
      | .behind :: rest => env.absent (a.owner,a.path ++ rest)
      | _ => false
    else
      env.absent slot

def CanIssue (src : Source) (env : Environment) (a : Loan) :=
  env.active a.key = none
  ∧ a.owner ≠ a.child
  ∧ src.reference a.child = some a.mutable
  ∧ Through src env a.owner a.mutable [] a.path
  ∧ src.regions.Satisfies (originOf env a).root (src.regions.region (a.child,[]))

-- The field must be inside the local value. A write through a
-- reference needs a store contract, since it can outlive this frame.
-- The two paths may share an owner only when they are disjoint.
def CanIssueField (src : Source) (env : Environment) (a : Loan) (dest : Path) :=
  env.active a.key = none
  ∧ Side.behind ∉ dest
  ∧ (a.owner ≠ a.child ∨ (¬ dest <+: a.path) ∧ (¬ a.path <+: dest))
  ∧ src.kind (a.child,dest) = some a.mutable
  ∧ Through src env a.owner a.mutable [] a.path
  ∧ src.regions.Satisfies (originOf env a).root (src.regions.region (a.child,dest))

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
  | .finish i k => ∃ a r, env.active k = some ⟨a,r⟩ ∧ a.owner = i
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
