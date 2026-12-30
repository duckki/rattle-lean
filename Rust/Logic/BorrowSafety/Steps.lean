-- Local: Annotated accesses and the single-step borrow safety rules.
module

public import Rust.Logic.BorrowSafety.Writeback

@[expose] public section
namespace Rust.Borrow.Flow
open Rattle.Language (Function Local local_types)
open Rattle.Typing (Side Key)
open Places

-- Loan annotations preserve the order of the underlying MIR accesses.
-- Assignment to a reference local must identify its source. A reservation
-- permits shared reads until activation and cannot itself be dereferenced.
inductive Step where
  | read (i : Local) (path : Path) (move : Bool)
  | inspect (i : Local) (path : Path)
  | deinit (i : Local) (path : Path := [])
  | destroy (i : Local) (path : Path)
  | write (i : Local) (path : Path)
  | borrow (loan : Loan)
  /-- A reference may cover disjoint parts or additionally protect
      an enclosing place. Each place receives the same key and mode. -/
  | borrowParts (loan : Loan) (second : Path) (rest : List Path)
  | borrowField (loan : Loan) (head : Side) (tail : Path)
  /-- A whole value is initialized, but only its reference component
      receives the new exclusive loan. -/
  | borrowProduct (loan : Loan) (src dest : Path)
  | reserve (loan : Loan)
  | activate (loan : Loan)
  | finish (owner : Local) (key : Key)
  | route (r : Route)
  | giveBack (i : Local)
  | header (i : Local) (path : Path)
  /-- Reconcile the protected subtree with the precise active loan.
      The key remains active and no additional source access occurs. -/
  | retain (loan : Loan)

def Step.events : Step → List Event
  | .read i path move => [(i,⟨path,readMode move⟩)]
  | .inspect i path => [(i,⟨path,.inspect⟩)]
  | .header i path => [(i,⟨path,.header⟩)]
  | .deinit i path => [(i,⟨path,.deinit⟩)]
  | .destroy i path => [(i,⟨path,.destroy⟩)]
  | .write i path => [(i,⟨path,.write⟩)]
  | .borrow a => [a.issue,a.bindChild]
  | .borrowParts a p ps =>
      a.issue :: (a.owner,⟨p,a.issue.2.action⟩) ::
        ((ps.map fun q => (a.owner,⟨q,a.issue.2.action⟩)) ++ [a.bindChild])
  | .borrowField a head tail => [a.issue,(a.child,⟨head :: tail,.write⟩)]
  | .borrowProduct a pre _ =>
      -- Inspect the lender. Copying a surrounding value also requires
      -- the ordinary whole-value Copy permission.
      (a.owner,⟨[],.inspect⟩) :: (if pre.isEmpty then [] else [(a.owner,⟨[],.copy⟩)]) ++
        [a.issue,a.bindChild]
  | .reserve a => [(a.owner,⟨a.path,.share a.key⟩),a.bindChild]
  | .activate a => [a.finish,a.issue]
  | .finish i k => [(i,release k)]
  | .retain a => [a.finish,(a.owner,⟨a.path,.retain a.key⟩)]
  | .route r => r.events
  | .giveBack i => [(i,⟨[],.move⟩)]

def Step.source : Step → List Event
  | .finish .. | .retain .. => []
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

def Step.Removes : Step → Slot → Prop
  | .destroy i path,d => Under (i,path) d
  | .route r,d => r.TakesField d
  | _,_ => False

-- Rebinding a child replaces its entire view of the pointee. Nested
-- slots carry the origin of their own reference value. To reach them
-- through the child one must also cross its live root.
def issue (env : Environment) (a : Loan) (reserved : Bool) (dest : Path := [])
    : Environment where
  unfoldings := env.unfoldings
  renewals := env.renewals
  scope := env.scope
  pins := detach a.child env.pins
  holes := detach a.child env.holes
  lookup slot :=
    if slot.1 = a.child ∧ dest <+: slot.2 then
      match slot.2.drop dest.length with
      | [] => some (originOf env a)
      | .behind :: rest => env.lookup (a.owner,Family.sourcePath env a rest)
      | _ => none
    else
      env.lookup slot
  active k := if k = a.key then some ⟨a,reserved⟩ else env.active k
  recent := if a.mutable && !reserved && dest.isEmpty then some a else none
  lenders slot kind :=
    if slot.1 = a.child ∧ dest <+: slot.2 then
      match slot.2.drop dest.length with
      -- A loop may visit the same borrower at any depth. Repeating
      -- an identical bound adds no requirement. Distinct component
      -- roots, including all alternatives of a join, remain separate.
      | [] => (enclosing env kind (dereferences a.owner [] a.path).reverse).eraseDups
      | .behind :: rest => env.lenders (a.owner,Family.sourcePath env a rest) kind
      | _ => []
    else
      env.lenders slot kind
  absent slot :=
    if slot.1 = a.child ∧ dest <+: slot.2 then
      match slot.2.drop dest.length with
      | .behind :: rest => env.absent (a.owner,Family.sourcePath env a rest)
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

/-- A by-value reborrow can replace the sole reference in a product.
    No other reference may be copied or left behind by the whole write.
    Both components must be unconditional and stored inline. -/
def productLoan (src : Source) (a : Loan) (pre dest : Path) : Bool :=
  a.mutable && a.owner != a.child && !dest.isEmpty && !pre.contains .behind &&
    a.path == pre ++ [.behind] &&
    src.components (a.owner,[]) == [((a.owner,pre),true)] &&
    src.components (a.child,[]) == [((a.child,dest),true)] &&
    (src.variants (a.owner,pre)).isEmpty && (src.variants (a.child,dest)).isEmpty

/-- The components have a common origin, including every enclosing
    reborrow. No component can supply a nested reference. An end on
    this owner removes the key from all of the protected places. -/
def plainParts (src : Source) (a : Loan) (p : Path) (ps : List Path) : Bool :=
  let paths := a.path :: p :: ps
  (src.fields a.child).isEmpty &&
    decide (paths.Pairwise fun u v => ¬ u <+: v ∧ ¬ v <+: u) &&
    paths.all fun q => !src.contains a.owner q &&
      dereferences a.owner [] q == dereferences a.owner [] a.path

/-- A shared borrower can protect an enclosing place as well as the
    field that supplies its origins. Both paths must cross the same
    lenders and see exactly the same set of reference components.
    Only the first path determines the child's nested origins. -/
def coveredLoan (src : Source) (a : Loan) (p : Path) : Bool :=
  !a.mutable && p.length < a.path.length && p.isPrefixOf a.path &&
    dereferences a.owner [] p == dereferences a.owner [] a.path &&
    src.components (a.owner,p) == src.components (a.owner,a.path)

def loanParts (src : Source) (a : Loan) (p : Path) (ps : List Path) : Bool :=
  plainParts src a p ps || (ps.isEmpty && coveredLoan src a p)

/-- Exclusive access to a reference-free local place may be passed on
    through reborrows. Check every lender, ending at owned storage.
    Neither a reference-bearing field nor an arbitrary external address
    can use this rule in place of the ordinary store checks. -/
def PlainLenders (contains : Local → Path → Bool) (active : Key → Option Active)
    (dest : Local) (keys : List Key) :=
  (keys.getLast?.bind active).any (fun a => !a.loan.path.contains .behind) = true ∧
    ∀ k ∈ keys, ∀ a ∈ (active k).toList, a.loan.key = k ∧ a.reserved = false ∧
      a.loan.mutable = true ∧ a.loan.owner ≠ dest ∧
      contains a.loan.owner a.loan.path = false

instance (contains : Local → Path → Bool) (active : Key → Option Active)
    (dest : Local) (keys : List Key) : Decidable (PlainLenders contains active dest keys) := by
  unfold PlainLenders
  infer_instance

/-- Local destruction suspends every key of the access path until an
    exact replacement through this same holder. Reference-bearing
    storage also requires an exact correspondence of tracked fields. -/
def Destructible (src : Source) (env : Environment) (s : Slot) (o : Origin) :=
  (∃ t, o.root = some (.input t) ∧ src.kind t = some true ∧ ∀ k ∈ o.keys, ∀ a ∈ (env.active k).toList,
      a.loan.mutable = true ∧ Side.behind ∈ a.loan.path ∧ a.loan.owner ≠ s.1) ∨
  (o.root = none ∧ (LocalStore src env s ∨
      (src.contains s.1 s.2 = false ∧ PlainLenders src.contains env.active s.1 o.keys)))

def AllowedAt (src : Source) (arity : Nat) (env : Environment) : Step → Prop
  -- A standalone move consumes its value (in particular at a Drop).
  -- A move into another place is checked simultaneously by CanRoute.
  -- An unwinding call also evaluates copies, without writing a result.
  | .read i path move => Moving src env ⟨(i,path),move⟩
  -- A fake read needs a live place, without duplicating references.
  | .inspect i path | .header i path => OperandOk src env ⟨(i,path),true⟩
  -- Retire only owned storage. A loan of a disjoint sibling, or a
  -- reborrow of external storage, can outlive the retired slot. Place
  -- checks also protect every additional path of a multipart loan.
  | .deinit i path =>
      Side.behind ∉ path ∧
      ∀ k a, env.active k = some a → a.loan.owner = i →
        Side.behind ∈ a.loan.path ∨ (¬ path <+: a.loan.path) ∧ ¬ a.loan.path <+: path
  -- In-place destruction may consume reference components. The whole
  -- path must be writable, and every present component must be live.
  -- Retire parent views too. A locally owned place also needs a
  -- replacement before any of the supporting loans can end.
  | .destroy i path =>
      Through src env i true [] path
      ∧ OperandOk src env ⟨(i,path),true⟩
      ∧ ∃ tail o, path = .behind :: tail ∧ Side.behind ∉ tail ∧
          env.origins i = some o ∧ Destructible src env (i,path) o
  -- A plain write cannot replace a reference holder. Such writes use a route.
  | .write i path => Reachable src env i path true
  | .borrow a => CanIssue src env a
  | .borrowParts a p ps =>
      loanParts src a p ps = true ∧ CanIssue src env a ∧
      ∀ q ∈ p :: ps, Through src env a.owner a.mutable [] q
  | .borrowField a head tail => CanIssueField src env a (head :: tail)
  | .borrowProduct a pre dest =>
      productLoan src a pre dest = true ∧ CanIssueField src env a dest
  | .reserve a => a.mutable = true ∧ CanIssue src env a
  | .activate a =>
      env.active a.key = some ⟨a,true⟩
      ∧ env.origins a.child = some (originOf env a)
      ∧ Through src env a.owner true [] a.path
  | .retain a =>
      env.active a.key = some ⟨a,false⟩ ∧ a.mutable = true ∧ env.recent.any (narrowerThan a) = true
  | .finish i k =>
      ∃ a r,
        env.active k = some ⟨a,r⟩
        ∧ (if src.regions.lasting.contains k then False else a.owner = i) ∧ k ∉ env.pins.map Prod.fst
        ∧ k ∉ env.holes.map Prod.fst
  | .route r => CanRoute src env r
  | .giveBack i =>
      i = arity
      ∧ ∀ p m,
          src.kind (i,p) = some m
          → if src.conditional (i,[]) (i,p) && env.absent (i,p) then
              env.lookup (i,p) = none
            else
              EscapesAt src arity env (i,p)

/-- A group names payloads that can share external storage. Only a
    use below the declared payload path touches that storage. Reading
    or rebinding a pointer register is separate. Per-place checks
    handle a loan's own binding when its owner names a single payload
    in the group. Other bindings cannot write during a
    loan, or read through an active exclusive loan. Conservatively
    protect the whole group, including loans covering several parts. -/
def compatibleAccess (group : List Slot) (a : Active) (event : Event) : Bool :=
  let (i,u) := event
  !group.any (fun s => s.1 == i && s.2.isPrefixOf u.path) ||
    (i == a.loan.owner && group.countP (fun s => s.1 == i) == 1) ||
    match u.action with
    | .endLoan _ => true
    | .copy | .inspect | .header | .share _ => !a.loan.mutable || a.reserved
    | _ => false

def CompatibleStorage (groups : List (List Slot)) (active : Key → Option Active) (x : Step) :=
  ∀ k a, active k = some a → ∀ group ∈ groups,
    (group.any fun s => s.1 == a.loan.owner) = true →
    ∀ event ∈ x.events, compatibleAccess group a event = true

/-- Once a guard ends, execution may release storage, process scalar
    drop flags and finish loans. It may neither read a reference nor
    establish a new one. The whole operand of each terminal destructor
    must be moved, with every reference component declared unread. -/
def retiring (src : Source) : Step → Bool
  | .finish .. => true
  | .write i [] | .read i [] _ | .inspect i [] | .giveBack i => !src.contains i []
  | .deinit _ [] => true
  | .route r =>
    !r.writesResult && r.links.isEmpty && r.constants.isEmpty &&
    r.requires.all (fun pair => decide (pair.2 = .unread)) &&
    r.inputs.all fun x => x.move && x.slot.2.isEmpty && (src.observed x.slot r.unread).isEmpty
  | _ => false

/-- Check each loan against possible aliases of externally supplied storage.
    Guard retirement is permanent, including across back edges. -/
def JointStep (src : Source) (arity : Nat) (env : Environment) (x : Step) :=
  let base := if src.storageGroups.isEmpty then AllowedAt src arity env x
    else AllowedAt src arity env x ∧ CompatibleStorage src.storageGroups env.active x
  if env.scope.isSome then base else base ∧ retiring src x = true

def Allowed (src : Source) (f : Function) (env : Environment) (x : Step) :=
  JointStep src f.parameters.length env x

def consume (env : Environment) (s : Slot) : Environment :=
  {
    env with
      recent := none
      pins := detach s.1 env.pins
      holes := detach s.1 env.holes
      lookup := fun t => if Under s t then none else env.lookup t
      absent := fun t => if Under s t then false else env.absent t
      lenders := fun t => if Under s t then fun _ => [] else env.lenders t
  }

/-- An ordinary move invalidates its subtree. A destructive update
    through a reborrow also withdraws the lenders' views. A fresh write
    can establish new origins. The loan keys stay live until their ends. -/
def destroyAt (env : Environment) (s : Slot) : Environment :=
  let retired := owners env s.1
  {env with
    recent := none
    lookup := fun t => if Under s t ∨ (s.2.contains .behind ∧ t.1 ∈ retired) then none else env.lookup t
    absent := fun t => if Under s t ∨ (s.2.contains .behind ∧ t.1 ∈ retired) then false else env.absent t
    lenders := fun t => if Under s t ∨ (s.2.contains .behind ∧ t.1 ∈ retired) then fun _ => [] else env.lenders t}

/-- A whole write after deinitialization re-establishes a raw address
    only under the explicit contract for *every* value written here.
    Never repair an invalid loan or reuse a previous lifetime. -/
def renew (env : Environment) (i : Local) (path : Path) (s : Slot) : Option Origin :=
  if path.isEmpty && env.renewals.contains i && s == (i,[]) then
    env.lookup s <|> some ⟨none,[],true⟩
  else env.lookup s

def update (env : Environment) : Step → Environment
  | .read i path true =>
      {destroyAt env (i,path) with
        pins := if path.isEmpty then detach i env.pins else env.pins
        holes := if path.isEmpty then detach i env.holes else env.holes}
  | .destroy i path =>
      {destroyAt env (i,path) with pins := withdraw env (i,path), holes := suspend env (i,path)}
  | .write i path =>
      {env with
        recent := none
        lookup := renew env i path
        holes := if path.isEmpty then detach i env.holes else fill (i,path) env.holes}
  | .deinit i path => consume env (i,path)
  | .borrow a => issue env a false
  | .borrowParts a .. => {issue env a false with recent := none}
  | .borrowField a head tail => issue env a false (head :: tail)
  | .borrowProduct a _ dest => issue env a false dest
  | .reserve a => issue env a true
  | .activate a =>
      {env with recent := some a, active := fun k => if k = a.key then some ⟨a,false⟩ else env.active k}
  | .retain a => {env with recent := some a}
  | .finish _ k => expire env k
  | .route r => writeThrough env r
  | _ => env

def Follows (src : Source) (f : Function) (env : Environment) : List Step → Prop
  | [] => True
  | e :: es => Allowed src f env e ∧ Follows src f (update env e) es

-- Loan bookkeeping is synthetic. Activation retains the original
-- exclusive access and position.
def actual (u : Use) : Bool :=
  match u.action with
  | .endLoan _ | .retain _ => false
  | _ => true

def uses (xs : List Step) (i : Local) := onLocal i (xs.flatMap Step.events)

end Rust.Borrow.Flow
