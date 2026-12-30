-- Local: Reconstruct complete loan paths from the projected graph, including synthetic edges.
module

public import Std.Data.TreeMap.Basic
public import Rust.Proofs.Coverage.LoanSteps
public import Rust.Proofs.Coverage.PlaceChecks
public import Rust.Proofs.BorrowSafety.Function

@[expose] public section
namespace Rust.Coverage.LoanPaths
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow Rust.Coverage.Origins
open Rattle.Language (Function local_types)
open Rattle.Typing (Key Side)

deriving instance DecidableEq for Step

/-- Match only complete operand lists, at the exact original offsets.
    The independent row check below replays every raw event and route. -/
def decode (s : Source) (arity : Nat) (returning : Bool) :
    Nat → Nat → List (Nat × Route) → List Loan → List Event → Option (List Step)
  | _,_,_,_,[] => some []
  | 0,_,_,_,_ => none
  | fuel+1,pos,table,reservations,(i,⟨p,a⟩) :: xs => do
    if let (j,r) :: rest := table then
      if j == pos then
        return .route r :: (← decode s arity returning fuel (pos + r.events.length)
          rest reservations (xs.drop (r.events.length - 1)))
    let more := fun (_ : Unit) => decode s arity returning fuel (pos + 1) table reservations xs
    match a with
    | .copy => return .read i p false :: (← more ())
    | .move =>
      if returning && xs.isEmpty && i == arity && p.isEmpty && s.contains i [] then
        return [.giveBack i]
      return .read i p true :: (← more ())
    | .inspect =>
      if p.isEmpty then
        let tail := match xs with
          | (j,⟨[],.copy⟩) :: rest => if i == j then rest else xs
          | _ => xs
        if let (j,⟨path,.lend k⟩) :: (c,⟨[],.write⟩) :: rest := tail then
          if let [((_,dest),true)] := s.components (c,[]) then
            let a : Loan := ⟨i,c,k,path,true⟩
            let pre := path.dropLast
            if i == j && productLoan s a pre dest then
              let op := Step.borrowProduct a pre dest
              return op :: (← decode s arity returning fuel (pos + op.source.length) table reservations rest)
      return .inspect i p :: (← more ())
    | .header => return .header i p :: (← more ())
    | .write => return .write i p :: (← more ())
    | .deinit => return .deinit i p :: (← more ())
    | .destroy => return .destroy i p :: (← more ())
    | .share k | .lend k =>
      if a == .lend k then
        if let some loan := reservations.find? (·.key == k) then
          return .activate loan :: (← more ())
      let more := xs.takeWhile fun (j,u) => j == i && u.action == a
      if let (_,second) :: parts := more then
        let (j,⟨[],.write⟩) :: tail := xs.drop more.length | none
        let loan : Loan := ⟨i,j,k,p,a == .lend k⟩
        let op := Step.borrowParts loan second.path (parts.map fun e => e.2.path)
        return op :: (← decode s arity returning fuel (pos + more.length + 2) table reservations tail)
      let (j,⟨dest,.write⟩) :: tail := xs | none
      let exclusive := a == .lend k
      let reserved := !exclusive && dest.isEmpty && s.reference j == some true
      let loan : Loan := ⟨i,j,k,p,exclusive || reserved⟩
      let op := match dest with
        | [] => if reserved then Step.reserve loan else .borrow loan
        | h :: t => Step.borrowField loan h t
      let pending := if reserved then loan :: reservations else reservations
      return op :: (← decode s arity returning fuel (pos + 2) table pending tail)
    | .endLoan _ | .retain _ => none

structure Row (s : Source) (f : Function) (b : Nat) where
  steps : List Step
  next : List Nat
  raw : s.accesses f b = some (steps.flatMap Step.source,next)
  slots : ∀ i u, (i,u) ∈ steps.flatMap Step.events → i < (local_types f).length
  last : ∀ i, .giveBack i ∈ steps → next = [] ∧ steps.getLast? = some (.giveBack i)
  routes : s.routes b = some (routing steps 0)
  returns : next = [] ∧ s.returnsAt b = true → s.contains f.parameters.length [] →
    steps.getLast? = some (.giveBack f.parameters.length)

def last (next : List Nat) (xs : List Step) : Step → Bool
  | .giveBack i => next.isEmpty && xs.getLast? == some (.giveBack i)
  | _ => true

abbrev Plan := List (Nat × List Step)

/-- A proposed schedule is untrusted. Recheck its erased event stream, route
    offsets, register bounds and return marker on the original source graph. -/
def rowFrom (pending : List Loan) (plan : Plan) (s : Source) (f : Function) (b : Nat) : Option (Row s f b) := do
  match h : s.accesses f b, routes : s.routes b with
  | some (es,next),some table =>
    let n := f.parameters.length
    let xs ← plan.lookup b <|> decode s n (s.returnsAt b) es.length 0 table pending es
    let emitted ← require (es = xs.flatMap Step.source ∧ table = routing xs 0)
    let bounded ← require (∀ e ∈ xs.flatMap Step.events, e.1 < (local_types f).length)
    let final ← require (xs.all (last next xs) = true ∧
      (next = [] ∧ s.returnsAt b = true → s.contains n [] → xs.getLast? = some (.giveBack n)))
    return ⟨xs,next,by rw [h,emitted.down.1],fun i u => bounded.down (i,u),by
      intro i mem
      simpa [last] using List.all_eq_true.mp final.down.1 (.giveBack i) mem,
      routes.trans (congrArg some emitted.down.2),final.down.2⟩
  | _,_ => none

def rowUsing := rowFrom []
def row := rowUsing []

def graph (plan : Plan) (s : Source) (f : Function) : Graph Step :=
  fun b => (rowUsing plan s f b).map fun r => (r.steps,r.next)

def conflict (a : Loan) (e : Event) : Bool :=
  let path := e.2.path
  e.1 == a.owner && match e.2.action with
  | .endLoan _ => false
  | .header =>
    a.mutable && (a.path.isPrefixOf path ||
      (path.isPrefixOf a.path && !(a.path.drop path.length).contains .behind))
  | .share _ | .inspect | .copy =>
    a.mutable && (a.path.isPrefixOf path || path.isPrefixOf a.path)
  -- A shared loan protects every descendant against a write or
  -- exclusive access, just as an exclusive loan does. Overwriting an
  -- outer pointer still leaves a loan of its referent alone.
  | .write | .deinit =>
    a.path.isPrefixOf path ||
      (path.isPrefixOf a.path && !(a.path.drop path.length).contains .behind)
  | .lend _ | .retain _ | .destroy | .move =>
    a.path.isPrefixOf path || path.isPrefixOf a.path

private theorem below_written (p q : Path) :
    (∃ tail, q = p ++ tail ∧ Side.behind ∉ tail) ↔
    p <+: q ∧ Side.behind ∉ q.drop p.length := by
  constructor
  · rintro ⟨tail,rfl,ok⟩
    exact ⟨List.prefix_append _ _,by simpa using ok⟩
  · exact fun h => ⟨_,(List.prefix_iff_eq_append.mp h.1).symm,h.2⟩

private theorem shared_written (a p : Path) :
    (∃ q, a <+: q ∧ ∃ tail, q = p ++ tail ∧ Side.behind ∉ tail) ↔
    a <+: p ∨ (p <+: a ∧ Side.behind ∉ a.drop p.length) := by
  constructor
  · rintro ⟨_,sub,tail,rfl,ok⟩
    rcases List.prefix_or_prefix_of_prefix sub (List.prefix_append _ _) with h | ⟨front,rfl⟩
    · exact .inl h
    · exact .inr ((below_written _ _).mp
        ⟨front,rfl,fun h => ok (((List.prefix_append_right_inj _).mp sub).mem h)⟩)
  · rintro (h|h)
    · exact ⟨p,h,[],by simp⟩
    · exact ⟨a,List.prefix_rfl,(below_written _ _).mpr h⟩

private theorem shared_taken (a p : Path) :
    (∃ q, a <+: q ∧ p <+: q) ↔ a <+: p ∨ p <+: a := by
  constructor
  · rintro ⟨_,left,right⟩
    exact List.prefix_or_prefix_of_prefix left right
  · rintro (h|h)
    · exact ⟨p,h,List.prefix_rfl⟩
    · exact ⟨a,List.prefix_rfl,h⟩

/-- Shared loans mark all covered places, and an exclusive loan marks
    its root. Propose an end exactly when those marks obstruct the
    access in the place judgment. Origin checks still decide whether
    the loan can actually end here. -/
theorem conflict_iff (a : Loan) (e : Event) :
    conflict a e = true ↔ e.1 = a.owner ∧
      (if a.mutable then ReadsPlace e.2 a.path ∨ WritesPlace e.2 a.path
       else ∃ q, a.path <+: q ∧ WritesPlace e.2 q) := by
  obtain ⟨i,p,u⟩ := e
  cases m : a.mutable
  · cases u <;> simp [conflict,m,WritesPlace,List.isPrefixOf_iff_prefix,
      shared_written,shared_taken]
  · cases u <;> simp [conflict,m,ReadsPlace,WritesPlace,List.isPrefixOf_iff_prefix,
      below_written]
    all_goals by_cases eq : a.path = p <;> simp [eq]

/-- The search remembers every place protected by a key. The
    checked schedule has a single end for that key on its owner. -/
structure ScheduledLoan extends Loan where
  others : List Path
  reserved : Bool

/-- Only the shared permission is in force before activation. Retain
    the original exclusive loan for the activation check. -/
def ScheduledLoan.exclusive (a : ScheduledLoan) := a.mutable && !a.reserved

def ScheduledLoan.obstructs (a : ScheduledLoan) (groups : List (List Slot)) (event : Event) : Bool :=
  let loan := {a.toLoan with mutable := a.exclusive}
  conflict loan event || (a.others.any fun path => conflict {loan with path} event) ||
    groups.any fun group => (group.any (fun s => s.1 == a.owner)) &&
      !compatibleAccess group ⟨a.toLoan,a.reserved⟩ event

/-- A call may activate a reservation from an earlier block. Propose
    the exact loan carried by the incoming edge. The row check matches
    the event and the origin check requires that same pending loan on
    every path through this row. -/
def incoming (live : List ScheduledLoan) :=
  rowFrom (live.filterMap fun a => if a.reserved then some a.toLoan else none) []

/-- Narrow only an unreserved, single-place loan. The origin check
    verifies the projected child and path in the post-call state. -/
def retention (live : List ScheduledLoan) : Step → Option Loan
  | .route r => do
    guard r.singleView
    let a ← live.find? fun a => !a.reserved && a.others.isEmpty &&
      (r.projectedLoan a.toLoan).isSome
    let path ← r.projectedLoan a.toLoan
    return {a.toLoan with path, child := r.dest.1}
  | _ => none

/-- End only loans obstructing the next step. An activation replaces its
    own reservation, whose shared permission lasts until that point. -/
def schedule (groups : List (List Slot)) (live : List ScheduledLoan) : List Step → List ScheduledLoan × List Step
  | [] => (live,[])
  | x :: xs =>
    let prior : List ScheduledLoan := match x with
      | .activate a => live.filter fun (b : ScheduledLoan) => b.key != a.key
      | _ => live
    -- A loop can reach the same shared borrow again without a
    -- conflicting access. Issuance requires a free key. End the old
    -- loan first and let the origin check reject stale descendants.
    let issued := match x with
      | .borrow b | .borrowField b .. | .borrowProduct b .. | .borrowParts b .. | .reserve b => some b.key
      | _ => none
    let (done,keep) := prior.partition fun a =>
      issued == some a.key || x.events.any (a.obstructs groups)
    let active := match x with
      | .borrow a | .borrowField a .. | .borrowProduct a .. | .activate a => ⟨a,[],false⟩ :: keep
      | .borrowParts a p ps => ⟨a,p :: ps,false⟩ :: keep
      | .reserve a => ⟨a,[],true⟩ :: keep
      | _ => keep
    let retained := retention active x
    let refined := match retained with
      | some a => active.map fun l => if l.key == a.key then ⟨a,[],false⟩ else l
      | none => active
    let (after,steps) := schedule groups refined xs
    let tail := match retained with
      | some a => Step.retain a :: steps
      | none => steps
    (after,(done.map fun (a : ScheduledLoan) => Step.finish a.owner a.key) ++ x :: tail)

/-- Choose one schedule per block. A join must validate this same schedule
    on all incoming paths, including active keys and derived origins. -/
def planWith (s : Source) (f : Function) (joins : List Nat) :
    Nat → Nat → List ScheduledLoan → Plan → Plan
  | 0,_,_,plan => plan
  | n+1,b,live,plan => Id.run do
    if (plan.lookup b).isSome then return plan
    let some r := incoming live s f b | return plan
    let (after,xs) := schedule s.storageGroups live r.steps
    let close := r.next.any joins.contains
    let steps := if close then xs ++ after.map (fun a => .finish a.owner a.key) else xs
    let active := if close then [] else after
    return r.next.foldl (fun acc j => planWith s f joins n j active acc) ((b,steps) :: plan)

def propose (s : Source) (f : Function) := planWith s f []

/-- A join cannot end a loan on just one incoming path. Try ending the
    outstanding loans on their own predecessors. The same path checker
    rejects a premature end or an attempt to end a lasting loan. -/
def beforeJoins (s : Source) (f : Function) (fuel : Nat) (plan : Plan) : Option Plan := do
  let next := plan.flatMap fun (b,_) => ((s.accesses f b).map Prod.snd).getD []
  let joins := next.eraseDups.filter (fun b => next.count b > 1)
  guard (!joins.isEmpty)
  return planWith s f joins fuel 0 [] []

/-- Rows that must agree on a set of incoming loans share one entry
    in the table. Propagate a decrease once per row, without generating
    the cross product of the predecessors and siblings of a branch.
    Queue order cannot add a key back to an existing intersection. -/
def arrivals (groups : List (List Slot)) (rows : List (Nat × List Step × List Nat))
    (classes : List (List Nat)) (fuel : Nat) : Option (Std.TreeMap Nat (List ScheduledLoan)) := do
  let ids : Std.TreeMap Nat Nat := .ofList (classes.flatMap fun xs =>
    xs.map fun j => (j,xs.headD j))
  let key := fun j => ids.getD j j
  let tasks := rows.reverse.map fun (j,xs,next) =>
    (j,key j,xs,(next.map key).eraseDups)
  let mut known : Std.TreeMap Nat (List ScheduledLoan) := .ofList [(key 0,[])]
  let mut visited : Std.TreeMap Nat Nat := {}
  for _ in [:fuel] do
    let mut changed := false
    for (j,k,xs,next) in tasks do
      let some live := known[k]? | continue
      if visited[j]? == some live.length then continue
      visited := visited.insert j live.length
      let (after,_) := schedule groups live xs
      for dst in next do
        let old := known[dst]?
        let keep := match old with
          | none => after
          | some prev => prev.filter (fun a => after.any (·.key == a.key))
        if old.any (·.length == keep.length) then continue
        known := known.insert dst keep
        changed := true
    if !changed then
      let mut result : Std.TreeMap Nat (List ScheduledLoan) := {}
      for (j,k,_,_) in tasks do
        let live ← known[k]?
        result := result.insert j live
      return result
  none

/-- Recover the steps before scheduling and the reachable successors. -/
def rowsOf (s : Source) (f : Function) (plan : Plan) : Option (List (Nat × List Step × List Nat)) :=
  plan.mapM fun (j,xs) => do
    let (_,next) ← s.accesses f j
    let raw := xs.filter fun step => match step with | .finish .. | .retain .. => false | _ => true
    return (j,raw,next)

/-- An end at a branch applies to every successor of the branch.
    Intersect the available keys over that entire group of targets,
    transitively when two branches have a common target. Otherwise
    ending a loan to satisfy one join can leave an unmatched end in
    another arm. This is search only. The checker visits the original
    successors and revalidates every loan use and end. -/
def branchGroups (choices : List (List Nat)) : List (List Nat) :=
  choices.foldl (fun groups next =>
    if next.length < 2 then groups else
      let (same,other) := groups.partition (fun group => group.any next.contains)
      (next ++ same.flatten).eraseDups :: other) []

/-- Put ends on the predecessors of a join for keys that would otherwise
    be present on only some incoming edges. An edge with multiple targets
    still uses one schedule, checked separately at every successor. -/
def commonPlan (s : Source) (f : Function) (fuel : Nat) (plan : Plan)
    (coupled := false) : Option Plan := do
  let rows ← rowsOf s f plan
  let groups := if coupled then branchGroups (rows.map (·.2.2)) else []
  guard (!coupled || !groups.isEmpty)
  let known ← arrivals s.storageGroups rows groups fuel
  let result ← rows.mapM fun (j,xs,next) => do
    let (after,steps) := schedule s.storageGroups (← known[j]?) xs
    let targets ← next.mapM (fun b => known[b]?)
    let done := after.filter fun a => targets.any fun live => !live.any (·.key == a.key)
    return (j,steps ++ done.map (fun a => Step.finish a.owner a.key))
  guard (result != plan)
  return result

def Valid (s : Source) (f : Function) (xs : List Step) :=
  Follows s f (initial s f) xs ∧ ∀ i, i < (local_types f).length →
    AcceptsFrom (s.permissions i) (decide (i < f.parameters.length)) (uses xs i)

inductive Tree (s : Source) (f : Function) (g : Graph Step) : Nat → List Step → Prop
  | leaf {b prior xs} : g b = some (xs,[]) → Valid s f (prior ++ xs) → Tree s f g b prior
  | fork {b prior xs next} : g b = some (xs,next) → next ≠ [] →
      (∀ j ∈ next, Tree s f g j (prior ++ xs)) → Tree s f g b prior

variable {s : Source} {f : Function} {g : Graph Step} {prior xs : List Step} {b : Nat}

theorem Tree.children (tree : Tree s f g b prior) :
    ∃ ys js, g b = some (ys,js) ∧ ∀ j ∈ js, Tree s f g j (prior ++ ys) := by
  cases tree with
  | leaf h _ => exact ⟨_,_,h,by simp⟩
  | fork h _ next => exact ⟨_,_,h,next⟩

theorem Tree.complete (tree : Tree s f g b prior) :
    ∃ ys, Valid s f (prior ++ ys) := by
  induction tree with
  | leaf _ ok => exact ⟨_,ok⟩
  | fork _ nonempty _ ih =>
    obtain ⟨j,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨ys,ok⟩ := ih j mem
    exact ⟨_ ++ ys,by rw [← List.append_assoc]; exact ok⟩

theorem Tree.extend (tree : Tree s f g b prior) (path : PrefixOf g b xs) :
    ∃ ys, xs <+: ys ∧ Valid s f (prior ++ ys) := by
  induction path generalizing prior with
  | stop atBlock front =>
    obtain ⟨_,_,atRow,children⟩ := tree.children
    cases Option.some.inj (atBlock.symm.trans atRow)
    cases tree with
    | leaf eq valid =>
      cases Option.some.inj (atBlock.symm.trans eq)
      exact ⟨_,front,valid⟩
    | fork eq has edges =>
      cases Option.some.inj (atBlock.symm.trans eq)
      obtain ⟨j,mem⟩ := List.exists_mem_of_ne_nil _ has
      obtain ⟨ys,ok⟩ := (edges j mem).complete
      exact ⟨_ ++ ys,front.trans (List.prefix_append _ _),by rw [← List.append_assoc]; exact ok⟩
  | edge atBlock mem _ ih =>
    obtain ⟨_,_,atRow,children⟩ := tree.children
    cases Option.some.inj (atBlock.symm.trans atRow)
    obtain ⟨ys,part,ok⟩ := ih (children _ mem)
    exact ⟨_ ++ ys,(List.prefix_append_right_inj _).mpr part,by rw [← List.append_assoc]; exact ok⟩

theorem Tree.safe {plan} (tree : Tree s f (graph plan s f) 0 []) : BorrowSafe s f := by
  refine ⟨graph plan s f,paths_checks ?_ ?_⟩
  · refine ⟨fun j => ∃ prev, Tree s f (graph plan s f) j prev,⟨_,tree⟩,?_⟩
    rintro j ⟨prev,t⟩
    obtain ⟨ys,js,h,next⟩ := t.children
    obtain ⟨r,eq,same⟩ := Option.map_eq_some_iff.mp h
    cases same
    exact ⟨_,_,h,r.raw,fun k mem => ⟨_,next k mem⟩,r.slots,r.last,r.routes,r.returns⟩
  intro ys path
  obtain ⟨zs,pre,valid⟩ := tree.extend path
  exact ⟨zs,pre,valid⟩

def validate (s : Source) (f : Function) (p : Modes) (perms : s.permissions = permissions p)
    (xs : List Step) : Option (Derived s (Valid s f xs)) := do
  let calls ← follows s f (initial s f) [] (by intro k a h; contradiction) xs
  let n := (local_types f).length
  let ok ← require (PlaceChecks.partition p f.parameters.length (n+1) 0 n
    (xs.flatMap Step.events) = true)
  return calls.map fun flow => ⟨flow,fun i bound => by
    rw [perms]
    exact PlaceChecks.partition_sound ok.down i (Nat.zero_le _) (by simpa [n] using bound)⟩

def search (s : Source) (f : Function) (p : Modes) (perms : s.permissions = permissions p)
    (g : Graph Step) : Nat → (b : Nat) → (prior : List Step) → Option (Derived s (Tree s f g b prior))
  | 0,_,_ => none
  | fuel+1,b,prior => do
    match h : g b with
    | none => none
    | some (xs,next) =>
      if empty : next = [] then
        let valid ← validate s f p perms (prior ++ xs)
        return valid.map fun ok => .leaf (by rw [h,empty]) ok
      else
        let sub ← collect (fun j => Tree s f g j (prior ++ xs))
          (fun j => search s f p perms g fuel j (prior ++ xs)) next
        return sub.map fun children => .fork h empty children

/-- A schedule from outside the kernel skips the search for loan ends.
    Every path still checks the exact source events, demands and routes. -/
def confirm (s : Source) (f : Function) (p : Modes) (perms : s.permissions = permissions p)
    (fuel : Nat) (plan : Plan) : Option (Derived s (BorrowSafe s f)) :=
  (search s f p perms (graph plan s f) fuel 0 []).map (·.map Tree.safe)

def solutions (s : Source) (f : Function) (fuel : Nat) {α : Type} (attempt : Plan → Option α) :=
  attempt [] <|> do
    let plan := propose s f fuel 0 [] []
    attempt plan <|> (beforeJoins s f fuel plan).bind attempt <|>
      (commonPlan s f fuel plan).bind attempt <|>
      (commonPlan s f fuel plan true).bind attempt

def check (s : Source) (f : Function) (p : Modes) (perms : s.permissions = permissions p)
    (fuel : Nat) (proposed : Option Plan := none) : Option (Derived s (BorrowSafe s f)) :=
  match proposed with
  | some plan => confirm s f p perms fuel plan
  | none => solutions s f fuel (confirm s f p perms fuel)

/-- Additional outlives facts preserve the witness graph, including the
    original loan endpoints and all checks on every finite prefix. -/
theorem widen {s : Source} {out : OutlivesResult} (safe : BorrowSafe s f)
    (h : ∀ i, s.outlivesResult i → out i) : BorrowSafe {s with outlivesResult := out} f := by
  let t := {s with outlivesResult := out}
  have throughEq (e i cap pre path) :
      Through t e i cap pre path = Through s e i cap pre path := by
    induction path generalizing pre with
    | nil => rfl
    | cons side path ih => cases side <;> simp only [Through,ih] <;> rfl
  have storeEq (e dest i keys) :
      StoreChain t e dest i keys = StoreChain s e dest i keys := by
    induction keys generalizing i with
    | nil => rfl
    | cons k ks ih =>
      simp only [StoreChain,throughEq,ih]
      rfl
  have step {e x} (ok : Allowed s f e x) : Allowed t f e x := by
    have eq : retiring t x = retiring s x := by cases x <;> rfl
    refine jointStep_iff.mpr ⟨?_,(jointStep_iff.mp ok).2.1,fun closed => eq.trans ((jointStep_iff.mp ok).2.2 closed)⟩
    replace ok := (jointStep_iff.mp ok).1
    cases x <;> try exact ok
    all_goals try
      simp only [AllowedAt,Moving,OperandTransfer,OperandOk,Reachable,CanIssue,CanIssueField,CanRoute,
        StoreThrough,LocalStore,StoreBound,ProjectedStore,CanInstall,InputInstall,LocalInstall,CanView,Reborrows.guarded,ProjectedReceiver,throughEq,storeEq]
      exact ok
    case giveBack i =>
      refine ⟨ok.1,?_⟩
      intro path m kind
      have escape := ok.2 path m kind
      change (if s.conditional (i,[]) (i,path) && e.absent (i,path) then
        e.lookup (i,path) = none else EscapesAt t f.parameters.length e (i,path))
      split at escape <;> rename_i absent
      · rwa [ite_eq_left absent]
      rw [ite_eq_right absent]
      obtain ⟨o,r,lookup,ready,root,within,may,bounds⟩ := escape
      refine ⟨o,r,lookup,ready,root,within,?_,?_⟩
      · cases r with
        | input _ => exact h _ may
        | choices _ _ => exact fun p m => h _ (may p m)
        | _ => exact may
      · unfold WithinRegion at bounds ⊢
        have kinds : t.kind = s.kind := rfl
        rw [kinds]
        cases lenders : e.lenders (i,path) s.kind <;> rw [lenders] at bounds
        · exact bounds
        refine ⟨bounds.1,bounds.2.1.imp_right ?_,bounds.2.2⟩
        intro all lender mem
        have fit := all lender mem
        cases lender with
        | none => exact fit
        | some lender =>
          cases lender with
          | input x => exact ⟨fit.1,h _ fit.2⟩
          | choices _ _ => exact fun p m => ⟨(fit p m).1,h _ (fit p m).2⟩
          | _ => exact fit
  have trace {e xs} (ok : Follows s f e xs) : Follows t f e xs := by
    induction xs generalizing e with
    | nil => trivial
    | cons _ _ ih => exact ⟨step ok.1,ih ok.2⟩
  obtain ⟨g,⟨matched,follow⟩,places⟩ := safe
  exact ⟨g,⟨matched,fun ys path => trace (follow ys path)⟩,places⟩

end Rust.Coverage.LoanPaths
