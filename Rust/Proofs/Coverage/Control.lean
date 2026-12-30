-- Local: Infer initialized locations and check every reachable Rattle dispatch arm.
module

public import Rust.Proofs.Coverage.Linear

@[expose] public section
namespace Rust.Coverage.Control
open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Denotation
open Rust.Storage Rust.Storage.Linear Rust.References Rust.Transfers Rust.Borrow.Flow
open Rust.Coverage.Linear (Boundary Trace)

variable {D : Declarations} {F : Frame D} {s : Source} {f : Language.Function}
  {args : RegisterTypes} {count pc : Nat} {hs : Homes} {q : State}

abbrev Table := List (Nat × List Local)

structure Work where
  rows : Table
  pending : List Nat

def join (work : Work) (j : Nat) (offer : List Local) : Work :=
  let queue := fun _ : Unit =>
    if work.pending.contains j then work.pending else work.pending ++ [j]
  match work.rows.lookup j with
  | none => ⟨(j,offer) :: work.rows,queue ()⟩
  | some seen =>
    let next := seen.filter offer.contains
    if next.length = seen.length then work else
      ⟨(j,next) :: work.rows.filter (fun r => r.1 != j),queue ()⟩

def writes (raw : Trace) : List Local := raw.filterMap fun e =>
  match e with
  | (i,⟨[],.write⟩) => some i
  | _ => none

def propagate (s : Source) (f : Language.Function) (work : Work) (j : Nat) : Work := Id.run do
  let some xs := work.rows.lookup j | return work
  let some (raw,next) := s.accesses f j | return work
  let out := (writes raw).foldl (fun regs i => if regs.contains i then regs else i :: regs) xs
  return next.foldl (fun work k => join work k out) work

/-- Only revisit a reachable row when a predecessor changes the offered
    register set. The final check justifies entry and every edge even if
    the work list has not stabilized within the search budget. -/
def infer (s : Source) (f : Language.Function) : Nat → Work → Table
  | 0,work => work.rows
  | _+1,⟨rows,[]⟩ => rows
  | n+1,⟨rows,j :: js⟩ => infer s f n (propagate s f ⟨rows,js⟩ j)

abbrev Links := List ((Local × Trail) × Link)

abbrev Pins := List (Local × Bool)
abbrev Domains := List (Local × List Value)

open ScalarValues

/-- A stored value proves presence. An exclusion only restricts a
    component if it exists in the decoded input. -/
inductive FieldPin where
  | stored (bit : Bool)
  | excludes (bit : Bool)

/-- A proposed refinement of dispatch rows. Entry and each predecessor
    must establish every proposed value from the Rattle instructions. -/
structure Hints where
  size : Nat := 0
  pins : Nat → Pins := fun _ => []
  selected : Nat → List (Local × Nat) := fun _ => []
  domains : Domains := []
  localDomains : Nat → Domains := fun _ => []
  trackBounds : Bool := false
  localLinks : Nat → Links := fun _ => []
  links : Links := []
  table : Option Table := none
  trackOrigins : Bool := false
  fieldPins : Nat → List (Borrow.Flow.Slot × FieldPin) := fun _ => []

abbrev HomeTags := List (Local × Trail × Nat)

abbrev Reservations := List (Local × Local × Borrow.Places.Event)

/-- Look backwards from a possible activation. Every incoming edge must
    supply the reservation up to the row that issued it. A limit or a
    conflicting proposal can only cause the edge checker to fail. -/
def reservePlan (s : Source) (f : Language.Function) (rows : Table) :
    List (Nat × List (Local × Borrow.Places.Event)) := Id.run do
  let addresses := Footprints.gather (fun st => match st with
    | .assign x (.address_of _) => [x]
    | _ => []) f.body
  unless addresses.any (fun x => s.reference x == some true) do return []
  let mut sources := []
  let mut uses := []
  let mut preds : List (Nat × Nat) := []
  for (j,_) in rows do
    let some (events,next) := s.accesses f j | continue
    preds := (next.map fun k => (k,j)) ++ preds
    for (i,u) in events, following in events.tail.map some ++ [none] do
      match u.action,following with
      | .share k,some (x,⟨[],.write⟩) =>
        if s.reference x == some true then
          sources := (k,j,x,i,u.path) :: sources
      | .lend k,_ => uses := (k,j,i,u.path) :: uses
      | _,_ => pure ()
  let mut result : List (Nat × List (Local × Borrow.Places.Event)) := []
  for (k,j,i,p) in uses do
    let some (_,_,x,_,_) := sources.find? fun (key,_,_,owner,path) =>
      key == k && owner == i && path == p | continue
    let mut todo := [j]
    let mut seen := []
    for _ in [:preds.length + 1] do
      let b :: rest := todo | break
      todo := rest
      if seen.contains b then continue
      seen := b :: seen
      if sources.any (fun (key,row,_,_,_) => key == k && row == b) then continue
      let wanted := (x,i,⟨p,.lend k⟩) :: (result.lookup b).getD []
      result := (b,wanted) :: result
      todo := (preds.filterMap fun (dst,src) => if dst == b then some src else none) ++ todo
  return result

structure Facts where
  rows : Table
  hints : Hints
  tags : Nat → Links
  homeTags : Nat → HomeTags
  reserved : Nat → List (Local × Borrow.Places.Event) := fun _ => []
  ranges : Domains := []
  /-- Keep register facts and saved components together on each path. -/
  choices : Nat → List (Links × Links) := fun _ => [([],[])]
  stored : Nat → Links := fun _ => []

def Facts.keys (facts : Facts) := facts.rows.map Prod.fst

/-- Along one edge both the prior lower bound and the guard hold,
    unless the register changed. A different scalar kind or a different
    refinement still replaces the previous fact. -/
def alongEdge (prior : Links) (changed : List Local) (extra : Links) : Links :=
  let stable := prior.filter fun ((a,_),_) => !changed.contains a
  let learned := extra.map fun (key,link) =>
    match link,stable.lookup key with
    | .lower k n,some (.lower t m) =>
      (key,if k == t then .lower k (max n m) else link)
    | _,_ => (key,link)
  learned ++ stable.filter fun (key,_) => (extra.lookup key).isNone

/-- At a join use the minimum of the predecessor bounds. Do not
    propose a component absent from any predecessor. The ordinary
    transfer judgment checks the proposal on each incoming edge. -/
def commonLinks (choices : List Links) : Links :=
  (choices.head?.getD []).filterMap fun (key,link) => do
    if let .lower k n := link then
      let mut bound := n
      for links in choices do
        let some (.lower t m) := links.lookup key | none
        guard (k == t)
        bound := min bound m
      return (key,.lower k bound)
    guard (choices.all (·.contains (key,link)))
    return (key,link)

/-- Propose facts at dispatch entries. A write kills all facts about
    the changed register. At joins retain the intersection of the
    predecessors. The transfer checker still verifies each edge. -/
def transitionFacts (s : Source) (f : Language.Function) (keys : List Nat)
    (offers : Nat → Option (Links → List (Nat × (Local × Trail) × Link)))
    (invalidated : Trace → List Local := writes) :
    List (Nat × Links) := Id.run do
  let schedule := keys.filterMap fun j => (offers j).map (j,·)
  if schedule.isEmpty then return []
  let edges := keys.flatMap fun j => Id.run do
    let some (events,next) := s.accesses f j | return []
    let changes := invalidated events
    let step := (schedule.lookup j).getD (fun _ => [])
    return next.map fun k => (k,j,changes,step)
  let rows := keys.map fun j => (j,edges.filter fun e => e.1 == j)
  let mut facts : List (Nat × Links) := []
  for _ in [:keys.length] do
    let prior := facts
    let mut next := []
    for (k,incoming) in rows do
      if k == 0 then continue
      let choices := incoming.map fun (_,j,changed,step) =>
        let before := (prior.lookup j).getD []
        let extra := (step before).filterMap fun (dst,link) => if s.arm k == dst then some link else none
        alongEdge before changed extra
      let common := commonLinks choices
      if !common.isEmpty then next := (k,common) :: next
    facts := next
    if facts == prior then break
  return facts

def edgeFacts (s : Source) (f : Language.Function) (keys : List Nat)
    (offers : Nat → List (Nat × (Local × Trail) × Link)) : List (Nat × Links) :=
  transitionFacts s f keys fun j =>
    let links := offers j
    if links.isEmpty then none else some fun _ => links

/-- A direct Boolean test, possibly preceded by a field extraction.
    These are candidate equalities, checked against the actual branch
    operand before they can be used to rule out a successor. -/
def testedComponent : Body → Option ((Local × Trail) × Nat × Nat)
  | .seq (.assign x (.extract (.copy i) k j)) (.seq (.cond (.copy y) yes no) .skip) => do
    guard (x == y && i != x)
    return ((i,[(k,j)]),← branchTarget yes,← branchTarget no)
  | .seq (.cond (.copy x) yes no) .skip => do
    return ((x,[]),← branchTarget yes,← branchTarget no)
  | .seq _ rest => testedComponent rest
  | .skip => none

/-- Even a field update can invalidate the saved image of a stack slot. -/
def homeWrites (events : Trace) : List Local :=
  events.filterMap fun (i,e) => if e.action == .write then some i else none

/-- Keep alternatives separate when a later branch depends on which
    predecessor was taken. A bounded work list is only a heuristic. On
    exhaustion, fall back to facts common to all predecessors. -/
def casePaths (s : Source) (f : Language.Function) (keys : List Nat)
    (step : Nat → Nat → Links → List Links) (invalidated : Trace → List Local := writes) :
    Option (List (Nat × Links)) := Id.run do
  let mut todo : List (Nat × Links) := [(0,[])]
  let mut done : List (Nat × Links) := []
  for _ in [:8 * keys.length + 1] do
    let (j,prior) :: rest := todo | return some done
    todo := rest
    done := (j,prior) :: done
    let some (events,next) := s.accesses f j | return none
    let changed := invalidated events
    let carry := prior.filter fun ((i,_),_) => !changed.contains i
    for k in next do
      for values in step j (s.arm k) carry do
        if done.contains (k,values) || todo.contains (k,values) then continue
        todo := (k,values) :: todo
  return none

def casePlan (s : Source) (f : Language.Function) (keys : List Nat)
    (offers : Nat → List (Nat × (Local × Trail) × Link)) (invalidated : Trace → List Local := writes) :
    Option (List (Nat × Links)) :=
  casePaths s f keys (invalidated := invalidated) fun j k carry => Id.run do
    let extra := (offers j).filterMap fun (dst,link) => if k == dst then some link else none
    if extra.any (fun (key,v) => (carry.lookup key).any (· != v)) then return []
    return [carry ++ extra.filter (fun (key,_) => (carry.lookup key).isNone)]

/-- Distinct loan histories can give one runtime arm several proof
    rows. Only tests in distinct arms provide a reason to split the
    incoming states. The resulting facts are checked on every row. -/
def repeatedTests (arms : Arms) (indices : List Nat)
    (inspect : Body → Option ((Local × Trail) × Nat × Nat) := testedComponent) :=
  let tests := indices.eraseDups.filterMap fun arm =>
    (inspect (blockAt arm arms)).map fun test => (arm,test)
  tests.filter fun (arm,source,_,_) =>
    tests.any fun (other,key,_,_) => arm != other && source == key

def testOffers (s : Source) (tests : List (Nat × (Local × Trail) × Nat × Nat))
    (j : Nat) : List (Nat × (Local × Trail) × Link) :=
  match tests.lookup (s.arm j) with
  | some (src,yes,no) =>
    if yes == no then [] else [(yes,src,.literal (.bool true)),(no,src,.literal (.bool false))]
  | none => []

def withTests (s : Source) (f : Language.Function) (arms : Arms) (facts : Facts) : Facts := Id.run do
  if (Footprints.gather (fun st => match st with | .unreachable => [()] | _ => []) f.body).isEmpty then
    return facts
  let repeated := repeatedTests arms (facts.keys.map s.arm)
  if repeated.isEmpty then return facts
  -- A branch can outlive the register it tested. Keep the split, but
  -- only request observations about registers used at the target.
  let active := fun j (xs : Links) => xs.filter fun ((i,_),_) => ((facts.rows.lookup j).getD []).contains i
  let offers := testOffers s repeated
  if let some rows := casePlan s f facts.keys offers then
    let choices := fun j => rows.filterMap fun (k,values) => if j == k then some (active j values) else none
    return {facts with choices := fun j => (choices j).eraseDups.map (·,[])}
  let rows := edgeFacts s f facts.keys offers
  return {facts with choices := fun j => [(active j ((rows.lookup j).getD []),[])]}

/-- Keep the different truth assignments that reach a join. A field
    tested later can distinguish paths that agree on another field. -/
def withStoredTests (s : Source) (f : Language.Function) (arms : Arms)
    (facts : Facts) : Facts := Id.run do
  let repeated := repeatedTests arms (facts.keys.map s.arm) Ranges.storedTest
  if repeated.isEmpty then return facts
  let some rows := casePlan s f facts.keys (testOffers s repeated) homeWrites | return facts
  let choices := fun j => (facts.choices j).flatMap fun (regs,saved) =>
    rows.filterMap fun (k,values) => if j == k then some (regs,values ++ saved) else none
  return {facts with choices,hints := {facts.hints with trackBounds := true}}

/-- Track tests of the same storage across distinct arms. An omitted
    fact is harmless. An incorrect fact fails the incoming edge check. -/
def withComparisons (D : Declarations) (s : Source) (f : Language.Function) (arms : Arms)
    (facts : Facts) : Facts := Id.run do
  let tests := (facts.keys.map s.arm).eraseDups.filterMap fun j =>
    (Ranges.inspectTest (blockAt j arms)).map (j,·)
  let repeated := tests.filter fun (j,t) => tests.any fun (k,u) =>
    j != k && t.source.home == u.source.home && t.source.trail == u.source.trail
  if repeated.isEmpty then return facts
  -- A saved field is split only on the first observation. A later
  -- comparison can exploit the existing bound but cannot replace
  -- its certificate with a fresh case split.
  let rows := transitionFacts s f facts.keys fun j => do
    let test ← repeated.lookup (s.arm j)
    let offered := test.offers D
    return fun before => offered.filter fun (_,key,_) => (before.lookup key).isNone
  return {facts with
    hints := {facts.hints with trackBounds := true}
    stored := fun j => (rows.lookup j).getD []}

def get (facts : Facts) (j : Nat) := facts.rows.lookup j

/-- A payload read suggests a variant invariant for the arm that
    contains it. This is only a proposal. Each incoming edge, including
    loop back edges, must prove it from an actual observation. -/
def requirements (observed : List Local) : Body → Links
  | .skip => []
  | .seq (.assign _ (.extract (.copy i) k _)) rest =>
    let more := requirements observed rest
    if observed.contains i then ((i,[]),.variant k) :: more else more
  | .seq _ rest => requirements observed rest

/-- Keep each variant index in the trail. This is a proposal for
    search, including sums nested inside other payloads. -/
def componentPath : Place → Option (Local × Trail)
  | .deref (.copy a) _ => some (a,[])
  | .field_of p k j => do
    let (a,path) ← componentPath p
    return (a,path ++ [(k,j)])
  | _ => none

/-- Candidate whole-value stores for tracing a reloaded component.
    A store is only a hint. The typed memory on every incoming edge
    must still supply the value and its publication at the reload. -/
def wholeStores (body : Body) : List (Local × Local) :=
  Footprints.gather (fun st => match st with
    | .store (.deref (.copy a) _) (.copy i) => [(a,i)]
    | _ => []) body

/-- Keep the path inside a call result separate from the path inside
    the object it points to. Reconstructing a product and extracting
    a field cancel only for the same constructor. Competing writes
    to a stack home do not identify a unique provider. -/
def providerPath (defs : List (Local × Statement)) (stores : List (Local × Local))
    (addresses : Bool) : Nat → Local → Trail → Trail → Option (Nat × Trail × Trail)
  | 0,_,_,_ => none
  | fuel+1,i,path,inside => do
    match ← defs.lookup i with
    | .call _ (.function id []) _ => return (id,path,inside)
    | .assign _ (.operand (.copy j)) => providerPath defs stores addresses fuel j path inside
    | .assign _ (.extract (.copy j) k field) =>
      providerPath defs stores addresses fuel j ((k,field) :: path) inside
    | .assign _ (.construct _ tag ops) =>
      let (k,field) :: rest := path | none
      guard (k == tag)
      let .copy j ← ops[field]? | none
      providerPath defs stores addresses fuel j rest inside
    | .assign _ (.load p) =>
      let (home,trail) ← componentPath p
      let [(_,j)] := stores.filter (·.1 == home) | none
      providerPath defs stores addresses fuel j (trail ++ path) inside
    | .assign _ (.address_of p) =>
      guard (addresses && path.isEmpty)
      let (j,pre) ← componentPath p
      providerPath defs stores addresses fuel j [] (pre ++ inside)
    | _ => none

/-- Demand an initialization bit only on paths leading to use of a
    protected payload. A selector read or a whole store can
    establish the bit. The edge checker validates every prediction. -/
structure VariantPaths where
  key : Local
  selectors : List (Local × Trail)
  payloads : List (Local × Trail)
  requires : List Nat
  components : List (Borrow.Flow.Slot × Trail)

def variantPaths (F : Frame D) (f : Language.Function) (links : Links) (g : VariantCell) :
    List VariantPaths :=
  let fields := Footprints.gather (fun st => match st with
    | .assign _ (.load p) | .store p _ =>
      (Footprints.select F p).toList.filterMap fun part => do
        let .captured _ d ← links.lookup (part.root,[]) | none
        guard (d = g.holder)
        return ((← componentPath p),part.offset,part.ty)
    | _ => []) f.body
  let selectors := fields.filterMap fun (id,off,c) =>
    if off = g.selector ∧ c = .scalar (.int g.kind) then some id else none
  g.payloads.map fun x =>
    let payloads := fields.filterMap fun (id,off,c) =>
      if off = x.offset ∧ c = x.ty then some id else none
    let components := fields.filterMap fun ((r,path),_,_) => do
      let (_,pre) ← payloads.find? fun (a,p) => r = a && p.isPrefixOf path && p.length < path.length
      return ((r,.behind :: Storage.Linear.componentPath path),path.drop pre.length)
    {key := x.key,selectors,payloads,components,requires := x.requires}

def protectedComponent (paths : List VariantPaths) (slot : Borrow.Flow.Slot) :
    Option (Local × Trail) :=
  paths.findSome? fun path => do
    return (path.key,← path.components.lookup slot)

/-- A predicted test refers to a source slot. An actual stored value
    can require its constructor. An input exclusion cannot. -/
def withPayloadTests (facts : Facts) (paths : List VariantPaths) : Facts := Id.run do
  if paths.isEmpty then return facts
  let requests := facts.rows.filterMap fun (j,active) => do
    let fields := (facts.hints.fieldPins j).filterMap fun (slot,pin) => do
      let (a,p) ← protectedComponent paths slot
      match pin with
      | .stored bit =>
        guard (active.contains a)
        let (k,_) :: _ := p | none
        return (((a,p),Link.literal (.bool bit)),some (a,[],k))
      | .excludes bit =>
        guard (j == 0 || active.contains a)
        return (((a,p),Link.excludes [.bool bit]),none)
    guard (!fields.isEmpty)
    return (j,fields)
  if requests.isEmpty then return facts
  return {facts with
    stored := fun j => ((requests.lookup j).getD []).map Prod.fst ++ facts.stored j
    homeTags := fun j => ((requests.lookup j).getD []).filterMap Prod.snd ++ facts.homeTags j}

def VariantPaths.action (paths : VariantPaths) (constants : List (Local × Nat)) : Statement → List (Option Bool)
  | .assign _ (.load p) | .assign _ (.variant_at p) =>
    (componentPath p).toList.filterMap fun (root,path) =>
      if paths.selectors.contains (root,path) then some (some false)
      else if paths.payloads.any (fun (r,pre) => r == root && pre.isPrefixOf path) then some (some true)
      else none
  | .store p op =>
    (componentPath p).toList.filterMap fun id => do
      -- A whole store establishes its own tag. A write to a
      -- descendant must first justify the enclosing constructor.
      if paths.payloads.contains id then return some false
      if paths.payloads.any (fun (r,pre) => r == id.1 && pre.isPrefixOf id.2) then return some true
      guard (paths.selectors.contains id)
      let k := match op with
        | .constant (.int _) n => some n
        | .copy i => constants.lookup i
        | _ => none
      return k.map paths.requires.contains
  | _ => []

def variantRows (s : Source) (f : Language.Function) (arms : Arms) (rows : Table)
    (paths : List VariantPaths) : Table := Id.run do
  if paths.isEmpty then return rows
  let steps := rows.filterMap fun (j,_) => do
    let (_,next) ← s.accesses f j
    let body := blockAt (s.arm j) arms
    let aborts := !(Footprints.gather (fun st => match st with
      | .abort _ => [()] | _ => []) body).isEmpty
    let constants := Footprints.gather (fun st => match st with
      | .assign x (.operand (.constant (.int _) n)) => [(x,n)]
      | _ => []) body
    let touches := paths.filterMap fun p =>
      let acts := Footprints.gather (p.action constants) body
      acts.head?.map fun need => (p.key,need.getD (!aborts))
    return (j,next,touches)
  let mut demands : Table := []
  for _ in [:rows.length+1] do
    let prior := demands
    demands := steps.map fun (j,next,touches) =>
      let needed := paths.filterMap fun p =>
        let need := match touches.lookup p.key with
          | some b => b
          | none => next.any fun k => ((prior.lookup k).getD []).contains p.key
        if need then some p.key else none
      (j,needed)
    if prior == demands then break
  return rows.map fun (j,xs) => (j,xs ++ (demands.lookup j).getD [])

/-- Only request a variant at a projection of the observed component.
    Every predecessor must establish it from an actual home read. -/
def projectedTag (observed : List (Local × Trail)) : Place → HomeTags
  | .field_of p k _ =>
    match componentPath p with
    | some (a,trail) =>
      let outer := projectedTag observed p
      if observed.contains (a,trail) then (a,trail,k) :: outer else outer
    | none => projectedTag observed p
  | _ => []

def usesAddress (aliases : List Local) : Body → Bool
  | .seq (.assign _ (.load (.deref (.copy i) _))) rest
  | .seq (.store (.deref (.copy i) _) _) rest
  | .seq (.assign _ (.variant_at (.deref (.copy i) _))) rest => aliases.contains i || usesAddress aliases rest
  | .seq (.assign x (.operand (.copy i))) rest =>
    usesAddress (if aliases.contains i then x :: aliases else aliases.erase x) rest
  | .seq _ rest => usesAddress aliases rest
  | .skip => false

/-- An incoming address can still select a payload of its original
    home. A predecessor must supply both the alias and the tag. -/
def aliasTag (observed : List (Local × Trail)) (links : Links) : Place → HomeTags
  | .deref (.copy i) _ =>
    match links.lookup (i,[]) with
    | some (.address ref) => projectedTag observed ref.place
    | _ => []
  | .field_of p _ _ => aliasTag observed links p
  | _ => []

def homeRequirements (observed : List (Local × Trail)) (links : Links) : Body → HomeTags
  | .seq (.assign _ (.load p)) rest | .seq (.assign _ (.variant_at p)) rest
  | .seq (.store p _) rest =>
    projectedTag observed p ++ aliasTag observed links p ++ homeRequirements observed links rest
  | .seq (.assign x (.address_of p)) rest =>
    (if usesAddress [x] rest then projectedTag observed p else []) ++ homeRequirements observed links rest
  | .seq _ rest => homeRequirements observed links rest
  | .skip => []

/-- A payload read may need a tag across intervening branches or
    observations of sibling fields. Propagate the demand back to the
    previous observation of this component or a write to the home.
    Every edge must still establish the proposed facts. -/
def tagRequirements (s : Source) (f : Language.Function) (arms : Arms) (rows : Table)
    (observed : List (Local × Trail)) (direct : Nat → HomeTags)
    (resolved : List (Nat × List (Local × Trail)) := []) : List (Nat × HomeTags) := Id.run do
  if observed.isEmpty then return []
  let steps := rows.filterMap fun (j,_) => do
    let (events,next) ← s.accesses f j
    let seen := Footprints.gather (fun st => match st with
      | .assign _ (.variant_at p) => (componentPath p).toList
      | _ => []) (blockAt (s.arm j) arms)
    let changed := homeWrites events
    let inspected := seen ++ (resolved.lookup j).getD []
    -- A nested switch can read distinct payloads after testing the
    -- same component. Its arms do not impose simultaneous entry tags.
    -- Leave those reads to the branch checker at the observation.
    let required := (direct j).eraseDups
    let incoming := required.filter fun (i,p,k) =>
      !inspected.contains (i,p) || !required.any fun (a,q,b) => i == a && p == q && k != b
    return (j,next,inspected,changed,incoming)
  let mut demands := steps.map fun (j,_,_,_,req) => (j,req)
  for _ in [:min 24 rows.length] do
    let prior := demands
    demands := steps.map fun (j,next,seen,changed,req) =>
      let needed := next.flatMap fun k => (prior.lookup k).getD []
      let carry := needed.filter fun (i,p,k) =>
        !changed.contains i && !seen.contains (i,p) &&
        !(req ++ needed).any fun (a,q,b) => i == a && p == q && k != b
      (j,(req ++ carry).eraseDups)
    if prior == demands then break
  return demands

/-- Materialize a complete pass before installing the row query. A
    function-valued analysis can rerun on every incoming edge. -/
def cachedTags (table : List (Nat × HomeTags)) (direct : Nat → HomeTags) (j : Nat) : HomeTags :=
  match table.lookup j with
  | some tags => tags
  | none => direct j

/-- An exact provider result can establish the tag of a stack home.
    Seed the same forward analysis as for register facts. Writes to any
    part of a home kill the tag and joins keep only common offers. -/
def resultStores (args : RegisterTypes) (homes : List (Local × Trail)) : Body → Links
  | .seq st more =>
    let rest := resultStores args homes more
    match st,more with
    | .call x (.function id []) _,.seq (.store (.deref (.copy a) _) (.copy y)) _ =>
      if x == y && homes.contains (a,[]) then
        match args.returns ⟨id,[]⟩ with
        | .observed (.exactValue (.aggregate _ k _)) [] => ((a,[]),.variant k) :: rest
        | _ => rest
      else rest
    | _,_ => rest
  | .skip => []

def resultTags (s : Source) (f : Language.Function) (args : RegisterTypes) (arms : Arms)
    (rows : Table) (homes : List (Local × Trail)) : List (Nat × Links) :=
  if homes.isEmpty then [] else
  transitionFacts s f (rows.map Prod.fst) (invalidated := homeWrites) fun j => do
    let offered := resultStores args homes (blockAt (s.arm j) arms)
    guard (!offered.isEmpty)
    let (_,next) ← s.accesses f j
    return fun _ => next.flatMap fun k => offered.map (s.arm k,·)

/-- A drop with no physical load can still project an enum payload.
    Ask for the tags on exactly the prefixes tested by the function.
    The concrete move checker validates the entire trail independently. -/
def cleanupTags (observed : List (Local × Trail)) (events : Trace) : HomeTags := Id.run do
  let mut tags := []
  for (i,event) in events.reverse do
    if !(event.action matches .move | .deinit) then break
    if !(event.action matches .move) || !observed.any (·.1 == i) then continue
    let some trail := Linear.moveTrail event.path.length event.path | continue
    for (a,p) in observed do
      if i == a && p.isPrefixOf trail then
        if let some (k,_) := trail[p.length]? then tags := (i,p,k) :: tags
  return tags.eraseDups

def initial (s : Source) (f : Language.Function) (count : Nat) (hints : Hints := {})
    (arms : Arms := .otherwise .skip) (storage : Homes := []) (args : RegisterTypes := .empty) : Facts :=
  let fuel := 24 * (max (3 * count) hints.size + 1)
  let observed := Footprints.gather (fun st => match st with
    | .assign _ (.variant_of (.copy i)) => [i]
    | _ => []) f.body
  let tags := fun j => if observed.isEmpty then [] else
    requirements observed (blockAt (s.arm j) arms)
  let homes := if storage.isEmpty then [] else Footprints.gather (fun st => match st with
    | .assign _ (.variant_at p) =>
      (componentPath p).toList.filter fun (i,_) => storage.any (fun h => h.1 == i)
    | _ => []) f.body
  let rows := match hints.table with
    | some proposal => proposal
    | none => infer s f fuel ⟨[(0,List.range f.parameters.length)],[0]⟩
  let results := resultTags s f args arms rows homes
  let homeTags := fun j =>
    ((results.lookup j).getD []).filterMap (fun
      | ((i,path),.variant k) => some (i,path,k)
      | _ => none) ++
    ((hints.selected j).filterMap fun (i,k) =>
      if homes.contains (i,[]) then some (i,[],k) else none) ++
      (if homes.isEmpty then [] else
        let code := blockAt (s.arm j) arms
        homeRequirements homes hints.links code ++
          match code with
          | .seq (.assign _ (.operand (.constant ..))) .skip =>
            ((s.accesses f j).map (cleanupTags homes ·.1)).getD []
          | _ => [])
  let pending := reservePlan s f rows
  let demands := tagRequirements s f arms rows homes homeTags
  ⟨rows,hints,tags,cachedTags demands homeTags,fun j => (pending.lookup j).getD [],[],fun _ => [([],[])],fun _ => []⟩

def needed (raw : Linear.Trace) (later : List Local) : List Local :=
  raw.foldr (fun (i,u) acc =>
    match u.path,u.action with
    | [],.write => acc.erase i
    | _,_ => if acc.contains i then acc else i :: acc) later

/-- Backwards liveness drops unnecessary commitments at joins. Every
    entry and edge is checked again, even if this iteration stops early. -/
def trim (s : Source) (f : Rattle.Language.Function) (hints : Hints)
    (rows : Table) : Table := Id.run do
  -- A pointer register can implement a read of a named payload.
  -- The event then mentions the owner instead of the register used
  -- by the instruction. Keep that register live at the access.
  let machine := if hints.trackOrigins then
      match dispatchBody f.body with
      | .seq (.assign _ _) (.seq (.loop (.seq (.switch _ arms) _)) _) => some arms
      | _ => none
    else none
  let bases := if machine.isSome then [] else hints.links.filterMap fun (_,link) => match link with
    | .address a => some a.root
    | _ => none
  -- Row identifiers can be sparse after loan partitioning. Cache
  -- the projections and translate edges to dense indices once.
  let mut graph := #[]
  for (j,xs) in rows do
    let some (raw,next) := s.accesses f j | return rows
    let targets := next.map fun k => rows.findIdx fun r => r.1 == k
    let pointers := machine.toList.flatMap fun arms =>
      Footprints.gather (fun st => match st with
        | .assign _ (.address_of (.element_of p _)) | .assign _ (.address_of (.further p _))
        | .assign _ (.load p) | .assign _ (.address_of p) | .assign _ (.variant_at p)
        | .store p _ => (pointerPath p).toList.map Prod.fst
        | _ => []) (blockAt (s.arm j) arms)
    graph := graph.push (xs,raw,targets,pointers ++ (hints.pins j).map Prod.fst)
  let mut live : Array (List Local) := Array.replicate graph.size []
  for _ in [:graph.size + 1] do
    let mut stable := true
    for (xs,raw,next,pins) in graph, j in [:graph.size] do
      let later := (next.flatMap fun k => live[k]?.getD []).eraseDups
      let keys := needed raw later ++ bases ++ pins
      let keep := xs.filter keys.contains
      if keep.length != (live[j]?.getD []).length then
        stable := false
        live := live.set! j keep
    if stable then break
  return rows.zipWith (fun row xs => (row.1,xs)) live.toList

def compact (s : Source) (f : Language.Function) (count : Nat) (hints : Hints) : Hints :=
  let rows := (initial s f count hints).rows
  {hints with table := some (trim s f hints rows)}

def registers (homes : Homes) (xs : List Local) :=
  xs.filter fun i => !(homes.any (fun h => h.2.1 == i))

-- Follow syntactically unique definitions to obtain candidate addresses.
-- This search may miss a definition or stop early. The edge check below
-- still verifies each equality on every path including loop back edges.
def forRegister (known : Links) (x : Local) : List (Trail × Link) :=
  known.filterMap fun ((i,path),v) => if x = i then some (path,v) else none

def forOperand (known : Links) : Operand → List (Trail × Link)
  | .copy i => forRegister known i
  | .constant t n => (immediate t n).toList.map fun w => ([],.literal w)

/-- Propose the same protected facts at joins that a checked load
    establishes locally. The typed transition validates the address,
    provider, offset and view on each incoming edge. -/
def publishedLoadLinks (D : Declarations) (args : RegisterTypes) (known : Links)
    (i off : Nat) (ty : Concrete) (holder : Local) (sourcePath : Borrow.Places.Path) : Option (List (Trail × Link)) := do
  let (root,offset) := match known.lookup (i,[]) with
    | some (.address ref) => (ref.root,ref.offset + off)
    | _ => (i,off)
  let (id,path,start) ← match known.lookup (root,[]) with
    | some (.returned id _ path) | some (.projected id path) | some (.stored id path ..) =>
      some (id,path,0)
    | some (.interior id start _) => some (id,[],start)
    | _ => none
  if let .slots _ fields trail := args.returns ⟨id,[]⟩ then
    guard (path = trail ∧ start = 0 ∧ ty = .scalar .non_null)
    let (t,cap) ← fields.lookup offset
    let key := Linear.fieldKey id offset
    guard (args.nested holder key = some (cap,t))
    let source := capturedHome args holder key root i sourcePath (known.lookup (root,[]))
    return [([],.captured holder key source)]
  if let .pointer t cap _ trail := args.returns ⟨id,[]⟩ then
    guard (path = trail ∧ start + offset = 0 ∧ ty = .scalar .non_null)
    guard (args.nested holder id = some (cap,t))
    let source := capturedHome args holder id root i sourcePath (known.lookup (root,[]))
    return [([],.captured holder id source)]
  if let .refined cell _ trail := args.returns ⟨id,[]⟩ then
    guard (path = trail ∧ start = 0 ∧ offset = cell.offset ∧ ty = cell.ty)
    let some (.functions entries) := cell.fact | none
    return [([],.functions entries)]
  let .indirect cell := args.returns ⟨id,[]⟩ | none
  guard (path = cell.path ∧ start + offset = cell.offset ∧ ty = cell.ty)
  let key ← Linear.regionKey args cell
  return [([],.parameter key),(cell.view.length,cell.bound.link (unsigned_word D.target))]

def transferLinks (frame : Frame D) (args : RegisterTypes) (known : Links) :
    Statement → List (Trail × Link)
  | .assign _ (.function_pointer (.function id [])) => [([],.functions [id])]
  | .assign _ (.load p) =>
    match Footprints.select frame p with
    | some part =>
      let r := match known.lookup (part.root,[]) with
        | some (.captured j r) => if (args.nested j r).isNone then r else part.root
        | _ => part.root
      if args.roots.contains r then
        (args.captureAt r part.offset).toList.map fun (j,key) => ([],.captured j key)
      else (publishedLoadLinks D args known part.root part.offset part.ty frame.locals.length part.path).getD []
    | none => []
  | .assign _ (.address_of p) =>
    match Footprints.select frame p with
    | some part => Id.run do
      -- A raw pointer may acquire a different base in a later pass.
      -- Wait for its provenance before fixing the field address.
      if (local_type frame part.root matches some (.scalar .raw_pointer)) &&
          (known.lookup (part.root,[])).isNone then return []
      if let some (.address ref) := known.lookup (part.root,[]) then
        let offset := ref.offset + part.offset
        if let some (.projected id _) := (known.lookup (ref.root,[])).map Link.detached then
          if args.returns ⟨id,[]⟩ matches .slots .. then
            return [([],.address ⟨ref.root,offset,p⟩)]
        if ((args.cellsAt ref.root).any (fun cell => decide (cell = (offset,part.ty))) ||
            Linear.copyAddress args ref.root (known.lookup (ref.root,[]))) &&
            (part.offset != 0 || decide (local_type frame part.root ≠ some (.scalar .non_null))) then
          return [([],.address ⟨ref.root,offset,p⟩)]
      return [([],.address ⟨part.root,part.offset,p⟩)]
    | none => []
  | .assign _ (.operand (.constant .usize n)) =>
    match Results.run frame (.operand (.constant .usize n)) .unit with
    | some (.int k (.pos v)) => [([],.number k v)]
    | _ => []
  | .assign x (.operand (.copy i)) =>
    if (local_type frame x matches some (.scalar .raw_pointer)) &&
        (local_type frame i matches some (.scalar .non_null)) &&
        Linear.copyAddress args i (known.lookup (i,[])) then
      [([],.address (identityAddress i))]
    else forRegister known i
  | .assign _ (.const_value j) =>
    match Results.run frame (.const_value j) .unit with
    | some (.int k (.pos n)) => [([],.number k n)]
    | _ => []
  | .assign _ (.construct _ tag ops) =>
    ops.zipIdx.flatMap fun (op,j) =>
      (forOperand known op).map fun (path,v) => ((tag,j) :: path,v)
  | .assign x (.extract op tag j) =>
    (forOperand known op).filterMap fun (path,v) => do
      let head :: tail := path | none
      guard (head = (tag,j))
      if let .projected id [(1,0)] := v then
        if tail.isEmpty && (args.returns ⟨id,[]⟩ matches .storage _ _ [(1,0)] _) then
          return ([],.returned id x [(1,0)])
      return (tail,v)
  | .call x (.function id []) _ =>
    match args.returns ⟨id,[]⟩ with
    | .observed (.functions ids) [] => [([],.functions ids)]
    | .observed (.exactValue _) path =>
      if path.isEmpty then [([],.returned id x)] else [(path,.projected id path)]
    | .guarded _ cell cap | .alternatives [cell] cap [] true => [([],.protectedResult cell cap)]
    | .alternatives _ _ path true =>
      if path.isEmpty then [([],.returned id x)] else [(path,.projected id path)]
    | .refined _ _ path | .pointer _ _ _ path | .slots _ _ path | .graph _ _ path =>
      if path.isEmpty then [([],.returned id x)] else [(path,.projected id path)]
    | .indexed _ (some _) => [([],.returned id x)]
    | .indexed r none =>
      -- Both fields of a slice can be in the same payload of a
      -- reporting call. Keep only their common parent as a candidate.
      let pre := Linear.regionPrefix r
      if pre.isEmpty then [([],.returned id x)] else [(pre,.projected id pre)]
    | .readable .. | .storage _ _ [] _ => [([],.returned id x)]
    | .indirect cell =>
      if cell.path.isEmpty then [([],.returned id x)] else [(cell.path,.projected id cell.path)]
    | .storage _ _ trail _ => [(trail,.projected id trail)]
    | .views fields =>
      -- The whole value of a product can pass through a sequence
      -- of spills. Keep the base so the next store can recover the
      -- same field publications. A sum may need its root for a tag.
      let base := if ((local_type frame x).bind (variants_of D)).any (·.length == 1) &&
          fields.all (fun (path,_) => !path.isEmpty) then [([],.returned id x)] else []
      base ++ fields.map fun (path,_) => (path,.projected id path)
    | _ => []
  | _ => []

/-- Look through local copies and rebuilt aggregates to propose the
    original field measured by a comparison. The dispatcher checks the
    equality at the branch and the transfer on every predecessor. -/
def measurement : List (Local × Statement) → Local → Trail → Local × Trail
  | [],i,path => (i,path)
  | (x,st) :: more,i,path =>
    if x != i then measurement more i path else
    match st,path with
    | .assign _ (.operand (.copy a)),_ => measurement more a path
    | .assign _ (.extract (.copy a) k j),_ => measurement more a ((k,j) :: path)
    | .assign _ (.construct _ tag ops),(k,j) :: tail =>
      match ops[j]? with
      | some (.copy a) => if tag == k then measurement more a tail else (i,path)
      | _ => (i,path)
    | _,_ => (i,path)

/-- A guard can establish a fact on either edge, even if the other
    arm aborts. Use the same arithmetic refinement as the proof search
    at the actual comparison. The proposals are checked on every edge. -/
def guardedTarget : Body → Option (Local × Option Nat × Option Nat)
  | .seq (.cond (.copy x) yes no) .skip => some (x,branchTarget yes,branchTarget no)
  | .seq _ rest => guardedTarget rest
  | .skip => none

def guardOffers (frame : Frame D) (known : Links) (code : Body) (scalars : List Local)
    (spills : Footprints.Slots := []) :
    Option (Links → List (Nat × (Local × Trail) × Link)) := do
  let (flag,yes,no) ← guardedTarget code
  guard (yes != no)
  let defs := Footprints.gather definitions code
  let .assign _ (.binary op ty a b) ← defs.lookup flag | none
  let some (.scalar (.int k)) := concrete (context_for frame) ty | none
  guard (compareOp op && !is_signed k)
  let fixed := defs.flatMap fun (i,st) =>
    match st with
    | .assign _ (.operand (.constant ..)) =>
      (transferLinks frame .empty [] st).map fun (path,v) => ((i,path),v)
    | _ => []
  let q := {start 0 with links := fun i p => (fixed ++ known).lookup (i,p)}
  if let some ⟨(i,n,op),_⟩ := Ranges.measure frame q op a b k then
    let key := if scalars.contains i then (i,[]) else measurement defs.reverse i []
    let key := match defs.lookup key.1 with
      | some (.assign _ (.load (.deref (.copy a) _))) =>
        match spills.lookup a with
        | some (arg,_) => (arg,key.2)
        | _ => key
      | _ => key
    guard (scalars.contains i || !key.2.isEmpty)
    return fun prior => Id.run do
      let lo := match prior.lookup key with
        | some (.lower u m) => if u == k then m else 0
        | _ => 0
      return [(true,yes),(false,no)].filterMap fun (bit,dst) => do
        let j ← dst
        let cut := Ranges.fromGuard op n lo bit
        if let .exact v := cut then
          -- Slice access uses a minimum, even at a fixed length.
          if op != .eq && op != .ne then return (j,key,.number k v)
        guard (cut.minimum > lo)
        return (j,key,.lower k cut.minimum)
  let j ← yes
  let (.lt,.copy i,.copy other) := (op,a,b) | none
  let (root,path) := measurement defs.reverse other []
  guard (!path.isEmpty && root != i)
  return fun _ => [(j,(root,path),.lower k 1),(j,(i,[]),.distance root path k (.atLeast 1))]

def numericRows (frame : Frame D) (s : Source) (f : Language.Function) (keys : List Nat)
    (arms : Arms) (known : Links) (scalars : List Local) :=
  let spills := Footprints.spilled (List.range f.parameters.length) f.body
  transitionFacts s f keys fun j => guardOffers frame known (blockAt (s.arm j) arms) scalars spills

def divisors (f : Language.Function) : List Local :=
  Footprints.gather (fun st => match st with
    | .assign _ (.binary (.div .strict) _ _ (.copy i))
    | .assign _ (.binary (.rem .strict) _ _ (.copy i)) => [i]
    | _ => []) f.body

/-- Alternatives of facts implied by the truth of an integer comparison
    or a Boolean combination of comparisons. An unknown condition offers
    no restriction. Search limits only discard information. -/
def exclusions (frame : Frame D) (defs : List (Local × Statement)) :
    Nat → Local → Bool → (unsigned : Bool) → List (List (Local × Value))
  | 0,_,_,_ => [[]]
  | fuel+1,x,bit,unsigned => Id.run do
    let some (.assign _ rv) := defs.lookup x | return [[]]
    match rv with
    | .unary .not .bool (.copy i) => return exclusions frame defs fuel i (!bit) unsigned
    | .binary op .bool (.copy i) (.constant .bool n)
    | .binary op .bool (.constant .bool n) (.copy i) =>
      if (op == .bit_and && n == 1) || (op == .bit_or && n == 0) then
        return exclusions frame defs fuel i bit unsigned
      return [[]]
    | .binary op .bool (.copy i) (.copy j) =>
      unless op == .bit_and || op == .bit_or do return [[]]
      let left := exclusions frame defs fuel i bit unsigned
      let right := exclusions frame defs fuel j bit unsigned
      let cases := if (op == .bit_and) == bit then
          left.flatMap fun a => right.map (a ++ ·)
        else left ++ right
      return if cases.length ≤ 8 then cases else [[]]
    | .binary op ty a b =>
      unless (op == .eq && !bit) || (op == .ne && bit) do return [[]]
      let some (.scalar (.int k)) := concrete (context_for frame) ty | return [[]]
      unless is_signed k != unsigned do return [[]]
      let some ⟨(i,z),_⟩ := Ranges.equalityTest frame (start 0) a b k | return [[]]
      return [[(i,.int k z)]]
    | _ => return [[]]

def excludeValue (links : Links) (item : Local × Value) : Links :=
  let (i,v) := item
  let prior := match links.lookup (i,[]) with
    | some (.excludes vs) => vs
    | _ => []
  if ScalarValues.includes prior [v] then links else
    ((i,[]),.excludes (v :: prior)) :: links.filter fun (key,_) => key != (i,[])

/-- Propagate each alternative until the observed register changes.
    The dispatcher checks the proposed alternatives against the actual
    arithmetic and Boolean computations on every incoming edge. -/
def withExclusions (frame : Frame D) (s : Source) (f : Language.Function) (arms : Arms)
    (facts : Facts) : Facts := Id.run do
  let tests := facts.keys.filterMap fun j => do
    let code := blockAt (s.arm j) arms
    let (flag,yes,no) ← guardedTarget code
    guard (yes != no)
    let defs := Footprints.gather definitions code
    let paths := [(true,yes),(false,no)].filterMap fun (bit,target) => do
      let target ← target
      let groups := exclusions frame defs (min 8 defs.length) flag bit false
      guard (!groups.any List.isEmpty)
      return (target,groups)
    guard (!paths.isEmpty)
    return (j,paths)
  if tests.isEmpty then return facts
  let some rows := casePaths s f facts.keys (fun j k carry =>
      match (tests.lookup j).bind (·.lookup k) with
      | some cases => cases.map (fun xs => xs.foldl excludeValue carry)
      | none => [carry]) | return facts
  return {facts with
    hints := {facts.hints with trackBounds := true}
    choices := fun j =>
      let paths := rows.filterMap fun (k,vs) => if j == k then some vs else none
      (facts.choices j).flatMap fun (extra,saved) =>
        paths.map fun vs => (vs ++ extra,saved)}

/-- A comparison on exposed address bits can constrain the pointer
    copied into the intrinsic. Keep only facts common to every Boolean
    alternative. This only proposes facts for the immediate successor.
    Classification of the actual instructions and all incoming edges
    must independently establish each nonzero pointer. -/
def withAddressChecks (frame : Frame D) (s : Source) (f : Language.Function)
    (arms : Arms) (facts : Facts) : Facts := Id.run do
  let used := Footprints.gather (fun st => match st with
    | .assign _ (.address_of (.deref (.copy i) _)) => [i]
    | _ => []) f.body
  if used.isEmpty then return facts
  let raw := used.eraseDups.filter fun i =>
    (local_type frame i matches some (.scalar .raw_pointer)) &&
      (facts.hints.links.lookup (i,[])).isNone
  if raw.isEmpty then return facts
  let guards := facts.keys.flatMap fun j => Id.run do
    let code := blockAt (s.arm j) arms
    let some (flag,yes,no) := guardedTarget code | return []
    if yes == no then return []
    let defs := Footprints.gather definitions code
    let sites := defs.filterMap fun (bits,st) => do
      let .assign _ (.intrinsic .addr [.copy x]) := st | none
      let i := match defs.lookup x with
        | some (.assign _ (.operand (.copy i))) => i
        | _ => x
      guard (raw.contains i)
      return (bits,i)
    if sites.isEmpty then return []
    return [(true,yes),(false,no)].flatMap fun (bit,target) =>
      let groups := exclusions frame defs (min 8 defs.length) flag bit true
      sites.filterMap fun (bits,i) => do
        let dest ← target
        guard (groups.all fun g => g.contains (bits,.int (unsigned_word D.target) (.pos 0)))
        return (dest,i)
  if guards.isEmpty then return facts
  let atRow := fun k => guards.eraseDups.filterMap fun (j,i) =>
    if j == k then some ((i,[]),Link.nonzero) else none
  return {facts with hints := {facts.hints with
    trackBounds := true
    localLinks := fun k => facts.hints.localLinks k ++ atRow k}}

def withDivisors (frame : Frame D) (s : Source) (f : Language.Function) (arms : Arms)
    (facts : Facts) : Facts := Id.run do
  let regs := divisors f
  if regs.isEmpty then return facts
  let facts := if facts.hints.trackBounds then facts else Id.run do
    let rows := numericRows frame s f facts.keys arms facts.hints.links regs
    if rows.isEmpty then return facts
    return {facts with hints := {facts.hints with
      trackBounds := true
      localLinks := fun j => (rows.lookup j).getD [] ++ facts.hints.localLinks j}}
  return withExclusions frame s f arms facts

def solveLinks (frame : Frame D) (args : RegisterTypes) (defs : List (Local × Statement)) :
    Nat → Links → Links
  | 0,known => known
  | fuel+1,known =>
    let fresh := defs.foldl (fun table (i,st) =>
      if table.length > 128 || table.any (fun a => a.1.1 == i) then table else
      let next := (transferLinks frame args table st).filter fun (_,link) => link.preserves i
      (next.map fun (path,v) => ((i,path),v)) ++ table) known
    if fresh.length = known.length then known else solveLinks frame args defs fuel fresh

/-- A temporary can have several definitions even though the product
    that captures it has just one. Use the last assignment as a proposal
    at construction time. As for all proposals, every incoming edge
    must establish the value, including at joins and back edges. -/
def capturedNumbers (frame : Frame D) (args : RegisterTypes)
    (defs : List (Local × Statement)) (known : Links) : Links :=
  (defs.foldl (fun (state : Links × Links) (x,st) =>
    let (recent,out) := state
    let rest := recent.filter fun ((i,_),_) => i != x
    match st with
    | .assign _ (.const_value _) =>
      (((transferLinks frame args [] st).map fun (path,v) => ((x,path),v)) ++ rest,out)
    | .assign _ (.construct ..) =>
      if recent.isEmpty || !known.any (fun a => a.1.1 == x) then (rest,out) else
      let numbers := (transferLinks frame args recent st).filterMap fun (path,v) =>
        if (out.lookup (x,path)).isSome then none else some ((x,path),v)
      (rest,numbers ++ out)
    | _ => (rest,out)) ([],known)).2

/-- A whole-value copy can replace an earlier construction before the
    end of the block. Suggest the components of the last copy when
    available. Every edge carrying the local must validate them. -/
def copiedProducts (defs : List (Local × Statement)) (known : Links) : Links :=
  let products := defs.filterMap fun (x,st) => match st with
    | .assign _ (.construct ..) => some x
    | _ => none
  if products.isEmpty then known else
    (defs.reverse.foldl (fun (state : List Local × Links) (x,st) =>
      let (tried,out) := state
      if !products.contains x || tried.contains x then state else
      let more := match st with
        | .assign _ (.operand (.copy i)) =>
          (forRegister known i).filterMap fun (path,link) => do
            guard (!path.isEmpty && link.preserves x && (out.lookup (x,path)).isNone)
            return ((x,path),link)
        | _ => []
      (x :: tried,more ++ out)) ([],known)).2

/-- Suggest the components preserved by an immediate reload. The
    segment proof checks adjacency, the frame allocation and the exact
    byte projection before any outgoing edge can rely on these links. -/
def reloadLinks (frame : Frame D) (args : RegisterTypes) (body : Body) (defs : List (Local × Statement))
    (known : Links) : Links :=
  let ops := Footprints.gather (fun op => [op]) body
  let following := ((ops.drop 2).map some).concat none
  (ops.zip (ops.tail.zip following)).flatMap fun triple => Id.run do
    let (.store w (.copy y),next,last) := triple | return []
    let some (x,p,via) := (match next,last with
      | .assign x (.load p),_ => some (x,p,none)
      | .assign j (.address_of p),some (.assign x (.load (.deref (.copy i) _))) =>
        if i == j then some (x,p,some j) else none
      | _,_ => none) | return []
    if defs.countP (fun d => d.1 == x) != 1 then return []
    let parts := forRegister known y
    if parts.isEmpty then return []
    let some base := Products.select frame w | return []
    let a := base.root
    let some part := Products.relative base p | return []
    return parts.filterMap fun (path,ref) => do
      guard (part.trail.isPrefixOf path && ref.preserves x)
      let key := (x,path.drop part.trail.length)
      guard ((known.lookup key).isNone && ref.outside a)
      let pre := if via.isSome then [.behind] else part.path
      return (key,if key.2.isEmpty then ref.detached.inSlot args a (base.offset + part.delta) (via.getD a) pre else ref)

/-- Propose field identities for arguments stored in the prologue.
    These are checked on the input, on the read, and at every intervening
    edge. A new write to the same home invalidates the proposal. -/
def spilledLinks (F : Frame D) (body : Body) (defs : List (Local × Statement)) (seed : Links) : Links :=
  if seed.isEmpty then [] else
  let slots := Footprints.spilled (seed.map (·.1.1)) body
  if slots.isEmpty then [] else
  let edges := Footprints.gather Footprints.addressCopies body
  let slots := Footprints.spread edges edges.length slots
  defs.flatMap fun (x,st) => Id.run do
    let .assign _ (.load p) := st | return []
    -- A variant projection is a candidate even when its tag is not
    -- yet known. The row proof checks that the selected field is active.
    let some part := Footprints.select F p | return []
    let some (_,trail) := componentPath p | return []
    let some (i,_) := slots.lookup part.root | return []
    return (forRegister seed i).filterMap fun (path,ref) => do
      guard (trail.isPrefixOf path && ref.stable)
      return ((x,path.drop trail.length),ref)

/-- A cursor register is often reused for several array positions.
    Follow each local extraction and constant index, then propose the
    original allocation at the field address that survives the edge.
    The transfer proof checks that address and offset on every path. -/
def cursorOrigins (frame : Frame D) (defs : List (Local × Statement))
    (known : Links) (cursors : List Local) : Links := Id.run do
  let mut data : List (Local × Alias) := []
  let mut active : List (Local × Alias) := []
  let mut fields : Links := []
  for (x,st) in defs do
    data := data.filter (·.1 != x)
    active := active.filter (·.1 != x)
    match st with
    | .assign _ (.extract (.copy i) tag j) =>
      if let some (.address ref) := known.lookup (i,[(tag,j)]) then
        data := (x,ref) :: data
    | .assign _ (.address_of p@(.further (.deref (.copy a) ty) (.copy idx))) =>
      let some ref := data.lookup a | continue
      let some (.number kind k) := known.lookup (idx,[]) | continue
      let some elem := concrete (context_for frame) ty | continue
      if kind == unsigned_word D.target then
        let offset := ref.offset + k * (layout_for D elem).size
        active := (x,⟨ref.root,offset,p⟩) :: active
    | .assign _ (.address_of p) =>
      let some slot := Footprints.select frame p | continue
      let some ref := active.lookup slot.root | continue
      let some (.address prior) := known.lookup (x,[]) | continue
      unless prior.root == slot.root do continue
      let found := if p matches .deref .. then ref else ⟨ref.root,ref.offset + slot.offset,ref.project p⟩
      unless cursors.contains found.root || found.root == x do
        fields := ((x,[]),.address found) :: fields
    | _ => pure ()
  return fields ++ (known.filter fun (_,link) => match link with
    | .address a => !cursors.contains a.root
    | _ => true)

/-- Trace a proposed owner observation back through unique copies to a
    field load. The segment proof checks the corresponding pending read
    and every incoming edge must preserve the base and the owner. -/
def inspectionAt (frame : Frame D) (args : RegisterTypes) (defs : List (Local × Statement))
    (known : Links) (y : Local) : Nat → Local → Option Link
  | 0,_ => none
  | fuel+1,x => do
      match ← defs.lookup x with
      | .assign _ (.operand (.copy i)) => inspectionAt frame args defs known y fuel i
      | .assign _ (.load place) =>
        let part ← Footprints.select frame place
        -- A protected pointer reloaded from a stack home may still
        -- have the original argument pending. The load proof checks it.
        let link := known.lookup (part.root,[])
        let root := match link with
          | some (.captured owner _) => owner
          | _ => part.root
        let (base,owner,path) ← match link with
          | some (.stored _ _ home (owner,pre)) => do
            let .behind :: tail := part.path | none
            guard (home == owner)
            stackInspection args y home (pre ++ tail)
          | some (.graph _ _ (some (a,r,payload))) => do
            let .behind :: tail := part.path | none
            guard (a == r)
            if payload.contains .behind then
              nestedName args y r (payload ++ tail) (known.lookup (r,[]))
            else stackInspection args y a (payload ++ tail)
          | _ =>
            nestedName args y root part.path link (known.lookup (y,[]) matches some (.captured ..))
        return .inspected base owner path
      | _ => none

def linksFor (frame : Frame D) (args : RegisterTypes) (f : Language.Function)
    (seed : Links := []) : Links :=
  let defs := Footprints.gather definitions f.body
  let candidates := defs.filterMap fun (x,st) => match st with
    | .assign _ (.function_pointer (.function id [])) => some (x,id)
    | _ => none
  let functions := (candidates.map Prod.fst).eraseDups.filterMap fun x => do
    guard (x ≥ f.parameters.length && (seed.lookup (x,[])).isNone)
    let ids := candidates.filterMap fun (y,id) => if x == y then some id else none
    guard (ids.length > 1 && ids.length == defs.countP (fun t => t.1 == x))
    return ((x,[]),Link.functions ids.eraseDups)
  let unique := defs.filter fun (i,_) => i ≥ f.parameters.length && defs.countP (fun t => t.1 == i) == 1
  let spilled := spilledLinks frame f.body unique seed
  let guarded := defs.any fun (_,st) => match st with
    | .call _ (.function id []) _ => (args.returns ⟨id,[]⟩ matches .requiresTag .. | .guarded ..)
    | _ => false
  let tags := if !guarded then [] else unique.filterMap fun (x,st) => do
    let .assign _ (.construct _ k _) := st | none
    return ((x,[]),Link.variant (to_bits .u32 (.pos k)))
  let known := solveLinks frame args unique 5 (spilled ++ functions ++ tags ++ seed)
  let reloads := if known.isEmpty then [] else reloadLinks frame args f.body unique known
  let known := if reloads.isEmpty then known else solveLinks frame args unique 5 (reloads ++ known)
  -- First resolve addresses and protected pointers. Only propose
  -- nonzero facts when no stronger origin was found.
  let pointers := defs.filterMap fun (x,st) => do
    let .assign _ (.operand (.copy i)) := st | none
    guard (x ≥ f.parameters.length && (local_type frame x matches some (.scalar .raw_pointer)) &&
      (local_type frame i matches some (.scalar .non_null)) &&
      (known.lookup (x,[])).isNone && (known.lookup (i,[])).isNone)
    let link := if (args.contents i 0).isSome then
        inspectionAt frame args unique known i unique.length i <|>
          (registerInspection args i).map fun (a,r,p) => .inspected a r p
      else none
    return ((x,[]),link.getD .nonzero)
  if known.isEmpty && pointers.isEmpty then [] else
    -- Dereferencing an indexed temporary goes back to the underlying
    -- array. Its scratch register cannot be the base at the next edge.
    let cursors := defs.filterMap fun (x,st) => match st with
      | .assign _ (.address_of (.element_of ..)) | .assign _ (.address_of (.further ..)) => some x
      | _ => none
    -- A nonzero field can circulate through several definitions of a
    -- product on a loop. Propose it from the initial constructor.
    -- Each incoming edge must independently justify the same field.
    let known := if !pointers.isEmpty then
        known ++ (solveLinks frame args defs 5 (pointers ++ known)).filter fun (key,v) =>
          v.nonNull && (known.lookup key).isNone && key.1 >= f.parameters.length
      else known
    let all := capturedNumbers frame args defs known
    if cursors.isEmpty then all else cursorOrigins frame defs (copiedProducts defs all) cursors

/-- Preserving non-nullness across a join can be too strong if the
    incoming value is reassigned on another path. Try the ordinary
    origin facts alone before requesting any additional contracts. -/
def proposals (links : Links) : List Links :=
  if links.isEmpty then [] else
  let origins := links.filter fun a => !a.2.nonNull
  if origins.isEmpty || origins.length == links.length then [links] else [links,origins]

/-- Different paths can assign different addresses to the same
    register even without a call. Try path-specific facts in that
    case as well as for links supplied by providers. -/
def originPlans (args : RegisterTypes) (f : Language.Function) (links : Links) : List (Links × Bool) :=
  let plain := (proposals links).map (·,false)
  let shared := links.any fun (_,v) => v matches .returned .. | .projected .. | .captured .. | .protectedResult ..
  let defs := Footprints.gather definitions f.body
  if !args.readGraph.isEmpty then [(links,true)] ++ plain
  else if shared || defs.any (fun (x,st) => match st with
      | .assign _ (.variant_at (.deref (.copy i) _)) => (links.lookup (i,[]) matches some (.address _))
      | .assign _ (.address_of _) => defs.countP (fun d => d.1 == x) > 1
      | .call _ (.function id []) _ => (args.returns ⟨id,[]⟩ matches .readable .. | .refined .. | .views _ | .pointer ..)
      | _ => false)
  then plain ++ [(links,true)] else plain

/-- A row can require information about components of initialized
    storage. Each incoming edge has to provide every requested field. -/
def atStorage (entry : State) (fields : Links) : State :=
  if fields.isEmpty then entry else
    {entry with memory := .ofEntries fun a =>
      match forRegister fields a with
      | [] => entry.memory.entry a
      | xs => .saved xs}

/-- Recover the candidate suffixes from a saved value. The load must
    subsequently prove the byte projection and the exact field path. -/
def loadedLinks (F : Frame D) (args : RegisterTypes) (hs : Homes) (plan : State) (known : Links)
    (place : Place) : List (Trail × Link) := Id.run do
  if !args.variants.isEmpty then
    -- The selector is proved at the read. Here the active slots are
    -- candidates, as the transfer pass has no path condition.
    let q := {plan with links := fun x p => known.lookup (x,p), filled := fun _ => true}
    if let some reader := Linear.fromPayload F args hs q place then
      if let some v := (reader.after F.locals.length []).links F.locals.length [] then
        return [([],v)]
  if !args.readGraph.isEmpty ||
      args.roots.any (fun r => (args.views r).any fun v => !v.fields.isEmpty) then
    let q := {plan with links := fun i p => known.lookup (i,p)}
    if let some reader := Linear.graphRead F args hs q place <|> Linear.fieldRead F args hs q place then
      if let some link := (reader.after F.locals.length []).links F.locals.length [] then
        return [([],link)]
  if hs.isEmpty then return []
  if let .deref (.copy a) .non_null := place then
    if let .root i := plan.sources a then
      if args.roots.contains i then return [([],.address (identityAddress i))]
  let some part := Products.select F place | do
    -- Sums are not single-variant products. Propose their saved
    -- suffixes now and check the active tags at the actual read.
    let some (i,trail) := componentPath place | return []
    let (root,trail) ← match known.lookup (i,[]) with
      | some (.address ref) => do
        let some (_,pre) := componentPath ref.place | return []
        pure (ref.root,pre ++ trail)
      | _ => pure (i,trail)
    return (plan.memory.entry root).fields.filterMap fun (p,v) =>
      if trail.isPrefixOf p then some (p.drop trail.length,v) else none
  let (root,trail,off,name,path) ← match known.lookup (part.root,[]) with
    | some (.address ref) => do
      let trail ← match Linear.homePart F hs ref part with
        | some ⟨_,slot⟩ => pure slot.trail
        | none => do
          let some (_,pre) := componentPath ref.place | return []
          pure (pre ++ part.trail)
      pure (ref.root,trail,ref.offset + part.offset,part.root,.behind :: part.path)
    | _ => pure (part.root,part.trail,part.offset,plan.owner part.root,part.path)
  let q := {plan with links := fun x p => known.lookup (x,p)}
  -- Guess the logical path beneath an indexed temporary from its
  -- selector. Replay obtains this name from the pending address and
  -- proves the index and physical displacement independently.
  let indexed : Option (Local × Rust.Borrow.Places.Path) := do
    let ref ← q.alias name
    let .field_of (.deref (.copy b) t) 0 k := ref.place | none
    let .array_of _ count ← concrete (context_for F) t | none
    let base ← q.alias b
    guard (k < count && b != name && base.root == root)
    return (b,.behind :: .left :: Rust.Borrow.Places.field k ++ part.path)
  let (name,path) := indexed.getD (name,path)
  let fields := (plan.memory.entry root).fields
  let refs := q.fromSlot args root off name path (fields.atPart trail)
  return fields.filterMap fun (p,_) => do
    guard (trail.isPrefixOf p)
    let suffix := p.drop trail.length
    return (suffix,← refs suffix)

/-- Include direct writes to stack homes in the same ordered transfer
    as assignments. Indirect writes can invalidate a proposal and are
    always checked by the independent storage judgment. -/
def originSteps : Statement → List (Local × Statement)
  | st@(.store place _) =>
    match componentPath place with
    | some (a,_) => [(a,st)]
    | none => []
  | st => definitions st

/-- Keep a region identity across a reconstructed header instead of
    enumerating a distinct byte offset on every loop iteration. These
    are edge proposals only. The segment checks the exact source,
    count, byte displacement and shortened length before exporting it. -/
def rebuiltRegion (args : RegisterTypes) (known : Links) (fields : List (Trail × Link)) :
    Option Local :=
  args.regions.findSome? fun (a,r) => do
    let data ← fields.lookup r.data
    match data with
    | .returned id _ [] | .projected id [] =>
      let .indexed view (some _) := args.returns ⟨id,[]⟩ | none
      guard (view == r)
    | .same i path | .advanced i path _ =>
      let .parameter key _ ← known.lookup (i,[]) | none
      guard (key == a && path == r.data)
    | _ => none
    return a

/-- Preserve only the base of a region calculation in the search.
    A link that depends on a source register is invalidated by a write
    to that register in exactly the same way as the other links. -/
def regionCalculation (args : RegisterTypes) (known : Links) (rv : Rvalue) : Option Link := do
  guard (!args.regions.isEmpty)
  match rv with
  | .extract (.copy i) k j =>
    let .parameter a _ ← known.lookup (i,[]) | none
    let r ← args.regions.lookup a
    guard (r.data == [(k,j)])
    return .same i r.data
  | .intrinsic .offset [.copy p,.copy delta] =>
    let .same i path ← known.lookup (p,[]) | none
    let .number _ n ← known.lookup (delta,[]) | none
    return .advanced i path n
  | _ => none

/-- Follow arithmetic only along reaching definitions. The checker
    proves each numerical result and validates the offset separately
    before it can transfer these facts to a later block. -/
def computedLinks (F : Frame D) (q : State) (rv : Rvalue) : List (Trail × Link) := Id.run do
  match rv with
  | .intrinsic .offset [.copy a,.copy d] =>
    let some (.number k off) := q.links d [] | return []
    unless k == signed_word D.target do return []
    if let some ref := q.alias a then
      return [([],.address {ref with offset := ref.offset + off})]
    let some link@(.interior ..) := q.shiftLinks a off [] | return []
    return [([],link)]
  | .binary .. | .unary .. | .size_of .. | .align_of .. | .truncating_cast .. | .cast .. =>
    let some (.ret (.int k (.pos m))) := evaluate (context_for F) (Results.fixed q) rv | return []
    return [([],.number k m)]
  | _ => return []

/-- Reconstruct an address on its allocation, including temporary
    cursors shared between several array access sites. A following
    dereference of a computed pointer can reuse the pending address.
    Transfer still checks the actual displacement and index at the
    instruction, and each edge must establish the proposed alias. -/
def addressLinks (F : Frame D) (hs : Homes) (known : Links) (p : Place) :
    List (Trail × Link) := Id.run do
  let fixed := fun i => do
    let .number k n ← known.lookup (i,[]) | none
    guard (k == unsigned_word D.target)
    return n
  if let .further (.deref (.copy a) t) (.copy idx) := p then
    let some n := fixed idx | return []
    let some (.address ref) := known.lookup (a,[]) | return []
    let some c := concrete (context_for F) t | return []
    return [([],.address ⟨ref.root,ref.offset + n * (layout_for D c).size,p⟩)]
  let indexed := p matches .element_of ..
  let some place := (match p with
    | .element_of base (.copy idx) => (fixed idx).map (Place.field_of base 0)
    | _ => some p) | return []
  let some part := Footprints.select F place | return []
  if let some (.graph key ..) := known.lookup (part.root,[]) then
    if place matches .deref .. then return [([],.graph key none)]
  if let some (.address ref) := known.lookup (part.root,[]) then
    if known.lookup (ref.root,[]) matches some (.captured ..) | some (.graph ..) then
      return [([],.address ⟨ref.root,ref.offset + part.offset,place⟩)]
    if hs.any (fun h => h.1 == ref.root) then
      if place matches .deref .. then
        if (local_type F part.root matches some (.scalar .non_null)) &&
            (ref.offset != 0 || (ref.place matches .further .. | .field_of ..)) then
          return [([],.address ref)]
      return [([],.address ⟨ref.root,ref.offset + part.offset,ref.project place⟩)]
  if indexed && hs.any (fun h => h.1 == part.root) then
    return [([],.address ⟨part.root,part.offset,place⟩)]
  return []

/-- Propagate the saved component facts along with the register facts.
    Reloads in the same arm see the last preceding store. -/
def advanceLinks (F : Frame D) (args : RegisterTypes) (hs : Homes) (plan : State)
    (prior : Links × Links) (defs : List (Local × Statement)) : Links × Links :=
  defs.foldl (fun (known,saved) (x,st) =>
    match st with
    | .store place op => Id.run do
      -- A state-machine field can hold a different allocation on
      -- each incoming edge. Keep the exact publications installed by
      -- this store, never those from the previous value of this slot.
      if !args.variants.isEmpty then
        let q := {plan with links := fun i p => known.lookup (i,p)}
        if let some v := Linear.changing F args q place (fun _ x => x.view true) then
          let key := v.field.key
          let rest := saved.filter fun ((a,_),_) => a != key
          let .copy y := op | return (known,rest)
          let fields := (forRegister known y).filterMap fun (trail,ref) => do
            let .projected id path := ref.detached | none
            guard (args.returns ⟨id,[]⟩ matches .storage ..)
            return ((key,trail),.projected id path)
          return (known,fields ++ rest)
      -- Writing through a derived address invalidates the old component
      -- values of its home, including literals on a loop back edge.
      if let some (.address ref) := known.lookup (x,[]) then
        return (known,saved.filter fun ((a,_),_) => a != ref.root)
      let some (_,_,c) := hs.find? (fun h => h.1 == x) | return (known,saved)
      let rest := saved.filter fun ((a,_),_) => a != x
      unless place matches .deref .. do return (known,rest)
      let .copy y := op | return (known,rest)
      let seed := {plan with links := fun i p => known.lookup (i,p)}
      -- A sparse map can retain only components of a publication.
      -- Recover the same candidates as a typed store of the full value.
      -- A coincidentally live link below an unrelated product is not a view.
      let trails := if (known.lookup (y,[])).isSome then Linear.publishedFields args seed y
        else (forRegister known y).filterMap fun (path,v) => do
          let .projected id atResult := v.detached | none
          guard (path.isSuffixOf atResult &&
            (Linear.publicationPaths (args.returns ⟨id,[]⟩)).contains atResult)
          return path
      let fields := Linear.savedLinks D hs seed y c trails
      return (known,(fields.map fun (p,v) => ((x,p),v)) ++ rest)
    | _ =>
      let loaded := match st with
        | .assign _ (.load p) => loadedLinks F args hs (atStorage plan saved) known p
        | .assign _ (.operand (.copy i)) => Id.run do
          if !args.variants.isEmpty && (local_type F x matches some (.scalar .raw_pointer)) &&
              (local_type F i matches some (.scalar .non_null)) then
            if let some (.assign _ (.load p)) := defs.lookup i then
              if let some part := Footprints.select F p then
                let q := {(atStorage plan saved) with
                  links := fun a t => known.lookup (a,t)
                  filled := fun _ => true
                  pending := [(i,part.root,part.path)]}
                if let some src := q.ownerInspection args i then
                  if let some link := q.inspectedLinks i (some src) [] then return [([],link)]
          if let some (.graph key selected _) := known.lookup (i,[]) then
            if (local_type F x matches some (.scalar .raw_pointer)) &&
                (local_type F i matches some (.scalar .non_null)) then
              if let some (.inspected a r path) := inspectionAt F args defs known i defs.length i then
                return [([],.graph key selected (some (a,r,path)))]
          -- Copies of an input owner, including by-value moves, can
          -- keep using its original footprint through an unchanged base.
          if plan.original i && args.roots.contains i && Footprints.owned args i &&
              (known.lookup (i,[])).isNone && (local_type F x matches some (.scalar .non_null)) then
            return [([],.address (identityAddress i))]
          -- Reaching definitions can identify a stored base even
          -- when it came from multiple initialization paths.
          unless (local_type F x matches some (.scalar .raw_pointer)) &&
              (local_type F i matches some (.scalar .non_null)) &&
              (known.lookup (i,[])).isNone && !Linear.copyAddress args i none do return []
          if (args.contents i 0).isNone then return [([],.nonzero)]
          if hs.isEmpty then return []
          let some (.inspected a r path) := inspectionAt F args defs known i defs.length i | return []
          unless a == r && hs.any (·.1 == a) do return []
          return [([],.inspected a r path)]
        | .assign _ (.address_of p) => addressLinks F hs known p
        | .assign _ (.construct _ k _) =>
          -- A nested constructor selects the fields that can be saved
          -- with the enclosing value and read again after a jump.
          let fields := transferLinks F args known st
          match rebuiltRegion args known fields with
          | some a => [([],.parameter a)]
          | none => ([],.variant (to_bits .u32 (.pos k))) :: fields
        | .assign _ rv =>
          match regionCalculation args known rv with
          | some link => [([],link)]
          | none => computedLinks F {plan with links := fun i p => known.lookup (i,p)} rv
        | _ => []
      let made := (if loaded.isEmpty then transferLinks F args known st else loaded).map fun (p,v) => ((x,p),v)
      let out := (made ++ known.filter (fun ((i,_),_) => i != x)).filterMap fun ((i,p),v) => do
        return ((i,p),← v.afterWrite x i p)
      (out,saved)) prior

/-- Resolve suggested payload demands through register aliases.
    This describes the home only. The location and actual tag must
    still be proved on every incoming transfer. -/
def originalPlace (links : Links) : Place → Place
  | .deref (.copy i) t =>
    match links.lookup (i,[]) with
    | some (.address ref) =>
      -- A payload at offset zero can have the same address as its
      -- owner. Keep its logical trail when looking up enclosing tags.
      match ref.place with
      | .field_of .. => Linear.onHome ref.root ref.place
      | _ => .deref (.copy ref.root) t
    | _ => .deref (.copy i) t
  | .field_of p k j => .field_of (originalPlace links p) k j
  | p => p

/-- Keep the order of accesses inside a nested branch. Only a tag
    read on the row's straight-line path can discharge a later demand
    on all paths through the row. -/
def tagSteps : Body → List (Statement × Bool)
  | .skip => []
  | .seq op tail =>
    let direct := op matches .assign _ (.variant_at _)
    Footprints.statement (fun st => [(st,direct)]) op ++ tagSteps tail

/-- Resolve each alias when the access occurs. A reload or copy in
    this arm can change the home even when the register does not
    survive the next edge. Each predecessor still has to establish the
    proposed tag, including the observations on enclosing variants. -/
def aliasDemands (F : Frame D) (args : RegisterTypes) (s : Source) (f : Language.Function)
    (arms : Arms) (hs : Homes) (plan : State) (facts : Facts)
    (choices : Nat → List (Links × Links)) : List (Nat × HomeTags) := Id.run do
  if hs.isEmpty || (Footprints.gather (fun st => match st with
      | .assign _ (.variant_at _) => [()]
      | _ => []) f.body).isEmpty then return []
  let mut observed := []
  let mut sites : List (Nat × List (Place × List (Local × Trail))) := []
  let mut resolved : List (Nat × List (Local × Trail)) := []
  for (j,_) in facts.rows do
    let stmts := tagSteps (blockAt (s.arm j) arms)
    let mut reads := []
    let mut stops := []
    for prior in choices j do
      let mut state := prior
      let mut seen := []
      for (st,direct) in stmts do
        match st with
        | .assign _ (.variant_at p) =>
          let place := originalPlace state.1 p
          reads := (place,seen) :: reads
          if let some (a,trail) := componentPath place then
            if direct then seen := (a,trail) :: seen
            if hs.any (fun h => h.1 == a) then
              observed := (a,trail) :: observed
              stops := (a,trail) :: stops
        | .assign _ (.load p) | .store p _ =>
          reads := (originalPlace state.1 p,seen) :: reads
        | .assign _ (.address_of p) =>
          if let some (i,_) := componentPath p then
            if let some (.captured _ r _) := state.1.lookup (i,[]) then
              if let some (a,_,_) := args.owners.lookup r then
                if let some (events,_) := s.accesses f j then
                  for (x,use) in events do
                    unless use.path.head? == some .behind do continue
                    let addr := if hs.any (·.1 == x) then state.2 else state.1
                    if let some (.address ref) := addr.lookup (x,[]) then
                      if plan.owner ref.root == a then
                        reads := (Linear.onHome ref.root ref.place,seen) :: reads
        | _ => pure ()
        state := advanceLinks F args hs plan state (originSteps st)
    sites := (j,reads) :: sites
    if !stops.isEmpty then resolved := (j,stops.eraseDups) :: resolved
  if observed.isEmpty then return []
  let here := sites.map fun (j,reads) =>
    (j,(facts.homeTags j ++ reads.flatMap fun (p,seen) =>
      projectedTag (observed.filter (!seen.contains ·)) p).eraseDups)
  -- Carry demands across predecessor rows, stopping at the actual
  -- observation even if the pointer there used another register.
  return tagRequirements s f arms facts.rows observed (cachedTags here facts.homeTags) resolved

/-- A projected discriminant can pass through temporary registers
    before a switch. This only proposes a successor. Segment checks
    each intervening conversion and the actual selected switch arm. -/
def tagBranch (links : Links) (seen : List (Local × Local × Trail)) :
    Body → Option ((Local × Trail) × Arms)
  | .seq (.switch (.copy x) cases) .skip => (seen.lookup x).map (·,cases)
  | .seq (.assign x rv) rest =>
    let tag := match rv with
      | .variant_at p => componentPath (originalPlace links p)
      | .operand (.copy i) | .truncating_cast _ _ (.copy i) => seen.lookup i
      | _ => none
    tagBranch links ((tag.toList.map (x,·)) ++ seen.filter (·.1 != x)) rest
  | .seq (.call x ..) rest => tagBranch links (seen.filter (·.1 != x)) rest
  | .seq _ rest => tagBranch links seen rest
  | .skip => none

/-- A tag read can open a different alternative on each visit.
    Keep a candidate on an outgoing edge only if the next block's
    projections are consistent with it. A predecessor still has to
    supply the selected cell to that exact block. -/
def graphCases (F : Frame D) (args : RegisterTypes) (plan : State)
    (defs : List (Local × Statement)) (out kept : Links) (code : Body) (dest : Nat)
    (target : Body) : List Links := Id.run do
  if args.readGraph.isEmpty then return [kept]
  let branch := tagBranch out [] code
  let read := defs.filterMap fun (_,st) => do
    let .assign _ (.variant_at p) := st | none
    let (i,_) ← componentPath p
    return match out.lookup (i,[]) with
      | some (.address ref) => ref.root
      | _ => i
  let mut choices := [kept]
  for i in read.eraseDups do
    let q := {plan with links := fun i p => out.lookup (i,p)}
    let some (key,src,cells) := (match out.lookup (i,[]) with
      | some (.graph key (some cell) src) => some (key,src,[cell])
      | _ => do
        let ⟨key,src,_⟩ ← Linear.graphSource F args q i
        return (key,src,← args.readGraph.lookup key)) | continue
    let uses := Footprints.gather (fun st => match st with
      | .assign _ (.address_of p) | .assign _ (.load p) | .assign _ (.variant_at p) =>
        (componentPath (originalPlace out p)).toList
      | _ => []) target
    let allowed := cells.filter fun cell => Id.run do
      if let some ((r,path),arms) := branch then
        if r == i then
          if let some tag := cell.tags.lookup path then
            if let some k := branchTarget (blockAt tag arms) then return k == dest
      return uses.all fun (j,path) =>
        i != j || cell.tags.all fun (pre,k) =>
          !pre.isPrefixOf path || (path[pre.length]?).all (·.1 == k)
    if allowed.isEmpty then return []
    if (kept.lookup (i,[])).isNone then continue
    choices := choices.flatMap fun xs => allowed.map fun c =>
      ((i,[]),Link.graph key (some c) src) :: xs.filter (·.1 != (i,[]))
  return choices

/-- A saved reference can keep another home in the same frame live.
    Close the proposed set under the actual reaching addresses. A
    pointer cycle adds no new roots after visiting all its edges. -/
def referencedHomes (entry : State) (links saved : Links) (live : Local → Bool) :
    List Local := Id.run do
  let mut roots := links.filterMap fun (_,v) => match v with
    | .address ref => some ref.root
    | _ => none
  let edges := saved.filterMap fun ((a,_),v) => match v with
    | .address ref => some (a,ref.root)
    | _ => none
  for _ in [:edges.length] do
    let mut changed := false
    for (a,b) in edges do
      if (roots.contains a || live (entry.owner a)) && !roots.contains b then
        roots := b :: roots
        changed := true
    if !changed then break
  return roots

/-- A register may be written several times, or hold values returned by
    different calls. Keep distinct incoming maps at a join. These maps
    only guide search. The dispatcher checks entry, each arm for every
    proposed map, and each transfer against its destination. -/
def reaching (F : Frame D) (args : RegisterTypes) (s : Source) (f : Language.Function)
    (count : Nat) (arms : Arms) (hs : Homes) (plan : State) (facts : Facts) : Option Facts := Id.run do
  let seed := facts.hints.links.filter fun ((i,_),_) => i < f.parameters.length
  let guarded := args.variants.flatMap VariantCell.keys
  let mut todo : List (Nat × Links × Links) := [(0,seed,[])]
  let mut done : List (Nat × Links × Links) := []
  let mut cache : List (Nat × List (Local × Statement)) := []
  -- Split rows share an arm. Reuse its transfer only for an identical
  -- pair of incoming register and storage maps.
  let mut transfers : List (Nat × (Links × Links) × (Links × Links)) := []
  for _ in [:8 * facts.rows.length + 1] do
    let (j,prior) :: rest := todo | do
      let choices := fun j =>
        let plans := done.filterMap fun (k,links) => if k == j then some links else none
        (facts.choices j).flatMap fun (extra,saved) => plans.map fun (xs,ys) => (extra ++ xs,saved ++ ys)
      let demands := aliasDemands F args s f arms hs plan facts choices
      let homeTags := cachedTags demands facts.homeTags
      return some {facts with hints := {facts.hints with links := []},choices,homeTags}
    todo := rest
    done := (j,prior) :: done
    let some (_,next) := s.accesses f j | return none
    if next.isEmpty then continue
    let arm := s.arm j
    let defs ← match cache.lookup arm with
      | some ds => pure ds
      | none => do
        let ds := Footprints.gather originSteps (blockAt arm arms)
        cache := (arm,ds) :: cache
        pure ds
    let (out,stored) ← match transfers.find? (fun (i,p,_) => arm == i && p == prior) with
      | some (_,_,result) => pure result
      | none => do
        let result := advanceLinks F args hs plan prior defs
        transfers := (arm,prior,result) :: transfers
        pure result
    for k in next do
      let active := ((get facts k).getD []).contains
      -- A predecessor may have supplied a projection onto a call
      -- result held only along that path. Keep the underlying register
      -- with its publication until the projected address dies.
      let owners := out.flatMap fun ((i,_),v) => match v with
        | .graph _ _ (some (a,r,_)) | .captured _ _ (some (a,r,_)) => if active i then [a,r] else []
        | _ => []
      let active := fun i => active i || owners.contains i
      -- An address projected from a case-dependent result uses
      -- the selected cell at the projection. The original unselected
      -- publication need not survive when the base dies. Never
      -- propose it to support a new access on the next edge.
      let out := out.filter fun (_,v) => Id.run do
        if let .address ref := v then
          if !active ref.root then
            if let some (.projected id _) := out.lookup (ref.root,[]) then
              if args.returns ⟨id,[]⟩ matches .alternatives .. then return false
        return true
      let bases := out.filterMap fun ((i,_),v) => do
        guard (active i)
        let .address ref := v | none
        if plan.original ref.root || owners.contains i then return ref.root
        match out.lookup (ref.root,[]) with
        | some (.returned ..) | some (.projected ..) | some (.captured ..) | some (.graph ..) | some (.protectedResult ..) => return ref.root
        | _ => none
      let savedBases := stored.filterMap fun ((home,_),link) => do
        let .inputAddress i r ref := link | none
        guard (active (plan.owner home) && out.lookup (ref.root,[]) == some (.captured i r))
        return ref.root
      let live := fun i => active i || bases.contains i || savedBases.contains i
      -- The result of a reporting call is initialized in the machine
      -- arm, but the write event belongs to a separate source row.
      -- Filter by liveness only at the next machine arm.
      let links := if count ≤ s.arm k then out else out.filterMap fun ((i,p),v) => do
        guard (live i && v.supported (fun a => !hs.any (·.1 == a)) live)
        -- A new owner can keep the publication without using the name
        -- attached to a previous stack location.
        let named := p.isEmpty && Footprints.owned args i && (v matches .stored ..)
        return ((i,p),if named then v.detached else v)
      let targets := referencedHomes plan links stored active
      -- A dormant guarded slot must not revert to its entry
      -- capture after a replacement. Keep the reaching store in the
      -- plan even where the row itself needs no initialized payload.
      let saved := if count ≤ s.arm k then stored else stored.filter fun ((a,_),_) =>
        active (plan.owner a) || targets.contains a || guarded.contains a
      let cases := if args.readGraph.isEmpty then [links] else
        graphCases F args plan defs out links (blockAt arm arms) (s.arm k) (blockAt (s.arm k) arms)
      for links in cases do
        if done.contains (k,links,saved) || todo.contains (k,links,saved) then continue
        todo := (k,links,saved) :: todo
  return none

/-- Trace a chain of pure index computations, including the pair
    returned by checked arithmetic. Evaluate the Rattle expressions
    themselves. A candidate must be proved at every incoming edge.
    Stop at ambiguous definitions, a second independent input or
    the search limit. -/
def indexChain (frame : Frame D) (args : RegisterTypes) (defs : List (Local × Statement)) :
    Nat → Local → Option (List (Local × Value))
  | 0,_ => none
  | fuel+1,i => do
    let [(_,stmt)] := defs.filter (·.1 == i) | none
    let rv ← match stmt with
      | .assign _ rv => some rv
      | .call _ (.function id []) ops => do
        let .alias k := args.returns ⟨id,[]⟩ | none
        pure (.operand (← ops[k]?))
      | _ => none
    guard (rv matches .operand .. | .extract .. | .intrinsic (.wide ..) .. | .binary .. | .unary ..)
    let inputs ← pureOperands rv
    let deps := (inputs.filterMap fun op => match op with
      | .copy j => some j
      | _ => none).eraseDups
    let prior ← match deps with
      | [] => some []
      | [j] => indexChain frame args defs fuel j
      | _ => none
    let some (.ret value) := evaluate (context_for frame) (fun j => prior.lookup j) rv | none
    return (i,value) :: prior

/-- Index expressions can carry finite domains into the next block.
    Retain a proposed domain only while the register is live. Each
    predecessor, including any back edge, must establish the prediction. -/
def indexRanges (frame : Frame D) (f : Language.Function) (args : RegisterTypes) : Domains := Id.run do
  let indices := Footprints.gather (fun st => match st with
    | .assign _ (.address_of (.element_of _ (.copy i))) => [i]
    | _ => []) f.body
  if indices.isEmpty then return []
  let defs := Footprints.gather definitions f.body
  let residues := indices.eraseDups.filterMap fun i => do
    let [(_, .assign _ (.binary (.rem _) t _ (.constant _ n)))] := defs.filter (·.1 == i) | none
    let some (.scalar (.int k)) := concrete (context_for frame) t | none
    guard (i ≥ f.parameters.length && !is_signed k && 0 < n && n ≤ 64)
    return (i,Results.below k n)
  let special := defs.filterMap fun (i,st) => match st with
    | .assign _ (.intrinsic (.wide ..) _) => some i
    | .call _ (.function id []) _ => if args.returns ⟨id,[]⟩ matches .alias .. then some i else none
    | _ => none
  if special.isEmpty then return residues
  let chains := indices.eraseDups.flatMap fun i => Id.run do
    if (residues.lookup i).isSome then return []
    let some values := indexChain frame args defs 16 i | return []
    if !values.any (fun p => special.contains p.1) then return []
    return values.map fun (j,v) => (j,[v])
  return residues ++ chains.eraseDups

def atDomains (facts : Facts) (j : Nat) :=
  facts.hints.domains ++ facts.hints.localDomains j ++
    facts.ranges.filter (fun p => ((get facts j).getD []).contains p.1)

def atLinks (facts : Facts) (j : Nat) :=
  (facts.tags j ++ facts.hints.localLinks j ++ facts.hints.links).filter fun k =>
    ((get facts j).getD []).contains k.1.1 &&
    !(k.2 == .nonzero && (facts.choices j).all fun extra => extra.1.lookup k.1 matches some (.graph ..))

/-- A register borrowing a stack slot depends on its physical home.
    Overwriting either that base or the child cancels the reservation. -/
def loans (homes : Homes) (entry : State) (facts : Facts) (j : Nat) : Reservations :=
  (facts.reserved j).map fun (child,event) =>
    let base := (homes.find? fun h => entry.owner h.1 == event.1).map Prod.fst
    (child,base.getD event.1,event)

/-- A live spill may keep its original input address. The transfer
    check at every predecessor must establish the same origin. -/
def retained (entry : State) (xs : List Local) (a : Local) : SlotOrigin :=
  match entry.memory.entry a with
  | .plain (.root i) => if xs.contains i then .plain (.root i) else .plain .value
  | .saved fields _ =>
    if xs.contains (entry.owner a) ||
        (!fields.isEmpty && fields.all fun (_,v) => match v with
          | .excludes _ => true
          | .captured key .. => a == key
          | _ => false) then
      .saved fields
    else .plain .value
  | _ => .plain .value

def retains (out : State) (a : Local) : SlotOrigin → Bool
  | .plain (.root i) => match out.memory.entry a with
    | .plain (.root j) => i == j
    | _ => false
  | .plain .value => true
  | .saved fields marks => match out.memory.entry a with
    | .saved other seen => fields.all other.contains && marks.all seen.contains
    | _ => false
  | _ => false

theorem retains_sound {out a o} (ok : retains out a o) {ctx} :
    ((out.memory.entry a).render ctx).Implies (o.render ctx) := by
  intro base v prior
  cases o with
  | plain o =>
    cases o <;> simp [retains] at ok
    · trivial
    split at ok <;> try contradiction
    next h =>
      rw [h] at prior
      simp only [beq_iff_eq] at ok
      simpa only [ok] using prior
  | saved fields marks =>
    simp only [retains] at ok
    split at ok <;> try contradiction
    next h =>
      rw [h] at prior
      simp only [Bool.and_eq_true] at ok
      obtain ⟨links,tags⟩ := ok
      exact ⟨fun item mem => prior.1 item (List.contains_iff_mem.mp (List.all_eq_true.mp links item mem)),
        fun item mem => prior.2 item (List.contains_iff_mem.mp (List.all_eq_true.mp tags item mem))⟩

def marked (marks : HomeTags) (a : Local) : List (Trail × Nat) :=
  marks.filterMap fun (i,z) => if a = i then some z else none

/-- Each incoming edge provides the component links and the observed
    variants separately. Both describe the same decoded home. -/
def withObservations (o : SlotOrigin) (seen : List (Trail × Nat)) : SlotOrigin :=
  match o with
  | .saved fields _ => .saved fields seen
  | .plain _ => .plain (.tags seen)

theorem withObservations_sound {o : SlotOrigin} {seen ctx base v}
    (prior : (o.render ctx).Holds base v) (tags : (Origin.tags seen).Holds base v) :
    ((withObservations o seen).render ctx).Holds base v := by
  cases o with
  | saved => exact ⟨prior.1,tags⟩
  | plain => exact tags

def state (homes : Homes) (entry : State) (xs : List Local) (pins : Pins) (links : Links) (domains : Domains := [])
    (marks : HomeTags := []) (reserved : Reservations := []) : State where
  reservations := fun i => reserved.lookup i
  memory := .ofEntries fun a => match marked marks a with
    | [] => retained entry xs a
    | z :: rest => withObservations (retained entry xs a) (z :: rest)
  links := fun i path => links.lookup (i,path)
  live := (registers homes xs).contains
  filled := fun a => xs.contains (entry.owner a)
  owner := entry.owner
  original := entry.original
  possible := fun i => match domains.lookup i with
    | some vs => some vs
    | none => (pins.lookup i).map fun b => [.bool b]

/-- The selected alternative can retain a base that is not live in
    every predecessor. The same registers are checked on incoming edges. -/
def activeLocals (facts : Facts) (j : Nat) (extra : Links) (homes : Homes) (entry : State)
    (saved : Links := []) : List Local :=
  let xs := (get facts j).getD []
  let owners := extra.flatMap fun (_,v) => match v with
    | .graph _ _ (some (a,r,_)) | .captured _ _ (some (a,r,_)) => [a,r]
    | _ => []
  let xs := if saved.isEmpty || homes.isEmpty then xs else
    (referencedHomes entry extra saved xs.contains).foldl (fun acc root =>
      let i := entry.owner root
      if !acc.contains i && homes.any (·.1 == root) then i :: acc else acc) xs
  extra.foldl (fun acc ((i,path),v) =>
    let keep := fun root => if acc.contains root then acc else root :: acc
    match v with
    | .returned .. | .projected .. | .captured .. | .graph .. | .protectedResult .. =>
      if path.isEmpty then keep i else acc
    -- A retained pointer can be the only remaining use of a stack
    -- allocation. Preserve its contents across the same set of edges.
    | .address ref =>
      if homes.any (fun h => h.1 == ref.root) then keep (entry.owner ref.root)
      else if entry.original ref.root || owners.contains i then keep ref.root else acc
    | _ => acc) xs

/-- An alias can keep a home initialized after its logical owner dies.
    In that case the target needs the bytes but cannot demand the
    identity of a register that supplied them. Restrict predictions
    from entry. A reaching store on this specific path may still
    supply an address independent of the dead register's identity. -/
def incomingStorage (entry : State) (facts : Facts) (j : Nat) (extra : Links × Links) : State :=
  let plan := atStorage entry (extra.2 ++ facts.stored j)
  if extra.1.any (fun (_,v) => v matches .address _) then
    let live := activeLocals facts j extra.1 [] entry
    -- A fixed address or a provider's published view can outlive the
    -- supplying register. Keep the specific reaching store, leaving
    -- out register identities and predictions from entry. Every edge
    -- must still supply these facts about the aliased home.
    let independent := extra.2.filter fun ((a,_),v) =>
      !live.contains (plan.owner a) && (v matches .address _ | .projected .. | .protectedResult ..)
    atStorage {plan with memory := .ofEntries (retained plan live)} independent
  else plan

def incoming (homes : Homes) (entry : State) (facts : Facts) (j : Nat) (extra : Links × Links := ([],[])) :=
  state homes (incomingStorage entry facts j extra) (activeLocals facts j extra.1 homes entry extra.2) (facts.hints.pins j)
    (extra.1 ++ atLinks facts j)
    (atDomains facts j) (facts.homeTags j) (loans homes entry facts j)

def predicts (out : State) (i : Local) (b : Bool) : Bool :=
  match out.possible i with
  | some [.bool t] => t == b
  | _ => false

def selectedHome (out : State) (a : Local) (k : Nat) (trail : Trail := []) : Bool :=
  decide ((trail,k) ∈ (out.sources a).observations)

theorem selectedHome_sound {out a k trail} (h : selectedHome out a k trail) {ctx} :
    ((out.memory.entry a).render ctx).Implies (.tagged trail k) :=
  fun _ _ prior => Origin.requires (of_decide_eq_true h : (trail,k) ∈ (out.sources a).observations)
    _ _ (SlotOrigin.forget prior)

def provides (homes : Homes) (entry out : State) (xs : List Local) (pins : Pins := [])
    (links : Links := []) (domains : Domains := []) (marks : HomeTags := [])
    (reserved : Reservations := []) : Bool :=
  let rs := registers homes xs
  rs.all (fun i => out.live i && (!entry.original i || out.original i)) &&
    homes.all (fun h => (!xs.contains (entry.owner h.1) || out.filled h.1) &&
      out.owner h.1 == entry.owner h.1 && retains out h.1 (retained entry xs h.1)) &&
    pins.all (fun (i,b) => rs.contains i && predicts out i b) &&
    links.all (fun ((i,path),link) => rs.contains i &&
      out.suppliesLink i path link && link.supported out.live rs.contains) &&
    domains.all (fun (i,vs) => rs.contains i && (out.possible i).any (includes vs)) &&
    marks.all (fun (a,z) => selectedHome out a z.2 z.1) &&
    reserved.all (fun (i,loan) => decide (out.reservations i = some loan))

theorem provides_sound {entry out xs pins links domains marks reserved}
    (ok : provides hs entry out xs pins links domains marks reserved) :
    Provides hs out (state hs entry xs pins links domains marks reserved) := by
  simp only [provides,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨regs,slots⟩,values⟩,refs⟩,ranges⟩,tags⟩,loans⟩ := ok
  refine ⟨?_,?_,⟨rfl,rfl⟩,rfl,?_,?_,?_⟩
  · intro i hit
    have h := regs i (List.contains_iff_mem.mp hit)
    exact ⟨h.1,fun same => by simpa [show entry.original i = true from same] using h.2⟩
  · intro h mem
    refine ⟨fun filled => by simpa only [show xs.contains (entry.owner h.1) = true from filled,
      Bool.not_true,Bool.false_or] using (slots h mem).1.1, (slots h mem).1.2,?_⟩
    simp only [state,HomeOrigins.ofEntries]
    intro ctx
    cases hit : marked marks h.1 with
    | nil =>
      exact retains_sound (slots h mem).2
    | cons z rest =>
      intro base v prior
      refine withObservations_sound (retains_sound (slots h mem).2 base v prior) ?_
      intro t ht
      rw [← hit] at ht
      obtain ⟨⟨i,k⟩,m,eq⟩ := List.mem_filterMap.mp ht
      by_cases e : h.1 = i
      · simp [e] at eq
        subst i k
        exact Origin.tagged_iff.mp (selectedHome_sound (tags _ m) base v prior)
      · simp [e] at eq
  · intro i loan hit
    obtain ⟨a,z,rfl,_⟩ := List.lookup_eq_some_iff.mp hit
    exact of_decide_eq_true (loans (i,loan) (by simp))
  · intro i path link hit
    obtain ⟨a,z,rfl,_⟩ := List.lookup_eq_some_iff.mp hit
    obtain ⟨⟨live,eq⟩,base⟩ := refs ((i,path),link) (by simp)
    exact ⟨live,eq,base⟩
  intro i vs hit
  simp only [state] at hit
  split at hit
  · rename_i ws found
    cases Option.some.inj hit
    obtain ⟨a,z,rfl,_⟩ := List.lookup_eq_some_iff.mp found
    obtain ⟨live,known⟩ := ranges (i,vs) (by simp)
    refine ⟨live,?_⟩
    cases h : out.possible i with
    | none => simp [h] at known
    | some us =>
      rw [h,Option.any_some] at known
      exact ⟨_,rfl,includes_sound known⟩
  obtain ⟨b,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨a,z,rfl,_⟩ := List.lookup_eq_some_iff.mp found
  obtain ⟨live,pred⟩ := values (i,b) (by simp)
  refine ⟨live,?_⟩
  unfold predicts at pred
  split at pred
  · rename_i t eq
    exact ⟨_,eq,by rw [beq_iff_eq.mp pred]; exact fun _ h => h⟩
  · contradiction

def alternatives (homes : Homes) (entry : State) (facts : Facts) (j : Nat) :=
  (facts.choices j).map fun extra => incoming homes entry facts j extra

def supplies (homes : Homes) (entry out : State) (facts : Facts) (j : Nat) :=
  (facts.choices j).any fun extra =>
    provides homes (incomingStorage entry facts j extra) out (activeLocals facts j extra.1 homes entry extra.2) (facts.hints.pins j)
      (extra.1 ++ atLinks facts j)
      (atDomains facts j) (facts.homeTags j) (loans homes entry facts j)

theorem supplies_sound {entry out facts j} (ok : supplies hs entry out facts j) :
    ∃ state ∈ alternatives hs entry facts j, Provides hs out state := by
  obtain ⟨extra,mem,hit⟩ := List.any_eq_true.mp ok
  exact ⟨_,List.mem_map.mpr ⟨extra,mem,rfl⟩,provides_sound hit⟩

def boundary (homes : Homes) (entry : State) (s : Source) (f : Language.Function) (pc count : Nat)
    (facts : Facts) (next : List Nat) (enabled : Nat → Bool := fun _ => true) : Boundary where
  edge := Linear.successor homes s f pc count next (alternatives homes entry facts) enabled
  stops i := if h : targets s f count next (some i) = [] then
    some ⟨by simp [Edge.Stops,Linear.successor,h]⟩ else none
  trackBounds := facts.hints.trackBounds
  transfer atRow reg k out :=
    if h : reg = pc ∧ k < count ∧ ∃ j ∈ targets s f count next atRow, s.arm j = k ∧ enabled j = true ∧
        supplies homes entry out facts j = true then
      some ⟨by
        obtain ⟨rfl,lt,j,mem,arm,yes,ok⟩ := h
        exact ⟨rfl,j,mem,arm,lt,yes,supplies_sound ok⟩⟩
    else none

def active (facts : Facts) (j : Nat) := facts.keys.contains j

/-- A scratch copy or another computation may consume operands
    before the call selects a synthetic edge. Try only prefixes
    common to every outgoing trace, preserving their order. -/
def commonReads {α : Type} (rows : List (Nat × Trace))
    (check : ∀ reads : Trace, rows ≠ [] → reads ≠ [] →
      (∀ r ∈ rows, reads <+: r.2) → Option α) : Option α := do
  let (_,xs) :: _ :: _ := rows | none
  (List.range' 1 xs.length).findSome? fun k => do
    let reads := xs.take k
    if h : rows ≠ [] ∧ reads ≠ [] ∧ (∀ r ∈ rows, reads <+: r.2) then
      check reads h.1 h.2.1 h.2.2
    else none

def sharedReads (frame : Frame D) {imports : RegisterTypes} (calls : DirectCalls imports)
    (n : Nat) (dst : Boundary) (fuel : Nat) (hs : Homes) (q : State) (raw : Trace) (b : Body) :
    Option (PLift (Segment frame imports n dst.edge hs q raw b)) :=
  commonReads dst.edge.exits fun reads rows used prefixOf => do
    let p ← Linear.segment frame calls n (dst.dropReads reads.length) (fuel + reads.length * 3)
      hs q (raw ++ reads) b
    return ⟨.common rows used prefixOf p.down⟩

/-- A branch may have been included by the proposal even though
    its entry facts disagree about a stored tag. The proof uses the
    initialized stack cell, including all of its saved evidence. -/
def inconsistentEntry (frame : Frame D) {imports : RegisterTypes} (n : Nat)
    (dst : Boundary) (hs : Homes) (q : State) (raw : Trace) (b : Body) :
    Option (PLift (Segment frame imports n dst.edge hs q raw b)) :=
  hs.attach.findSome? fun ⟨u,mem⟩ =>
    if h : q.filled u.1 = true ∧ (q.memory.entry u.1).consistent = false then
      some ⟨.inconsistent mem h.1 h.2⟩
    else none

def region (frame : Frame D) {imports : RegisterTypes} (calls : DirectCalls imports)
    (n : Nat) (dst : Boundary) (fuel : Nat) (hs : Homes) (q : State) (raw : Trace) (b : Body) :
    Option (PLift (Segment frame imports n dst.edge hs q raw b)) :=
  Linear.segment frame calls n dst fuel hs q raw b <|>
    inconsistentEntry frame n dst hs q raw b <|>
    sharedReads frame calls n dst fuel hs q raw b <|> do
    match rows : dst.edge.exits with
    | (mid,xs) :: rest =>
      if same : ∀ r ∈ rest, ExitTrace (fun i => (dst.stops i).isSome = true) xs r then
        let p ← Linear.segment frame calls n (dst.after mid) (fuel + xs.length * 3) hs q (raw ++ xs) b
        return ⟨.choice rows (fun r mem => (same r mem).weaken fun _ ok =>
          (Option.isSome_iff_exists.mp ok).choose.down) p.down⟩
      else none
    | [] => none

def row (frame : Frame D) (s : Source) (f : Language.Function) {args : RegisterTypes}
    (calls : DirectCalls args) (count pc : Nat) (arms : Arms) (hs : Homes) (q : State)
    (facts : Facts) (enabled : Nat → Bool) (j : Nat) : Bool :=
  !(active facts j) || (s.accesses f j).any fun (raw,next) =>
    next.all (active facts) &&
    (decide (enabled j = false ∨ count ≤ s.arm j) ||
    (facts.choices j).all fun extra =>
    (region frame calls f.parameters.length (boundary (hs ++ variantKeys args.variants) q s f pc count facts next enabled)
      (frame.locals.length * 2 + raw.length * 3 + 2) hs (incoming (hs ++ variantKeys args.variants) q facts j extra).discard raw
      (blockAt (s.arm j) arms)).isSome)

/-- A live register need not retain its entry value. Reserve original
    input identities only for arguments that the body never redefines.
    The dispatcher still checks the proposed facts on entry and on
    every incoming edge. -/
def stableInputs (f : Language.Function) (q : State) : State :=
  if f.parameters.isEmpty then q else
    let changed := Footprints.gather (fun st => (definitions st).filterMap fun (i,_) =>
      if i < f.parameters.length then some i else none) f.body
    if changed.isEmpty then q else
      {q with original := fun i => q.original i && !changed.contains i}

/-- Propose origins for homes with a single defining store. Only live
    homes demand these facts. The entry check uses the actual incoming
    state and each edge must independently establish the proposal. -/
def anticipated (D : Declarations) (hs : Homes) (q : State) (f : Language.Function)
    (links : Links) (trackOrigins := false) : State := Id.run do
  if hs.isEmpty || links.isEmpty then return q
  let writes := Footprints.gather (fun st => match st with
    | .store p op => (componentPath p).toList.map fun (a,_) => (a,p,op)
    | _ => []) f.body
  let seed := {q with links := fun x path => links.lookup (x,path)}
  -- A later write to a component also invalidates the original
  -- snapshot. Leave such homes to ordered reaching definitions.
  let saved := writes.filterMap fun (a,p,op) => do
    let .deref _ _ := p | none
    let .copy x := op | none
    guard (!q.filled a && writes.countP (fun w => w.1 == a) == 1)
    let (_,_,c) ← hs.find? (fun h => h.1 == a)
    let fields := Linear.savedLinks D hs seed x c
    -- Request publication facts only in the path-sensitive pass.
    -- An unrelated write can invalidate a saved origin before a join.
    let fields := if trackOrigins then fields else fields.filter fun (_,v) => !(v matches .projected .. | .interior .. | .inputAddress ..)
    guard (!fields.isEmpty)
    return (a,fields)
  if saved.isEmpty then return q
  return {q with memory := .ofEntries fun a =>
    match saved.lookup a with
    | some fields => .saved fields
    | none => q.memory.entry a}

def entry (frame : Frame D) (s : Source)
    (count pc : Nat) (hs : Homes) (q plan : State)
    (facts : Facts) (enabled : Nat → Bool) (extra : Homes := []) : Bool :=
  decide (enabled 0 = true ∧ 0 < count ∧ s.arm 0 = 0 ∧ local_type frame pc = some (.scalar (.int .u32)) ∧
    (∀ h ∈ hs, h.2.1 ≠ pc) ∧ q.live pc = false) && active facts 0 &&
    supplies (hs ++ extra) plan q facts 0

def loop (frame : Frame D) (s : Source) (f : Language.Function) {args : RegisterTypes}
    (calls : DirectCalls args) (count pc : Nat) (arms : Arms) (hs : Homes) (q plan : State)
    (facts : Facts) (enabled : Nat → Bool) : Bool :=
  entry frame s count pc hs q plan facts enabled (variantKeys args.variants) &&
    facts.keys.all (row frame s f calls count pc arms hs plan facts enabled)

theorem loop_sound {arms facts enabled plan} {calls : DirectCalls args}
    (ok : loop F s f calls count pc arms hs q plan facts enabled) :
    Dispatcher F args f s count hs q (toBlock pc 0 ⨾ .loop (dispatch pc arms) ⨾ .skip) := by
  simp only [loop,entry,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨initially,positive,first,reg,keep,free⟩,start⟩,init⟩,rows⟩ := ok
  have checked {j raw next} (hit : active facts j) (access : s.accesses f j = some (raw,next)) :
      (∀ k ∈ next, active facts k) ∧
      ((enabled j = false ∨ count ≤ s.arm j) ∨ ∀ extra ∈ facts.choices j,
      (region F calls f.parameters.length (boundary (hs ++ variantKeys args.variants) plan s f pc count facts next enabled)
        (F.locals.length * 2 + raw.length * 3 + 2) hs (incoming (hs ++ variantKeys args.variants) plan facts j extra).discard raw
        (blockAt (s.arm j) arms)).isSome = true) := by
    have bound : j ∈ facts.keys := List.contains_iff_mem.mp hit
    simpa only [row,hit,Bool.not_true,Bool.false_or,access,Option.any_some,
      Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] using rows j bound
  refine .loop (alternatives (hs ++ variantKeys args.variants) plan facts) enabled initially positive first reg (Linear.keep keep) free
    (supplies_sound init) ?_
  intro j prior raw next onPath small visit access state member
  obtain ⟨extra,mem,rfl⟩ := List.mem_map.mp member
  have hit : active facts j := by
    clear small access onPath mem member
    induction visit with
    | entry => exact start
    | edge _ heard mem ih => exact (checked ih heard).1 _ mem
  obtain ⟨p,_⟩ := Option.isSome_iff_exists.mp ((checked hit access).2.resolve_left (by simp [onPath,Nat.not_le.mpr small]) extra mem)
  exact p.down

/-- Try to exclude explicit traps. Every transition still has to prove
    that its target is enabled, including switches and reporting edges. -/
def available (s : Source) (arms : Arms) (j : Nat) : Bool :=
  match blockAt (s.arm j) arms with
  | .seq .unreachable .skip => false
  | _ => true

/-- Propose a closed subset of the dispatch rows by removing rows
    which cannot transfer into the previous set. This is a search hint.
    The ordinary loop checker rechecks entry and all retained edges. -/
def prune (frame : Frame D) (s : Source) (f : Language.Function) {args : RegisterTypes}
    (calls : DirectCalls args) (count pc : Nat) (arms : Arms) (hs : Homes) (q : State)
    (facts : Facts) : Nat → List Nat → Option (List Nat) → List Nat
  | 0,rows,_ => rows
  | n+1,rows,changed =>
    -- A retained row observes the enabled set only at its possible
    -- destinations. Include the exits of a reporting call's mid-row.
    let affected := fun j => match changed with
      | none => true
      | some removed => (s.accesses f j).any fun (_,next) =>
        next.any fun k => removed.contains k ||
          (targets s f count next (some k)).any removed.contains
    let (kept,removed) := rows.partition fun j =>
      !affected j || row frame s f calls count pc arms hs q facts rows.contains j
    if removed.isEmpty || !kept.contains 0 then kept
    else prune frame s f calls count pc arms hs q facts n kept (some removed)

-- Materialize the list once. Returning its membership predicate here
-- would repeat the entire search at every attempted transition.
def supported (frame : Frame D) (s : Source) (f : Language.Function) {args : RegisterTypes}
    (calls : DirectCalls args) (count pc : Nat) (arms : Arms) (hs : Homes) (q : State)
    (facts : Facts) : List Nat :=
  if !row frame s f calls count pc arms hs q facts (available s arms) 0 then [] else
  let initial := facts.keys.filter (available s arms)
  prune frame s f calls count pc arms hs q facts (min 24 initial.length) initial none

/-- A compiler trap can also be excluded by values computed locally,
    even when no input is constrained. The search still needs to prove
    that every reachable edge stays within the enabled rows. -/
def Hints.refined (hints : Hints) (args : RegisterTypes) (f : Language.Function) (count : Nat) : Bool :=
  !hints.domains.isEmpty || (hints.links.any fun (_,v) => v matches .number ..) ||
    !args.nestedTags.isEmpty || !args.headers.isEmpty || !args.variants.isEmpty ||
    args.regions.any (fun item => !item.2.tags.isEmpty) ||
    args.roots.any (fun r => (args.views r).any fun cell => !cell.tags.isEmpty) ||
    (count ≤ 64 && !(Footprints.gather (fun st => match st with | .unreachable => [()] | _ => []) f.body).isEmpty &&
      !(Footprints.gather (fun st => match st with
        | .assign _ (.construct _ _ (op :: ops)) =>
          if (op :: ops).all (· matches .constant ..) then [()] else []
        | _ => []) f.body).isEmpty)

/-- Data only. Each row describes a proposed invariant at one program
    point. Its truth is established by entry and the incoming edges. -/
structure RowClaim where
  pins : Pins
  domains : Domains
  links : Links
  marks : HomeTags
  reserved : List (Local × Borrow.Places.Event)
  choices : List (Links × Links)
  stored : Links
  enabled : Bool

/-- Replaying a batch can reuse candidate invariants. No source events,
    successor relation, or outcome of an instruction check are cached. -/
structure Proposal where
  saved : Links
  trackBounds : Bool
  rows : List (Nat × RowClaim)

def propose (hs : Homes) (plan : State) (facts : Facts) (enabled : Nat → Bool) : Proposal where
  saved := hs.flatMap fun (a,_) =>
    (plan.memory.entry a).fields.map fun (p,v) => ((a,p),v)
  trackBounds := facts.hints.trackBounds
  rows := facts.keys.map fun j =>
    (j,⟨facts.hints.pins j, atDomains facts j, atLinks facts j, facts.homeTags j, facts.reserved j,
        facts.choices j, facts.stored j, enabled j⟩)

def Proposal.claim (p : Proposal) (j : Nat) : RowClaim :=
  (p.rows.lookup j).getD ⟨[],[],[],[],[],[],[],false⟩

def Proposal.facts (p : Proposal) (rows : Table) : Facts where
  rows := rows
  hints :=
    { pins := fun j => (p.claim j).pins, trackBounds := p.trackBounds,
      localDomains := fun j => (p.claim j).domains }
  tags j := (p.claim j).links
  homeTags j := (p.claim j).marks
  reserved j := (p.claim j).reserved
  choices j := (p.claim j).choices
  stored j := (p.claim j).stored

def dispatchPlan (frame : Frame D) (s : Source) (f : Language.Function) {args : RegisterTypes}
    (calls : DirectCalls args) (count pc : Nat) (arms : Arms) (hs : Homes) (q : State)
    (hints : Hints) (proposal : Option Proposal) (defer : Bool) :
    Option (State × Facts × (Nat → Bool)) := do
  -- Request entry-only exclusions at individual rows. Reinstating
  -- them by default in the plan would also demand them after a store.
  let planBase := stableInputs f q
  let planBase := if (hints.fieldPins 0).isEmpty then planBase else
    {planBase with memory := .ofEntries fun a =>
      if args.variants.any (fun g => g.keys.contains a) then .plain .value
      else planBase.memory.entry a}
  if let some p := proposal then
    -- The table includes proposed live variant keys. Entry and every
    -- incoming edge must supply them, just as for ordinary homes.
    let rows ← hints.table
    return (atStorage planBase p.saved,p.facts rows,fun j => (p.claim j).enabled)
  let paths := args.variants.flatMap (variantPaths frame f hints.links)
  let facts := withTests s f arms {initial s f count hints arms hs args with ranges := indexRanges frame f args}
  let facts := if !hs.isEmpty && facts.keys.any (fun j => !available s arms j) then
      withStoredTests s f arms (withComparisons D s f arms facts) else facts
  let facts := withDivisors frame s f arms facts
  let facts := withAddressChecks frame s f arms facts
  let plan := anticipated D hs planBase f hints.links hints.trackOrigins
  let facts ← if hints.trackOrigins then reaching frame args s f count arms hs plan facts else some facts
  let facts := withPayloadTests {facts with rows := variantRows s f arms facts.rows paths} paths
  -- Branch on the whole result. A conditional returning a predicate
  -- can put the fixed-point search inside the test for each edge.
  if defer && hints.refined args f count then
    let kept := supported frame s f calls count pc arms hs plan facts
    return (plan,facts,kept.contains)
  return (plan,facts,available s arms)

/-- Pairs of source row and successor. The search can suggest omitting
    an edge. It cannot replace a row, add a successor or change a trace. -/
abbrev Omissions := List (Nat × Nat)

def retain (skip : Omissions) (i : Nat) (next : List Nat) : List Nat :=
  next.filter fun j => !skip.contains (i,j)

theorem retain_subset (skip : Omissions) (i : Nat) (next : List Nat) :
    retain skip i next ⊆ next := fun _ h => (List.mem_filter.mp h).1

/-- Try removing a successor and rechecking the Rattle block against
    the smaller set. This is a search hint. The final dispatcher must
    establish every incoming invariant and justify every transfer using
    the same reduced graph as the independent loan proof. Leave synthetic
    call and unwind rows intact. An abort can have no normal successor. -/
def proposeOmissions (s : Source) (f : Language.Function) (count : Nat)
    (keys : List Nat) (enabled : Nat → Bool) (check : Source → Nat → Bool) : Omissions :=
  keys.flatMap fun i => Id.run do
    unless i < count && enabled i && s.arm i == i do return []
    let some (events,next) := s.accesses f i | return []
    unless next.all (fun j => j < count && s.arm j == j) do return []
    let mut skip := []
    for j in next.eraseDups do
      let candidate := (i,j) :: skip
      let remaining := retain candidate i next
      let row := (events,remaining)
      let reduced := {s with accesses := fun fn k => if k == i then some row else s.accesses fn k}
      if check reduced i then skip := candidate
    return skip

/-- Leave a finite conjunction to the kernel. Its proof is required to
    recover the same dispatcher derivation as the single-pass checker. -/
structure Batch (goal : Prop) where
  tests : List Bool
  /-- Keep the final table, including any guarded payloads. The
      initial liveness pass alone does not contain those demands. -/
  proposal : Unit → Option (Table × Proposal)
  omissions : Unit → Omissions
  finish : tests.all id = true → goal

def prepare (defer : Bool) (frame : Frame D) (s : Source) (f : Language.Function) {args : RegisterTypes}
    (calls : DirectCalls args) (count : Nat) (hints : Hints) (proposal : Option Proposal) :
    Nat → (hs : Homes) → (q : State) → (b : Body) →
    Option (Batch (Dispatcher frame args f s count hs q b))
  | 0,_,_,_ => none
  | fuel+1,hs,q,.seq (.with_storage a ty b) .skip => do
    match res : concrete (context_for frame) ty with
    | none => none
    | some c =>
      if h : (∀ u ∈ hs ++ variantKeys args.variants, u.2.1 ≠ a ∧ a ≠ u.1) ∧
          q.clearFor a (hs ++ variantKeys args.variants) = true ∧ f.parameters.length ≤ a ∧ q.live a = false ∧
          q.filled a = false ∧ local_type frame a = some (.scalar .non_null) ∧
          (layout_of D c).isSome = true then
        let p ← prepare defer frame s f calls count hints proposal fuel ((a,a,c) :: hs) q b
        return ⟨p.tests,p.proposal,p.omissions,by
          intro ok
          obtain ⟨fresh,unused,bound,free,empty,dest,layout⟩ := h
          exact .stack (Linear.keep fun u mem => (fresh u (List.mem_append_left _ mem)).1)
            (fun _ _ _ mem => (fresh _ mem).2) unused bound free empty dest res (Linear.valid layout) (p.finish ok)⟩
      else none
  | fuel+1,hs,q,.seq (.store (.deref (.copy a) ty) (.copy i)) tail => do
    match res : concrete (context_for frame) ty with
    | none => none
    | some c =>
      if h : (hs.any fun u => decide (u = (a,a,c))) = true ∧
          i < f.parameters.length ∧ q.live i = true ∧ q.filled a = false ∧
          local_type frame i = some c ∧ (layout_of D c).isSome = true ∧
          checkSpill D (D.limits.max_type_depth + 1) c = true then
        let fields := (forRegister hints.links i).filter fun (_,ref) => ref.stable
        let o := if c = .scalar .non_null ∧ i ∈ args.roots ∧ q.original i = true ∧
            (args.cellsAt i).isEmpty = false then SlotOrigin.plain (.root i)
          else if fields ≠ [] ∧ q.records i fields then SlotOrigin.saved fields else SlotOrigin.plain .value
        let p ← prepare defer frame s f calls count hints proposal fuel hs (q.spillAs a i o) tail
        return ⟨p.tests,p.proposal,p.omissions,by
          intro ok
          obtain ⟨mem,bound,alive,empty,dest,layout,can⟩ := h
          refine .spill (o := o) (by simpa [List.any_eq_true] using mem) bound alive empty dest
            res (Linear.valid layout) (checkSpill_sound can).storable ?_ (p.finish ok)
          unfold o
          split
          · next h => exact .inr (.inl ⟨h.1,h.2.1,h.2.2.1,rfl⟩)
          · split
            · next links => exact .inr (.inr ⟨fields,rfl,checkSpill_sound can,links.2⟩)
            · exact .inl rfl⟩
      else none
  | _+1,hs,q,.seq (.assign pc v) (.seq (.loop (.seq (.switch op arms) .skip)) .skip) =>
    if shape : v = .operand (.constant (.int .u32) 0) ∧ op = .copy pc then do
      let (plan,facts,enabled) ← dispatchPlan frame s f calls count pc arms hs q hints proposal defer
      if defer then
        let test := row frame s f calls count pc arms hs plan facts enabled
        some ⟨entry frame s count pc hs q plan facts enabled (variantKeys args.variants) :: facts.keys.map test,
          fun _ => some (facts.rows,propose hs plan facts enabled),
          fun _ => proposeOmissions s f count facts.keys enabled fun src =>
            row frame src f calls count pc arms hs plan facts enabled,by
          intro ok
          obtain ⟨rfl,rfl⟩ := shape
          apply loop_sound (plan := plan) (facts := facts) (enabled := enabled) (calls := calls)
          simpa only [List.all_cons,List.all_map,id_eq,Function.id_comp,loop] using ok⟩
      else if ok : loop frame s f calls count pc arms hs q plan facts (fun _ => true) = true ∨
          loop frame s f calls count pc arms hs q plan facts (available s arms) = true ∨
          hints.refined args f count = true ∧
            loop frame s f calls count pc arms hs q plan facts
              (supported frame s f calls count pc arms hs plan facts).contains = true then
        some ⟨[],fun _ => none,fun _ => [],fun _ => by
          obtain ⟨rfl,rfl⟩ := shape
          obtain ok | ok | ⟨_,ok⟩ := ok <;> exact loop_sound ok⟩
      else none
    else none
  | _,_,_,_ => none

def prologue (frame : Frame D) (s : Source) (f : Language.Function) {args : RegisterTypes}
    (calls : DirectCalls args) (count : Nat) (hints : Hints) :
    (fuel : Nat) → (hs : Homes) → (q : State) → (b : Body) →
    Option (PLift (Dispatcher frame args f s count hs q b)) :=
  fun fuel hs q b => do
    let p ← prepare false frame s f calls count hints none fuel hs q b
    if h : p.tests.all id = true then return ⟨p.finish h⟩ else none

/-- Include the entry signature in the obligations for a register
    interface. Structured entries provide their own holder proof. -/
def registerBatch (frame : Frame D) (s : Source) (f : Language.Function) {args : RegisterTypes}
    (calls : DirectCalls args) (count : Nat) (hints : Hints) (proposal : Option Proposal := none) :
    Option (Batch (WellTyped frame s f (.registers args))) := do
  let p ← prepare true frame s f calls count hints proposal (frame.locals.length * 2 + 2)
    [] (start f.parameters.length) f.body
  return ⟨holdersMatch frame s f args :: p.tests,p.proposal,p.omissions,by
    intro ok
    simp only [List.all_cons,id_eq,Bool.and_eq_true] at ok
    exact ⟨holdersMatch_sound ok.1,.dispatcher .registers (p.finish ok.2)⟩⟩

def pieces (frame : Frame D) (s : Source) (f : Language.Function) {args : RegisterTypes}
    (calls : DirectCalls args) (count : Nat) (hints : Hints) (proposal : Option Proposal := none) : List Bool :=
  match registerBatch frame s f calls count hints proposal with
  | none => [false]
  | some p => p.tests

theorem pieces_sound {calls : DirectCalls args} {hints proposal}
    (ok : (pieces F s f calls count hints proposal).all id = true) : WellTyped F s f (.registers args) := by
  unfold pieces at ok
  split at ok
  · simp at ok
  · next p _ => exact p.finish ok

def check (frame : Frame D) (s : Source) (f : Language.Function) {args : RegisterTypes}
    (calls : DirectCalls args) (count : Nat) (hints : Hints := {}) :=
  holdersMatch frame s f args && (prologue frame s f calls count hints
    (frame.locals.length * 2 + 2) [] (start f.parameters.length) f.body).isSome

theorem sound {calls : DirectCalls args} {hints} (ok : check F s f calls count hints) :
    WellTyped F s f (.registers args) := by
  simp only [check,Bool.and_eq_true,Option.isSome_iff_exists] at ok
  obtain ⟨roots,p,_⟩ := ok
  exact ⟨holdersMatch_sound roots,.dispatcher .registers p.down⟩

end Rust.Coverage.Control
