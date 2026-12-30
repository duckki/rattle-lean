-- Local: Certify an inductive family of loan and place states over the Rattle graph.
module

public import Rust.Proofs.Coverage.LiveSteps
public import Rust.Proofs.Coverage.PlaceGraph
public import Rust.Proofs.Coverage.LoanPaths
public import Std.Data.TreeMap.Basic

@[expose] public section
namespace Rust.Coverage.FlowCheck
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow Rust.Coverage.Origins
open Rattle.Language (Function local_types Local)

variable {s : Source} {f : Function} {p : Modes}
  {g : Graph Step} {names : Names}

structure Node (s : Source) where
  pc : Nat
  mem : Memory s
  places : Store

def start (s : Source) (f : Function) : Node s :=
  ⟨0,.initial s f,entry f.parameters.length⟩

def compatible (names : Names) (j : Nat) (mem : Memory s) (n : Node s) :=
  n.pc == j && Live.compare names.live j mem n.mem

/-- Origins follow one predecessor as a whole. Each local can have
    its own place witness at the same program point, with all paths of
    that local checked together. The scheduled trace is shared. -/
def Covers (names : Names) (j : Nat) (mem : Memory s) (st : Store) (nodes : List (Node s)) :=
  (∃ n ∈ nodes, compatible names j mem n) ∧
  ∀ i, ∃ n ∈ nodes, n.pc = j ∧ (names.watches j i → Agree names i st n.places)

theorem Covers.mono {j m st a b} (h : Covers names j m st (s := s) a) (sub : a ⊆ b) :
    Covers names j m st b := by
  obtain ⟨⟨n,mem,link⟩,places⟩ := h
  refine ⟨⟨n,sub mem,link⟩,fun i => ?_⟩
  obtain ⟨u,hit,ok⟩ := places i
  exact ⟨u,sub hit,ok⟩

def covers (names : Names) (j : Nat) (mem : Memory s) (st : Store) (nodes : List (Node s)) :=
  let candidates := nodes.filter (·.pc == j)
  candidates.any (compatible names j mem) && names.slots.all fun slot =>
    !names.watches j slot.1 || candidates.any fun n => same names slot.1 st n.places

theorem covers_sound {j m st nodes} (ok : covers names j m st (s := s) nodes) :
    Covers names j m st nodes := by
  obtain ⟨found,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨n,mem,link⟩ := List.any_eq_true.mp found
  obtain ⟨inside,atPC⟩ := List.mem_filter.mp mem
  refine ⟨⟨n,inside,link⟩,fun i => ?_⟩
  by_cases needed : names.watches j i ∧ ∃ q, (i,q) ∈ names.slots
  · obtain ⟨live,q,hit⟩ := needed
    have someMatch := List.all_eq_true.mp all (i,q) hit
    simp only [live,Bool.not_true,Bool.false_or] at someMatch
    obtain ⟨u,found,matchAt⟩ := List.any_eq_true.mp someMatch
    obtain ⟨prior,valid⟩ := List.mem_filter.mp found
    exact ⟨u,prior,beq_iff_eq.mp valid,fun _ => same_sound matchAt⟩
  exact ⟨n,inside,beq_iff_eq.mp atPC,fun live q hit => False.elim (needed ⟨live,q,hit⟩)⟩

/-- Only a place that will be used needs an incoming witness. The
    row check establishes that any unobserved local stays unobserved. -/
def Aligned (names : Names) (pc : Nat) (i : Local) (st expected : Store) :=
  names.watches pc i → Named names st ∧ Agree names i st expected

def Names.check (names : Names) (pc : Nat) (xs : List Step) (next : List Nat) :=
  Live.check names.live pc xs next &&
    names.sufficient pc (xs.flatMap Step.events) next

theorem continue_places {pc xs next i st expected out}
    (current : Aligned names pc i st expected)
    (scope : names.sufficient pc (xs.flatMap Step.events) next)
    (checked : run names p expected (xs.flatMap Step.events) = some out) :
    CheckAt (permissions p i) (st i) (uses xs i) ∧
      ∀ j ∈ next, Aligned names j i ((xs.flatMap Step.events).foldl put st) out := by
  by_cases live : names.watches pc i
  · obtain ⟨seen,eq⟩ := current live
    obtain ⟨ok,h⟩ := run_sound seen eq checked
    exact ⟨ok,fun _ _ _ => h⟩
  · obtain ⟨empty,dead⟩ := Names.unused scope live
    refine ⟨?_,fun j mem h => False.elim (dead j mem h)⟩
    rw [uses,empty]
    cases st i <;> trivial

def Row (f : Function) (p : Modes) (g : Graph Step) (names : Names)
    (nodes : List (Node s)) (n : Node s) :=
  ∃ xs next out, g n.pc = some (xs,next) ∧
    names.check n.pc xs next ∧ Follows s f n.mem.env xs ∧ run names p n.places (xs.flatMap Step.events) = some out ∧
    ∀ j ∈ next, Covers names j (xs.foldl Memory.step n.mem) out nodes

def Closed (f : Function) (p : Modes) (g : Graph Step) (names : Names) (nodes : List (Node s)) :=
  ∀ n ∈ nodes, Row f p g names nodes n

variable {nodes : List (Node s)}

theorem Closed.extend (closed : Closed f p g names nodes) {b ys}
    (walk : PrefixOf g b ys) {n : Node s} (mem : n ∈ nodes) (atNode : n.pc = b)
    {env : Environment} (related : Live.Rel s names.live n.pc n.mem.env env)
    (i : Local) {u : Node s} (localMem : u ∈ nodes) (atLocal : u.pc = b)
    {st : Store} (align : Aligned names u.pc i st u.places) :
    ∃ xs, ys <+: xs ∧ Follows s f env xs ∧
      CheckAt (permissions p i) (st i) (uses xs i) := by
  induction walk generalizing n u env st with
  | stop h front =>
    obtain ⟨xs,next,_,atRow,reads,flow,_⟩ := closed n mem
    obtain ⟨_,_,out,atPlaces,scope,_,test,_⟩ := closed u localMem
    rw [atNode,h] at atRow
    rw [atLocal,h] at atPlaces
    cases Option.some.inj atRow
    cases Option.some.inj atPlaces
    exact ⟨_,front,(related.extend (Bool.and_eq_true_iff.mp reads).1 flow).1,
      (continue_places align (Bool.and_eq_true_iff.mp scope).2 test).1⟩
  | @edge b j xs next rest h edge _ ih =>
    obtain ⟨_,_,_,atRow,reads,flow,_,successors⟩ := closed n mem
    obtain ⟨_,_,out,atPlaces,scope,_,test,places⟩ := closed u localMem
    rw [atNode,h] at atRow
    rw [atLocal,h] at atPlaces
    cases Option.some.inj atRow
    cases Option.some.inj atPlaces
    obtain ⟨m,hit,link⟩ := (successors j edge).1
    obtain ⟨v,found,pc,agreed⟩ := (places j edge).2 i
    simp only [compatible,Bool.and_eq_true,beq_iff_eq] at link
    obtain ⟨checked,more⟩ := continue_places align (Bool.and_eq_true_iff.mp scope).2 test
    obtain ⟨safe,deps⟩ := related.extend (Bool.and_eq_true_iff.mp reads).1 flow
    have next := Live.compare_sound link.2
    rw [Memory.advance] at next
    have arrival := next.trans (deps j edge)
    rw [← link.1] at arrival
    have aligned : Aligned names v.pc i ((xs.flatMap Step.events).foldl put st) v.places := by
      intro need
      rw [pc] at need
      obtain ⟨seen,agrees⟩ := more j edge need
      exact ⟨seen,agrees.trans (agreed need)⟩
    obtain ⟨zs,front,legal,localOk⟩ := ih hit link.1 arrival found pc aligned
    refine ⟨xs ++ zs,(List.prefix_append_right_inj _).mpr front,?_,?_⟩
    · rw [follows_append]
      exact ⟨safe,legal⟩
    · have append : uses (xs ++ zs) i = uses xs i ++ uses zs i := by simp [uses,onLocal]
      rw [append,check_append,uses,put_all]
      exact ⟨checked,localOk⟩

theorem Closed.safe {plan : LoanPaths.Plan} (closed : Closed f p (LoanPaths.graph plan s f) names nodes)
    (first : start s f ∈ nodes) (perms : s.permissions = permissions p) : BorrowSafe s f := by
  refine ⟨LoanPaths.graph plan s f,paths_checks ?_ ?_⟩
  · refine ⟨fun i => ∃ n ∈ nodes, n.pc = i,⟨_,first,rfl⟩,?_⟩
    rintro _ ⟨n,mem,rfl⟩
    obtain ⟨xs,next,out,h,_,_,_,edges⟩ := closed n mem
    obtain ⟨r,_,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    refine ⟨_,_,h,r.raw,?_,r.slots,r.last,r.routes,r.returns⟩
    intro j hit
    obtain ⟨m,found,ok⟩ := (edges j hit).1
    exact ⟨m,found,beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1⟩
  intro ys walk
  -- Restrict each witness to the same prefix of the scheduled graph.
  have extend := fun i => closed.extend walk first rfl Live.Rel.refl i first rfl (fun _ => ⟨entry_named _ _,fun _ _ => rfl⟩)
  obtain ⟨_,⟨_,rfl⟩,flow,_⟩ := extend 0
  refine ⟨_,List.prefix_refl _,((follows_append _ _ _ _ _).mp flow).1,fun i _ => ?_⟩
  obtain ⟨_,⟨zs,rfl⟩,_,places⟩ := extend i
  rw [perms]
  simp only [uses,List.flatMap_append,onLocal,List.filter_append,List.map_append] at places
  have ok := ((check_append _ _ _ _).mp places).1
  unfold entry at ok
  generalize decide (i < f.parameters.length) = b at ok ⊢
  cases b <;> exact ok

/-- Keep alternatives separate at a join. In particular the origins from
    two different incoming paths need not be merged into one loan. -/
def offer (names : Names) (mem : Memory s) (st : Store)
    (copy : {u : Memory s // mem.same u})
    (work : List (Node s) × List (Node s)) (j : Nat) :=
  if covers names j mem st work.1 then work else
    let fresh : Node s := ⟨j,copy.val,st⟩
    (fresh :: work.1,fresh :: work.2)

/-- On discovery the successor is exactly the state we just computed.
    Only edges returning to a known node need a finite comparison. -/
theorem compatible_self (names : Names) (j : Nat) (m : Memory s) (st : Store)
    (copy : {u : Memory s // m.same u}) : compatible names j m ⟨j,copy.val,st⟩ := by
  exact Bool.and_eq_true_iff.mpr ⟨by simp,Live.compare_of_same copy.property⟩

abbrev Work (s : Source) := List (Node s) × List (Node s)

def Offers (names : Names) (m : Memory s) (st : Store)
    (before after : Work s) (next : List Nat) :=
  before.1 ⊆ after.1 ∧ before.2 ⊆ after.2 ∧
  (∀ n ∈ after.1, n ∈ before.1 ∨ n ∈ after.2) ∧
  ∀ j ∈ next, Covers names j m st after.1

theorem offered (names : Names) (m : Memory s) (st : Store)
    (copy : {u : Memory s // m.same u}) (w : Work s) (j : Nat) :
    Offers names m st w (offer names m st copy w j) [j] := by
  unfold offer
  split
  · rename_i found
    exact ⟨fun _ h => h,fun _ h => h,fun _ h => .inl h,
      fun _ mem => List.mem_singleton.mp mem ▸ covers_sound found⟩
  · refine ⟨fun _ h => .tail _ h,fun _ h => .tail _ h,?_,?_⟩
    · intro n h
      rcases List.mem_cons.mp h with rfl | h
      · exact .inr (.head _)
      · exact .inl h
    · intro i h
      cases List.mem_singleton.mp h
      exact ⟨⟨_,.head _,compatible_self _ _ _ _ copy⟩,fun _ => ⟨_,.head _,rfl,fun _ _ _ => rfl⟩⟩

theorem offered_all (names : Names) (m : Memory s) (st : Store)
    (copy : {u : Memory s // m.same u}) (w : Work s) (next : List Nat) :
    Offers names m st w (next.foldl (offer names m st copy) w) next := by
  induction next generalizing w with
  | nil => exact ⟨fun _ h => h,fun _ h => h,fun _ h => .inl h,by simp⟩
  | cons j js ih =>
    obtain ⟨keep,queue,new,first⟩ := offered names m st copy w j
    obtain ⟨more,later,added,rest⟩ := ih (offer names m st copy w j)
    refine ⟨fun _ h => more (keep h),fun _ h => later (queue h),?_,?_⟩
    · intro n h
      exact (added n h).elim (fun old => (new n old).imp_right (fun x => later x)) Or.inr
    · intro k h
      rcases List.mem_cons.mp h with rfl | mem
      · exact (first _ (.head _)).mono more
      · exact rest k mem

/-- The final set contains all known nodes. The queue and every newly
    discovered node have a derivation using that same final set. -/
def Completion (f : Function) (p : Modes) (g : Graph Step) (names : Names)
    (known todo : List (Node s)) :=
  ∃ final, known ⊆ final ∧ (∀ n ∈ final, n ∈ known ∨ Row f p g names final n)
    ∧ ∀ n ∈ todo, Row f p g names final n

theorem Completion.step {n : Node s} {xs next out known todo w}
    (atNode : g n.pc = some (xs,next))
    (reads : names.check n.pc xs next)
    (flow : Follows s f n.mem.env xs)
    (checked : run names p n.places (xs.flatMap Step.events) = some out)
    (edges : Offers names (xs.foldl Memory.step n.mem) out (known,todo) w next)
    (ih : Completion f p g names w.1 w.2) :
    Completion f p g names known (n :: todo) := by
  obtain ⟨keep,queue,new,reach⟩ := edges
  obtain ⟨final,subset,added,pending⟩ := ih
  refine ⟨final,fun _ h => subset (keep h),?_,?_⟩
  · intro a mem
    apply (added a mem).elim _ Or.inr
    exact fun h => (new a h).imp_right (pending a)
  · intro a mem
    rcases List.mem_cons.mp mem with rfl | h
    · refine ⟨xs,next,out,atNode,reads,flow,checked,?_⟩
      exact fun j hit => (reach j hit).mono subset
    · exact pending a (queue h)

def certify (f : Function) (p : Modes) (g : Graph Step) (names : Names) :
    Nat → (known todo : List (Node s)) → Option (Derived s (Completion f p g names known todo))
  | _,known,[] => some (.done ⟨known,fun _ h => h,fun _ h => .inl h,by simp⟩)
  | 0,_,_ => none
  | fuel+1,known,n :: todo => do
    match atNode : g n.pc with
    | none => none
    | some (xs,next) =>
      if reads : names.check n.pc xs next then
        match checked : run names p n.places (xs.flatMap Step.events) with
        | none => none
        | some out =>
          let ok ← follows s f n.mem.env n.mem.keys n.mem.seen xs
          let mem := xs.foldl Memory.step n.mem
          -- Reuse the same checked table across all fresh successors.
          let copy := mem.checkpoint (fuel > 512 && fuel % 6 == 0 && !next.isEmpty)
          let w := next.foldl (offer names mem out copy) (known,todo)
          let ih ← certify f p g names fuel w.1 w.2
          return (ok.and ih).map fun h =>
            Completion.step atNode reads h.1 checked (offered_all names mem out copy (known,todo) next) h.2
      else none

/-- Index the proposed masks by sparse program counter. Order and
    balance only affect search time. -/
def Future.index : Nat → List (Nat × Nat) → Future
  | 0,_ | _,[] => .empty
  | depth+1,x :: xs =>
    let entries := x :: xs
    let mid := entries.length / 2
    match entries.drop mid with
    | [] => .empty
    | (j,mask) :: right =>
      .node j mask (index depth (entries.take mid)) (index depth right)

/-- Propagate demand backwards over the *scheduled* rows. In particular
    a synthetic loan end is an event even when there is no source read.
    A missing schedule or an unsuitable bitset falls back to exact joins. -/
def Future.propose (s : Source) (f : Function) (plan : LoanPaths.Plan) :
    Option Future := do
  let rows ← plan.mapM fun (j,xs) => do
    let (_,next) ← s.accesses f j
    let events := xs.flatMap Step.events
    guard (events.all fun e => e.1 < 65536)
    let uses := events.foldl (fun mask e => mask ||| (1 <<< e.1)) (0 : Nat)
    return (j,uses,next)
  -- The graph may obtain an implicit schedule outside the supplied plan.
  -- In that case its events have not contributed to these masks.
  -- Ordered lookup also reduces when the kernel runs the search itself.
  let mut table : Std.TreeMap Nat Nat := .ofList (rows.map fun r => (r.1,0))
  guard (table.contains 0 && rows.all fun r => r.2.2.all table.contains)
  for _ in [:rows.length + 1] do
    let mut changed := false
    for (j,uses,next) in rows do
      let need := next.foldl (fun mask k => mask ||| table.getD k 0) uses
      if need != table.getD j 0 then
        table := table.insert j need
        changed := true
    if !changed then
      let pairs := table.toList.filter (·.2 != 0)
      return index pairs.length pairs
  none

/-- In a partitioned graph, row numbers can be large and sparse.
    Propagate new demands within a sweep so long cleanup paths need
    fewer iterations. Only the checked list is used in the proof. -/
def Live.sweep (rows : List (Nat × List Step × List Nat)) : Live.Table := Id.run do
  let mut table : Std.TreeMap Nat (List Local) Ord.compare := {}
  for _ in [:rows.length + 1] do
    let mut changed := false
    for (j,xs,next) in rows do
      let old := table.getD j []
      let needed := Live.needs xs (next.flatMap fun k => table.getD k [])
      let fresh := (old ++ needed).eraseDups
      if fresh != old then
        changed := true
        table := table.insert j fresh
    if !changed then return rows.map fun r => (r.1,table.getD r.1 [])
  return []

/-- Backward search proposes an invariant. An incomplete iteration
    falls back to exact comparison. Each checked row independently
    validates all demands, including those on back edges. -/
def Live.propose (s : Source) (f : Function) (plan : LoanPaths.Plan) : Live.Table := Id.run do
  let some rows := LoanPaths.rowsOf s f plan | return []
  if rows.length > 128 then return Live.sweep rows
  let mut known := []
  for _ in [:rows.length + 1] do
    let entries := rows.map fun (j,xs,next) =>
      let needed := Live.needs xs (Live.outgoing known next)
      -- Keep discovery order stable across cycles. The unbatched
      -- checker must also be able to reduce this search in the kernel.
      (j,(watched known j ++ needed).eraseDups)
    if entries == known then return known
    known := entries
  return []

/-- The bound limits search. The certificate includes the initial state,
    accounts for every reachable successor, and covers all finite walks. -/
def confirm (s : Source) (f : Function) (p : Modes) (perms : s.permissions = permissions p)
    (fuel : Nat) (plan : LoanPaths.Plan) (compact := false) : Option (Derived s (BorrowSafe s f)) := do
  let graph := LoanPaths.graph plan s f
  let slots := plan.flatMap fun (_,xs) => (xs.flatMap Step.events).map fun e => (e.1,e.2.path)
  let names := Names.index slots (min 12 (Nat.log2 (slots.length / 4)))
  let names := if compact then
      {names with live := Live.propose s f plan, future := Future.propose s f plan}
    else names
  let test ← certify f p graph names fuel [start s f] [start s f]
  return test.map fun valid => by
    obtain ⟨final,initial,rows,pending⟩ := valid
    have closed : Closed f p graph names final :=
      fun n h => (rows n h).elim (pending n) id
    exact closed.safe (initial (.head _)) perms

/-- A plan supplies all path names as well as a candidate loan schedule.
    Every event in every visited row has to be covered by those names. -/
def solutions (s : Source) (f : Function) (fuel : Nat) {α : Type}
    (attempt : LoanPaths.Plan → Option α) : Option α := do
  let plan := LoanPaths.propose s f fuel 0 [] []
  let atJoins := fun (_ : Unit) => do
    let shorter ← LoanPaths.beforeJoins s f fuel plan
    guard (shorter != plan)
    attempt shorter
  let plain := fun (_ : Unit) => do
    let raw := plan.map fun (j,xs) =>
      (j,xs.filter fun step => match step with | .finish .. => false | _ => true)
    guard (raw != plan)
    attempt raw
  attempt plan <|> atJoins () <|> plain () <|>
    (LoanPaths.commonPlan s f fuel plan).bind attempt <|>
    (LoanPaths.commonPlan s f fuel plan true).bind attempt

/-- A row can be reached with several origin environments and place
    states. Use the same per-row search allowance as guided replay.
    Running out of visits leaves the proof open. -/
def visits (rows : Nat) := 32 * rows

def check (s : Source) (f : Function) (p : Modes) (perms : s.permissions = permissions p)
    (fuel : Nat) (proposed : Option LoanPaths.Plan := none) (compact := false) :=
  let attempt := fun plan : LoanPaths.Plan =>
    let budget := max (4 * fuel) (visits (min fuel (plan.length + 1)))
    confirm s f p perms budget plan compact
  match proposed with
  | some plan => attempt plan
  | none => solutions s f fuel attempt

end Rust.Coverage.FlowCheck
