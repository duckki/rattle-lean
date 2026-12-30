-- Local: Batch kernel checks for cyclic loan and place certificates.
module

public import Rust.Proofs.Coverage.FlowGraph

@[expose] public section
namespace Rust.Coverage.FlowCheck.Replay
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow Rust.Coverage.Origins
open Rattle.Language (Function)
open Rattle.Typing (Key)

variable {s : Source} {f : Function} {p : Modes}
  {g : Graph Step} {names : Names}

/-- A nonempty list suggests previous nodes for a join. An empty list
    puts a new node on the worklist. Each row must list all successors
    in order, and every proposed join must pass the coverage test. -/
abbrev Edges := List (Nat × List Nat)

abbrev Steps := List (Edges × Option Snapshot)

/-- The guide is untrusted. Liveness must cover future observations,
    join witnesses must cover every incoming edge, and the path index
    must include each access at its actual local. -/
structure Guide where
  steps : Steps
  live : Live.Table := []
  paths : Option Names.Buckets := none
  future : Option Future := none

def Guide.length (g : Guide) := g.steps.length

def resume (m : Memory s) : Option Snapshot → Memory s
  | none => m
  | some u => u.memory s

def agrees (m : Memory s) : Option Snapshot → Bool
  | none => true
  | some u => m.same (u.memory s)

theorem agrees_sound {m : Memory s} {u : Option Snapshot} (h : agrees m u) :
    m.same (resume m u) = true := by
  cases u with
  | none => simp [resume,Memory.same,sameOrigin_iff]
  | some => exact h


def extend (m : Memory s) (st : Store) (w : Work s) (edge : Nat × List Nat) : Work s :=
  if edge.2.isEmpty then
    let n : Node s := ⟨edge.1,m,st⟩
    (n :: w.1,n :: w.2)
  else w

def selected (known : List (Node s)) (hits : List Nat) :=
  hits.filterMap fun i => known[i]?

def accept (names : Names) (m : Memory s) (st : Store) (known : List (Node s))
    (edge : Nat × List Nat) :=
  edge.2.isEmpty || covers names edge.1 m st (selected known edge.2)

theorem offered {m copy : Memory s} (same : m.same copy = true) {st : Store} {base : List (Node s)} {edges : Edges}
    (ok : edges.all (accept names m st base)) (w : Work s) (sub : base ⊆ w.1) :
    Offers names m st w (edges.foldl (extend copy st) w) (edges.map Prod.fst) := by
  induction edges generalizing w with
  | nil => exact ⟨fun _ h => h,fun _ h => h,fun _ h => .inl h,by simp⟩
  | cons e es ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨head,tail⟩ := ok
    have first : Offers names m st w (extend copy st w e) [e.1] := by
      unfold extend
      split
      · refine ⟨fun _ h => .tail _ h,fun _ h => .tail _ h,?_,?_⟩
        · intro n h
          rcases List.mem_cons.mp h with rfl | h
          · exact .inr (.head _)
          · exact .inl h
        · intro i h
          cases List.mem_singleton.mp h
          exact ⟨⟨_,.head _,Bool.and_eq_true_iff.mpr ⟨by simp,Live.compare_of_same same⟩⟩,
            fun _ => ⟨_,.head _,rfl,fun _ _ _ => rfl⟩⟩
      · rename_i skip
        have valid := covers_sound ((Bool.or_eq_true_iff.mp head).resolve_left skip)
        refine ⟨fun _ h => h,fun _ h => h,fun _ h => .inl h,?_⟩
        intro j h
        cases List.mem_singleton.mp h
        apply valid.mono
        intro n found
        obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp found
        exact sub (List.mem_of_getElem? hit)
    obtain ⟨keep,queue,new,reach⟩ := first
    obtain ⟨more,later,added,rest⟩ := ih tail (extend copy st w e) (fun _ h => keep (sub h))
    refine ⟨fun _ h => more (keep h),fun _ h => later (queue h),?_,?_⟩
    · intro n h
      exact (added n h).elim (fun old => (new n old).imp_right (fun x => later x)) Or.inr
    · intro k h
      rcases List.mem_cons.mp h with rfl | mem
      · exact (reach _ (.head _)).mono more
      · exact rest k mem

def after (n : Node s) (xs : List Step) := (xs.flatMap Step.events).foldl put n.places

theorem run_after {n : Node s} {xs : List Step}
    (ok : (run names p n.places (xs.flatMap Step.events)).isSome) :
    run names p n.places (xs.flatMap Step.events) = some (after n xs) := by
  unfold after
  generalize n.places = st at *
  generalize xs.flatMap Step.events = es at *
  induction es generalizing st with
  | nil => rfl
  | cons e es ih =>
    rw [run] at ok ⊢
    split at ok <;> rename_i h
    · rw [ite_eq_left h,List.foldl_cons]
      exact ih _ ok
    · contradiction

def check (f : Function) (p : Modes) (g : Graph Step) (names : Names) (bounds : List Nat)
    (known : List (Node s)) (n : Node s) (xs : List Step) (edges : Edges) (u : Option Snapshot) : Bool :=
  decide (g n.pc = some (xs,edges.map Prod.fst)) &&
  names.check n.pc xs (edges.map Prod.fst) &&
  (run names p n.places (xs.flatMap Step.events)).isSome &&
  (follows s f n.mem.env n.mem.keys n.mem.seen xs).any (fun d => d.inputs.all bounds.contains) &&
  agrees (xs.foldl Memory.step n.mem) u &&
  edges.all (accept names (xs.foldl Memory.step n.mem) (after n xs) known)

def advance (w : Work s) (n : Node s) (xs : List Step) (edges : Edges) (u : Option Snapshot) :=
  edges.foldl (extend (resume (xs.foldl Memory.step n.mem) u) (after n xs)) w

/-- A later test can reconstruct its incoming state without repeating
    the earlier tests. A truncated or overlong guide fails at the end. -/
def pieces (f : Function) (p : Modes) (plan : LoanPaths.Plan) (g : Graph Step) (names : Names)
    (bounds : List Nat) : Steps → (known todo : List (Node s)) → List Bool
  | [],_,todo => [todo.isEmpty]
  | _ :: _,_,[] => [false]
  | (edges,u) :: guide,known,n :: todo =>
    let xs := (plan.lookup n.pc).getD []
    let w := advance (known,todo) n xs edges u
    check f p g names bounds known n xs edges u :: pieces f p plan g names bounds guide w.1 w.2

theorem pieces_sound {bounds plan guide known todo}
    (out : ∀ i ∈ bounds, s.outlivesResult i)
    (ok : (pieces f p plan g names bounds guide known todo).all id = true) :
    Completion (s := s) f p g names known todo := by
  induction guide generalizing known todo with
  | nil =>
    cases todo with
    | nil => exact ⟨known,fun _ h => h,fun _ h => .inl h,by simp⟩
    | cons => contradiction
  | cons item guide ih =>
    obtain ⟨edges,u⟩ := item
    cases todo with
    | nil => contradiction
    | cons n todo =>
      rw [pieces,List.all_cons,Bool.and_eq_true] at ok
      obtain ⟨head,tail⟩ := ok
      simp only [id_eq,check,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at head
      obtain ⟨⟨⟨⟨⟨row,reads⟩,places⟩,d,_,limits⟩,same⟩,joins⟩ := head
      have flow := d.proof fun i h => out i (List.contains_iff_mem.mp (List.all_eq_true.mp limits i h))
      exact Completion.step row reads flow (run_after places)
        (offered (agrees_sound same) joins (known,todo) (fun _ h => h)) (ih tail)

/-- Caching the tree avoids reindexing every step for each batch.
    Membership is checked in the kernel on each use. -/
def buckets (plan : LoanPaths.Plan) :=
  let slots := plan.flatMap fun (_,xs) => (xs.flatMap Step.events).map fun e => (e.1,e.2.path)
  Names.divide 0 (min 12 (Nat.log2 (slots.length / 4))) slots

def Guide.placeIndex (guide : Guide) (plan : LoanPaths.Plan) : Names :=
  {Names.ofBuckets (guide.paths.getD (buckets plan)) with live := guide.live, future := guide.future}

def tests (s : Source) (f : Function) (p : Modes) (plan : LoanPaths.Plan)
    (bounds : List Nat) (guide : Guide) :=
  pieces f p plan (LoanPaths.graph plan s f) (guide.placeIndex plan) bounds guide.steps [start s f] [start s f]

theorem sound {plan bounds guide} (perms : s.permissions = permissions p)
    (out : ∀ i ∈ bounds, s.outlivesResult i)
    (ok : (tests s f p plan bounds guide).all id = true) : BorrowSafe s f := by
  obtain ⟨final,initial,rows,pending⟩ := pieces_sound out ok
  have closed : Closed f p (LoanPaths.graph plan s f) (guide.placeIndex plan) final :=
    fun n h => (rows n h).elim (pending n) id
  exact closed.safe (initial (.head _)) perms

/-- Search only. Prefer a single predecessor when it covers every
    local. Otherwise discard witnesses that add no coverage. -/
def witnesses (names : Names) (j : Nat) (mem : Memory s) (st : Store)
    (known : List (Node s)) : List Nat := Id.run do
  let candidates := known.zipIdx.filter fun (v,_) => v.pc == j
  for (v,i) in candidates.reverse do
    if covers names j mem st [v] then return [i]
  if !covers names j mem st (candidates.map Prod.fst) then return []
  let mut keep := candidates
  for (_,idx) in candidates do
    let rest := keep.filter (·.2 != idx)
    if covers names j mem st (rest.map Prod.fst) then keep := rest
  return keep.map Prod.snd

def propose (s : Source) (f : Function) (plan : LoanPaths.Plan) (fuel : Nat)
    (stride := 4) (compact := false) : Guide := Id.run do
  let live := if compact then Live.propose s f plan else []
  let tree := buckets plan
  let future := Future.propose s f plan
  let names := {Names.ofBuckets tree with live, future}
  let g := LoanPaths.graph plan s f
  let mut known := [start s f]
  let mut todo := known
  let mut depths := [0]
  let mut hints := []
  for _ in [:fuel] do
    let n :: rest := todo | break
    let d :: ds := depths | break
    let some (xs,next) := g n.pc | break
    let mem := xs.foldl Memory.step n.mem
    let st := after n xs
    let edges := next.map fun j => (j,witnesses names j mem st known)
    let fresh := edges.countP (·.2.isEmpty)
    let cut := if stride != 0 && fresh > 0 && d + 1 ≥ stride then some (Snapshot.capture mem) else none
    hints := (edges,cut) :: hints
    depths := List.replicate fresh (if cut.isSome then 0 else d+1) ++ ds
    let work := advance (known,rest) n xs edges cut
    known := work.1
    todo := work.2
  return ⟨hints.reverse,live,some tree,future⟩

end Rust.Coverage.FlowCheck.Replay
