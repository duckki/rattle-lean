-- Local: Find cyclic dispatcher headers and close checked iteration families.
module

public import Rust.Logic.Typing.Function

@[expose] public section
namespace Rust.Coverage.Linear.Loops

open Rattle Rattle.Language Rust.Storage Rust.Storage.Linear
open Rust.References Rust.Transfers Rust.Borrow.Flow Rattle.Sep.Statements
open Rust.Borrow.Places (Event Graph)

variable {D : Declarations}

/-- A finite traversal supplies candidate headers and the region on which
    two cursors must agree. Running out of fuel never certifies an edge. -/
structure Plan where
  nodes : List Nat := []
  heads : List Nat := []

def Plan.enabled (p : Plan) : Bool := !p.heads.isEmpty

def visit (rows : Graph Event) : Nat → List Nat → List (Nat × List Nat) → Plan
  | 0,seen,_ | _,seen,[] => {nodes := seen}
  | fuel+1,seen,(i,ancestors) :: work =>
    if i ∈ ancestors then
      let result := visit rows fuel seen work
      {result with heads := i :: result.heads}
    else if i ∈ seen then visit rows fuel seen work
    else
      let next := ((rows i).map Prod.snd).getD []
      visit rows fuel (i :: seen) ((next.map (·,i :: ancestors)) ++ work)

def plan (s : Source) (f : Language.Function) (fuel : Nat) : Plan :=
  let result := visit (s.accesses f) fuel [] [(0,[])]
  {result with heads := result.heads.map s.arm}

theorem plan_cycle {s : Source} {f : Language.Function} {fuel}
    (on : (plan s f fuel).enabled = true) : ¬ Ranked s f := by
  rintro ⟨rank,decreases⟩
  let valid := fun p : Nat × List Nat =>
    (∃ xs, Reaches (s.accesses f) p.1 xs) ∧ ∀ j ∈ p.2, rank (s.arm p.1) < rank (s.arm j)
  have empty : ∀ n seen work, (∀ p ∈ work, valid p) →
      (visit (s.accesses f) n seen work).heads = [] := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => rfl
    | succ n ih =>
      intro seen work
      cases work with
      | nil => exact fun _ => rfl
      | cons p work =>
        obtain ⟨i,ancestors⟩ := p
        intro paths
        obtain ⟨⟨prior,here⟩,less⟩ := paths _ (.head _)
        have back : i ∉ ancestors := fun h => (Nat.lt_irrefl _) (less _ h)
        rw [visit,ite_eq_right back]
        split
        · exact ih _ _ fun _ h => paths _ (.tail _ h)
        apply ih
        intro p member
        rcases List.mem_append.mp member with child | rest
        · obtain ⟨j,mem,rfl⟩ := List.mem_map.mp child
          cases row : s.accesses f i with
          | none => simp [row] at mem
          | some pair =>
            obtain ⟨xs,js⟩ := pair
            simp only [row,Option.map_some,Option.getD_some] at mem
            have step := decreases i prior xs js here row j mem
            refine ⟨⟨_,.edge here row mem⟩,?_⟩
            intro k h
            rcases List.mem_cons.mp h with rfl | inside
            · exact step
            · exact Nat.lt_trans step (less k inside)
        · exact paths _ (.tail _ rest)
  have ends := empty fuel [] [(0,[])] (by
    intro p h
    cases List.mem_singleton.mp h
    exact ⟨⟨_,.entry⟩,by simp⟩)
  simp [plan,Plan.enabled,ends] at on

def closed (nodes : List Nat) : Option (List Event × List Nat) → Bool
  | none => true
  | some (_,js) => js.all nodes.contains

def agrees (nodes : List Nat) (a b : Cursor) :=
  decide (a.pc = b.pc ∧ a.next = b.next) && a.next.all nodes.contains &&
    nodes.all fun i => decide (a.arm i = b.arm i ∧ a.rows i = b.rows i) && closed nodes (a.rows i)

theorem agrees_sound {nodes a b} (h : agrees nodes a b) : a.Agrees b := by
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at h
  obtain ⟨⟨⟨pc,next⟩,subset⟩,all⟩ := h
  refine ⟨pc,next,nodes,subset,?_⟩
  intro i hi
  obtain ⟨⟨arm,rows⟩,inside⟩ := all i hi
  refine ⟨arm,rows,?_⟩
  intro xs js row
  simpa [row,closed] using inside

/-- The incoming state records only live inputs, the selected dispatcher
    arm and the initialized homes. Names of the homes must agree even
    when we discard their contents. -/
structure Header where
  cursor : Cursor
  arm : Nat
  inputs : List Local
  owner : Local → Local
  filled : Local → Bool
  events : List Event

def Header.state (h : Header) : State where
  live := (h.cursor.pc :: h.inputs).contains
  original := h.inputs.contains
  owner := h.owner
  filled := h.filled
  hidden := fun j => j == h.cursor.pc
  tracing := some h.cursor
  links := fun i path =>
    if i = h.cursor.pc ∧ path = [] then some (.number .u32 h.arm) else none
  possible := fun i => if i = h.cursor.pc then some [.int .u32 (.pos h.arm)] else none

def Header.accepts (h : Header) (nodes : List Nat) (hs : Homes) (q : State)
    (xs : List Event) : Bool :=
  let pc := h.cursor.pc
  decide (q.links pc [] = some (.number .u32 h.arm) ∧ q.pending = [] ∧
    q.possible pc = some [.int .u32 (.pos h.arm)] ∧ xs = h.events) &&
    q.live pc && q.hidden pc && h.inputs.all (fun i => q.live i && q.original i) &&
    hs.all (fun home => (!h.filled home.1 || q.filled home.1) && q.owner home.1 == h.owner home.1) &&
    q.tracing.any (agrees nodes · h.cursor)

theorem Header.use {h : Header} {nodes hs q xs} {F : Frame D} {args : RegisterTypes}
    {n edge b}
    (ok : h.accepts nodes (hs ++ variantKeys args.variants) q xs)
    (step : Segment F args n edge hs h.state h.events b) : Segment F args n edge hs q xs b := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq,
    Option.any_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨number,clear,possible,rfl⟩,live⟩,hidden⟩,regs⟩,slots⟩,a,hit,same⟩ := ok
  refine .weaken clear hit rfl (agrees_sound same) (.inl rfl) ?_ ?_ step
  · simpa [state]
  refine ⟨?_,?_,⟨rfl,rfl⟩,rfl,by simp [state],?_,?_⟩
  · intro i enabled
    change (h.cursor.pc :: h.inputs).contains i = true at enabled
    refine ⟨?_,fun seen => (regs _ (List.contains_iff_mem.mp seen)).2⟩
    rcases List.mem_cons.mp (List.contains_iff_mem.mp enabled) with rfl | there
    · exact live
    · exact (regs _ there).1
  · intro home mem
    obtain ⟨ready,owner⟩ := slots _ mem
    refine ⟨fun initialized => ?_,owner,fun _ _ _ _ => trivial⟩
    simpa [show h.filled home.1 = true from initialized] using ready
  · intro i path link hit
    simp only [state] at hit
    split at hit <;> try contradiction
    next eq =>
      obtain ⟨rfl,rfl⟩ := eq
      cases Option.some.inj hit
      simp [State.suppliesLink,Link.accepts,number,state,Link.supported]
  · intro i vs hit
    simp only [state] at hit
    split at hit <;> try contradiction
    next eq =>
      subst i
      cases Option.some.inj hit
      exact ⟨by simp [state],_,possible,fun _ m => m⟩

abbrev Relation := State → List Event → Prop

abbrev Check (r : Relation) :=
  (q : State) → (xs : List Event) → Option (PLift (r q xs))

/-- One dispatcher step is an arbitrary structured segment, with its own
    storage scopes and exits. The loop supplies just the back edge. -/
structure Region (D : Declarations) where
  frame : Frame D
  args : RegisterTypes
  n : Nat
  edge : Edge
  hs : Homes
  body : Body
  nodes : List Nat
  header : Header

def Region.step (r : Region D) (post : Relation) : Relation :=
  fun q xs => Segment r.frame r.args r.n (r.edge.enter post) r.hs q xs r.body

abbrev Region.back (r : Region D) : Relation :=
  fun q xs => r.header.accepts r.nodes (r.hs ++ variantKeys r.args.variants) q xs = true

/-- A bounded search can find an unbounded cycle. The bound limits the
    distance between visits to a header, never the number of iterations. -/
def Region.untilHeader (r : Region D) : Nat → Relation
  | 0 => r.back
  | k+1 => fun q xs => r.back q xs ∨ r.step (r.untilHeader k) q xs

abbrev Region.Run (r : Region D) :=
  (post : Relation) → Check post → Check (r.step post)

def Region.scan (r : Region D) (run : r.Run) : (fuel : Nat) → Check (r.untilHeader fuel)
  | 0,q,xs => if ok : r.back q xs then some ⟨ok⟩ else none
  | k+1,q,xs => do
    if ok : r.back q xs then return ⟨Or.inl ok⟩
    let step ← run _ (r.scan run k) q xs
    return ⟨Or.inr step.down⟩

/-- Index zero names the shared header. The remaining indices are
    justified by certified paths to that header or to real exits. -/
def Region.family (r : Region D) : Nat → Relation
  | 0 => r.back
  | k+1 => r.step (r.untilHeader k)

theorem Region.resume (r : Region D) {k q xs} (hit : r.untilHeader k q xs) :
    ∃ i, r.family i q xs := by
  cases k with
  | zero => exact ⟨0,hit⟩
  | succ k =>
    rcases hit with back | more
    · exact ⟨0,back⟩
    · exact ⟨k+1,more⟩

theorem Region.close (r : Region D) {q xs k tail} (enabled : r.edge.cycles = true)
    (seed : r.back q xs)
    (body : r.step (r.untilHeader k) r.header.state r.header.events) :
    Segment r.frame r.args r.n r.edge r.hs q xs (.loop r.body ⨾ tail) := by
  refine .cycle r.family (fun i => r.untilHeader (match i with | 0 => k | j+1 => j))
    enabled ⟨0,seed⟩ ?_ (fun _ _ _ hit => r.resume hit)
  intro i s ys h
  cases i with
  | zero => exact Header.use h body
  | succ j => exact h

def candidate (p : Plan) (n : Nat) (q : State) (xs : List Event) : Option Header := do
  let cursor ← q.tracing
  let some (.number .u32 arm) := q.links cursor.pc [] | none
  guard (p.heads.contains arm && q.pending.isEmpty && q.hidden cursor.pc)
  let inputs := (List.range n).filter fun i => q.live i && q.original i
  return ⟨cursor,arm,inputs,q.owner,q.filled,xs⟩

def Region.prove (r : Region D) (run : r.Run) (enabled : r.edge.cycles = true)
    (q : State) (xs : List Event) (tail : Body) :
    Option (PLift (Segment r.frame r.args r.n r.edge r.hs q xs (.loop r.body ⨾ tail))) := do
  if seed : r.back q xs then
    let body ← run _ (r.scan run r.nodes.length) r.header.state r.header.events
    return ⟨r.close enabled seed body.down⟩
  else none

end Rust.Coverage.Linear.Loops
