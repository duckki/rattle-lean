-- Local: Independently checkable pieces of a cyclic flow certificate.
module

public import Rust.Proofs.Coverage.GraphReplay

@[expose] public section
namespace Rust.Coverage.FlowCheck.Replay.Indexed
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow Rust.Coverage.Origins
open Rattle.Language (Function)

/-- The proposer supplies an index for large graphs. Neither its shape
    nor the completeness of the original traversal is trusted. -/
inductive Index (α : Type) where
  | leaf (x : α)
  | fork (pivot : Nat) (lo hi : Index α)

def Index.get {α} (i : Nat) : Index α → α
  | .leaf x => x
  | .fork k lo hi => if i < k then lo.get i else hi.get i

inductive Destination where
  | fresh (id : Nat)
  | join (ids : List Nat)

structure Visit where
  pc : Nat
  history : List Nat
  edges : List (Nat × Destination)
  cut : Option Snapshot

/-- A proposed lending permission records its exact owner, path and key.
    The permission is independent of the incoming state, so every visit
    can reuse its proof. The ordinary check still handles a cache miss. -/
abbrev Grants := List (Nat × Path × Rattle.Typing.Key)

def memo (p : Modes) (grants : Grants) : Modes := fun i path =>
  {p i path with exclusive := fun k =>
    grants.contains (i,path,k) || (p i path).exclusive k}

def requests (p : Modes) (grants : Grants) :=
  grants.map fun (i,path,k) => (p i path).lend k

theorem memo_permissions {p : Modes} {grants : Grants}
    (ok : (requests p grants).all id) : permissions (memo p grants) = permissions p := by
  funext i path
  have lend : (memo p grants i path).lend = (p i path).lend := by
    funext k
    by_cases h : (i,path,k) ∈ grants
    · have granted : (p i path).lend k = true :=
        List.all_eq_true.mp ok _ (List.mem_map.mpr ⟨_,h,rfl⟩)
      rw [granted]
      simp [AccessMode.lend,memo,h]
    · simp [AccessMode.lend,memo,h]
  simp only [permissions,lend]
  rfl

structure Witness where
  size : Nat
  visits : Index Visit
  schedule : Index (List Step)
  representative : Index Nat
  grants : Grants

namespace Witness

def visit (w : Witness) (i : Nat) := w.visits.get i
def code (w : Witness) (i : Nat) := w.schedule.get (w.visit i).pc

/-- Incoming states are reconstructed from a path proposed by search.
    An outgoing edge to a fresh node checks its entire path against the
    predecessor's path. A memory checkpoint is checked at its producer. -/
def memory (w : Witness) (s : Source) (f : Function) : List Nat → Memory s
  | [] => .initial s f
  | i :: rest => resume ((w.code i).foldl Memory.step (w.memory s f rest)) (w.visit i).cut

def places (w : Witness) (f : Function) : List Nat → Store
  | [] => entry f.parameters.length
  | i :: rest => ((w.code i).flatMap Step.events).foldl put (w.places f rest)

def node (w : Witness) (s : Source) (f : Function) (i : Nat) : Node s :=
  let v := w.visit i
  ⟨v.pc,w.memory s f v.history,w.places f v.history⟩

def nodes (w : Witness) (s : Source) (f : Function) :=
  (List.range w.size).map (w.node s f)

variable {w : Witness} {s : Source} {f : Function} {i : Nat} {names : Names}

theorem mem (h : i < w.size) : w.node s f i ∈ w.nodes s f :=
  List.mem_map.mpr ⟨_,List.mem_range.mpr h,rfl⟩

/-- Each successor's checked demand mask bounds the locals whose
    place histories may be observed. Iterate over the set bits once
    instead of visiting every path in the graph at every join. -/
def demanded (mask : Nat) : List Nat :=
  (List.range (mask.log2 + 1)).filter mask.testBit

theorem mem_demanded {mask i : Nat} (live : mask.testBit i) : i ∈ demanded mask := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_,live⟩
  apply Nat.lt_of_not_ge
  intro h
  have small : mask < 2 ^ i :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) h)
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow small).symm.trans live)

def joins (names : Names) (j : Nat) (m : Memory s) (st : Store) (ns : List (Node s)) :=
  match names.future with
  | none => covers names j m st ns
  | some future =>
    let candidates := ns.filter (fun n : Node s => n.pc == j)
    candidates.any (compatible names j m) &&
      (demanded (future.get j)).all fun i => candidates.any fun n => same names i st n.places

theorem joins_sound {j : Nat} {m : Memory s} {st ns} (ok : joins names j m st ns) :
    Covers names j m st ns := by
  unfold joins at ok
  cases h : names.future with
  | none =>
    rw [h] at ok
    exact covers_sound ok
  | some future =>
    rw [h] at ok
    obtain ⟨origins,all⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨n,found,comp⟩ := List.any_eq_true.mp origins
    obtain ⟨inside,pc⟩ := List.mem_filter.mp found
    refine ⟨⟨_,inside,comp⟩,fun i => ?_⟩
    by_cases live : names.watches j i
    · have bit : (future.get j).testBit i := by simpa [Names.watches,h] using live
      obtain ⟨v,hit,matchAt⟩ := List.any_eq_true.mp (List.all_eq_true.mp all i (mem_demanded bit))
      obtain ⟨prior,valid⟩ := List.mem_filter.mp hit
      exact ⟨v,prior,beq_iff_eq.mp valid,fun _ => same_sound matchAt⟩
    · exact ⟨_,inside,beq_iff_eq.mp pc,fun h => False.elim (live h)⟩

private theorem foldl_put_untouched (slot : Nat) (st : Store) (xs : List Event)
    (untouched : slot ∉ xs.map Prod.fst) : (xs.foldl put st) slot = st slot := by
  induction xs generalizing st with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at untouched
    rw [List.foldl_cons,ih _ untouched.2]
    simp [put,untouched.1]

def affectedLocals (w : Witness) (history : List Nat) : List Nat :=
  history.flatMap fun i => ((w.code i).flatMap Step.events).map Prod.fst

private theorem places_untouched (recent past : List Nat) (slot : Nat)
    (untouched : slot ∉ w.affectedLocals recent) :
    w.places f (recent ++ past) slot = w.places f past slot := by
  induction recent with
  | nil => rfl
  | cons i rest ih =>
    simp only [affectedLocals,List.flatMap_cons,List.mem_append,not_or] at untouched
    rw [List.cons_append,places,foldl_put_untouched _ _ _ untouched.1]
    exact ih untouched.2

/-- Histories list visits newest first. A suffix identifies a common
    incoming place state. Only events in the intervening visits can
    affect agreement with that state. -/
def changedSince (w : Witness) (i k : Nat) : Option (List Nat) :=
  let later := i :: (w.visit i).history
  let earlier := (w.visit k).history
  let n := later.length - earlier.length
  if later.drop n == earlier then some (w.affectedLocals (later.take n)) else none

private theorem same_unchanged {k slot changed}
    (found : w.changedSince i k = some changed) (untouched : slot ∉ changed) :
    same names slot (after (w.node s f i) (w.code i)) (w.node s f k).places = true := by
  simp only [changedSince] at found
  split at found
  · rename_i suffix
    have samePast := (List.take_append_drop
      ((i :: (w.visit i).history).length - (w.visit k).history.length)
      (i :: (w.visit i).history)).symm
    rw [beq_iff_eq.mp suffix] at samePast
    rw [← Option.some.inj found] at untouched
    have place := places_untouched (w := w) (f := f) _ (w.visit k).history slot untouched
    rw [← samePast] at place
    change (after (w.node s f i) (w.code i)) slot = (w.node s f k).places slot at place
    apply List.all_eq_true.mpr
    rintro ⟨localId,path⟩ _
    by_cases e : slot = localId
    · subst localId
      simp [observe,place]
    · simp only [bne_iff_ne.mpr e,Bool.true_or]
  · contradiction

/-- The first candidate with a shared past already supplies the locals
    untouched since that past. Check the remaining demands across all candidates. -/
def joinDemand (w : Witness) (i : Nat) (candidates : List Nat) (mask : Nat) : List Nat :=
  match candidates.findSome? (w.changedSince i) with
  | none => demanded mask
  | some changed => (demanded mask).filter (changed.contains ·)

private theorem joinDemand_eq (candidates : List Nat) (mask : Nat) :
    ((w.joinDemand i candidates mask).all fun slot => candidates.any fun k =>
      same names slot (after (w.node s f i) (w.code i)) (w.node s f k).places) =
    ((demanded mask).all fun slot => candidates.any fun k =>
      same names slot (after (w.node s f i) (w.code i)) (w.node s f k).places) := by
  unfold joinDemand
  split
  · rfl
  · rename_i changed found
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,List.mem_filter]
    constructor
    · intro tests slot watched
      by_cases changedHere : slot ∈ changed
      · exact tests slot ⟨watched,List.contains_iff_mem.mpr changedHere⟩
      · obtain ⟨prior,k,suffix,eq,hit,_⟩ := List.findSome?_eq_some_iff.mp found
        exact List.any_eq_true.mpr ⟨k,by simp [eq],same_unchanged hit changedHere⟩
    · exact fun tests slot inside => tests slot inside.1

def acceptJoin (w : Witness) (s : Source) (f : Function) (names : Names)
    (i j : Nat) (ks : List Nat) : Bool :=
  let n := w.node s f i
  let xs := w.code i
  let mem := xs.foldl Memory.step n.mem
  let st := after n xs
  match names.future with
  | none => covers names j mem st (ks.map (w.node s f))
  | some future =>
    let candidates := ks.filter fun k => (w.visit k).pc == j
    candidates.any (fun k => compatible names j mem (w.node s f k)) &&
      (w.joinDemand i candidates (future.get j)).all fun slot =>
        candidates.any fun k => same names slot st (w.node s f k).places

private theorem acceptJoin_eq (ks : List Nat) (j : Nat) :
    acceptJoin w s f names i j ks =
      joins names j ((w.code i).foldl Memory.step (w.node s f i).mem)
        (after (w.node s f i) (w.code i)) (ks.map (w.node s f)) := by
  cases h : names.future <;>
    simp only [acceptJoin,joins,h,joinDemand_eq,List.filter_map,List.any_map] <;> rfl

def accept (w : Witness) (s : Source) (f : Function) (names : Names) (i j : Nat) :
    Destination → Bool
  | .fresh k =>
    decide (k < w.size) && (w.visit k).pc == j &&
      (w.visit k).history == i :: (w.visit i).history
  | .join ks =>
    ks.all (· < w.size) && acceptJoin w s f names i j ks

theorem accept_sound {j : Nat} {dest : Destination}
    (same : agrees ((w.code i).foldl Memory.step (w.node s f i).mem) (w.visit i).cut)
    (ok : w.accept s f names i j dest) :
    Covers names j ((w.code i).foldl Memory.step (w.node s f i).mem)
      (after (w.node s f i) (w.code i)) (w.nodes s f) := by
  cases dest with
  | join ks =>
    obtain ⟨bounds,covered⟩ := Bool.and_eq_true_iff.mp ok
    rw [acceptJoin_eq] at covered
    apply (joins_sound covered).mono
    intro n h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    exact mem (of_decide_eq_true (List.all_eq_true.mp bounds k hk))
  | fresh k =>
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨⟨h,pc⟩,path⟩ := ok
    have here : w.node s f k ∈ w.nodes s f := mem h
    unfold node at here
    simp only [pc,path,memory,places] at here
    exact ⟨⟨_,here,Bool.and_eq_true_iff.mpr ⟨by simp,Live.compare_of_same (agrees_sound same)⟩⟩,
      fun _ => ⟨_,here,rfl,fun _ _ _ => rfl⟩⟩

end Witness

structure Context where
  src : Source
  fn : Function
  modes : Modes
  plan : LoanPaths.Plan
  bounds : List Nat
  names : Names

/-- The schedule, source row and required reads depend only on the
    program point. Every visit either checks these directly or names
    the same checked representative, with the same successors. -/
def atPoint (c : Context) (w : Witness) (pc : Nat) (next : List Nat) : Bool :=
  let xs := w.schedule.get pc
  decide (LoanPaths.graph c.plan c.src c.fn pc = some (xs,next)) &&
    c.names.check pc xs next

def point (c : Context) (w : Witness) (i : Nat) : Bool :=
  let v := w.visit i
  let ref := w.representative.get v.pc
  if i == ref then atPoint c w v.pc (v.edges.map Prod.fst)
  else decide (ref < w.size) && (w.visit ref).pc == v.pc &&
    (w.visit ref).edges.map Prod.fst == v.edges.map Prod.fst

theorem point_sound {c : Context} {w : Witness} {i : Nat}
    (all : ∀ j, j < w.size → point c w j)
    (h : point c w i) : atPoint c w (w.visit i).pc ((w.visit i).edges.map Prod.fst) := by
  simp only [point,beq_iff_eq] at h
  split at h
  · exact h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨lt,pc⟩,next⟩ := h
  have verified := all _ lt
  simpa only [point,pc,next,beq_self_eq_true,ite_true] using verified

def approvals (input : Option Context) (w : Witness) :=
  (input.map fun c => requests c.modes w.grants).getD [false]

def check (c : Context) (w : Witness) (i : Nat) : Bool :=
  let n := w.node c.src c.fn i
  let v := w.visit i
  let xs := w.code i
  point c w i &&
  (run c.names (memo c.modes w.grants) n.places (xs.flatMap Step.events)).isSome &&
  (follows c.src c.fn n.mem.env n.mem.keys n.mem.seen xs).any (fun d => d.inputs.all c.bounds.contains) &&
  agrees (xs.foldl Memory.step n.mem) v.cut &&
  v.edges.all (fun e => w.accept c.src c.fn c.names i e.1 e.2)

theorem row {c : Context} {w : Witness} {i : Nat}
    (out : ∀ j ∈ c.bounds, c.src.outlivesResult j)
    (all : ∀ j, j < w.size → check c w j) (ok : check c w i) :
    Row c.fn (memo c.modes w.grants) (LoanPaths.graph c.plan c.src c.fn) c.names
      (w.nodes c.src c.fn) (w.node c.src c.fn i) := by
  simp only [check,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨⟨⟨⟨here,places⟩,d,_,limits⟩,same⟩,edges⟩ := ok
  have valid : ∀ j, j < w.size → point c w j := by
    intro j lt
    have checked := all j lt
    simp only [check,Bool.and_eq_true] at checked
    exact checked.1.1.1.1
  have test := point_sound valid here
  simp only [atPoint,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨graph,reads⟩ := test
  have flow := d.proof fun j h => out j (List.contains_iff_mem.mp (List.all_eq_true.mp limits j h))
  refine ⟨_,_,_,graph,reads,flow,run_after places,?_⟩
  intro j h
  obtain ⟨e,hit,rfl⟩ := List.mem_map.mp h
  exact Witness.accept_sound same (List.all_eq_true.mp edges e hit)

def batch (input : Option Context) (w : Witness) (first width : Nat) : Bool :=
  input.any fun c => (List.range width).all fun offset => check c w (first + offset)

def CheckedFrom (input : Option Context) (w : Witness) (first : Nat) :=
  ∀ i, first ≤ i → i < w.size → (input.any fun c => check c w i) = true

variable {input : Option Context} {w : Witness}

theorem done (first : Nat) (endOfTable : w.size ≤ first) : CheckedFrom input w first :=
  fun _ h lt => False.elim (Nat.not_lt_of_ge (Nat.le_trans endOfTable h) lt)

theorem batchAt (first width : Nat) (head : batch input w first width)
    (rest : CheckedFrom input w (first + width)) : CheckedFrom input w first := by
  intro i le lt
  by_cases h : first + width ≤ i
  · exact rest i h lt
  simp only [batch,Option.any_eq_true] at head
  obtain ⟨c,rfl,ok⟩ := head
  have atIndex := List.all_eq_true.mp ok (i - first) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le le] at atIndex
  exact atIndex

def starts (w : Witness) : Bool :=
  decide (0 < w.size) && (w.visit 0).pc == 0 && (w.visit 0).history.isEmpty

theorem sound {c : Context} (perms : c.src.permissions = permissions c.modes)
    (out : ∀ j ∈ c.bounds, c.src.outlivesResult j)
    (valid : (approvals (some c) w).all id) (initial : starts w)
    (ok : CheckedFrom (some c) w 0) : BorrowSafe c.src c.fn := by
  have closed : Closed c.fn (memo c.modes w.grants)
      (LoanPaths.graph c.plan c.src c.fn) c.names (w.nodes c.src c.fn) := by
    intro n h
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp h
    exact row out (fun j => ok j (Nat.zero_le _)) (ok i (Nat.zero_le _) (List.mem_range.mp inside))
  apply closed.safe _ (perms.trans (memo_permissions valid).symm)
  simp only [starts,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.isEmpty_iff] at initial
  obtain ⟨⟨lt,pc⟩,history⟩ := initial
  have here : w.node c.src c.fn 0 ∈ w.nodes c.src c.fn := Witness.mem lt
  unfold Witness.node at here
  simp only [pc,history,Witness.memory,Witness.places] at here
  exact here

end Rust.Coverage.FlowCheck.Replay.Indexed
