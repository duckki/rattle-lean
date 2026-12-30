-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rust.Proofs.Coverage.Local

@[expose] public section
namespace Rust.Borrow.Places

open Rattle.Typing

-- Sharing a new loan after a join records its key once. Joining after
-- sharing records it twice. Track membership rather than list equality.
private def UnionOf (out xs ys : List Key) : Prop :=
  ∀ k, k ∈ out ↔ k ∈ xs ∨ k ∈ ys

private theorem UnionOf.empty {out xs ys : List Key} (h : UnionOf out xs ys)
    : out = [] ↔ xs = [] ∧ ys = [] := by
  simp only [List.eq_nil_iff_forall_not_mem, h _, not_or, forall_and]

private theorem UnionOf.erase {out xs ys : List Key} (h : UnionOf out xs ys) (k : Key)
    : UnionOf (out.filter (· != k)) (xs.filter (· != k)) (ys.filter (· != k)) := by
  intro j
  simp only [List.mem_filter, h j, or_and_right]

private def Joined (r s t : State) : Prop :=
  ∀ q,
    ((r q).initialized = true ↔ (s q).initialized = true ∧ (t q).initialized = true)
    ∧ UnionOf (r q).exclusive (s q).exclusive (t q).exclusive
    ∧ UnionOf (r q).shared (s q).shared (t q).shared

private theorem step {r s t : State} (h : Joined r s t) (u : Use)
    : Joined (advance r u) (advance s u) (advance t u) := by
  intro q
  obtain ⟨init, writers, readers⟩ := h q
  obtain ⟨path, a⟩ := u
  cases a with
  | endLoan k => exact ⟨init, writers.erase k, readers.erase k⟩
  | copy | inspect | header => exact h q
  | _ =>
      by_cases inside : path <+: q
      · simp only [advance, inside, ite_true]
        first
        | exact ⟨init, writers, by intro k; simp [readers k, or_assoc, or_left_comm]⟩
        | simp [UnionOf, available]
      · simpa only [advance, inside, ite_false] using h q

private theorem guards {r s t : State} (h : Joined r s t) (u : Use)
    : Allowed r u ↔ Allowed s u ∧ Allowed t u := by
  have read (q : Path) : CanRead (r q) ↔ CanRead (s q) ∧ CanRead (t q) := by
    simp only [CanRead, (h q).1, (h q).2.1.empty, and_assoc, and_left_comm]
  have write (q : Path) : CanWrite (r q) ↔ CanWrite (s q) ∧ CanWrite (t q) := by
    simp only [CanWrite, (h q).2.1.empty, (h q).2.2.empty, and_assoc, and_left_comm]
  unfold Allowed
  cases u.action
  <;> simp [Accessible, read, write, fun q => (h q).1, forall_and, and_assoc,
        and_left_comm, and_comm]

private theorem continuation {r s t : State} (h : Joined r s t)
    (p : Path → Permissions) (rest : List Use)
    : Accepts p r rest ↔ Accepts p s rest ∧ Accepts p t rest := by
  induction rest generalizing r s t with
  | nil => simp [Accepts]
  | cons a xs ih =>
      rw [Accepts, Accepts, Accepts, guards h, ih (step h a)]
      simp only [and_assoc, and_left_comm, and_self_left]

/-- For a common continuation after initialization, merging the facts
    loses no precision relative to checking that continuation on both arms. -/
theorem join_continuation
    : ∀ (p : Path → Permissions) (s t : State) (rest : List Use),
        Accepts p (join s t) rest ↔ Accepts p s rest ∧ Accepts p t rest := by
  intro p s t rest
  apply continuation
  simp [Joined, join, UnionOf]

private theorem append (p : Path → Permissions) (s : State) (xs rest : List Use)
    : Accepts p s (xs ++ rest)
      ↔ Accepts p s xs ∧ Accepts p (xs.foldl advance s) rest := by
  induction xs generalizing s with
  | nil => simp [Accepts]
  | cons a xs ih => simp only [List.cons_append, Accepts, ih, List.foldl_cons, and_assoc]

/-- Check the arms independently, then check the suffix once. -/
theorem branch_join
    : ∀ (p : Path → Permissions) (s : State) (left right rest : List Use),
        (Accepts p s (left ++ rest) ∧ Accepts p s (right ++ rest))
        ↔ Accepts p s left
          ∧ Accepts p s right
          ∧ Accepts p (join (left.foldl advance s) (right.foldl advance s)) rest := by
  intro p s left right rest
  rw [append, append, join_continuation]
  simp only [and_assoc, and_left_comm]

theorem check_append (p : Path → Permissions) (s : Option State) (xs ys : List Use)
    : CheckAt p s (xs ++ ys) ↔ CheckAt p s xs ∧ CheckAt p (xs.foldl afterUse s) ys := by
  induction xs generalizing s with
  | nil =>
      cases s <;> simp [CheckAt,Accepts,AcceptsFrom,fromEntry,afterInitialization,Option.elim]
  | cons u xs ih =>
      cases s with
      | some s =>
          simpa only [List.cons_append,CheckAt,Accepts,List.foldl_cons,afterUse,and_assoc]
            using and_congr_right (a := Typed p u)
              (fun _ =>
                and_congr_right (a := Allowed s u) (fun _ => ih (some (advance s u))))
      | none =>
          obtain ⟨path,action⟩ := u
          cases action <;> cases path <;>
            simp [List.cons_append,CheckAt,AcceptsFrom,fromEntry,afterInitialization,
              Option.elim,afterUse] <;>
            first | exact ih none | exact ih (some (fun _ => available))

/-- Inductiveness suffices for every finite path prefix, including
    prefixes of infinite executions and paths ending within a block. -/
theorem loop_coverage
    : ∀ (blocks : Blocks) (p : Path → Permissions) (ready : Bool) inv,
        Invariant blocks p ready inv
        → (∃ xs, PrefixOf blocks 0 xs)
          ∧ ∀ xs, PrefixOf blocks 0 xs → AcceptsFrom p ready xs := by
  intro blocks p ready inv h
  obtain ⟨start,step⟩ := h
  obtain ⟨xs,next,get,_⟩ := step _ _ start
  refine ⟨⟨xs,.stop get (List.prefix_refl _)⟩,?_⟩
  have run {i xs} (path : PrefixOf blocks i xs) : ∀ s, inv i s → CheckAt p s xs := by
    induction path with
    | stop block front =>
        intro s hs
        obtain ⟨_,_,atI,ok,_⟩ := step _ _ hs
        cases Option.some.inj (atI.symm.trans block)
        obtain ⟨tail,rfl⟩ := front
        exact ((check_append _ _ _ _).mp ok).1
    | edge block edge _ ih =>
        intro s hs
        obtain ⟨_,_,atI,ok,more⟩ := step _ _ hs
        cases Option.some.inj (atI.symm.trans block)
        exact (check_append _ _ _ _).mpr ⟨ok,ih _ (more _ edge)⟩
  intro ys path
  have ok := run path _ start
  cases ready <;> exact ok

/-- Block invariants capture exactly the source conditions on all finite
    prefixes, provided the graph accounts for every reachable block. -/
theorem invariant_characterization
    : ∀ blocks p ready,
        (∃ inv, Invariant blocks p ready inv)
        ↔ CompleteBlocks blocks
          ∧ ∀ xs, PrefixOf blocks 0 xs → TraceConditions p ready xs := by
  intro blocks p ready
  constructor
  · rintro ⟨inv,ok⟩
    constructor
    · refine ⟨fun i => ∃ s, inv i s, ⟨_,ok.1⟩, ?_⟩
      rintro i ⟨s,hs⟩
      obtain ⟨xs,next,get,_,edges⟩ := ok.2 i s hs
      exact ⟨xs,next,get,fun j hj => ⟨_,edges j hj⟩⟩
    · exact fun xs h => (trace_characterization _ _ _).mp
        ((loop_coverage _ _ _ _ ok).2 xs h)
  · rintro ⟨⟨live,start,closed⟩,all⟩
    -- Keep exactly those states at a live block from which every
    -- continuation prefix is valid. This construction also covers cycles.
    let inv := fun i s => live i ∧ ∀ ys, PrefixOf blocks i ys → CheckAt p s ys
    refine ⟨inv,⟨start,?_⟩,?_⟩
    · intro ys h
      have ok := (trace_characterization _ _ _).mpr (all ys h)
      cases ready <;> exact ok
    · rintro i s ⟨hi,valid⟩
      obtain ⟨xs,next,get,edges⟩ := closed i hi
      refine ⟨xs,next,get,valid xs (.stop get (List.prefix_refl _)),?_⟩
      intro j hj
      refine ⟨edges j hj,?_⟩
      intro ys path
      exact ((check_append p s xs ys).mp (valid _ (.edge get hj path))).2

end Rust.Borrow.Places
