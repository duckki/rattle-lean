-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rust.Logic.BorrowSafety.Analysis.LocalCoverage
public import Rust.Logic.BorrowSafety.Places
public import Rust.Proofs.BorrowSafety.WholeLocal

@[expose] public section
namespace Rust.Borrow.Places
open Rattle.Language (Local local_types)
open Rust.Coverage
open Rattle.Typing

@[simp] theorem movable_iff (p : Permissions) (path : Path) :
    Movable p path ↔ Side.behind ∉ path ∨ (p.mutation.take = true ∧ p.mutable) := by
  by_cases h : Side.behind ∈ path <;> simp [Movable,h]

private theorem focus_append (p q : Path) (L : Loans)
    : focus (p ++ q) L = focus q (focus p L) := by
  induction p generalizing L with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem root_marks (p : Path) (L : Loans) : marks_at p L = marks (focus p L) := by
  induction p generalizing L with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem focus_only (p : Path) (r : List Key) : focus p (.only r) = .only r := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem changed (p : Path) (L : Loans) (f : Loans → Loans)
    : focus p (change f p L) = f (focus p L) := by
  induction p generalizing L with
  | nil => rfl
  | cons a p ih => cases a <;> exact ih _

-- Updating a field preserves each ancestor's marks and every other branch.
private theorem outside (p q : Path) (L : Loans) (f : Loans → Loans) (h : ¬ p <+: q)
    : marks (focus q (change f p L)) = marks (focus q L) := by
  induction p generalizing q L with
  | nil => simp at h
  | cons a p ih =>
      cases q with
      | nil => cases a <;> rfl
      | cons b q =>
          by_cases e : a = b
          · subst b
            simp only [List.cons_prefix_cons, true_and] at h
            cases a <;> exact ih q _ h
          · cases a <;> cases b <;> first | rfl | contradiction

private theorem focus_shared (p : Path) (k : Key) (L : Loans)
    : focus p (shared_with k L) = shared_with k (focus p L) := by
  induction p generalizing L with
  | nil => rfl
  | cons a p ih =>
      cases L with
      | only r => exact ih (.only r)
      | node => cases a <;> exact ih _

private theorem focus_end (p : Path) (k : Key) (L : Loans)
    : focus p (after_end k L) = after_end k (focus p L) := by
  induction p generalizing L with
  | nil => rfl
  | cons a p ih =>
      cases L with
      | only r => exact ih (.only r)
      | node => cases a <;> exact ih _

-- The root-only invariant used for whole locals is too strong for projections.
-- Relate every path individually. This fragment never breaks an invariant.
private def Matches (L : Loans) (s : Facts) : Prop :=
  (marks L).may_be_broken = false ∧ facts L = s

private def Models (L : Loans) (s : State) : Prop :=
  ∀ q, Matches (focus q L) (s q)

private theorem initial : Models clean (fun _ => available) := by
  intro q
  rw [clean, focus_only]
  exact ⟨rfl, rfl⟩

private theorem preserved {L : Loans} {s : State} (h : Models L s) (u : Use)
    : Models (update L u) (advance s u) := by
  intro q
  obtain ⟨path, action⟩ := u
  obtain ⟨intact, eq⟩ := h q
  cases action with
  | copy | inspect | header => exact h q
  | endLoan k =>
      simp only [update, advance, focus_end, ← eq]
      clear eq
      generalize focus q L = sub at *
      cases sub <;> simp_all [Matches, facts, marks, after_end, has, without_key_filter]
  | _ =>
      by_cases inside : path <+: q
      · obtain ⟨tail, rfl⟩ := inside
        have eqPath : path ++ tail = path ↔ tail = [] := by simp
        simp only [update, advance, focus_append, changed, List.prefix_append,
          eqPath, ite_true, focus_shared]
        first
        |
          rw [focus_append] at intact eq
          rw [← eq]
          clear eq
          generalize focus tail (focus path L) = sub at *
          cases sub <;> simp_all [Matches, facts, marks, has, shared_with]
        |
          cases tail with
          | nil => exact ⟨rfl, rfl⟩
          | cons side rest =>
            cases side <;> simp [focus, clean, lent_to, moved_out, with_marks,
              below, focus_only, Matches, available, facts, marks, has]
      · simp only [update, advance, inside, ite_false, Matches, facts,
          outside _ _ _ _ inside]
        exact ⟨intact, eq⟩

private theorem sees_deep (p : Path) : Sees true p := by
  induction p with
  | nil => trivial
  | cons a p ih => cases a <;> simp [Sees, ih]

private theorem sees_shallow (p : Path) : Sees false p ↔ Side.behind ∉ p := by
  induction p with
  | nil => simp [Sees]
  | cons a p ih => cases a <;> simp [Sees, ih]

private theorem without_iff {deep : Bool} {ts : List Trouble} {L : Loans}
    : Without deep ts L ↔ ∀ q, Sees deep q → Lacks ts (marks_at q L) :=
  ⟨fun h => h.at_path, fun h => ⟨h⟩⟩

private theorem guards {L : Loans} {s : State} (h : Models L s) (u : Use)
    : Guard L u ↔ Allowed s u := by
  obtain ⟨path, action⟩ := u
  have reach : Reach L path ↔ Accessible s path := by
    unfold Reach Accessible
    apply forall_congr'
    intro pre
    rw [← (h pre).2]
    simp [IsPresent, CanRead, facts, has, and_comm]
  have part (q : Path) : Matches (focus q (focus path L)) (s (path ++ q)) := by
    rw [← focus_append]
    exact h _
  have read : IsReadable (focus path L) ↔ ∀ q, CanRead (s (path ++ q)) := by
    rw [IsReadable, without_iff]
    apply forall_congr'
    intro q
    rw [root_marks, ← (part q).2]
    simp [sees_deep, Lacks, (part q).1, CanRead, facts, has, and_comm]
  have header : HeaderReadable (focus path L) ↔
      ∀ q, Side.behind ∉ q → CanRead (s (path ++ q)) := by
    rw [HeaderReadable, without_iff]
    apply forall_congr'
    intro q
    rw [root_marks, ← (part q).2]
    simp [sees_shallow, Lacks, (part q).1, CanRead, facts, has, and_comm]
  have free
      : IsFree (focus path L)
        ↔ ∀ q, (s (path ++ q)).initialized = true ∧ CanWrite (s (path ++ q)) := by
    rw [IsFree, without_iff]
    apply forall_congr'
    intro q
    rw [root_marks, ← (part q).2]
    simp [sees_deep, Lacks, (part q).1, CanWrite, facts, has, and_assoc, and_left_comm,
      and_comm]
  have write : IsWritable (focus path L) ↔
      ∀ q, Side.behind ∉ q → CanWrite (s (path ++ q)) := by
    rw [IsWritable, without_iff]
    apply forall_congr'
    intro q
    rw [root_marks, ← (part q).2]
    simp [sees_shallow, Lacks, CanWrite, facts, has]
  cases action <;> simp only [Guard, Allowed, reach, read, header, free, write]

private theorem traces {L : Loans} {s : State} {p : Path → Permissions} {xs : List Use}
    (h : Models L s)
    : Accepts p s xs ↔ Admits L xs ∧ ∀ u ∈ xs, Typed p u := by
  induction xs generalizing L s with
  | nil => simp [Accepts, Admits]
  | cons u xs ih =>
      rw [Accepts, Admits, guards h u, ih (preserved h u), List.forall_mem_cons]
      simp only [and_assoc, and_left_comm]

/-- The corresponding equivalence for a single evaluation-order trace. -/
theorem trace_equivalence
    : ∀ {p : Path → Permissions} {xs : List Use},
        (∀ u ∈ xs, Typed p u)
        → (Accepts p (fun _ => Rust.Borrow.available) xs ↔ Admits clean xs) := by
  intro p xs typed
  exact (traces initial).trans (and_iff_left typed)

-- At an empty binding the root blocks every read, move, borrow and
-- projection. A whole write restores exactly the clean tree.
private theorem absent (a : Side) (path : Path) : ¬ Reach moved_out (a :: path) := by
  intro h
  have bad : true = false := (h [] (by simp) (by simp)).2
  contradiction

private theorem cannot_read : ¬ IsReadable moved_out := by
  intro h
  have bad : true = false := (without_here h).2.1
  contradiction

private theorem cannot_observe : ¬ HeaderReadable moved_out := by
  intro h
  have bad : true = false := (without_here h).2.1
  contradiction

private theorem cannot_take : ¬ IsFree moved_out := by
  intro h
  have bad : true = false := (without_here h).2.2.1
  contradiction

private theorem can_initialize : Guard moved_out ⟨[], .write⟩ := by
  apply (guards (preserved initial ⟨[], .move⟩) ⟨[], .write⟩).mpr
  simp [Allowed, Accessible, advance, CanWrite, available]
  intro q _
  split <;> simp

private theorem empty_trace (xs : List Use)
    : Admits moved_out xs ↔ (afterInitialization xs).elim False (Admits clean) := by
  induction xs with
  | nil => exact Iff.rfl
  | cons u xs ih =>
      obtain ⟨path, a⟩ := u
      cases a with
      | endLoan k =>
          rw [Admits, afterInitialization]
          exact (and_iff_right trivial).trans ih
      | deinit =>
          cases path with
          | nil => exact (and_iff_right can_initialize).trans ih
          | cons => simp [Admits, afterInitialization, Guard, absent]
      | write =>
          cases path with
          | nil => exact and_iff_right can_initialize
          | cons => simp [Admits, afterInitialization, Guard, absent]
      | _ =>
          cases path <;> simp [Admits, afterInitialization, Guard, absent, focus,
            cannot_read, cannot_observe, cannot_take]

private theorem entry_trace (p : Path → Permissions) (ready : Bool) (xs : List Use)
    : AcceptsFrom p ready xs
      ↔ Admits (if ready then clean else moved_out) xs ∧ Permitted p ready xs := by
  cases ready with
  | true => exact traces initial
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, empty_trace, Permitted, AcceptsFrom,
        fromEntry]
      cases afterInitialization xs with
      | none => simp
      | some ys => exact traces initial

/-- At function entry, parameters have values and all other locals start
    empty. Rattle's moved-out guard must justify the first assignment. -/
theorem entry_characterization
    : ∀ (describes : Describes Use) (body : Rattle.Language.Body)
        (i : Rattle.Language.Local) (p : Path → Permissions) (initialized : Bool),
        BorrowSafe describes body i p initialized
        ↔ LoanSafe describes body i initialized
          ∧ ∀ xs, describes body i xs → Permitted p initialized xs := by
  intro describes body i p ready
  constructor
  · rintro ⟨witness, ok⟩
    have both := fun xs hx => (entry_trace p ready xs).mp (ok xs hx)
    exact ⟨⟨witness, fun xs hx => (both xs hx).1⟩, fun xs hx => (both xs hx).2⟩
  · rintro ⟨⟨witness, ok⟩, typed⟩
    exact ⟨witness, fun xs hx => (entry_trace p ready xs).mpr ⟨ok xs hx, typed xs hx⟩⟩

/-- Characterize coverage of a particular translation by Rattle loan
    guards plus the source obligations on each path, including temporaries. -/
theorem coverage_characterization
    : ∀ (result : Option Rattle.Language.Function) (describes : Describes Use)
        (permissions : Local → Path → Permissions),
        Covered result describes permissions
        ↔ ∃ f,
            result = some f
            ∧ ∀ i,
                i < (local_types f).length
                → let ready := decide (i < f.parameters.length)
                  LoanSafe describes f.body i ready
                  ∧ ∀ xs, describes f.body i xs → Permitted (permissions i) ready xs := by
  intro result describes permissions
  unfold Rust.Coverage.Covered
  apply exists_congr
  intro f
  apply and_congr_right
  intro _
  exact forall_congr' fun i => forall_congr' fun _ => entry_characterization _ _ _ _ _

/-- The exact extra obligations on the Rust side, without a typing hypothesis. -/
theorem place_characterization
    : ∀ (describes : Describes Use) (body : Rattle.Language.Body)
        (i : Rattle.Language.Local) (p : Path → Permissions),
        BorrowSafe describes body i p
        ↔ LoanSafe describes body i
          ∧ ∀ xs, describes body i xs → ∀ u ∈ xs, Typed p u := by
  intro describes body i p
  exact entry_characterization describes body i p true

/-- Projected accesses, including reborrows of referents, starting with
    initialized storage and no outstanding loans. -/
theorem place_loan_equivalence
    : ∀ (describes : Describes Use) (body : Rattle.Language.Body)
        (i : Rattle.Language.Local) (p : Path → Permissions),
        (∀ xs, describes body i xs → ∀ u ∈ xs, Typed p u)
        → (BorrowSafe describes body i p ↔ LoanSafe describes body i) := by
  intro describes body i p typed
  exact (place_characterization describes body i p).trans (and_iff_left typed)

-- A change to one branch leaves every incomparable place usable.
theorem allowed_apart (u v : Use) (xy : ¬ u.path <+: v.path) (yx : ¬ v.path <+: u.path)
    : Allowed (advance (fun _ => available) u) v := by
  have outside (q : Path) (h : ¬ u.path <+: q)
      : advance (fun _ => available) u q = available := by
    cases u with
    | mk path a =>
        cases a <;> simp_all [advance, available]
  have above : Accessible (advance (fun _ => available) u) v.path := by
    intro pre h _
    rw [outside pre (fun sub => xy (sub.trans h))]
    exact ⟨rfl, rfl⟩
  have below (q : Path) : advance (fun _ => available) u (v.path ++ q) = available := by
    apply outside
    intro sub
    exact (List.prefix_or_prefix_of_prefix sub (List.prefix_append _ _)).elim xy yx
  unfold Allowed
  cases v.action <;> simp only [above, below] <;> simp [CanRead, CanWrite, available]

theorem initial_allowed (u : Use) : Allowed (fun _ => available) u := by
  unfold Allowed
  cases u.action <;> simp [Accessible, CanRead, CanWrite, available]

/-- Simultaneous exclusive reborrows require disjoint places. -/
theorem split_borrow
    : ∀ (p : Path → Permissions) (x y : Path) (k j : Key),
        (p x).mutable
        → (p y).mutable
        → (Accepts p (fun _ => Rust.Borrow.available) [⟨x, .lend k⟩, ⟨y, .lend j⟩]
            ↔ ¬ x <+: y ∧ ¬ y <+: x) := by
  intro p x y k j mx my
  constructor
  · intro ok
    obtain ⟨above, below⟩ := ok.2.2.2.1
    have yx : ¬ y <+: x := by
      rintro ⟨q, rfl⟩
      have bad := (below q).2.1
      simp [advance] at bad
    refine ⟨fun xy => ?_, yx⟩
    have ne : x ≠ y := fun e => yx (by simp [e])
    have bad := (above x xy ne).2
    simp [advance] at bad
  · rintro ⟨xy, yx⟩
    exact ⟨⟨(p x).mutation.of_reassign k mx, by simp⟩, initial_allowed _,
      ⟨(p y).mutation.of_reassign j my, by simp⟩, allowed_apart _ _ xy yx, trivial⟩

end Rust.Borrow.Places
