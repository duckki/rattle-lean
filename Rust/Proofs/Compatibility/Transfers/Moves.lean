-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rust.Proofs.Compatibility.Transfers.Spec
public import Rust.Logic.BorrowSafety.Analysis.MoveReuse
public import Rust.Logic.BorrowSafety.Analysis.LocalCoverage

@[expose] public section
namespace Rust.Transfers
open Rust.Coverage (Traces)

open Rattle.Language
open Rattle.Sep.Statements (Frame)
open Rust.Borrow (Access Permissions Facts available CanRead CanWrite)
open Rust.Borrow.Places

def Transfer (u : Use) : Prop :=
  ReadMode u.action ∨ u = ⟨[], .write⟩

private theorem only_transfers {D : Declarations} {F : Frame D} {b : Body} {xs : Traces}
    (h : TypedTransfers F b xs) (i : Local)
    : ∀ u ∈ xs i, Transfer u := by
  have add {c rv event} (src : Input F c rv event) (rest : Traces)
      (ok : ∀ u ∈ rest i, Transfer u)
      : ∀ u ∈ before event rest i, Transfer u := by
    cases src with
    | constant => exact ok
    | read ty mode | field ty shape mode =>
        simp only [before]
        split
        · exact List.forall_mem_cons.mpr ⟨.inl mode, ok⟩
        · exact ok
  induction h with
  | ret src => exact add src _ (by simp)
  | assign _ src _ ih =>
      apply add src
      simp only [before]
      split
      · exact List.forall_mem_cons.mpr ⟨.inr rfl, ih⟩
      · exact ih

private def Tracks (moved : List Path) (s : State) : Prop :=
  ∀ q, s q = if q ∈ moved then ⟨false, [], []⟩ else available

private def Apart (moved : List Path) (p : Path) :=
  ∀ q ∈ moved, ¬ q <+: p ∧ ¬ p <+: q

variable {s : State} {moved : List Path} {p : Path}

private theorem touches (track : Tracks moved s) (a : Access) (mode : ReadMode a)
    : Allowed s ⟨p, a⟩ ↔ Apart moved p := by
  have read (q : Path) : CanRead (s q) ↔ q ∉ moved := by
    rw [track q]
    split <;> simp_all [CanRead, available]
  have take (q : Path) : (s q).initialized = true ∧ CanWrite (s q) ↔ q ∉ moved := by
    rw [track q]
    split <;> simp_all [CanWrite, available]
  have avoid : (Accessible s p ∧ ∀ tail, p ++ tail ∉ moved) ↔ Apart moved p := by
    constructor
    · rintro ⟨above, below⟩ q hq
      constructor
      · intro sub
        by_cases e : q = p
        · subst q
          exact below [] (by simpa)
        · exact (read q).mp (above q sub e) hq
      · rintro ⟨tail, rfl⟩
        exact below tail hq
    · exact fun disjoint => ⟨fun q sub _ => (read q).mpr
        (fun hq => (disjoint q hq).1 sub),
        fun tail hq => (disjoint _ hq).2 (List.prefix_append _ _)⟩
  rcases mode with rfl | rfl
  · simpa only [Allowed, read] using avoid
  · simpa only [Allowed, take] using avoid

private theorem on_move (track : Tracks moved s) (disjoint : Apart moved p)
    : Tracks (p :: moved) (advance s ⟨p, .move⟩) := by
  intro q
  by_cases e : q = p
  · subst q
    simp [advance]
  · by_cases sub : p <+: q
    · have outside : q ∉ moved := fun h => (disjoint q h).2 sub
      simp [advance, sub, e, outside]
    · simp [advance, sub, e, track q]

private theorem writes (track : Tracks moved s) : Allowed s ⟨[], .write⟩ := by
  simp only [Allowed, Accessible, List.prefix_nil, ne_eq, List.nil_append]
  refine ⟨fun q eq ne => (ne eq).elim, fun q _ => ?_⟩
  rw [track q]
  split <;> exact ⟨rfl, rfl⟩

private theorem suffix (perm : Path → Permissions) (ys : List Use)
    (shape : ∀ u ∈ ys, Transfer u) (track : Tracks moved s)
    : Accepts perm s ys ↔ (∀ u ∈ ys, Typed perm u) ∧ NoReuse moved ys := by
  induction ys generalizing s moved with
  | nil => simp [Accepts, NoReuse]
  | cons u ys ih =>
      obtain ⟨first, rest⟩ := List.forall_mem_cons.mp shape
      rw [Accepts, List.forall_mem_cons]
      obtain ⟨path, a⟩ := u
      rcases first with (h | h) | h
      · change a = .copy at h
        subst a
        have same : Tracks moved (advance s ⟨path, .copy⟩) := track
        rw [touches track _ (.inl rfl), NoReuse, ih rest same]
        simp only [Apart, and_assoc, and_left_comm, and_comm]
      · change a = .move at h
        subst a
        rw [touches track _ (.inr rfl), NoReuse]
        constructor
        · rintro ⟨typed, disjoint, ok⟩
          obtain ⟨types, rest⟩ := (ih rest (on_move track disjoint)).mp ok
          exact ⟨⟨typed, types⟩, disjoint, rest⟩
        · rintro ⟨⟨typed, types⟩, disjoint, restOk⟩
          exact ⟨typed, disjoint, (ih rest (on_move track disjoint)).mpr ⟨types, restOk⟩⟩
      · cases h
        have fresh : Tracks [] (advance s ⟨[], .write⟩) := fun q => by simp [advance]
        rw [NoReuse, ih rest fresh, and_iff_right (writes track), and_assoc]

theorem transfer_conditions (ys : List Use) (shape : ∀ u ∈ ys, Transfer u)
    (perm : Path → Permissions) (init : Bool)
    : AcceptsFrom perm init ys
      ↔ (fromEntry init ys).isSome = true ∧ Permitted perm init ys ∧ NoReuse [] ys := by
  have fresh : Tracks [] (fun _ => available) := fun q => by simp
  unfold AcceptsFrom Permitted fromEntry
  cases init with
  | true =>
      exact (suffix perm _ shape fresh).trans (and_iff_right rfl).symm
  | false =>
      cases ys with
      | nil => simp [afterInitialization, Option.elim, Accepts, NoReuse]
      | cons u ys =>
          obtain ⟨first, rest⟩ := List.forall_mem_cons.mp shape
          rcases first with mode | rfl
          · obtain ⟨path, a⟩ := u
            change ReadMode a at mode
            rcases mode with rfl | rfl <;> cases path <;> simp [afterInitialization, Option.elim]
          · simp only [Bool.false_eq_true, ↓reduceIte, afterInitialization,
              Option.isSome_some, Option.getD_some, true_and, NoReuse]
            exact suffix perm _ rest fresh

theorem access_conditions {D : Declarations} {F : Frame D} {b : Body} {xs : Traces}
    (body : TypedTransfers F b xs) (i : Local) (perm : Path → Permissions) (init : Bool)
    : AcceptsFrom perm init (xs i)
      ↔ (fromEntry init (xs i)).isSome = true
        ∧ Permitted perm init (xs i)
        ∧ NoReuse [] (xs i) := by
  exact transfer_conditions _ (only_transfers body i) perm init

/-- A safe first read for the full trace also suffices for any prefix.
    The remaining conditions concern just the accesses in that prefix. -/
theorem prefix_conditions {D : Declarations} {F : Frame D} {b : Body} {xs : Traces}
    (body : TypedTransfers F b xs) (i : Local) (perm : Path → Permissions) {init : Bool}
    {ys : List Use} (sub : ys <+: xs i) (ok : (fromEntry init (xs i)).isSome = true)
    : AcceptsFrom perm init ys ↔ Permitted perm init ys ∧ NoReuse [] ys := by
  have shape : ∀ u ∈ ys, Transfer u :=
    fun u mem => only_transfers body i u (sub.subset mem)
  rw [transfer_conditions ys shape, and_iff_right]
  obtain ⟨tail,eq⟩ := sub
  rw [← eq] at ok
  cases init
  · cases ys with
    | nil => rfl
    | cons u ys =>
        rcases shape u (by simp) with mode | rfl
        · obtain ⟨p,a⟩ := u
          change ReadMode a at mode
          rcases mode with rfl|rfl <;> cases p <;> contradiction
        · rfl
  · rfl

end Rust.Transfers
