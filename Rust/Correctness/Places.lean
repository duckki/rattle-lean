-- Local: Correctness statements for the Rust adaptation of Rattle.
module

public import Rust.BorrowSafety.Places

@[expose] public section
namespace Rust.Correctness

open Rust.Borrow (Describes Permissions)
open Rust.Borrow.Places
open Rattle.Typing

/-- At function entry, parameters have values and all other locals start
    empty. Rattle's moved-out guard must justify the first assignment. -/
def EntryCharacterization : Prop :=
  ∀ (describes : Describes Use) (body : Rattle.Language.Body) (i : Rattle.Language.Local)
    (p : Path → Permissions) (initialized : Bool),
    BorrowSafe describes body i p initialized
    ↔ LoanSafe describes body i initialized
      ∧ ∀ xs, describes body i xs → Permitted p initialized xs

/-- The exact extra obligations on the Rust side, without a typing hypothesis. -/
def PlaceCharacterization : Prop :=
  ∀ (describes : Describes Use) (body : Rattle.Language.Body) (i : Rattle.Language.Local)
    (p : Path → Permissions),
    BorrowSafe describes body i p
    ↔ LoanSafe describes body i ∧ ∀ xs, describes body i xs → ∀ u ∈ xs, Typed p u

/-- Projected accesses, including reborrows of referents, starting with
    initialized storage and no outstanding loans. -/
def PlaceEquivalence : Prop :=
  ∀ (describes : Describes Use) (body : Rattle.Language.Body) (i : Rattle.Language.Local)
    (p : Path → Permissions),
    (∀ xs, describes body i xs → ∀ u ∈ xs, Typed p u)
    → (BorrowSafe describes body i p ↔ LoanSafe describes body i)

/-- The corresponding equivalence for a single evaluation-order trace. -/
def TraceEquivalence : Prop :=
  ∀ {p : Path → Permissions} {xs : List Use},
    (∀ u ∈ xs, Typed p u)
    → (Accepts p (fun _ => Rust.Borrow.available) xs ↔ Admits clean xs)

/-- For a common continuation after initialization, merging the facts
    loses no precision relative to checking that continuation on both arms. -/
def JoinContinuation : Prop :=
  ∀ (p : Path → Permissions) (s t : State) (rest : List Use),
    Accepts p (join s t) rest ↔ Accepts p s rest ∧ Accepts p t rest

/-- Check the arms independently, then check the suffix once. -/
def BranchJoin : Prop :=
  ∀ (p : Path → Permissions) (s : State) (left right rest : List Use),
    (Accepts p s (left ++ rest) ∧ Accepts p s (right ++ rest))
    ↔ Accepts p s left
      ∧ Accepts p s right
      ∧ Accepts p (join (left.foldl advance s) (right.foldl advance s)) rest

/-- Simultaneous exclusive reborrows require disjoint places. -/
def SplitBorrow : Prop :=
  ∀ (p : Path → Permissions) (x y : Path) (k j : Key),
    (p x).mutable
    → (p y).mutable
    → (Accepts p (fun _ => Rust.Borrow.available) [⟨x, .lend k⟩, ⟨y, .lend j⟩]
        ↔ ¬ x <+: y ∧ ¬ y <+: x)

/-- Inductiveness suffices for every finite path prefix, including
    prefixes of infinite executions and paths ending within a block. -/
def LoopCoverage : Prop :=
  ∀ (blocks : Blocks) (p : Path → Permissions) (ready : Bool) inv,
    Invariant blocks p ready inv
    → (∃ xs, PrefixOf blocks 0 xs) ∧ ∀ xs, PrefixOf blocks 0 xs → AcceptsFrom p ready xs

end Rust.Correctness
