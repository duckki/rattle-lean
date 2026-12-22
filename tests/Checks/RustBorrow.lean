-- Local: Regression proofs for the Rust adaptation of Rattle.
import Rust.Translation
import Checks.RustTranslation
import Rust.Proofs

open Rust.Translation.Projection.WholeLocal (accesses)

namespace Tests.Rust.LoanTests
open Rust.Borrow Rattle.Typing Miri.MIR

private theorem only_marks (readers : List Key) (path : List Side)
    : marks_at path (.only readers) = marks (.only readers) := by
  induction path with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem readable (readers : List Key) : IsReadable (.only readers) := by
  constructor
  intro path _
  rw [only_marks]
  exact ⟨rfl, rfl, rfl, trivial⟩

private theorem free : IsFree clean := by
  constructor
  intro path _
  rw [clean, only_marks]
  exact ⟨rfl, rfl, rfl, rfl, trivial⟩

private theorem canInitialize : IsWritable moved_out := by
  constructor
  intro path _
  cases path with
  | nil => exact ⟨rfl, rfl, trivial⟩
  | cons s rest =>
      cases s <;> change Lacks _ (marks_at rest (.only [])) <;>
        rw [only_marks] <;> exact ⟨rfl, rfl, trivial⟩

-- Two shared loans may coexist. The last one must end before a move.
def uses : List Access :=
  [.share 1, .share 2, .endLoan 1, .copy, .endLoan 2, .move, .write, .lend 3]

theorem shared_then_exclusive : Admits clean uses :=
  .share (readable [])
    (.share (readable [1])
      (.endLoan
        (.copy (readable [2])
          (.endLoan (.move free (.write canInitialize (.lend free .done)))))))

example : Accepts ⟨True, True⟩ available uses := by
  apply accepts_of_admits shared_then_exclusive
  intro x _
  cases x <;> trivial

-- Neither ending just one reader nor keeping an exclusive loan permits a write.
example : ¬ Admits clean [.share 1, .share 2, .endLoan 1, .write] := by
  intro h
  have bad := accepts_of_admits (p := ⟨True, True⟩) h (by intro x _; cases x <;> trivial)
  simp [Accepts, CanWrite] at bad

example : ¬ Admits clean [.lend 1, .copy] := by
  intro h
  have bad := accepts_of_admits (p := ⟨True, True⟩) h (by intro x _; cases x <;> trivial)
  simp [Accepts, CanRead] at bad

-- The shallow write condition stops at a reference. Reading follows it.
def behind : Loans := .node (marks clean) clean clean (lent_to 1)

example : IsWritable behind := by
  constructor
  intro path sees
  cases path with
  | nil => exact ⟨rfl, rfl, trivial⟩
  | cons s rest =>
      cases s with
      | behind => simp [Sees] at sees
      | left | right =>
          change Lacks _ (marks_at rest (.only []))
          rw [only_marks]
          exact ⟨rfl, rfl, trivial⟩

example : ¬ IsReadable behind := by
  intro h
  have hw : true = false := (h.at_path [.behind] ⟨rfl, trivial⟩).1
  contradiction

-- The accepted shape comes from rustc. The second body is synthetic:
-- rustc reports E0382 before it can emit the double move.
def arg : Place := ⟨1, #[]⟩

def duplicate (op : Operand) : StatementKind :=
  .Assign ⟨0, #[]⟩ (.Aggregate .Tuple #[op, op])

example
    : accesses 1 3 (.Assign ⟨2, #[]⟩ (.Ref .Erased (.Mut .Default) arg))
      = some [.lend 3] := by rfl

example
    : accesses 1 3 (.Assign ⟨2, #[]⟩ (.Ref .Erased .Shared ⟨1, #[.Deref]⟩)) = none := by
  rfl

example : accesses 1 1 (duplicate (.Copy arg)) = some [.copy, .copy] := by rfl
example : accesses 1 1 (duplicate (.Move arg)) = some [.move, .move] := by rfl

theorem admitsCopies : Admits clean [.copy, .copy] :=
  .copy (readable []) (.copy (readable []) .done)

example : Accepts ⟨True, False⟩ available [.copy, .copy] :=
  accepts_of_admits admitsCopies (by simp [Authorized])

example (p : Permissions) : ¬ Accepts p available [.move, .move] := by
  simp [Accepts]

def pairBlock (op : Operand) : BasicBlock :=
  let info : SourceInfo := ⟨⟨0⟩, 0⟩
  ⟨#[⟨info, duplicate op⟩], ⟨info, .Return⟩, false⟩

def pair (op : Operand) : Rust.MIR.Function :=
  ⟨
    "pair",
    1,
    #[.param 0, .aggregate (.tuple 2) [0, 0]],
    ⟨.Runtime .Optimized, 1, none, #[1, 0], #[pairBlock op]⟩,
    #[]
  ⟩

open scoped Rattle.Language

-- T is parameter 0 and the tuple (T, T) is term 1.
def translatedBlock (op : Operand) : Option Rattle.Language.Body :=
  (Tests.Rust.Translation.result (pair op)).map (·.body)

def target : Rattle.Language.Body :=
  .assign 1 (.construct (.generic 1) 0 [.copy 0, .copy 0]) ⨾ .return (.copy 1) ⨾ .skip

theorem copies : translatedBlock (.Copy arg) = some target := by decide +kernel
theorem moves : translatedBlock (.Move arg) = some target := by decide +kernel

-- MIR _1 is parameter 0 of the Rattle body. Keep the source evidence
-- even when two different inputs lower to the same code.
def pairAccess (op : Operand) : Accesses :=
  fun body i xs =>
    translatedBlock op = some body ∧ i = 0 ∧ accesses 1 1 (duplicate op) = some xs

theorem safeCopies : LoanSafe (pairAccess (.Copy arg)) target 0 clean := by
  refine ⟨⟨[.copy, .copy], copies, rfl, rfl⟩, ?_⟩
  rintro xs ⟨_, _, h⟩
  change some [.copy, .copy] = some xs at h
  exact Option.some.inj h ▸ admitsCopies

example : BorrowSafe (pairAccess (.Copy arg)) target 0 ⟨True, False⟩ available := by
  apply (whole_local_loan_equivalence _ _ _ _ ?_).mpr safeCopies
  rintro xs ⟨_, _, h⟩
  change some [.copy, .copy] = some xs at h
  rw [← Option.some.inj h]
  simp [Authorized]

example : ¬ BorrowSafe (pairAccess (.Move arg)) target 0 ⟨False, False⟩ available := by
  intro h
  have bad := h.2 [.move, .move] ⟨moves, rfl, rfl⟩
  simp [Accepts] at bad

-- A predicate that accepts this translated body cannot reflect the
-- move rule for every possible source of that body.
theorem cannot_reflect (safe : Rattle.Language.Body → Prop) (ok : safe target)
    : ¬ (∀ op body xs p,
          translatedBlock op = some body
          → accesses 1 1 (duplicate op) = some xs
          → safe body
          → (∀ x ∈ xs, Authorized p x)
          → Accepts p available xs) := by
  intro reflects
  have bad := reflects (.Move arg) target [.move, .move] ⟨False, False⟩ moves rfl ok
    (by simp [Authorized])
  simp [Accepts] at bad

-- Also compare the complete translation, including the generated declarations.
#guard
  match Rust.translate #[pair (.Copy arg)], Rust.translate #[pair (.Move arg)] with
  | .ok a, .ok b => a == b
  | _, _ => false

end Tests.Rust.LoanTests
