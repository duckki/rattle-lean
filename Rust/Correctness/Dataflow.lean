-- Local: Correspondence between static dataflow facts and Rust and Rattle judgments.
module

public import Rust.BorrowSafety.Dataflow
public import Rust.Correctness.RustCoverage
public import Rust.Correctness.Function
public import Rust.Correctness.Branches
public import Rust.Correctness.Values

@[expose] public section
namespace Rust.Correctness
open Borrow Borrow.Flow Borrow.Places Translation Rust.Transfers
open Rattle.Language (Function local_types)

/-- Soundness and completeness for every annotated graph, including
    irreducible control flow, cleanup paths and cyclic reborrows. -/
def AnalysisCharacterization : Prop :=
  ∀ src f g, Checks src f g ↔ Matches src f g ∧ ∃ a, Analysis.Valid a src f g

def AnalysisCoverage : Prop :=
  ∀ {Program : Type} (accepted : Program → Prop)
    (read : Program → Option MIR.Crate) (facts : Program → Nat → BorrowEvidence),
    RustCoverage accepted read facts
    ↔ ∀ p,
        accepted p
        → ∃ crate,
            read p = some crate
            ∧ (Rust.translate crate).isOk = true
            ∧ ∀ i,
                i < crate.size
                → ∃ f,
                    linkedFunction crate i = some f
                    ∧ Analyzed ((facts p i).source crate i) f

/-- The same graph must account for the Rattle loan trees at all locals.
    This statement does not assume a verdict from either checker. -/
def AnalysisLoans : Prop :=
  ∀ src f,
    Analyzed src f
    ↔ ∃ g,
        Coherent src f g
        ∧ ∀ i,
            i < (local_types f).length
            → let ready := decide (i < f.parameters.length)
              LoanSafe (projection f g) f.body i ready
              ∧ ∀ xs, projection f g f.body i xs → Permitted (src.permissions i) ready xs

open Rattle.Checker Rattle.Ownership Rattle.Typing
open scoped Rattle.Language

/-- Straight-line value transfers with exact source access correspondence.
    Safe observes initialization. Copy, mutability, and use after move are
    the independent static conditions. -/
def AnalysisTransfers {D : Rattle.Language.Declarations} {R : Rattle.Assertions.Resources}
    {S : Setting R} {Z : Scene D S} (laws : HolderLaws Z) (s : Rattle.Checker.State)
    (around : Around) (goal : Ends → Models → Prop) (src : Source) (f : Function)
    (xs : Traces) :=
  Entry laws s around goal f → Realized laws s around goal f
  → TypedBody Z.typing.frame f.body xs → ValueBody src f → SourcePath src f xs
  → (∀ raw,
      Walk (src.accesses f) 0 raw
      → ∀ i, i < (local_types f).length → onLocal i raw <+: xs i)
  → (Analyzed src f
      ↔ Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function))
        ∧ ∀ i,
            i < (local_types f).length
            → Permitted (src.permissions i) (decide (i < f.parameters.length)) (xs i)
              ∧ NoReuse [] (xs i))

/-- Compiler control flow adds a dispatch local with no source counterpart.
    Each arm has to agree with the actual source accesses for the other locals. -/
def AnalysisBranches {D : Rattle.Language.Declarations}
    {R : Rattle.Assertions.Resources.{0}} {S : Setting R} {Z : Scene D S}
    (laws : HolderLaws Z) (s : Rattle.Checker.State) (around : Around)
    (goal : Ends → Models → Prop) (src : Source) (f : Function) (pc : Nat)
    (arms : Rattle.Language.Arms) (paths : List Traces) :=
  Entry laws s around goal f → f.body = (toBlock pc 0 ⨾ .loop (dispatch pc arms) ⨾ .skip)
  → Routes Z.typing.frame pc arms (toBlock pc 0 ⨾ .skip) paths
  → (∀ xs ∈ paths,
      ∃ raw,
        Walk (src.accesses f) 0 raw
        ∧ ∀ i, i < (local_types f).length → i ≠ pc → onLocal i raw = xs i)
  → Analyzed src f
  → Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function))

/-- Each arm matches its own source row. This is a local condition on
    lowering, with no premise about a run or an unfolding of the graph. -/
def DispatchRows {D : Rattle.Language.Declarations} (F : Rattle.Sep.Statements.Frame D)
    (src : Source) (f : Function) (pc : Nat) (arms : Rattle.Language.Arms)
    (live : Nat → Prop) :=
  live 0
  ∧ ∀ n,
      live n
      → ∃ b,
          TargetBlock F pc arms n b
          ∧ Segment F pc b
              (fun xs exit =>
                ∃ raw next,
                  src.accesses f n = some (raw,next)
                  ∧ (∀ i, i < F.locals.length → i ≠ pc → xs i = onLocal i raw)
                  ∧ match exit with
                    | none => next = []
                    | some j => j ∈ next ∧ live j)

/-- Partial correctness allows back edges if the thread has an empty
    ledger. Each live block is described once, including the loop header. -/
def AnalysisDispatch {D : Rattle.Language.Declarations}
    {R : Rattle.Assertions.Resources.{0}} {S : Setting R} {Z : Scene D S}
    (laws : HolderLaws Z) (s : Rattle.Checker.State) (around : Around)
    (goal : Ends → Models → Prop) (src : Source) (f : Function) (pc : Nat)
    (arms : Rattle.Language.Arms) (live : Nat → Prop) :=
  Entry laws s around goal f → f.body = (toBlock pc 0 ⨾ .loop (dispatch pc arms) ⨾ .skip)
  → DispatchRows Z.typing.frame src f pc arms live
  → (¬ Rattle.Triples.IsTotal Z.typing.fold)
  → Z.typing.carried = S.logic.obligations Z.typing.thread.id [] → Analyzed src f
  → Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function))

open Rattle.Triples.State
/-- The proof may insert loan ends at any point in a chain of reference
    operations. Actual reads, writes and reborrows must match a source path. -/
def AnalysisReferences {C : Type} {D : Rattle.Language.Declarations}
    {interpret : C → Pred C} {m : RunClaims} {contracts : Contracts C}
    {Z : Scene D (Stored.setting interpret D m contracts)} (laws : HolderLaws Z)
    (s : Rattle.Checker.State) (around : Around) (goal : Ends → Models → Prop)
    (src : Source) (f : Function) (xs : Traces) (i : Nat)
    (P : Rattle.Language.Value → Pred C) :=
  FrameMatches Z s around f → i < f.parameters.length
  → Rattle.Sep.Statements.local_type Z.typing.frame i = some (.scalar .non_null)
  → References.ReferenceTo Z s i P → References.Using Z P [i] f.body xs
  → SourcePath src f (fun j => (xs j).filter actual) → Analyzed src f
  → Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function))

end Rust.Correctness
