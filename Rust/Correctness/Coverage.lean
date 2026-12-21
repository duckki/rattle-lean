-- Local: Correctness statements for the Rust adaptation of Rattle.
module

public import Rust.BorrowSafety.Conflicts

@[expose] public section
namespace Rust.Correctness

open Rattle.Language (Local local_types)
open Rust.Borrow (Describes Permissions)
open Rust.Borrow.Places

/-- Coverage for one source function. Include the temporaries introduced
    by lowering as well as the function's parameters. -/
def Covered (result : Option Rattle.Language.Function) (describes : Describes Use)
    (permissions : Local → Path → Permissions)
    : Prop :=
  ∃ f,
    result = some f
    ∧ ∀ i,
        i < (local_types f).length
        → BorrowSafe describes f.body i (permissions i) (decide (i < f.parameters.length))

/-- Characterize coverage of a particular translation by Rattle loan
    guards plus the source obligations on each path, including temporaries. -/
def CoverageCharacterization : Prop :=
  ∀ (result : Option Rattle.Language.Function) (describes : Describes Use)
    (permissions : Local → Path → Permissions),
    Covered result describes permissions
    ↔ ∃ f,
        result = some f
        ∧ ∀ i,
            i < (local_types f).length
            → let ready := decide (i < f.parameters.length)
              LoanSafe describes f.body i ready
              ∧ ∀ xs, describes f.body i xs → Permitted (permissions i) ready xs

/-- Coverage goal for a given compiler and source correspondence.
    Fix the lowering, source evidence and permissions independently of the
    verdict. Every accepted safe function must translate, with evidence
    covering each local. An unsupported input cannot satisfy this goal. -/
def SafeRustCoverage {Source : Type}
    (acceptedSafe : Source → Prop)
    (lower : Source → Option Rattle.Language.Function)
    (describes : Source → Describes Use)
    (permissions : Source → Local → Path → Permissions)
    : Prop :=
  ∀ src, acceptedSafe src → Covered (lower src) (describes src) (permissions src)

/-- After initialization, every failure has a witness in the source
    trace itself. No loan tree or mutable analysis state is supplied. -/
def TraceConditions (p : Path → Permissions) (ready : Bool) (xs : List Use) :=
  ∃ ys, fromEntry ready xs = some ys ∧ (∀ u ∈ ys, Typed p u) ∧ ¬ Conflict ys

def TraceCharacterization : Prop :=
  ∀ p ready xs, AcceptsFrom p ready xs ↔ TraceConditions p ready xs

/-- Block invariants capture exactly the source conditions on all finite
    prefixes, provided the graph accounts for every reachable block. -/
def InvariantCharacterization : Prop :=
  ∀ blocks p ready,
    (∃ inv, Invariant blocks p ready inv)
    ↔ CompleteBlocks blocks ∧ ∀ xs, PrefixOf blocks 0 xs → TraceConditions p ready xs

/-- Source evidence for each local, including the ones introduced during
    lowering. Each described sequence is checked separately. -/
def SourceTraces (f : Rattle.Language.Function) (describes : Describes Use)
    (permissions : Local → Path → Permissions) :=
  ∀ i,
    i < (local_types f).length
    → (∃ xs, describes f.body i xs)
      ∧ ∀ xs,
          describes f.body i xs
          → TraceConditions (permissions i) (decide (i < f.parameters.length)) xs

/-- The exact obligations on a compiler and its source correspondence.
    They quantify over the original acceptance predicate, including any
    accepted inputs on which translation or access extraction fails. -/
def UniversalCoverage : Prop :=
  ∀ {Source : Type} (acceptedSafe : Source → Prop)
    (lower : Source → Option Rattle.Language.Function)
    (describes : Source → Describes Use)
    (permissions : Source → Local → Path → Permissions),
    SafeRustCoverage acceptedSafe lower describes permissions
    ↔ (∀ src, acceptedSafe src → (lower src).isSome = true)
      ∧ ∀ src f,
          acceptedSafe src
          → lower src = some f
          → SourceTraces f (describes src) (permissions src)

end Rust.Correctness
