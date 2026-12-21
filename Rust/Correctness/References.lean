-- Local: Correctness statements for the Rust adaptation of Rattle.
module

public import Rust.Logic.References
public import Rust.Correctness.Coverage

@[expose] public section
namespace Rust.Correctness

open Rattle Rattle.Language Rattle.Triples.State Rattle.Ownership Rattle.Checker
open Rust.Borrow Rust.Borrow.Places Rust.Transfers

/-- Derive the actual checker judgment from type-specific ownership,
    typing of the load and its continuation, and all-local coverage. -/
def ReferenceSafety {C : Type} {D : Declarations} {interpret : C → Pred C} {m : RunClaims}
    {contracts : Contracts C} {Z : Scene D (Stored.setting interpret D m contracts)}
    (laws : HolderLaws Z) (s : Checker.State) (around : Around)
    (goal : Ends → Models → Prop) (f : Language.Function) (xs : Traces)
    (desc : Describes Use) (permissions : Local → Path → Permissions)
    : Prop :=
  FrameMatches Z s around f
  → References.Load Z s f.body xs
  → (∀ i, i < (local_types f).length → desc f.body i (xs i))
  → Covered (some f) desc permissions
  → Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function))

/-- For an independent derivation, it suffices that the registers are
    initialized. The reference contract still has to supply all bytes. -/
def InitializedSafety {C : Type} {D : Declarations} {interpret : C → Pred C}
    {m : RunClaims} {contracts : Contracts C}
    {Z : Scene D (Stored.setting interpret D m contracts)} (laws : HolderLaws Z)
    (s : Checker.State) (around : Around) (goal : Ends → Models → Prop)
    (f : Language.Function) (xs : Traces) (i : Local) (P : Value → Pred C)
    : Prop :=
  FrameMatches Z s around f
  → i < f.parameters.length
  → Rattle.Sep.Statements.local_type Z.typing.frame i = some (.scalar .non_null)
  → References.ReferenceTo Z s i P
  → References.Using Z P [i] f.body xs
  → (∀ j,
      j < Z.typing.frame.locals.length
      → (fromEntry (decide (j < f.parameters.length)) (xs j)).isSome = true)
  → Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function))

/-- One referent supplies reads, reborrows and, with full ownership, stores.
    In-memory bindings use the place interpretation at their stack slot. -/
def ProjectedSafety {C : Type} {D : Declarations} {interpret : C → Pred C} {m : RunClaims}
    {contracts : Contracts C} {Z : Scene D (Stored.setting interpret D m contracts)}
    (laws : HolderLaws Z) (s : Checker.State) (around : Around)
    (goal : Ends → Models → Prop) (f : Language.Function) (xs : Traces)
    (desc : Describes Use) (permissions : Local → Path → Permissions)
    (i : Local) (P : Value → Pred C)
    : Prop :=
  FrameMatches Z s around f
  → i < f.parameters.length
  → Rattle.Sep.Statements.local_type Z.typing.frame i = some (.scalar .non_null)
  → References.ReferenceTo Z s i P
  → References.Using Z P [i] f.body xs
  → (∀ j, j < (local_types f).length → desc f.body j (xs j))
  → Covered (some f) desc permissions
  → Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function))

abbrev ThroughSafety {C : Type} {D : Declarations} {interpret : C → Pred C}
    {m : RunClaims} {contracts : Contracts C}
    {Z : Scene D (Stored.setting interpret D m contracts)} (laws : HolderLaws Z)
    (s : Checker.State) (around : Around) (goal : Ends → Models → Prop)
    (f : Language.Function) (xs : Traces) (desc : Describes Use)
    (permissions : Local → Path → Permissions) (i : Local) (c : Concrete)
    (exclusive : Bool) :=
  ProjectedSafety laws s around goal f xs desc permissions i
    (References.Referent C D c exclusive)

end Rust.Correctness
