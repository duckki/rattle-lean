-- Local: Recompose the exact family table from independent layout checks.
import Rust.Proofs.Coverage.FamilyRows
import Rust.Tools.RattleImport

namespace Tests.FamilyRows

open Rust Rust.Coverage Rust.Translation Rust.Borrow.Places

private def body (middle : Nat := 0) : Rust.MIR.Function :=
  ⟨"families",0,#[.unit,.borrowFamily],⟨.Runtime .Optimized,1,none,#[0,1,middle,1],
    #[⟨#[],⟨⟨⟨0⟩,0⟩,.Return⟩,false⟩]⟩,#[]⟩

private def family (i : Nat) : Rust.Borrow.Flow.Slot × Rust.Borrow.Flow.Family.Key :=
  ((i,field 1),1,1,[],true)

private def table := [family 3,family 0]
private def rows := FamilyRows.tasks (body 0) .whole table
rattle_batches accepted := rows [2, 5]

example : routeInput (body 0) .whole [] = some (body 0,table) :=
  FamilyRows.sound (by rattle_refl) accepted

private def ok (t : Families) (middle := 0) :=
  (FamilyRows.tasks (body middle) .whole t).all id

-- Reordering the groups, duplicating one, skipping a local, adding
-- an unknown local, and hiding a failed shape all invalidate replay.
example : !ok table.reverse := by decide +kernel
example : !ok (family 3 :: table) := by decide +kernel
example : !ok table.tail := by decide +kernel
example : !ok (family 5 :: table) := by decide +kernel
example : !ok table 2 := by decide +kernel

end Tests.FamilyRows
