-- Local: Compiler-elided singleton return values with empty marker fields.
import Rust.Proofs.Coverage.RegionInputs
import Rust.Proofs.Coverage.Callers

namespace Tests.MarkerResults
open Rust Rust.Coverage Rust.Translation Rust.Translation.Import Rust.Borrow.Places

open Miri.MIR in
private def product (fields : List Nat) (changes : List StatementKind := [])
    (term : TerminatorKind := .Return) : Rust.MIR.Function :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let block : BasicBlock :=
    ⟨(changes.map (Statement.mk info)).toArray,⟨info,term⟩,false⟩
  ⟨"marker",0,#[.aggregate (.tuple fields.length) fields,.borrowMarker,
    .borrowShared,.borrowFamily,.unit,.bool,.ref .Not 4,.raw .Not 4,.aggregate (.tuple 1) [1]],
    ⟨.Runtime .Optimized,0,none,#[0],#[block]⟩,#[]⟩

private def restored (fields : List Nat) : Bool :=
  (Projection.elidedMarkerResult (product fields)).isSome

example : restored [1] := by decide +kernel
example : restored [8,1,4] := by decide +kernel
example : !restored [4] := by decide +kernel
example : !restored [1,2] := by decide +kernel
example : !restored [1,3] := by decide +kernel
example : !restored [1,5] := by decide +kernel
example : !restored [1,6] := by decide +kernel
example : !restored [1,7] := by decide +kernel
example : (Projection.elidedMarkerResult (product [1]
    [.Assign ⟨0,#[.Field 0 1]⟩ (.Use (.Copy ⟨0,#[.Field 0 1]⟩) .No)])).isNone :=
  by decide +kernel
example : (Projection.elidedMarkerResult (product [1] [.SetDiscriminant ⟨0,#[]⟩ 0])).isNone :=
  by decide +kernel
example : (Projection.elidedMarkerResult (product [1] []
    (.Call (.Copy ⟨0,#[]⟩) #[] ⟨0,#[]⟩ (some 0) .Unreachable .Normal ⟨0⟩))).isNone :=
  by decide +kernel

example : sourceEvents (product [1]) {} 0 = some ([(0,⟨[],.write⟩),(0,⟨[],.move⟩)],[]) :=
  by decide +kernel

private def emptyRoute (xs : List Nat) : Option (List Rust.Borrow.Flow.Slot) := do
  let [(0,r)] ← routesAt (product xs) {} 0 | none
  guard (r.dest == (0,[]) && r.inputs.isEmpty && r.links.isEmpty && r.constants.isEmpty)
  return r.inactive

example : emptyRoute [1] = some [(0,field 0 ++ field 1)] := by decide +kernel
example : emptyRoute [8,1] =
    some [(0,field 0 ++ field 0 ++ field 1),(0,field 1 ++ field 1)] := by decide +kernel
example : emptyRoute [1,6] = none := by decide +kernel

open Miri.MIR in
private def constructMarker (t : Nat) (variant := 0) (active : Option Nat := none)
    (count := 0) : Option (List Rust.Borrow.Flow.Slot) := do
  let dst : Place := ⟨0,#[.Field 0 t]⟩
  let value := Rvalue.Aggregate (.Adt 30 variant #[] none active)
    (Array.replicate count (.Copy dst))
  let src := product [t] [.Assign dst value]
  let fields ← markerInitializer src .whole dst value
  let [(0,r)] ← routesAt src {} 0 | none
  guard (fields == [field 1] && r.dest == (0,field 0) &&
    r.inputs.isEmpty && r.links.isEmpty && r.constants.isEmpty)
  return r.inactive

example : constructMarker 1 = some [(0,field 0 ++ field 1)] := by decide +kernel
example : constructMarker 1 1 = none := by decide +kernel
example : constructMarker 1 0 (some 0) = none := by decide +kernel
example : constructMarker 1 (count := 1) = none := by decide +kernel
example : constructMarker 2 = none := by decide +kernel
example : constructMarker 3 = none := by decide +kernel
example : constructMarker 6 = none := by decide +kernel
example : constructMarker 8 = none := by decide +kernel

end Tests.MarkerResults
