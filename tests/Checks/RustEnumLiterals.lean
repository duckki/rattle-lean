-- Local: Fieldless scalar literals decode to checked constructor indices.
import Rust.Translation.Emit.Places

namespace Tests.EnumLiterals
open Rust.TypedBody.Emit

private def sum := Rust.MIR.Aggregate.adt "Ordinal" [0,0,0]
private def sparse := Rust.MIR.Aggregate.tagged "Sparse" [0,0,0] .i8 [-3,0,21]

example : scalarVariant sum 1 1 = some 1 := by decide +kernel
example : scalarVariant sum 3 1 = none := by decide +kernel
example : scalarVariant sum 0 0 = none := by decide +kernel
example : scalarVariant sparse 253 1 = some 0 := by decide +kernel
example : scalarVariant sparse 21 1 = some 2 := by decide +kernel
example : scalarVariant sparse 253 2 = none := by decide +kernel
example : scalarVariant sparse 1 1 = none := by decide +kernel
example : scalarVariant sparse 256 1 = none := by decide +kernel
example : scalarVariant (.tagged "Unsigned" [0,0] .u16 [17,65535]) 65535 2 = some 1 :=
  by decide +kernel
example : scalarVariant (.tagged "Ambiguous" [0,0] .u8 [3,3]) 3 1 = none :=
  by decide +kernel
example : scalarVariant (.adt "Payload" [0,1]) 0 1 = none := by decide +kernel

private def wrapped (bits bytes : Nat) (leaf : Rust.MIR.Ty) : Bool :=
  let f : Rust.MIR.Function :=
    ⟨"wrapper",0,#[.aggregate (.adt "Wrap" [1]) [1],.manuallyDrop 2,.aggregate (.tuple 1) [3],leaf],
      ⟨.Runtime .Optimized,0,none,#[0],#[]⟩,#[]⟩
  let result := (scalarProduct bits bytes f.types.size 0).run ⟨f,#[]⟩ |>.run
    {first := 0, layouts := #[], vars := #[],types := (Array.range f.types.size).map some}
  match result with
  | .ok (.move 1,s) => (s.code.toList matches
      [.assign 0 (.construct 0 [.constant 3 _]),.assign 1 (.construct 0 [.move 0])])
  | _ => false

example : wrapped 1 1 .bool := by decide +kernel
example : !wrapped 2 1 .bool := by decide +kernel
example : wrapped 65535 2 (.int .u16) := by decide +kernel
example : !wrapped 65536 2 (.int .u16) := by decide +kernel
example : !wrapped 7 1 (.int .u16) := by decide +kernel
example : !wrapped 7 1 (.aggregate (.tuple 2) [3,3]) := by decide +kernel
example : !wrapped 7 1 (.manuallyDrop 3) := by decide +kernel

end Tests.EnumLiterals
