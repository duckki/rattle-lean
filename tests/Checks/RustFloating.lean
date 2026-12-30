-- Local: Float arithmetic checks both inputs and the destination for every outcome.
import Rust.Proofs.Coverage.Callers

namespace Tests.Floating
open Rust Rust.Coverage Rust.Translation Rust.Translation.Import
open Rattle.Language Rust.Storage Rust.Storage.Linear Rust.References

private def fixture : Rust.MIR.Function :=
  ⟨"arithmetic",0,#[.unit],⟨.Runtime .Optimized,0,none,#[0],
    #[⟨#[],⟨⟨⟨0⟩,0⟩,.Return⟩,false⟩]⟩,#[]⟩

private def checks (op : BinaryOp) (fmt : Rattle.Ieee.Format)
    (rhs output : Ty) (temporary := false) (missing := false) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let t := Ty.float fmt
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[t,rhs],t,[output,t],.skip⟩
    let frame := Linked.frame image f [] (.scalar t)
    let code := if temporary then
        Body.seq (.assign 3 (.operand (.copy 2))) (.seq (.return (.copy 3)) .skip)
      else Body.seq (.return (.copy 2)) .skip
    let code := Body.seq (.assign 2 (.binary op t (.copy 0) (.copy 1))) code
    let result := if temporary then 3 else 2
    let events : Linear.Trace := [(0,⟨[],.copy⟩)] ++
      (if missing then [] else [(1,⟨[],.copy⟩)]) ++
      [(result,⟨[],.write⟩),(result,⟨[],.move⟩)]
    (Linear.segment frame (signatures .empty (fun _ => none)) 2 .closed 10 []
        (start 2) events code).isSome

private abbrev single := Ty.float .binary32
private abbrev double := Ty.float .binary64

example : checks (.mul .any_nan) .binary64 double double := by decide +kernel
example : checks (.add .any_nan) .binary32 single single := by decide +kernel
example : checks (.div .any_nan) .binary32 single single true := by decide +kernel
example : checks (.sub .any_nan) .binary64 double double true := by decide +kernel
example : !checks (.mul .any_nan) .binary64 single double := by decide +kernel
example : !checks (.mul .any_nan) .binary64 double single := by decide +kernel
example : !checks (.mul .any_nan) .binary64 double double false true := by decide +kernel
example : !checks (.mul .strict) .binary32 single single := by decide +kernel

private def rounded (actual source dest result : Ty) (missing := false) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let code := Body.seq (.assign 1 (.rounding_cast .strict source dest (.copy 0)))
      (.seq (.return (.copy 1)) .skip)
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[actual],result,[result],code⟩
    let frame := Linked.frame image f [] (.scalar result)
    let events : Linear.Trace := (if missing then [] else [(0,⟨[],.copy⟩)]) ++
      [(1,⟨[],.write⟩),(1,⟨[],.move⟩)]
    (Linear.segment frame (signatures .empty (fun _ => none)) 1 .closed 6 []
      (start 1) events code).isSome

example : rounded (.int .i32) (.int .i32) single single := by decide +kernel
example : rounded (.int .u128) (.int .u128) single single := by decide +kernel
example : rounded (.int .i128) (.int .i128) double double := by decide +kernel
example : !rounded (.int .i32) (.int .u32) single single := by decide +kernel
example : !rounded (.int .i32) (.int .i32) single double := by decide +kernel
example : !rounded (.int .u16) (.int .u16) double double true := by decide +kernel
-- A floating operand can be NaN and fail strict rounding.
example : !rounded single single double double := by decide +kernel

end Tests.Floating
