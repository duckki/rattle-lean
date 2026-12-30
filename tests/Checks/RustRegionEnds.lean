-- Local: Mixed slice offsets, predecessor evidence and register lower bounds.
import Rust.Proofs.Coverage.RegionInputs

namespace Tests.RegionEnds
open Rust Rust.Translation Rust.Borrow Rust.Borrow.Places Rust.Coverage

-- The same element at the shortest length cannot have two loan paths.
example : !Slice.fixed 1 1 1 1 true := by decide +kernel
example : !Slice.fixed 1 1 1 2 false := by decide +kernel
example : Slice.fixed 1 1 1 3 false := by decide +kernel
example : Slice.position 1 1 1 false = Slice.position 1 1 2 true := by decide +kernel
example : Slice.position 1 1 0 false ≠ Slice.position 1 1 1 true := by decide +kernel
example : Slice.slot 1 1 1 0 = 0 := by decide +kernel
example : Slice.slot 1 1 2 1 = 1 := by decide +kernel
example : Slice.slot 1 1 4 1 = Slice.slot 1 1 4 2 := by decide +kernel

open Miri.MIR in
private def witnessed (prior : Nat) (i := 1) (m := 1) (extra := false)
    (after : StatementKind := .Nop) : Bool :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let first : Statement := ⟨info,.Assign ⟨3,#[]⟩
    (.Ref .Erased .Shared ⟨i,#[.Deref,.ConstantIndex 0 prior false]⟩)⟩
  let last : Statement := ⟨info,.Assign ⟨4,#[]⟩
    (.Ref .Erased (.Mut .Default) ⟨1,#[.Deref,.ConstantIndex 1 m true]⟩)⟩
  let branch : BasicBlock := ⟨#[],⟨info,.Goto 1 #[]⟩,false⟩
  let f : Rust.MIR.Function := ⟨"mixed",0,#[.unit,.bool,.slice 1,.ref .Mut 2,.ref .Not 1,.ref .Mut 1],
    ⟨.Runtime .Optimized,2,none,#[0,3,3,4,5],
      #[⟨#[first,⟨info,after⟩],⟨info,.Goto 1 #[]⟩,false⟩,
        ⟨#[last],⟨info,.Return⟩,false⟩] ++ (if extra then #[branch] else #[])⟩,#[]⟩
  (SliceIndices.validate (.ends 1 1) f).isSome

example : witnessed 2 := by decide +kernel
example : !witnessed 1 := by decide +kernel
example : !witnessed 2 2 := by decide +kernel
example : !witnessed 2 1 1 true := by decide +kernel
example : witnessed 1 2 2 true := by decide +kernel
example : !witnessed 2 (after := .StorageDead 1) := by decide +kernel
example : !witnessed 2 (after := .Assign ⟨1,#[]⟩ (.Use (.Move ⟨2,#[]⟩) .No)) := by decide +kernel
example : !witnessed 2 (after := .Assign ⟨2,#[]⟩ (.Use (.Move ⟨1,#[]⟩) .No)) := by decide +kernel
example : !witnessed 2 (after := .Assign ⟨2,#[.Deref]⟩ (.Use (.Copy ⟨1,#[]⟩) .No)) := by decide +kernel

private def bound (n : Nat) : Control.Links := [((0,[(0,1)]),.lower .u64 n)]
example : Control.alongEdge (bound 5) [] (bound 1) = bound 5 := by decide +kernel
example : Control.alongEdge (bound 1) [] (bound 5) = bound 5 := by decide +kernel
example : Control.alongEdge (bound 5) [0] (bound 1) = bound 1 := by decide +kernel
example : Control.alongEdge (bound 5) [0] [] = [] := by decide +kernel
example : Control.commonLinks [bound 5,bound 3] = bound 3 := by decide +kernel
example : Control.commonLinks [bound 3,bound 5] = bound 3 := by decide +kernel
example : Control.commonLinks [bound 5,[]] = [] := by decide +kernel
example : Control.commonLinks [bound 5,[((0,[(0,1)]),.lower .u32 3)]] = [] := by decide +kernel

private def proposed (m i : Nat) (back : Bool) : Option Path :=
  (Ranges.fixedPath (.ends 1 1) m i back).map Sigma.fst
example : proposed 1 1 true = none := by decide +kernel
example : proposed 2 1 true = some (.behind :: elementSlot 1) := by decide +kernel
example : proposed 2 1 false = none := by decide +kernel
example : proposed 3 1 false = some (.behind :: elementSlot 2) := by decide +kernel
example : proposed 5 3 false = proposed 5 2 true := by decide +kernel

open Rattle.Language

private def retested (link : Storage.Linear.Link) (op : BinaryOp) (rev : Bool) (i := 1) : Bool :=
  let q := {Storage.Linear.start 2 with links := fun _ _ => some link}
  let a := Operand.copy i
  let b := Operand.constant .usize 4
  let test := if rev then Rvalue.binary op .usize b a else Rvalue.binary op .usize a b
  !Ranges.keep q 0 [(0,1)] 1 (.seq (.assign 2 test) .skip)

example : retested (.lower .u64 1) .ge false := by decide +kernel
example : retested (.lower .u64 1) .lt true := by decide +kernel
example : retested (.lower .u64 1) .eq false := by decide +kernel
-- The false edge of 4 ≥ length improves the minimum to five.
example : retested (.lower .u64 1) .ge true := by decide +kernel
example : Ranges.fromGuard (Ranges.reverseTest .ge) 4 1 false = .atLeast 5 := by decide +kernel
example : Ranges.fromGuard (Ranges.reverseTest .ge) 4 1 true = .atLeast 1 := by decide +kernel
example : !retested (.lower .u64 1) .ge false 0 := by decide +kernel
example : !retested (.lower .u64 4) (.sub .strict) false := by decide +kernel
example : !retested (.number .u64 1) .ge false := by decide +kernel
example : !retested (.same 0 []) .ge false := by decide +kernel

end Tests.RegionEnds
