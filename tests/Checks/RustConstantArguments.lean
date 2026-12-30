-- Local: Recover separate closed arguments without granting nominal Copy.
import Rust.Translation.Projection.Constants
import Rust.Translation.Projection.OwnerDrops
import Rust.Proofs.Coverage.Permissions

namespace Tests.ConstantArguments
open Rust.Translation Rust.Translation.Import Miri.MIR

private def sample (mutable escaped shared : Bool) : Option Rust.MIR.Function :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let lit := Operand.Constant ⟨info.span,none,.Val (.Indirect 0 0) 1⟩
  let first := Statement.mk info (.Assign ⟨1,#[]⟩ (.Aggregate .Tuple #[lit]))
  let second := Statement.mk info (.Assign ⟨2,#[]⟩ (.Aggregate .Tuple #[.Copy ⟨1,#[]⟩]))
  let fn := Operand.Constant ⟨info.span,none,.Val .ZeroSized 0⟩
  let call := fun (op : Operand) (k : Nat) (uw : UnwindAction) =>
    Terminator.mk info (.Call fn #[⟨info.span,op⟩] ⟨0,#[]⟩ (some k) uw .Normal info.span)
  let inspect := Statement.mk info (.Assign ⟨3,#[]⟩ (.Ref .Erased .Shared ⟨1,#[]⟩))
  let blocks : Array BasicBlock := #[
    ⟨#[first,second],call (.Copy ⟨2,#[]⟩) 1 (if shared then .Cleanup 1 else .Continue),false⟩,
    ⟨if escaped then #[inspect] else #[],call (.Move ⟨2,#[]⟩) 2 .Continue,false⟩,
    ⟨#[],⟨info,.Return⟩,false⟩]
  let m : Rust.MIR.Function := ⟨"args",0,#[.unit,.bool,.aggregate (.tuple 1) [1],
    .ref .Not 2,.aggregate (.tuple 1) [2]],
    ⟨.Runtime .Optimized,0,none,#[0,2,4,3],blocks⟩,#[]⟩
  let item : OpenItem := {
    name := m.name, definition := 0, dropBody := false
    types := #[], constants := #[], storage := #[.allocation 0], scopes := 1, body := m.body
    immutableBytes? := some #[if mutable then none else some 1], spans := #[⟨"args",0,0⟩]}
  ConstantArguments.recover item m

private def independent : Bool := (sample false false false).any fun m => Id.run do
  let #[a,b,_] := m.body.basicBlocks | return false
  let .Call _ #[⟨_,.Move p⟩] .. := a.terminator.kind | return false
  let .Call _ #[⟨_,.Move q⟩] .. := b.terminator.kind | return false
  let #[_,⟨_,.Assign dest (.Aggregate _ #[.Move arg])⟩] := b.statements | return false
  return p.localId == 2 && q == dest && q.localId == 5 && arg.localId == 4 &&
    m.body.locals == #[0,2,4,3,2,4]

example : independent := by decide +kernel
example : (sample true false false).isNone := by decide +kernel
example : (sample false true false).isNone := by decide +kernel
example : (sample false false true).isNone := by decide +kernel

private def header (ty : Rust.MIR.Ty) (field : Nat) : Bool :=
  let f : Rust.MIR.Function := ⟨"header",0,#[.unit,ty],⟨.Runtime .Optimized,1,none,#[0,1],#[]⟩,#[]⟩
  Projection.isBoxHeader f ⟨1,#[.Field field 0]⟩

example : header (.borrowAllocated 0 0) 0 := by decide +kernel
example : !header (.borrowAllocated 0 0) 1 := by decide +kernel
example : !header (.aggregate (.tuple 1) [0]) 0 := by decide +kernel

open Rust.Coverage

private def allocOwner (target := 0) (replace := false) (index := 1) : Rust.MIR.Function :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let drop : TerminatorKind := .Drop ⟨1,#[.Field index 2]⟩ 1 (.Cleanup 2) replace none
  let blocks : Array BasicBlock :=
    #[⟨#[],⟨info,drop⟩,false⟩,⟨#[],⟨info,.Return⟩,false⟩,⟨#[],⟨info,.UnwindResume⟩,true⟩]
  ⟨"drop",0,#[.unit,.borrowAllocated target 2,.ref .Not 0],
    ⟨.Runtime .Optimized,1,none,#[0,1],blocks⟩,#[]⟩

private def itemFor (m : Rust.MIR.Function) : OpenItem := {
  name := m.name, definition := 0, dropBody := false
  types := m.types.map fun t => {display := "field", function := none, shape? := some t}
  constants := #[], storage := #[], spans := #[⟨"args",0,0⟩], scopes := 1, body := m.body}

private def sites (m : Rust.MIR.Function) := (itemFor m).allocatorSites (ownerDrops m)
example : sites (allocOwner 0) = [(3,0,1,2)] := by decide +kernel
example : sites (allocOwner 0 true) = [] := by decide +kernel
example : sites (allocOwner 0 false 0) = [] := by decide +kernel
example : sites (allocOwner 2) = [] := by decide +kernel

private def accepted (name : String) (source : CallSource) (key : Nat) (tmp := 2) : Bool :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let take := Statement.mk info (.Assign ⟨2,#[]⟩ (.Ref .Erased (.Mut .Default) ⟨1,#[]⟩))
  let fn := Operand.Constant ⟨info.span,none,.Val .ZeroSized 3⟩
  let arg : SpannedOperand := ⟨info.span,.Move ⟨tmp,#[]⟩⟩
  let call := TerminatorKind.Call fn #[arg] ⟨0,#[]⟩ (some 1) .Continue source info.span
  let blocks : Array BasicBlock := #[⟨#[take],⟨info,call⟩,false⟩,⟨#[],⟨info,.Return⟩,false⟩]
  let m : Rust.MIR.Function := ⟨"take",0,#[.unit,.bool,.ref .Mut 1,.fnDef (.direct 7 [])],
    ⟨.Runtime .Optimized,1,none,#[0,1,2],blocks⟩,#[]⟩
  let item := itemFor m
  let symbol : FunctionRef := {definition := 7,path := name}
  destructorLoan {item with types := item.types.setIfInBounds 3 {display := name, function := some symbol}}
    m {} 0 key []

example : accepted "std::ops::Drop::drop" .Misc 1 := by decide +kernel
example : !accepted "std::ops::Drop::drop" .Normal 1 := by decide +kernel
example : !accepted "std::ops::Drop::drop" .Misc 2 := by decide +kernel
example : !accepted "std::ops::Drop::drop" .Misc 1 1 := by decide +kernel
example : !accepted "other" .Misc 1 := by decide +kernel

end Tests.ConstantArguments
