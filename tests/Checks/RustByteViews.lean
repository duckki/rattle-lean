-- Local: Reinterpreting initialized products checks both byte layouts.
import Rust.Proofs.Coverage.Arithmetic
import Rust.Proofs.Coverage.LinkedFrame
import Rust.Proofs.Coverage.Instantiation
import Rust.Translation.Projection.Caller

namespace Tests.ByteViews
open Rust Rust.Coverage Rust.Translation Rust.Translation.Import
open Rattle.Language

private def fixture : Rust.MIR.Function :=
  ⟨"view",0,#[.unit],⟨.Runtime .Optimized,0,none,#[0],
    #[⟨#[],⟨⟨⟨0⟩,0⟩,.Return⟩,false⟩]⟩,#[]⟩

private def pair := Concrete.instance_of 50 (to_args [])

private def cast (a b : Concrete) (fields : List Ty := [.int .u8,.int .u8]) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let defn : TypeDefinition := ⟨⟨0,[]⟩,[fields],default_repr,false⟩
    let image := {image with declarations := [⟨50,"Record",.type_definition defn⟩]}
    let f : Rattle.Language.Function := ⟨⟨2,[]⟩,[.generic 0],.generic 1,[],.skip⟩
    let frame := Linked.frame image f [some a,some b] b
    let rv := Rvalue.intrinsic (.transmute (.generic 0) (.generic 1)) [.copy 0]
    (Arithmetic.check frame rv).any fun e => decide (e.types = [a] ∧ e.result = b)

-- A pointer wrapper can be packed and unpacked without exposing its
-- address as an integer or inferring that a raw pointer is non-null.
example : cast pair (.scalar .raw_pointer) [.raw_pointer] := by decide +kernel
example : cast (.scalar .raw_pointer) pair [.raw_pointer] := by decide +kernel
-- Trailing unit fields contribute no bytes. Padding or an additional
-- data field cannot disappear through the same rule.
example : cast pair (.scalar .raw_pointer) [.non_null,.unit,.unit] := by decide +kernel
example : cast (.scalar .raw_pointer) pair [.raw_pointer,.unit] := by decide +kernel
example : !(cast (.scalar .raw_pointer) pair [.raw_pointer,.bool]) := by decide +kernel
example : !(cast pair (.scalar (.int .u64)) [.raw_pointer]) := by decide +kernel
example : !(cast pair (.scalar .non_null) [.raw_pointer]) := by decide +kernel
example : !(cast (.scalar .raw_pointer) pair [.non_null]) := by decide +kernel
example : cast pair (.scalar (.int .u16)) := by decide +kernel
example : cast (.scalar (.int .u16)) pair := by decide +kernel
example : cast (.scalar (.int .i32)) (.scalar (.float .binary32)) := by decide +kernel
example : cast (.scalar (.float .binary32)) (.scalar (.int .u32)) := by decide +kernel
example : cast (.array_of (.scalar (.int .i8)) 4) (.scalar (.int .u32)) := by decide +kernel
example : !(cast pair (.scalar (.int .u32))) := by decide +kernel
-- A byte of padding, a restricted decoder, and provenance-carrying
-- storage each preclude a general representation change.
example : !(cast pair (.scalar (.int .u32)) [.int .u16,.int .u8]) := by decide +kernel
example : !(cast (.scalar (.int .u16)) pair [.int .u8,.bool]) := by decide +kernel
example : !(cast (.scalar .raw_pointer) (.scalar (.int .u64))) := by decide +kernel
example : !(cast (.scalar (.int .u64)) (.scalar .non_null)) := by decide +kernel
private def reboundPointer (field : Ty) (wrap : Bool := false) : Bool :=
  (Rust.translate #[fixture]).toOption.any
    fun image =>
      let defn : TypeDefinition := ⟨⟨0,[]⟩,[[field,.unit]],default_repr,false⟩
      let nonNull := {defn with variants := [[Ty.non_null,.unit]]}
      let image :=
        {
          image with
            declarations :=
              [
                ⟨50,"Pointer",.type_definition defn⟩,
                ⟨51,"NonNull",.type_definition nonNull⟩
              ]
        }
      let wrapped := Concrete.instance_of 51 (to_args [])
      let dst := if wrap then .generic 1 else Ty.non_null
      let f : Rattle.Language.Function :=
        ⟨⟨2,[]⟩,[.generic 0],dst,[.raw_pointer,dst],.skip⟩
      let frame :=
        Linked.frame image f [some pair,some wrapped]
          (if wrap then wrapped else .scalar .non_null)
      let body :=
        Body.seq (.assign 1 (.intrinsic (.transmute (.generic 0) .raw_pointer) [.copy 0]))
          (.seq (.assign 2 (.intrinsic (.transmute .raw_pointer dst) [.copy 1]))
            (.seq (.return (.copy 2)) .skip))
      let events : Linear.Trace :=
        [(0,⟨[],.copy⟩),(1,⟨[],.write⟩), (1,⟨[],.copy⟩),(2,⟨[],.write⟩),(2,⟨[],.move⟩)]
      (Linear.segment frame (DirectCalls.none .empty) 1 .closed 12 []
        (Rust.Storage.Linear.start 1) events body).isSome

example : reboundPointer .non_null := by decide +kernel
example : !reboundPointer .raw_pointer := by decide +kernel
example : reboundPointer .non_null true := by decide +kernel

example : !(cast (.scalar (.maybe_nan .binary32)) (.scalar (.int .u32))) := by
  decide +kernel

private def wideFixture (field : Ty) : Option Rattle.MIR := do
  let image ← (Rust.translate #[fixture]).toOption
  let input : TypeDefinition := ⟨⟨0,[]⟩,[[field,.usize]],default_repr,false⟩
  let data := {input with variants := [[Ty.raw_pointer,.usize]]}
  let nonNull := {input with variants := [[Ty.non_null,.usize]]}
  let wrapper : TypeDefinition := ⟨⟨1,[]⟩,[[.generic 0,.unit]],default_repr,false⟩
  return {
    image with
      declarations :=
        [
          ⟨50,"WideInput",.type_definition input⟩,
          ⟨51,"RawWide",.type_definition data⟩,
          ⟨52,"Wrapper",.type_definition wrapper⟩,
          ⟨53,"NonNullWide",.type_definition nonNull⟩
        ]
  }

private def patchedPointer : Option Bool := do
  let image ← wideFixture .raw_pointer
  let c := Concrete.instance_of 50 (to_args [])
  let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[.raw_pointer],.unit,[.non_null],.skip⟩
  let frame := Linked.frame image f [] (.scalar .unit)
  let addr := Rust.Storage.Linear.Link.interior 7 24 true
  let length := Rust.Storage.Linear.Link.number .u64 3
  let q :=
    ((Rust.Storage.Linear.start 1).saveAs 1
      (.saved [([(0,0)],.projected 7 []), ([(0,1)],length)])).record
      0 [] addr
  let field := Place.field_of (.deref (.copy 1) (.named 50)) 0 0
  let write ← Linear.partWriter frame .empty [(1,1,c)] q field (.copy 0)
  return (write.next.memory.entry 1).fields == [([(0,0)],addr), ([(0,1)],length)]

#guard patchedPointer == some true

private def wideAddress (field : Ty) : Option Rust.Storage.Linear.Trail := do
  let image ← wideFixture field
  let wrapped := Concrete.instance_of 52 (to_args [pair])
  let raw := Concrete.instance_of 51 (to_args [])
  (Transmutation.rawAddress (Linked.declarations image) raw 4 wrapped).map (·.1)

example : wideAddress .non_null = some [(0,0)] := by decide +kernel
example : wideAddress .raw_pointer = none := by decide +kernel

private def reboundWide (field : Ty) : Bool :=
  (wideFixture field).any
    fun image =>
      let raw := Concrete.instance_of 51 (to_args [])
      let nonNull := Concrete.instance_of 53 (to_args [])
      let wrapped := Concrete.instance_of 52 (to_args [nonNull])
      let f : Rattle.Language.Function :=
        ⟨⟨3,[]⟩,[.generic 0],.generic 2,[.generic 1,.generic 2],.skip⟩
      let frame := Linked.frame image f [some pair,some raw,some wrapped] wrapped
      let body :=
        Body.seq (.assign 1 (.intrinsic (.transmute (.generic 0) (.generic 1)) [.copy 0]))
          (.seq (.assign 2 (.intrinsic (.transmute (.generic 1) (.generic 2)) [.copy 1]))
            (.seq (.return (.copy 2)) .skip))
      let events : Linear.Trace :=
        [(0,⟨[],.copy⟩),(1,⟨[],.write⟩), (1,⟨[],.copy⟩),(2,⟨[],.write⟩),(2,⟨[],.move⟩)]
      (Linear.segment frame (DirectCalls.none .empty) 1 .closed 12 []
        (Rust.Storage.Linear.start 1) events body).isSome

#guard reboundWide .non_null
#guard !reboundWide .raw_pointer

private def importedPointer (marked wide : Bool) : Option (List Concrete) := do
  let raw := Rust.MIR.Ty.raw .Not (if wide then 2 else 0)
  let slice := Rust.MIR.Ty.slice 0
  let body := {fixture.body with argumentCount := 1, locals := #[0,1]}
  let src := {fixture with types := #[.unit,raw,slice], body}
  let item : OpenItem :=
    {
      name := src.name,
      definition := 0,
      dropBody := false,
      constants := #[],
      storage := #[],
      spans := #[],
      scopes := 1,
      body,
      types :=
        #[
          {display := "unit", function := none, shape? := some .unit},
          {
            display := "raw",
            function := none,
            shape? := some raw,
            nonNullRaw? := some marked
          },
          {display := "slice", function := none, shape? := some slice}
        ]
    }
  let emitted ← (item.forEmission src).toOption
  let image ← (Rust.translate #[emitted]).toOption
  let f := (← image.functions.head?).item
  let D := Linked.declarations image
  let env ← instantiate D f.generics []
  let param ← concrete_type D.target env (← f.parameters.head?)
  if wide then (← variants_of D param).head? else some [param]

example : importedPointer true false = some [.scalar .non_null] := by decide +kernel
example : importedPointer false false = some [.scalar .raw_pointer] := by decide +kernel

example : importedPointer true true = some [.scalar .non_null, .scalar (.int .u64)] := by
  decide +kernel

example
    : importedPointer false true = some [.scalar .raw_pointer, .scalar (.int .u64)] := by
  decide +kernel
private def subview (a : Concrete) (offset : Nat) (b : Concrete)
    (fields : List Ty := [.int .u16,.int .u16]) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let defn : TypeDefinition := ⟨⟨0,[]⟩,[fields],default_repr,false⟩
    let image := {image with declarations := [⟨50,"Record",.type_definition defn⟩]}
    (ByteViews.writable (Linked.declarations image) a offset b .value).isSome

-- Successful views provide both the read proof and the replacement proof.
example : subview (.scalar (.int .u16)) 1 (.scalar (.int .u8)) := by decide +kernel
example : subview (.scalar (.int .i32)) 0 (.scalar (.float .binary32)) := by decide +kernel
example : subview pair 2 (.scalar (.int .i16)) := by decide +kernel
example : subview (.array_of (.scalar (.int .u32)) 2) 4 pair := by decide +kernel
-- Out of bounds, misaligned offset, insufficient base alignment.
example : !(subview (.scalar (.int .u16)) 2 (.scalar (.int .u8))) := by decide +kernel
example : !(subview (.scalar (.int .i32)) 1 (.scalar (.int .i16))) := by decide +kernel
example : !(subview pair 0 (.scalar (.int .u32))) := by decide +kernel
-- Padding, restricted data, and pointers in either role stay out.
example : !(subview pair 1 (.scalar (.int .u8)) [.int .u16,.int .u8]) := by decide +kernel
example : !(subview pair 0 (.scalar .bool)) := by decide +kernel
example : !(subview (.scalar .raw_pointer) 0 (.scalar (.int .u8))) := by decide +kernel
example : !(subview (.scalar (.int .u64)) 0 (.scalar .raw_pointer)) := by decide +kernel

private def conversion : Rattle.Language.Function :=
  let op := Rvalue.intrinsic (.transmute (.generic 0) (.generic 1)) [.copy 0]
  ⟨⟨2,[]⟩,[.generic 0],.generic 1,[.generic 1],
    .seq (.assign 1 op) (.seq (.return (.copy 1)) .skip)⟩

private def admits (a b : Concrete) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let defn : TypeDefinition := ⟨⟨0,[]⟩,[[.int .u8,.int .u8]],default_repr,false⟩
    let image := {image with declarations := [⟨50,"Record",.type_definition defn⟩]}
    (Symbolic.instantiateWith image conversion [a,b]).isSome

example : Symbolic.plainCasts conversion = [(0,1)] := by decide +kernel
example : admits pair (.scalar (.int .u16)) := by decide +kernel
example : !admits pair (.scalar (.int .u32)) := by decide +kernel
example : !admits (.scalar (.int .u8)) (.scalar .bool) := by decide +kernel
example : !admits (.scalar .raw_pointer) (.scalar (.int .u64)) := by decide +kernel

end Tests.ByteViews
