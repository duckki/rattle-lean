-- Local: Emit numeric conversions, Result control flow and iterator methods.
module

public import Rust.Translation.Emit.Places

@[expose] public section
namespace Rust.TypedBody.Emit

open Miri.MIR
open Rust.Translation (srcTy placeTy)

-- The comparison target is little-endian. Reread supplies native bytes.
-- For big-endian floats swap the integer bits, preserving all NaN payloads.
def byteConversion (p : Place) (method : String) (t : TyId) (ops : List Argument)
    : M Unit := do
  let [(x,src)] := ops | throw "expected one byte conversion argument"
  let dest ← placeTy p
  let encode := method.startsWith "to_"
  let (number,bytes) := if encode then (src,dest) else (dest,src)
  unless number == t do
    throw "byte conversion scalar type mismatch"
  let .array elem count ← srcTy bytes | throw "expected a byte array"
  let .int .u8 ← srcTy elem | throw "expected u8 elements"
  let (bits,width) ←
    match ← srcTy number with
    | .int k => do pure (← ty number, Rattle.Language.width (Translation.tagType k))
    | .float fmt => do
        let k := Rattle.Language.bits_type fmt
        pure (← term (.scalar (.int k)), Rattle.Language.width k)
    | _ => throw "expected numeric byte conversion"
  unless width == count * 8 do
    throw "byte conversion width mismatch"
  let first := (← get).first
  if !method.endsWith "_be_bytes" then
    return ← invoke p (first + 26) [← ty src,← ty dest] [x]
  let input ← ty src
  let output ← ty dest
  let mut raw := x
  if input != bits then
    let tmp ← fresh bits
    emit
      (.call tmp (.function (first + (if encode then 20 else 26)) (args [input,bits]))
        [x])
    raw := .move tmp
  let swapped ← assignTemp bits (.unary .swap_bytes raw)
  if output == bits then
    write p fun v => .assign v (.operand (.move swapped))
  else
    invoke p (first + (if encode then 26 else 20)) [bits,output] [.move swapped]

def floatMethod (p : Place) (method : String) (t : TyId) (fmt : Rattle.Ieee.Format)
    (xs : List Rattle.Typed.Operand)
    : M Unit := do
  let put := fun (v : Rattle.Typed.Rvalue) => write p fun x => .assign x v
  let f ← ty t
  match method,xs with
  | "to_bits", [a] | "from_bits", [a] =>
      let bits ← term (.scalar (.int (Rattle.Language.bits_type fmt)))
      invoke p ((← get).first + 20) (if method == "to_bits" then [f,bits] else [bits,f])
        [a]
  | "is_nan", [a] => put (.unary .is_nan a)
  | "is_finite", [a] | "is_infinite", [a] =>
      let v ← assignTemp f (.unary (.abs .strict) a)
      let inf := Rattle.Ieee.to_bits fmt (.inf false)
      put
        (.binary (if method == "is_finite" then .lt else .eq) (.move v) (.constant f inf))
  | "abs", [a] => put (.unary (.abs .strict) a)
  | "sqrt", [a] => put (.unary (.sqrt .any_nan) a)
  | "min", [a,b] => put (.binary (.min .any_nan) a b)
  | "max", [a,b] => put (.binary (.max .any_nan) a b)
  | "copysign", [a,b] => put (.binary .copy_sign a b)
  | _, [a] =>
      let way : Rattle.Ieee.Rounding ←
        match method with
        | "floor" => pure .toward_negative
        | "ceil" => pure .toward_positive
        | "trunc" => pure .toward_zero
        | "round" => pure .ties_away
        | "round_ties_even" => pure .ties_even
        | _ => throw s!"unsupported float method {method}"
      put (.unary (.to_whole .any_nan way) a)
  | _, _ => throw s!"unsupported float method {method}"

def numeric (p : Place) (method : String) (t : TyId) (xs : List Rattle.Typed.Operand)
    : M Unit := do
  if let .float fmt ← srcTy t then return ← floatMethod p method t fmt xs
  let .int _ ← srcTy t | throw "integer receiver required"
  let put := fun (v : Rattle.Typed.Rvalue) => write p fun x => .assign x v
  match xs with
  | [a,b] =>
      if let some k :=
          ["overflowing_add","overflowing_sub","overflowing_mul"].idxOf? method then
        let dst ← placeTy p
        let .aggregate (.tuple 2) [v,bit] ← srcTy dst | throw "expected overflow result"
        unless v == t && ((← srcTy bit) matches .bool) do
          throw "invalid overflow pair"
        return ← invoke p ((← get).first + k) [← ty t,← ty dst] [a,b]
      let op : Rattle.Language.BinaryOp ←
        match method with
        | "wrapping_add" => pure (.add .wrapping)
        | "wrapping_sub" => pure (.sub .wrapping)
        | "wrapping_mul" => pure (.mul .wrapping)
        | "wrapping_shl" => pure (.shl .wrapping)
        | "wrapping_shr" => pure (.shr .wrapping)
        | "saturating_add" => pure (.add .saturating)
        | "saturating_sub" => pure (.sub .saturating)
        | "saturating_mul" => pure (.mul .saturating)
        | _ => throw s!"unsupported integer method {method}"
      put (.binary op a b)
  | [a] =>
      let op : Rattle.Language.UnaryOp ←
        match method with
        | "to_le" | "from_le" => return ← put (.operand a)
        | "swap_bytes" | "to_be" | "from_be" => pure .swap_bytes
        | "reverse_bits" => pure .reverse_bits
        | "leading_zeros" => pure .leading_zeros
        | "trailing_zeros" => pure .trailing_zeros
        | "count_ones" => pure .count_ones
        | _ => throw s!"unsupported integer method {method}"
      if t == (← placeTy p) then
        put (.unary op a)
      else
        let n ← assignTemp (← ty t) (.unary op a)
        put (.cast (.move n))
  | _ => throw "integer method arity"

-- ControlFlow<Residual,Output> has the same two singleton variants
-- as Result<Output,Residual>. Only the selected payload is evaluated.
def tryBranch (p : Place) (arg : Argument) : M Unit := do
  let dest ← placeTy p
  let .aggregate .result [out,residual] ← srcTy dest | throw "expected ControlFlow"
  let x ← assignTemp (← ty arg.2) (.operand arg.1)
  let flow ← fresh (← ty dest)
  let value ← fresh (← ty out)
  let stop ← fresh (← ty residual)
  let (tag,makeStop) ←
    match ← srcTy arg.2, ← srcTy residual with
    | .aggregate .option [t], .aggregate .option [never] => do
        unless t == out && ((← srcTy never) matches .aggregate .never []) do
          throw "incorrect Option residual"
        pure (1,[Rattle.Typed.Statement.assign stop (.construct 0 [])])
    | .aggregate .result [t,e], .aggregate .result [never,err] => do
        unless t == out && e == err && ((← srcTy never) matches .aggregate .never []) do
          throw "incorrect Result residual"
        let error ← fresh (← ty e)
        pure
          (
            0,[
              .assign error (.take (.payload (.variable x) 1 0 (← ty e))),
              .assign stop (.construct 1 [.move error])
            ]
          )
    | _,_ => throw "unsupported Try implementation"
  let yes :=
    seq
      [
        .assign value (.take (.payload (.variable x) tag 0 (← ty out))),
        .assign flow (.construct 0 [.move value])
      ]
  let no := seq (makeStop ++ [.assign flow (.construct 1 [.move stop])])
  emit (.switch (.variable x) (arms [(tag,yes),(1 - tag,no)] (seq [.unreachable])))
  write p fun v => .assign v (.operand (.move flow))

def fromResidual (p : Place) (arg : Argument) : M Unit := do
  let x ← assignTemp (← ty arg.2) (.operand arg.1)
  match ← srcTy arg.2, ← srcTy (← placeTy p) with
  | .aggregate .option [never], .aggregate .option [_] =>
      let .aggregate .never [] ← srcTy never | throw "expected Option<!>"
      write p fun v => .assign v (.construct 0 [])
  | .aggregate .result [never,e], .aggregate .result [_,err] =>
      let .aggregate .never [] ← srcTy never | throw "expected Result<!, E>"
      let value ← assignTemp (← ty e) (.take (.payload (.variable x) 1 0 (← ty e)))
      let error ←
        if e == err then
          pure value
        else do
          -- rustc has selected a lossless From implementation. Other
          -- conversions need their own linked body and unwind edge.
          let .int _ ← srcTy e | throw "unsupported residual conversion"
          let .int _ ← srcTy err | throw "unsupported residual conversion"
          assignTemp (← ty err) (.cast (.move value))
      write p fun v => .assign v (.construct 1 [.move error])
  | _,_ => throw "unsupported FromResidual implementation"

-- Model a borrowed iterator by its remaining slice. No element is
-- loaded by next. Advancing the length also handles zero-sized items.
def intoIter (p : Place) (arg : Argument) : M Unit := do
  let (value,t) := arg
  let out ← placeTy p
  match ← srcTy t with
  | .array _ n | .arrayParam _ n =>
      let .aggregate .arrayIter [array] ← srcTy out | throw "expected array iterator"
      unless array == t do
        throw "array iterator type mismatch"
      let word ← term (.scalar .usize)
      let mut endPos := Rattle.Typed.Operand.constant word n
      if (← srcTy t) matches .arrayParam .. then
        endPos := .move (← assignTemp word (.const_value (← ty n)))
      write p fun v => .assign v (.construct 0 [value,.constant word 0,endPos])
  | .ref k inner =>
      let .sliceIter access elem ← srcTy out | throw "expected slice iterator"
      unless k == access do
        throw "iterator mutability mismatch"
      let (e,count) ←
        match ← srcTy inner with
        | .slice e => pure (e,none)
        | .array e n => do pure (e,some (← term (.number n)))
        | .arrayParam e n => do pure (e,some (← ty n))
        | _ => throw "expected borrowed array or slice"
      unless e == elem do
        throw "iterator element mismatch"
      let rhs :=
        match count with
        | none => Rattle.Typed.Rvalue.operand value
        | some n => .to_slice value n
      write p fun v => .assign v rhs
  | _ =>
      -- The blanket IntoIterator for an iterator returns self unchanged.
      unless t == out do
        throw "iterator type mismatch"
      write p fun v => .assign v (.operand value)

-- An owning iterator stores its array and the half-open interval of
-- elements it still owns. Read the selected element only on the nonempty arm.
def arrayNext (p : Place) (arg : Argument) (back : Bool) : M Unit := do
  let (value,t) := arg
  let .ref .Mut iter ← srcTy t | throw "expected mutable iterator reference"
  let .aggregate .arrayIter [array] ← srcTy iter | throw "expected array iterator"
  let .aggregate .option [item] ← srcTy (← placeTy p) | throw "expected optional item"
  let e ←
    match ← srcTy array with
    | .array e _ | .arrayParam e _ => pure e
    | _ => throw "invalid iteration storage"
  unless item == e do
    throw "array item mismatch"
  let word ← term (.scalar .usize)
  let receiver ← assignTemp (← ty t) (.operand value)
  let base := Rattle.Typed.Place.deref (.variable receiver) (← ty iter)
  let data := Rattle.Typed.Place.field base 0 (← ty array)
  let front := Rattle.Typed.Place.field base 1 word
  let limit := Rattle.Typed.Place.field base 2 word
  let lo ← assignTemp word (.read front)
  let hi ← assignTemp word (.read limit)
  let empty ← assignTemp (← term (.scalar .bool)) (.binary .eq (.copy lo) (.copy hi))
  let next ← fresh word
  let result ← fresh (← ty (← placeTy p))
  let x ← fresh (← ty e)
  let step := if back then Rattle.Language.BinaryOp.sub .strict else .add .strict
  let index := if back then next else lo
  emit
    (.branch (.move empty) (seq [.assign result (.construct 0 [])])
      (seq
        [
          .assign next
            (.binary step (.copy (if back then hi else lo)) (.constant word 1)),
          .assign x (.take (.element data index (← ty e))),
          .write (if back then limit else front) (.move next),
          .assign result (.construct 1 [.move x])
        ]))
  write p fun v => .assign v (.operand (.move result))

def sliceNext (p : Place) (arg : Argument) (back : Bool) : M Unit := do
  let (value,t) := arg
  let .ref .Mut iter ← srcTy t | throw "expected mutable iterator reference"
  let .sliceIter access e ← srcTy iter | throw "expected borrowed iterator"
  let out ← placeTy p
  let .aggregate .option [r] ← srcTy out | throw "expected optional item"
  let .ref k elem ← srcTy r | throw "expected borrowed item"
  unless k == access && e == elem do
    throw "iterator item mismatch"
  let usize ← term (.scalar .usize)
  let item ← ty r
  let receiver ← assignTemp (← ty t) (.operand value)
  let rest := Rattle.Typed.Place.deref (.variable receiver) (← ty iter)
  let data := Rattle.Typed.Place.field rest 0 item
  let length := Rattle.Typed.Place.field rest 1 usize
  let count ← assignTemp usize (.read length)
  let empty ←
    assignTemp (← term (.scalar .bool)) (.binary .eq (.copy count) (.constant usize 0))
  let result ← fresh (← ty out)
  let prior := (← get).code
  modify fun s => {s with code := #[]}
  let start ← assignTemp item (.read data)
  let remaining ←
    assignTemp usize (.binary (.sub .strict) (.move count) (.constant usize 1))
  let offset := if back then Rattle.Typed.Operand.copy remaining else .constant usize 1
  let next ← shiftPointer (.copy start) offset item (some e) false false
  unless back do
    emit (.write data (.move next))
  emit (.write length (.move remaining))
  emit (.assign result (.construct 1 [.move (if back then next else start)]))
  let step := seq (← get).code.toList
  modify fun s => {s with code := prior}
  emit (.branch (.move empty) (seq [.assign result (.construct 0 [])]) step)
  write p fun v => .assign v (.operand (.move result))

end Rust.TypedBody.Emit
