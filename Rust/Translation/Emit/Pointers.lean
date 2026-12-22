-- Local: Emit raw pointer casts, metadata operations, offsets and distances.
module

public import Rust.Translation.Emit.Places

@[expose] public section
namespace Rust.TypedBody.Emit

open Miri.MIR
open Rust.Translation (srcTy placeTy)

-- A raw pointer cast can discard metadata or preserve it. Attaching
-- new metadata requires a separate unsizing or aggregate operation.
def pointerCast (a : Rattle.Typed.Operand) (src dest : TyId) : M Rattle.Typed.Rvalue := do
  let .raw _ e ← srcTy src | throw "expected raw pointer"
  let .raw _ d ← srcTy dest | throw "expected raw pointer result"
  let wide := (← srcTy e) matches .slice _ | .dynamic ..
  if (← srcTy d) matches .slice _ | .dynamic .. then
    unless e == d || ((← srcTy e) matches .slice _) && ((← srcTy d) matches .slice _) do
      throw "incompatible pointer metadata"
  else if wide then
    let pair ← assignTemp (← ty src) (.operand a)
    return .read (.field (.variable pair) 0 (← ty dest))
  return .operand a

def pointerParts (dest : TyId) (args : List (Rattle.Typed.Operand × TyId))
    : M Rattle.Typed.Rvalue := do
  let [(data,t),(metadata,u)] := args | throw "expected data and metadata"
  let .raw kind e ← srcTy dest | throw "expected a raw pointer result"
  let .raw k d ← srcTy t | throw "expected a raw data pointer"
  unless kind == k && !((← srcTy d) matches .slice _ | .dynamic ..) do
    throw "expected thin data pointer of matching mutability"
  if (← srcTy e) matches .slice _ then
    let .int .usize ← srcTy u | throw "expected slice length"
    return .construct 0 [data,metadata]
  if (← srcTy e) matches .dynamic .. then
    let .dynMetadata object ← srcTy u | throw "missing trait metadata"
    unless object == e do
      throw "incompatible trait metadata"
    return .construct 0 [data,metadata]
  let .unit ← srcTy u | throw "expected unit metadata"
  let _ ← assignTemp (← ty u) (.operand metadata)
  return .operand data

-- Projection of a wide raw pointer preserves its data provenance.
-- Byte arithmetic changes that word alone. Address queries ignore metadata.
def pointerWords (ptr : Rattle.Typed.Operand) (t : TyId)
    : M (Rattle.Typed.Operand × Nat × Option Nat) := do
  let .raw k e ← srcTy t | throw "expected raw pointer"
  if (← srcTy e) matches .slice _ | .dynamic .. then
    let pair ← assignTemp (← ty t) (.operand ptr)
    let (data,metadata) ← rawWords k e
    let a ← assignTemp data (.read (.field (.variable pair) 0 data))
    let b ← assignTemp metadata (.read (.field (.variable pair) 1 metadata))
    return (.move a,data,some b)
  return (ptr,← ty t,none)

def distanceMethod (method : String) : Bool :=
  [
    "offset_from",
    "offset_from_unsigned",
    "byte_offset_from",
    "byte_offset_from_unsigned"
  ].contains
    method

-- Rust requires a valid distance within the same allocation (or equal
-- addresses) and an exact multiple for element offsets. Those are source
-- obligations. A zero-sized element panics, including on equal addresses.
def pointerDistance (p : Place) (method : String)
    (ops : List (Rattle.Typed.Operand × TyId)) (recover : Bool)
    : M (Option Nat) := do
  let [(ptr,t),(origin,u)] := ops | throw "expected two pointers"
  let .raw _ e ← srcTy t | throw "expected raw pointer"
  let .raw _ base ← srcTy u | throw "expected raw origin"
  let bytes := method.startsWith "byte_"
  let unsigned := method.endsWith "_unsigned"
  unless bytes || e == base do
    throw "pointer element mismatch"
  let first := (← get).first
  let word ← term (.scalar .usize)
  let result ← term (if unsigned then .scalar .usize else .scalar .isize)
  unless (← ty (← placeTy p)) == result do
    throw "wrong pointer distance result"
  let address :=
    fun x ty => do
      let (data,_,_) ← pointerWords x ty
      let addr ← fresh word
      emit (.call addr (.function (first + 12) (args [])) [data])
      pure addr
  let diff ←
    assignTemp word
      (.binary (.sub .wrapping) (.move (← address ptr t)) (.move (← address origin u)))
  let convert :=
    fun x => do
      if unsigned then
        pure x
      else
        let v ← fresh result
        emit (.call v (.function (first + 3) (args [word,result])) [.move x])
        pure v
  let delta ← convert diff
  if bytes then
    write p fun v => .assign v (.operand (.move delta))
    return none
  let size ← fresh word
  emit (.call size (.function (first + 15) (args [← ty e])) [])
  let empty ←
    assignTemp (← term (.scalar .bool)) (.binary .eq (.copy size) (.constant word 0))
  let quotient :=
    Rattle.Typed.Rvalue.binary (.div .strict) (.move delta) (.move (← convert size))
  if recover then
    let status ← fresh (← outcomeTy result)
    let value ← fresh result
    emit
      (.branch (.move empty) (seq [.assign status (.construct 0 [])])
        (seq [.assign value quotient,.assign status (.construct 1 [.move value])]))
    return some status
  emit (.branch (.move empty) (seq [.abort]) .skip)
  write p fun v => .assign v quotient
  return none

def pointerMethod (p : Place) (method : String) (ops : List (Rattle.Typed.Operand × TyId))
    : M Unit := do
  let (ptr,t) :: rest := ops | throw "missing pointer receiver"
  let first := (← get).first
  let dest ← placeTy p
  let put := fun (v : Rattle.Typed.Rvalue) => write p fun x => .assign x v
  if method == "as_ptr" || method == "as_mut_ptr" then
    let .ref kind s ← srcTy t | throw "expected slice reference"
    let .slice e ← srcTy s | throw "expected slice"
    let .raw _ u ← srcTy dest | throw "expected pointer"
    unless rest.isEmpty && e == u && (method == "as_ptr" || (kind matches .Mut)) do
      throw "invalid slice pointer"
    let pair ← assignTemp (← ty t) (.operand ptr)
    put (.read (.field (.variable pair) 0 (← ty dest)))
    return
  let .raw _ e ← srcTy t | throw "expected raw pointer"
  if method == "from_raw_parts" || method == "from_raw_parts_mut" then
    let [(count,n)] := rest | throw "expected a slice length"
    let .int .usize ← srcTy n | throw "expected usize length"
    let .ref k s ← srcTy dest | throw "expected slice reference"
    let .slice elem ← srcTy s | throw "expected slice"
    let .raw access _ ← srcTy t | throw "expected data pointer"
    unless e == elem
            && (k == .Mut) == method.endsWith "_mut"
            && (k != .Mut || access == .Mut) do
      throw "invalid slice reference constructor"
    return ← put (.construct 0 [ptr,count])
  if method == "slice_from_raw_parts" || method == "slice_from_raw_parts_mut" then
    let .raw k s ← srcTy dest | throw "expected raw slice"
    let .slice elem ← srcTy s | throw "expected slice"
    unless e == elem && (k == .Mut) == method.endsWith "_mut" do
      throw "invalid raw slice constructor"
    return ← put (← pointerParts dest ops)
  if method == "len" && rest.isEmpty then
    let .slice _ ← srcTy e | throw "expected raw slice"
    let .int .usize ← srcTy dest | throw "expected usize length"
    let pair ← assignTemp (← ty t) (.operand ptr)
    return ← put (.read (.field (.variable pair) 1 (← ty dest)))
  if ["cast","cast_const","cast_mut"].contains method && rest.isEmpty then
    return ← put (← pointerCast ptr t dest)
  let (ptr,data,metadata) ← pointerWords ptr t
  let rebuild :=
    fun v => do
      unless dest == t do
        throw "pointer type mismatch"
      match metadata with
      | none => put (.operand (.move v))
      | some m => put (.construct 0 [.move v,.move m])
  match method,rest with
  | "addr",[] => invoke p (first + 12) [] [ptr]
  | "with_addr",[(n,u)] =>
      let .int .usize ← srcTy u | throw "expected usize address"
      let v ← fresh data
      emit (.call v (.function (first + 22) (args [])) [ptr,n])
      rebuild v
  | "is_null",[] =>
      let usize ← term (.scalar .usize)
      let addr ← fresh usize
      emit (.call addr (.function (first + 12) (args [])) [ptr])
      put (.binary .eq (.move addr) (.constant usize 0))
  | _, [(n,u)] =>
      let bytes := method.startsWith "wrapping_byte_" || method.startsWith "byte_"
      unless [
                "add",
                "sub",
                "offset",
                "byte_add",
                "byte_sub",
                "byte_offset",
                "wrapping_add",
                "wrapping_sub",
                "wrapping_offset",
                "wrapping_byte_add",
                "wrapping_byte_sub",
                "wrapping_byte_offset"
              ].contains
              method do
        throw s!"unsupported pointer method {method}"
      let signed := method.endsWith "offset"
      let .int k ← srcTy u | throw "expected integer offset"
      unless dest == t && (if signed then k == .isize else k == .usize) do
        throw "wrong pointer offset signature"
      unless bytes || metadata.isNone do
        throw "element offset on unsized type"
      let v ←
        shiftPointer ptr n data (if bytes then none else some e) signed
          (method.endsWith "sub")
      rebuild v
  | _,_ => throw s!"unsupported pointer method {method}"

end Rust.TypedBody.Emit
