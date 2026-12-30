-- Local: Emit page mappings, Box operations, memory intrinsics and initialization methods.
module

public import Rust.Translation.Emit.Places

@[expose] public section
namespace Rust.TypedBody.Emit

open Miri.MIR
open Rust.Translation (slotTy srcTy reg placeTy)

-- Boxes use Rattle page mappings. Allocate one byte for a zero-sized
-- value to give it a non-null address without a special pointer value.
def nonemptyMapping (size empty usize : Nat) : List Rattle.Typed.Statement :=
  [
    .assign empty (.binary .eq (.copy size) (.constant usize 0)),
    .branch (.move empty) (seq [.assign size (.operand (.constant usize 1))]) .skip
  ]

def mappingSize (e size : Nat) (count : Option Nat := none)
    : M (List Rattle.Typed.Statement) := do
  let op :=
    Rattle.Typed.Statement.call size (.function ((← get).first + 15) (args [← ty e])) []
  if count.isNone && ((← srcTy e) matches .bool | .int _ | .float _) then return [op]
  let mut code := [op]
  if let some length := count then
    code := code ++ [.assign size (.binary (.mul .strict) (.copy size) (.copy length))]
  let usize ← term (.scalar .usize)
  let empty ← fresh (← term (.scalar .bool))
  return code ++ nonemptyMapping size empty usize

def mapStorage (ptr size : Nat) : M Unit := do
  let first := (← get).first
  emit (.call ptr (.function (first + 13) (args [])) [.move size])
  let usize ← term (.scalar .usize)
  let addr ← fresh usize
  emit (.call addr (.function (first + 12) (args [])) [.copy ptr])
  let null ←
    assignTemp (← term (.scalar .bool)) (.binary .eq (.move addr) (.constant usize 0))
  emit (.branch (.move null) (seq [.abort]) .skip)

-- Unlike an owning Box, a local has its exact size, even for a ZST.
def slotSize (i : LocalId) (size : Nat) : M Rattle.Typed.Statement := do
  return .call size (.function ((← get).first + 15) (args [← ty (← slotTy i)])) []

def releaseMapped (i : LocalId) : M (List Rattle.Typed.Statement) := do
  let size ← fresh (← term (.scalar .usize))
  let unit ← fresh (← term (.scalar .unit))
  return [
    ← slotSize i size,
    .call unit (.function ((← get).first + 14) (args [])) [.move (← reg i),.move size]
  ]

def releaseFrame : M (List Rattle.Typed.Statement) := do
  let s ← get
  return (← (s.mapped.filter (!s.inactive.contains ·)).mapM releaseMapped).flatten

def newBox (p : Place) (e : TyId) (x : Rattle.Typed.Operand) : M Unit := do
  let t ← placeTy p
  let .boxed inner ← srcTy t | throw "expected Box destination"
  unless inner == e do
    throw "Box element mismatch"
  let size ← fresh (← term (.scalar .usize))
  for st in ← mappingSize e size do
    emit st
  -- The mapping can be null. Only the successful branch produces a Box.
  let ptr ← fresh (← term (.pointer true (← ty e)))
  mapStorage ptr size
  emit (.write (.deref (.variable ptr) (← ty e)) x)
  write p fun v => .assign v (.operand (.move ptr))

def freeBox (e : TyId) (x : Rattle.Typed.Operand) (count : Option Nat := none)
    : M (List Rattle.Typed.Statement) := do
  let first := (← get).first
  let size ← fresh (← term (.scalar .usize))
  let unit ← fresh (← term (.scalar .unit))
  return (← mappingSize e size count)
  ++ [.call unit (.function (first + 14) (args [])) [x,.move size]]

-- The bulk operations use a byte count and destination-first order.
-- Rust supplies a count in elements. Keep layout evaluation polymorphic
-- and retain the distinction between overlapping and disjoint copies.

def bulk (op : String) (xs : List Argument) : M Nat := do
  let [a,b,(count,n)] := xs | throw "bulk operation arity"
  let .int .usize ← srcTy n | throw "expected element count"
  let fill := op == "write_bytes"
  let (dst,src) := if fill || op.startsWith "copy_from" then (a,b) else (b,a)
  let .raw .Mut e ← srcTy dst.2 | throw "expected writable destination"
  if fill then
    let .int .u8 ← srcTy src.2 | throw "expected fill byte"
  else
    let .raw _ t ← srcTy src.2 | throw "expected copy source"
    unless e == t do
      throw "copy element mismatch"
  let first := (← get).first
  let size ← fresh (← ty n)
  emit (.call size (.function (first + 15) (args [← ty e])) [])
  let bytes ← assignTemp (← ty n) (.binary (.mul .strict) count (.move size))
  let item := if fill then 25 else if op.endsWith "nonoverlapping" then 24 else 23
  let result ← fresh (← term (.scalar .unit))
  emit (.call result (.function (first + item) (args [])) [dst.1,src.1,.move bytes])
  return result

def assumeTrue (arg : Argument) : M Unit := do
  let .bool ← srcTy arg.2 | throw "expected boolean assumption"
  emit (.branch arg.1 .skip (seq [.unreachable]))

-- Materialize operands before mutating either location. For replace and
-- swap the old values are transferred without running any destructor.
def memory (p : Place) (op : String) (xs : List Argument) : M Unit := do
  let dest ← placeTy p
  let unit := do
    let .unit ← srcTy dest | throw "expected unit result"
    let u ← ty dest
    write p fun v => .assign v (.operand (.constant u 0))
  -- The linked Rust allocation guard releases exactly the mapping it
  -- received. No allocator metadata or new runtime operations are needed.
  if op == "rattle_map_bytes" then
    let [(size,n)] := xs | throw "expected mapping size"
    let .int .usize ← srcTy n | throw "expected usize mapping size"
    let .raw .Mut e ← srcTy dest | throw "expected writable mapping"
    let .int .u8 ← srcTy e | throw "expected byte mapping"
    let ptr ← fresh (← ty dest)
    mapStorage ptr (← assignTemp (← ty n) (.operand size))
    return ← write p fun v => .assign v (.operand (.move ptr))
  if op == "rattle_unmap_bytes" then
    let [(ptr,t),(size,n)] := xs | throw "expected mapping and size"
    let .raw .Mut e ← srcTy t | throw "expected writable mapping"
    let .int .u8 ← srcTy e | throw "expected byte mapping"
    let .int .usize ← srcTy n | throw "expected usize mapping size"
    let .unit ← srcTy dest | throw "expected unit"
    return ← invoke p ((← get).first + 14) [] [ptr,size]
  if [
        "copy",
        "copy_nonoverlapping",
        "write_bytes",
        "copy_to",
        "copy_from",
        "copy_to_nonoverlapping",
        "copy_from_nonoverlapping"
      ].contains
      op then
    let .unit ← srcTy dest | throw "expected unit result"
    let result ← bulk op xs
    return ← write p fun v => .assign v (.operand (.move result))
  let (a,t) :: rest := xs | throw "missing memory operand"
  if op == "assume" || op == "mem_forget" then
    unless rest.isEmpty do
      throw "unexpected extra operand"
    if op == "assume" then
      assumeTrue (a,t)
    else
      let _ ← assignTemp (← ty t) (.operand a)
    return ← unit
  let pointee :=
    fun u => do
      match ← srcTy u with
      | .ref .Mut e =>
          if op.startsWith "mem_" then pure e else throw "expected raw pointer"
      | .raw k e =>
          unless !op.startsWith "mem_"
                  && (op == "read" || op == "read_unaligned" || (k matches .Mut)) do
            throw "expected writable pointer"
          pure e
      | _ => throw "expected pointer"
  let e ← pointee t
  let typ ← ty e
  let ptr ← assignTemp (← ty t) (.operand a)
  let lhs := Rattle.Typed.Place.deref (.variable ptr) typ
  match op,rest with
  | "read_unaligned",[] =>
      unless dest == e do
        throw "unaligned read type mismatch"
      invoke p ((← get).first + 29) [typ] [.move ptr]
  | "write_unaligned",[(b,u)] =>
      let .unit ← srcTy dest | throw "expected unit result"
      unless u == e do
        throw "unaligned write type mismatch"
      invoke p ((← get).first + 30) [typ] [.move ptr,b]
  | "read",[] =>
      unless dest == e do
        throw "read type mismatch"
      write p fun v => .assign v (.read lhs)
  | "write",[(b,u)] =>
      unless u == e do
        throw "write type mismatch"
      emit (.write lhs b)
      unit
  | "mem_replace",[(b,u)] | "replace",[(b,u)] =>
      unless dest == e && u == e do
        throw "replace type mismatch"
      let value ← assignTemp typ (.operand b)
      let old ← assignTemp typ (.read lhs)
      emit (.write lhs (.move value))
      write p fun v => .assign v (.operand (.move old))
  | "mem_swap",[(b,u)] | "swap",[(b,u)] =>
      unless (← pointee u) == e do
        throw "swap type mismatch"
      let other ← assignTemp (← ty u) (.operand b)
      let rhs := Rattle.Typed.Place.deref (.variable other) typ
      let x ← assignTemp typ (.read lhs)
      let y ← assignTemp typ (.read rhs)
      emit (.write lhs (.move y))
      emit (.write rhs (.move x))
      unit
  | _,_ => throw "invalid memory operation"

-- size_of_val and align_of_val evaluate their pointer argument. A slice's
-- size depends on metadata, but neither operation reads its elements.
def layoutQuery (p : Place) (align value : Bool) (target : TyId) (xs : List Argument)
    : M Unit := do
  let .int .usize ← srcTy (← placeTy p) | throw "expected usize layout result"
  let id := (← get).first + if align then 16 else 15
  if !value then
    unless xs.isEmpty do
      throw "unexpected layout argument"
    return ← invoke p id [← ty target] []
  let [(x,t)] := xs | throw "expected one layout argument"
  let .ref .Not elem ← srcTy t | throw "expected a shared layout reference"
  unless elem == target do
    throw "wrong layout referent"
  let ptr ← assignTemp (← ty t) (.operand x)
  match ← srcTy target with
  | .slice e =>
      if align then return ← invoke p id [← ty e] []
      let word ← term (.scalar .usize)
      let n ← assignTemp word (.read (.field (.variable ptr) 1 word))
      let size ← fresh word
      emit (.call size (.function id (args [← ty e])) [])
      write p fun v => .assign v (.binary (.mul .strict) (.move size) (.move n))
  | .dynamic .. =>
      -- Part zero of every implementation table is the concrete Self.
      let word ← term (.scalar .non_null)
      let table ← assignTemp word (.read (.field (.variable ptr) 1 word))
      invoke p ((← get).first + if align then 28 else 27) [] [.move table]
  | _ => invoke p id [← ty target] []

-- Model initialization with Rattle's own MaybeUninit representation.
-- Manual destruction is an explicit drop_in_place call. Neither wrapper
-- has an automatic destructor for the payload.
def storageMethod (p : Place) (method : String) (e : TyId) (ops : List Argument)
    : M Unit := do
  let t ← placeTy p
  let dest ← srcTy t
  let put := fun x => write p fun v => .assign v (.operand x)
  let first := (← get).first
  match method,ops with
  | "uninit",[] =>
      unless dest == .maybeUninit e do
        throw "invalid uninitialized storage"
      put (.constant (← ty t) 0)
  | "init",[(a,u)] =>
      unless dest == .maybeUninit e && u == e do
        throw "invalid initialization"
      invoke p (first + 26) [← ty e,← ty t] [a]
  | "assume_init",[(a,u)] =>
      unless t == e && (← srcTy u) == .maybeUninit e do
        throw "invalid assume_init"
      invoke p (first + 26) [← ty u,← ty e] [a]
  | "manual",[(a,u)] =>
      unless dest == .manuallyDrop e && u == e do
        throw "invalid ManuallyDrop"
      put a
  | "into_inner",[(a,u)] =>
      unless (← srcTy u) == .manuallyDrop e && t == e do
        throw "invalid into_inner"
      put a
  | "box_uninit",[] =>
      let .boxed inner := dest | throw "expected box"
      unless (← srcTy inner) == .maybeUninit e do
        throw "invalid box payload"
      let size ← fresh (← term (.scalar .usize))
      for st in ← mappingSize e size do
        emit st
      let ptr ← fresh (← term (.pointer true (← ty inner)))
      mapStorage ptr size
      put (.move ptr)
  | "box_assume_init",[(a,u)] =>
      let .boxed inner ← srcTy u | throw "expected box"
      unless inner == e do
        throw "wrong uninitialized box"
      let .maybeUninit payload ← srcTy e | throw "expected uninitialized box"
      unless dest == .boxed payload do
        throw "wrong box result"
      put a
  | "into_raw",[(a,u)] | "from_raw",[(a,u)] | "leak",[(a,u)] =>
      let src ← srcTy u
      unless (if method == "from_raw" then
                src == .raw .Mut e && dest == .boxed e
              else
                src == .boxed e
                && dest == (if method == "leak" then .ref .Mut e else .raw .Mut e)) do
        throw "incompatible box pointer conversion"
      if (← srcTy e) matches .dynamic .. | .slice _ then
        invoke p (first + 26) [← ty u,← ty t] [a]
      else
        put a
  | _,(a,u) :: rest =>
      let .ref k inner ← srcTy u | throw "expected storage reference"
      let manual := ["take","deref","deref_mut"].contains method
      unless (← srcTy inner) == (if manual then .manuallyDrop e else .maybeUninit e) do
        throw "wrong storage reference"
      let mutating :=
        ["write","take","deref_mut","assume_init_mut","as_mut_ptr"].contains method
      let access := if mutating then Mutability.Mut else .Not
      unless k == access do
        throw "wrong storage access"
      let ptr ← assignTemp (← ty u) (.operand a)
      let data := Rattle.Typed.Place.deref (.variable ptr) (← ty e)
      match method,rest with
      | "take",[] | "assume_init_read",[] =>
          unless t == e do
            throw "wrong read result"
          write p fun v => .assign v (.read data)
      | "write",[(x,v)] =>
          unless v == e && dest == .ref .Mut e do
            throw "wrong write type"
          emit (.write data x)
          put (.move ptr)
      | "as_ptr",[] | "as_mut_ptr",[] =>
          unless dest == .raw access e do
            throw "wrong storage pointer"
          put (.move ptr)
      | "assume_init_ref",[] | "assume_init_mut",[] | "deref",[] | "deref_mut",[] =>
          unless dest == .ref access e do
            throw "wrong storage borrow"
          put (.move ptr)
      | _,_ => throw "invalid storage operation"
  | _,_ => throw "invalid storage arguments"

end Rust.TypedBody.Emit
