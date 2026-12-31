-- Local: Model the single unsplit mutable RefCell guard in Rust 1.100.1 core/src/cell.rs.
module

public import Rust.Logic.Typing.Boundary

@[expose] public section

namespace Rust.Library.RefCell

open Rattle Rattle.Assertions Rattle.Denotation Rattle.Language Rattle.Ownership
open Rattle.Sep.Statements Rattle.Trees Rattle.Triples Rattle.Triples.State
open Rust.Boundary

variable {C A : Type}

/-- Concrete types and a field offset from one lowered instance of RefCell<T>. -/
structure Abi where
  payload : Concrete
  cell : Concrete
  counter : Concrete
  borrowCell : Concrete
  valueCell : Concrete
  guard : Concrete
  valuePointer : Concrete
  borrowPointer : Concrete
  result : Concrete
  busyError : Concrete
  report : Concrete
  payloadOffset : Nat

def aggregate (ty : Concrete) (tag : Nat) (fields : List Value) : Value :=
  .aggregate ty tag (to_values fields)

def Abi.init (a : Abi) (v : Value) : Value :=
  aggregate a.cell 0
    [
      aggregate a.borrowCell 0 [aggregate a.counter 0 [.int .i64 (.pos 0)]],
      aggregate a.valueCell 0 [v]
    ]

def Abi.payloadAt (a : Abi) (p : Pointer) : Pointer :=
  offset_by p a.payloadOffset

def Abi.guardValue (a : Abi) (p : Pointer) : Value :=
  aggregate a.guard 0
    [
      aggregate a.valuePointer 0 [.ptr (a.payloadAt p)],
      aggregate a.borrowPointer 0 [.ptr p],
      .unit
    ]

def Abi.borrowResult (a : Abi) (p : Pointer) (busy : Bool) : Value :=
  if busy then
    aggregate a.result 1 [aggregate a.busyError 0 []]
  else
    aggregate a.result 0 [a.guardValue p]

def Abi.reportValue (a : Abi) (cleanup : Bool) (p : Pointer) : Value :=
  Rust.References.outcome a.report (if cleanup then none else some (.ptr (a.payloadAt p)))

/-- The caller derives these bounds from its allocated RefCell home. -/
def Abi.InBounds (a : Abi) (D : Declarations) (p : Pointer) : Prop :=
  0 < p.address ∧ p.address + (layout_for D a.cell).size < address_space D.target

/-- Obligations on instantiated layouts. A caller checks them against its
    emitted declarations. The operations and ownership proofs are shared. -/
structure Abi.WellFormed (a : Abi) (D : Declarations) : Prop where
  init : ∀ v, HasType D a.payload v → HasType D a.cell (a.init v)
  borrow : ∀ p, a.InBounds D p → ∀ busy, HasType D a.result (a.borrowResult p busy)
  report : ∀ p, a.InBounds D p → ∀ cleanup, HasType D a.report (a.reportValue cleanup p)

def counterBytes (value : Nat) : Bytes :=
  number_bytes x86_64.endianness 8 value .no_provenance

def flagValue (busy : Bool) : Nat := if busy then 2 ^ 64 - 1 else 0

def flagBytes (busy : Bool) : Bytes := counterBytes (flagValue busy)

def counterAt (C : Type) (p : Pointer) (n : Nat) : Pred C :=
  given (p.address % 8 = 0) (bytes_at C .whole p 8 (counterBytes n))

def flag (C : Type) (p : Pointer) (busy : Bool) : Pred C :=
  counterAt C p (flagValue busy)

def writeRequest (p : Pointer) (value : Nat) : Request :=
  .plain (.store p 8 8 (counterBytes value))

def writeCounter (p : Pointer) (value : Nat) (result : A) : Code A :=
  node (.op (.inl (.on_world (writeRequest p value))) (fun _ => Trees.pure result))

def writeFlag (p : Pointer) (busy : Bool) (result : A) : Code A :=
  writeCounter p (flagValue busy) result

def loadRequest (p : Pointer) : Request := .plain (.load p 8 8)

def loadFlag (p : Pointer) : Code Bytes :=
  node (.op (.inl (.on_world (loadRequest p))) Trees.pure)

def tryAcquire (p : Pointer) : Code Bool :=
  loadFlag p
  >>= fun bytes =>
        match read_number x86_64.endianness 8 bytes with
        | some 0 => writeFlag p true true
        | some _ => Trees.pure false
        | none => node .fault

-- BorrowRefMut::drop checks a negative signed counter and increments it.
def releaseCode (p : Pointer) : Code Value :=
  loadFlag p
  >>= fun bytes =>
        match read_number x86_64.endianness 8 bytes with
        | some n =>
            if n < 2 ^ 63 then
              node .fault
            else
              writeCounter p ((n + 1) % (2 ^ 64)) .unit
        | none => node .fault

def flagPointer (vs : List Value) : Option Pointer := do
  let [guard] := vs | none
  let .ptr p ← Rust.Storage.Linear.follow (some guard) [(0,1),(0,0)] | none
  return p

/-- Exact bytes of a live guard's home. Dereferencing returns this same
    assertion, so the caller can still load and drop the original guard. -/
def Abi.guardHome (a : Abi) (C : Type) (D : Declarations) (q : Pointer) (xs : Bytes)
    : Pred C :=
  let layout := layout_for D a.guard
  given (q.address % layout.align = 0) (bytes_at C .whole q layout.size xs)

def Abi.DecodesGuard (a : Abi) (D : Declarations) (p : Pointer) (xs : Bytes) : Prop :=
  let layout := layout_for D a.guard
  layout.decode (overwrite (range 0 layout.size) xs (fun _ => .uninit))
  = some (a.guardValue p)

def Abi.construct (a : Abi) : List Value → Code Value
  | [v] => Trees.pure (a.init v)
  | _ => node .fault

def Abi.acquire (a : Abi) : List Value → Code Value
  | [.ptr p] => tryAcquire p >>= fun granted => Trees.pure (a.borrowResult p (!granted))
  | _ => node .fault

def Abi.derefRequest (a : Abi) (D : Declarations) (q : Pointer) : Request :=
  let layout := layout_for D a.guard
  .plain (.load q layout.size layout.align)

def Abi.deref (a : Abi) (D : Declarations) (cleanup : Bool) : List Value → Code Value
  | [.ptr q] =>
      node
        (.op (.inl (.on_world (a.derefRequest D q)))
          fun bytes =>
            match (layout_for D a.guard).decode bytes with
            | some guard =>
                match Rust.Storage.Linear.follow (some guard) [(0,0),(0,0)] with
                | some (.ptr p) =>
                    Trees.pure
                      (Rust.References.outcome a.report
                        (if cleanup then none else some (.ptr p)))
                | _ => node .fault
            | _ => node .fault)
  | _ => node .fault

def dropGuard (vs : List Value) : Code Value :=
  match flagPointer vs with
  | some p => releaseCode p
  | none => node .fault

def Abi.newEffect (a : Abi) (C : Type) (v : Value) : Effect C :=
  Effect.exact [a.payload] a.cell [v] (a.init v) emp emp

def Abi.acquireEffect (a : Abi) (C : Type) (p : Pointer) (busy : Bool) : Effect C :=
  Effect.exact [.scalar .non_null] a.result [.ptr p] (a.borrowResult p busy)
    (flag C p busy) (flag C p true)

def Abi.derefEffect (a : Abi) (C : Type) (D : Declarations)
    (cleanup : Bool) (q p : Pointer) (xs : Bytes)
    : Effect C :=
  let owns := a.guardHome C D q xs ∗ flag C p true
  Effect.exact [.scalar .non_null] a.report [.ptr q] (a.reportValue cleanup p) owns owns

def Abi.dropEffect (a : Abi) (C : Type) (p : Pointer) : Effect C where
  params := [a.guard]
  result := .scalar .unit
  rule := .related (fun _ v => v = .unit)
  pre vs := given (flagPointer vs = some p) (flag C p true)
  post _ _ := flag C p false

inductive Entry
  | new
  | acquire
  | deref
  | drop
deriving DecidableEq

/-- Each linker assigns its import IDs. Both normal and cleanup drops
    may select the same provider. -/
def Abi.provider (a : Abi) (D : Declarations) (imports : Nat → Option Entry)
    (cleanup : Bool) (id : Nat) (args : List Value) (_ : Concrete)
    : Code Value :=
  match imports id with
  | some .new => a.construct args
  | some .acquire => a.acquire args
  | some .deref => a.deref D cleanup args
  | some .drop => dropGuard args
  | none => node .fault

/-- The linker selects effects using the instantiated ABI and owned memory.
    The payload's bytes and any further ownership can stay in the call frame. -/
inductive Registered (a : Abi) (C : Type) (D : Declarations)
    (imports : Nat → Option Entry) (cleanup : Bool)
    : Callee → Effect C → Prop where
  | new {id : Nat} (which : imports id = some .new) (v : Value)
    : Registered a C D imports cleanup ⟨id,[]⟩ (a.newEffect C v)
  | acquire {id : Nat} (which : imports id = some .acquire) {p : Pointer} (busy : Bool)
    : a.InBounds D p → Registered a C D imports cleanup ⟨id,[]⟩ (a.acquireEffect C p busy)
  | deref {id : Nat} (which : imports id = some .deref) {q p : Pointer} {xs : Bytes}
    : a.InBounds D p → a.DecodesGuard D p xs
      → Registered a C D imports cleanup ⟨id,[]⟩ (a.derefEffect C D cleanup q p xs)
  | drop {id : Nat} (which : imports id = some .drop) {p : Pointer}
    : Registered a C D imports cleanup ⟨id,[]⟩ (a.dropEffect C p)

end Rust.Library.RefCell
