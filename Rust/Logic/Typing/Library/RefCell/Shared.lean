-- Local: Model Rust 1.100.1 library/core/src/cell.rs BorrowRef and the shared Ref guard.
module

public import Rust.Logic.Typing.Library.RefCell

@[expose] public section

namespace Rust.Library.RefCell

open Rattle Rattle.Assertions Rattle.Denotation Rattle.Language Rattle.Sep.Statements
open Rattle.Trees Rattle.Triples Rattle.Triples.State Rust.Boundary

variable {C : Type}

/-- A guard permit is exclusive at its identity. Providers transfer permits
    between the cell and guard owners without creating or duplicating them. -/
structure ReaderPermits (C : Type) where
  own : Nat → Pred C
  exclusive : ∀ id, Entails (own id ∗ own id) never

instance : CoeFun (ReaderPermits C) (fun _ => Nat → Pred C) := ⟨ReaderPermits.own⟩

/-- Each live guard holds one permit outside the cell assertion. The unused permits
    stay with the cell. Their representation is supplied by the caller. -/
def permits (permit : ReaderPermits C) : List Nat → Pred C
  | [] => emp
  | id :: rest => permit id ∗ permits permit rest

/-- The stored counter is exactly the number of live reader permits.
    The permit lists name distinct guards and fit in a signed borrow counter. -/
def readers (permit : ReaderPermits C) (p : Pointer) (idle live : List Nat) : Pred C :=
  given ((idle ++ live).Nodup ∧ live.length < 2 ^ 63)
    (counterAt C p live.length ∗ permits permit idle)

def tryRead (p : Pointer) : Code Bool :=
  loadFlag p
  >>= fun bytes =>
        match read_number x86_64.endianness 8 bytes with
        | some old =>
            let next := (old + 1) % (2 ^ 64)
            if 0 < next ∧ next < 2 ^ 63 then
              writeCounter p next true
            else
              Trees.pure false
        | none => node .fault

def releaseReader (p : Pointer) : Code Value :=
  loadFlag p
  >>= fun bytes =>
        match read_number x86_64.endianness 8 bytes with
        | some n =>
            if 0 < n ∧ n < 2 ^ 63 then
              writeCounter p (n - 1) .unit
            else
              node .fault
        | none => node .fault

/-- The reader guard has a payload pointer and an immutable borrow-counter pointer. -/
structure SharedAbi where
  cell : Abi
  guard : Concrete
  valuePointer : Concrete
  borrowPointer : Concrete

def SharedAbi.guardValue (a : SharedAbi) (p : Pointer) : Value :=
  aggregate a.guard 0
    [
      aggregate a.valuePointer 0 [.ptr (a.cell.payloadAt p)],
      aggregate a.borrowPointer 0 [.ptr p]
    ]

def SharedAbi.borrow (a : SharedAbi) : List Value → Code Value
  | [.ptr p] =>
      tryRead p
      >>= fun granted =>
            if granted then Trees.pure (a.guardValue p) else aborting .user_abort
  | _ => node .fault

def dropReader (vs : List Value) : Code Value :=
  match flagPointer vs with
  | some p => releaseReader p
  | none => node .fault

def SharedAbi.borrowEffect (a : SharedAbi) (permit : ReaderPermits C)
    (p : Pointer) (id : Nat) (idle live : List Nat)
    : Effect C :=
  Effect.exact [.scalar .non_null] a.guard [.ptr p] (a.guardValue p)
    (readers permit p (id :: idle) live)
    (readers permit p idle (id :: live) ∗ permit id)

def SharedAbi.readerDropEffect (a : SharedAbi) (permit : ReaderPermits C)
    (p : Pointer) (id : Nat) (idle left right : List Nat)
    : Effect C :=
  Effect.exact [a.guard] (.scalar .unit) [a.guardValue p] .unit
    (readers permit p idle (left ++ id :: right) ∗ permit id)
    (readers permit p (id :: idle) (left ++ right))

def SharedAbi.writerEffect (a : SharedAbi) (permit : ReaderPermits C)
    (p : Pointer) (idle live : List Nat)
    : Effect C :=
  Effect.exact [.scalar .non_null] a.cell.result [.ptr p]
    (a.cell.borrowResult p (!live.isEmpty)) (readers permit p idle live)
    (if live.isEmpty then
        flag C p true ∗ permits permit idle
      else
        readers permit p idle live)

inductive SharedEntry
  | borrow
  | drop
  | tryWriter
deriving DecidableEq

def SharedAbi.provider (a : SharedAbi) (entry : SharedEntry) (vs : List Value)
    : Code Value :=
  match entry with
  | .borrow => a.borrow vs
  | .drop => dropReader vs
  | .tryWriter => a.cell.acquire vs

inductive SharedRegistered (a : SharedAbi) (permit : ReaderPermits C)
    (D : Declarations) (imports : Nat → Option SharedEntry)
    : Callee → Effect C → Prop where
  | borrow {entry id : Nat} (which : imports entry = some .borrow)
    {p : Pointer} (idle live : List Nat)
    : a.cell.InBounds D p → live.length + 1 < 2 ^ 63
      → SharedRegistered a permit D imports ⟨entry,[]⟩
          (a.borrowEffect permit p id idle live)
  | drop {entry id : Nat} (which : imports entry = some .drop)
    {p : Pointer} (idle left right : List Nat)
    : SharedRegistered a permit D imports ⟨entry,[]⟩
        (a.readerDropEffect permit p id idle left right)
  | writer {entry : Nat} (which : imports entry = some .tryWriter)
    {p : Pointer} (idle live : List Nat)
    : a.cell.InBounds D p
      → SharedRegistered a permit D imports ⟨entry,[]⟩ (a.writerEffect permit p idle live)

end Rust.Library.RefCell
