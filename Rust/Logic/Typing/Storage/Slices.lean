-- Local: Type the index, bounds checks and footprint of a slice access.
module

public import Rust.Logic.Typing.Storage.Homes

@[expose] public section
namespace Rust.Storage
open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Denotation
open Rust.References Rust.Transfers Rust.Borrow.Places Rust.Borrow.Flow

variable {D : Declarations}

def checkIndex (count index : Local) (tail : Body) :=
  .assign count (.binary (.sub .strict) .usize (.copy count) (.copy index))
  ⨾ .assign count (.binary (.sub .strict) .usize (.copy count) (.constant .usize 1))
  ⨾ tail

/-- The exact temporary registers and places used by Rattle's
    `in_slice` and `by_address` after loading the Rust index. -/
structure SliceAccess where
  index : Local
  receiver : Local
  position : Local
  count : Local
  cursor : Local
  address : Local
  input : Place
  header : Place
  elem : Ty

namespace SliceAccess

def scratch (s : SliceAccess) := [s.position,s.count,s.cursor,s.address]
def place (s : SliceAccess) := Place.deref (.copy s.address) s.elem

def prepare (s : SliceAccess) (tail : Body) :=
  .assign s.position (.load s.input)
  ⨾ .assign s.count (.load (.field_of s.header 0 1))
  ⨾ .assign s.cursor (.load (.field_of s.header 0 0))
  ⨾ checkIndex s.count s.position
      (.assign s.address
          (.address_of (.further (.deref (.copy s.cursor) s.elem) (.copy s.position)))
        ⨾ tail)

abbrev word (D : Declarations) := Concrete.scalar (.int (unsigned_word D.target))

/-- Only the slice data pointer carries the root. The actual index and
    length must justify an in-bounds cell of that same footprint. -/
structure Typed (s : SliceAccess) (F : Frame D) (args : RegisterTypes)
    (homes : Homes) (sources : Sources) (root : Local) (c : Concrete)
    (indexFact lengthFact : Origin)
    : Prop where
  indexSlot : s.index < F.locals.length
  receiverSlot : s.receiver < F.locals.length
  indexRead : Selection F homes sources s.index s.input [] (word D) indexFact
  lengthRead
    : Selection F homes sources s.receiver (.field_of s.header 0 1)
        (field 1) (word D) lengthFact
  dataRead
    : Selection F homes sources s.receiver (.field_of s.header 0 0)
        (field 0) (.scalar .non_null) (.root root)
  keep : ∀ x ∈ s.scratch, Preserves homes x
  distinct : [s.position,s.count,s.cursor].Nodup
  posType : local_type F s.position = some (word D)
  lenType : local_type F s.count = some (word D)
  ptrType : local_type F s.cursor = some (.scalar .non_null)
  addrType : local_type F s.address = some (.scalar .non_null)
  resolve : concrete (context_for F) s.elem = some c
  layout : HasLayout D c
  bounds
    : ∀ base v w,
        HoldsValue D base indexFact (word D) v
        → HoldsValue D base lengthFact (word D) w
        → ∃ i n,
            v = usize_value (context_for F) i
            ∧ w = usize_value (context_for F) n
            ∧ i < n
            ∧ (i * (layout_for D c).size,c) ∈ args.cellsAt root

end SliceAccess

end Rust.Storage
