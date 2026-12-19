-- Ported from rattle/logic/semantics/machine/tests/src/Generics.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Machine.Build
import Logic.Semantics.Language.Layouts

namespace Tests.Machine.Generics
open Rattle Rattle.Language Rattle.Machine Tests.Machine.Build
open Rattle.Denotation (Program)
open Tests.Language.Layouts

-- The library
--
-- trait Shape { fn area(&self) -> u64; }            // its witness's part 0 is Self
-- struct DynBox { data: *mut (), table: &Table }    // type 0
def dyn_box : TypeDefinition :=
  structType [.non_null, .non_null]

-- fn erase<T: Shape>(value: T) -> Box<dyn Shape>
def erase : Language.Function :=
  generic_fn (over 2 []) [.generic 0] (.named 0)
    [.usize, .raw_pointer, .usize, .non_null, .named 0]
    fun value size contents address table boxed =>
      size ≔ .size_of (.generic 0)
      ⨾ contents ≔ .intrinsic .map_pages [.copy size]
      ⨾ address ≔ .intrinsic .addr [.copy contents]
      ⨾ .switch (.copy address)
          (.arm [0] (.abort .heap_overflow ⨾ .skip) (.otherwise .skip))
      ⨾ .store («at» contents (.generic 0)) (.copy value)
      ⨾ table ≔ .table_pointer 1
      ⨾ boxed ≔ .construct (.named 0) 0 [.copy contents, .copy table]
      ⨾ .return (.copy boxed)
      ⨾ .skip

-- fn consume(boxed: Box<dyn Shape>) -> u64 { boxed.area() }
def consume : Language.Function :=
  fn [.named 0] long [.non_null, .non_null, long, .usize, .unit]
    fun boxed contents table area size freed =>
      contents ≔ .extract (.copy boxed) 0 0
      ⨾ table ≔ .extract (.copy boxed) 0 1
      ⨾ .call area (.method (.from_table (.copy table)) 0 0 []) [.copy contents]
      ⨾ size ≔ .size_from (.table_part (.copy table) 0)
      ⨾ .call freed (.function 3 []) [.copy contents, .copy size]
      ⨾ .return (.copy area)
      ⨾ .skip

def release : Language.Function :=
  fn [.non_null, .usize] .unit [.unit]
    fun contents size freed =>
      freed ≔ .intrinsic .unmap_pages [.copy contents, .copy size]
      ⨾ .return (.copy freed)
      ⨾ .skip

-- The application
--
-- struct Pair<T>(T, T);                    // type 1
-- impl Shape for u64 { .. }                // impl 0, a square with that side
-- impl<T: Shape> Shape for Pair<T> { .. }  // impl 1
def pair : TypeDefinition :=
  {
    generics := over 1 [],
    variants := [[.generic 0, .generic 0]],
    repr := default_repr,
    hides_niche := false
  }

def impls : List Impl :=
  [
    {
      trait := 0,
      generics := over 0 [.type_term long],
      parts := [0],
      constants := [],
      methods := [(4, [])]
    },
    {
      trait := 0,
      generics := over 2 [.named_term 1 [0]],
      parts := [2],
      constants := [],
      methods := [(5, [0, 1]), (7, [0, 1])]
    },
  ]

def square_area : Language.Function :=
  fn [.non_null] long [long]
    fun shape side =>
      side ≔ .load («at» shape long)
      ⨾ side ≔ .binary (.mul .strict) long (.copy side) (.copy side)
      ⨾ .return (.copy side)
      ⨾ .skip

def pair_area : Language.Function :=
  generic_fn (over 2 [.named_term 1 [0]]) [.non_null] long [.non_null, long, long]
    fun shape half a b =>
      half ≔ .address_of (.field_of («at» shape (.generic 2)) 0 0)
      ⨾ .call a (.method (.known 1) 0 0 []) [.copy half]
      ⨾ half ≔ .address_of (.field_of («at» shape (.generic 2)) 0 1)
      ⨾ .call b (.method (.known 1) 0 0 []) [.copy half]
      ⨾ a ≔ .binary (.add .strict) long (.copy a) (.copy b)
      ⨾ .return (.copy a)
      ⨾ .skip

-- fn measure<U>() -> usize { size_of::<U>() }
def pair_measure : Language.Function :=
  generic_fn (over 3 []) [] .usize [.usize]
    fun size => size ≔ .size_of (.generic 2) ⨾ .return (.copy size) ⨾ .skip

-- Polymorphic recursion has endlessly many instances.
--
-- fn grow<T: Shape>(value: T, n: u64) -> Box<dyn Shape> {
--     if n == 0 { erase(value) } else { grow(Pair(value, value), n - 1) }
-- }
def grow : Language.Function :=
  generic_fn (over 2 [.named_term 1 [0], .impl_term 1 [0, 1]]) [.generic 0, long]
    (.named 0) [.generic 2, .named 0]
    fun value n doubled boxed =>
      .switch (.copy n)
        (.arm [0] (.call boxed (.function 1 [.known 0, .known 1]) [.copy value] ⨾ .skip)
          (.otherwise
            (doubled ≔ .construct (.generic 2) 0 [.copy value, .copy value]
              ⨾ n ≔ .binary (.sub .strict) long (.copy n) (.constant long 1)
              ⨾ .call boxed (.function 6 [.known 2, .known 3]) [.copy doubled, .copy n]
              ⨾ .skip)))
      ⨾ .return (.copy boxed)
      ⨾ .skip

def linked (main : Language.Function) (statics : List Static) : Program :=
  let whole :=
    program x86_64 [dyn_box, pair]
      [main, erase, consume, release, square_area, pair_area, grow, pair_measure]
  {
    whole with
      statics, declarations := { whole.declarations with impls := fun i => impls[i]? }
  }

-- fn main(n: u64) -> u64 { consume(grow(3u64, n)) }
def grow_and_consume : Language.Function :=
  generic_fn (over 0 [.type_term long, .impl_term 0 []]) [long] long [.named 0]
    fun n boxed =>
      .call boxed (.function 6 [.known 0, .known 1]) [.constant long 3, .copy n]
      ⨾ .call n (.function 2 []) [.copy boxed]
      ⨾ .return (.copy n)
      ⨾ .skip

-- case polymorphic_recursion
#guard Ends (linked grow_and_consume []) [number 2] (.returned (number 36))

-- fn main() -> usize { <Pair<u64> as Trait>::measure::<u16>() }
def call_measure : TraitId → Language.Function :=
  fun trait =>
    generic_fn
      (over 0
        [.type_term long, .impl_term 0 [], .impl_term 1 [0, 1], .type_term (.int .u16)])
      [] .usize [.usize]
      fun size =>
        .call size (.method (.known 2) trait 1 [.known 3]) []
        ⨾ .return (.copy size)
        ⨾ .skip

-- case generic_method
#guard Ends (linked (call_measure 0) []) [] (.returned (number 2))
-- case wrong_trait_faults
#guard Ends (linked (call_measure 1) []) [] .faulted

-- Makes `Pair<u64>`'s table, and calls something with it.
def with_a_table : (target : GenericArg → FunctionRef) → Program :=
  fun target =>
    linked
      (generic_fn
        (over 0
          [.type_term long, .impl_term 0 [], .impl_term 1 [0, 1], .type_term (.int .u16)])
        [] .usize [.non_null, .usize]
        fun table size =>
          table ≔ .table_pointer 2
          ⨾ .call size (target (.from_table (.copy table))) []
          ⨾ .return (.copy size)
          ⨾ .skip)
      []

-- case a_generic_method_of_a_dyn
#guard
  Ends (with_a_table fun table => .method table 0 1 [.known 3]) [] (.returned (number 2))
-- case passing_a_witness
#guard
  Ends (with_a_table fun _ => .function 7 [.known 0, .known 2, .known 3]) []
    (.returned (number 2))
-- case passing_a_table_faults
#guard
  Ends (with_a_table fun table => .function 7 [.known 0, table, .known 3]) [] .faulted

-- static SIDE: u64 = 5;
-- static SHAPE: &dyn Shape = &SIDE;
-- static ERASE: fn(u64) -> Box<dyn Shape> = erase::<u64>;
def statics : (side_is_writable : Bool) → List Static :=
  fun writable =>
    [
      {
        id := 0,
        terms := [],
        type := long,
        initial := .scalar_constant long 5,
        writable := writable
      },
      {
        id := 1,
        terms := [.impl_term 0 []],
        type := .named 0,
        writable := false,
        initial :=
          .aggregate_constant (.named 0) 0
            (.next_constant (.static_constant 0 0)
              (.next_constant (.table_constant 0) .no_constants))
      },
      {
        id := 2,
        terms := [.type_term long, .impl_term 0 []],
        type := .non_null,
        initial := .function_constant 1 [0, 1],
        writable := false
      },
    ]

-- fn main() -> u64 { SIDE += 1; SHAPE.area() }
def bump_side : Language.Function :=
  fn [] long [.non_null, .non_null, .non_null, long]
    fun p contents table n =>
      p ≔ .static_pointer 0
      ⨾ n ≔ .load («at» p long)
      ⨾ n ≔ .binary (.add .strict) long (.copy n) (.constant long 1)
      ⨾ .store («at» p long) (.copy n)
      ⨾ p ≔ .static_pointer 1
      ⨾ contents ≔ .load (.field_of («at» p (.named 0)) 0 0)
      ⨾ table ≔ .load (.field_of («at» p (.named 0)) 0 1)
      ⨾ .call n (.method (.from_table (.copy table)) 0 0 []) [.copy contents]
      ⨾ .return (.copy n)
      ⨾ .skip

-- case constant_dyn
#guard Ends (linked bump_side (statics true)) [] (.returned (number 36))
-- case writing_read_only_faults
#guard Ends (linked bump_side (statics false)) [] .faulted

-- fn main() -> u64 { consume(ERASE(4)) }
def call_static : Language.Function :=
  fn [] long [.non_null, .named 0, long]
    fun f boxed n =>
      f ≔ .static_pointer 2
      ⨾ f ≔ .load («at» f .non_null)
      ⨾ .call boxed (.indirect (.copy f)) [.constant long 4]
      ⨾ .call n (.function 2 []) [.copy boxed]
      ⨾ .return (.copy n)
      ⨾ .skip

-- case generic_function_in_one_word
#guard Ends (linked call_static (statics false)) [] (.returned (number 16))
-- case missing_term_runs_out
#guard
  Ends
    (linked
      (generic_fn (over 0 [.impl_term 0 [], .part_term 0 1]) [] .unit []
        (.unreachable ⨾ .skip))
      [])
    [] (.aborted .type_overflow)
-- case duplicate_statics_fault
#guard
  let twice := linked bump_side (statics true ++ statics true);
  initial_memory twice (placement twice) matches .undefined

-- Opens `u64`'s table as a `trait`, loads a `Pair<Self>`, calls its method and takes its size.
-- Terms 1 to 4 are the witness, `Self`, `Pair<Self>` and its witness, and local 4 is such a pair.
def opening : (trait : Nat) → (afterwards : Body) → Program :=
  fun trait afterwards =>
    linked
      (generic_fn (over 0 [.impl_term 0 []]) [] .usize
        [.non_null, .raw_pointer, long, .usize]
        fun table page area size =>
          table ≔ .table_pointer 0
          ⨾ page ≔ .intrinsic .map_pages [word 16]
          ⨾ .with_witness (.copy table) trait
              [.part_term 1 0, .named_term 1 [2], .impl_term 1 [2, 1]] [.generic 3]
              (4 ≔ .load («at» page (.generic 3))
                ⨾ .call area (.method (.known 4) 0 0 []) [.copy page]
                ⨾ size ≔ .size_of (.generic 3)
                ⨾ .skip)
          ⨾ afterwards)
      []

-- case an_opened_dyn_has_a_type
#guard Ends (opening 0 (.return (.copy 3) ⨾ .skip)) [] (.returned (number 16))
-- case opening_as_another_trait_faults
#guard Ends (opening 1 (.return (.copy 3) ⨾ .skip)) [] .faulted
-- case its_variables_end_with_it
#guard
  Ends (opening 0 (3 ≔ .extract (.copy 4) 0 0 ⨾ .return (.copy 3) ⨾ .skip)) [] .faulted

end Tests.Machine.Generics
