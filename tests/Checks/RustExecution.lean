-- Local: Regression proofs for the Rust adaptation of Rattle.
import Checks.Rust

namespace Tests.Rust
open Rattle.Language
open Rattle.Machine (Outcome)

def byte := Ty.int .u8
def lit (n : Nat) := Operand.constant byte n
def num (n : Nat) := Value.int .u8 (.pos n)

def run (main : Rattle.Language.Function) (other := identity)
    (decls : List (Rattle.Named Rattle.Codec.Declaration) := [])
    : Option Outcome := do
  let mir : Rattle.MIR :=
    ⟨none, ⟨128⟩, some 0, [⟨0, "main", main⟩, ⟨1, "other", other⟩], decls, []⟩
  let (outcome, []) ← (mir.interpret "@main").toOption | none
  return outcome

-- A loop back to bb0. The default switch arm faults on an unknown block.
def countdown (start exit : Nat) : Rattle.Language.Function :=
  ⟨
    ⟨0, []⟩,
    [],
    byte,
    [byte, .int .u32],
    .assign 0 (.operand (lit start))
    ⨾ Expected.cfg 1
        [
          .switch (.copy 0)
            (.arm [0] (Expected.jump 1 exit ⨾ .skip)
              (.otherwise
                (.assign 0 (.binary (.sub .strict) byte (.copy 0) (lit 1))
                  ⨾ Expected.jump 1 0
                  ⨾ .skip)))
          ⨾ .skip,
          .return (.copy 0) ⨾ .skip
        ]
  ⟩

#guard run (countdown 5 1) == some (.returned (num 0))
#guard run (countdown 0 2) == some .faulted
#guard run (countdown 0 0) == none

private def assertion (test : Operand) (expected : Bool) : Statement :=
  let panic := Body.seq (.abort .user_abort) .skip
  if expected then .cond test .skip panic else .cond test panic .skip

-- An assertion failure aborts. An ill-defined Rattle operation faults.
def checked (expected : Bool) : Rattle.Language.Function :=
  ⟨
    ⟨0, []⟩,
    [],
    byte,
    [byte],
    assertion (.constant .bool 0) expected
    ⨾ .assign 0 (.binary (.add .strict) byte (lit 255) (lit 1))
    ⨾ .return (.copy 0)
    ⨾ .skip
  ⟩

#guard run (checked true) == some (.aborted .user_abort)
#guard run (checked false) == some .faulted

-- One generic function can construct Some at multiple types.
def someValue : Rattle.Language.Function :=
  ⟨
    ⟨1, [.named_term 2 [0]]⟩,
    [.generic 0],
    .generic 1,
    [.generic 1],
    .assign 1 (.construct (.generic 1) 1 [.copy 0]) ⨾ .return (.copy 1) ⨾ .skip
  ⟩

def options : Rattle.MIR :=
  ⟨
    none,
    ⟨128⟩,
    some 0,
    [⟨0, "some", someValue⟩],
    [⟨2, "Option", .type_definition Rust.Translation.optionDef⟩],
    []
  ⟩

def wraps (t : Concrete) (v : Value) :=
  (options.interpret "some" 64 [v] [t]).toOption
  == some (.returned (.aggregate (.instance_of 2 (to_args [t])) 1 (to_values [v])), [])

#guard wraps (.scalar byte) (num 42)
#guard wraps (.scalar .bool) (.bool true)
#guard
  (options.interpret "some" 64 [num 42] [.scalar .bool]).toOption == some (.faulted, [])
#guard (options.interpret "some" 64 [num 42]).toOption == none

-- Explicit allocation and drop glue are ordinary Rattle instructions.
def heap (afterFree : Bool) : Rattle.Language.Function :=
  let ptr := Operand.copy 0
  let cell := Place.deref ptr byte
  let size := Operand.constant .usize 1
  ⟨
    ⟨0, []⟩,
    [],
    byte,
    [.raw_pointer, byte, .unit],
    .assign 0 (.intrinsic .map_pages [size])
    ⨾ .store cell (lit 42)
    ⨾ .assign 1 (.load cell)
    ⨾ .assign 2 (.intrinsic .unmap_pages [ptr, size])
    ⨾ (if afterFree then
          .assign 1 (.load cell) ⨾ .return (.copy 1) ⨾ .skip
        else
          .return (.copy 1) ⨾ .skip)
  ⟩

#guard run (heap false) == some (.returned (num 42))
#guard run (heap true) == some .faulted

-- A caller owns the coroutine state. The first resume saves the local and
-- returns 0. The second receives a fresh frame and restores the saved byte.
def stateTy : TypeDefinition :=
  ⟨⟨0, []⟩, [[.int .u32, byte]], default_repr, false⟩

def state := Place.deref (.copy 0) (.named 2)
def tag := Place.field_of state 0 0

def poll : Rattle.Language.Function :=
  let saved := Rattle.Denotation.Saved.mk 2 (.field_of state 0 1)
  let code :=
    Statement.label 0
    ⨾ .assign 2 (.operand (lit 42))
    ⨾ Rattle.Denotation.yield tag 1 [saved] (lit 0) (.return (.copy 2) ⨾ .skip)
  Rattle.Denotation.resumed
    ⟨⟨⟨0, []⟩, [.non_null], byte, [.int .u32, byte], code⟩, tag, 1, 2⟩

def twice (start : Nat) : Rattle.Language.Function :=
  let resume := Statement.call 1 (.function 1 []) [.copy 0]
  ⟨
    ⟨0, []⟩,
    [],
    byte,
    [.non_null, byte, .bool],
    .with_storage 0 (.named 2)
      (.store tag (.constant (.int .u32) start)
        ⨾ resume
        ⨾ .assign 2 (.binary .eq byte (.copy 1) (lit 0))
        ⨾ assertion (.copy 2) true
        ⨾ resume
        ⨾ .return (.copy 1)
        ⨾ .skip)
    ⨾ .skip
  ⟩

def resumeTwice (start : Nat) :=
  run (twice start) poll [⟨2, "State", .type_definition stateTy⟩]
#guard resumeTwice 0 == some (.returned (num 42))
#guard resumeTwice 2 == some (.aborted .user_abort)

end Tests.Rust
