-- Local: Differential test paired with Observations.antt.
import Tests

open Rattle Rattle.Integers Rattle.Language
open Tests.Memory.Blocks Tests.Machine.Programs Tests.Machine.Threads
open Tests.Machine.Vectors (on_three beside_a_writer scattering)
open Tests.Machine.Parts (signal is_stuck waits_alone)
open Tests.Machine.Generics (linked grow_and_consume)
open Tests.Machine.Pointers (copied_as)
open Tests.Machine.Litmus (outcomes put loses_a_wake)
open Tests.Machine.Build (ending first_call)

def blocked (wakes : Bool) : Bool :=
  let p := signal wakes
  Tests.Machine.Deadlock.deadlocks p (first_call p []) [(0, 50), (1, 50)]

-- Observe the call before the machine answers it, then resume the caller.
open Tests.Denotation.Trees in
def resume_call (reply : Value) : Option (Denotation.Invocation × Option Value) :=
  let body := Statement.call 0 (.function 7 []) [.copy 0] ⨾ add_one
  match Trees.root (tree_of body 3) with
  | .op (.inr request) next =>
      match Trees.root (next reply) with
      | .ret value => some (request, some value)
      | .fault => some (request, none)
      | _ => none
  | _ => none

#eval
  show IO Unit from do
    let integers := [ℤ.negsuc 6, .negsuc 0, .pos 0, .pos 7, .pos 18446744073709551616]
    let bits := [0, 2147483648, 1, 1065353216, 2139095039, 2139095040, 2139095041]
    let targets :=
      [x86_64, Tests.Language.Layouts.narrow, Tests.Language.Layouts.reversed]
    let answers := [0, 1, 42, 18446744073709551616]
    let labels := [0, 1, 2]
    let replies := [0, 41, 254, 255].map Tests.Denotation.Trees.number ++ [Value.unit]
    IO.println
      (reprStr
        (
          Tests.Checks.Evaluation.branchObservations,
          integers.map (fun n => (n /ℤ .negsuc 2, n %ℤ .pos 3, floor_div n 3)),
          bits.map
            (fun n =>
              let x := Ieee.of_bits .binary32 n
              Ieee.to_bits .binary32 (Ieee.add .binary32 x x)),
          targets.map (fun t => Tests.Language.Layouts.measure t (.named 0)),
          answers.map Tests.Trees.Asking.answer,
          labels.map
            (fun n =>
              Denotation.from_label n (.block Tests.Denotation.Labels.here ⨾ .skip)),
          replies.map resume_call,
          [read x 8 two_locals, read (page 1) 8 with_a_hole, read (page 2) 8 with_a_hole],
          [
            blocked false,
            blocked true,
            is_stuck (waits_alone []),
            is_stuck (waits_alone [.constant long 1000]),
            loses_a_wake true,
            loses_a_wake false
          ],
          [
            outcomes [
              [.weak (put 1) 0, .weak .atomic_load 1],
              [.weak (put 1) 1, .weak .atomic_load 0]
            ],
            outcomes [
              [.strong (put 1) 0, .strong .atomic_load 1],
              [.strong (put 1) 1, .strong .atomic_load 0]
            ]
          ],
          [
            endingOf [factorial 0] [number 5],
            endingOf [gcd] [number 1071, number 462],
            endingOf [call_moved, factorial 1] [number 0],
            endingOf [call_moved, factorial 1] [number 1],
            finds atomic_message [(0,0),(1,0),(1,0),(0,1),(0,1)],
            finds atomic_message [(0,0),(1,0),(1,0),(0,0),(0,1)],
            finds contended [(0,0),(1,0)],
            finds contended [(0,0),(1,0),(0,1)],
            finds early_free [(0,0),(1,0)],
            finds Tests.Machine.SystemCalls.mapProgram [(0, Rattle.Machine.heap_is_full)],
            ending (linked grow_and_consume []) [number 2],
            ending (copied_as .raw_pointer) [],
            ending (copied_as .usize) [],
            ending (scattering [5, 0, 5, 100] 7) [],
            ending (scattering [5, 0, 5, 100] 15) [],
            ending (beside_a_writer 13) [] [(0, 0), (1, 0)],
            ending (beside_a_writer 15) [] [(0, 0), (1, 0)]
          ]
          ++ targets.map (fun target => ending (on_three target .u32 4 3 3) [])
        ))
