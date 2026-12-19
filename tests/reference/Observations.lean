import Tests

open Rattle Rattle.Integers Rattle.Language
open Tests.Memory.Blocks Tests.Machine.Programs Tests.Machine.Threads

#eval
  show IO Unit from do
    let integers := [ℤ.negsuc 6, .negsuc 0, .pos 0, .pos 7, .pos 18446744073709551616]
    let bits := [0, 2147483648, 1, 1065353216, 2139095039, 2139095040, 2139095041]
    let targets :=
      [x86_64, Tests.Language.Layouts.narrow, Tests.Language.Layouts.reversed]
    let answers := [0, 1, 42, 18446744073709551616]
    let labels := [0, 1, 2]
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
          [read x 8 two_locals, read (page 1) 8 with_a_hole, read (page 2) 8 with_a_hole],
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
            finds Tests.Machine.SystemCalls.mapProgram [(0, Rattle.Machine.heap_is_full)]
          ]
        ))
