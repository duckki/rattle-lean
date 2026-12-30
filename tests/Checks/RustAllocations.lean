-- Local: Allocation publications and stores must agree on the same component.
import Rust.Proofs.Coverage.Linear
import Rust.Proofs.Coverage.LinkedFrame

namespace Tests.Allocations
open Rust Rust.Coverage Rust.Translation Rust.Translation.Import
open Rattle.Language Rust.Storage Rust.Storage.Linear Rust.References

private def fixture : Rust.MIR.Function :=
  ⟨"heap",0,#[.unit],⟨.Runtime .Optimized,0,none,#[0],
    #[⟨#[],⟨⟨⟨0⟩,0⟩,.Return⟩,false⟩]⟩,#[]⟩

private def called (q : State) (id : Nat) := q.afterCall (.call 0 (.function id []) [])

-- The second allocation is conditional. Neither a write to that allocation
-- nor a call with an unrelated result should erase the first observation.
private def roundTrip (repeatFirst := false) (repeatLast := false) (replace := false)
    (forget := false) (wrong := false) (second := false) (before := false)
    (expected := true) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.raw_pointer,.raw_pointer,.bool],.bool,[.bool],.skip⟩
    let F := Linked.frame image f [] (.scalar .bool)
    let args := {RegisterTypes.empty with returns := fun id =>
      match id.id with
      | 7 => .storage (.scalar .bool) [] [] true
      | 8 => .storage (.scalar .bool) [] [(1,0)] true
      | _ => .value}
    let q := called ((start 3).begin true) 7
    let q := if repeatFirst then called q 7 else q
    let q := (q.record 0 [] (.returned 7 0 [])).record 2 [] (.literal (.bool true))
    let p := Place.deref (.copy 0) .bool
    let r := Place.deref (.copy 1) .bool
    (Linear.writer F args [] q p (.copy 2)).any fun first =>
      let q := if before then q else first.next
      let q := (called (called q 9) 8).record 1 [] (.returned 8 1 [(1,0)])
      let q := q.record 2 [] (.literal (.bool false))
      (Linear.writer F args [] q (if replace then p else r) (.copy 2)).any fun write =>
        let q := if repeatLast then called write.next 7 else write.next
        let q := if forget then q.discard else q
        let q := if wrong then q.record 1 [] (.projected 8 [(0,0)]) else q
        (Linear.readAllocation F args [] q (if second then r else p)).any fun read =>
          (read.after 3 []).links 3 [] == some (.literal (.bool expected))

example : roundTrip := by decide +kernel
example : roundTrip (second := true) (expected := false) := by decide +kernel
example : !roundTrip (repeatFirst := true) := by decide +kernel
example : !roundTrip (repeatLast := true) := by decide +kernel
example : !roundTrip (replace := true) := by decide +kernel
example : roundTrip (replace := true) (expected := false) := by decide +kernel
example : !roundTrip (forget := true) := by decide +kernel
example : !roundTrip (wrong := true) (second := true) (expected := false) := by decide +kernel
example : !roundTrip (before := true) := by decide +kernel

private def storeThroughAlias (offset : Nat) (initialized : Bool) : Option Bool := do
  let image ← (Rust.translate #[fixture]).toOption
  let f : Rattle.Language.Function :=
    ⟨⟨0,[]⟩,[.raw_pointer,.raw_pointer,.bool],.bool,[.bool],.skip⟩
  let F := Linked.frame image f [] (.scalar .bool)
  let args :=
    {
      RegisterTypes.empty with
        returns :=
          fun id =>
            match id.id with
            | 7 => .storage (.scalar .bool) [.left] [] true
            | _ => .value
    }
  let q := called ((start 3).begin true) 7
  let q := if initialized then q.store 3 else q
  let root := Place.deref (.copy 0) .bool
  let derived := Place.deref (.copy 1) .bool
  let q := (q.record 0 [] (.stored 7 [] 3 (3,[]))).record 1 [] (.address ⟨0,offset,root⟩)
  let q := q.record 2 [] (.literal (.bool true))
  let write ← Linear.writer F args [] q derived (.copy 2)
  return write.name == 3
  && write.path == [.left]
  && (Linear.readAllocation F args [] write.next root).any
      fun read =>
        (read.after 3 []).links 3 [] == some (.literal (.bool true))

example : storeThroughAlias 0 true = some true := by decide +kernel
example : storeThroughAlias 1 true = none := by decide +kernel
example : storeThroughAlias 0 false = none := by decide +kernel

private def publicationField (nonzero : Bool) (result : Trail) : Bool :=
  let args :=
    {
      RegisterTypes.empty with
        returns :=
          fun id =>
            match id.id with
            | 7 => .storage (.scalar .bool) [] result nonzero
            | _ => .value
    }
  let q := (start 1).record 0 [(0,0)] (.projected 7 [(1,0)])
  let wide := Concrete.instance_of 50 (to_args [])
  (Linear.operandView args q 0 wide wide (some [(0,0)])).isSome

example : publicationField true [(1,0)] := by decide +kernel
example : !publicationField false [(1,0)] := by decide +kernel
example : !publicationField true [(0,0)] := by decide +kernel

private def comparedOffsets (left right : Nat) (repeatCall : Bool)
    : Option (List Value) := do
  let image ← (Rust.translate #[fixture]).toOption
  let f : Rattle.Language.Function :=
    ⟨⟨0,[]⟩,[.raw_pointer,.raw_pointer],.bool,[.bool],.skip⟩
  let frame := Linked.frame image f [] (.scalar .bool)
  let args :=
    {
      RegisterTypes.empty with
        returns :=
          fun id =>
            match id.id with
            | 7 => .storage (.scalar .bool) [] [] true
            | _ => .value
    }
  let state := called ((start 2).begin true) 7
  let state := if repeatCall then called state 7 else state
  let state :=
    (state.record 0 [] (.interior 7 left true)).record 1 [] (.interior 7 right true)
  let test := Statement.assign 2 (.binary .eq .raw_pointer (.copy 0) (.copy 1))
  (Linear.prediction frame args state 2 test [.copy 0,.copy 1]
    [.scalar .raw_pointer,.scalar .raw_pointer]).1

example : comparedOffsets 24 24 false = some [.bool true] := by decide +kernel
example : comparedOffsets 0 24 false = some [.bool false] := by decide +kernel
example : comparedOffsets 24 24 true = none := by decide +kernel

end Tests.Allocations
