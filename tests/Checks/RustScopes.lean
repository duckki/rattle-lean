-- Local: Structured control transfers preserve storage and the remaining access trace.
import Rust.Proofs.Coverage.Callers

namespace Tests.Scopes
open Rust Rust.Coverage Rust.Translation Rust.Translation.Import
open Rattle.Language Rust.Storage.Linear

private def fixture : Rust.MIR.Function :=
  ⟨"scope",0,#[.unit],⟨.Runtime .Optimized,0,none,#[0],
    #[⟨#[],⟨⟨⟨0⟩,0⟩,.Return⟩,false⟩]⟩,#[]⟩

private def check (b : Body) (events : Linear.Trace := []) (fuel := 15) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[],.unit,[.bool],b⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    (Linear.segment frame (DirectCalls.none .empty) 0 .closed fuel [] (start 0) events b).isSome

private def done := Body.seq (.return (.constant .unit 0)) .skip
private def setFlag (v : Nat) := Statement.assign 0 (.operand (.constant .bool v))

-- One back edge, followed by an exit across the loop and its enclosing
-- block. Repeating must use the new flag even on an explicit continue.
private def twice (k : Nat) (back : Body) (init := true) : Body :=
  let test := Statement.cond (.copy 0) (.seq (.exit k) .skip) .skip
  let cycle := Body.seq (.loop (.seq test (.seq (setFlag 1) back))) .skip
  let b := Body.seq (.block cycle) done
  if init then .seq (setFlag 0) b else b

example : check (twice 1 .skip) := by decide +kernel
example : check (twice 1 (.seq (.exit 0) .skip)) := by decide +kernel
example : !check (twice 2 .skip) := by decide +kernel
example : !check (twice 1 .skip false) := by decide +kernel
example : !check (twice 1 .skip) [(0,⟨[],.move⟩)] := by decide +kernel
example : !check (.seq (.loop .skip) done) := by decide +kernel
example : !check (.seq (.exit 0) done) := by decide +kernel
example : check (.seq (.block done) .skip) := by decide +kernel

-- Split just the resident owner's move, in the proposed index order.
open Rust.Borrow.Places in
private def arrayParts (idx : Nat) (holder := 0) (pending := false) (visible := false) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.generic 0],.unit,[.non_null,.usize],.skip⟩
    let array := Concrete.array_of (.scalar .bool) 2
    let frame := Linked.frame image f [some array] (.scalar .unit)
    let word := unsigned_word (Linked.declarations image).target
    let raw := (start 1).spill 1 0
    let q := (if visible then raw.put 2 else raw.prepare 2).note 2 (some [.int word (.pos idx)])
    let q := if pending then q.readAt 0 [] 3 else q
    let p := Place.element_of (.deref (.copy 1) (.generic 0)) (.copy 2)
    let events : Linear.Trace := [(holder,⟨[],.move⟩),(0,⟨[],.deinit⟩)]
    (Linear.arrayMove frame .empty 1 terminal [(1,1,array)] q 5 p done events).any fun step =>
      step.1 == [(0,⟨.left :: field 0,.move⟩),(0,⟨.left :: field 1,.move⟩),(0,⟨[],.deinit⟩)]

example : arrayParts 0 := by decide +kernel
example : !arrayParts 1 := by decide +kernel
example : !arrayParts 0 1 := by decide +kernel
example : !arrayParts 0 (pending := true) := by decide +kernel
example : !arrayParts 0 (visible := true) := by decide +kernel

-- Each iteration drops both fields of the same pair. Preserve the
-- order requested by the code, without authorizing duplicate moves.
open Rust.Borrow.Places in
private def pairParts (first second : Nat) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Pair",.type_definition (tupleDef 2)⟩]}
    let pair := Concrete.instance_of 50 (to_args [.scalar .bool,.scalar .bool])
    let array := Concrete.array_of pair 2
    let f : Rattle.Language.Function :=
      ⟨⟨2,[]⟩,[.generic 0],.unit,[.non_null,.usize,.non_null,.bool],.skip⟩
    let frame := Linked.frame image f [some array,some pair] (.scalar .unit)
    let word := unsigned_word (Linked.declarations image).target
    let q := (((start 1).spill 1 0).prepare 2).note 2 (some [.int word (.pos 0)])
    let p := Place.element_of (.deref (.copy 1) (.generic 0)) (.copy 2)
    let load := fun j tail => Body.seq (.assign 3 (.address_of p))
      (.seq (.assign 4 (.load (.field_of (.deref (.copy 3) (.generic 1)) 0 j))) tail)
    let code := load first (load second done)
    (Linear.arrayMove frame .empty 1 terminal [(1,1,array)] q 6 p code [(0,⟨[],.move⟩)]).any
      fun step => step.1 == partMoves 0 ([0,1].flatMap fun i =>
        [first,second].map fun j => .left :: field i ++ field j)

example : pairParts 0 1 := by decide +kernel
example : pairParts 1 0 := by decide +kernel
example : !pairParts 1 1 := by decide +kernel
example : !pairParts 0 2 := by decide +kernel

end Tests.Scopes
