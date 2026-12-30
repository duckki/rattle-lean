-- Local: An observed callback still needs a compatible contract for every target.
import Rust.Proofs.Coverage.Callbacks

namespace Tests.Callbacks
open Rust Rust.Coverage Rust.Translation Rust.Translation.Import
open Rattle.Language Rust.Storage Rust.Storage.Linear Rust.References

private def fixture : Rust.MIR.Function :=
  ⟨"callbacks",0,#[.unit],⟨.Runtime .Optimized,0,none,#[0],
    #[⟨#[],⟨⟨⟨0⟩,0⟩,.Return⟩,false⟩]⟩,#[]⟩

private def invoke (input : Bool) (targets : Option (List Nat)) (second : Option Ty)
    (overwrite := false) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.non_null],.bool,[.non_null,.bool,.non_null,.non_null],.skip⟩
    let frame := Linked.frame image f [] (.scalar .bool)
    let fact := targets.map ValueFact.functions
    let cell : CellView := ⟨0,.scalar .non_null,none,[],fact.toList.map ([],·)⟩
    let args := {RegisterTypes.empty with
      roots := [5]
      views := fun i => if i == 5 then [cell] else []
      returns := fun entry => if !input && entry.id == 6 then
          (fact.map ResultRule.observed).getD .value else .value}
    let sig := fun id : Nat =>
      match id with
      | 6 | 7 => some ([],Concrete.scalar .non_null)
      | 8 => some ([],.scalar .bool)
      | 9 => second.map fun t => ([],.scalar t)
      | _ => none
    let use := Body.seq (.assign 4 (.operand (.copy 1)))
      (.seq (.call 2 (.indirect (.copy 4)) []) (.seq (.return (.copy 2)) .skip))
    let use := if overwrite then Body.seq (.call 1 (.function 7 []) []) use else use
    let code := if input then
        Body.seq (.assign 3 (.load (.deref (.copy 0) .non_null)))
          (.seq (.assign 1 (.operand (.copy 3))) use)
      else Body.seq (.call 1 (.function 6 []) []) use
    let events : Linear.Trace := (if input then [(0,⟨[.behind],.copy⟩)] else []) ++
      [(1,⟨[],.write⟩)] ++ (if overwrite then [(1,⟨[],.write⟩)] else []) ++
      [(1,⟨[],.move⟩),(2,⟨[],.write⟩),(2,⟨[],.move⟩)]
    let q := if input then (start 1).put 0 (captureLink 0 5) else start 1
    (Linear.segment frame (signatures args sig) 1 .closed 24 [] q events code).isSome

example : invoke false (some [8,9]) (some .bool) := by decide +kernel
example : invoke true (some [8,9]) (some .bool) := by decide +kernel
example : !invoke false none (some .bool) := by decide +kernel
example : !invoke true none (some .bool) := by decide +kernel
example : !invoke false (some []) (some .bool) := by decide +kernel
example : !invoke true (some [8,9]) none := by decide +kernel
example : !invoke false (some [8,9]) (some .unit) := by decide +kernel
example : !invoke true (some [8,9]) (some .unit) := by decide +kernel
example : !invoke false (some [8]) none true := by decide +kernel
example : !invoke true (some [8]) none true := by decide +kernel

-- A function provenance also needs its original address. The list
-- records possible callee identities without choosing any address.
private def resolves (addr entry : Nat) :=
  ValueFact.accept (.ptr ⟨addr,.to_function 12 ⟨entry,[]⟩⟩) (.functions [8,9])

example : resolves 12 8 := by unfold resolves ValueFact.accept; decide +kernel
example : ¬resolves 13 8 := by unfold resolves ValueFact.accept; decide +kernel
example : ¬resolves 12 7 := by unfold resolves ValueFact.accept; decide +kernel

-- A callback view has to describe the exact non-null field. The
-- remaining product fields are independently protected by the holder.
set_option synthInstance.maxSize 512 in
private def fieldProvider (j : Nat) (exclusive overlap : Bool) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image => Id.run do
    let image := {image with declarations := [⟨50,"Pair",.type_definition (tupleDef 2)⟩]}
    let pair := Concrete.instance_of 50 (to_args [.scalar .bool,.scalar .non_null])
    let root := Place.deref (.copy 0) (.generic 0)
    let addr := Place.field_of root 0 j
    let read := Statement.assign 1 (.load addr)
    let other := if overlap then root else Place.field_of root 0 0
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.non_null],.bool,[.non_null,.bool],
        .seq read (.seq (.assign 2 (.load other)) .skip)⟩
    let frame := Linked.frame image f [some pair] (.scalar .bool)
    let a : ParameterFields.Layout := {
      slots := [(3,(0,[]),exclusive)],cells := [(3,pair)],bindings := [((0,[]),3)]}
    let links := ParameterFields.seed a.bindings
    let some provider := Scan.Callbacks.origin frame [(1,read)] links (some a) 2 1 | return false
    let r : Scan.Callbacks.Request := ⟨provider,2,[8,9],[],.scalar .bool⟩
    let some layout := Scan.Callbacks.fields frame f links a [r] | return false
    let args := layout.inputs 1 .empty
    let q := (start 1).put 0 (captureLink 0 3)
    let some v := Linear.inputView frame args q addr | return false
    let some sibling := Linear.inputView frame args q other | return false
    let plan : Scan.Callbacks.Plan := ⟨some layout,[r]⟩
    return decide (v.cell.fact = some (.functions [8,9]) ∧ sibling.cell.fact = none ∧
      plan.locations = some [(2,[8,9],.input (0,[]) v.cell.offset (Borrow.Places.field j))])

example : fieldProvider 1 false false := by decide +kernel
example : fieldProvider 1 true false := by decide +kernel
example : !fieldProvider 0 true false := by decide +kernel
example : !fieldProvider 2 true false := by decide +kernel
example : !fieldProvider 1 true true := by decide +kernel

-- Each pointer to this cell must expose the same set of callees.
-- A full share can store a narrower set, but a read share cannot
-- update it and no update can add an unlisted target.
private def protectedCall (cap := true) (before := [8]) (allowed := [8,9])
    (offset := 0) (stale := false) (write := true) (plain := false)
    (published : Trail := []) (loaded : Trail := []) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.non_null,.non_null],.bool,[.non_null,.bool,.non_null],.skip⟩
    let frame := Linked.frame image f [] (.scalar .bool)
    let cell : CellView := ⟨offset,.scalar .non_null,none,[],[([],.functions allowed)]⟩
    let rule := if plain then ResultRule.readable cell.ty cap else .refined cell cap published
    let args := {RegisterTypes.empty with
      returns := fun fn => if fn.id == 6 then rule else .value}
    let sig := fun id : Nat =>
      if id == 8 || id == 9 then some ([],Concrete.scalar .bool) else none
    let origin := if loaded.isEmpty then Link.returned 6 0 else .projected 6 loaded
    let q := ((start 2).record 0 [] origin).record 1 [] (.functions before)
    let q := if stale then q.put 0 else q
    let ptr := Place.deref (.copy 0) .non_null
    let use := Body.seq (.assign 2 (.load ptr))
      (.seq (.assign 4 (.operand (.copy 2)))
        (.seq (.call 3 (.indirect (.copy 4)) []) (.seq (.return (.copy 3)) .skip)))
    let code := if write then Body.seq (.store ptr (.copy 1)) use else use
    let events : Linear.Trace :=
      (if write then [(1,⟨[],.copy⟩),(0,⟨[.behind],.write⟩)] else []) ++
      [(0,⟨[.behind],.copy⟩),(4,⟨[],.write⟩),(4,⟨[],.move⟩),
       (3,⟨[],.write⟩),(3,⟨[],.move⟩)]
    (Linear.segment frame (signatures args sig) 2 .closed 24 [] q events code).isSome

example : protectedCall := by decide +kernel
example : protectedCall (cap := false) (write := false) := by decide +kernel
example : !protectedCall (cap := false) := by decide +kernel
example : !protectedCall (before := [8,10]) := by decide +kernel
example : !protectedCall (allowed := [8,10]) := by decide +kernel
example : !protectedCall (offset := 1) := by decide +kernel
example : !protectedCall (stale := true) := by decide +kernel
example : !protectedCall (plain := true) := by decide +kernel

-- A conditional share is available only through the promised
-- result component. Neither a sibling nor the bare result suffices.
example : protectedCall (published := [(1,0)]) (loaded := [(1,0)]) (write := false) :=
  by decide +kernel
example : !protectedCall (published := [(1,0)]) (loaded := [(1,1)]) (write := false) :=
  by decide +kernel
example : !protectedCall (published := [(1,0)]) (write := false) := by decide +kernel
example : !protectedCall (loaded := [(1,0)]) (write := false) := by decide +kernel

-- A bare argument receives its observation at entry. Passing it
-- through a temporary cannot enrich or recover a lost contract.
private def argumentCall (observed : Observations) (result : Option Ty) (overwrite := false) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.non_null],.bool,[.non_null,.bool],.skip⟩
    let frame := Linked.frame image f [] (.scalar .bool)
    let sig := fun id : Nat => if id == 8 then result.map fun t => ([],Concrete.scalar t) else none
    let q := componentStart 1 [] [] observed
    let q := if overwrite then q.put 0 else q
    let code := Body.seq (.assign 1 (.operand (.copy 0)))
      (.seq (.call 2 (.indirect (.copy 1)) []) (.seq (.return (.copy 2)) .skip))
    let events : Linear.Trace := [(0,⟨[],.copy⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩),
      (2,⟨[],.write⟩),(2,⟨[],.move⟩)]
    (Linear.segment frame (signatures .empty sig) 1 .closed 24 [] q events code).isSome

example : argumentCall [((0,[]),.functions [8])] (some .bool) := by decide +kernel
example : !argumentCall [((0,[(0,1)]),.functions [8])] (some .bool) := by decide +kernel
example : !argumentCall [] (some .bool) := by decide +kernel
example : !argumentCall [((0,[]),.functions [8])] none := by decide +kernel
example : !argumentCall [((0,[]),.functions [8])] (some .unit) := by decide +kernel
example : !argumentCall [((0,[]),.functions [8])] (some .bool) true := by decide +kernel

-- A pointer value can be known nonzero without any information
-- about the contents of the allocation or its use as a function.
example : !argumentCall [((0,[]),.nonzero)] (some .bool) := by decide +kernel

private def convertPointer (observed : Observations) (overwrite := false) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.raw_pointer],.non_null,[.non_null],.skip⟩
    let F := Linked.frame image f [] (.scalar .non_null)
    let q := componentStart 1 [] [] observed
    let q := if overwrite then q.put 0 else q
    let body := Body.seq (.assign 1 (.intrinsic (.transmute .raw_pointer .non_null) [.copy 0]))
      (.seq (.return (.copy 1)) .skip)
    let events : Linear.Trace := [(0,⟨[],.copy⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)]
    (Linear.segment F (signatures .empty fun _ => none) 1 .closed 16 [] q events body).isSome

example : convertPointer [((0,[]),.nonzero)] := by decide +kernel
example : !convertPointer [] := by decide +kernel
example : !convertPointer [((0,[(0,1)]),.nonzero)] := by decide +kernel
example : !convertPointer [((0,[]),.nonzero)] true := by decide +kernel

private def restorePointer (known : Bool) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.raw_pointer],.unit,[],.skip⟩
    let F := Linked.frame image f [] (.scalar .unit)
    let cell : CellView := ⟨0,.scalar .raw_pointer,none,[],[([],.nonzero)]⟩
    let q := if known then (start 1).record 0 [] .nonzero else start 1
    (Linear.storeFact F q (.copy 0) cell).isSome

example : restorePointer true := by decide +kernel
example : !restorePointer false := by decide +kernel

private def repeated (ty result : Ty) :=
  Scan.Callbacks.agree (α := Ty)
    [⟨.argument 0,3,[8],[.generic 0],.bool⟩,⟨.argument 0,4,[9],[ty],result⟩]

example : (repeated (.generic 0) .bool).map (·.map (·.entries)) = some [[8],[8]] :=
  by decide +kernel
example : (repeated (.generic 1) .bool).isNone := by decide +kernel
example : (repeated (.generic 0) .unit).isNone := by decide +kernel

-- A call publishing the pointer through a product must expose the
-- same projected cell, share, and target set in every frame.
private def cellPublication (id : Nat) : Option ResultRule := do
  let image ← (Rust.translate #[fixture]).toOption
  let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[],.bool,[],.skip⟩
  let frame := Linked.frame image f [] (.scalar .bool)
  let sites : List (Scan.Callbacks.Site Ty) :=
    [⟨.cells [4] [(1,0),(0,1)],3,[8],[.generic 0],.bool⟩]
  return Symbolic.publication (Scan.Callbacks.cellRules sites) frame ⟨id,[]⟩

example : (cellPublication 4 matches some
    (.refined ⟨0,.scalar .non_null,none,[],[([],.functions [8])]⟩ false [(1,0),(0,1)])) :=
  by decide +kernel
example : (cellPublication 5 matches some .value) := by decide +kernel

private def copyTo (x y : Local) : Local × Statement := (x,.assign x (.operand (.copy y)))

example : ParameterFields.producer [copyTo 2 1,copyTo 1 0] 3 2 = some 0 := by decide +kernel
example : ParameterFields.producer [copyTo 2 1,copyTo 2 0] 3 2 = none := by decide +kernel
example : ParameterFields.producer [copyTo 2 1,copyTo 1 2] 3 2 = none := by decide +kernel

end Tests.Callbacks
