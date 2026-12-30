-- Local: An input selector controls which projections of a stored sum are safe.
import Rust.Proofs.Coverage.Callers

namespace Tests.GuardedViews
open Rust Rust.Coverage Rust.Translation Rust.Translation.Import
open Rattle.Language Rust.Storage Rust.Storage.Linear Rust.References

private def fixture : Rust.MIR.Function :=
  ⟨"field",0,#[.unit],⟨.Runtime .Optimized,0,none,#[0],
    #[⟨#[],⟨⟨⟨0⟩,0⟩,.Return⟩,false⟩]⟩,#[]⟩

-- Track the pointer separately from an address taken inside the
-- pointee. Only a unique spill of the right constructor is a hint.
private def traceProvider (tag := 1) (stores := [(7,3)]) (addresses := true) :=
  let defs : List (Local × Statement) := [
    (1,.call 1 (.function 9 []) []),
    (2,.assign 2 (.extract (.copy 1) 1 2)),
    (3,.assign 3 (.construct (.generic 0) tag [.copy 2])),
    (4,.assign 4 (.load (.field_of (.deref (.copy 7) (.generic 0)) 1 0))),
    (5,.assign 5 (.address_of (.field_of (.deref (.copy 4) (.generic 1)) 0 3)))]
  Control.providerPath defs stores addresses (defs.length + 1) 5 [] [(1,4)]

example : traceProvider = some (9, [(1,2)], [(0,3),(1,4)]) := by decide +kernel
example : traceProvider 0 = none := by decide +kernel
example : traceProvider 1 [(7,3),(7,6)] = none := by decide +kernel
example : traceProvider (addresses := false) = none := by decide +kernel

-- A successful projection can retain an observed value across
-- register copies. A different field or a replaced value cannot.
private def observedAddress (path : Trail) (overwrite := false) (entry := 7) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.raw_pointer],.usize,[.usize],.skip⟩
    let frame := Linked.frame image f [] (.scalar (.int .u64))
    let args := {RegisterTypes.empty with returns := fun callee =>
      if callee.id == entry then .observed (.exactValue (.ptr ⟨0,.no_provenance⟩)) [(1,0)]
      else .value}
    let q := (start 1).record 0 [] (.projected 7 path)
    let q := if overwrite then q.put 0 else q
    let ⟨vs,_⟩ := Linear.prediction frame args q 1
      (.assign 1 (.intrinsic .addr [.copy 0])) [.copy 0] [.scalar .raw_pointer]
    decide (vs = some [.int .u64 (.pos 0)])

example : observedAddress [(1,0)] := by decide +kernel
example : !observedAddress [(0,0)] := by decide +kernel
example : !observedAddress [(1,0)] true := by decide +kernel
example : !observedAddress [(1,0)] (entry := 8) := by decide +kernel

-- A provider contract can name an argument. A prediction additionally
-- needs a fixed operand at the actual call and a valid argument index.
private def argumentResult (i : Nat) (known := true) (entry := 7) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.usize],.usize,[.usize],.skip⟩
    let frame := Linked.frame image f [] (.scalar (.int .u64))
    let args := {RegisterTypes.empty with returns := fun callee =>
      if callee.id == entry then ResultRule.alias i else .value}
    let q := if known then (start 1).record 0 [] (.number .u64 3) else start 1
    let ⟨vs,_⟩ := Linear.prediction frame args q 1
      (.call 1 (.function 7 []) [.copy 0]) [.copy 0] [.scalar (.int .u64)]
    decide (vs = some [.int .u64 (.pos 3)])

example : argumentResult 0 := by decide +kernel
example : !argumentResult 1 := by decide +kernel
example : !argumentResult 0 false := by decide +kernel
example : !argumentResult 0 (entry := 8) := by decide +kernel

example : !ScalarValues.sameValues
    [.aggregate (.instance_of 50 (to_args [])) 0 (to_values [.int .u64 (.pos 3),.int .u64 (.pos 0)])]
    [.aggregate (.instance_of 50 (to_args [])) 0 (to_values [.int .u64 (.pos 3),.int .u64 (.pos 1)])] :=
  by decide +kernel

-- An inactive variant supplies no register pointer. Copying a
-- projection into a register must recover the exact pointer fact.
private def optionalPtr (ty : Concrete := .scalar .non_null) :=
  Concrete.instance_of 50 (to_args [ty])

private def locate (ty : Concrete) (trail : Trail) :=
  (Rust.translate #[fixture]).toOption.bind fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    ParameterFields.locate (Linked.declarations image) 5 ty (componentPath trail)

example : locate optionalPtr [(1,0)] = some [(1,0)] := by decide +kernel
example : locate (optionalPtr optionalPtr) [(1,0),(1,0)] = some [(1,0),(1,0)] := by decide +kernel
example : locate optionalPtr [(0,0)] = none := by decide +kernel
example : locate optionalPtr [(1,1)] = none := by decide +kernel
example : locate (optionalPtr (.scalar .bool)) [(1,0)] = none := by decide +kernel

example (D : Declarations) (base : Local → Pointer) :
    ComponentOrigin D .empty [((0,[(1,0)]),7)] 0 base (.aggregate optionalPtr 0 .no_values) := by
  simp [ComponentOrigin,Storage.Linear.follow]

example (D : Declarations) (base : Local → Pointer) (p : Pointer) :
    ComponentOrigin D .empty [((0,[(1,0)]),7)] 0 base
      (.aggregate optionalPtr 1 (to_values [.ptr p])) ↔ p = base 7 := by
  simp [ComponentOrigin,Storage.Linear.follow,to_values,from_values,RegisterTypes.empty]

example (D : Declarations) (base : Local → Pointer) (p : Pointer) :
    ComponentOrigin D .empty [((0,[]),7)] 0 base (.ptr p) ↔ p = base 7 := by
  simp [ComponentOrigin,Storage.Linear.follow,RegisterTypes.empty]

private def pair (offset selector : Nat) (key := 5) (states := [3,5]) : VariantCell :=
  ⟨2,selector,.u32,[0,1,3,5],[⟨offset,.instance_of 50 (to_args [.scalar .bool]),1,key,states⟩]⟩

private def inputs (g : VariantCell) (exclusive := true) : RegisterTypes :=
  {RegisterTypes.empty with roots := [2], cap := fun _ => exclusive, variants := [g]}

private def state (key : Nat) : State :=
  {(start 1).put 0 (captureLink 0 2) with filled := enable (fun _ => false) key}

private def readPayload (key : Nat) (tag := 1) (exclusive := true) (off := 0)
    (sibling := false) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.non_null],.unit,[],.skip⟩
    let group := pair off 16
    let fields := group.payloads.map fun x => {x with tag}
    let g := {group with payloads := (if sibling then (pair 8 16 6 [5]).payloads else []) ++ fields}
    let frame := Linked.frame image f [some (.instance_of 50 (to_args [.scalar .bool]))] (.scalar .unit)
    let field := Place.field_of (.deref (.copy 0) (.generic 0)) 1 0
    (Linear.changingPart frame (inputs g exclusive) [] (state key) field).isSome

example : readPayload 5 := by decide +kernel
example : !readPayload 4 := by decide +kernel
example : !readPayload 5 0 := by decide +kernel
example : !readPayload 5 1 false := by decide +kernel
example : !readPayload 5 (off := 1) := by decide +kernel
example : readPayload 5 (sibling := true) := by decide +kernel
example : !readPayload 6 (sibling := true) := by decide +kernel
example : !readPayload 4 (sibling := true) := by decide +kernel
example : !readPayload 5 0 (sibling := true) := by decide +kernel

-- The source moves two distinct elements through a reference. A
-- temporary points inside the active array payload. The displacement,
-- tag, element type and source trace all have to agree.
private def arrayWindow (first off len : Nat) (key := 5) (root := 0)
    (elem : Concrete := .scalar .bool) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let parent := optionalPtr (.array_of (.scalar .bool) 4)
    let sub := Concrete.array_of elem len
    let f : Rattle.Language.Function := ⟨⟨2,[]⟩,[.non_null],.unit,[.raw_pointer,.generic 1],.skip⟩
    let frame := Linked.frame image f [some parent,some sub] (.scalar .unit)
    let base := Place.field_of (.deref (.copy 0) (.generic 0)) 1 0
    (Footprints.select frame base).any fun selection =>
      let pre := selection.path
      let q := (state key).displace 1 0 pre ⟨0,selection.offset,base⟩ off
      let args := inputs ⟨2,16,.u32,[0,3],[⟨0,parent,1,5,[3]⟩]⟩
      let raw := elementAccesses root pre first 2 .move
      let p := Place.deref (.copy 1) (.generic 1)
      (Linear.load frame args [] q 2 p raw).any fun step =>
        step.rest == [(0,⟨pre,.move⟩)] && step.next.pending == [(2,0,pre)]

example : arrayWindow 1 1 2 := by decide +kernel
example : !arrayWindow 1 0 2 := by decide +kernel
example : !arrayWindow 3 3 2 := by decide +kernel
example : !arrayWindow 1 1 1 := by decide +kernel
example : !arrayWindow 1 1 2 6 := by decide +kernel
example : !arrayWindow 1 1 2 (root := 3) := by decide +kernel
example : !arrayWindow 1 1 2 (elem := .scalar (.int .u8)) := by decide +kernel

-- The second field has a separate address and shares the first
-- field's selector. A write cannot establish a sibling's tag.
private def choices (multi : Bool) : VariantCell :=
  let g := pair 0 16
  {g with payloads := (if multi then (pair 8 16 6 [5]).payloads else []) ++ g.payloads}

private def updateMember (key : Nat) (multi := true) (tag := 1) (exclusive := true) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let ty := Concrete.instance_of 50 (to_args [.scalar .bool])
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.non_null],.unit,[.generic 0],.skip⟩
    let frame := Linked.frame image f [some ty] (.scalar .unit)
    let q := (state key).put 1 (fun path => if path.isEmpty then some (.variant tag) else none)
    let store := Statement.store (.deref (.copy 0) (.generic 0)) (.copy 1)
    let body := Body.seq store (.seq (.return (.constant .unit 0)) .skip)
    let events : Linear.Trace := [(1,⟨[],.move⟩),(0,⟨[.behind],.write⟩)]
    (Linear.segment frame (DirectCalls.none (inputs (choices multi) exclusive)) 1 .closed 8 [] q events body).isSome

example : updateMember 5 := by decide +kernel
example : updateMember 4 := by decide +kernel
example : updateMember 4 false := by decide +kernel
example : !updateMember 5 true 0 := by decide +kernel
example : !updateMember 5 (exclusive := false) := by decide +kernel

-- The selector establishes the outer choice. Only a read of the
-- corresponding inner tag can justify the last projection. A new
-- store replaces the observations of that slot.
private def nestedPayload (key : Nat) (j := 0) (tag := 1) (replaceKey := 6)
    (exclusive := true) (active := 5) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let image := {image with declarations :=
      [⟨50,"Choice",.type_definition optionDef⟩,⟨51,"Pair",.type_definition (tupleDef 2)⟩]}
    let child := optionalPtr (.scalar .bool)
    let parent := optionalPtr (.instance_of 51 (to_args [child,child]))
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.non_null],.unit,[.int .u32],.skip⟩
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let args := inputs ⟨2,16,.u32,[0,3],[⟨0,parent,1,5,[3]⟩]⟩ exclusive
    let field := Place.field_of (.deref (.copy 0) (.generic 0)) 1 0
    let q := state active
    let p := Place.field_of (.field_of field 0 j) 1 0
    (Linear.observedSite frame args [] q (.field_of field 0 0)).any fun site =>
      let after := (q.observeTag key 1 tag site.trail).setPayload replaceKey 1 []
      site.root == 5 && (Linear.changingPart frame args [] q p).isNone &&
        (Linear.changingPart frame args [] after p).isSome

example : nestedPayload 5 := by decide +kernel
example : !nestedPayload 6 := by decide +kernel
example : !nestedPayload 5 1 := by decide +kernel
example : !nestedPayload 5 0 0 := by decide +kernel
example : !nestedPayload 5 (replaceKey := 5) := by decide +kernel
example : !nestedPayload 5 (exclusive := false) := by decide +kernel
example : !nestedPayload 5 (active := 6) := by decide +kernel

-- A nested replacement must be inside the active variant, under the
-- exclusive holder. If the write overlaps the tag, the new fields
-- themselves have to establish the same constructor.
private def updatePayload (key : Nat) (j := 1) (tag := 1) (exclusive := true)
    (off := 0) (niche := false) (traceField := 1) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let image := {image with declarations :=
      [⟨50,"Choice",.type_definition optionDef⟩,⟨51,"Pair",.type_definition (tupleDef 2)⟩]}
    let parent := optionalPtr (if niche then .scalar .non_null else
      .instance_of 51 (to_args [.scalar .bool,.scalar .bool]))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.non_null],.unit,[if niche then .non_null else .bool],.skip⟩
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let args := inputs ⟨2,16,.u32,[0,3],[⟨off,parent,tag,5,[3]⟩]⟩ exclusive
    let field := Place.field_of (.deref (.copy 0) (.generic 0)) 1 0
    let p := if niche then field else Place.field_of field 0 j
    let q := (state key).put 1
    let store := Statement.store p (.copy 1)
    let body := Body.seq store (.seq (.return (.constant .unit 0)) .skip)
    let path := if niche then [(1,0)] else [(1,0),(0,traceField)]
    let events : Linear.Trace := [(1,⟨[],.move⟩),(0,⟨.behind :: componentPath path,.write⟩)]
    (Linear.segment frame (DirectCalls.none args) 1 .closed 8 [] q events body).isSome

example : updatePayload 5 := by decide +kernel
example : updatePayload 5 0 (traceField := 0) := by decide +kernel
example : !updatePayload 4 := by decide +kernel
example : !updatePayload 5 2 := by decide +kernel
example : !updatePayload 5 1 0 := by decide +kernel
example : !updatePayload 5 (exclusive := false) := by decide +kernel
example : !updatePayload 5 (off := 1) := by decide +kernel
example : updatePayload 5 (niche := true) := by decide +kernel
example : !updatePayload 4 (niche := true) := by decide +kernel
example : !updatePayload 5 (traceField := 0) := by decide +kernel

-- The stored Boolean selects the only reachable branch. A second
-- assignment to the same field supersedes the first. Fields under
-- one selector keep distinct facts and initialization bits.
private def payloadBranch (bit : Bool) (again := false) (multi := false) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.non_null],.unit,[.generic 0,.bool,.generic 0],.skip⟩
    let frame := Linked.frame image f [some (optionalPtr (.scalar .bool))] (.scalar .unit)
    let q := (state 5).record 1 [(1,0)] (.literal (.bool bit))
    let q := (q.record 1 [] (.variant 1)).record 3 [] (.variant 1)
    let q := q.record 3 [(1,0)] (.literal (.bool (!bit)))
    let q := {q with live := enable (enable q.live 1) 3}
    let home := Place.deref (.copy 0) (.generic 0)
    let field := Place.field_of home 1 0
    let good := Body.seq (.return (.constant .unit 0)) .skip
    let body := Body.seq (.assign 2 (.load field))
      (.seq (.cond (.copy 2) good (.seq .unreachable .skip)) .skip)
    let store := fun (x : Local) => Statement.store home (.copy x)
    let body := Body.seq (store 1) (if again then .seq (store 3) body else body)
    let write (i : Local) : Linear.Trace := [(i,⟨[],.move⟩),(0,⟨[.behind],.write⟩)]
    let raw := write 1 ++ (if again then write 3 else []) ++
      [(0,⟨.behind :: componentPath [(1,0)],.copy⟩),(2,⟨[],.write⟩),(2,⟨[],.copy⟩)]
    (Linear.segment frame (DirectCalls.none (inputs (choices multi))) 1 .closed 16 [] q raw body).isSome

set_option maxHeartbeats 2000000 in
example : payloadBranch true := by decide +kernel
set_option maxHeartbeats 2000000 in
example : !payloadBranch false := by decide +kernel
set_option maxHeartbeats 2000000 in
example : !payloadBranch true true := by decide +kernel
set_option maxHeartbeats 2000000 in
example : payloadBranch false true := by decide +kernel
set_option maxHeartbeats 2000000 in
example : payloadBranch true (multi := true) := by decide +kernel
set_option maxHeartbeats 2000000 in
example : !payloadBranch false (multi := true) := by decide +kernel

-- An exclusion is silent about the existence of the field. A load
-- still needs an active key. Only the matching component can rule
-- out an exit, and a replacement drops the old input information.
private def entryBranch (excluded : FieldExclusions) (key := 5)
    (overwrite := false) (exclusive := true) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.non_null],.unit,[.bool],.skip⟩
    let frame := Linked.frame image f [some (optionalPtr (.scalar .bool))] (.scalar .unit)
    let q := {state key with memory := inputOrigins excluded}
    let q := if overwrite then q.setPayload 5 1 [] else q
    let field := Place.field_of (.deref (.copy 0) (.generic 0)) 1 0
    let body := Body.seq (.assign 1 (.load field))
      (.seq (.cond (.copy 1) (.seq .unreachable .skip) (.seq (.return (.constant .unit 0)) .skip)) .skip)
    let raw : Linear.Trace := [(0,⟨.behind :: componentPath [(1,0)],.copy⟩),
      (1,⟨[],.write⟩),(1,⟨[],.copy⟩)]
    (Linear.segment frame (DirectCalls.none (inputs (choices true) exclusive)) 1 .closed 16 [] q raw body).isSome

private def clearFlag : FieldExclusions := [((5,[(1,0)]),[.bool true])]

example : entryBranch clearFlag := by decide +kernel
example : !entryBranch [] := by decide +kernel
example : !entryBranch [((6,[(1,0)]),[.bool true])] := by decide +kernel
example : !entryBranch [((5,[(1,1)]),[.bool true])] := by decide +kernel
example : !entryBranch [((5,[(1,0)]),[.bool false])] := by decide +kernel
example : !entryBranch clearFlag 6 := by decide +kernel
example : !entryBranch clearFlag (overwrite := true) := by decide +kernel
example : !entryBranch clearFlag (exclusive := false) := by decide +kernel

-- State 3 promises only field 5. State 5 promises both. Each selector
-- write must supply the corresponding bits before publishing the state.
private def promised (k : Nat) (initial : List Nat := []) :=
  withGuards (choices true).guards initial.contains k

example : promised 3 [] 5 ∧ ¬ promised 3 [] 6 := by decide +kernel
example : promised 5 [] 5 ∧ promised 5 [] 6 := by decide +kernel
example : promised 3 [6] 6 := by decide +kernel
example : guardedValues (choices true).guards [0,1,3,5] (promised 3) = [0,1,3] := by decide +kernel
example : guardedValues (choices true).guards [0,1,3,5] (promised 0 [6]) = [0,1] := by decide +kernel
example : guardedValues (choices true).guards [0,1,3,5] (promised 3 [6]) = [0,1,3,5] := by decide +kernel

-- An erased subobject drop can use the exclusive grouped footprint.
-- An empty footprint or a capture of a different holder is insufficient.
private def groupedCleanup (holder : Nat) (empty := false) (exclusive := true) : Bool :=
  let g := choices true
  let group := {g with holder, payloads := if empty then [] else g.payloads}
  (state 5).exclusiveCell (inputs group exclusive) 0 [.left]

example : groupedCleanup 2 := by decide +kernel
example : !groupedCleanup 3 := by decide +kernel
example : !groupedCleanup 2 true := by decide +kernel
example : !groupedCleanup 2 false false := by decide +kernel

-- A selector outside the declared domain is always rejected on return.
-- A state requiring the payload must have its own initialization bit.
private def storeState (key value : Nat) (multi := false) (extra := false) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[.non_null],.unit,[],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let store := Statement.store (.deref (.copy 0) (.int .u32)) (.constant (.int .u32) value)
    let body := Body.seq store (.seq (.return (.constant .unit 0)) .skip)
    let events : Linear.Trace := [(0,⟨[.behind],.write⟩)]
    let g := pair 8 0
    let g := if multi then {g with payloads := g.payloads ++ (pair 16 0 6 [5]).payloads} else g
    let q := state key
    let q := if extra then {q with filled := enable q.filled 6} else q
    (Linear.segment frame (DirectCalls.none (inputs g)) 1 .closed 8 [] q events body).isSome

example : storeState 4 0 := by decide +kernel
example : storeState 4 1 := by decide +kernel
example : !storeState 4 3 := by decide +kernel
example : storeState 5 3 := by decide +kernel
example : !storeState 4 5 := by decide +kernel
example : storeState 5 5 := by decide +kernel
example : !storeState 5 2 := by decide +kernel
example : !storeState 5 4 := by decide +kernel
example : storeState 5 3 true := by decide +kernel
example : !storeState 6 3 true := by decide +kernel
example : !storeState 5 5 true := by decide +kernel
example : !storeState 6 5 true := by decide +kernel
example : storeState 5 5 true true := by decide +kernel

-- A read can keep a known tag, but an unknown selector alone cannot
-- grant write permission for a state that requires that tag.
private def readThenWrite (key value : Nat) (multi := false) (extra := false) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[.non_null],.unit,[.int .u32],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let selector := Place.deref (.copy 0) (.int .u32)
    let store := Statement.store selector (.constant (.int .u32) value)
    let body := Body.seq (.assign 1 (.load selector))
      (.seq store (.seq (.return (.constant .unit 0)) .skip))
    let events : Linear.Trace := [(0,⟨[.behind],.copy⟩),(1,⟨[],.write⟩),(0,⟨[.behind],.write⟩)]
    let g := pair 8 0
    let g := if multi then {g with payloads := g.payloads ++ (pair 16 0 6 [5]).payloads} else g
    let q := state key
    let q := if extra then {q with filled := enable q.filled 6} else q
    (Linear.segment frame (DirectCalls.none (inputs g)) 1 .closed 8 [] q events body).isSome

example : readThenWrite 4 1 := by decide +kernel
example : !readThenWrite 4 3 := by decide +kernel
example : readThenWrite 5 3 := by decide +kernel
example : readThenWrite 5 3 true := by decide +kernel
example : !readThenWrite 6 3 true := by decide +kernel
example : !readThenWrite 5 5 true := by decide +kernel
example : readThenWrite 5 5 true true := by decide +kernel

private def crosses (key : Nat) :=
  Control.provides (variantKeys [pair 8 0]) (start 0) (state key) [5]

example : crosses 5 := by decide +kernel
example : !crosses 4 := by decide +kernel

-- Returning Pending need not set a completion state. Limit only the
-- exclusive receiver, and only for writes to its own frame type.
open Miri.MIR in
private def receiver (tags : List Nat) (exclusive := true) : Rust.MIR.Function :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let changes := tags.map fun k => Statement.mk info (.SetDiscriminant ⟨1,#[.Deref]⟩ k)
  let block : BasicBlock := ⟨changes.toArray,⟨info,.Return⟩,false⟩
  ⟨"receiver",0,#[.unit,.ref (if exclusive then .Mut else .Not) 2,
    .aggregate (.frame 0 0 [⟨[],none⟩]) [3],.int .u32],
    ⟨.Runtime .Optimized,1,none,#[0,1],#[block]⟩,#[]⟩

private def limits (tags : List Nat) (exclusive := true) :=
  (Scan.parameterLimits (receiver tags exclusive) (0,[])).map (·.values)

example : limits [3,2] = [[0,3]] := by decide +kernel
example : limits [3,1,2] = [[0,1,3]] := by decide +kernel
example : limits [2] = [[0,1,3]] := by decide +kernel
example : limits [3,2] false = [[0,1,3]] := by decide +kernel
example : !Scan.suspendsOnly (receiver [3,2]) 3 := by decide +kernel

-- A drop can take two addresses from a single aggregate move. A
-- second use of the same field cannot justify the decomposition.
private def dropParts (first second : Nat) :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Pair",.type_definition (tupleDef 2)⟩]}
    let ty := Concrete.instance_of 50 (to_args [.scalar .bool,.scalar .bool])
    let field := fun j => Place.field_of (.deref (.copy 2) (.generic 0)) 0 j
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.generic 0],.unit,[.unit,.non_null,.non_null,.non_null],.skip⟩
    let frame := Linked.frame image f [some ty] (.scalar .unit)
    let tail := Body.seq (.assign 4 (.address_of (field second))) .skip
    (Linear.splitMove frame .empty 1 terminal [(2,2,ty)] ((start 1).spill 2 0)
      (.assign 3 (.address_of (field first))) (field first) tail [(0,⟨[],.move⟩)]).isSome

example : dropParts 0 1 := by decide +kernel
example : dropParts 1 0 := by decide +kernel
example : !dropParts 0 0 := by decide +kernel
example : !dropParts 2 0 := by decide +kernel

-- The null niche of a pointer is a total two-way tag. Justifying
-- its bytes gives neither a decoded enum nor access to another slot.
private def nicheRead (word : Concrete) (off := 0) (slot := 2)
    (payload := Concrete.scalar .non_null) (labels : List Nat := [0,1]) :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let image := {image with declarations :=
      [⟨50,"Choice",.type_definition optionDef⟩,⟨51,"Pair",.type_definition (tupleDef 2)⟩]}
    let ty := Concrete.instance_of 50 (to_args [payload])
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.non_null],.unit,[.int .u32],.skip⟩
    let frame := Linked.frame image f [some ty] (.scalar .unit)
    let args := {RegisterTypes.empty with
      roots := [2], views := fun r => if r == slot then [⟨off,word,none,[],[]⟩] else []}
    let p := Place.deref (.copy 0) (.generic 0)
    let ret := Body.seq (.return (.constant .unit 0)) .skip
    let arms := Arms.arm labels ret (.otherwise (.seq .unreachable .skip))
    let body := Body.seq (.assign 1 (.variant_at p)) (.seq (.switch (.copy 1) arms) .skip)
    let raw : Linear.Trace := [(0,⟨[.behind],.inspect⟩)]
    (Linear.reader frame args [] (state 5) p).isNone &&
      (Linear.segment frame (DirectCalls.none args) 1 .closed 16 [] (state 5) raw body).isSome

example : nicheRead (.scalar .non_null) := by decide +kernel
example : nicheRead (.scalar (.int .u64)) := by decide +kernel
example : nicheRead (.instance_of 51 (to_args [.scalar .non_null,.scalar .non_null])) := by decide +kernel
example : !nicheRead (.scalar (.int .u32)) := by decide +kernel
example : !nicheRead (.scalar .non_null) (off := 1) := by decide +kernel
example : !nicheRead (.scalar .non_null) (slot := 3) := by decide +kernel
example : !nicheRead (.scalar .non_null) (labels := [0]) := by decide +kernel
example : !nicheRead (.scalar (.int .u8)) (payload := .scalar (.int .u8)) := by decide +kernel

-- The first argument is still evaluated even when a tag of the
-- second makes the normal continuation impossible.
private def checkedGuard (rule : ResultRule) (known : Option Nat := some 0)
    (entry := 7) (first := true) (extra := false) (replace := false) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let body := Body.seq (.call 2 (.function entry []) [.copy 0,.copy 1])
      (.seq .unreachable .skip)
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.generic 0,.generic 0],.unit,[.unit],body⟩
    let frame := Linked.frame image f [some optionalPtr] (.scalar .unit)
    let args := {RegisterTypes.empty with returns := fun id => if id.id == 7 then rule else .value}
    let calls := signatures args fun _ => some ([optionalPtr,optionalPtr],.scalar .unit)
    let q := match known with
      | some tag => (start 2).record 1 [] (.variant tag)
      | none => start 2
    let q := if replace then q.put 1 else q
    let raw : Linear.Trace := (if first then [(0,⟨[],.copy⟩)] else []) ++ [(1,⟨[],.move⟩)] ++
      (if extra then [(2,⟨[],.write⟩)] else [])
    (Linear.segment frame calls 2 .closed 8 [] q raw body).isSome

example : checkedGuard (.requiresTag 1 1) := by decide +kernel
example : checkedGuard (.requiresTag 1 0) (some 1) := by decide +kernel
example : !checkedGuard (.requiresTag 1 0) := by decide +kernel
example : !checkedGuard (.requiresTag 1 1) none := by decide +kernel
example : !checkedGuard (.requiresTag 1 1) (replace := true) := by decide +kernel
example : !checkedGuard (.requiresTag 0 1) := by decide +kernel
example : !checkedGuard (.requiresTag 1 1) (entry := 8) := by decide +kernel
example : !checkedGuard (.requiresTag 1 1) (first := false) := by decide +kernel
example : !checkedGuard (.requiresTag 1 1) (extra := true) := by decide +kernel
example : !checkedGuard .value := by decide +kernel

-- Enumerate both tags of a nested sum only when the parent has a
-- payload. Missing alternatives and incomplete searches grant no proof.
example : Scan.ResultCases.split [([],2),([(1,0)],2)] =
    some [[([],0)],[([(1,0)],0),([],1)],[([(1,0)],1),([],1)]] := by decide +kernel
example : Scan.ResultCases.split [([],2),([(1,0)],2)] 2 = none := by decide +kernel
example : Scan.ResultCases.split [([],0)] = none := by decide +kernel

private def returnedChoice (both := true) (path : Trail := []) (live := true) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image => Id.run do
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let parent := optionalPtr (.scalar (.int .u32))
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.non_null],.unit,[.int .u32],.skip⟩
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let some result := Scan.ResultCases.protect [([],2)] (.views [(path,parent,false)]) | return false
    let args := {RegisterTypes.empty with returns := fun _ => result}
    let held := (start 1).record 0 [] (.projected 9 [])
    let q := if live then held else held.put 0
    let ret := Body.seq (.return (.constant .unit 0)) .skip
    let other := if both then ret else Body.seq .unreachable .skip
    let code := Body.seq (.assign 1 (.variant_at (.deref (.copy 0) (.generic 0))))
      (.seq (.switch (.copy 1) (.arm [1] ret (.otherwise other))) .skip)
    return (Linear.segment frame (DirectCalls.none args) 1 .closed 12 [] q
      [(0,⟨[.behind],.inspect⟩)] code).isSome

example : returnedChoice true := by decide +kernel
example : !returnedChoice false := by decide +kernel
example : !returnedChoice (path := [(1,0)]) := by decide +kernel
example : !returnedChoice (live := false) := by decide +kernel

private def updateSelected (tag : Nat) (cap := true) (field := 0) (marked := 0)
    (input := false) (watch : Option Trail := none) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let image := {image with declarations :=
      [⟨50,"Choice",.type_definition optionDef⟩,⟨51,"Pair",.type_definition (tupleDef 2)⟩]}
    let inner := optionalPtr (.scalar (.int .u32))
    let parent := Concrete.instance_of 51 (to_args [inner,inner])
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.non_null],.unit,[],.skip⟩
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let fields := watch.toList.map fun path =>
      (path,ValueFact.exactValue (.aggregate inner 0 .no_values))
    let cell : CellView := ⟨0,parent,none,[([(0,marked)],tag)],fields⟩
    let args := {RegisterTypes.empty with
      views := fun i => if i = 8 then [cell] else []
      cap := fun i => i == 8 && cap}
    let link := if input then Link.captured 0 8 else .protectedResult cell cap
    let q := (start 1).record 0 [] link
    let p := Place.field_of (.field_of (.deref (.copy 0) (.generic 0)) 0 field) 1 0
    (Linear.writer frame args [] q p).isSome

example : updateSelected 1 := by decide +kernel
example : updateSelected 1 (field := 1) (marked := 1) := by decide +kernel
example : !updateSelected 0 := by decide +kernel
example : !updateSelected 1 false := by decide +kernel
example : !updateSelected 1 (field := 1) := by decide +kernel

example : updateSelected 1 (input := true) := by decide +kernel
example : !updateSelected 0 (input := true) := by decide +kernel
example : !updateSelected 1 false (input := true) := by decide +kernel
example : !updateSelected 1 (field := 1) (input := true) := by decide +kernel

-- A value recorded for the other field survives this store. A fact
-- at the same address or a nonexistent projection cannot be framed.
example : updateSelected 1 (input := true) (watch := some [(0,1)]) := by decide +kernel
example : !updateSelected 1 (input := true) (watch := some [(0,0)]) := by decide +kernel
example : !updateSelected 1 (input := true) (watch := some [(0,2)]) := by decide +kernel

-- The saved projection names a reloaded pointer only while both
-- the home and the input still name the original address.
private def restoredAccess (off base : Nat) (live := true) :=
  let ref : Alias := ⟨0,8,.deref (.copy 0) .non_null⟩
  let q := ((start 3).record 0 [] (.captured 0 base)).record 2 [] (.address ref)
  let q := {q with memory := .ofEntries fun _ => .saved [([],.inputAddress 0 8 {ref with offset := off})]
                   filled := fun _ => live
                   pending := [(2,1,[])]}
  (q.storeAccess 2 [.behind]).2.1

example : restoredAccess 8 8 = 1 := by decide +kernel
example : restoredAccess 0 8 = 2 := by decide +kernel
example : restoredAccess 8 7 = 2 := by decide +kernel
example : restoredAccess 8 8 false = 2 := by decide +kernel

-- Rejoining the same row is distinct from returning to an ancestor.
private def diamond : Borrow.Places.Graph Borrow.Places.Event
  | 0 => some ([],[1,2])
  | 1 | 2 => some ([],[3])
  | 3 => some ([],[])
  | _ => none

example : Linear.fitsTraversal diamond 5 [(0,[])] := by decide +kernel
example : !Linear.fitsTraversal diamond 4 [(0,[])] := by decide +kernel
example : !Linear.fitsTraversal diamond 5 [(4,[])] := by decide +kernel
example : !Linear.fitsTraversal (fun _ => some ([],[0])) 5 [(0,[])] := by decide +kernel

-- Constructor hints can cross a spill, but cannot combine two
-- defining stores or infer a payload from the wrong variant.
private def guardedInput (path : Trail) (twoWrites := false) (ambiguous := false)
    (depth := 6) : Option Nat :=
  let home := Place.deref (.copy 3) (.generic 0)
  let defs : List (Local × Statement) := [
    (1,.assign 1 (.construct (.generic 1) 2 [])),
    (2,.assign 2 (.construct (.generic 0) 0 [.copy 1])),
    (4,.assign 4 (.load home)),(5,.assign 5 (.operand (.copy 4)))]
  let defs := if ambiguous then (1,.assign 1 (.construct (.generic 1) 0 [])) :: defs else defs
  Scan.ResultCases.argumentTag defs (if twoWrites then [(3,2),(3,2)] else [(3,2)]) depth 5 path

example : guardedInput [(0,0)] = some 2 := by decide +kernel
example : guardedInput [] = some 0 := by decide +kernel
example : guardedInput [(1,0)] = none := by decide +kernel
example : guardedInput [(0,1)] = none := by decide +kernel
example : guardedInput [(0,0)] true = none := by decide +kernel
example : guardedInput [(0,0)] (ambiguous := true) = none := by decide +kernel
example : guardedInput [(0,0)] (depth := 1) = none := by decide +kernel

-- The erased move names a selected field of a particular owner.
-- Its tag must come from the very same mutable publication.
private def cleanupSelected (tag : Nat) (cap := true) (field := 1) (marked := 1)
    (owner := 1) (filled := true) (shown := true) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let image := {image with declarations :=
      [⟨50,"Choice",.type_definition optionDef⟩,⟨51,"Pair",.type_definition (tupleDef 2)⟩]}
    let inner := optionalPtr (.scalar (.int .u32))
    let parent := Concrete.instance_of 51 (to_args [inner,inner])
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.non_null],.unit,[],.skip⟩
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let cell : CellView := ⟨0,parent,none,[([(0,marked)],tag)],[]⟩
    let pre := Borrow.Places.field 0
    let link := Link.protectedResult cell cap (some (1,1,pre))
    let q := {(start 1).record 0 [] link with
      filled := fun i => i == 1 && filled
      hidden := fun _ => !shown}
    let path := pre ++ componentPath [(0,field),(1,0)]
    (Linear.publishedDrop (frame := frame) (imports := .empty) (hs := []) (b := .skip)
      (q := q) rfl 0 owner path []).isSome

example : cleanupSelected 1 := by decide +kernel
example : !cleanupSelected 0 := by decide +kernel
example : !cleanupSelected 1 false := by decide +kernel
example : !cleanupSelected 1 (marked := 0) := by decide +kernel
example : !cleanupSelected 1 (field := 0) := by decide +kernel
example : !cleanupSelected 1 (owner := 0) := by decide +kernel
example : !cleanupSelected 1 (filled := false) := by decide +kernel
example : !cleanupSelected 1 (shown := false) := by decide +kernel

private def delayRead (dst src : Local) :=
  let q := (start 4).readAt 0 [] 1
  q.canDelay dst (.assign dst (.operand (.copy src))) [.copy src]

example : delayRead 2 3 := by decide +kernel
example : !delayRead 2 0 := by decide +kernel
example : !delayRead 2 1 := by decide +kernel
example : !delayRead 0 3 := by decide +kernel
example : !delayRead 1 3 := by decide +kernel
example : !((start 4).readAt 0 [] 1).canDelay 2 (.call 2 (.function 7 []) []) [] := by decide +kernel

-- The projection, provider and register must agree. The permission
-- to write a cell on its own does not validate a non-null cast.
private def allocationCast (rule : ResultRule) (overwrite := false) : Bool :=
  (Rust.translate #[fixture]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.raw_pointer],.non_null,[.non_null],.skip⟩
    let F := Linked.frame image f [] (.scalar .non_null)
    let args := {RegisterTypes.empty with returns := fun id => if id.id == 7 then rule else .value}
    let q := (start 1).record 0 [] (.projected 7 [])
    let q := if overwrite then q.put 0 else q
    let body := Body.seq (.assign 1 (.intrinsic (.transmute .raw_pointer .non_null) [.copy 0]))
      (.seq (.return (.copy 1)) .skip)
    let events : Linear.Trace := [(0,⟨[],.copy⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)]
    (Linear.segment F (signatures args fun _ => none) 1 .closed 16 [] q events body).isSome

example : allocationCast (.storage (.scalar .bool) [] [] true) := by decide +kernel
example : !allocationCast (.storage (.scalar .bool) [] [] false) := by decide +kernel
example : !allocationCast (.storage (.scalar .bool) [] [(0,0)] true) := by decide +kernel
example : !allocationCast (.storage (.scalar .bool) [] [] true) true := by decide +kernel
example : !allocationCast .value := by decide +kernel

end Tests.GuardedViews
