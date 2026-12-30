-- Local: A reduced slice must keep the pointer and length of the same live region.
import Rust.Proofs.Coverage.RegionInputs

namespace Tests.Subregions
open Rattle.Language Rattle.Denotation
open Rust Rust.References Rust.Storage.Linear

private def spec : Declarations :=
  ⟨x86_64,⟨8⟩,fun _ => none,fun _ => none,0,fun _ => none⟩

private def view : RegionView :=
  ⟨[(0,0)],[(0,1)],.scalar (.int .u16),some false,.grouped,none,[]⟩

-- Both the provider and count must agree. A previous view of the
-- same array, or a count from a different size, grants no permission.
private def assemble (n : Nat) (data := Link.projected 7 []) (size := 4)
    (other : List RegionView := []) (fixed := true) : Bool :=
  let args := {RegisterTypes.empty with
    regions := (view :: other).map fun r => (5,r)
    returns := fun callee =>
      if callee.id = 7 then .indexed view (if fixed then some n else none) else .value}
  let q := ((start 3).record 2 view.data data).record 2 view.length
    (.number (unsigned_word spec.target) size)
  (Coverage.Linear.assembled spec args q 2).isSome

example : assemble 4 := by decide +kernel
example : assemble 0 (.returned 7 1) 0 := by decide +kernel
example : ¬ assemble 3 := by decide +kernel
example : ¬ assemble 5 := by decide +kernel
example : ¬ assemble 4 (.returned 8 1) := by decide +kernel
example : ¬ assemble 4 (.projected 7 [(0,0)]) := by decide +kernel
example : ¬ assemble 4 (other := [{view with elementAccess := some true}]) := by decide +kernel
example : ¬ assemble 4 (fixed := false) := by decide +kernel

private def shorten (offset cut : Nat) (source := 0) (changed := false)
    (other : List RegionView := []) (bound := Distance.exact 4) : Option Distance :=
  let args := {RegisterTypes.empty with regions := (view :: other).map fun r => (5,r)}
  let k := unsigned_word spec.target
  let q := ((start 3).record 0 [] (.parameter 5)).record 0 view.length (bound.link k)
  let q := q.record 2 view.data (.advanced 0 view.data offset)
  let q := q.record 2 view.length (.distance source view.length k (.exact cut))
  let q := if changed then q.put 0 else q
  (Coverage.Linear.restricted spec args q 2).map fun result => result.1.2.2

example : shorten 2 2 = some (.exact 2) := by decide +kernel
example : shorten 4 2 (bound := .atLeast 4) = some (.atLeast 2) := by decide +kernel
example : shorten 8 4 = some (.exact 0) := by decide +kernel
example : shorten 2 2 1 = none := by decide +kernel
example : shorten 2 2 0 true = none := by decide +kernel
example : shorten 4 1 = none := by decide +kernel
example : shorten 3 2 = none := by decide +kernel
example : shorten 2 2 (other := [{view with element := .scalar (.int .u32)}]) = none :=
  by decide +kernel
example : shorten 2 2 (other := [{view with elementAccess := none}]) = none :=
  by decide +kernel

private def marked : RegionView :=
  {view with tags := [(.front 0,[],1),(.back 2,[],2)]}

-- Coincident positions contribute both constraints to one cell.
example : (marked.cell (ElementPosition.matchesIndex 2 0)).tags = [([],1),([],2)] := by decide +kernel
example : (marked.cell (ElementPosition.matchesIndex 3 0)).tags = [([],1)] := by decide +kernel
example : (marked.cell (ElementPosition.matchesIndex 3 1)).tags = [([],2)] := by decide +kernel
example : (marked.cell (ElementPosition.matchesIndex 3 2)).tags = [] := by decide +kernel
example : shorten 2 2 (other := [marked]) = none := by decide +kernel

private def position (link : Link) (rewrite := false) :=
  let q := (start 3).record 1 [] link
  let q := if rewrite then q.put 0 else q
  q.regionPosition 0 1 marked

example : position (.number .u64 1) = some (.front 1) := by decide +kernel
example : position (.distance 0 view.length .u64 (.exact 1)) = some (.back 1) := by decide +kernel
example : position (.distance 2 view.length .u64 (.exact 1)) = none := by decide +kernel
example : position (.distance 0 view.data .u64 (.exact 1)) = none := by decide +kernel
example : position (.distance 0 view.length .u64 (.atLeast 1)) = none := by decide +kernel
example : position (.distance 0 view.length .u64 (.exact 1)) true = none := by decide +kernel

private def indexed (n index : Nat) : Bool :=
  let k := unsigned_word spec.target
  let q := ((start 2).record 0 view.length (.number k n)).record 1 [] (.number k index)
  (Coverage.Ranges.inRegion spec q 0 1 view).isSome

example : indexed 1 0 := by decide +kernel
example : !indexed 1 1 := by decide +kernel
example : !indexed 0 0 := by decide +kernel

-- Entry evidence for one field says nothing about its siblings,
-- another variant or a replacement of the original argument.
private def observedLength (path : Trail) (overwrite := false) :=
  let q := componentStart 1 [] [] [((0,path),.exactValue (.int .u64 (.pos 0)))]
  let q := if overwrite then q.put 0 else q
  Coverage.Results.fixed (q.extract 0 1 1 (remember := true)) 1

example : observedLength [(0,1)] = some (.int .u64 (.pos 0)) := by decide +kernel
example : observedLength [(0,0)] = none := by decide +kernel
example : observedLength [(1,1)] = none := by decide +kernel
example : observedLength [] = none := by decide +kernel
example : observedLength [(0,1)] true = none := by decide +kernel

/-- Comparison certificates only use a bound on the actual field.
    A weaker bound must leave both branches open. -/
private def upper (path : Trail) (limit : Nat) (overwrite := false) :=
  let q := componentStart 1 [] [] [((0,path),.atMost .u64 limit)]
  let q := if overwrite then q.put 0 else q
  let q := q.extract 0 1 1 (remember := true)
  (Coverage.Ranges.comparedLink q 8 1 []).bind (Coverage.Ranges.determined .le .u64 7)

example : upper [(0,1)] 7 = some true := by decide +kernel
example : upper [(0,1)] 8 = none := by decide +kernel
example : upper [(0,0)] 7 = none := by decide +kernel
example : upper [(1,1)] 7 = none := by decide +kernel
example : upper [(0,1)] 7 true = none := by decide +kernel
example : Coverage.Ranges.determined .eq .u64 4 (.upper .u64 7) = none := by decide +kernel
example : Coverage.Ranges.determined .lt .u64 4 (.upper .u32 3) = none := by decide +kernel
example : Coverage.Ranges.determined .gt .u64 4 (.upper .u64 4) = some false := by decide +kernel

private def projected (live : Nat) :=
  let q := (start live).record 1 view.length (.number .u64 3)
  (q.record 0 [] (.same 1 view.length)).record 2 [] (.same 0 [])

example : Coverage.Results.fixed (projected 3) 2 = some (.int .u64 (.pos 3)) := by decide +kernel
example : Coverage.Results.fixed (projected 1) 2 = none := by decide +kernel
example : Coverage.Results.fixed ((projected 3).put 1) 2 = none := by decide +kernel

private def header : Concrete :=
  .instance_of 50 (to_args [.scalar .non_null,.scalar (.int .u64)])

-- The two words of a spilled input must name the same argument as
-- the length guard. A derived header can have a different length.
private def reloadInput (saved current : Link) (overwritten := false) (bound := true)
    (busy := false) (field := 1) (owner := 0) : Bool := Id.run do
  let f : Rattle.Language.Function :=
    ⟨⟨1,[]⟩,[.generic 0],.unit,[.non_null,.usize],.skip⟩
  let image : Rattle.MIR := ⟨none,⟨128⟩,none,[],
    [⟨50,"Header",.type_definition (Translation.tupleDef 2)⟩],[]⟩
  let frame := Coverage.Linked.frame image f [some header] (.scalar .unit)
  let args := {RegisterTypes.empty with regions := [(0,view)]}
  let q := ((start (if busy then 3 else 1)).record 0 [] current).spillAs 1 0 (.saved [([],saved)])
  let q := if bound then q.record 0 view.length (.lower .u64 2) else q
  let q := if overwritten then q.forgetHome 1 else q
  let events : Coverage.Linear.Trace := [(owner,⟨[.behind,.left],.inspect⟩)]
  let p := Place.field_of (.deref (.copy 1) (.generic 0)) 0 field
  let some step := Coverage.Linear.loadMetadata frame args [(1,1,header)] q 2 p events | return false
  return step.next.hidden 2 && step.next.pending.isEmpty && decide (step.rest = events) &&
    decide (step.next.links 2 [] = some (.same 0 view.length)) &&
    ((step.next.put 0).links 2 []).isNone

private def input := Link.parameter 0 true
example : reloadInput input input := by decide +kernel
example : !reloadInput (.parameter 0) input := by decide +kernel
example : !reloadInput input (.parameter 0) := by decide +kernel
example : !reloadInput (.parameter 1 true) input := by decide +kernel
example : !reloadInput input (.parameter 1 true) := by decide +kernel
example : !reloadInput input input (overwritten := true) := by decide +kernel
example : !reloadInput input input (bound := false) := by decide +kernel
example : !reloadInput input input (busy := true) := by decide +kernel
example : !reloadInput input input (field := 0) := by decide +kernel
example : !reloadInput input input (owner := 3) := by decide +kernel

private def published (origin : Link) (path : Trail := []) (offset := 0)
    (cell := header) (other : List RegionView := []) (replace := false) : Bool := Id.run do
  let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.non_null],.unit,[.generic 0],.skip⟩
  let image : Rattle.MIR := ⟨none,⟨128⟩,none,[],
    [⟨50,"Header",.type_definition (Translation.tupleDef 2)⟩],[]⟩
  let frame := Coverage.Linked.frame image f [some header] (.scalar .unit)
  let args := {RegisterTypes.empty with
    regions := (view :: other).map fun r => (5,r)
    returns := fun id => if id.id == 4 then .indirect ⟨path,offset,cell,view,.atLeast 2⟩ else .value}
  let q := (start 1).record 0 [] origin
  let q := if replace then q.put 0 else q
  let some source := Coverage.Linear.publishedHeader frame args [] q (.deref (.copy 0) (.generic 0))
    | return false
  let after := source.after 1 []
  return decide (after.links 1 [] = some (.parameter 5) ∧
    after.links 1 view.length = some (.lower .u64 2))

example : published (.returned 4 0) := by decide +kernel
example : published (.projected 4 [(1,0)]) [(1,0)] := by decide +kernel
example : published (.interior 4 8) [] 8 := by decide +kernel
example : !published (.returned 3 0) := by decide +kernel
example : !published (.returned 4 0) [(1,0)] := by decide +kernel
example : !published (.projected 4 [(0,0)]) [(1,0)] := by decide +kernel
example : !published (.interior 4 8) [] 16 := by decide +kernel
example : !published (.interior 4 8) [(1,0)] 8 := by decide +kernel
example : !published (.returned 4 0) (cell := .scalar .bool) := by decide +kernel
example : !published (.returned 4 0) (replace := true) := by decide +kernel
example : !published (.returned 4 0) (other := [{view with elementAccess := some true}]) :=
  by decide +kernel
example : !published (.returned 4 0) (other := [{view with element := .scalar (.int .u32)}]) :=
  by decide +kernel

-- A checked offset survives loss of the register that named the
-- publication. A second displacement still uses the original extent.
private def window (first next count : Nat) (elem := view.element)
    (entry := 4) (trail : Trail := []) : Bool := Id.run do
  let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.non_null],.unit,[.raw_pointer,.raw_pointer],.skip⟩
  let image : Rattle.MIR := ⟨none,⟨128⟩,none,[],[],[]⟩
  let frame := Coverage.Linked.frame image f [some (.scalar .non_null)] (.scalar .unit)
  let args := {RegisterTypes.empty with
    returns := fun fn => if fn.id == 4 then .readable (.array_of view.element 5) false else .value}
  let q := (start 1).record 0 [] (.projected entry trail)
  unless (Coverage.Linear.withinAllocation frame args [] q 4 0 first).isSome do return false
  let q := (q.put 1 (q.shiftLinks 0 first)).put 0
  unless (Coverage.Linear.withinAllocation frame args [] q 4 1 next).isSome do return false
  let q := (q.put 2 (q.shiftLinks 1 next)).put 1
  return (q.links 2 []).any Link.nonNull &&
    (Coverage.Linear.objectAt frame args [] q 2 (.array_of elem count)).isSome

example : window 2 2 3 := by decide +kernel
example : window 2 8 0 := by decide +kernel
example : !window 2 2 4 := by decide +kernel
example : !window 2 9 0 := by decide +kernel
example : !window 2 1 1 := by decide +kernel
example : !window 2 2 1 (.scalar (.int .i16)) := by decide +kernel
example : !window 2 2 1 (entry := 3) := by decide +kernel
example : !window 2 2 1 (trail := [(1,0)]) := by decide +kernel
example : !Link.nonNull (.interior 4 2) := by decide +kernel

-- The same extent check applies to a window into a stack array.
private def stackWindow (offset count : Nat) (elem := view.element) (filled := true) : Bool :=
  let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[.non_null],.unit,[.non_null],.skip⟩
  let frame := Coverage.Linked.frame ⟨none,⟨128⟩,none,[],[],[]⟩ f [] (.scalar .unit)
  let hs := [(0,0,Concrete.array_of view.element 5)]
  let q := (start 1).point 1 ⟨0,offset,.deref (.copy 0) .unit⟩
  let q := {q with filled := fun _ => filled}
  (Coverage.Linear.objectAt frame .empty hs q 1 (.array_of elem count)).isSome

example : stackWindow 4 3 := by decide +kernel
example : stackWindow 10 0 := by decide +kernel
example : !stackWindow 4 4 := by decide +kernel
example : !stackWindow 3 1 := by decide +kernel
example : !stackWindow 4 3 (.scalar (.int .i16)) := by decide +kernel
example : !stackWindow 4 3 (filled := false) := by decide +kernel

-- A store can put the checked pointer inside another constructor.
-- Only the exact path to that component can recover the publication.
private def storedWindow (path : Trail) :=
  let image : Rattle.MIR := ⟨none,⟨128⟩,none,[],
    [⟨50,"Pair",.type_definition (Translation.tupleDef 2)⟩],[]⟩
  let D := Coverage.Linked.declarations image
  let outer := Concrete.instance_of 50 (to_args [header,.scalar (.int .u64)])
  let q := (start 1).record 0 [] (.projected 4 [])
  let q := q.put 1 (q.shiftLinks 0 2)
  let q := q.put 2 (q.productLinks 0 [.copy 1,.constant .usize 4])
  let q := q.put 3 (q.productLinks 0 [.copy 2,.constant .usize 0])
  let fields := Coverage.Linear.savedLinks D [] q 3 outer
  decide (q.records 3 fields) && decide (fields.lookup path = some (.interior 4 2 true))

example : storedWindow [(0,0),(0,0)] := by decide +kernel
example : !storedWindow [(0,0),(0,1)] := by decide +kernel
example : !storedWindow [(0,1),(0,0)] := by decide +kernel

-- Reading a non-null pointer from a slot cannot justify a second
-- dereference without a separate share for the decoded reference.
private def protectedPointer (indexed : Bool) (provide := true) (mismatch := false)
    (replace := false) (write := false) (overlap := false) : Bool := Id.run do
  let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.non_null],.unit,[.non_null,.non_null],.skip⟩
  let image : Rattle.MIR := ⟨none,⟨128⟩,none,[],[],[]⟩
  let frame := Coverage.Linked.frame image f [] (.scalar .unit)
  let target := Concrete.scalar (.int .i32)
  let a := frame.locals.length
  let view := {view with element := .scalar .non_null, referent := if provide then some (4,target) else none}
  let args := {RegisterTypes.empty with
    roots := if overlap then [a] else []
    regions := [(7,view)]
    nested := fun i key => if i == a && key == 4 then
      some (write,if mismatch then .scalar .bool else target) else none
    returns := fun id => if id.id == 4 && provide then .pointer target else .readable (.scalar .non_null)}
  let q := if indexed then
      ((start 2).record 0 [] (.parameter 7)).record 1 [] (.element 0 view .u64 8)
    else (start 2).record 1 [] (.projected 4 [])
  let q := if replace then q.put (if indexed then 0 else 1) else q
  let some reader := Coverage.Linear.referenceLoad frame args [] q (.deref (.copy 1) .non_null)
    | return false
  let next := reader.after 2 []
  let part := Place.deref (.copy 2) (.int .i32)
  return (Coverage.Linear.reader frame args [] next part).isSome &&
    (Coverage.Linear.writer frame args [] next part).isNone

example : protectedPointer false := by decide +kernel
example : protectedPointer true := by decide +kernel
example : !protectedPointer false (provide := false) := by decide +kernel
example : !protectedPointer true (provide := false) := by decide +kernel
example : !protectedPointer true (mismatch := true) := by decide +kernel
example : !protectedPointer false (replace := true) := by decide +kernel
example : !protectedPointer true (replace := true) := by decide +kernel
example : !protectedPointer false (write := true) := by decide +kernel
example : !protectedPointer false (overlap := true) := by decide +kernel

-- A pointer slot can name the payload of a stack owner without
-- granting write permission to the immutable slot itself.
open Rust.Borrow.Places in
private def ownedTarget (full : Bool) (declared := true) (replaced := false)
    (badPath := false) (wrongKey := false) : Bool := Id.run do
  let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.non_null],.unit,[.non_null,.non_null],.skip⟩
  let image : Rattle.MIR := ⟨none,⟨128⟩,none,[],[],[]⟩
  let frame := Coverage.Linked.frame image f [] (.scalar .unit)
  let c := Concrete.scalar (.int .i32)
  let holder := frame.locals.length
  let args := {RegisterTypes.empty with
    contents := fun a k => if a == holder && k == 4 then some (field 1) else none
    nested := fun a k => if a == holder && k == 4 then some (full,c) else none
    returns := fun id => if declared && id.id == 4 then .pointer c full else .value}
  let home := [(0,0,Concrete.scalar .non_null)]
  let origin := Link.stored (if wrongKey then 5 else 4) [] 0 (0,field 1)
  let q := ((start 2).store 0).record 1 [] origin
  let slot := Place.deref (.copy 1) .non_null
  let some load := Coverage.Linear.referenceLoad frame args home q slot | return false
  let next := load.after 2 []
  let next := if replaced then next.store 0 else next
  let target := Place.deref (.copy 2) (.int .i32)
  let some access := Coverage.Linear.reader frame args home next target | return false
  let update := Coverage.Linear.writer frame args home next target
  let pre := field 1 ++ field (if badPath then 0 else 1)
  let move := fun path => (Coverage.Linear.cleanup frame args home next (0,⟨path,.move⟩)).isSome
  let proposal := Coverage.Control.publishedLoadLinks (Coverage.Linked.declarations image)
    args [((1,[]),origin)] 1 0 (.scalar .non_null) holder [.behind]
  return load.name == 0 && load.path == field 1 && access.name == 0 && access.path == pre &&
    proposal == some [([],.captured holder 4 (some (0,0,pre)))] &&
    (Coverage.Linear.writer frame args home next slot).isNone &&
    update.isSome == full && update.all (fun w => w.name == 0 && w.path == pre) &&
    move pre == full && !move (pre ++ field 0) &&
    ((next.put 0).links 2 []).isNone

example : ownedTarget false := by decide +kernel
example : ownedTarget true := by decide +kernel
example : !ownedTarget true (declared := false) := by decide +kernel
example : !ownedTarget true (replaced := true) := by decide +kernel
example : !ownedTarget true (badPath := true) := by decide +kernel
example : !ownedTarget true (wrongKey := true) := by decide +kernel

-- The slot follows the declared layout on both direct and owner loads.
private def slotField (left : Concrete) (j : Nat) : Bool :=
  let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.non_null],.unit,[],.skip⟩
  let image : Rattle.MIR := ⟨none,⟨128⟩,none,[],
    [⟨50,"Pair",.type_definition (Translation.tupleDef 2)⟩],[]⟩
  let pair := Concrete.instance_of 50 (to_args [left,.scalar .non_null])
  let frame := Coverage.Linked.frame image f [some pair] (.scalar .unit)
  (Scan.pointerSlot frame (.field_of (.deref (.copy 0) (.generic 0)) 0 j)).isSome

example : slotField (.scalar .non_null) 0 := by decide +kernel
example : !slotField (.scalar .non_null) 1 := by decide +kernel
example : !slotField (.scalar (.int .u64)) 0 := by decide +kernel
example : !slotField (.scalar .non_null) 2 := by decide +kernel

-- A full share for an inner target cannot write the enclosing cell.
-- Only an independently declared parent permits the sibling load and
-- establishes the component type for a partial storage end.
open Rust.Borrow.Places in
private def enclosingCell (parent full : Bool) (changed := false) (entry := 4)
    (part := 0) (root := 1) : Bool := Id.run do
  let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.non_null],.unit,[.non_null,.non_null],.skip⟩
  let image : Rattle.MIR := ⟨none,⟨128⟩,none,[],
    [⟨50,"Header",.type_definition (Translation.tupleDef 2)⟩],[]⟩
  let frame := Coverage.Linked.frame image f [some header] (.scalar .unit)
  let c := Concrete.scalar (.int .i32)
  let holder := frame.locals.length
  let args := {RegisterTypes.empty with
    contents := fun a k => if a == 0 && k == 0 || a == holder && k == 4 then some (field 1) else none
    nested := fun a k => if a == holder && k == 4 then some (full,c) else none
    returns := fun id => if id.id == 4 then .pointer c full (if parent then some header else none) else .value}
  let hs := [(0,0,Concrete.scalar .non_null)]
  let q := ((start 2).saveAs 0 (.saved [([],.projected entry [])])).record 1 [] (.stored 4 [] 0 (0,field 1))
  let q := if changed then q.store 0 else q
  let place := Place.deref (.copy 1) (.generic 0)
  let sibling := Place.field_of place 0 1
  let some load := Coverage.Linear.reader frame args hs q sibling | return false
  let slot := Place.field_of place 0 0
  let some ptr := Coverage.Linear.referenceLoad frame args hs q slot | return false
  let next := ptr.after 2 []
  let t := Place.deref (.copy 2) (.int .i32)
  return load.name == 0 && load.path == field 1 ++ field 1 &&
    (Coverage.Linear.writer frame args hs q sibling).isNone &&
    (Coverage.Linear.writer frame args hs q slot).isNone &&
    (Coverage.Linear.writer frame args hs next t).isSome == full &&
    (Coverage.Linear.cleanup frame args hs next (0,⟨field root ++ field part,.deinit⟩)).isSome

example : enclosingCell true false := by decide +kernel
example : enclosingCell true true := by decide +kernel
example : !enclosingCell false true := by decide +kernel
example : !enclosingCell true true (changed := true) := by decide +kernel
example : !enclosingCell true true (entry := 5) := by decide +kernel
example : !enclosingCell true true (part := 2) := by decide +kernel
example : !enclosingCell true true (root := 0) := by decide +kernel

-- A protected slot in a payload follows that exact return path.
-- Neither the root, another variant nor another field can reuse it.
private def componentSlot (path : Trail) (key := 7) (full := false) : Bool := Id.run do
  let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[.non_null],.unit,[.non_null],.skip⟩
  let image : Rattle.MIR := ⟨none,⟨128⟩,none,[],[],[]⟩
  let frame := Coverage.Linked.frame image f [] (.scalar .unit)
  let cell := Concrete.scalar (.int .u8)
  let args := {RegisterTypes.empty with
    nested := fun a k => if a == frame.locals.length && k == 7 then some (full,cell) else none
    returns := fun id => if id.id == 7 then .pointer cell false none [(1,0),(0,1)] else .value}
  let q := (start 1).record 0 [] (.projected key path)
  let some slot := Coverage.Linear.referenceLoad frame args [] q (.deref (.copy 0) .non_null)
    | return false
  let target := Place.deref (.copy 1) (.int .u8)
  let next := slot.after 1 []
  return (Coverage.Linear.reader frame args [] next target).isSome &&
    (Coverage.Linear.writer frame args [] next target).isNone

example : componentSlot [(1,0),(0,1)] := by decide +kernel
example : !componentSlot [] := by decide +kernel
example : !componentSlot [(1,0)] := by decide +kernel
example : !componentSlot [(0,0),(0,1)] := by decide +kernel
example : !componentSlot [(1,0),(0,0)] := by decide +kernel
example : !componentSlot [(1,0),(0,1)] 8 := by decide +kernel
example : !componentSlot [(1,0),(0,1)] 7 true := by decide +kernel

-- A provider can publish a pointer through arbitrarily many read-only
-- slots. Following copies preserves depth, while a redefinition or a
-- conflicting type prevents inference of a single chain.
private def throughSlots : List Statement :=
  [.assign 1 (.load (.deref (.copy 0) .non_null)),
   .assign 2 (.operand (.copy 1)),
   .assign 3 (.load (.deref (.copy 2) .non_null)),
   .assign 4 (.operand (.copy 3)),
   .assign 5 (.load (.deref (.copy 4) .non_null))]

private def readLeaf : Statement := .assign 6 (.load (.deref (.copy 5) (.int .i32)))

example : Scan.readChain (throughSlots ++ [readLeaf]) 1 false =
    some [.non_null,.non_null,.non_null,.non_null,.int .i32] := by decide +kernel
example : Scan.readChain (throughSlots ++ [readLeaf, .store (.deref (.copy 5) (.int .i32)) (.copy 6)])
    1 false = none := by decide +kernel
example : Scan.readChain (throughSlots ++ [readLeaf, .assign 7 (.load (.deref (.copy 5) .bool))])
    1 false = none := by decide +kernel
example : Scan.readChain (throughSlots ++ [.assign 5 (.operand (.copy 0)), readLeaf])
    1 false = some [.non_null,.non_null,.non_null,.non_null] := by decide +kernel

private def indexedTarget : Place :=
  .element_of (.field_of (.deref (.copy 5) (.generic 1)) 0 2) (.copy 7)

example : Scan.requestedObject indexedTarget = some (5,.generic 1) := by decide +kernel
example : Scan.requestedObject (.further indexedTarget (.copy 6)) = none := by decide +kernel
example : Scan.readChain (throughSlots ++ [.assign 6 (.address_of indexedTarget)])
    1 false = some [.non_null,.non_null,.non_null,.non_null,.generic 1] := by decide +kernel
example : Scan.readChain (throughSlots ++ [.store indexedTarget (.copy 6)])
    1 false = none := by decide +kernel

private def slotView (path : Trail) (available := true) (complete := true) : Bool := Id.run do
  let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[.non_null],.unit,[.non_null,.non_null],.skip⟩
  let image : Rattle.MIR := ⟨none,⟨128⟩,none,[],[],[]⟩
  let frame := Coverage.Linked.frame image f [] (.scalar .unit)
  let graph : ReadGraph :=
    [(4,[{ty := .scalar .non_null,edges := [([],5)]}]),
     (5,[{ty := .scalar .non_null,edges := if complete then [([],6)] else []}]),
     (6,[{ty := .scalar (.int .u8)}])]
  let args := {RegisterTypes.empty with
    readGraph := if available then graph else []
    returns := fun _ => .graph graph 4 [(1,0)]}
  let q := (start 1).record 0 [] (.projected 9 path)
  let some slot := Coverage.Linear.graphRead frame args [] q (.deref (.copy 0) .non_null)
    | return false
  let next := slot.after 1 []
  let some nested := Coverage.Linear.graphRead frame args [] next (.deref (.copy 1) .non_null)
    | return false
  let done := nested.after 2 []
  return done.links 0 [] == some (.projected 9 path) &&
    done.links 2 [] == some (.graph 6 none) &&
    (Coverage.Linear.writer frame args [] done (.deref (.copy 2) (.int .u8))).isNone

example : slotView [(1,0)] := by decide +kernel
example : !slotView [(0,0)] := by decide +kernel
example : !slotView [(1,0)] false := by decide +kernel
example : !slotView [(1,0)] true false := by decide +kernel

private def retiredPayload (suffix : Borrow.Places.Path) (linked := true) (kept := true) : Bool :=
  let payload := Borrow.Places.field 1
  let graph : ReadGraph :=
    [(4,[{ty := .scalar .non_null,edges := if linked then [([],5)] else []}]),
     (5,[{ty := .scalar (.int .i32)}])]
  let args := {RegisterTypes.empty with
    readGraph := graph
    contents := fun i k => if (i,k) == (1,0) || (i,k) == (3,9) then some payload else none
    returns := fun _ => .graph graph 4 []}
  let q := (start 2).spillAs 1 1 (.saved [([],.projected 9 [])])
  let q := if kept then q else q.forgetHome 1
  decide (q.homeComponent args [(1,1,.scalar .non_null)] 3 1 (payload ++ suffix) =
    some (.scalar (.int .i32),[]))

example : retiredPayload (Borrow.Places.field 1) := by decide +kernel
example : !retiredPayload (Borrow.Places.field 0) := by decide +kernel
example : !retiredPayload (Borrow.Places.field 1) false := by decide +kernel
example : !retiredPayload (Borrow.Places.field 1) true false := by decide +kernel

private def readFamily : RegisterTypes :=
  let rule : Callee → ResultRule := fun id =>
    if id.id == 2 then .readable (.scalar .bool) false
    else .pointer (.scalar .non_null) false none [(1,0)]
  {RegisterTypes.empty with returns := rule}

private def choices (a : RegisterTypes) : Option (Nat × Nat) := do
  let .refined cell false [] := a.returns ⟨2,[]⟩ | none
  let .graph _ root [(1,0)] := a.returns ⟨5,[]⟩ | none
  let [slot] ← a.readGraph.lookup root | none
  let k ← slot.edges.lookup []
  let [child] ← a.readGraph.lookup k | none
  return (← cell.variant,← child.view.variant)

private def sites : Scan.StableTags := [(2,false,2),(5,true,2)]

example : (sites.expand readFamily).bind (·.mapM choices) =
    some [(0,0),(0,1),(1,0),(1,1)] := by decide +kernel
example : (sites.expand readFamily 3).isNone := by decide +kernel
example : (Scan.StableTags.choose readFamily 2 true 0).isNone := by decide +kernel
example : (Scan.StableTags.choose readFamily 5 false 0).isNone := by decide +kernel

private def namedSlots : RegisterTypes :=
  { RegisterTypes.empty with contents := fun i d =>
      if d == 8 && i > 0 then some (Borrow.Places.field 1) else none }

example : Coverage.ParameterFields.localContents 1 namedSlots [7] 3 8 =
    some (Borrow.Places.field 1) := by decide +kernel
example : Coverage.ParameterFields.localContents 1 namedSlots [7] 3 0 = none := by decide +kernel
example : Coverage.ParameterFields.localContents 1 namedSlots [7] 7 8 = none := by decide +kernel

private def reborrow (offset : Nat) (drop := false) : State :=
  let q := (start 3).record 1 [] (.captured 0 7 (some (0,0,[.behind])))
  let q := q.record 2 [] (.address ⟨1,offset,.deref (.copy 1) .non_null⟩)
  if drop then q.put 1 else q

example : (reborrow 0).suppliesLink 2 [] (.captured 0 7) = true := by decide +kernel
example : (reborrow 1).suppliesLink 2 [] (.captured 0 7) = false := by decide +kernel
example : (reborrow 0 true).suppliesLink 2 [] (.captured 0 7) = false := by decide +kernel
example : (reborrow 0).suppliesLink 2 [] (.captured 0 8) = false := by decide +kernel
example : (reborrow 0).suppliesLink 2 [(0,0)] (.captured 0 7) = false := by decide +kernel

example : (reborrow 0).records 2 [([],.captured 0 7)] := by decide +kernel
example : ¬ (reborrow 1).records 2 [([],.captured 0 7)] := by decide +kernel
example : ¬ (reborrow 0 true).records 2 [([],.captured 0 7)] := by decide +kernel
example : ¬ (reborrow 0).records 2 [([],.captured 0 8)] := by decide +kernel

open Rust.Borrow.Places in
private def holderLoan (nested : Bool) : Bool :=
  let c := Concrete.scalar (.int .i32)
  let args := {RegisterTypes.empty with
    roots := [7]
    contents := fun i d => if i == 0 && d == 0 then some (field 1) else none
    nested := fun i d =>
      if i == 7 && d == 0 || nested && i == 0 && d == 7 then some (true,c) else none}
  let q := ((start 3).record 0 [] (.captured 0 7)).record 1 [] (.captured 0 7)
  (q.protectedAccess args (.assign 2 (.load (.deref (.copy 1) .non_null)))
    [(1,⟨[],.copy⟩),(0,⟨field 1 ++ [.behind],.lend 4⟩)]).isSome

example : holderLoan false := by decide +kernel
example : !holderLoan true := by decide +kernel

end Tests.Subregions
