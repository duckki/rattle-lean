-- Local: Exact stack components, active variants and permission at a restored write.
import Rust.Proofs.Coverage.ParameterFields
import Rust.Proofs.Coverage.ResultViews
import Rust.Proofs.Coverage.Permissions
import Rust.Proofs.Coverage.LinkedFrame

namespace Tests.SavedVariants
open Rust Rust.Coverage Rust.Translation Rust.Translation.Import

private def returning (ts : Array Rust.MIR.Ty) : Rust.MIR.Function :=
  ⟨"returning",0,ts,⟨.Runtime .Optimized,0,none,#[0],
    #[⟨#[],⟨⟨⟨0⟩,0⟩,.Return⟩,false⟩]⟩,#[]⟩

-- A local constructor must supply both its tag and a stable component
-- address. Replacing the home clears both, even when the saved pointer
-- continues to name an allocation elsewhere.
open Rattle.Language Rust.Storage.Linear in
private def constructedVariant (tracked : Bool) (stale := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.unit,[.unit,.non_null,.generic 0,.non_null],.skip⟩
    let parent := Concrete.instance_of 50 (to_args [.scalar .non_null])
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let home := Place.deref (.copy 1) (.generic 0)
    let field := Place.field_of home 1 0
    let hs := [(1,1,parent)] ++ if tracked then [(3,3,Concrete.scalar .bool)] else []
    let q := (start 0).point 4 (identityAddress 3)
    let q := q.put 2 (q.productLinks 1 [.copy 4])
    let store := Body.seq (.store home (.copy 2)) .skip
    (Linear.destination frame hs q 2 parent store).any fun dst =>
      let next := if stale then dst.next.store 1 else dst.next
      Control.selectedHome next 1 1 && !Control.selectedHome next 1 0 &&
        (Linear.reader frame .empty hs next field).any fun r =>
          (r.after 5 []).alias 5 == some (identityAddress 3)

example : constructedVariant true := by decide +kernel
example : !constructedVariant false := by decide +kernel
example : !constructedVariant true true := by decide +kernel

-- A nested selection needs the tag at each enclosing position. The
-- register used for the access can differ from the allocation register.
-- Replacing the payload also needs a proof that every decoded inner
-- variant reestablishes the outer niche tag. Both operations must
-- reject an unobserved tag or a stale selection.
open Rattle.Language Rust.Storage.Linear in
private def nestedVariant (outer inner : Nat) (path : Trail) (stale := false) (write := false)
    (move := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.unit,[.unit,.non_null,.non_null],.skip⟩
    let choice := fun c => Concrete.instance_of 50 (to_args [c])
    let parent := choice (choice (.scalar (.int .u32)))
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let hs := [(1,1,parent)]
    let home := Place.deref (.copy 1) (.generic 0)
    let alias := Place.deref (.copy 2) (.generic 0)
    let field := Place.field_of alias 1 0
    let q := (((start 0).store 1).point 2 ⟨1,0,home⟩).observeTag 1 3 outer
    (Linear.observedSite frame .empty hs q field).any fun h =>
      h.root == 1 && h.name == 2 && h.trail == [(1,0)] &&
      let q := q.observeTag 1 4 inner path
      let q := if stale then q.store 1 else q
      let p := Place.field_of field 1 0
      if move then (Linear.cleanup frame .empty hs q (1,⟨componentPath [(1,0),(1,0)],.move⟩)).isSome
      else if write then (Linear.writer frame .empty hs q p).isSome
      else (Linear.cell frame .empty hs q p).isSome

example : nestedVariant 1 1 [(1,0)] := by decide +kernel
example : !nestedVariant 0 1 [(1,0)] := by decide +kernel
example : !nestedVariant 1 0 [(1,0)] := by decide +kernel
example : !nestedVariant 1 1 [(1,1)] := by decide +kernel
example : !nestedVariant 1 1 [(1,0)] true := by decide +kernel

example : nestedVariant 1 1 [(1,0)] (write := true) := by decide +kernel
example : !nestedVariant 0 1 [(1,0)] (write := true) := by decide +kernel
example : !nestedVariant 1 0 [(1,0)] (write := true) := by decide +kernel
example : !nestedVariant 1 1 [(1,1)] (write := true) := by decide +kernel
example : !nestedVariant 1 1 [(1,0)] true true := by decide +kernel

-- Erasing the destructor must not let a nested move use a tag
-- belonging to a sibling or to a value that has already been replaced.
example : nestedVariant 1 1 [(1,0)] (move := true) := by decide +kernel
example : !nestedVariant 0 1 [(1,0)] (move := true) := by decide +kernel
example : !nestedVariant 1 0 [(1,0)] (move := true) := by decide +kernel
example : !nestedVariant 1 1 [(1,1)] (move := true) := by decide +kernel
example : !nestedVariant 1 1 [(1,0)] true (move := true) := by decide +kernel

-- Taking a second address through the first must retain both field
-- selections. A later read rechecks both tags and the actual offset.
open Rattle.Language Rust.Storage.Linear in
private def nestedAddress (outer inner : Nat) (delta := 0) (stale := false) (direct := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let f : Rattle.Language.Function := ⟨⟨2,[]⟩,[],.unit,[.unit,.non_null,.non_null],.skip⟩
    let choice := fun c => Concrete.instance_of 50 (to_args [c])
    let child := choice (.scalar (.int .u32))
    let parent := choice child
    let frame := Linked.frame image f [some parent,some child] (.scalar .unit)
    let hs := [(1,1,parent)]
    let first := Place.field_of (.deref (.copy 1) (.generic 0)) 1 0
    let second := Place.field_of (.deref (.copy 2) (.generic 1)) 1 0
    let q := ((start 0).store 1).observeTag 1 3 outer
    let q := q.observeTag 1 4 inner [(1,0)]
    (Footprints.select frame first).any fun part =>
      let q := q.point 2 ⟨1,part.offset + (if direct then delta else 0),first⟩
      if direct then (Linear.homeAccess frame hs (if stale then q.store 1 else q) second).isSome else
      (Footprints.select frame second).any fun slot =>
        (Linear.directAddress frame .empty hs q second 2 slot.path).any fun ⟨ref,_⟩ =>
          let q := q.point 5 {ref with offset := ref.offset + delta}
          let q := if stale then q.store 1 else q
          decide (ref.place = Place.field_of first 1 0) &&
            (Linear.homeAccess frame hs q (.deref (.copy 5) (.int .u32))).isSome

example : nestedAddress 1 1 (direct := true) := by decide +kernel
example : !nestedAddress 1 0 (direct := true) := by decide +kernel
example : !nestedAddress 1 1 1 (direct := true) := by decide +kernel
example : !nestedAddress 1 1 0 true true := by decide +kernel
example : nestedAddress 1 1 := by decide +kernel
example : !nestedAddress 0 1 := by decide +kernel
example : !nestedAddress 1 0 := by decide +kernel
example : !nestedAddress 1 1 1 := by decide +kernel
example : !nestedAddress 1 1 0 true := by decide +kernel

-- A pointer to a nested payload may have the same machine address
-- as the home. Its path still identifies which observation is needed.
open Rattle.Language in
private def zeroOffsetTags (j : Nat) :=
  let part := Place.field_of (.field_of (.deref (.copy 4) (.generic 0)) 0 j) 1 0
  let links : Control.Links := [((14,[]),.address ⟨5,0,part⟩)]
  let p := Control.originalPlace links (.deref (.copy 14) .non_null)
  Control.projectedTag [(5,[(0,0)])] p

example : zeroOffsetTags 0 = [(5,[(0,0)],1)] := by decide +kernel
example : zeroOffsetTags 1 = [] := by decide +kernel

-- Observing the active tag and keeping a component publication
-- are independent requirements at a join. A write also needs the
-- provider's full share for the reference extracted from this field.
open Rattle.Language Rust.Storage.Linear in
private def savedVariant (rule : References.ResultRule) (k := 1) (stale := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.unit,[.unit,.non_null,.generic 0,.non_null],.skip⟩
    let parent := Concrete.instance_of 50 (to_args [.array_of (.scalar .non_null) 2])
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let args := {References.RegisterTypes.empty with returns := fun _ => rule}
    let q := (start 0).put 2 ((start 0).resultLinks (.call 2 (.function 4 []) []))
    let home := Place.deref (.copy 1) (.generic 0)
    let hs := [(1,1,parent)]
    let store := Body.seq (.store home (.copy 2)) .skip
    (Linear.destination frame hs q 2 parent store args).any fun dst =>
      let tested := dst.next.observeTag 1 4 k
      let marks := [(1,[],k)]
      let next := Control.state hs dst.next [1] [] [] [] marks
      let next := if stale then next.store 1 else next
      Control.provides hs dst.next tested [1] [] [] [] marks &&
      !Control.provides hs dst.next dst.next [1] [] [] [] marks &&
      !Control.provides hs dst.next ((dst.next.store 1).observeTag 1 4 k) [1] [] [] [] marks &&
      (Linear.reader frame args hs next (.field_of (.field_of home 1 0) 0 0)).any fun r =>
        (Linear.writer frame args hs (r.after 3 []) (.deref (.copy 3) .bool)).isSome

example : savedVariant (.views [([(1,0),(0,0)],.scalar .bool,true)]) := by decide +kernel
example : !savedVariant (.views [([(1,0),(0,0)],.scalar .bool,false)]) := by decide +kernel
example : !savedVariant (.views [([(1,0),(0,1)],.scalar .bool,true)]) := by decide +kernel
example : !savedVariant (.views [([(1,0),(0,0)],.scalar .bool,true)]) 0 := by decide +kernel
example : !savedVariant (.views [([(1,0),(0,0)],.scalar .bool,true)]) 1 true := by decide +kernel
example : !savedVariant .value := by decide +kernel

-- A register switch also uses the constructor bits. Replacing
-- the register restores the full set of candidate tags.
open Rust.Storage.Linear in
private def registerTags (stale : Bool) :=
  let q := (start 0).put 1 ((start 0).productLinks 1 [])
  let q := if stale then q.put 1 else q
  (Results.restrictTags q 1 (indices 3)).filterMap Rattle.Denotation.as_bits

example : registerTags false = [1] := by decide +kernel
example : registerTags true = [0,1,2] := by decide +kernel

-- A constructor tag can cross a stack load and a product store.
-- The saved bits constrain only that field of the current value.
open Rattle.Language Rust.Storage.Linear in
private def repackedTag (index : Nat) (path : Trail) (overwrite := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.unit,[.unit,.non_null,.non_null],.skip⟩
    let choice := fun c => Concrete.instance_of 50 (to_args [c])
    let child := choice (.scalar (.int .u32))
    let parent := choice child
    let frame := Linked.frame image f [some child,some parent] (.scalar .unit)
    let hs := [(1,1,child),(2,2,parent)]
    let one := Place.deref (.copy 1) (.generic 0)
    let two := Place.deref (.copy 2) (.generic 1)
    let q := (start 0).put 3 ((start 0).productLinks 0 [])
    (Linear.destination frame hs q 3 child (.seq (.store one (.copy 3)) .skip)).any fun dst =>
      (Linear.reader frame .empty hs dst.next one).any fun r =>
        let q := r.after 4 []
        let q := q.put 5 (q.productLinks 1 [.copy 4])
        (Linear.destination frame hs q 5 parent (.seq (.store two (.copy 5)) .skip)).any fun out =>
          let q := if overwrite then out.next.store 2 else out.next
          (q.memory.entry 2).admits index path

example : repackedTag 0 [(1,0)] := by decide +kernel
example : !repackedTag 1 [(1,0)] := by decide +kernel
example : repackedTag 1 [(1,1)] := by decide +kernel
example : repackedTag 1 [(1,0)] true := by decide +kernel

-- Only direct definitions before the switch can establish a local
-- selector. Replacing the product, resetting storage or encountering
-- an indirect write must discard this evidence.
open Miri.MIR in
private def localSelector (extra : Array StatementKind := #[]) (field := 0)
    (kind := Rust.MIR.Aggregate.option) : Option Nat :=
  let f := returning #[.unit,.aggregate kind [0],.aggregate (.tuple 1) [1],.int .isize]
  let f := {f with body := {f.body with locals := #[0,1,2,3,1]}}
  let test := Operand.Move ⟨3,#[]⟩
  let code := #[StatementKind.Assign ⟨1,#[]⟩ (.Aggregate (.Adt 0 0 #[] none none) #[]),
    .Assign ⟨4,#[]⟩ (.Use (.Move ⟨1,#[]⟩) .No),
    .Assign ⟨2,#[]⟩ (.Aggregate .Tuple #[.Copy ⟨4,#[]⟩])] ++ extra ++
    #[.Assign ⟨3,#[]⟩ (.Discriminant ⟨2,#[.Field field 1]⟩)]
  let b : BasicBlock := ⟨code.map (Statement.mk ⟨⟨0⟩,0⟩),
    ⟨⟨⟨0⟩,0⟩,.SwitchInt test ⟨#[.Case 0 1],2⟩⟩,false⟩
  Projection.switchIndex f b test

example : localSelector = some 0 := by decide +kernel
example : localSelector #[] 1 = none := by decide +kernel
example : localSelector #[.StorageDead 2] = none := by decide +kernel
example : localSelector #[.Assign ⟨2,#[]⟩ (.Use (.Copy ⟨0,#[]⟩) .No)] = none := by decide +kernel
example : localSelector #[.Assign ⟨4,#[.Deref]⟩ (.Use (.Copy ⟨0,#[]⟩) .No)] = none := by decide +kernel
example : localSelector #[] 0 (.tagged "Choice" [0,1] .isize [2,3]) = none := by decide +kernel

-- A store through a reloaded result uses the source path of the
-- protected payload. Naming the payload does not upgrade a read share.
open Rattle.Language Rust.Storage.Linear Rust.Borrow.Places in
private def restoredWrite (rule : References.ResultRule) (stale := false)
    (slot := 1) (key := 9) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[],.unit,[.unit,.non_null,.unit,.non_null,.non_null],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let args := {References.RegisterTypes.empty with
      returns := fun fn => if fn.id == key then rule else .value
      contents := fun i off => if i == 3 && off == 0 then some (.behind :: field slot) else none}
    let q := ((start 0).store 1).point 3 (identityAddress 1)
    let refs := q.fromSlot args 1 0 3 [.behind] fun p => some (.projected 9 p)
    let q := q.put 4 refs
    let q := if stale then q.store 1 else q
    let place := Place.deref (.copy 4) .bool
    (Linear.writer frame args [] q place).any fun w =>
      (Linear.reader frame args [] q place).any fun r =>
        w.name == 3 && w.path == .behind :: field 1 && w.name == r.name && w.path == r.path

example : restoredWrite (.readable (.scalar .bool) true) := by decide +kernel
example : !restoredWrite (.readable (.scalar .bool)) := by decide +kernel
example : !restoredWrite (.readable (.scalar .bool) true) true := by decide +kernel
example : !restoredWrite (.readable (.scalar .bool) true) (slot := 2) := by decide +kernel
example : !restoredWrite (.readable (.scalar .bool) true) (key := 8) := by decide +kernel
example : !restoredWrite (.readable (.scalar .unit) true) := by decide +kernel

-- Saving a displaced input pointer keeps its value relative to the
-- holder base. Only the matching live base can reconnect that address.
open Rattle.Language Rust.Storage.Linear in
private def restoredInput (input := 0) (holder := 7) (stale := false)
    (nested := false) (offset := 4) : Bool :=
  let ref : Alias := ⟨0,4,.field_of (.deref (.copy 0) (.generic 0)) 1 0⟩
  let q := (componentStart 1 [((0,[]),7)]).point 2 ref
  let saved := q.snapshot (.address ref)
  let args := {References.RegisterTypes.empty with
    nested := fun _ _ => if nested then some (false,.scalar .bool) else none}
  let q := (componentStart 1 [((0,[]),holder)]).put 0 fun _ => some (.captured input holder)
  let q := if stale then q.put 0 else q
  let q := q.point 5 ⟨3,4,.deref (.copy 3) .non_null⟩
  let fields := fun (_ : Trail) => some saved
  let loaded := q.fromSlot args 3 offset 5 [.behind] fields
  saved == .inputAddress 0 7 ref && loaded [] == some (.address ref)

example : restoredInput = true := by decide +kernel
example : !restoredInput (input := 1) := by decide +kernel
example : !restoredInput (holder := 8) := by decide +kernel
example : !restoredInput (stale := true) := by decide +kernel
example : !restoredInput (nested := true) := by decide +kernel
example : !restoredInput (offset := 0) := by decide +kernel

-- An address of a spilled parameter can be copied before the load.
-- The access checker still requires the original slot to be intact.
open Rattle.Language Rust.Storage.Linear in
private def spilledAddress (y : Nat) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let load := Statement.assign 4 (.load (.deref (.copy 3) .non_null))
    let code := Statement.store (.deref (.copy 1) .non_null) (.copy 0) ⨾
      .assign 2 (.address_of (.deref (.copy y) .non_null)) ⨾
      .assign 3 (.operand (.copy 2)) ⨾ load ⨾ .skip
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.non_null],.unit,[.non_null,.non_null,.non_null,.non_null],code⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let links := Control.spilledLinks frame code [(4,load)] [((0,[]),.captured 0 5)]
    links.lookup (4,[]) == some (.captured 0 5)

example : spilledAddress 1 := by decide +kernel
example : !spilledAddress 0 := by decide +kernel
example : !spilledAddress 4 := by decide +kernel

-- Alternative payloads have separate source names, even when their
-- types and offsets coincide. Shared references stop ownership lookup.
private def choiceOwners (kind : Rust.MIR.Aggregate) (fields : List Nat) :=
  let m := returning #[.bool,.boxed 0,.aggregate kind fields,.ref .Not 1]
  Rust.Translation.productOwners m 5 [] 2 []

open Rust.Borrow.Places in
example : choiceOwners .option [1] = [(.right :: field 0,field 1)] := by decide +kernel

open Rust.Borrow.Places in
example : choiceOwners (.adt "Choice" [1,1]) [1,1] =
    [(field 0,field 1),(.right :: field 0,field 1)] := by decide +kernel

example : choiceOwners .option [3] = [] := by decide +kernel
example : choiceOwners (.adt "Choice" [1,1]) [1] = [] := by decide +kernel

-- Arrays have an extra path step at each nesting level. The
-- logical name and the physical trail must identify the same element.
open Rattle.Language Rust.Borrow.Places in
private def indexedHolder (j k : Nat) (variant := 0) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let d := Linked.declarations image
    let t := Concrete.array_of (.array_of (.scalar .non_null) 3) 2
    let trail := [(variant,1),(0,j)]
    let path := elementSlot 1 ++ elementSlot k
    Rust.Storage.componentName d t trail == some path &&
      ParameterFields.locate d 5 t path == some trail

example : indexedHolder 2 2 := by decide +kernel
example : !indexedHolder 1 2 := by decide +kernel
example : !indexedHolder 3 3 := by decide +kernel
example : !indexedHolder 1 1 1 := by decide +kernel

open Rust.Borrow.Places in
example : Rust.Translation.productOwners
    (returning #[.bool,.boxed 0,.aggregate .option [1],.array 2 2]) 5 [] 3 [] =
    [(elementSlot 0 ++ (.right :: field 0),field 1),
     (elementSlot 1 ++ (.right :: field 0),field 1)] := by decide +kernel

-- A stack spill can hold an owner in just one variant. The proposed
-- pointer link retains both its variant and its exact field number.
open Rattle.Language Rust.Storage.Linear in
private def spilledChoice (tag field : Nat) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let choice := Concrete.instance_of 50 (to_args [.scalar .non_null])
    let place := Place.deref (.copy 1) (.generic 0)
    let load := Statement.assign 2 (.load (.field_of place 1 0))
    let code := Statement.store place (.copy 0) ⨾ load ⨾ .skip
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.generic 0],.unit,[.non_null,.non_null],code⟩
    let frame := Linked.frame image f [some choice] (.scalar .unit)
    let links := Control.spilledLinks frame code [(2,load)] [((0,[(tag,field)]),.captured 0 5)]
    links.lookup (2,[]) == some (.captured 0 5)

example : spilledChoice 1 0 := by decide +kernel
example : !spilledChoice 0 0 := by decide +kernel
example : !spilledChoice 1 1 := by decide +kernel

-- The two exits of a guard can depend on the same earlier tag.
-- Carry the demand back across a neutral arm, stopping at a new
-- observation, a replacement, or an incompatible requirement.
open Rattle.Language in
private def tagAcross (other : Option Nat) (expected : Control.HomeTags)
    (write := false) (observe := false) (resolved : List (Nat × List (Nat × Storage.Linear.Trail)) := []) :=
  let s : Borrow.Flow.Source := {
    accesses := fun _ j =>
      if j == 0 then some ([],[1])
      else if j == 1 then some (if write then [(5,⟨[],.write⟩)] else [],[2,3])
      else some ([],[])
    permissions := fun _ _ => ⟨False,False⟩
    reference := fun _ => none
    outlivesResult := fun _ => False }
  let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.unit,[],.skip⟩
  let tag := Body.seq (.assign 6 (.variant_at (.deref (.copy 5) (.generic 0)))) .skip
  let arms := Arms.arm [0] tag (.arm [1] (if observe then tag else .skip) (.otherwise .skip))
  let table := Control.tagRequirements s f arms [(0,[]),(1,[]),(2,[]),(3,[])] [(5,[])] (fun
    | 2 => [(5,[],1)]
    | 3 => other.toList.map fun k => (5,[],k)
    | _ => []) resolved
  table.lookup 0 == some [] && table.lookup 1 == some expected

example : tagAcross none [(5,[],1)] := by decide +kernel
example : tagAcross (some 1) [(5,[],1)] := by decide +kernel
example : tagAcross (some 0) [] := by decide +kernel
example : tagAcross none [] (write := true) := by decide +kernel
example : tagAcross none [] (observe := true) := by decide +kernel
example : tagAcross none [] (resolved := [(1,[(5,[])])]) := by decide +kernel
example : tagAcross none [(5,[],1)] (resolved := [(1,[(5,[(0,0)])])]) := by decide +kernel

-- Keep both assignments to a tested field at a join. A second
-- branch on that field can eliminate one of the two predecessors.
open Rattle.Language Rust.Storage.Linear in
private def storedCases (write := false) (replace := false) : Bool := Id.run do
  let s : Borrow.Flow.Source := {
    accesses := fun _ j =>
      let changed := if write && j == 1 then [(5,⟨[.left],.write⟩)] else []
      some (changed,match j with | 0 => [1,2] | 1 | 2 => [3] | 3 => [4,5] | _ => [])
    permissions := fun _ _ => ⟨False,False⟩
    reference := fun _ => none
    outlivesResult := fun _ => False }
  let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.unit,[],.skip⟩
  let test := fun i yes no =>
    let step := Statement.cond (.copy i) (Transfers.toBlock 7 yes ⨾ .skip)
      (Transfers.toBlock 7 no ⨾ .skip)
    let tail := if replace then .assign i (.operand (.constant .bool 0)) ⨾ step ⨾ .skip else step ⨾ .skip
    Statement.assign i (.load (.field_of (.deref (.copy 5) (.generic 0)) 0 1)) ⨾ tail
  let arms := Arms.arm [0] (test 6 1 2) (.arm [3] (test 8 4 5) (.otherwise .skip))
  let cases := Control.withStoredTests s f arms
    {rows := (List.range 6).map (·,[5]),hints := {},tags := fun _ => [],homeTags := fun _ => [],
     reserved := fun _ => []}
  let known := fun j => (cases.choices j).map fun (_,saved) => saved.lookup (5,[(0,1)])
  let yes := some (Link.literal (.bool true))
  let no := some (Link.literal (.bool false))
  return (known 3).length == 2 && (known 3).contains (if write then none else yes) &&
    (known 3).contains no && (known 4).contains yes && (known 5).contains no

example : storedCases (write := false) := by decide +kernel
example : storedCases (write := true) := by decide +kernel
example : !storedCases (replace := true) := by decide +kernel

open Rattle.Language Rust.Storage.Linear in
private def booleanCover (ready : Bool) (flag := 1) (ty := Ty.bool) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.unit,[.non_null,ty],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let q := if ready then (start 0).store 0 else start 0
    let tail := Statement.cond (.copy flag)
      (Transfers.toBlock 2 1 ⨾ .skip) (Transfers.toBlock 2 2 ⨾ .skip) ⨾ .skip
    (Linear.proposeCover frame [(0,0,.scalar ty)] q 1 (.deref (.copy 0) ty) tail).any fun c =>
      c.groups == [[([],.literal (.bool false))],[([],.literal (.bool true))]]

example : booleanCover true := by decide +kernel
example : !booleanCover false := by decide +kernel
example : !booleanCover true 2 := by decide +kernel
example : !booleanCover true 1 (.int .u8) := by decide +kernel

-- A provider's exact result must be available at the point of a spill.
-- No matching entry, or a subsequent overwrite, loses the tag.
open Rattle.Language Rust.Storage.Linear Rust.References in
private def returnedVariant (provider : Option Nat) (stale := false) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.unit,[.unit,.non_null,.generic 0],.skip⟩
    let parent := Concrete.instance_of 50 (to_args [.scalar .non_null])
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let home := Place.deref (.copy 1) (.generic 0)
    let args := {RegisterTypes.empty with returns := fun entry =>
      if (some entry.id) == provider then .observed (.exactValue (.aggregate parent 0 .no_values))
      else .value}
    let q := start 0
    let call := Statement.call 2 (.function 7 []) []
    let values := (Linear.prediction frame args q 2 call [] []).1
    let installed := (q.put 2 (q.resultLinks call)).note 2 values
    let store := Body.seq (.store home (.copy 2)) .skip
    (Linear.destination frame [(1,1,parent)] installed 2 parent store args).any fun dst =>
      let after := if stale then dst.next.store 1 else dst.next
      Control.selectedHome after 1 0 && !Control.selectedHome after 1 1

example : returnedVariant (some 7) := by decide +kernel
example : !returnedVariant (some 8) := by decide +kernel
example : !returnedVariant none := by decide +kernel
example : !returnedVariant (some 7) true := by decide +kernel

-- Require agreement from every edge, including one with no promise.
open Rattle.Language Rust.Storage.Linear Rust.References in
private def returnedJoin (other : Option Nat) (write := false) :=
  let s : Borrow.Flow.Source := {
    accesses := fun _ j => match j with
      | 0 => some ([],[1,2])
      | 1 | 2 => some ([(5,⟨[],.write⟩)],[3])
      | 3 => some (if write then [(5,⟨[.left],.write⟩)] else [],[4])
      | _ => some ([],[])
    permissions := fun _ _ => ⟨False,False⟩
    reference := fun _ => none
    outlivesResult := fun _ => False }
  let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.unit,[],.skip⟩
  let invoke := fun i => Statement.call 6 (.function i []) [] ⨾
    Statement.store (.deref (.copy 5) (.generic 0)) (.copy 6) ⨾ .skip
  let arms := Arms.arm [1] (invoke 1) (.arm [2] (invoke 2) (.otherwise .skip))
  let args := {RegisterTypes.empty with returns := fun entry =>
    match (if entry.id == 1 then some 0 else other) with
    | some k => .observed (.exactValue (.aggregate (.instance_of 50 (to_args [])) k .no_values))
    | none => .value}
  let table := Control.resultTags s f args arms ((List.range 5).map (·,[])) [(5,[])]
  (table.lookup 4).any fun links => links.lookup (5,[]) == some (.variant 0)

example : returnedJoin (some 0) := by decide +kernel
example : !returnedJoin none := by decide +kernel
example : !returnedJoin (some 1) := by decide +kernel
example : !returnedJoin (some 0) true := by decide +kernel

-- A reference held in a local or a slot can name the same owner.
-- A stale alias, the wrong tag or another holder is insufficient,
-- even when the old address still has the right machine type.
open Rattle.Language Rust.Storage.Linear Rust.Borrow.Places in
private def ownerLoan (spill : Bool) (tag := 1) (off := 0) (holder := 9)
    (invalidate := 0) (suffix := 1) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.generic 0],.unit,[.non_null,.non_null,.non_null],.skip⟩
    let parent := Concrete.instance_of 50 (to_args [.scalar .non_null])
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let address : Alias := ⟨1,off,.field_of (.deref (.copy 1) (.generic 0)) 1 0⟩
    let homes := [(1,1,parent)] ++ if spill then [(2,2,.scalar .non_null)] else []
    let trail : Trail := [(1,0)]
    let args := {References.RegisterTypes.empty with
      roots := [9], owners := [(9,0,componentPath trail,field 1)]
      contents := fun i d => if (i,d) == (2,0) then some (.behind :: field 1) else none}
    let q := (start 1).spillAs 1 0 (.saved [(trail,.captured 0 9)] [([],tag)])
    let q := if spill then q.spillAs 2 2 (.saved [([],.address address)]) else q.point 2 address
    let q := q.put 3 (captureLink 0 holder)
    let q := match invalidate with
      | 1 => q.store 1
      | 2 => if spill then q.store 2 else q.put 2
      | _ => q
    let path := .behind :: field suffix
    let loan := Linear.loanName frame args homes q 3 [.behind] [(2,⟨path,.share 7⟩)]
    loan.1 == (2,path)

example : ownerLoan false := by decide +kernel
example : ownerLoan true := by decide +kernel
example : !ownerLoan false (tag := 0) := by decide +kernel
example : !ownerLoan true (off := 1) := by decide +kernel
example : !ownerLoan false (holder := 8) := by decide +kernel
example : !ownerLoan true (invalidate := 1) := by decide +kernel
example : !ownerLoan true (invalidate := 2) := by decide +kernel
example : !ownerLoan false (invalidate := 2) := by decide +kernel
example : !ownerLoan false (suffix := 0) := by decide +kernel

-- The two fields exist together only under the same observed tag.
-- Repeating a field, crossing into another variant, or replacing the
-- resident value disallows the split.
open Rattle.Language Rust.Storage.Linear in
private def variantMoves (tag secondTag j : Nat) (stale := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let shape : TypeDefinition :=
      ⟨⟨0,[]⟩,[[.non_null,.non_null],[.non_null,.non_null]],default_repr,false⟩
    let image := {image with declarations := [⟨50,"Pair",.type_definition shape⟩]}
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.unit,[.unit,.non_null,.non_null,.non_null],.skip⟩
    let parent := Concrete.instance_of 50 (to_args [])
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let home := Place.deref (.copy 1) (.generic 0)
    let first := Place.field_of home 1 0
    let second := Place.field_of home secondTag j
    let q := ((start 0).store 1).observeTag 1 2 tag
    let q := if stale then q.store 1 else q
    (Linear.splitMove frame .empty 0 terminal [(1,1,parent)] q (.assign 2 (.load first)) first
      (.seq (.assign 3 (.load second)) .skip) [(1,⟨[],.move⟩)]).any fun plan =>
      plan.1 == partMoves 1 [componentPath [(1,0)],componentPath [(1,1)]]

example : variantMoves 1 1 1 := by decide +kernel
example : !variantMoves 0 1 1 := by decide +kernel
example : !variantMoves 1 0 1 := by decide +kernel
example : !variantMoves 1 1 0 := by decide +kernel
example : !variantMoves 1 1 1 true := by decide +kernel

-- Selection of the second payload depends on both ancestors.
-- The inner observation must remain attached to its exact field.
open Rattle.Language Rust.Storage.Linear in
private def nestedRead (known : List (Trail × Nat)) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let f : Rattle.Language.Function :=
      ⟨⟨1,[.named_term 50 [0],.named_term 50 [1]]⟩,[],.unit,[.unit,.non_null,.non_null],.skip⟩
    let inner := Concrete.instance_of 50 (to_args [.scalar .non_null])
    let outer := Concrete.instance_of 50 (to_args [inner])
    let frame := Linked.frame image f [some (.scalar .non_null),some inner,some outer] (.scalar .unit)
    let p := Place.field_of (.field_of (.deref (.copy 1) (.generic 2)) 1 0) 1 0
    let keys := Symbolic.Positions.requiredTags (Linked.declarations image) f.generics p
    Symbolic.Positions.allows keys (.tags known) &&
      (Symbolic.Positions.name p).any fun (a,t,path) =>
        (Symbolic.Positions.stackRead frame p 2 a t path keys).isSome

example : nestedRead [([],1), ([(1,0)],1)] := by decide +kernel
example : !nestedRead [([],1)] := by decide +kernel
example : !nestedRead [([(1,0)],1)] := by decide +kernel
example : !nestedRead [([],1), ([(1,1)],1)] := by decide +kernel
example : !nestedRead [([],0), ([(1,0)],1)] := by decide +kernel

-- A parent move may cover the nested tag. A partial field number,
-- a sibling, and an inspection of the parent are different accesses.
open Rust.Storage.Linear in
private def innerTag (p : Rust.Borrow.Places.Path) (a : Rust.Borrow.Access) : Bool :=
  let trail := [(0,1),(1,0)]
  decide (Linear.TagPath p a (componentPath trail) 2 trail)

open Rust.Borrow.Places in
example : innerTag (field 1) .move := by decide +kernel
example : !innerTag [.left] .move := by decide +kernel
open Rust.Borrow.Places in
example : !innerTag (field 0) .move := by decide +kernel
open Rust.Borrow.Places in
example : !innerTag (field 1) .inspect := by decide +kernel

-- A tag under a protected owner keeps its metadata path through
-- renaming. Only the precise number of right steps names that tag.
open Rust.Storage.Linear Rust.Borrow.Places Rattle.Language in
private def protectedTagPath (extra : Path) (load := false) : Bool :=
  let q := ((start 3).record 1 [] (.captured 0 7)).record 2 [] (.captured 7 0)
  let p := Place.deref (.copy 2) (.generic 0)
  let stmt := Statement.assign 3 (if load then .load p else .variant_at p)
  let projected := q.protectedPath (fun _ _ => some (.behind :: field 1)) stmt
    [(1,⟨.behind :: field 1 ++ extra,.inspect⟩)]
  projected.any fun (_,_,_,events) => match events with
    | [(2,e)] => decide (Linear.TagPath e.path e.action [.behind] 2 [])
    | _ => false

example : protectedTagPath [] := by decide +kernel
example : protectedTagPath [.right,.right] := by decide +kernel
example : !protectedTagPath [.right] := by decide +kernel
example : !protectedTagPath [.right,.left] := by decide +kernel
example : !protectedTagPath [.right,.right] true := by decide +kernel

-- Preserve a literal through construction, spill and reload. Its path
-- includes the active constructor. A later write kills the old value.
open Rattle.Language Rust.Storage.Linear in
private def literalField (tag expected : Nat) (overwritten := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.unit,[.unit,.non_null,.generic 0,.int .u8],.skip⟩
    let parent := Concrete.instance_of 50 (to_args [.scalar (.int .u8)])
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let home := Place.deref (.copy 1) (.generic 0)
    let hs := [(1,1,parent)]
    let q := start 0
    let q := q.put 2 (q.productLinks 1 [.constant (.int .u8) 37])
    (Linear.destination frame hs q 2 parent (.seq (.store home (.copy 2)) .skip)).any fun dst =>
      let next := if overwritten then dst.next.store 1 else dst.next
      (Linear.reader frame .empty hs next (.field_of home tag 0)).any fun r =>
        decide ((r.after 3 []).links 3 [] = some (.number .u8 expected))

example : literalField 1 37 := by decide +kernel
example : !literalField 1 36 := by decide +kernel
example : !literalField 0 37 := by decide +kernel
example : !literalField 1 37 true := by decide +kernel

-- The zero displacement rule checks the live pointer itself. The
-- same pointer supplies no positive displacement or load permission.
open Rattle.Language Rust.Storage.Linear in
private def cursorExtent (ty : Ty) (off : Nat) (alive := true) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[ty],.unit,[],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let q := start (if alive then 1 else 0)
    (Linear.withinAllocation frame .empty [] q 1 0 off).isSome &&
      (Linear.reader frame .empty [] q (.deref (.copy 0) (.int .u8))).isNone

example : cursorExtent .non_null 0 := by decide +kernel
example : !cursorExtent .raw_pointer 0 := by decide +kernel
example : !cursorExtent .non_null 0 false := by decide +kernel
example : !cursorExtent .non_null 1 := by decide +kernel

-- The zero case cannot certify a pointer. Only a still-equal source
-- component inherits the address check performed on its copy.
open Rattle.Language Rust.Storage.Linear in
private def addressCheck (positive stale : Bool) (which : Local) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.raw_pointer],.unit,[.raw_pointer,.usize,.bool],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let q := ((start 1).put 1).record 1 [] (.same 0 [])
    let q := if stale then q.put 0 else q
    let tail := Body.seq (.assign 3 (.binary .eq .usize (.copy 2) (.constant .usize 0))) .skip
    let out := Ranges.classify frame q 2 tail (.assign 2 (.intrinsic .addr [.copy 1]))
      [.copy 1] [.scalar .raw_pointer]
    out.any fun cases =>
      cases.1.length == 2 && cases.1[positive.toNat]?.any fun r =>
        (((q.put 2).refined r).links which []).any Link.nonNull

example : addressCheck true false 0 := by decide +kernel
example : !addressCheck false false 0 := by decide +kernel
example : !addressCheck true true 0 := by decide +kernel
example : addressCheck true true 1 := by decide +kernel

-- Reaching storage facts are specific to each edge. An address may
-- outlive its register, but a prediction with no reaching store cannot.
open Rust.Storage.Linear in
private def savedAlias (reaching : Bool) (byValue := false) : Bool :=
  let addr := if byValue then Link.parameter 1 else Link.address (identityAddress 1)
  let alias := Link.address (identityAddress 2)
  let facts : Control.Facts := {
    rows := [(3,[1,4])]
    hints := {}
    tags := fun _ => []
    homeTags := fun _ => [] }
  let saved := [((2,[]),addr)]
  let entry := Control.atStorage (start 0) saved
  let state := Control.incoming [(2,2,.scalar .non_null)] entry facts 3
    ([((4,[]),alias)],if reaching then saved else [])
  (state.memory.entry 2).fields.lookup [] == some addr

example : savedAlias true := by decide +kernel
example : !savedAlias false := by decide +kernel
example : !savedAlias true true := by decide +kernel

open Rattle.Language Rust.Storage.Linear in
private def preservesLiteral (root : Nat) (projected := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[],.unit,[],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let saved : Control.Links := [((1,[(0,0)]),.number .u32 3)]
    let regs : Control.Links := [((4,[]),.address (identityAddress root))]
    let p := Place.deref (.copy 4) (.int .u32)
    let dst := if projected then Place.field_of p 0 0 else p
    let write := Statement.store dst (.copy 5)
    let after := Control.advanceLinks frame .empty [(1,1,.scalar (.int .u32))] (start 0)
      (regs,saved) (Control.originSteps write)
    after.2 == saved

example : !preservesLiteral 1 := by decide +kernel
example : !preservesLiteral 1 true := by decide +kernel
example : preservesLiteral 2 := by decide +kernel

-- An edge may reuse the invariant at the very same address. It
-- cannot assume a particular alternative on the next visit.
open Rattle.Language Rust.Storage.Linear in
private def graphStep (off : Nat) (key tag : Nat) (requested := false) : Bool :=
  let cell : Rust.References.ReadCell :=
    {ty := .scalar .non_null,tags := [([],tag)],edges := [([],7)]}
  let q := (start 2).record 0 [] (.graph 7 (some cell))
  let q := q.point 1 ⟨0,off,.deref (.copy 0) .non_null⟩
  q.suppliesLink 1 [] (.graph key (if requested then some cell else none))

example : graphStep 0 7 0 := by decide +kernel
example : graphStep 0 7 1 := by decide +kernel
example : !graphStep 0 8 0 := by decide +kernel
example : !graphStep 1 7 0 := by decide +kernel
example : !graphStep 0 7 0 true := by decide +kernel

-- Load a pointer inside a variant, then the caller may use its target
-- as another graph root. The active tag and exact trail are essential.
open Rattle.Language Rust.Storage.Linear in
private def graphPointer (tag : Nat) (edge : Trail) (opened := true) (unique := true) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.unit,[.unit,.non_null,.non_null],.skip⟩
    let ty := Concrete.instance_of 50 (to_args [.scalar .non_null])
    let frame := Linked.frame image f [some ty] (.scalar .unit)
    let cell : Rust.References.ReadCell := {ty,tags := [([],tag)],edges := [(edge,7)]}
    let choices := if unique then [cell] else [cell,{cell with tags := [([],0)],edges := []}]
    let args := {Rust.References.RegisterTypes.empty with readGraph := [(7,choices)]}
    let q := (start 2).record 1 [] (.graph 7 (if opened then some cell else none))
    let p := Place.field_of (.deref (.copy 1) (.generic 0)) 1 0
    (Linear.graphRead frame args [] q p).any fun r =>
      (r.after 2 []).links 2 [] == some (.graph 7 none)

example : graphPointer 1 [(1,0)] := by decide +kernel
example : !graphPointer 0 [(1,0)] := by decide +kernel
example : !graphPointer 1 [(1,1)] := by decide +kernel
-- Only the singleton graph permits a direct read before the split.
example : graphPointer 1 [(1,0)] false := by decide +kernel
example : !graphPointer 1 [(1,0)] false false := by decide +kernel
example : !graphPointer 0 [(1,0)] false := by decide +kernel


-- The finite possibilities for a switch and a restriction carried by
-- the original field must describe the same runtime value.
open Rattle.Language Rust.Storage.Linear in
private def copiedDomain (source : Link) (vs : Results) :=
  let q := ((start 1).record 0 [(0,1)] source).record 1 [] (.same 0 [(0,1)])
  (q.note 1 vs).switchDomain 1

example : copiedDomain (.literal (.bool false)) none = some [.bool false] := by decide +kernel
example : copiedDomain (.excludes [.bool true]) (some [.bool false,.bool true]) =
    some [.bool false] := by decide +kernel
example : copiedDomain (.excludes [.bool true]) none = none := by decide +kernel

-- Observing a computed address consumes the corresponding source
-- access. A loaded pointer or any other pending work must stay pending.
open Rust.Storage.Linear in
private def pendingObservation (computed extra : Bool) :=
  let p := identityAddress 1
  let q := (start 0).hold 1 [.left] 2 p p.place
  let q := if computed then q else {q with computed := fun _ => false}
  let q := if extra then {q with pending := (3,1,[]) :: q.pending} else q
  q.observedPlace 2 [.behind,.right]

example : pendingObservation true false = some (1,[.left,.right]) := by decide +kernel
example : pendingObservation false false = none := by decide +kernel
example : pendingObservation true true = none := by decide +kernel

-- Aliases can cross several saved fields and form cycles. A link
-- from an unrelated, dead home imposes no incoming requirement.
open Rust.Storage.Linear in
private def reached (live : List Nat) :=
  Control.referencedHomes (start 0) [((8,[]),.address (identityAddress 4))]
    [((2,[]),.address (identityAddress 4)),((3,[]),.address (identityAddress 2)),
     ((4,[(1,0)]),.address (identityAddress 3)),((5,[]),.address (identityAddress 6))] live.contains

example : (reached []).contains 2 && !(reached []).contains 6 := by decide +kernel
example : (reached [5]).contains 6 := by decide +kernel


-- Publishing an enum that contains a pointer requires a separate
-- target view for each possible selection of the pointed-to enum.
open Rattle.Language Rust.Storage.Linear in
private def protectedChild (tag : Nat) (path : Trail) (cap := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.unit,[],.skip⟩
    let ty := Concrete.instance_of 50 (to_args [.scalar .non_null])
    let frame := Linked.frame image f [some ty] (.scalar .unit)
    let args := {Rust.References.RegisterTypes.empty with
      returns := fun _ => .alternatives [⟨0,ty,none,[([],tag)],[]⟩] cap [] true}
    (ResultViews.build frame [(3,path,.generic 0,false)] args).any fun a => Id.run do
      let .graph graph key [] := a.returns ⟨3,[]⟩ | return false
      let some [left,right] := graph.lookup key | return false
      let some i := left.edges.lookup path | return false
      let some j := right.edges.lookup path | return false
      return i != j && graph == a.readGraph &&
        (graph.lookup i).any (fun cs => cs.map (·.tags) == [[([],0)]]) &&
        (graph.lookup j).any (fun cs => cs.map (·.tags) == [[([],1)]])

example : protectedChild 1 [(1,0)] := by decide +kernel
example : !protectedChild 0 [(1,0)] := by decide +kernel
example : !protectedChild 1 [(1,1)] := by decide +kernel
example : !protectedChild 1 [(1,0)] true := by decide +kernel

-- A read-only cycle preserves its complete target type on every
-- traversal. The declaration for an ordinary child is finite.
open Rattle.Language Rust.Storage.Linear Rust.References in
private def followAgain (ty : Ty) (recursive := true) (writable := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[.non_null],.unit,[.raw_pointer],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let base := {RegisterTypes.empty with
      returns := fun _ => ResultRule.readable (.scalar .raw_pointer) writable}
    (ResultViews.build frame [(3,[],ty,recursive)] base).any fun a => Id.run do
      let .graph graph key [] := a.returns ⟨3,[]⟩ | return false
      let q := (start 1).record 0 [] (.returned 3 0)
      let some _ := Linear.graphRead frame a [] q (.deref (.copy 0) .raw_pointer) | return false
      let some [cell] := graph.lookup key | return false
      let some next := cell.edges.lookup [] | return false
      let q := (q.put 1).record 1 [] (.graph next none)
      let p := Place.deref (.copy 1) .raw_pointer
      return (Linear.graphRead frame a [] q p).isSome && (Linear.writer frame a [] q p).isNone

example : followAgain .raw_pointer := by decide +kernel
example : !followAgain .non_null := by decide +kernel
example : !followAgain .raw_pointer false := by decide +kernel
example : !followAgain .raw_pointer true true := by decide +kernel

-- A writable field can be read through its checked alias. A store
-- requires the same target permission, including after a register copy.
open Rattle.Language Rust.Storage.Linear Rust.References in
private def returnedSlot (read : Bool) (off := 0) (source : ResultRule := .readable (.scalar .bool))
    (stale := false) (key := 3) (writable := true) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[],.unit,[.unit,.non_null,.non_null,.non_null],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let base := {RegisterTypes.empty with returns := fun entry =>
      if entry.id == 3 then ResultRule.readable (.scalar .non_null) writable else source}
    (ResultViews.build frame [(3,[],.bool,false)] base).any fun a => Id.run do
      let .slots _ _ [] := a.returns ⟨3,[]⟩ | return false
      let p := Place.deref (.copy 2) .non_null
      let q := ((start 4).record 1 [] (.returned key 1)).point 2 ⟨1,off,p⟩
      let q := q.record 3 [] (.projected 4 [])
      let q := if stale then q.put 3 else q
      if read then return (Linear.referenceLoad frame a [] q p).isSome
      let edge := onLeave fun _ _ xs => xs = []
      return (Linear.replacePointer frame a 0 edge [] q p 3
        [(3,⟨[],.copy⟩),(2,⟨[.behind],.write⟩)] .skip
        (fun _ xs b => match b with
          | .skip => if h : xs = [] then some ⟨.finish h⟩ else none
          | _ => none)).isSome

example : returnedSlot true := by decide +kernel
example : returnedSlot false := by decide +kernel
example : !returnedSlot true 1 := by decide +kernel
example : !returnedSlot false 1 := by decide +kernel
example : !returnedSlot false 0 .value := by decide +kernel
example : !returnedSlot false 0 (.readable (.scalar .non_null)) := by decide +kernel
example : !returnedSlot false 0 (.readable (.scalar .bool) true) := by decide +kernel
example : !returnedSlot false (stale := true) := by decide +kernel
example : !returnedSlot true (key := 5) := by decide +kernel
example : !returnedSlot false (writable := false) := by decide +kernel

-- A common member is named by its field in the access projection.
-- The value projection can store the member directly at the same home.
open Rattle.Language Rust.Storage.Linear Rust.Borrow.Places in
private def member (path : Path) (selected := true) (owner := 2) (filled := true) : Bool :=
  let q := if filled then (start 3).spill 2 owner else start 3
  let args := {Rust.References.RegisterTypes.empty with memberHomes := if selected then [2] else []}
  let ptr := Place.deref (.copy 2) .non_null
  let load := q.viaOwner args (.assign 3 (.load ptr)) [(2,⟨path,.move⟩)] [2]
  let loan := q.viaOwner args (.assign 3 (.address_of ptr)) [(2,⟨path,.lend 9⟩),(3,⟨[],.write⟩)] [2]
  load == some [(2,⟨[],.move⟩)] && loan == some [(2,⟨[],.lend 9⟩),(3,⟨[],.write⟩)]

example : member [.left,.left] := by decide +kernel
example : !member [.left,.right,.left] := by decide +kernel
example : !member [.left,.left,.behind] := by decide +kernel
example : !member [.left,.left] false := by decide +kernel
example : !member [.left,.left] (owner := 1) := by decide +kernel
example : !member [.left,.left] (filled := false) := by decide +kernel

-- Cleanup can walk a window of an array. The physical displacement
-- is measured from the original home even after a second shift.
open Rattle.Language Rust.Storage.Linear Rust.Borrow.Places in
private def indexedWindow (off count k : Nat) (filled := true) (wrong := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let d := Linked.declarations image
    let q := if filled then (start 4).spill 2 0 else start 4
    let q := q.point 1 ⟨2,4,.deref (.copy 2) .non_null⟩
    let q := q.prepare 3 [] (q.shiftLinks 1 off)
    let elem : Concrete := .scalar (.int .u32)
    let actual : Concrete := if wrong then .scalar (.int .i32) else elem
    let name := q.windowElement d [(2,2,.array_of actual 5)] 3 [.behind] 0 elem count k
    name == some (0,.left :: field 3)

example : indexedWindow 4 3 1 := by decide +kernel
example : !indexedWindow 5 3 1 := by decide +kernel
example : !indexedWindow 4 4 1 := by decide +kernel
example : !indexedWindow 4 1 1 := by decide +kernel
example : !indexedWindow 4 3 1 false := by decide +kernel
example : !indexedWindow 4 3 1 (wrong := true) := by decide +kernel

-- The holder outlives the scratch address. A second index read has
-- to reselect the original element through the same live base.
open Rattle.Language Rust.Storage.Linear Rust.Borrow.Places in
private def indexedReload (idx : Nat) (stale := false) (computed := true) : Bool :=
  let ref : Alias := ⟨2,0,.deref (.copy 2) .non_null⟩
  let q := ((start 6).spill 2 0).point 1 ref
  let q := q.record 4 [] (.number .u64 idx)
  let pre : Path := .behind :: .left :: field 1
  let q := q.hold 1 pre 5 {ref with offset := 8} (.element_of ref.place (.copy 4))
  let q := if computed then q else {q with computed := fun _ => false}
  let args := {References.RegisterTypes.empty with
    roots := [7], owners := [(7,0,field 1,field 0)]}
  let link := q.relocated args 2 5 (.behind :: field 0) (.captured 0 7)
  let q := if stale then q.put 1 else q.put 5
  match link with
  | .captured _ _ site =>
    q.componentPrefix args [2] (some 4) 1 0 7 site == some (pre ++ field 0 ++ field 0)
  | _ => false

example : indexedReload 1 := by decide +kernel
example : !indexedReload 0 := by decide +kernel
example : !indexedReload 1 true := by decide +kernel
example : !indexedReload 1 (computed := false) := by decide +kernel

-- A stored variant and a later observation must refer to the same
-- initialized component to discharge a branch by contradiction.
open Rattle.Language Rust.Storage.Linear in
private def contradictoryEntry (tag : Nat) (field := 2) (filled := true)
    (present := true) (replace := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[],.unit,[.unit,.non_null],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let saved := SlotOrigin.saved [([(0,2)],.variant 0)] [([(0,field)],tag)]
    let q := (start 2).spillAs 1 1 saved
    let q := if replace then q.spill 1 1 else q
    let q := if filled then q else {q with filled := fun _ => false}
    let choice := Concrete.instance_of 50 (to_args [.scalar .unit])
    let hs := if present then [(1,1,Concrete.array_of choice 4)] else []
    (Control.inconsistentEntry frame (imports := .empty) 0 .closed hs q []
      (.seq .unreachable .skip)).isSome

example : contradictoryEntry 1 := by decide +kernel
example : !contradictoryEntry 0 := by decide +kernel
example : !contradictoryEntry 1 3 := by decide +kernel
example : !contradictoryEntry 1 (filled := false) := by decide +kernel
example : !contradictoryEntry 1 (present := false) := by decide +kernel
example : !contradictoryEntry 1 (replace := true) := by decide +kernel

-- The precondition of a guarded result names an argument, a
-- component inside that argument and its tag at the time of the call.
open Rattle.Language Rust.Storage.Linear in
private def argumentCases (tag : Nat) (index := 1) (field := 0) (stale := false) : Bool :=
  let q := ((start 4).record 2 [(0,0)] (.variant 1)).record 2 [(0,1)] (.variant 0)
  let q := if stale then q.put 2 else q
  q.checkTags [.copy 1,.copy 2] [(index,[(0,field)],tag),(1,[(0,1)],0)]

example : argumentCases 1 := by decide +kernel
example : !argumentCases 0 := by decide +kernel
example : !argumentCases 1 0 := by decide +kernel
example : !argumentCases 1 (field := 1) := by decide +kernel
example : !argumentCases 1 (stale := true) := by decide +kernel

-- A protected return value can be reloaded through an owning
-- component. The slot name expires independently of the contract.
open Rattle.Language Rust.Storage.Linear Rust.Borrow.Places in
private def guardedReload (home := 1) (fieldIndex := 0) (stale := false) : Bool :=
  let args := {References.RegisterTypes.empty with
    contents := fun i off => if i == 1 && off == 0 then some (field 0 ++ field 1) else none}
  let q := (start 3).spill home home
  let cell : References.CellView := ⟨0,.scalar .bool,none,[],[]⟩
  let q := q.put 2 (q.fromSlot args home 0 home (field fieldIndex) (protectedLink cell false))
  let q := if stale then q.spill home home else q
  q.storedName 2 [] == some (1,field 0 ++ field 1)

example : guardedReload 1 := by decide +kernel
example : !guardedReload 0 := by decide +kernel
example : !guardedReload (fieldIndex := 1) := by decide +kernel
example : !guardedReload (stale := true) := by decide +kernel

-- A reset may reuse initialized storage, but supplies no decoded T.
-- A load after another store tests that the slot can be initialized again.
open Rattle.Language Rust.Storage Rust.Storage.Linear Rust.References in
private def resetHome (ready : Bool) (same := true) (target := 1) (read := false)
    (refill := false) (pending := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let t := Concrete.scalar .bool
    let bytes := Concrete.maybe_uninit_of (if same then t else .scalar (.int .u8))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[],.unit,[.non_null,.raw_pointer,.bool],.skip⟩
    let frame := Linked.frame image f [some bytes] (.scalar .unit)
    let p := Place.deref (.copy 0) .bool
    let done := Body.seq (.return (.constant .unit 0)) .skip
    let tail := if read then Body.seq (.assign 2 (.load p)) done else done
    let tail := if refill then Body.seq (.store p (.constant .bool 1)) tail else tail
    let b := Body.seq (.assign 1 (.address_of p))
      (.seq (.store (.deref (.copy target) (.generic 0)) (.constant (.generic 0) 0)) tail)
    let q := {start 0 with
      filled := fun i => i == 0 && ready
      pending := if pending then [(2,0,[])] else []}
    let raw : Linear.Trace := (if refill then [(0,⟨[],.write⟩)] else []) ++
      if read then [(0,⟨[],.copy⟩),(2,⟨[],.write⟩)] else []
    (Linear.segment frame (DirectCalls.none .empty) 0 .closed 12 [(0,0,t)] q raw b).isSome

example : resetHome false := by decide +kernel
example : resetHome true := by decide +kernel
example : !resetHome true false := by decide +kernel
example : !resetHome true (target := 0) := by decide +kernel
example : !resetHome true (read := true) := by decide +kernel
example : resetHome true (read := true) (refill := true) := by decide +kernel
example : !resetHome true (pending := true) := by decide +kernel

open Rust.Borrow.Places in
private def canInitialize (exclusive : Bool) (ty := 2) (extra : Path := []) :=
  let m := returning #[.bool,.maybeUninit 0,.ref .Mut 1,.ref .Not 1]
  let path := .behind :: (field 1 ++ field 0 ++ extra)
  pathTypeAt m .whole exclusive path.length ty path

example : canInitialize true = some 0 := by decide +kernel
example : canInitialize false = none := by decide +kernel
example : canInitialize true 3 = none := by decide +kernel
example : canInitialize true 2 [.behind] = none := by decide +kernel
example : canInitialize true 2 [.left] = none := by decide +kernel

-- Inferring the input permission must reduce in the kernel, even
-- for a nested payload whose Boolean equality is opaque.
open Rattle.Language in
private def savedPermission (write : Bool) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let t := Concrete.array_of (.scalar .bool) 3
    let bytes := Concrete.maybe_uninit_of t
    let src := Place.deref (.copy 0) (.generic 0)
    let dst := Place.deref (.copy 1) (.generic 1)
    let tail := if write then Body.seq (.store dst (.copy 2)) .skip else .skip
    let b := Body.seq (.assign 1 (.address_of src)) tail
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[],.unit,[.raw_pointer,.raw_pointer,.generic 1],b⟩
    let frame := Linked.frame image f [some bytes,some t] (.scalar .unit)
    decide ((Footprints.targetsFrom frame b [(0,9,8)]).lookup (9,8) = some (write,bytes))

example : savedPermission true := by decide +kernel
example : savedPermission false := by decide +kernel

-- The same saved header can be supplied by a suspended input or by a
-- provider called on the current path. Only the current slot's own
-- contract permits initialization. An old name is insufficient.
open Rattle.Language Rust.Storage.Linear Rust.Borrow.Places Rust.References in
private def savedInitialization (installed : Bool) (exclusive := true) (active := true)
    (stale := false) (wrong := false) (provider := true) (read := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[],.unit,[.non_null,.non_null,.raw_pointer],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let t := Concrete.scalar .bool
    let suffix := field 1 ++ field 0
    let path := .behind :: field 2
    let args := {RegisterTypes.empty with
      variants := [⟨9,0,.u8,[0,1],[⟨8,.scalar .non_null,0,10,[1]⟩]⟩]
      cap := fun k => k == 9
      nested := fun r d => if r == 10 && d == 8 then some (exclusive,.maybe_uninit_of t) else none
      returns := fun fn => if provider && fn.id == 11 then .storage t (field 1 ++ suffix) [] false else .value
      contents := fun i off => if i == 0 && off == 0 then some (path ++ field 1) else none}
    let v : Link := if installed then .projected 11 [] else .captured 10 8
    let q := ((start 0).put 0 (captureLink 0 9)).setPayload 10 0 [([],v)]
    let q := {q.put 1 (fun _ => some v) with pending := [(1,0,path)]}
    let q := q.put 2 (q.inspectedLinks 1 (q.ownerInspection args 1))
    let q := if stale then q.setPayload 10 0 [] else q
    let q := {q with filled := fun _ => active}
    let p := Place.deref (.copy 2) (if wrong then .unit else .bool)
    if read then (Linear.reader frame args [] q p).isSome
    else (Linear.writer frame args [] q p).any fun w =>
      w.name == 0 && w.path == path ++ field 1 ++ suffix

example : savedInitialization false := by decide +kernel
example : savedInitialization true := by decide +kernel
example : !savedInitialization false (exclusive := false) := by decide +kernel
example : !savedInitialization true (provider := false) := by decide +kernel
example : !savedInitialization false (active := false) := by decide +kernel
example : !savedInitialization true (stale := true) := by decide +kernel
example : !savedInitialization false (wrong := true) := by decide +kernel
example : !savedInitialization true (wrong := true) := by decide +kernel
example : !savedInitialization false (read := true) := by decide +kernel
example : !savedInitialization true (read := true) := by decide +kernel

-- Only the two exact projections of the same protected value
-- recover its length and the address of a guaranteed element.
open Rattle.Language Rust.Storage.Linear Rust.References in
private def headerParts (minimum : Nat) (offset := 0) (holder := 10)
    (cap := true) (len := 1) (fresh := true) : Bool × Bool := Id.run do
  let some image := (Rust.translate #[returning #[.unit]]).toOption | return (false,false)
  let image := {image with declarations := [⟨51,"Pair",.type_definition (tupleDef 2)⟩]}
  let D := Linked.declarations image
  let size := Concrete.scalar (.int .u64)
  let data := Concrete.scalar .raw_pointer
  let t := Concrete.instance_of 51 (to_args [data,size])
  let r : RegionView := {data := [(0,0)],length := [(0,len)],element := .scalar .bool,
                         elementAccess := some true}
  let args := {RegisterTypes.empty with
    roots := if fresh then [8] else [8,10]
    regions := [(10,r)]
    nested := fun a d => if a == holder && d == 0 then some (cap,.scalar .bool) else none}
  let h : HeaderView := ⟨10,[(0,1)],.atLeast minimum⟩
  return ((Linear.headerField D args h t data offset).isSome,
          (Linear.headerField D args h t size 8).isSome)

example : headerParts 1 = (true,true) := by decide +kernel
example : headerParts 0 = (false,true) := by decide +kernel
example : headerParts 1 (offset := 8) = (false,true) := by decide +kernel
example : headerParts 1 (holder := 11) = (false,true) := by decide +kernel
example : headerParts 1 (cap := false) = (false,true) := by decide +kernel
example : headerParts 1 (len := 0) = (false,true) := by decide +kernel
example : headerParts 1 (fresh := false) = (false,true) := by decide +kernel

-- A raw stack field can be read as a non-null register only while
-- its saved fact and publication agree. The eventual store must
-- name the same holder and byte offset as the current slot.
open Rattle.Language Rust.Storage.Linear Rust.Borrow.Places Rust.References in
private def savedAddress (id := 10) (off := 0) (cap := true) (stale := false)
    (raw := false) : Bool × Bool := Id.run do
  let some image := (Rust.translate #[returning #[.unit]]).toOption | return (false,false)
  let f : Rattle.Language.Function :=
    ⟨⟨0,[]⟩,[],.unit,[.unit,.non_null,.non_null],.skip⟩
  let frame := Linked.frame image f [] (.scalar .unit)
  let args := {RegisterTypes.empty with
    nested := fun a d => if a == 10 && d == 0 then some (cap,.scalar .bool) else none}
  let hs := [(1,1,Concrete.scalar .raw_pointer)]
  let place := Place.deref (.copy 1) .raw_pointer
  let link : Link := if raw then .number .u64 0 else .captured id off
  let q := (start 0).spillAs 1 1 (.saved [([],link)])
  let q := if stale then q.store 1 else q
  let some slot := Linear.fromMemory frame args hs q place (some (.scalar .non_null))
    | return (false,false)
  let next := slot.after 2 [(2,1,[])]
  let write := Place.deref (.copy 2) .bool
  return (next.savedPointer 2 1,(Linear.writer frame args hs next write).isSome)

example : savedAddress = (true,true) := by decide +kernel
example : savedAddress (cap := false) = (true,false) := by decide +kernel
example : savedAddress (id := 9) = (false,false) := by decide +kernel
example : savedAddress (off := 8) = (false,false) := by decide +kernel
example : savedAddress (stale := true) = (false,false) := by decide +kernel
example : savedAddress (raw := true) = (false,false) := by decide +kernel

-- One-past address arithmetic needs a proved extent on this exact
-- publication. The writable cell and nonzero base alone do not suffice.
open Rattle.Language Rust.Storage.Linear Rust.References in
private def allocatedOffset (bytes := 24) (extent := true) (entry := 11)
    (component : Trail := []) : Bool := Id.run do
  let some image := (Rust.translate #[returning #[.unit]]).toOption | return false
  let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[],.unit,[.raw_pointer],.skip⟩
  let frame := Linked.frame image f [] (.scalar .unit)
  let allocation : ResultRule := .storage (.array_of (.scalar (.int .u8)) 24) [] [] true extent
  let args := {RegisterTypes.empty with
    returns := fun id => if id = ⟨11,[]⟩ then allocation else .value}
  let q := (start 1).record 0 [] (.projected entry component)
  return (Linear.withinAllocation frame args [] q 10 0 bytes).isSome

example : allocatedOffset = true := by decide +kernel
example : allocatedOffset 25 = false := by decide +kernel
example : allocatedOffset (extent := false) = false := by decide +kernel
example : allocatedOffset (entry := 12) = false := by decide +kernel
example : allocatedOffset (component := [(0,0)]) = false := by decide +kernel

-- Only a unique result with this variant and this field can rule out
-- the overflow branch after projecting the Boolean.
open Rattle.Language Rust.Storage.Linear in
private def projectsFlag (k := 0) (field := 1) (ambiguous := false) : Bool :=
  let v := fun flag => Value.aggregate (.instance_of 50 (to_args [])) 0
    (to_values [.int .i32 (.pos 1),.bool flag])
  let values := if ambiguous then [v false,v true] else [v false]
  let q := (start 1).note 0 (some values)
  q.links 0 [(k,field)] matches some (.literal (.bool false))

example : projectsFlag = true := by decide +kernel
example : projectsFlag 1 = false := by decide +kernel
example : projectsFlag (field := 2) = false := by decide +kernel
example : projectsFlag (ambiguous := true) = false := by decide +kernel

-- The computation may take its read ahead of an independent copy.
-- Moving an operand, crossing a loan or overwriting a source is invalid.
open Rattle.Language Rust.Storage.Linear Rust.References in
private def copyOrder (first : Rust.Borrow.Access := .copy) (dst := 3) : Bool := Id.run do
  let some image := (Rust.translate #[returning #[.unit]]).toOption | return false
  let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[],.unit,[.usize,.usize,.usize,.usize],.skip⟩
  let frame := Linked.frame image f [] (.scalar .unit)
  let stmt := Statement.assign dst (.binary (.mul .wrapping) .usize (.copy 1) (.copy 2))
  return (Linear.rebuild frame RegisterTypes.empty [] (start 3) stmt .skip
    [(0,⟨[],first⟩),(1,⟨[],.copy⟩),(2,⟨[],.copy⟩)]).isSome

example : copyOrder = true := by decide +kernel
example : copyOrder .move = false := by decide +kernel
example : copyOrder (.lend 7) = false := by decide +kernel
example : copyOrder (dst := 0) = false := by decide +kernel

-- Two arbitrary machine words are compared, then reloaded after the
-- branch. Only the order established on this edge justifies subtraction.
open Rattle.Language Rust.Storage.Linear Rust.References in
private def checkedDifference (op : BinaryOp := .lt) (branch := false)
    (rewriteSlot := false) (rewriteRegister := false) (reverse := false) : Bool := Id.run do
  let some image := (Rust.translate #[returning #[.unit]]).toOption | return false
  let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[],.unit,
    [.unit,.non_null,.non_null,.usize,.usize,.bool,.usize,.usize,.usize],.skip⟩
  let frame := Linked.frame image f [] (.scalar .unit)
  let word := Concrete.scalar (.int (Ranges.word (Linked.declarations image)))
  let hs := [(1,1,word),(2,2,word)]
  let q := ((start 0).spill 1 1).spill 2 2
  let p := Place.deref (.copy 1) .usize
  let r := Place.deref (.copy 2) .usize
  let cmp := Statement.assign 5 (.binary op .usize (.copy 3) (.copy 4))
  let tail := cmp ⨾ .skip
  let some a := Linear.remember frame .empty hs q 3 [] (.assign 4 (.load r) ⨾ tail) p | return false
  let some b := Linear.remember frame .empty hs a.next 4 [] tail r | return false
  let some ⟨groups,_⟩ := Ranges.classify frame b.next 5 .skip cmp [.copy 3,.copy 4] [word,word]
    | return false
  let some seen := groups[if branch then 0 else 1]? | return false
  let q := (b.next.put 5).refined seen
  let q := if rewriteSlot then q.store 2 else q
  let q := if rewriteRegister then q.put 3 else q
  let some c := Linear.remember frame .empty hs q 6 [] .skip p | return false
  let some d := Linear.remember frame .empty hs c.next 7 [] .skip r | return false
  let (x,y) := if reverse then (7,6) else (6,7)
  return (Ranges.difference frame d.next 8 x (.copy y)).isSome

example : checkedDifference = true := by decide +kernel
example : checkedDifference (branch := true) = false := by decide +kernel
example : checkedDifference (rewriteSlot := true) = false := by decide +kernel
example : checkedDifference (rewriteRegister := true) = false := by decide +kernel
example : checkedDifference .le true (reverse := true) = true := by decide +kernel
example : checkedDifference .ge true = true := by decide +kernel
example : checkedDifference .gt false (reverse := true) = true := by decide +kernel

-- Replacing an uninitialized slot from a moved result must keep the
-- provider and path together. Sibling components cannot use the fact.
open Rattle.Language Rust.Storage.Linear Rust.References in
private def storedSize (path : Trail) (overwrite := false) : Bool := Id.run do
  let some image := (Rust.translate #[returning #[.unit]]).toOption | return false
  let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[],.unit,[.unit,.non_null,.usize,.usize],.skip⟩
  let frame := Linked.frame image f [] (.scalar .unit)
  let k := Ranges.word (Linked.declarations image)
  let word := Concrete.scalar (.int k)
  let args := {RegisterTypes.empty with returns := fun callee =>
    if callee.id == 7 then (ResultRule.observed (.exactValue (.int k (.pos 3))) path) else .value}
  let hs := [(1,1,word)]
  let p := Place.deref (.copy 1) .usize
  let q := (start 0).put 2 (fun _ => some (.projected 7 [(1,0),(0,1)]))
  let some slot := Linear.writer frame args hs q p (.copy 2) | return false
  let next := if overwrite then slot.next.store 1 else slot.next
  let some rd := Linear.reader frame args hs next p (some word) | return false
  let ⟨seen,_⟩ := Linear.observedInputs frame args (rd.after 3 []) [.copy 3]
  return decide (seen.links 3 [] = some (.number k 3))

example : storedSize [(1,0),(0,1)] = true := by decide +kernel
example : storedSize [(1,0),(0,0)] = false := by decide +kernel
example : storedSize [(1,0),(0,1)] true = false := by decide +kernel

-- After the comparison, a difference cannot exceed the tested end
-- position. The argument could still be exactly at the upper bound.
open Rattle.Language Rust.Storage.Linear Rust.References in
private def boundedDifference (index : Nat) (replaceEnd := false) : Bool := Id.run do
  let some image := (Rust.translate #[returning #[.unit]]).toOption | return false
  let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[],.unit,
    [.unit,.usize,.usize,.usize,.usize,.bool,.usize,.bool],.skip⟩
  let frame := Linked.frame image f [] (.scalar .unit)
  let k := Ranges.word (Linked.declarations image)
  let ty := Concrete.scalar (.int k)
  let q := ((start 5).record 1 [] (.same 1 [])).record 2 [] (.distance 1 [] k (.atLeast 0))
  let q := {(q.record 3 [] (.same 1 [])).record 4 [] (.same 2 []) with remembered := (· == 1)}
  let some ⟨fact,_⟩ := Ranges.difference frame q 6 3 (.copy 4) | return false
  let q := (q.put 6).refined [fact]
  let cmp := Statement.assign 5 (.binary .le .usize (.copy 3) (.constant .usize 3))
  let some ⟨[_,yes],_⟩ := Ranges.classify frame q 5 .skip cmp [.copy 3,.constant .usize 3] [ty,ty]
    | return false
  let q := (q.put 5).refined yes
  let q := if replaceEnd then q.put 1 else q
  let access := Statement.assign 7 (.binary .lt .usize (.constant .usize index) (.copy 6))
  let some ⟨[[.values 7 [.bool false]]],_⟩ :=
    Ranges.classify frame q 7 .skip access [.constant .usize index,.copy 6] [ty,ty] | return false
  return true

example : boundedDifference 4 = true := by decide +kernel
example : boundedDifference 2 = false := by decide +kernel
example : boundedDifference 4 true = false := by decide +kernel

end Tests.SavedVariants
