-- Local: A single owner move can account for checks of disjoint component tags.
import Rust.Proofs.Coverage.RegionInputs
import Rust.Proofs.Coverage.Callers

namespace Tests.MovedChoices
open Rust Rust.Coverage Rust.Translation Rust.Translation.Import
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places

private def returning (ts : Array Rust.MIR.Ty) : Rust.MIR.Function :=
  ⟨"returning",0,ts,⟨.Runtime .Optimized,0,none,#[0],
    #[⟨#[],⟨⟨⟨0⟩,0⟩,.Return⟩,false⟩]⟩,#[]⟩

open Rattle.Language Rust.Transfers in
private def checkMove (terms : List Term) (tmp scratch : Rattle.Language.Ty)
    (test : Body) (path : Path) (action : Access) : Bool × Bool := Id.run do
  let some image := (Rust.translate #[returning #[.unit]]).toOption | return (false,false)
  let image := {image with declarations :=
    [⟨50,"Choice",.type_definition optionDef⟩,⟨51,"Pair",.type_definition (tupleDef 2)⟩]}
  let home := Place.deref (.copy 4) (.generic 2)
  let arms := Arms.arm [0] test (.otherwise (.seq (.return (.constant .unit 0)) .skip))
  let f : Rattle.Language.Function :=
    ⟨⟨1,terms⟩,[.generic 2],.unit,[tmp,scratch,.int .u32,.non_null],
      .seq (.with_storage 4 (.generic 2)
        (.seq (.store home (.copy 0)) (.seq (toBlock 3 0) (.seq (.loop (dispatch 3 arms)) .skip)))) .skip⟩
  let s : Source := {
    outlivesResult := fun _ => False
    permissions := permissions fun _ _ => (true,true)
    reference := fun _ => none
    accesses := fun _ j => match j with
      | 0 => some ([(0,⟨path,action⟩)],[1])
      | 1 => some ([],[])
      | _ => none}
  let concrete := Linked.checkFrameAt image f [.scalar .bool] fun frame =>
    Control.check frame s f (DirectCalls.none .empty) 2
  let symbolic := Symbolic.witness image f && Symbolic.checkCalls image s f (fun _ => none) 2
  return (concrete,symbolic)

-- The move names the owner. The drop code inspects each component
-- and finishes with implicit cleanup in either field order.
open Rattle.Language Rust.Transfers in
private def movedChoices (first second : Nat) (pre : Path := []) (action := Access.move) :
    Bool × Bool :=
  let home := Place.deref (.copy 4) (.generic 2)
  let tag := fun j => Statement.assign 1 (.variant_at (.field_of home 0 j))
  let test := Body.seq (tag first) (.seq (tag second) (.seq (toBlock 3 1) .skip))
  checkMove [.named_term 50 [0],.named_term 51 [1,1]] (.int .u32) .unit test pre action

example : movedChoices 0 1 = (true,true) := by decide +kernel
example : movedChoices 1 0 = (true,true) := by decide +kernel
-- A tag observation leaves the parent move pending. Repeating that
-- observation is safe even when no other field is examined.
example : movedChoices 0 0 = (true,true) := by decide +kernel
example : movedChoices 0 1 (field 0) = (false,false) := by decide +kernel
example : movedChoices 0 1 [.behind] = (false,false) := by decide +kernel
example : movedChoices 0 1 [] .inspect = (false,false) := by decide +kernel
example : movedChoices 0 2 = (false,false) := by decide +kernel

-- Splitting the transfer into actual moves still requires disjoint
-- components, even if the two field types have the same layout.
open Rattle.Language in
private def splitFields (i j : Nat) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations :=
      [⟨51,"Pair",.type_definition (tupleDef 2)⟩]}
    let parent := Concrete.instance_of 51 (to_args [.scalar .bool,.scalar .bool])
    (Linear.moveParts (Linked.declarations image) parent [] [field i,field j]).isSome

example : splitFields 0 1 := by decide +kernel
example : !splitFields 0 0 := by decide +kernel
example : !splitFields 1 1 := by decide +kernel

-- A destructor can consume a nested field without first reading a
-- discriminant. Every parent here is a regular product, and the final
-- field type is a parameter whose layout may vary by instance.
open Rust.Transfers in
private def movedProduct (path : Path) : Bool × Bool :=
  checkMove [.named_term 51 [0,0],.named_term 51 [0,1]] (.generic 1) (.generic 0)
    (.seq (toBlock 3 1) .skip) path .move

example : movedProduct (field 0) = (true,true) := by decide +kernel
example : movedProduct (field 1 ++ field 0) = (true,true) := by decide +kernel
example : movedProduct (field 1 ++ field 1) = (true,true) := by decide +kernel
example : movedProduct (field 1 ++ field 2) = (false,false) := by decide +kernel
example : movedProduct (field 0 ++ field 0) = (false,false) := by decide +kernel
example : movedProduct (field 1 ++ [.behind]) = (false,false) := by decide +kernel

-- One destructive transfer controls the cleanup of the entire product.
-- Both the scalar and the discriminant must be inside that product.
open Rattle.Language Rust.Transfers in
private def cleanupDecision (owner := 0) (branch := 0) (tag := 0) (exclusive := true)
    (action := Access.destroy) (labels : List Nat := [0,1]) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations :=
      [⟨50,"Choice",.type_definition optionDef⟩,⟨51,"Pair",.type_definition (tupleDef 2)⟩]}
    let fieldAt := fun j => Place.field_of (.deref (.copy 0) (.generic 3)) 0 j
    let jump := Body.seq (toBlock 3 1) .skip
    let fallback := Body.seq .unreachable .skip
    let check := Body.seq (.assign 2 (.variant_at (.field_of (fieldAt tag) 0 1)))
      (.seq (.switch (.copy 2) (.arm labels jump (.otherwise fallback))) .skip)
    let test := Body.seq (.assign 1 (.load (.field_of (fieldAt branch) 0 0)))
      (.seq (.switch (.copy 1) (.otherwise check)) .skip)
    let arms := Arms.arm [0] test (.otherwise (.seq (.return (.constant .unit 0)) .skip))
    let f : Rattle.Language.Function :=
      ⟨⟨0,[.type_term (.int .u32),.named_term 50 [0],.named_term 51 [0,1],.named_term 51 [2,2]]⟩,
        [.non_null],.unit,[.int .u32,.int .u32,.int .u32],
        .seq (toBlock 3 0) (.seq (.loop (dispatch 3 arms)) .skip)⟩
    let s : Source := {
      outlivesResult := fun _ => False
      permissions := permissions fun _ _ => (true,true)
      reference := fun i => if i == 0 then some exclusive else none
      accesses := fun _ j => match j with
        | 0 => some ([(0,⟨.behind :: field owner,action⟩)],[1])
        | 1 => some ([],[])
        | _ => none}
    Linked.checkFrameAt image f [] fun frame =>
      let cells := ([Place.field_of (fieldAt branch) 0 0, .field_of (fieldAt tag) 0 1]).filterMap fun p => do
        let part ← Footprints.select frame p
        return (part.offset,part.ty)
      let args := References.RegisterTypes.one 0 exclusive cells
      Control.check frame s f (DirectCalls.none args) 2

example : cleanupDecision := by decide +kernel
example : cleanupDecision 1 1 1 := by decide +kernel
example : !cleanupDecision (branch := 1) := by decide +kernel
example : !cleanupDecision (tag := 1) := by decide +kernel
example : !cleanupDecision (exclusive := false) := by decide +kernel
example : !cleanupDecision (action := .copy) := by decide +kernel
example : !cleanupDecision (labels := [0]) := by decide +kernel

end Tests.MovedChoices
