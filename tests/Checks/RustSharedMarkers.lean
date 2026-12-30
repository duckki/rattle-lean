-- Local: Only a shared hidden payload and matching pointer can introduce a lender.
import Rust.Translation.Projection.LinkOpen
import Rust.Translation.Projection.Obligations

namespace Tests.SharedMarkers
open Rust Rust.Borrow.Places Rust.Translation Rust.Translation.Import

private def entry (ty : Rust.MIR.Ty) : TypeRef :=
  {display := "", function := none, shape? := some ty}

private def holder (ptr : Rust.MIR.Ty := .raw .Not 0) (ref : Rust.MIR.Ty := .ref .Not 0)
    (copyable := true) (sibling := true) (standalone := false) (other := false)
    (separate := false) : OpenItem :=
  let marker := {entry .unit with hidden? := some 1, copyable? := some copyable}
  let owner := if separate then Rust.MIR.Ty.aggregate (.adt "" [1,1]) [2,3]
    else if sibling then .aggregate (.adt "" [2]) [2,3] else .aggregate (.adt "" [1]) [3]
  let types := #[entry .bool,entry ref,entry ptr,marker,entry owner,entry .unit]
  {name := "", definition := 0, dropBody := false, constants := #[], storage := #[]
   types := if other then types.push (entry (.aggregate (.tuple 1) [3])) else types
   spans := #[], scopes := 0
   body := ⟨.Runtime .Optimized,0,none,if standalone then #[4,3] else #[4],#[]⟩}

private def extra (ty : Rust.MIR.Ty) : OpenItem :=
  {holder with types := holder.types.push (entry ty)}

private def shared (f : OpenItem) : Option Bool := do
  let m ← f.borrowFunction.toOption
  match ← m.types[3]? with
  | .borrowShared => some true
  | .borrowMarker => some false
  | _ => none

private def profile (f : OpenItem) : Option (List (Path × Bool × Bool)) := do
  let m ← f.borrowFunction.toOption
  let fields ← shape m m.types.size 4
  let .unit ← (f.valueShapes m)[3]? | none
  return fields.map fun c => (c.path,c.mutable,c.family.isSome)

example : shared holder = some true := by decide +kernel
example : profile holder = some [(field 1 ++ field 1,false,false)] := by decide +kernel
example : shared (holder (ptr := .raw .Not 5)) = some false := by decide +kernel
example : shared (holder (ptr := .raw .Mut 0)) = some false := by decide +kernel
example : shared (holder (ref := .ref .Mut 0)) = some false := by decide +kernel
example : shared (holder (copyable := false)) = some false := by decide +kernel
example : shared (holder (sibling := false)) = some false := by decide +kernel
example : shared (holder (standalone := true)) = some false := by decide +kernel
example : shared (holder (other := true)) = some false := by decide +kernel
example : shared (holder (separate := true)) = some false := by decide +kernel

example : shared (extra (.borrowUnion [3])) = some false := by decide +kernel
example : shared (extra (.array 3 2)) = some false := by decide +kernel
example : shared (extra (.ref .Not 3)) = some false := by decide +kernel
example : shared (extra (.aggregate (.adt "" [3]) [2,2,3])) = some false := by decide +kernel
example : shared (extra (.aggregate (.adt "" [3]) [3,2,3])) = some false := by decide +kernel
example : shared (extra (.aggregate (.adt "" [2]) [3,2])) = some true := by decide +kernel

-- The marker inside a shared holder can describe references behind a
-- returned view. If a conditional input can be supplied by a callback,
-- the effect must also include the corresponding capture dependency.
open Miri.MIR in
private def forwarded (fallback : Bool) (payload : Option Nat := some 1)
    (marker : Rust.MIR.Ty := .borrowMarker) :=
  let arg := fun i => SpannedOperand.mk ⟨0⟩ (.Copy ⟨i,#[]⟩)
  let call := TerminatorKind.Call (.Constant ⟨⟨0⟩,none,.Val .ZeroSized 2⟩)
    (if fallback then #[arg 1,arg 2] else #[arg 1]) ⟨0,#[]⟩ (some 1) .Continue .Normal ⟨0⟩
  let site : SourceInfo := ⟨⟨0⟩,0⟩
  let m : Rust.MIR.Function := ⟨"forward",0,
    #[.bool,.ref .Not 0,.fnDef (.direct 7 []),marker,.aggregate (.adt "" [1]) [3],
      .ref .Not 4,.ref .Not 1,.aggregate .option [1],.aggregate (.closure 8 1 []) [5],
      .ref .Mut 0,.ref .Not 11,.unit],
    ⟨.Runtime .Optimized,if fallback then 2 else 1,none,
     if fallback then #[7,7,8] else #[6,5],
     #[⟨#[],⟨site,call⟩,false⟩,⟨#[],⟨site,.Return⟩,false⟩]⟩,#[]⟩
  let info : BorrowInfo := {markerPayload := fun i => if i == 3 then payload else none}
  (siteTable m info (lenderSite m info)).toList.flatMap (·.2.returns)

private def nested := Rattle.Typing.Side.behind :: field 0 ++ field 1
private def opt := Rattle.Typing.Side.right :: field 0
example : forwarded false = [((0,[]),[]),((0,nested),[.behind])] := by decide +kernel
example : forwarded true = [((1,field 0 ++ nested),opt),((0,opt),opt)] := by decide +kernel

-- Erased, mutable and differently typed payloads provide no such link.
example : forwarded false none = [((0,[]),[]),((0,[]),[.behind])] := by decide +kernel
example : forwarded true (some 9) = [((0,opt),opt)] := by decide +kernel
example : forwarded true (some 10) = [((0,opt),opt)] := by decide +kernel
example : forwarded true (marker := .borrowFamily) = [((0,opt),opt)] := by decide +kernel

-- A shared view rooted in a temporary can carry longer-lived
-- references. Match both fields by position, even at identical types.
open Miri.MIR in
private def viewed (inner : Rust.MIR.Ty) (pointer : Rust.MIR.Ty := .ref .Not 3)
    (result := 2) :=
  let call := TerminatorKind.Call (.Constant ⟨⟨0⟩,none,.Val .ZeroSized 8⟩)
    #[⟨⟨0⟩,.Copy ⟨1,#[]⟩⟩] ⟨0,#[]⟩ (some 1) .Continue .Normal ⟨0⟩
  let site : SourceInfo := ⟨⟨0⟩,0⟩
  let m : Rust.MIR.Function := ⟨"view",0,
    #[.bool,.ref .Not 0,.aggregate (.tuple 2) [1,1],inner,pointer,
      .aggregate (.tuple 1) [4],.ref .Not 5,.ref .Not result,.fnDef (.direct 7 []),
      .aggregate (.adt "Pair" [2]) [1,1]],
    ⟨.Runtime .Optimized,1,none,#[7,6],
      #[⟨#[],⟨site,call⟩,false⟩,⟨#[],⟨site,.Return⟩,false⟩]⟩,#[]⟩
  let sites := siteTable m {} fun p => do
    storedView m {} p (← siteObligation m {} p)
  sites.toList.flatMap (·.2.returns)

private def innerPair : Rust.MIR.Ty := .aggregate (.tuple 1) [2]
private def under (j : Nat) := Rattle.Typing.Side.behind :: field j
example : viewed innerPair =
    [((0,[]),[]),((0,under 0 ++ under 0 ++ field 0),under 0),
      ((0,under 0 ++ under 0 ++ field 1),under 1)] := by decide +kernel

-- Two possible subobjects, a raw or mutable pointer, and a distinct
-- declaration with the same shape cannot select a shared subobject.
example : viewed (.aggregate (.tuple 2) [2,2]) = [] := by decide +kernel
example : viewed innerPair (.raw .Not 3) = [] := by decide +kernel
example : viewed innerPair (.ref .Mut 3) = [] := by decide +kernel
example : viewed innerPair (result := 9) = [] := by decide +kernel

end Tests.SharedMarkers
