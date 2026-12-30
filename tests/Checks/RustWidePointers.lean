-- Local: Metadata-preserving coercions and one-field unsized tails.
import Rust.Translation.Projection.Obligations
import Rust.Logic.Typing.Storage.Linear

namespace Tests.WidePointers
open Rust Rust.Translation Rust.TypedBody.Emit Rust.Borrow.Places

private def model (ts : Array Rust.MIR.Ty) : Rust.MIR.Function :=
  ⟨"wide",0,ts,⟨.Runtime .Optimized,1,none,#[0,1],#[]⟩,#[]⟩

private def objects (k n : Nat) (mode : Miri.MIR.Mutability := .Not) :
    Rust.MIR.Function :=
  model #[.ref mode 2, .ref .Not 3, .aggregate (.adt "Outer" [2]) [6,4],
    .aggregate (.adt "Outer" [2]) [6,5], .dynamic k n, .dynamic 7 2, .unit,
    .aggregate (.adt "Ptr" [1]) [0], .aggregate (.adt "Ptr" [1]) [1],
    .aggregate (.adt "Other" [1]) [0],
    .aggregate (.adt "Pair" [2]) [0,0], .aggregate (.adt "Pair" [2]) [1,1]]

example : retainsTable (objects 7 2) 12 1 0 := by decide +kernel
example : retainsTable (objects 7 2) 12 8 7 := by decide +kernel
example : retainsTable (objects 8 2) 12 1 0 = false := by decide +kernel
example : retainsTable (objects 7 3) 12 8 7 = false := by decide +kernel
example : retainsTable (objects 7 2 .Mut) 12 1 0 = false := by decide +kernel
example : retainsTable (objects 7 2) 12 8 9 = false := by decide +kernel
example : retainsTable (objects 7 2) 12 11 10 = false := by decide +kernel

private def arrays :=
  model #[.unit, .int .u8, .array 1 4, .slice 1, .aggregate (.adt "A" [2]) [0,2],
    .aggregate (.adt "A" [2]) [0,3], .aggregate (.adt "A" [2]) [1,3],
    .aggregate (.adt "B" [2]) [0,3], .aggregate (.adt "A" [1]) [0,3]]

example : coercionTail arrays 10 4 5 = some (2,3) := by decide +kernel
example : coercionTail arrays 10 4 6 = none := by decide +kernel
example : coercionTail arrays 10 4 7 = none := by decide +kernel
example : coercionTail arrays 10 4 8 = none := by decide +kernel

private def wrapper (fields : List Nat := [2]) (elem : Rust.MIR.Ty := .int .u8) :=
  model #[.ref .Not 2,.ref .Not 3,.slice 4,.aggregate (.adt "Slice" [fields.length]) fields,
    elem, .int .u8]

private def tail : Miri.MIR.Place := ⟨1,#[.Deref,.Field 0 2]⟩

example : (tailHeader (wrapper) tail 2 false).isSome := by decide +kernel
example : (tailHeader (wrapper) tail 2 true).isNone := by decide +kernel
example : (tailHeader (wrapper) tail 4 false).isNone := by decide +kernel
example : (tailHeader (wrapper [4,2]) tail 2 false).isNone := by decide +kernel

private def sourceSlot (src : Rust.MIR.Function) (borrow : Bool) :=
  (projectPlace src tail false .whole borrow false true).map Prod.snd

example : sourceSlot (wrapper) true = some (0,[.behind]) := by decide +kernel
example : sourceSlot (wrapper) false = some (0,.behind :: field 0) := by decide +kernel
example : sourceSlot (wrapper [2] (.ref .Not 5)) true = some (0,.behind :: field 0) :=
  by decide +kernel

section
open Rust.Borrow.Flow Rust.Storage.Linear

private def selected : Path := .behind :: field 0
private def viewed (sibling := false) : Source := {
  accesses := fun _ _ => none
  permissions := fun _ _ => ⟨True,False⟩
  reference := fun _ => some false
  outlivesResult := fun _ => False
  fields := fun i => if i == 0 then [(selected ++ field 1,true)] ++
      (if sibling then [(.behind :: field 1,false)] else [])
    else [(.behind :: field 1,true)]
}
private def shared : Loan := ⟨0,1,2,selected,false⟩

example : visitPlace (wrapper [2] (.ref .Not 5)) .whole tail (.share 2) =
    some [(0,⟨selected,.share 2⟩),(0,⟨[.behind],.share 2⟩)] := by decide +kernel
example : visitPlace (wrapper) .whole tail (.share 2) =
    some [(0,⟨[.behind],.share 2⟩)] := by decide +kernel
private def opaqueTail :=
  let f := wrapper
  {f with types := f.types.set! 2 .borrowFamily}

example : visitWithMetadata opaqueTail .whole (· == 2) tail (.share 2) =
    some [(0,⟨selected,.share 2⟩),(0,⟨[.behind],.share 2⟩)] := by decide +kernel
example : visitWithMetadata opaqueTail .whole (· == 3) tail (.share 2) =
    some [(0,⟨selected,.share 2⟩)] := by decide +kernel
example : loanParts viewed shared [.behind] [] = true := by decide +kernel
example : loanParts (viewed true) shared [.behind] [] = false := by decide +kernel
example : loanParts viewed {shared with mutable := true} [.behind] [] = false := by decide +kernel
example : loanParts viewed shared [.behind] [[.behind]] = false := by decide +kernel
example : loanParts viewed shared [] [] = false := by decide +kernel
example : loanParts viewed shared selected [] = false := by decide +kernel

private def covered (p : Path) (other := 0) (key := 2) :=
  headerAccess (0,[]) (.share 2) (0,⟨p,.share 2⟩) [(other,⟨[.behind],.share key⟩)]

example : covered selected = true := by decide +kernel
example : covered (selected ++ field 0) = true := by decide +kernel
example : covered (selected ++ field 1) = false := by decide +kernel
example : covered (selected ++ [.behind]) = false := by decide +kernel
example : covered (selected ++ [.left]) = false := by decide +kernel
example : covered selected 1 = false := by decide +kernel
example : covered selected 0 3 = false := by decide +kernel
example : headerAccess (0,[]) (.share 2) (0,⟨selected,.share 2⟩) [] = false := by decide +kernel
example : headerAccess (0,[]) (.lend 2) (0,⟨selected,.lend 2⟩)
  [(0,⟨[.behind],.lend 2⟩)] = false := by decide +kernel
end

-- Run the real lowering on source and target products. Number the
-- imported types by their indices so the emitted projections are visible.
private def wrapped := model #[
  .int .u8, .array 0 7, .slice 0, .ref .Not 1, .ref .Not 2,
  .aggregate (.adt "A" [2]) [3,0], .aggregate (.adt "A" [2]) [4,0],
  .aggregate (.adt "B" [2]) [4,0], .aggregate (.adt "A" [2]) [3,3],
  .aggregate (.adt "A" [2]) [4,4], .ref .Mut 2, .slice 5, .ref .Not 11,
  .dynamic 9 1, .ref .Not 13, .unit, .unit,
  .aggregate (.adt "M" [2]) [15,5], .aggregate (.adt "M" [2]) [16,6]]

private def widen (i j : Nat) :=
  (unsize wrapped.types.size (.move 0) i j).run ⟨wrapped,#[]⟩ |>.run
    { first := 0, layouts := #[], vars := #[i],
      types := (Array.range wrapped.types.size).map some }

private def oneRead : Bool :=
  match widen 5 6 with
  | .ok (.construct 0 [.move 3,.move 4],s) =>
    match s.code.toList,s.terms.toList with
    | [.assign 1 (.operand (.move 0)),
       .assign 2 (.take (.field (.variable 1) 0 3)),
       .assign 3 (.to_slice (.move 2) 0),
       .assign 4 (.take (.field (.variable 1) 1 0))], [.number 7] => true
    | _,_ => false
  | _ => false

example : oneRead := by decide +kernel
example : (widen 17 18).isOk := by decide +kernel
example : (widen 5 7).isOk = false := by decide +kernel   -- nominal mismatch
example : (widen 8 9).isOk = false := by decide +kernel   -- two changing fields
example : (widen 5 5).isOk = false := by decide +kernel   -- no changing field
example : (widen 3 10).isOk = false := by decide +kernel  -- increased mutability
example : (widen 3 12).isOk = false := by decide +kernel  -- changed element type
example : (widen 3 14).isOk = false := by decide +kernel  -- missing object witness

open Rust.Translation.Import

open Miri.MIR in
private def erasedBorrow (fields : List Nat) (move := true) (mode : Mutability := .Mut) :=
  let ptr : Place := ⟨1,#[]⟩
  let arg : SpannedOperand := ⟨⟨0⟩,if move then .Move ptr else .Copy ptr⟩
  let call := TerminatorKind.Call (.Constant ⟨⟨0⟩,none,.Val .ZeroSized 2⟩)
    #[arg] ⟨0,#[]⟩ (some 1) .Continue .Normal ⟨0⟩
  let atCall : SourceInfo := ⟨⟨0⟩,0⟩
  let f : Rust.MIR.Function :=
    ⟨"erased",0,#[.bool,.ref .Mut 0,.fnDef (.direct 7 []),
      .aggregate (.adt "Holder" [fields.length]) fields,.ref mode 3,
      .borrowFamily,.ref .Mut 5,.ref .Not 0,.ref .Mut 7],
      ⟨.Runtime .Optimized,1,none,#[6,4],
        #[⟨#[],⟨atCall,call⟩,false⟩,⟨#[],⟨atCall,.Return⟩,false⟩]⟩,#[]⟩
  siteTable f {} (viewObligation f {})

-- The only conditional component is the family behind the returned
-- pointer. Its absence gives no independent origins or permissions.
example : erasedBorrow [0,1] =
    #[(0,⟨some 2,[],[],[],[.behind :: field 1],[],
      [((0,[]),[([],field 1 ++ [.behind])])],none⟩)] := by decide +kernel
example : erasedBorrow [0,1] false = #[] := by decide +kernel
example : erasedBorrow [0,1] true .Not = #[] := by decide +kernel
example : erasedBorrow [0,7] = #[] := by decide +kernel
example : erasedBorrow [0,8] = #[] := by decide +kernel
example : erasedBorrow [1,1] = #[] := by decide +kernel
example : erasedBorrow [0] = #[] := by decide +kernel

open Miri.MIR in
private def sharedLayout (marker : Nat) (mutate : Bool) :=
  let loc : SourceInfo := ⟨⟨0⟩,0⟩
  let cast : Statement := ⟨loc,.Assign ⟨2,#[]⟩
    (.Cast (.PointerCoercion .Unsize .Implicit) (.Move ⟨1,#[]⟩) 6)⟩
  let replace : Statement := ⟨loc,.Assign ⟨4,#[]⟩ (.Ref .Erased (.Mut .Default) ⟨2,#[]⟩)⟩
  let borrow : Statement := ⟨loc,.Assign ⟨3,#[]⟩ (.Ref .Erased .Shared ⟨2,#[]⟩)⟩
  let stmts := if mutate then #[cast,replace,borrow] else #[cast,borrow]
  let f : Rust.MIR.Function :=
    ⟨"owner",0,#[.unit,.raw .Not 0,.borrowFamily,.raw .Not 2,.borrowMarker,
      .aggregate (.adt "Owner" [2]) [1,marker],.aggregate (.adt "Owner" [2]) [3,4],
      .ref .Not 6,.ref .Mut 6],
      ⟨.Runtime .Optimized,1,none,#[0,5,6,7,8],#[⟨stmts,⟨loc,.Return⟩,false⟩]⟩,#[]⟩
  (localShape f 3 7).map (·.map Component.path)

-- A precise empty layout still carries the outer reference. An actual
-- hidden component or an intervening mutable borrow keeps the full shape.
example : sharedLayout 0 false = some [[]] := by decide +kernel
example : sharedLayout 4 false = some [[],.behind :: field 1 ++ field 1] := by decide +kernel
example : sharedLayout 0 true = some [[],.behind :: field 1 ++ field 1] := by decide +kernel

-- Type table identity can distinguish two payloads even after both
-- signatures have the same erased shape. It proposes a provider
-- obligation only for the tested object and its immediate consumer.
open Miri.MIR in
private def hints (actual : Nat) (changed := false) (other := false) (localBody := false) :
    Bool × Bool :=
  let loc : SourceInfo := ⟨⟨0⟩,0⟩
  let assign := fun j rv => Statement.mk loc (.Assign ⟨j,#[]⟩ rv)
  let arg := fun j => SpannedOperand.mk ⟨0⟩ (.Move ⟨j,#[]⟩)
  let call := fun t args dst next =>
    Terminator.mk loc (.Call (.Constant ⟨⟨0⟩,none,.Val .ZeroSized t⟩) args
      ⟨dst,#[]⟩ (some next) .Continue .Normal ⟨0⟩)
  let first := #[assign 2 (.Cast (.PointerCoercion .Unsize .Implicit) (.Move ⟨1,#[]⟩) 4),
    assign 3 (.Cast .BoxDerefTransmute (.Copy ⟨2,#[.Field 0 9]⟩) 5),
    assign 4 (.Ref .Erased .Shared ⟨3,#[.Deref]⟩)]
  let later := if changed then #[assign 5 (.Use (.Move ⟨6,#[]⟩) .No)] else #[]
  let m : Rust.MIR.Function := ⟨"test",0,
    #[.unit,.fnPtr [] 0,.fnPtr [] 0,.boxed actual,.boxed 8,.raw .Not 8,.ref .Not 8,
      .aggregate .option [12],.borrowFamily,.unit,.fnDef (.direct (2^32) []),
      .fnDef (.direct (2^32+1) []),.ref .Not 2],
    ⟨.Runtime .Optimized,1,none,#[7,3,4,5,6,7,7,0],
      #[⟨first,call 10 #[arg 4] 5 1,false⟩,
        ⟨later,call 11 #[arg (if other then 6 else 5),arg 7] 0 2,false⟩,
        ⟨#[],⟨loc,.Return⟩,false⟩]⟩,#[]⟩
  let func := fun id path =>
    some ({definition := id, path, hasLocalBody? := some localBody} : Rust.Translation.Import.FunctionRef)
  let types := m.types.mapIdx fun i ty =>
    ({display := "", shape? := some ty, objectInterface? := if i == 8 then some (1,1) else none
      function := if i == 10 then func (2^32) "<(dyn std::any::Any + 'static)>::downcast_ref"
        else if i == 11 then func (2^32+1) "std::option::Option::<T>::map" else none} : TypeRef)
  let item : OpenItem :=
    {name := "", definition := 0, dropBody := false, types,
     spans := #[], scopes := 0, constants := #[], storage := #[], body := m.body}
  (item.emptyOption m 0,item.emptyOption m 1)

example : hints 1 = (true,true) := by decide +kernel
example : hints 2 = (false,false) := by decide +kernel
example : hints 1 (changed := true) = (true,false) := by decide +kernel
example : hints 1 (other := true) = (true,false) := by decide +kernel
example : hints 1 (localBody := true) = (false,false) := by decide +kernel

private def movedHeader (marker inner : Rust.MIR.Ty) :=
  model #[.aggregate (.adt "Unique" [2]) [1,2],.aggregate (.adt "NonNull" [1]) [3],
    marker,inner,.slice 5,.int .u8]

example : headerPointee (movedHeader .unit (.raw .Not 4)) 0 = some 4 := by decide +kernel
example : headerPointee (movedHeader .bool (.raw .Not 4)) 0 = none := by decide +kernel
example : headerPointee (movedHeader .unit (.ref .Not 4)) 0 = none := by decide +kernel
example : headerPointee (movedHeader .unit (.raw .Not 6)) 0 = none := by decide +kernel
example : headerPointee (movedHeader .unit (.raw .Not 4)) 1 = none := by decide +kernel

private def tailOwner (t : MIR.Ty) :=
  model #[.boxed 1,.aggregate (.adt "Outer" [2]) [3,2],
    .aggregate (.adt "Inner" [1]) [4],.int .u8,t]

private def boxLayout (f : MIR.Function) : Bool :=
  (TypedBody.typeDefinitions #[f] #[] 17).any fun (i,_,defn) =>
    i == (TypedBody.languageItems 17).box_dyn &&
      defn.variants == [[.non_null,.non_null]]

example : boxLayout (tailOwner (.dynamic 5 0)) := by decide +kernel
example : (ownedTraits #[tailOwner (.dynamic 5 0)]).isEmpty := by decide +kernel
example : !boxLayout (tailOwner (.slice 3)) := by decide +kernel
example : !boxLayout (objects 7 2) := by decide +kernel
example : boxLayout (model #[.boxed 1,.dynamic 5 1]) := by decide +kernel

end Tests.WidePointers
