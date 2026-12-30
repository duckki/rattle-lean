-- Local: Stable external address evidence never replaces a live loan.
import Rust.Proofs.Coverage.GraphReplay
import Rust.Translation.Projection.AddressBindings

namespace Tests.AddressBindings
open Rust.Coverage Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places

private def modes : Modes := fun _ _ => {copyable := true,writable := true}
private def target : Rattle.Language.Function :=
  ⟨⟨0,[]⟩,[.raw_pointer],.non_null,[.non_null],.skip⟩

private def check (supplied : AddressBindings) (exclusive : Bool)
    (ret := true) (ordinary := false) (expired := false) : Option (List Nat) := do
  let a : Loan := ⟨0,1,7,[.behind],exclusive⟩
  let steps := [Step.borrow a] ++ (if expired then [.finish 0 7] else []) ++
    (if ret then [.giveBack 1] else [])
  let src : Source := {
    accesses := fun _ i => if i == 0 then some (steps.flatMap Step.source,[]) else none
    returnsAt := fun _ => ret
    permissions := permissions modes
    reference := fun i => if i == 1 then some exclusive
      else if ordinary && i == 0 then some false else none
    addressBindings := supplied
    outlivesResult := fun _ => False }
  let proof ← LoanPaths.confirm src target modes rfl 4 [(0,steps)]
  return proof.inputs.eraseDups

private def grant (cap : Bool) : AddressBindings := [((0,[]),cap,some (0,[.left]))]

-- An input-derived loan requests its own input lifetime at return.
example : check (grant true) true = some [0] := by decide +kernel
example : check (grant false) false = some [0] := by decide +kernel
example : check [] false false = none := by decide +kernel
example : check (grant false) true false = none := by decide +kernel
example : check [((0,[]),true,none)] true false = some [] := by decide +kernel
example : check [((0,[]),true,none)] true = none := by decide +kernel
example : check [((0,[]),true,some (1,[]))] false false = none := by decide +kernel
-- A shared reference cannot acquire an exclusive grant, and an ended
-- loan is still dead when a proposed binding names the result slot.
example : check (grant true) true false true = none := by decide +kernel
example : check (((1,[]),true,some (0,[])) :: grant true) true (expired := true) = none := by decide +kernel

example : check (((0,[]),true,none) :: grant true) false false = none := by decide +kernel

-- Row 1 branches both to a join with no incoming loan and to a
-- conflicting access. Its end must apply on both exits. A second
-- end on row 4, or using the child after the end, is invalid.
private def branch (coupled stale : Bool) : Bool := Id.run do
  let a : Loan := ⟨0,1,7,[.behind],true⟩
  let rows : List (Nat × List Step × List Nat) :=
    [(0,[],[1,2]),(1,[.borrow a],[3,4]),(2,[],[3]),(3,[],[]),
     (4,[.read (if stale then 1 else 0) [.behind] false],[])]
  let src : Source := {
    accesses := fun _ i => (rows.lookup i).map fun (xs,js) => (xs.flatMap Step.source,js)
    returnsAt := fun _ => false
    permissions := permissions modes
    reference := fun i => if i == 1 then some true else none
    addressBindings := grant true
    outlivesResult := fun _ => False }
  let plan := LoanPaths.propose src target 12 0 [] []
  let some next := LoanPaths.commonPlan src target 12 plan coupled | return false
  return (LoanPaths.confirm src target modes rfl 12 next).isSome

example : branch true false := by decide +kernel
example : !branch false false := by decide +kernel
example : !branch true true := by decide +kernel

-- A grant through return is separate from the permission to form a
-- raw-pointer loan and cannot cover another address or a dead loan.
private def throughResult (grants : List Slot) (exclusive := true) (expired := false)
    (binding := true) (lender : Option Slot := none) (named := false) (varying := false) : Bool :=
  let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[],.non_null,[.non_null,.raw_pointer],.skip⟩
  let loan : Loan := ⟨1,0,7,[.behind],true⟩
  let steps := [Step.write 1 [],.borrow loan] ++
    (if expired then [.finish 1 7] else []) ++ [.giveBack 0]
  let src : Source := {
    accesses := fun _ i => if i == 0 then some (steps.flatMap Step.source,[]) else none
    returnsAt := fun _ => true
    permissions := permissions modes
    reference := fun i => if i == 0 then some true else none
    addressBindings := if binding then [((1,[]),exclusive,lender)] else []
    resultAddresses := grants
    addressRanges := if varying then [1] else []
    regions := {region := fun s => if named && s.1 == 0 then some 8 else none}
    outlivesResult := fun _ => False }
  (LoanPaths.confirm src f modes rfl 4 [(0,steps)]).isSome

example : throughResult [(1,[])] := by decide +kernel
example : !throughResult [] := by decide +kernel
example : !throughResult [(1,[])] (varying := true) := by decide +kernel
example : !throughResult [] (varying := true) := by decide +kernel
example : !throughResult [(1,[.behind])] := by decide +kernel
example : !throughResult [(1,[])] false := by decide +kernel
example : !throughResult [(1,[])] true true := by decide +kernel
example : !throughResult [(1,[])] (binding := false) := by decide +kernel
example : !throughResult [(1,[])] (lender := some (0,[])) := by decide +kernel
example : !throughResult [(1,[])] (named := true) := by decide +kernel

example : (Root.provider (1,[])).group ≠ (Root.provider (1,[.behind])).group := by decide +kernel
example : ¬ ({} : Regions).permitsStore (2,[]) (some (.provider (1,[]))) := by decide +kernel

-- A thread-local can itself contain a reference. Copying the
-- reference preserves thread duration even after leaving the slot.
private def threadComponents (root inner : Duration) (escape := false) : Bool :=
  let supplied := {Route.threadLocal 1 with constants :=
    [((1,[]),root),((1,[.behind]),inner)]}
  let load : Route := {arguments := [⟨(1,[.behind]),false⟩], dest := (0,[])
                       links := [((1,[.behind]),(0,[]))]}
  let steps := [Step.route supplied,.route load] ++ (if escape then [.giveBack 0] else [])
  let src : Source := {
    accesses := fun _ i => if i == 0 then some (steps.flatMap Step.source,[]) else none
    returnsAt := fun _ => escape
    routes := fun i => if i == 0 then some (routing steps 0) else none
    permissions := permissions modes
    reference := fun i => if i ≤ 1 then some false else none
    addressBindings := [((1,[]),false,none),((1,[.behind]),false,none)]
    resultAddresses := [(1,[]),(1,[.behind])]
    fields := fun i => if i == 1 then [([.behind],false)] else []
    outlivesResult := fun _ => False }
  let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[],.non_null,[.non_null,.non_null],.skip⟩
  (LoanPaths.confirm src f modes rfl 4 [(0,steps)]).isSome

example : threadComponents .thread .thread := by decide +kernel
example : !threadComponents .program .thread := by decide +kernel
example : !threadComponents .thread .thread true := by decide +kernel

open Miri.MIR Rust.Translation in
private def dataContract (op : Rvalue) (src := 2) (dest := 4) :=
  let m : Rust.MIR.Function := ⟨"provider",0,#[.bool,.int .usize,.raw .Mut 0,.slice 0,
    .raw .Mut 3,.raw .Not 1,.aggregate (.adt "Wrapper" [1]) [5]],
    ⟨.Runtime .Optimized,2,none,#[0,src,1,dest],#[]⟩,#[]⟩
  Projection.AddressBindings.dataPlace m dest op

private def parts (ptr len : Nat) : Miri.MIR.Rvalue :=
  .Aggregate (.RawPtr 3 .Mut) #[.Copy ⟨ptr,#[]⟩,.Move ⟨len,#[]⟩]

example : dataContract (parts 1 2) = some ⟨1,#[]⟩ := by decide +kernel
example : dataContract (parts 2 1) = none := by decide +kernel
example : dataContract (parts 1 1) = none := by decide +kernel
example : dataContract (parts 1 2) 5 = none := by decide +kernel
example : dataContract (.Cast .Transmute (.Copy ⟨1,#[]⟩) 2) 6 2 =
    some ⟨1,#[]⟩ := by decide +kernel
example : dataContract (.Cast .Transmute (.Copy ⟨1,#[]⟩) 2) 1 2 = none := by decide +kernel
example : dataContract (.Cast .PtrToPtr (.Move ⟨1,#[]⟩) 5) 2 5 =
    some ⟨1,#[]⟩ := by decide +kernel
example : dataContract (.Cast .PointerWithExposedProvenance (.Copy ⟨1,#[]⟩) 5) 1 5 =
    none := by decide +kernel

-- Keep the selected data component through a product, an offset and
-- slice reconstruction. The other field points into this very frame.
-- It cannot use the parameter's lifetime or become an external grant.
open Miri.MIR Rust.Translation in
private def dataOrigin (pick : Nat) (twice := false) (swap := false) :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let set := fun i v => Statement.mk info (.Assign ⟨i,#[]⟩ v)
  let first := Operand.Copy ⟨1,#[]⟩
  let localPtr := Operand.Copy ⟨4,#[]⟩
  let ops := if swap then #[localPtr,first] else #[first,localPtr]
  let code := #[set 4 (.RawPtr .Mut ⟨3,#[]⟩),set 5 (.Aggregate .Tuple ops),
    set 6 (.Use (.Copy ⟨5,#[.Field pick 2]⟩) .No),
    set 7 (.BinaryOp .Offset (.Copy ⟨6,#[]⟩) (.Copy ⟨2,#[]⟩)),
    set 8 (parts 7 2),set 9 (.RawPtr .Mut ⟨8,#[.Deref]⟩)]
  let code := if twice then code.push (set 6 (.Use first .No)) else code
  let m : Rust.MIR.Function := ⟨"fields",0,
    #[.bool,.int .usize,.raw .Mut 0,.slice 0,.raw .Mut 3,.aggregate (.tuple 2) [2,2]],
    ⟨.Runtime .Optimized,2,none,#[0,2,1,0,2,5,2,2,4,4],#[⟨code,⟨info,.Return⟩,false⟩]⟩,#[]⟩
  Projection.AddressBindings.lender m m.body.locals.size 9

example : dataOrigin 0 = some (some (0,[])) := by decide +kernel
example : dataOrigin 1 = none := by decide +kernel
example : dataOrigin 1 false true = some (some (0,[])) := by decide +kernel
example : dataOrigin 0 false true = none := by decide +kernel
example : dataOrigin 2 = none := by decide +kernel
example : dataOrigin 0 true = none := by decide +kernel

-- A private reference that is immediately converted back to the same
-- raw pointer keeps the input's bound. Reject aliases and local borrows.
open Miri.MIR Rust.Translation in
private def roundTrip (exposed localCell : Bool) :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let set := fun i v => Statement.mk info (.Assign ⟨i,#[]⟩ v)
  let place := if localCell then Place.mk 2 #[] else Place.mk 1 #[.Deref]
  let code := #[set 3 (.Ref .Erased (.Mut .Default) place),set 4 (.RawPtr .Mut ⟨3,#[.Deref]⟩)]
  let code := if exposed then code.push (set 5 (.Use (.Move ⟨3,#[]⟩) .No)) else code
  let m : Rust.MIR.Function := ⟨"roundTrip",0,#[.bool,.raw .Mut 0,.ref .Mut 0],
    ⟨.Runtime .Optimized,1,none,#[0,1,0,2,1,2],#[⟨code,⟨info,.Return⟩,false⟩]⟩,#[]⟩
  Projection.AddressBindings.lender m m.body.locals.size 4

example : roundTrip false false = some (some (0,[])) := by decide +kernel
example : roundTrip true false = none := by decide +kernel
example : roundTrip false true = none := by decide +kernel

-- A cast used by a pointer check can observe the binding alone. Even
-- one possible dereference of its result requires a full read.
open Miri.MIR Rust.Translation in
private def castReads (deref : Bool) :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let set := fun i v => Statement.mk info (.Assign ⟨i,#[]⟩ v)
  let cast := set 2 (.Cast .PtrToPtr (.Copy ⟨1,#[]⟩) 1)
  let code := #[cast,set 3 (.Cast .Transmute (.Copy ⟨2,#[]⟩) 2)]
  let code := if deref then code.push (set 4 (.Use (.Copy ⟨2,#[.Deref]⟩) .No)) else code
  let m : Rust.MIR.Function := ⟨"address",0,#[.bool,.raw .Mut 0,.int .usize],
    ⟨.Runtime .Optimized,1,none,#[0,1,1,2,0],#[⟨code,⟨info,.Return⟩,false⟩]⟩,#[]⟩
  Projection.readAt m (fun _ a => some [a]) 0 cast.kind

example : castReads false = some [.header,.write] := by decide +kernel
example : castReads true = some [.copy,.write] := by decide +kernel

private def receiver : Loan := ⟨0,2,11,[.behind],true⟩
private def narrowed : Loan := {receiver with path := [.behind,.left],child := 3}
private def project : Route := {
  arguments := [⟨(2,[]),true⟩]
  dest := (3,[])
  links := [((2,[]),(3,[]))]
  requires := [((2,[]),.views ⟨[((3,[]),[.left])],none⟩)] }

-- An exclusive view of the left field protects it under the original
-- loan key. Only its right sibling can be written while the view lives.
private def throughView (side : Rattle.Typing.Side) (edit : List Step → List Step := id) : Bool :=
  let raw := [Step.borrow receiver,.route project,.header 0 [],.write 0 [.behind,side],
    .read 3 [.behind] false]
  let f : Rattle.Language.Function :=
    ⟨⟨0,[]⟩,[.raw_pointer],.non_null,[.non_null,.non_null,.non_null],.skip⟩
  let src : Source := {
    accesses := fun _ i => if i == 0 then some (raw.flatMap Step.source,[]) else none
    returnsAt := fun _ => false
    routes := fun _ => some (routing raw 0)
    permissions := permissions modes
    reference := fun i => if i == 2 || i == 3 then some true else none
    addressBindings := grant true
    outlivesResult := fun _ => False }
  let steps := (LoanPaths.schedule [] [] raw).2
  (LoanPaths.confirm src f modes rfl 4 [(0,edit steps)]).isSome

example : throughView .right := by decide +kernel
example : !throughView .left := by decide +kernel
example : !throughView .right (fun xs => xs.filter fun s => !(s matches .retain _)) := by decide +kernel
example : !throughView .right (fun xs => xs.map fun s =>
    if s matches .retain _ then .retain {narrowed with path := [.behind,.right]} else s) := by decide +kernel
example : !throughView .right (fun xs => xs.map fun s =>
    if s matches .retain _ then .retain {narrowed with child := 2} else s) := by decide +kernel
example : !throughView .right (fun xs => xs.map fun s =>
    if s matches .retain _ then .retain {narrowed with key := 12} else s) := by decide +kernel
example : !throughView .right (fun xs => xs.take 1 ++ [.retain receiver] ++ xs.drop 1) := by decide +kernel
example : !throughView .right (fun xs => xs.take 2 ++ [.finish 0 11] ++ xs.drop 2) := by decide +kernel

example : !throughView .right (fun xs => xs.take 3 ++ [.retain narrowed] ++ xs.drop 3) := by decide +kernel
example : !PlaceChecks.verify modes 0 false [⟨[.left],.retain 11⟩] := by decide +kernel
example : !PlaceChecks.verify (fun _ _ => (true,false)) 0 true [⟨[.left],.retain 11⟩] := by decide +kernel

open Miri.MIR Rust.Translation in
private def heldCell (cap : Bool) (escape := false) (lender : Option Slot := some (0,[])) :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let write := Statement.mk info (.Assign ⟨1,#[.Deref]⟩ (.Use (.Move ⟨2,#[]⟩) .No))
  let keep := Statement.mk info (.Assign ⟨3,#[]⟩ (.Use (.Copy ⟨1,#[]⟩) .No))
  let code := if escape then #[write,keep] else #[write]
  let m : Rust.MIR.Function := ⟨"heldCell",0,#[.unit,.ref .Not 0,.raw .Mut 1],
    ⟨.Runtime .Optimized,2,none,#[0,2,1,2],#[⟨code,⟨info,.Return⟩,false⟩]⟩,#[]⟩
  let grant : AddressBindings := [((0,[]),cap,lender),((0,[.behind]),false,some (0,[.behind]))]
  Projection.AddressBindings.borrowedInput m grant (0,[])

example : heldCell true = some (1,1) := by decide +kernel
example : heldCell false = none := by decide +kernel
example : heldCell true true = none := by decide +kernel
example : heldCell true false none = none := by decide +kernel
example : heldCell true false (some (1,[])) = none := by decide +kernel

-- A second whole initialization can consume a fresh permission for
-- the same region. No ordinary grant, stale child, argument or partial
-- write is covered by this exception.
private def reuse (range binding : Bool) (finish := true) (stale := false) :=
  let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[],.non_null,[.non_null,.raw_pointer],.skip⟩
  let loan : Loan := ⟨1,0,7,[.behind],true⟩
  let steps := [Step.write 1 [],.borrow loan] ++ (if finish then [.finish 1 7] else []) ++
    [.deinit 1 [],.write 1 []] ++ (if stale then [.read 0 [.behind] false] else [.borrow loan])
  let src : Source := {
    accesses := fun _ i => if i == 0 then some (steps.flatMap Step.source,[]) else none
    returnsAt := fun _ => false
    permissions := permissions modes
    reference := fun i => if i == 0 then some true else none
    addressBindings := if binding then [((1,[]),true,none)] else []
    addressRanges := if range then [1] else []
    outlivesResult := fun _ => False }
  (LoanPaths.confirm src f modes rfl 8 [(0,steps)]).isSome

example : reuse true true := by decide +kernel
example : !reuse false true := by decide +kernel
example : !reuse true false := by decide +kernel
example : !reuse true true false := by decide +kernel
example : !reuse true true true true := by decide +kernel

private def restored (arity : Nat) (part : List Rattle.Typing.Side) (ordinary := false) :=
  let src : Source := {
    accesses := fun _ _ => none
    permissions := permissions modes
    reference := fun _ => if ordinary then some true else none
    addressBindings := [((1,[]),true,none)]
    addressRanges := [1]
    outlivesResult := fun _ => False }
  let before := update (initialAt src arity) (.deinit 1 [])
  ((update before (.write 1 part)).lookup (1,[])).isSome

example : restored 0 [] := by decide +kernel
example : !restored 0 [.behind] := by decide +kernel
example : !restored 1 [] := by decide +kernel
example : !restored 2 [] := by decide +kernel
example : !restored 0 [] true := by decide +kernel

-- A cursor can vary inside an explicitly supplied region. Replacing
-- the field with an unrelated pointer, losing its initializer or
-- updating it from an integer cannot establish the region contract.
open Miri.MIR Rust.Translation in
private def cursor (pick : Nat) (seed := true) (input := false)
    (other := false) (cast := false) (extra := false) :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let set := fun p v => Statement.mk info (.Assign p v)
  let reg := fun i => Place.mk i #[]
  let read := fun i => Operand.Copy (reg i)
  let slot := fun j => Place.mk 4 #[.Field j 2]
  let start := if input then 2 else 3
  let init := if seed then #[set (reg 4) (.Aggregate .Tuple #[read start,read 2])] else #[]
  let step := if cast then Rvalue.Cast .Transmute (read 1) 2
    else .BinaryOp .Offset (read 5) (read 1)
  let update := fun i => set (slot 0) (.Use (read i) .No)
  let code := #[set (reg 3) (.ThreadLocalRef 1)] ++ init ++
    #[set (reg 5) (.Use (.Copy (slot pick)) .No),set (reg 6) step,update 6] ++
    (if other then #[update 2] else #[]) ++
    #[set (reg 7) (.Ref .Erased (.Mut .Default) ⟨5,#[.Deref]⟩)] ++
    (if extra then #[set (reg 8) (.Use (.Copy ⟨5,#[.Deref]⟩) .No)] else #[])
  let m : Rust.MIR.Function := ⟨"cursor",0,
    #[.bool,.int .usize,.raw .Mut 0,.aggregate (.tuple 2) [2,2],.ref .Mut 0],
    ⟨.Runtime .Optimized,2,none,#[0,1,2,2,3,2,2,4,0],#[⟨code,⟨info,.Return⟩,false⟩]⟩,#[]⟩
  let proposed := Projection.AddressBindings.profile m
  proposed.ranges == [5] && decide (proposed.bindings = [((5,[]),true,none)])

example : cursor 0 := by decide +kernel
example : !cursor 1 := by decide +kernel
example : !cursor 0 (seed := false) := by decide +kernel
example : !cursor 0 (input := true) := by decide +kernel
example : !cursor 0 (other := true) := by decide +kernel
example : !cursor 0 (cast := true) := by decide +kernel
example : !cursor 0 (extra := true) := by decide +kernel

-- The second region is exposed by a pointer field of a borrowed
-- element, independently of the reference address. The selected
-- constructor and the mutability of the loan must agree.
open Miri.MIR Rust.Translation in
private def nestedCursor (tag : Nat) (mutable := true) (seed := true) :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let reg := fun i => Place.mk i #[]
  let set := fun i v => Statement.mk info (.Assign (reg i) v)
  let read := fun i => Operand.Copy (reg i)
  let head := Place.mk 3 #[.Field 0 3]
  let borrow := if mutable then BorrowKind.Mut .Default else .Shared
  let code := #[set 2 (.ThreadLocalRef 1),
    set 3 (.Aggregate .Tuple #[read 2]),
    set 4 (.Use (.Copy head) .No),
    set 5 (.BinaryOp .Offset (read 4) (read 1))] ++
    (if seed then #[Statement.mk info (.Assign head (.Use (read 5) .No))] else #[]) ++
    #[set 6 (.Ref .Erased borrow ⟨4,#[.Deref]⟩),
      set 7 (.Aggregate (.Adt 3 1 #[] none none) #[read 6]),
      set 8 (.Use (.Copy ⟨7,#[.Downcast none tag,.Field 0 5]⟩) .No),
      set 9 (.Use (.Copy ⟨8,#[.Deref,.Field 0 7]⟩) .No),
      set 10 (.Ref .Erased (.Mut .Default) ⟨9,#[.Deref]⟩)]
  let m : Rust.MIR.Function := ⟨"nested",0,
    #[.bool,.int .usize,.aggregate (.tuple 1) [7],.raw .Mut 2,
      .aggregate (.tuple 1) [3],.ref .Mut 2,.aggregate .option [5],.raw .Mut 0,.ref .Mut 0],
    ⟨.Runtime .Optimized,1,none,#[0,1,3,4,3,3,5,6,5,7,8],#[⟨code,⟨info,.Return⟩,false⟩]⟩,#[]⟩
  (Projection.AddressBindings.profile m).ranges.contains 9

example : nestedCursor 1 := by decide +kernel
example : !nestedCursor 0 := by decide +kernel
example : !nestedCursor 1 false := by decide +kernel
example : !nestedCursor 1 true false := by decide +kernel

end Tests.AddressBindings
