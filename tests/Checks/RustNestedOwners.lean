-- Local: A nested pointer observation transports a name and no allocation rights.
import Rust.Proofs.Coverage.Control
import Rust.Translation.Projection.Layout

namespace Tests.NestedOwners
open Rust Rust.Translation Rust.Borrow.Places

open Miri.MIR in
private def nested (dst : Nat) (path : Array Miri.MIR.ProjectionElem)
    (overwrite := false) (reuse := false) : Option Nat :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let st := fun k => Statement.mk info k
  let ptr := st (.Assign ⟨2,#[]⟩ (.Cast .BoxDerefTransmute (.Copy ⟨1,#[.Field 0 4]⟩) 4))
  let read := st (.Assign ⟨dst,#[]⟩ (.CopyForDeref ⟨2,path⟩))
  let reassigned := if overwrite then #[st (.Assign ⟨1,#[]⟩ (.Use (.Copy ⟨1,#[]⟩) .No))] else #[]
  let more := if reuse then #[ptr] else #[]
  let last := st (.PlaceMention ⟨2,#[.Deref,.Field 0 1]⟩)
  let f : Rust.MIR.Function := ⟨"nested",0,#[.bool,.boxed 0,.aggregate (.tuple 1) [1],.boxed 2,
    .raw .Not 2,.raw .Not 0],
    ⟨.Runtime .Optimized,1,none,#[0,3,4,5],
      #[⟨#[ptr,read] ++ reassigned ++ more ++ #[last],⟨info,.Return⟩,false⟩]⟩,#[]⟩
  Projection.BoxBorrow.checkedOwner f 2 2

private def header : Array Miri.MIR.ProjectionElem := #[.Deref,.Field 0 1,.Field 0 5]

example : nested 3 header = some 1 := by decide +kernel
example : nested 2 header = none := by decide +kernel
example : nested 3 header (overwrite := true) = none := by decide +kernel
example : nested 3 header (reuse := true) = none := by decide +kernel
example : nested 3 #[.Deref,.Field 0 0,.Field 0 5] = none := by decide +kernel
example : nested 3 #[.Deref,.Field 0 1,.Field 1 0] = none := by decide +kernel
example : nested 3 #[.Deref,.Field 0 1] = none := by decide +kernel

open Miri.MIR in
private def behindReference (fieldTy := 1) (replace := false) : Option Miri.MIR.Place := do
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let st := fun k => Statement.mk info k
  let slot : Place := ⟨1,#[.Deref,.Field 0 fieldTy,.Field 0 4]⟩
  let take := st (.Assign ⟨2,#[]⟩ (.Cast .BoxDerefTransmute (.Copy slot) 4))
  let change := st (.Assign ⟨1,#[]⟩ (.Use (.Move ⟨1,#[]⟩) .No))
  let usePtr := st (.PlaceMention ⟨2,#[.Deref]⟩)
  let ops := #[take] ++ (if replace then #[change] else #[]) ++ #[usePtr]
  let f : Rust.MIR.Function := ⟨"saved",0,#[.bool,.boxed 0,.aggregate (.tuple 1) [1],
    .ref .Mut 2,.raw .Not 0],⟨.Runtime .Optimized,1,none,#[0,3,4],
      #[⟨ops,⟨info,.Return⟩,false⟩]⟩,#[]⟩
  return (← Projection.BoxBorrow.capture f 4 2).place

example : behindReference = some ⟨1,#[.Deref,.Field 0 1,.Deref]⟩ := by decide +kernel
example : behindReference 0 = none := by decide +kernel
example : behindReference (replace := true) = none := by decide +kernel

-- The data pointer can be consumed after a join only when every
-- incoming path preserves the selected owner and its storage.
open Miri.MIR in
private def acrossJoin (write := false) (bypass := false) (badField := false)
    (kill := false) : Option Miri.MIR.Place := do
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let st := fun k => Statement.mk info k
  let b := fun ss t => BasicBlock.mk ss ⟨info,t⟩ false
  let src : Place := ⟨1,#[.Field 0 (if badField then 0 else 1),.Field 0 5,.Field 0 4]⟩
  let take := st (.Assign ⟨2,#[]⟩ (.Cast .Transmute (.Copy src) 3))
  let change := st (.Assign ⟨1,#[]⟩ (.Use (.Move ⟨1,#[]⟩) .No))
  let read := st (.PlaceMention ⟨2,#[.Deref]⟩)
  let f : Rust.MIR.Function := ⟨"join",0,#[.bool,.boxed 0,.aggregate (.tuple 1) [1],
    .raw .Not 0,.aggregate (.adt "Inner" [1]) [3],.aggregate (.adt "Outer" [1]) [4]],
    ⟨.Runtime .Optimized,1,none,#[0,2,3,0],
      #[b (if bypass then #[] else #[take]) (.SwitchInt (.Copy ⟨3,#[]⟩) ⟨#[.Case 0 1],2⟩),
        b (if bypass then #[take] else #[]) (.Goto 3 #[]),
        b (if write then #[change] else if kill then #[st (.StorageDead 1)] else #[]) (.Goto 3 #[]),
        b #[read] .Return]⟩,#[]⟩
  return (← Projection.BoxBorrow.capture f 4 2).place

example : acrossJoin = some ⟨1,#[.Field 0 1,.Deref]⟩ := by decide +kernel
example : acrossJoin (write := true) = none := by decide +kernel
example : acrossJoin (bypass := true) = none := by decide +kernel
example : acrossJoin (badField := true) = none := by decide +kernel
example : acrossJoin (kill := true) = none := by decide +kernel

open Miri.MIR in
private def stackAddress (kill := false) (reset := false) : Option Miri.MIR.Place := do
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let st := fun k => Statement.mk info k
  let loan := st (.Assign ⟨2,#[]⟩ (.Ref .Erased (.Mut .Default) ⟨1,#[]⟩))
  let ptr := st (.Assign ⟨3,#[]⟩ (.RawPtr .Mut ⟨2,#[.Deref]⟩))
  let more := if kill then #[st (.StorageDead 1),st (.StorageLive 1)]
    else if reset then #[ptr] else #[]
  let usePtr := st (.Assign ⟨3,#[.Deref]⟩ (.Use (.Copy ⟨0,#[]⟩) .No))
  let f : Rust.MIR.Function := ⟨"stack",0,#[.bool,.ref .Mut 0,.raw .Mut 0],
    ⟨.Runtime .Optimized,1,none,#[0,0,1,2],
      #[⟨#[loan,ptr] ++ more ++ #[usePtr],⟨info,.Return⟩,false⟩]⟩,#[]⟩
  return (← Projection.BoxBorrow.capture f 4 3).place

example : stackAddress = some ⟨1,#[]⟩ := by decide +kernel
example : stackAddress (kill := true) = none := by decide +kernel
example : stackAddress (reset := true) = none := by decide +kernel

open Rust.Storage.Linear Rattle.Language
private def owners := {References.RegisterTypes.empty with
  contents := fun i d => if (i == 0 || i == 2) && d == 0 then some (field 1) else none}
private def base := (start 4).put 1 (addressLink (identityAddress 0))
private def held := base.readAt 1 (.behind :: field 0) 2
private def payload := field 1 ++ field 0 ++ field 1
private def captured := held.put 3 (erasedLink (held.inspection owners 2))

example : held.inspection owners 2 = some (1,0,payload) := by decide +kernel
example : held.inspection owners 1 = none := by decide +kernel
example : held.inspection References.RegisterTypes.empty 2 = none := by decide +kernel
example : (held.readAt 1 [] 4).inspection owners 2 = none := by decide +kernel
example : captured.links 3 [] = some (.inspected 1 0 payload) := by decide +kernel
example : (captured.put 1).links 3 [] = none := by decide +kernel
example : (captured.put 0).links 3 [] = none := by decide +kernel
example : captured.alias 3 = none := by decide +kernel

-- Two separately named aliases can justify a read at the same
-- address. A different base or displacement supplies no such copy.
private def copyThrough (root off : Nat) (write := false) :=
  let q := base.point 2 ⟨root,off,.deref (.copy root) .bool⟩
  let p := Place.deref (.copy 1) .bool
  let stmt := if write then Statement.store p (.copy 0) else .assign 3 (.load p)
  q.ownerAccess References.RegisterTypes.empty stmt
    [(1,⟨[],.copy⟩),(2,⟨[.behind],if write then .write else .copy⟩)]

example : copyThrough 0 0 = some [(1,⟨[.behind],.copy⟩)] := by decide +kernel
example : copyThrough 3 0 = none := by decide +kernel
example : copyThrough 0 1 = none := by decide +kernel
example : copyThrough 0 0 true = none := by decide +kernel

private def useField (ptr owner : Local) (path : Path) (load := false) :=
  let p := Place.field_of (.deref (.copy 3) .unit) 0 0
  captured.viaOwner owners (.assign 4 (if load then .load p else .address_of p))
    [(ptr,⟨[],.copy⟩),(owner,⟨path,if load then .copy else .lend 1⟩)]

example : useField 1 0 (payload ++ field 0) = some [(3,⟨.behind :: field 0,.lend 1⟩)] := by decide +kernel
example : useField 3 0 (payload ++ field 0) = none := by decide +kernel
example : useField 1 2 (payload ++ field 0) = none := by decide +kernel
example : useField 1 0 (payload ++ field 1) = none := by decide +kernel
example : useField 1 0 (payload ++ field 0) true = none := by decide +kernel

-- An index is read separately from the owner header. Its exact
-- element path and access mode must reach the eventual consumer.
private def throughArray (q : Storage.Linear.State) (root : Local) (path : Path)
    (mode : Borrow.Access := .copy) (readIndex := true) :=
  let p := Place.element_of (.deref (.copy 1) .unit) (.copy 3)
  let reads : List Event := if readIndex then [(3,⟨[],.copy⟩)] else []
  q.viaOwner owners (.assign 4 (.address_of p))
    (reads ++ [(1,⟨[],.copy⟩),(root,⟨path,mode⟩)])

private def selectedElement := field 1 ++ .left :: field 2
example : throughArray base 0 selectedElement =
    some [(3,⟨[],.copy⟩),(1,⟨.behind :: .left :: field 2,.copy⟩)] := by decide +kernel
example : throughArray base 0 selectedElement (.lend 7) =
    some [(3,⟨[],.copy⟩),(1,⟨.behind :: .left :: field 2,.lend 7⟩)] := by decide +kernel
example : throughArray base 0 selectedElement .copy false = none := by decide +kernel

private def ownerFirst (mode : Borrow.Access) (idx : Nat) :=
  let p := Place.element_of (.deref (.copy 1) .unit) (.copy 3)
  base.viaOwner owners (.assign 4 (.address_of p))
    [(1,⟨[],.copy⟩),(idx,⟨[],mode⟩),(0,⟨selectedElement,.lend 2⟩)]

example : ownerFirst .copy 3 = throughArray base 0 selectedElement (.lend 2) := by decide +kernel
example : ownerFirst .copy 2 = none := by decide +kernel
example : ownerFirst .move 3 = none := by decide +kernel
example : ownerFirst .inspect 3 = none := by decide +kernel
example : throughArray {base with hidden := (· == 3)} 0 selectedElement .copy false =
    some [(1,⟨.behind :: .left :: field 2,.copy⟩)] := by decide +kernel
example : throughArray base 0 (field 0 ++ .left :: field 2) = none := by decide +kernel
example : throughArray base 2 selectedElement = none := by decide +kernel
example : throughArray base 0 selectedElement .deinit = none := by decide +kernel
example : throughArray (base.put 0) 0 selectedElement = none := by decide +kernel
example : throughArray (base.put 1) 0 selectedElement = none := by decide +kernel
example : throughArray (base.put 1 (addressLink {(identityAddress 0) with offset := 1}))
    0 selectedElement = none := by decide +kernel

-- An owner moved into a local can be inspected without a pending load.
-- The observation still depends on the exact owner and header.
private def moved := (start 1).put 2
private def inspected := moved.put 3 (erasedLink (moved.inspection owners 2))
private def byValue (q : Storage.Linear.State) (r : Local) (p : Path) (read := false) :=
  let place := Place.deref (.copy 3) .unit
  q.viaOwner owners (.assign 4 (if read then .load place else .address_of place))
    [(3,⟨[],.copy⟩),(r,⟨p,if read then .copy else .share 1⟩)]

example : byValue inspected 2 (field 1) = some [(3,⟨[.behind],.share 1⟩)] := by decide +kernel
example : byValue inspected 0 (field 1) = none := by decide +kernel
example : byValue inspected 2 (field 0) = none := by decide +kernel
example : byValue inspected 2 (field 1) true = none := by decide +kernel
example : byValue (inspected.put 2) 2 (field 1) = none := by decide +kernel
example : byValue (inspected.put 3) 2 (field 1) = none := by decide +kernel
example : registerInspection {owners with contents := fun _ _ => some [.behind]} 2 = none := by
  decide +kernel

-- A field transported through raw pointer copies must still be the
-- component in the parameter's current stack home.
private def product : References.RegisterTypes :=
  {References.RegisterTypes.empty with
    roots := [7]
    cap := fun _ => true
    owners := [(7,0,field 1,field 1)]}

private def spilled (k := 1) (r := 7) :=
  ((start 1).spillAs 6 0 (.saved [([(0,k)],.captured 0 r)])).put 3 (captureLink 0 7)

private def accessField (q : Storage.Linear.State) (path : Path) (args := product) :=
  let p := Place.field_of (.deref (.copy 3) (.generic 0)) 0 2
  q.viaOwner args (.assign 4 (.load p)) [(0,⟨path,.move⟩)] [6]

private def selected := field 1 ++ field 1 ++ field 2

example : accessField spilled selected = some [(3,⟨.behind :: field 2,.move⟩)] := by decide +kernel
example : accessField spilled (field 0 ++ field 1 ++ field 2) = none := by decide +kernel
example : accessField spilled (field 1 ++ field 1 ++ field 1) = none := by decide +kernel
example : accessField (spilled 0) selected = none := by decide +kernel
example : accessField (spilled 1 8) selected = none := by decide +kernel
example : accessField (spilled.forgetHome 6) selected = none := by decide +kernel
example : accessField (spilled.put 0) selected = none := by decide +kernel
example : accessField (spilled.put 3) selected = none := by decide +kernel
example : accessField spilled selected {product with roots := []} = none := by decide +kernel

-- A loan through a saved pointer to an original header can still
-- identify that header when its current pointer has a location label.
private def namedHeader (key := 7) :=
  let ref := {identityAddress 6 with offset := 8}
  let q := spilled.spillAs 1 1 (.saved [([],.address ref)])
  q.put 3 (captureLink 0 key (some (6,1,.behind :: field 1)))

private def throughHeader (q : Storage.Linear.State) (path := field 1) :=
  let args := {product with contents := fun i d =>
    if i == 1 && d == 0 then some (.behind :: field 1) else none}
  (q.borrowedHeader args [6,1] 3 [.behind] (1,.behind :: path)).map Prod.snd

example : throughHeader namedHeader = some [(0,1)] := by decide +kernel
example : throughHeader namedHeader (field 0) = none := by decide +kernel
example : throughHeader (namedHeader 8) = none := by decide +kernel
example : throughHeader (namedHeader.store 6) = none := by decide +kernel
example : throughHeader (namedHeader.store 1) = none := by decide +kernel
example : (namedHeader.store 1).links 3 [] = none := by decide +kernel

-- An address still requires an initialized home after the branch.
-- Only independently live values require the saved register identity.
open Rust.Coverage.Control in
private def incomingAlias (live : List Local) (anticipated := false) :=
  let facts : Facts := {rows := [(0,live)], hints := {}, tags := fun _ => [], homeTags := fun _ => []}
  let fields : Links := [((6,[]),.parameter 0 true)]
  let plan := if anticipated then atStorage (start 1) fields else start 1
  incoming [(6,6,.scalar .non_null)] plan facts 0
    ([((1,[]),.address (identityAddress 6))],if anticipated then [] else fields)

example : (incomingAlias [1]).filled 6 := by decide +kernel
example : ((incomingAlias [1]).memory.entry 6).fields = [] := by decide +kernel
example : ((incomingAlias [1] true).memory.entry 6).fields = [] := by decide +kernel
example : ((incomingAlias [1,6]).memory.entry 6).fields = [([],.parameter 0 true)] := by decide +kernel

-- A header moved into another product keeps its original holder.
-- A write to that product or replacing its addressing register must
-- invalidate the new name before a subsequent access.
private def relocated (alias : Bool) : Storage.Linear.State :=
  let q := (start 2).store 6
  let q := if alias then q.point 1 (identityAddress 6) else q
  let name := if alias then 1 else 6
  let pre := if alias then .behind :: field 0 else field 0
  q.put 3 (q.fromSlot product 6 0 name pre (captureLink 0 7))

private def afterMove (q : Storage.Linear.State) (name : Nat) (pre : Path) (args := product) :=
  q.viaOwner args (.assign 4 (.address_of (.deref (.copy 3) .bool)))
    [(name,⟨pre ++ field 1,.share 2⟩)] [6]

example : afterMove (relocated false) 6 (field 0) = some [(3,⟨[.behind],.share 2⟩)] := by decide +kernel
example : afterMove (relocated false) 6 (field 1) = none := by decide +kernel
example : afterMove ((relocated false).store 6) 6 (field 0) = none := by decide +kernel
example : afterMove (relocated true) 1 (.behind :: field 0) = some [(3,⟨[.behind],.share 2⟩)] := by
  decide +kernel
example : afterMove (relocated true) 1 (field 0) = none := by decide +kernel
example : afterMove ((relocated true).put 1) 1 (.behind :: field 0) = none := by decide +kernel
example : afterMove ((relocated true).store 6) 1 (.behind :: field 0) = none := by decide +kernel

private def ownedIndex (q : Storage.Linear.State) (path : Path) (idx := 2) :=
  q.viaOwner product (.assign 4 (.address_of (.element_of (.deref (.copy 3) (.generic 0)) (.copy 2))))
    [(idx,⟨[],.copy⟩),(0,⟨path,.move⟩)] [6]

private def inside := field 1 ++ field 1 ++ .left :: field 2
example : ownedIndex (spilled.put 2) inside =
    some [(2,⟨[],.copy⟩),(3,⟨.behind :: .left :: field 2,.move⟩)] := by decide +kernel
example : ownedIndex (spilled.put 2) inside 4 = none := by decide +kernel
example : ownedIndex (spilled.put 2) (field 1 ++ field 1) = none := by decide +kernel
example : ownedIndex (spilled.put 2) (inside ++ [.behind]) = none := by decide +kernel
example : ownedIndex ((spilled.put 2).forgetHome 6) inside = none := by decide +kernel

-- Only adjacent moves under the same payload can be grouped.
private def rangeEvents : List Borrow.Places.Event :=
  [(0,⟨field 1 ++ elementSlot 2,.move⟩),(0,⟨field 0,.move⟩),
    (0,⟨field 1 ++ elementSlot 3,.move⟩)]
example : ownedMoves 0 3 (field 1) rangeEvents =
    (3,⟨.behind :: elementSlot 2,.move⟩) :: rangeEvents.tail := by decide +kernel
example : ownedMoves 1 3 (field 1) rangeEvents = rangeEvents := by decide +kernel

private def arrayOwner (overlap := false) : Rust.MIR.Function :=
  let outer : Rust.MIR.Ty := if overlap then .borrowUnion [2,2] else .aggregate (.tuple 1) [2]
  ⟨"range",0,#[.bool,.array 0 3,.boxed 1,outer],
    ⟨.Runtime .Optimized,1,none,#[0,3],#[⟨#[],⟨⟨⟨0⟩,0⟩,.Return⟩,false⟩]⟩,#[]⟩

private def rangePlace (stop : Nat) : Miri.MIR.Place :=
  ⟨1,#[.Field 0 2,.Deref,.Subslice 1 stop false]⟩

example : arrayRangeSlots arrayOwner .whole (rangePlace 3) =
    some ((0,field 0 ++ field 1),1,3,0) := by decide +kernel
example : arrayRangeSlots arrayOwner .whole (rangePlace 4) = none := by decide +kernel
example : arrayRangeSlots (arrayOwner true) .whole (rangePlace 3) = none := by decide +kernel

private def releaseField (q : Storage.Linear.State) (k last : Nat) :=
  let p := Place.field_of (.deref (.copy 6) (.generic 0)) 0 k
  q.viaOwner product (.assign 5 (.load p))
    [(0,⟨field 1 ++ field 0,.move⟩),(last,⟨[],.deinit⟩)] [6]

example : releaseField spilled 1 0 = some [(0,⟨field 1,.move⟩)] := by decide +kernel
example : releaseField spilled 0 0 = none := by decide +kernel
example : releaseField spilled 1 1 = none := by decide +kernel
example : releaseField (spilled.forgetHome 6) 1 0 = none := by decide +kernel

-- A load through the inner pointer requires both physical headers,
-- an edge between the two holders and their exact logical paths.
private def chain : References.RegisterTypes :=
  {References.RegisterTypes.empty with
    roots := [7,8]
    cap := fun _ => true
    contents := fun i d => if i == 0 && d == 0 then some (field 1) else none
    owners := [(7,0,[],field 1),(8,0,field 1,field 1)]
    children := fun r d => if r == 7 && d == 0 then some (0,8) else none}

private def headers :=
  ((componentStart 1 [((0,[]),7)]).put 2 (captureLink 0 7)).put 3 (captureLink 0 8)

private def innerMove (q : Storage.Linear.State) (args := chain)
    (path := field 1 ++ field 1) (base := 2) :=
  q.viaOwner args (.assign 4 (.load (.deref (.copy 3) .non_null)))
    [(base,⟨[],.copy⟩),(0,⟨path,.move⟩)]

example : innerMove headers = some [(3,⟨[.behind],.move⟩)] := by decide +kernel
example : innerMove headers {chain with children := fun _ _ => none} = none := by decide +kernel
example : innerMove headers {chain with children := fun _ _ => some (1,8)} = none := by decide +kernel
example : innerMove headers {chain with roots := [7]} = none := by decide +kernel
example : innerMove headers {chain with contents := fun _ _ => none} = none := by decide +kernel
example : innerMove headers (path := field 1 ++ field 0) = none := by decide +kernel
example : innerMove headers (base := 3) = none := by decide +kernel
example : headers.viaOwner chain (.assign 4 (.load (.deref (.copy 3) .non_null)))
    [(0,⟨field 1 ++ field 1,.move⟩)] = none := by decide +kernel
example : innerMove (headers.put 0) = none := by decide +kernel
example : innerMove (headers.put 2) = none := by decide +kernel
example : innerMove (headers.put 3 (captureLink 0 7)) = none := by decide +kernel
example : innerMove (headers.put 3 (erasedLink (some (2,0,field 1 ++ field 1)))) = none := by
  decide +kernel

-- Only the last holder in the chain may supply direct storage.
private def wholeAt (r : Local) : References.RegisterTypes :=
  {chain with nested := fun i d => if i == 0 && d == r then some (true,.scalar .bool) else none}
example : innerMove headers (wholeAt 8) = some [(3,⟨[.behind],.move⟩)] := by decide +kernel
example : innerMove headers (wholeAt 7) = none := by decide +kernel

-- An assignment has two independent positions for payload accesses.
-- At terminators both ordinary operands and diagnostics can name the
-- payload. No unobserved temporary use may survive the fold.
open Miri.MIR in
private def projectedSite (site : Miri.MIR.Place → StatementKind × TerminatorKind)
    (changed := false) (extra := false) (flag := false) : Bool := Id.run do
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let st := Miri.MIR.Statement.mk info
  let owner : Miri.MIR.Place := ⟨1,#[.Deref,.Field 0 1]⟩
  let read := st (.Assign ⟨2,#[]⟩ (.Use (.Copy owner) .No))
  let ptr := st (.Assign ⟨3,#[]⟩ (.Cast .BoxDerefTransmute (.Copy ⟨2,#[.Field 0 4]⟩) 4))
  let (useVal,term) := site ⟨3,#[.Deref]⟩
  let middle := if changed then #[st (.Assign ⟨1,#[]⟩ (.Use (.Move ⟨5,#[]⟩) .No))] else #[]
  let more := if extra then #[st (.PlaceMention ⟨2,#[]⟩)] else #[]
  let between := if flag then
      #[st (.Assign ⟨0,#[]⟩ (.Use (.Constant ⟨⟨0⟩,none,.Val (.Scalar (.Int 0 1)) 0⟩) .Yes))]
    else #[]
  let block := Miri.MIR.BasicBlock.mk
    (#[read] ++ between ++ #[ptr] ++ middle ++ #[st useVal] ++ more) ⟨info,term⟩ false
  let f : Rust.MIR.Function := ⟨"site",0,#[.bool,.boxed 0,.aggregate (.tuple 1) [1],
    .ref .Mut 2,.raw .Mut 0],
    ⟨.Runtime .Optimized,1,none,#[0,3,1,4,0,3],
      #[block,⟨#[],⟨info,.Return⟩,false⟩]⟩,#[]⟩
  let out := Projection.restoreBoxBorrows f
  if changed || extra then return out.body.basicBlocks == f.body.basicBlocks
  let (expected,exit) := site ⟨1,owner.projection.push .Deref⟩
  let header := st (.Assign ⟨3,#[]⟩ (.CopyForDeref ⟨1,owner.projection.push (.Field 0 4)⟩))
  return out.body.basicBlocks[0]? == some ⟨#[st .Nop] ++ between ++ #[header,st expected],⟨info,exit⟩,false⟩

open Miri.MIR in
private def assignSite (p : Miri.MIR.Place) : StatementKind × TerminatorKind :=
  (.Assign p (.Use (.Move ⟨4,#[]⟩) .Yes),.Return)

example : projectedSite assignSite := by decide +kernel
example : projectedSite assignSite (flag := true) := by decide +kernel
example : projectedSite assignSite (flag := true) (extra := true) := by decide +kernel
example : projectedSite assignSite true := by decide +kernel
example : projectedSite assignSite false true := by decide +kernel
example : projectedSite (fun p =>
    (.Assign ⟨0,#[]⟩ (.BinaryOp .Eq (.Copy p) (.Copy ⟨4,#[]⟩)),.Return)) := by decide +kernel
example : projectedSite (fun p => (.Nop,.SwitchInt (.Copy p) ⟨#[],1⟩)) := by decide +kernel
example : projectedSite (fun p => (.Nop,.Drop p 1 .Continue false none)) := by decide +kernel
example : projectedSite (fun p =>
    (.Nop,.Assert (.Copy ⟨4,#[]⟩) true (.Overflow .Add (.Copy p) (.Copy ⟨4,#[]⟩)) 1 .Continue)) := by
  decide +kernel

private def protectedInputs := {References.RegisterTypes.empty with
  contents := fun i d => if i == 0 && d == 8 then some (.behind :: field 1) else none}
private def destination (q : Storage.Linear.State) (name d : Nat) :=
  (q.protectedStore protectedInputs 2 name 0 d (.behind :: field 0)).2

example : destination (start 3) 2 8 = (0,⟨.behind :: field 1 ++ field 0,.write⟩) := by decide +kernel
example : destination ((start 3).put 0) 2 8 = (2,⟨.behind :: field 0,.write⟩) := by decide +kernel
example : destination (start 3) 2 7 = (2,⟨.behind :: field 0,.write⟩) := by decide +kernel
example : destination (start 3) 1 8 = (1,⟨.behind :: field 0,.write⟩) := by decide +kernel

-- An address copy followed by a stack access must still identify
-- the same live home, displacement, logical owner and field.
private def writeThrough (offset owner : Nat) (path : Path) (homes : List Local := [6])
    (initialized := true) :=
  let q := if initialized then (start 1).store 6 else start 1
  let q := q.point 3 ⟨6,offset,.deref (.copy 6) .bool⟩
  let write := Statement.store (.deref (.copy 3) .bool) (.copy 0)
  q.viaOwner .empty write [(3,⟨[],.copy⟩),(owner,⟨path,.write⟩)] homes

example : writeThrough 0 6 [] = some [(3,⟨[.behind],.write⟩)] := by decide +kernel
example : writeThrough 1 6 [] = none := by decide +kernel
example : writeThrough 0 5 [] = none := by decide +kernel
example : writeThrough 0 6 (field 0) = none := by decide +kernel
example : writeThrough 0 6 [] [5] = none := by decide +kernel
example : writeThrough 0 6 [] (initialized := false) = none := by decide +kernel

end Tests.NestedOwners
