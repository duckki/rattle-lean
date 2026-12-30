-- Local: Symbolic pointer headers must have a uniform representation for all substitutions.
import Rust.Proofs.Coverage.RegionInputs
namespace Tests.SymbolicPointers
open Rust Rust.Coverage Rust.Translation Rust.Translation.Import
open Miri.MIR in
private def returning (ts : Array Rust.MIR.Ty) : Rust.MIR.Function :=
  ⟨"returning",0,ts,⟨.Runtime .Optimized,0,none,#[0],
    #[⟨#[],⟨⟨⟨0⟩,0⟩,.Return⟩,false⟩]⟩,#[]⟩
-- A pending call operand may be the pointer header of the object
-- being destroyed. Its pointer representation must hold uniformly.
open Rattle.Language in
private def pendingReceiver (fields : List Ty) (slot := Ty.generic 2) (id := 50)
    (pending := true) (nested := false) (root := 0) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let decl := {sliceRefDef with variants := [fields]}
    let image := {image with declarations := [⟨50,"Header",.type_definition decl⟩]}
    let f : Rattle.Language.Function :=
      ⟨⟨1,[.type_term .non_null,.named_term id []]⟩,[slot],.unit,[],.skip⟩
    let source : Borrow.Places.Path := [.behind,.left]
    let tail : Borrow.Places.Path := if nested then [.behind] else [.left]
    let reads := if pending then [(0,0,source ++ tail)] else []
    (Symbolic.parse (Linked.declarations image) f (Storage.Linear.start 1)
      reads [slot] [.copy 0] [(root,⟨source,.destroy⟩)]).isSome

example : pendingReceiver [.non_null,.usize] := by decide +kernel
example : pendingReceiver [.non_null,.non_null] := by decide +kernel
example : pendingReceiver [] (.generic 1) := by decide +kernel
example : !pendingReceiver [.non_null,.bool] := by decide +kernel
example : !pendingReceiver [.raw_pointer,.usize] := by decide +kernel
example : !pendingReceiver [.non_null,.usize] (.generic 0) := by decide +kernel
example : !pendingReceiver [.non_null,.usize] (id := 51) := by decide +kernel
example : !pendingReceiver [.non_null,.usize] (pending := false) := by decide +kernel
example : !pendingReceiver [.non_null,.usize] (nested := true) := by decide +kernel
example : !pendingReceiver [.non_null,.usize] (root := 1) := by decide +kernel

-- A displacement limit does not make any intervening bytes readable.
-- Loads still need the exact offset and the exact declared type.
open Rattle.Language in
private def addressDemand (read : Bool) (off : Nat) (ty : Ty := .int .u8) :=
  Symbolic.Positions.available [(4,.scalar (.int .u8))]
    (if read then some 1 else none) off (.scalar ty)

example : addressDemand false 0 := by decide +kernel
example : addressDemand false 2 := by decide +kernel
example : addressDemand false 4 .bool := by decide +kernel
example : !addressDemand false 5 := by decide +kernel
example : !addressDemand true 2 := by decide +kernel
example : !addressDemand true 4 .bool := by decide +kernel
example : addressDemand true 4 := by decide +kernel

open Rattle.Language in
private def wholeAndField (loadBoth : Bool) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Header",.type_definition sliceRefDef⟩]}
    let parent := Concrete.instance_of 50 (to_args [])
    let base := Place.deref (.copy 0) (.generic 0)
    let field := Place.field_of base 0 0
    let op := if loadBoth then Rvalue.load else Rvalue.address_of
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.non_null],.unit,[if loadBoth then .generic 0 else .non_null,.non_null],
        .seq (.assign 1 (op base)) (.seq (.assign 2 (op field)) .skip)⟩
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    (Symbolic.Positions.uses f).all (Symbolic.Positions.check frame f)

example : wholeAndField false := by decide +kernel
example : !wholeAndField true := by decide +kernel

-- A header may be loaded through a protected input and copied through
-- a temporary. A later reference must still name the same payload.
open Rust.Storage.Linear Rust.Borrow.Places in
private def ownerLoan (inner : Option Path) (base := 0) (replace := false)
    (second := false) (tail : Path := []) : Bool :=
  let args := {References.RegisterTypes.empty with
    contents := fun i d => if i == 2 && d == 0 then inner else none}
  let q := ((start 1).record 0 [] (.captured base 7)).readAt 0 [.behind] 1
  let q := q.relay 2 1 (0,[.behind])
  let q := if second then q.readAt 0 [] 5 else q
  let q := q.put 3 (erasedLink (q.inspection args 2))
  let q := if replace then q.put 0 (captureLink 0 7) else q
  let path := [.behind] ++ field 1 ++ tail
  (q.projectPointer 3 (.behind :: tail)).any fun (i,p) =>
    let next := q.issue 4 (identityAddress 3) i p (.share 9)
    (next.activation (.call 5 (.function 6 []) [.copy 4]) (0,⟨path,.lend 9⟩)).isSome

open Rust.Borrow.Places
example : ownerLoan (some (field 1)) := by decide +kernel
example : ownerLoan (some (field 1)) (tail := field 2) := by decide +kernel
example : !ownerLoan (some (field 2)) := by decide +kernel
example : !ownerLoan (some (field 1)) (base := 1) := by decide +kernel
example : !ownerLoan (some (field 1)) (replace := true) := by decide +kernel
example : !ownerLoan (some (field 1)) (second := true) := by decide +kernel
example : !ownerLoan none := by decide +kernel
example : !ownerLoan (some []) := by decide +kernel

-- A real load keeps its dereference. Taking the address of a place
-- already identifies the place and consumes no further dereference.
open Rust.Storage.Linear in
private def through (computed : Bool) (extra := false) :=
  let q := start 1
  let q := if computed then q.hold 0 (field 0) 1 (identityAddress 0) (.deref (.copy 0) .unit)
    else q.readAt 0 (field 0) 1
  let q := if extra then q.readAt 0 [] 5 else q
  q.indirectRead 1 (.behind :: field 2) 3

example : through true = some [(3,0,field 0 ++ field 2)] := by decide +kernel
example : through false = some [(3,0,field 0 ++ [.behind] ++ field 2)] := by decide +kernel
example : through false true = none := by decide +kernel

-- A protected pointer can share its owner's name only through the
-- same holder. Holder identifiers and local registers are independent.
open Rattle.Language Rust.Storage.Linear in
private def protectedOwner (slot := 8) (base := 2) (offset := 0) (write := false)
    (exclusive := false) (replaced := false) (suffix := 1) (second := false)
    (address : Option Borrow.Access := none) (variant := 1) :=
  let args := {References.RegisterTypes.empty with
    roots := [8]
    contents := fun r d => if r == base && d == 0 then some (.behind :: field 1) else none
    nested := fun i d => if i == 8 && d == offset then some (exclusive,.scalar .bool) else none}
  let q := ((start 1).put base (captureLink 0 slot)).put 4 (captureLink 8 offset)
  let q := if replaced then q.put base else q
  let q := if second then q.readAt 0 [] 5 else q
  let place := Place.deref (.copy 4) .bool
  let (stmt,a,tail,actual) : Statement × Borrow.Access × Path × Path := match address with
    | some loan =>
      let p := Place.field_of place 1 0
      (Statement.assign 6 (.address_of p),loan,
        List.replicate variant .right ++ field 0,.right :: field 0)
    | none =>
      let op := if write then Statement.store place (.copy 0) else .assign 6 (.load place)
      (op,if write then .write else .copy,[],[])
  let events : List Event := [(base,⟨.behind :: (field suffix ++ tail),a⟩)]
  let expected : List Event := [(4,⟨.behind :: actual,a⟩)]
  q.viaOwner args stmt events == some expected

example : protectedOwner := by decide +kernel
example : protectedOwner (base := 8) := by decide +kernel
example : !protectedOwner (slot := 3) (base := 8) := by decide +kernel
example : !protectedOwner (offset := 1) := by decide +kernel
example : !protectedOwner (write := true) := by decide +kernel
example : protectedOwner (write := true) (exclusive := true) := by decide +kernel
example : !protectedOwner (replaced := true) := by decide +kernel
example : !protectedOwner (suffix := 2) := by decide +kernel
example : !protectedOwner (second := true) := by decide +kernel

example : protectedOwner (address := some (.share 7)) := by decide +kernel
example : protectedOwner (address := some (.lend 8)) := by decide +kernel
example : !protectedOwner (address := some .copy) := by decide +kernel
example : !protectedOwner (address := some (.lend 8)) (variant := 0) := by decide +kernel
example : !protectedOwner (address := some (.share 7)) (replaced := true) := by decide +kernel
example : !protectedOwner (address := some (.lend 8)) (slot := 2) := by decide +kernel

-- A proposed reload needs the same live input and the same type
-- parameter even if the witness gives two parameters equal types.
open Rattle.Language Rust.Storage.Linear in
private def genericReload (dest : Ty) (root := 0) (changed := false)
    (overwritten := false) (holders := [0,1]) (cell := Ty.bool) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let home := Place.deref (.copy 2) .non_null
    let load := Place.deref (.copy 4) (.generic 0)
    let copy := Statement.assign 4 (.operand (.copy 3))
    let code := Body.seq (.store home (.copy 0)) (.seq (.assign 3 (.load home))
      (.seq copy (.seq (.assign 5 (.load load)) .skip)))
    let f : Rattle.Language.Function :=
      ⟨⟨2,[]⟩,[.non_null,.non_null],.unit,[.non_null,.non_null,.raw_pointer,dest],
        .seq (.with_storage 2 .non_null code) .skip⟩
    let D := Linked.declarations image
    let args := {References.RegisterTypes.empty with roots := holders}
    let calls := Symbolic.imports D f args (fun _ => none) Symbolic.noMethods
    let hs := [(2,Ty.non_null)]
    let q := (start 2).spill 2 root (.root root)
    let q := if overwritten then q.store 2 else q
    (Symbolic.readSlot D f calls hs q home 3).any fun first =>
      let q := q.put 3 first.refs
      let q := q.put 4 (q.resultLinks copy)
      let q := if changed then q.put 0 else q
      (Symbolic.readSlot D f calls hs q load 5).isSome &&
        (Symbolic.instantiateWith image f [.scalar cell,.scalar cell]).isSome

example : genericReload (.generic 0) := by decide +kernel
example : genericReload (.generic 0) (cell := .int .u64) := by decide +kernel
example : !genericReload (.generic 1) := by decide +kernel
example : !genericReload (.generic 0) 1 := by decide +kernel
example : !genericReload (.generic 0) (changed := true) := by decide +kernel
example : !genericReload (.generic 0) (overwritten := true) := by decide +kernel
example : !genericReload (.generic 0) (holders := [1]) := by decide +kernel

-- A header read through an intermediate reference names the exact
-- field under that reference, even when the reference has a displacement.
open Rattle.Language Rust.Storage.Linear in
private def borrowedField (part := 1) (declared := 1) (root := 0)
    (replaced : Option Nat := none) (other := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let place := Place.deref (.copy 3) .bool
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.non_null],.unit,[.non_null,.non_null,.raw_pointer],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let args := {References.RegisterTypes.empty with
      contents := fun i d =>
        if d != 0 then none
        else if i == 1 then some (.behind :: field declared ++ field 1)
        else if i == 2 then some (field 1) else none}
    let q := (start 1).point 1 ⟨root,8,.field_of (.deref (.copy root) .unit) 0 1⟩
    let q := q.readAt 1 (.behind :: field part) 2
    let q := if other then q.readAt 0 [] 5 else q
    let q := q.put 3 (erasedLink (q.inspection args 2))
    let q := replaced.elim q fun i => q.put i
    let name := (1,.behind :: field part ++ field 1)
    Linear.addressName frame [] q place [] args == some name &&
      (Linear.address frame args [] q place name.1 name.2).isSome &&
      (Linear.reader frame args [] q place).isNone &&
      (Linear.writer frame args [] q place).isNone

example : borrowedField := by decide +kernel
example : !borrowedField (declared := 2) := by decide +kernel
example : !borrowedField (part := 0) := by decide +kernel
example : !borrowedField (root := 6) := by decide +kernel
example : !borrowedField (replaced := some 0) := by decide +kernel
example : !borrowedField (replaced := some 1) := by decide +kernel
example : !borrowedField (replaced := some 3) := by decide +kernel
example : !borrowedField (other := true) := by decide +kernel

-- Resolving two parameters to the same type in the sample does not
-- permit initializing one through a storage transfer for the other.
open Rattle.Language Rust.Storage.Linear in
private def fillStorage (slot : Ty := .generic 0) (owner := 0)
    (path : Borrow.Places.Path := [.left]) (replaced := false)
    (declared := true) (trail : Trail := [(1,0)]) (same := true) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let D := Linked.declarations image
    let ptr := Place.deref (.copy 1) .unit
    let code := Body.seq (.assign 3 (.address_of ptr))
      (.seq (.store (.deref (.copy 3) slot) (.copy 2)) (.seq (.return (.constant .unit 0)) .skip))
    let f : Rattle.Language.Function :=
      ⟨⟨2,[]⟩,[.raw_pointer,.raw_pointer,.generic 0],.unit,[.raw_pointer],code⟩
    let sig : Symbolic.ResultRules := fun id =>
      if declared && id == 7 then some (.storage (.generic 0) [.left] [(1,0)]) else none
    let supply : List Symbolic.Positions.Supply := [.storage 7 (.generic 0) [.left] [(1,0)]]
    let calls := {Symbolic.Calls.empty D f with
      inputs := fun z => {References.RegisterTypes.empty with returns := Symbolic.publication sig z.frame}
      published := supply}
    let q := (start 3).record 0 [] (.returned 7 0 [(1,0)])
    let q := q.record 1 [] (.returned (if same then 7 else 8) owner trail)
    let q := if replaced then q.put 0 else q
    let events : Linear.Trace := [(1,⟨[],.copy⟩),(2,⟨[],.copy⟩),(0,⟨path,.write⟩)]
    (Symbolic.instantiateWith image f [.scalar .bool,.scalar .bool]).any fun z =>
      (calls.certify z).isSome &&
      (Symbolic.segment D f calls (.terminal D f) 8 [] q events code).isSome

example : fillStorage := by decide +kernel
example : !fillStorage (slot := .generic 1) := by decide +kernel
example : !fillStorage (owner := 1) := by decide +kernel
example : !fillStorage (path := [.right]) := by decide +kernel
example : !fillStorage (replaced := true) := by decide +kernel
example : !fillStorage (declared := false) := by decide +kernel
example : !fillStorage (trail := []) := by decide +kernel
example : !fillStorage (same := false) := by decide +kernel

-- Write through the exclusive payload, then borrow it and read at the
-- derived pointer. Its address must still equal the published pointer.
open Rattle.Language Rust.Storage.Linear in
private def publishedLoan (permission := true) (issuer := 7) (owner := 0)
    (label : Borrow.Places.Path := [.left]) (alias := 0) (offset := 0)
    (replace := false) (store := true) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let D := Linked.declarations image
    let t := Ty.generic 0
    let place := Place.deref (.copy 0) t
    let read := Place.deref (.copy 2) t
    let tail := Body.seq (.assign 3 (.load read)) (.seq (.return (.constant .unit 0)) .skip)
    let code := Body.seq (.store place (.copy 1)) (.seq (.assign 2 (.address_of place)) tail)
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.raw_pointer,t],.unit,[.non_null,t],code⟩
    let sig : Symbolic.ResultRules := fun id => if id == 7 then some (.whole t permission) else none
    let contents := some [Rattle.Typing.Side.left]
    let supply : List Symbolic.Positions.Supply :=
      [.view ⟨⟨0,t,[],place,.write t⟩,0,7,none,permission,contents⟩,
       .view ⟨⟨0,t,[],place,.address⟩,0,7,none,permission,contents⟩,
       .view ⟨⟨2,t,[],read,.read 3⟩,owner,7,none,permission,contents⟩]
    let calls := {Symbolic.Calls.empty D f with
      inputs := fun z => {References.RegisterTypes.empty with
        returns := Symbolic.publication sig z.frame
        contents := fun i _ => if i == 0 then contents else none}
      inspection := fun _ _ => none
      retained := fun _ _ _ => none
      viaOwner := fun _ _ _ _ => none
      published := if store then supply else supply.drop 2}
    let q := (start 2).record 0 [] (.returned issuer 0 [])
    let via := q.point 2 ⟨alias,offset,place⟩
    let via := if replace then via.put 0 else via
    let load : Linear.Trace := [(2,⟨[.behind],.copy⟩),(3,⟨[],.write⟩)]
    let events : Linear.Trace := [(1,⟨[],.copy⟩),(0,⟨label,.write⟩),
      (0,⟨label,.share 12⟩),(2,⟨[],.write⟩)] ++ load
    (Symbolic.instantiateWith image f [.scalar .bool]).any fun z =>
      (calls.certify z).isSome && (Symbolic.segment D f calls (.terminal D f) 10 []
        (if store then q else via) (if store then events else load) (if store then code else tail)).isSome

example : publishedLoan := by decide +kernel
example : !publishedLoan (permission := false) := by decide +kernel
example : !publishedLoan (issuer := 6) := by decide +kernel
example : !publishedLoan (owner := 1) := by decide +kernel
example : !publishedLoan (label := [.right]) := by decide +kernel
example : publishedLoan (permission := false) (store := false) := by decide +kernel
example : !publishedLoan (store := false) (replace := true) := by decide +kernel
example : !publishedLoan (store := false) (offset := 1) := by decide +kernel
example : !publishedLoan (store := false) (alias := 1) := by decide +kernel

-- Replaying the load of a computed address must use the reached field,
-- its symbolic type and the actual index in the current register.
open Rattle.Language Rust.Storage.Linear in
private def indexedRead (idx name : Nat) (elem : Ty := .generic 0)
    (actual : Ty := .bool) (init := true) (pointer := 3) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let D := Linked.declarations image
    let array := Ty.generic 3
    let base := Place.deref (.copy 1) array
    let read := Body.seq (.assign 2 (.operand (.constant .usize idx)))
      (.seq (.assign 3 (.address_of (.element_of base (.copy 2))))
        (.seq (.assign 4 (.load (.deref (.copy pointer) elem)))
          (.seq (.assign 5 (.operand (.copy 4))) (.seq (.return (.constant .unit 0)) .skip))))
    let code := if init then Body.seq (.store base (.copy 0)) read else read
    let f : Rattle.Language.Function :=
      ⟨⟨2,[.const_term 2,.array_term 0 2]⟩,[array],.unit,
        [.non_null,.usize,.non_null,elem,elem],.seq (.with_storage 1 array code) .skip⟩
    let events : Linear.Trace := [(0,⟨.left :: Borrow.Places.field name,.move⟩),(5,⟨[],.write⟩)]
    Symbolic.witnessWith image f [.scalar actual,.scalar actual] &&
      (Symbolic.program D f (.empty _ _) 16 [] (start 1) events f.body).isSome

example : indexedRead 1 1 := by decide +kernel
example : indexedRead 1 1 (actual := .int .u64) := by decide +kernel
example : !indexedRead 1 0 := by decide +kernel
example : !indexedRead 2 2 := by decide +kernel
example : !indexedRead 1 1 (.generic 1) := by decide +kernel
example : !indexedRead 1 1 (init := false) := by decide +kernel
example : !indexedRead 1 1 (pointer := 2) := by decide +kernel

-- Replacing a field in a spilled product needs an initialized home,
-- the selected symbolic field type and the owner's actual access path.
open Rattle.Language Rust.Storage.Linear in
private def replaceField (index := 1) (named := 1) (value := 1) (init := true)
    (left : Ty := .bool) (owner := 0) (write := true) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Pair",.type_definition (tupleDef 2)⟩]}
    let D := Linked.declarations image
    let pair := Ty.generic 2
    let base := Place.deref (.copy 2) pair
    let update := Body.seq (.store (.field_of base 0 index) (.copy 1))
      (.seq (.return (.constant .unit 0)) .skip)
    let code := if init then Body.seq (.store base (.copy 0)) update else update
    let f : Rattle.Language.Function :=
      ⟨⟨2,[.named_term 50 [0,1]]⟩,[pair,.generic value],.unit,[.non_null],
        .seq (.with_storage 2 pair code) .skip⟩
    let events : Linear.Trace := [(1,⟨[],.move⟩),
      (owner,⟨Borrow.Places.field named,if write then .write else .copy⟩)]
    Symbolic.witnessWith image f [.scalar left,.scalar .bool] &&
      (Symbolic.program D f (.empty _ _) 12 [] (start 2) events f.body).isSome

example : replaceField := by decide +kernel
example : replaceField (left := .int .u64) := by decide +kernel
example : replaceField 0 0 0 := by decide +kernel
example : !replaceField 1 0 := by decide +kernel
example : !replaceField 1 1 0 := by decide +kernel
example : !replaceField 2 2 := by decide +kernel
example : !replaceField (init := false) := by decide +kernel
example : !replaceField (owner := 2) := by decide +kernel
example : !replaceField (write := false) := by decide +kernel

-- A spill keeps the input's physical anchor. A field loan through
-- the reloaded pointer must consume the original input path.
open Rattle.Language Rust.Storage.Linear in
private def reloadedLoan (holder := 0) (field := 1) (changed := false)
    (replaced := false) (roots := [0,1]) (left : Ty := .bool) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Pair",.type_definition (tupleDef 2)⟩]}
    let D := Linked.declarations image
    let home := Place.deref (.copy 2) .non_null
    let place := Place.field_of (.deref (.copy 3) (.generic 2)) 0 1
    let use := Body.seq (.assign 4 (.address_of place)) (.seq (.return (.constant .unit 0)) .skip)
    let code := Body.seq (.store home (.copy 0)) (.seq (.assign 3 (.load home)) use)
    let f : Rattle.Language.Function :=
      ⟨⟨2,[.named_term 50 [0,1]]⟩,[.non_null,.non_null],.unit,[.non_null,.non_null,.non_null],
        .seq (.with_storage 2 .non_null code) .skip⟩
    let args := {References.RegisterTypes.empty with roots}
    let calls := Symbolic.imports D f args (fun _ => none) Symbolic.noMethods
    let hs := [(2,Ty.non_null)]
    let spilled := (start 2).spill 2 holder (.root holder)
    let events : Linear.Trace := [(0,⟨.behind :: Borrow.Places.field field,.share 1⟩),(4,⟨[],.write⟩)]
    (Symbolic.readSlot D f calls hs spilled home 3).any fun first =>
      let q := {spilled.put 3 first.refs with pending := [(3,first.root,first.path)]}
      let q := if changed then {q with original := fun _ => false} else q
      let q := if replaced then {q with links := q.install 0 untracked} else q
      (Symbolic.instantiateWith image f [.scalar left,.scalar .bool]).isSome &&
        (Symbolic.segment D f calls (.terminal D f) 8 hs q events use).isSome

example : reloadedLoan := by decide +kernel
example : reloadedLoan (left := .int .u64) := by decide +kernel
example : !reloadedLoan (holder := 1) := by decide +kernel
example : !reloadedLoan (field := 0) := by decide +kernel
example : !reloadedLoan (changed := true) := by decide +kernel
example : !reloadedLoan (replaced := true) := by decide +kernel
example : !reloadedLoan (roots := [1]) := by decide +kernel

-- Opening a pointer stored in an input and calling a provider require
-- separate contracts even when both witnesses happen to resolve to Bool.
open Rattle.Language Rust.Transfers Borrow.Flow in
private def nestedProvider (published := true) (binder := 0) (grant := true)
    (inner := 1) (source := 1) (useOwner := true) (entry := 12) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Pair",.type_definition (tupleDef 2)⟩]}
    let anchor := Place.field_of (.deref (.copy 0) (.generic 3)) 0 0
    let get := Body.seq (.call 5 (.function 12 []) []) (.seq (toBlock 8 1) .skip)
    let openCell := Body.seq (.assign 3 (.load (.deref (.copy 2) (.generic 0))))
      (.seq (.assign 4 (.operand (.copy 3))) get)
    let first := Body.seq (.assign 1 (.load anchor)) (.seq (.assign 2 (.operand (.copy 1))) openCell)
    let ret := Body.seq (.return (.copy 7)) .skip
    let read := Body.seq (.assign 6 (.load (.deref (.copy 5) (.generic 0))))
      (.seq (.assign 7 (.operand (.copy 6))) ret)
    let arms := Arms.arm [0] first (.arm [1] read (.otherwise (.seq .unreachable .skip)))
    let f : Rattle.Language.Function :=
      ⟨⟨2,[.type_term .non_null,.named_term 50 [2,1]]⟩,[.non_null],.generic 0,
        [.non_null,.non_null,.generic 0,.generic 0,.non_null,.generic 0,.generic 0,.int .u32],
        .seq (toBlock 8 0) (.seq (.loop (dispatch 8 arms)) .skip)⟩
    let payload : Event := if useOwner then (0,⟨.behind :: field 0 ++ field source,.copy⟩)
      else (2,⟨[.behind],.copy⟩)
    let s : Source := {
      permissions := fun _ _ => ⟨False,False⟩
      reference := fun i => if i == 0 || i == 5 then some false else none
      outlivesResult := fun _ => False
      accesses := fun _ j => match j with
        | 0 => some ([(0,⟨.behind :: field 0,.copy⟩),(2,⟨[],.write⟩),payload,
          (4,⟨[],.write⟩),(5,⟨[],.write⟩)],[1])
        | 1 => some ([(5,⟨[.behind],.copy⟩),(7,⟨[],.write⟩),(7,⟨[],.move⟩)],[])
        | _ => none }
    let sig : Symbolic.Signatures := fun id => if id == 12 then some ([],.non_null) else none
    let names : Symbolic.PayloadNames := fun i path =>
      if grant && i == 0 && path == .behind :: field 0 then some (field inner) else none
    let rules : Symbolic.ResultRules :=
      fun id => if id == entry then some (.whole (.generic binder) false) else none
    (Symbolic.checkFieldsAt image s f sig 2 Symbolic.noMethods {} [.scalar .bool,.scalar .bool]
      (fun _ => []) [] (if published then some rules else none) names).any fun (a,_) =>
      !a.targets.isEmpty && (!useOwner || !a.payloads.isEmpty)

example : nestedProvider := by decide +kernel
example : nestedProvider (grant := false) (useOwner := false) := by decide +kernel
example : !nestedProvider (published := false) := by decide +kernel
example : !nestedProvider (binder := 1) := by decide +kernel
example : !nestedProvider (grant := false) := by decide +kernel
example : !nestedProvider (inner := 0) := by decide +kernel
example : !nestedProvider (source := 0) := by decide +kernel
example : !nestedProvider (entry := 13) := by decide +kernel

-- Ambiguous alternatives must fail in either order. Equal paths
-- from repeated loads describe one borrowed payload.
open Rattle.Language in
private def borrowedHeaders (indices : List Nat) (inner := field 1) :=
  let captures := indices.map fun k =>
    let place := Place.field_of (.deref (.copy 0) .non_null) 0 k
    (⟨⟨⟨0,.non_null,field k,place,.read 1⟩,0,8⟩,(8,0)⟩ : Symbolic.Capture)
  Symbolic.borrowedPaths 1 (fun _ _ => some inner) captures

example : borrowedHeaders [0,0] = [(0,.behind :: field 0 ++ field 1)] := by decide +kernel
example : borrowedHeaders [0,1] = [] := by decide +kernel
example : borrowedHeaders [1,0] = [] := by decide +kernel
example : borrowedHeaders [0] [] = [] := by decide +kernel
example : borrowedHeaders [0] [.behind] = [] := by decide +kernel

-- A whole option and the address of its payload share one allocation.
-- A separate payload offset can conflict with the required store in
-- a flat cell list. A structured contract needs
-- both the projected position and exclusive permission for replacement.
open Rattle.Language Rust.Storage.Linear in
private def replaceOption (cap := true) (field := 0) (slot := 9)
    (described := true) (t : Ty := .int .u64) : Option (Bool × Bool × Bool) := do
  let image ← (Rust.translate #[returning #[.unit]]).toOption
  let image := {image with declarations := [⟨50,"Option",.type_definition optionDef⟩]}
  let D := Linked.declarations image
  let sum := Ty.generic 1
  let root := Place.deref (.copy 0) sum
  let child := Place.field_of root 1 field
  let body := Body.seq (.assign 2 (.address_of child)) (.seq (.store root (.copy 1)) .skip)
  let f : Rattle.Language.Function := ⟨⟨1,[.named_term 50 [0]]⟩,[.non_null,sum],.unit,[.non_null],body⟩
  let z ← Symbolic.instantiateWith image f [.scalar t]
  let reqs := (Symbolic.cellAccesses D f).map fun r => (⟨r,0,9⟩ : Symbolic.Positions.RequestAt)
  let calls : Symbolic.Calls D f := {
    inputs := fun w => {References.RegisterTypes.empty with
      nested := fun a d =>
        if a == 0 && d == 9 then some (cap,Symbolic.resolve w.frame sum) else none}
    exclusive := fun _ => none
    cells := fun _ => none
    signature := fun _ => none
    declared := by intros; contradiction
    abort := fun _ => none
    methods := fun _ => none
    selected := by intros; contradiction
    requests := if described then reqs else []
    cleanups := [(0,9)]}
  let q := {start 2 with links := fun _ _ => some (.captured 0 slot)}
  let authorized := (calls.certify z).isSome
  return (Symbolic.witnessWith image f [.scalar t], authorized, authorized && (calls.cleanup q 0 []).isSome)

example : replaceOption = some (false,true,true) := by decide +kernel
example : replaceOption (t := .bool) = some (true,true,true) := by decide +kernel
example : replaceOption (cap := false) = some (false,false,false) := by decide +kernel
example : replaceOption (field := 1) = none := by decide +kernel
example : replaceOption (slot := 8) = some (false,true,false) := by decide +kernel
example : replaceOption (described := false) = some (false,true,false) := by decide +kernel

-- The elided cleanup still names an initialized field of the observed
-- variant. The concrete replay and every-substitution replay must agree.
open Rattle.Language Rust.Storage.Linear in
private def cleanupField (tag : Nat) (path := 1) (index := 0) (init := true)
    (trail : Trail := []) (owner := 0) (clear := false) : Option (Bool × Bool) := do
  let image ← (Rust.translate #[returning #[.unit]]).toOption
  let image := {image with declarations := [⟨50,"Option",.type_definition optionDef⟩]}
  let D := Linked.declarations image
  let sum := Ty.generic 1
  let f : Rattle.Language.Function :=
    ⟨⟨1,[.named_term 50 [0]]⟩,[sum],.unit,[.non_null],.skip⟩
  let z ← Symbolic.instantiateWith image f [.scalar .bool]
  let hs := [(1,sum)]
  let p := List.replicate path Rattle.Typing.Side.right ++ Borrow.Places.field index
  let q := if init then (start 1).spill 1 0 (.tagged trail tag) else start 1
  let q := if clear then q.forgetHome 1 else q
  return ((Symbolic.dropMove D f hs q owner p).isSome,
    (Linear.cleanup z.frame .empty (Symbolic.homes hs z) q (owner,⟨p,.move⟩)).isSome)

example : cleanupField 1 = some (true,true) := by decide +kernel
example : cleanupField 0 = some (false,false) := by decide +kernel
example : cleanupField 0 0 = some (false,false) := by decide +kernel
example : cleanupField 2 2 = some (false,false) := by decide +kernel
example : cleanupField 1 1 1 = some (false,false) := by decide +kernel
example : cleanupField 1 (init := false) = some (false,false) := by decide +kernel
example : cleanupField 1 (owner := 2) = some (false,false) := by decide +kernel
example : cleanupField 1 (trail := [(0,0)]) = some (false,false) := by decide +kernel
example : cleanupField 1 (clear := true) = some (false,false) := by decide +kernel

-- Redefining an argument can preserve liveness without preserving its
-- identity. The other argument still requires its original value.
open Rattle.Language Rust.Storage.Linear in
private def reassigned (callee missing changed : Bool) : Bool :=
  let write := if callee then Statement.call 0 (.function 3 []) [.copy 1]
    else .assign 0 (.operand (.copy 1))
  let f : Rattle.Language.Function :=
    ⟨⟨0,[]⟩,[.non_null,.non_null],.unit,[],.seq (.loop (.seq write .skip)) .skip⟩
  let q := start 2
  let plan := Control.stableInputs f q
  let out := {q with original := fun i => i == 1 && !changed, live := fun i => i == 1 || !missing}
  !plan.original 0 && plan.original 1 && !Control.provides [] q out [0,1] &&
    Control.provides [] plan out [0,1]

example : ∀ callee missing changed : Bool, reassigned callee missing changed =
    (!missing && !changed) := by decide +kernel

open Rattle.Language in
private def fixed (component fuel : Nat) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let g : Generics := ⟨1,[.type_term .non_null,.named_term 50 [component],.named_term 51 [2]]⟩
    Symbolic.fixedType (Linked.declarations image) g fuel (.generic 3) matches
      some (.instance_of 51 (.next_arg (.instance_of 50 (.next_arg (.scalar .non_null) .no_args)) .no_args))

-- Parameter zero can have the same shape as a fixed term in one
-- instantiation. That coincidence does not make the type uniform.
example : fixed 1 3 := by decide +kernel
example : !fixed 0 3 := by decide +kernel
example : !fixed 1 2 := by decide +kernel
example : !fixed 2 5 := by decide +kernel

open Rattle.Language Rust.Storage.Linear in
private def reassembled (owner component data : Nat) :=
  let body : Body := .seq (.assign 2 (.extract (.copy 1) 0 1))
    (.seq (.assign 3 (.extract (.copy 1) 0 0))
      (.seq (.assign 4 (.construct (.generic 0) 0 [.copy data,.copy 2])) .skip))
  (unpackSteps (0,[]) 1 body [(1,⟨[],.write⟩),(1,⟨[],.copy⟩),
    (owner,⟨Borrow.Places.field component,.share 7⟩),(4,⟨[],.write⟩)]).map Prod.fst

example : reassembled 0 1 3 = some 4 := by decide +kernel
example : reassembled 1 1 3 = none := by decide +kernel
example : reassembled 0 0 3 = none := by decide +kernel
example : reassembled 0 1 2 = none := by decide +kernel

-- A source loan must refer to the same header as both the data
-- displacement and the remaining length. The offset is in elements.
open Rattle.Language Rust.Storage.Linear in
private def tailView (offset cut : Nat) (minimum := 2) (other := false)
    (path : Borrow.Places.Path := [.behind]) (count := 1) (ty : Ty := .generic 0)
    (elem : Ty := .int .u32) (overwrite := false) (index := 0) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Slice",.type_definition sliceRefDef⟩]}
    let D := Linked.declarations image
    let header := Ty.generic 2
    let body : Body := .seq (.assign 3 (.size_of ty))
      (.seq (.assign 4 (.binary (.mul .wrapping) .usize (.constant .usize offset) (.copy 3)))
      (.seq (.assign 5 (.truncating_cast .usize .isize (.copy 4)))
      (.seq (.assign 6 (.intrinsic .offset [.copy 1,.copy 5]))
      (.seq (.assign 7 (.construct header 0 [.copy 6,.copy 2]))
      (.seq (.return (.copy 7)) .skip)))))
    let f : Rattle.Language.Function :=
      ⟨⟨2,[.named_term 50 []]⟩,[header,.raw_pointer,.usize],header,
        [.usize,.usize,.isize,.raw_pointer,header],body⟩
    (Symbolic.instantiateWith image f [.scalar elem,.scalar elem]).any fun z =>
      let r : Symbolic.RegionInput := ⟨index,.generic 0,false,.fromStart (some count),[offset]⟩
      let calls : Symbolic.Calls D f := {
        inputs := fun w => {References.RegisterTypes.empty with regions := Symbolic.regionInputs [r] w.frame}
        regions := [r]
        model := some z.frame
        exclusive := fun _ => none
        cells := fun _ => none
        signature := fun _ => none
        declared := by intros; contradiction
        abort := fun _ => none
        methods := fun _ => none
        selected := by intros; contradiction}
      let word := unsigned_word D.target
      let q := {start 3 with hidden := (· == 2), pending := [(1,0,Borrow.Places.field 0)], links := fun i p =>
        match i,p with
        | 0,[] => some (.parameter 0 true)
        | 0,[(0,1)] => some (.lower word minimum)
        | 1,[] => some (.same 0 [(0,0)])
        | 2,[] => some (.distance (if other then 1 else 0) [(0,1)] word (.exact cut))
        | _,_ => none}
      let q := if overwrite then q.put 0 else q
      let events : Linear.Trace := [(0,⟨path,.share 1⟩),(7,⟨[],.write⟩),(7,⟨[],.move⟩)]
      (calls.certify z).isSome && (Symbolic.segment D f calls (.terminal D f) 12 [] q events body).isSome

example : tailView 1 1 := by decide +kernel
example : tailView 0 1 (elem := .int .u64) := by decide +kernel
example : tailView 2 2 (path := [.behind,.right]) := by decide +kernel
example : !tailView 0 1 (path := [.behind,.right]) := by decide +kernel
example : !tailView 2 2 (minimum := 1) := by decide +kernel
example : !tailView 2 1 := by decide +kernel
example : !tailView 1 1 (index := 1) := by decide +kernel
example : !tailView 1 1 (ty := .generic 1) := by decide +kernel
example : !tailView 1 1 (other := true) := by decide +kernel
example : !tailView 1 1 (overwrite := true) := by decide +kernel
example : !tailView 1 1 (elem := .unit) := by decide +kernel
example : !tailView (2^63) (2^63) (2^63) (elem := .int .u8) := by decide +kernel

-- An exclusive slice of unknown elements can supply both an individual
-- loan and the remaining elements. Only the input gets the split shape.
open Miri.MIR in
private def patternInput (lo := 1) (back := false) (assign := false)
    (wrong := false) (throughResult := false) : Rust.MIR.Function :=
  let si : SourceInfo := ⟨⟨0⟩,0⟩
  let step := ProjectionElem.ConstantIndex (if back then 1 else 0) 1 back
  let tail := ProjectionElem.Subslice (if back then 0 else lo) (if back then lo else 0) true
  let loan := fun (i k : Nat) (p : ProjectionElem) =>
    Statement.mk si (.Assign ⟨i,#[]⟩ (.Ref .Erased (.Mut .Default) ⟨k,#[.Deref,p]⟩))
  let code := #[loan 2 (if throughResult then 3 else 1) step,loan 3 1 tail]
  let code := if assign then code.push ⟨si,.Assign ⟨1,#[]⟩ (.Use (.Copy ⟨3,#[]⟩) .No)⟩ else code
  ⟨"split",1,#[.unit,.borrowFamily,.slice 1,.ref .Mut 2,.ref .Mut 1],
    ⟨.Runtime .Optimized,1,none,#[0,3,if wrong then 3 else 4,3],
      #[⟨code,⟨si,.Return⟩,false⟩]⟩,#[]⟩

private def preservesElements (back := false) : Bool := Id.run do
  let f := patternInput (back := back)
  let some plan := SliceIndices.inferPattern f | return false
  let some src := fieldsOf f 0 plan | return false
  let some dst := fieldsOf f 3 plan | return false
  return src == [([],true),(.behind :: elementSlot 0 ++ field 1,true),
      (.behind :: .right :: .left :: field 1,true)] &&
    dst == [([],true),(.behind :: .left :: field 1,true)]

example : preservesElements false := by decide +kernel
example : preservesElements true := by decide +kernel
example : (SliceIndices.inferPattern (patternInput (lo := 0))).isNone := by decide +kernel
example : (SliceIndices.inferPattern (patternInput (assign := true))).isNone := by decide +kernel
example : (SliceIndices.inferPattern (patternInput (wrong := true))).isNone := by decide +kernel
example : (SliceIndices.inferPattern (patternInput (throughResult := true))).isNone := by decide +kernel

-- An optimized copy of a mutable slice through a shared parent can
-- supply a header inspection, but no mutable address or escaping copy.
open Miri.MIR in
private def inspectShared (kind : RawPtrKind) (slice := true) (escape := false) : Bool :=
  let si : SourceInfo := ⟨⟨0⟩,0⟩
  let load : Statement := ⟨si,.Assign ⟨2,#[]⟩ (.Use (.Copy ⟨1,#[.Deref]⟩) .No)⟩
  let addr : Statement := ⟨si,.Assign ⟨3,#[]⟩ (.RawPtr kind ⟨2,#[.Deref]⟩)⟩
  let code := if escape then #[load,addr,⟨si,.Assign ⟨0,#[]⟩ (.Use (.Move ⟨2,#[]⟩) .No)⟩]
    else #[load,addr]
  let m : Rust.MIR.Function :=
    ⟨"inspect",0,#[.bool,if slice then .slice 0 else .bool,.ref .Mut 1,.ref .Not 2,
      .raw .Not 1,.ref .Not 1],⟨.Runtime .Optimized,1,none,#[2,3,2,4],
      #[⟨code,⟨si,.Return⟩,false⟩]⟩,#[]⟩
  (sharedTemporaries m).body.locals[2]? == some 5

example : inspectShared .FakeForPtrMetadata := by decide +kernel
example : !inspectShared .Mut := by decide +kernel
example : !inspectShared .FakeForPtrMetadata (slice := false) := by decide +kernel
example : !inspectShared .FakeForPtrMetadata (escape := true) := by decide +kernel

-- A lower bound and a relative index refer to the exact same value,
-- even when reloaded into a new local. A subslice only reuses the
-- region contract and must never inherit the bound by identity.
open Rust.Storage.Linear in
private def exactReload (key := 7) (original := true) (live := true)
    (changed := false) (relative := false) : Bool :=
  let len := [(0,1)]
  let src := (start (if live then 3 else 2)).record 2 [] (.parameter 7 true)
  let src := src.record 1 [] (.parameter key original)
  let src := if relative then src.record 0 [] (.distance 2 len .u64 (.atLeast 1))
    else src.record 2 len (.lower .u64 1)
  let src := if changed then src.put 2 else src
  (Symbolic.Numeric.transport src [0,1,2] 1 len).isSome

example : exactReload 7 := by decide +kernel
example : exactReload 7 (relative := true) := by decide +kernel
example : !exactReload 6 := by decide +kernel
example : !exactReload 7 false := by decide +kernel
example : !exactReload 7 (changed := true) := by decide +kernel
example : !exactReload 7 (live := false) (relative := true) := by decide +kernel

-- A reload may retain the selected result component. A second store
-- must invalidate the association with the old stack slot.
open Rust.Storage.Linear in
private def savedCall (owner := 4) (replace := false) (index := 0) (root := 4) : Bool := Id.run do
  let q := (start 0).record 2 [] (.returned 7 2 [(1,0)])
  let o := (Symbolic.savedRoot q 2).1
  let slot := q.saveAs 4 o
  let .saved fields _ := slot.memory.entry 4 | return false
  let args := {Rust.References.RegisterTypes.empty with
    contents := fun i _ => if i == owner then some (Borrow.Places.field 1) else none}
  let refs := slot.fromSlot args 4 0 4 [] (fields.atPart [])
  let read := slot.put 6 refs
  let out := if replace then read.store 4 else read
  let p := Rattle.Language.Place.field_of (.deref (.copy 6) .bool) 0 0
  let src := Borrow.Places.field 1 ++ Borrow.Places.field index
  let moved := out.payloadAddress args p [(6,⟨[],.copy⟩),(root,⟨src,.move⟩)]
  return out.storedName 6 [] == some (4,Borrow.Places.field 1) &&
    moved == some [(6,⟨.behind :: Borrow.Places.field 0,.move⟩)]

example : savedCall := by decide +kernel
example : !savedCall 3 := by decide +kernel
example : !savedCall (index := 1) := by decide +kernel
example : !savedCall (root := 3) := by decide +kernel
example : !savedCall (replace := true) := by decide +kernel

open Rust.Storage.Linear in
example : (Symbolic.savedRoot ((start 0).record 2 [] (.address ⟨4,0,.deref (.copy 4) .bool⟩)) 2).1.avoids 4 :=
  by decide +kernel

-- A tag on one option does not initialize the payload of another.
-- Even a store back to the same pointer ends the observation.
open Rattle.Language Rust.Storage.Linear in
private def selectedRead (seen := 1) (branch := 1) (root := 0) (interrupt := false)
    (fieldIndex := 0) (selector := 2) : Bool := (do
  let image ← (Rust.translate #[returning #[.unit]]).toOption
  let image := {image with declarations := [⟨50,"Option",.type_definition optionDef⟩]}
  let D := Linked.declarations image
  let sum := Ty.generic 1
  let place := Place.deref (.copy root) sum
  let part := Place.field_of place 1 fieldIndex
  let load := Body.seq (.assign 4 (.load part)) .skip
  let take := if interrupt then Body.seq (.store place (.copy 3)) load else load
  let tail := Body.seq (.switch (.copy selector) (.arm [branch] take (.otherwise .skip))) .skip
  let body := Body.seq (.assign 2 (.variant_at (.deref (.copy 0) sum))) tail
  let f : Rattle.Language.Function :=
    ⟨⟨1,[.named_term 50 [0]]⟩,[.non_null,.non_null],.unit,[.int .u32,sum,.generic 0],body⟩
  let z ← Symbolic.instantiateWith image f [.scalar .bool]
  let (_,_,path) ← Symbolic.Positions.name part
  let calls := {Symbolic.Calls.empty D f with caseReads := [⟨part,4,root,sum,path⟩]}
  let _ ← calls.certify z
  let q := (start 2).observeValue 2 seen
  let step := Symbolic.readPlan D f calls [] 0 sum (.tagged [] seen) 4 q [] tail
  return step.resume.1.pending.lookup 4 == some (0,Rattle.Typing.Side.behind :: path)).getD false

example : selectedRead := by decide +kernel
example : !selectedRead (seen := 0) (branch := 0) := by decide +kernel
example : !selectedRead (root := 1) := by decide +kernel
example : !selectedRead (interrupt := true) := by decide +kernel
example : !selectedRead (fieldIndex := 1) := by decide +kernel
example : !selectedRead (selector := 1) := by decide +kernel

end Tests.SymbolicPointers
