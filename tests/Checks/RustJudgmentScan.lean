-- Local: Kernel regression checks for inferred Rattle judgment premises.
import Checks.RustJoinedStores
import Checks.RustLoanReplacement
import Checks.RustAddressBindings
import Checks.RustAllocations
import Checks.RustStorageAliases
import Checks.RustProductLoans
import Checks.RustNestedOwners
import Checks.RustScopes
import Checks.RustGuardedViews
import Checks.RustScopedDispatch
import Checks.RustEnumLiterals
import Checks.RustCallbacks
import Checks.RustReceiverChains
import Checks.RustSubregions
import Checks.RustFloating
import Checks.RustSharedMarkers
import Checks.RustRegionEnds
import Checks.RustMarkerResults
import Checks.RustSymbolicPointers
import Checks.RustUnionMembers
import Checks.RustConstantArguments
import Checks.RustByteViews
import Checks.RustFamilyRows
import Checks.RustWidePointers
import Checks.RustMovedChoices
import Checks.RustSavedVariants
import Rust.Proofs.Coverage.RangePlan
import Rust.Proofs.Coverage.ScalarInputs
import Rust.Proofs.Coverage.SourceRows
import Rust.Proofs.Coverage.GraphReplay
import Rust.Tools.RattleImport
import Rust.Tools.IndexReplay

namespace Tests.JudgmentScan
open Rust Rust.Coverage Rust.Translation Rust.Translation.Import

example : Scan.suggestedWord "4_usize" = some 4 := by decide +kernel
example : Scan.suggestedWord "65_usize" = none := by decide +kernel
example : Scan.suggestedWord "4_isize" = none := by decide +kernel
example : Scan.suggestedWord "_usize" = none := by decide +kernel

namespace Batches

def pending := [true,true,true,true,true]
def empty : List Bool := []
rattle_batches uneven := pending [2, 5]
rattle_batches overestimate := pending [3, 9]
rattle_batches noRows := empty [2, 0]
example : pending.all id = true := uneven
example : pending.all id = true := overestimate
example : empty.all id = true := noRows
example : (pending.drop 4).isEmpty = false := by decide +kernel
example : ((([true,true,false,true].drop 2).take 2).all id) = false := by decide +kernel

-- Two projected rows can refer to the same block. Moving the gap
-- preserves the compact table but changes the row that supplied it.
open Rust.Tools.Import

private def site (ty : Nat) : Option (Nat × Obligation) :=
  some (7,⟨some ty,[],[],[],[],[],[],none⟩)

private def effects : EffectRows := [site 1,none,site 2]

private def compareTable (rows : EffectRows) := (compareEffects effects rows).all id

example : compareTable effects := by decide +kernel
example : !compareTable [none,site 1,site 2] := by decide +kernel
example : !compareTable [site 2,none,site 1] := by decide +kernel
example : !compareTable [site 1,none,site 0] := by decide +kernel
example : !compareTable [site 1,none] := by decide +kernel
example : !compareTable (effects ++ [none]) := by decide +kernel

-- Scoped calls and both outcome rows share an owner. The first
-- successful answer wins, including when an earlier slot is empty.
private def scopedAnswers : List (Nat × Option Nat) :=
  [(7,none),(8,some 4),(7,some 1),(7,some 2),(9,none)]

example : siteLookup scopedAnswers 7 = some 1 := by decide +kernel
example : siteLookup scopedAnswers 8 = some 4 := by decide +kernel
example : siteLookup scopedAnswers 9 = none := by decide +kernel
example : siteLookup scopedAnswers 0 = none := by decide +kernel
example : siteLookup scopedAnswers 7 =
    (((scopedAnswers.map siteAnswer).filterMap id).toArray.find? (·.1 == 7)).map Prod.snd :=
  siteLookup_eq _ _

end Batches

section
open Rust.Storage.Linear

private def pairHeader (src dst addr info : Nat) (metadata := 4) (field := 1) :
    Rattle.Language.Body :=
  .seq (.assign metadata (.extract (.copy src) 0 field))
    (.seq (.assign dst (.construct (.generic 0) 0 [.copy addr,.copy info])) .skip)

example : headerCopy 3 1 2 (pairHeader 1 2 3 4) := by decide +kernel
example : !headerCopy 3 1 2 (pairHeader 0 2 3 4) := by decide +kernel
example : !headerCopy 3 1 2 (pairHeader 1 0 3 4) := by decide +kernel
example : !headerCopy 3 1 2 (pairHeader 1 2 4 3) := by decide +kernel
example : !headerCopy 3 1 2 (pairHeader 1 2 3 3 3) := by decide +kernel
example : !headerCopy 3 1 2 (pairHeader 1 2 3 1 1) := by decide +kernel
example : !headerCopy 3 1 2 (pairHeader 1 2 3 4 4 0) := by decide +kernel

-- A destructor receiver must be a pending pointer within the consumed
-- object. Following another pointer would require separate permission.
private def receiver (ptr pending : Bool) (i : Nat) :=
  (Linear.operandUse ptr pending (0,[.behind,.left]) (i,⟨[.behind,.left],.destroy⟩)).isSome
example : receiver true true 0 := by decide +kernel
example : !receiver true true 1 := by decide +kernel
example : !receiver false true 0 := by decide +kernel

private def receiverField (extra : Borrow.Places.Path) :=
  (Linear.operandUse true true (0,[.behind,.left] ++ extra) (0,⟨[.behind,.left],.destroy⟩)).isSome

example : receiverField [.right,.left,.left] := by decide +kernel
example : !receiverField [.left,.behind,.right] := by decide +kernel
example : (Linear.operandUse true true (0,[.behind,.right])
  (0,⟨[.behind,.left],.destroy⟩)).isNone := by decide +kernel
example : !receiver true false 0 := by decide +kernel

-- A register reloaded from the same protected field may implement
-- a write through an earlier binding. Stale and pending names cannot.
private def repeatedPointer (origin offset : Nat) (stale := false) (pending := false) : Bool :=
  let slot : Borrow.Places.Path := [.behind,.left]
  let q := {start 4 with
    original := fun i => i == 0 && !stale
    links := fun i => if i == 2 then captureLink 0 8
      else if i == 3 then captureLink origin offset else untracked
    pending := (3,0,slot) :: (if pending then [(2,0,slot)] else [])}
  q.storeAccess 3 [.behind,.right] == ([],(2,⟨[.behind,.right],.write⟩))

example : repeatedPointer 0 8 := by decide +kernel
example : !repeatedPointer 0 9 := by decide +kernel
example : !repeatedPointer 1 8 := by decide +kernel
example : !repeatedPointer 0 8 true := by decide +kernel
example : !repeatedPointer 0 8 false true := by decide +kernel

private def capturedCleanup (exclusive : Bool) (off : Nat) : Bool :=
  let q := {start 2 with links := fun _ => captureLink 0 off}
  let args := {References.RegisterTypes.one 0 true [] with
    nested := fun i d => if i == 0 && d == 8 then some (exclusive,.scalar .bool) else none}
  q.exclusiveCell args 1 []

example : capturedCleanup true 8 := by decide +kernel
example : !capturedCleanup false 8 := by decide +kernel
example : !capturedCleanup true 9 := by decide +kernel

private def viewCleanup (cap : Bool) (d : Nat) (path : Borrow.Places.Path)
    (nested := false) (visible := true) : Bool :=
  let q := {start 2 with links := fun _ => captureLink 0 d}
  let args := {References.RegisterTypes.one 3 cap [] with
    nested := fun _ _ => if nested then some (false,.scalar .bool) else none
    views := fun _ => if visible then [⟨0,.scalar .bool,none,[],[]⟩] else []}
  q.exclusiveCell args 1 path

example : viewCleanup true 3 [.left] := by decide +kernel
example : !viewCleanup false 3 [.left] := by decide +kernel
example : !viewCleanup true 2 [.left] := by decide +kernel
example : !viewCleanup true 3 [] := by decide +kernel
example : !viewCleanup true 3 [.left] true := by decide +kernel
example : !viewCleanup true 3 [.left] false false := by decide +kernel

-- An owned component may implement part of a move, provided that
-- the pending operand stays in the same object.
private def moving (pending : Bool) (path : Borrow.Places.Path) :=
  (Linear.operandUse true pending (0,path) (0,⟨[.left],.move⟩)).isSome
example : moving true [.left,.left] := by decide +kernel
example : !moving false [.left,.left] := by decide +kernel
example : !moving true [.right,.left] := by decide +kernel
example : !moving true [.left,.behind] := by decide +kernel
example : (Linear.tagUse 2 [] .inspect []).any (·.1.isEmpty) := by decide +kernel
example : (Linear.tagUse 2 [] .move []).any (·.1 == [(2,⟨[],.move⟩)]) := by decide +kernel
example : (Linear.tagUse 2 [] .write []).isNone := by decide +kernel

-- A product field works for any initialized home. A sum payload
-- needs positive evidence for this variant of this allocation.
example : Symbolic.Positions.allows [] .value := by decide +kernel
example : Symbolic.Positions.allows [([],1)] (.selected 1) := by decide +kernel
example : !Symbolic.Positions.allows [([],1)] (.selected 0) := by decide +kernel
example : !Symbolic.Positions.allows [([],1)] .value := by decide +kernel

private def nestedTags : List Symbolic.Positions.Tag := [([],1), ([(1,0)],0)]

example : Symbolic.Positions.allows nestedTags (.tags nestedTags.reverse) := by decide +kernel
example : !Symbolic.Positions.allows nestedTags (.selected 1) := by decide +kernel
example : !Symbolic.Positions.allows nestedTags (.tagged [(1,0)] 0) := by decide +kernel
example : !Symbolic.Positions.allows nestedTags (.tags [([],1), ([(1,1)],0)]) := by decide +kernel

-- The work list stores only reachable rows. A changed predecessor
-- narrows the register set, and a pending row is queued exactly once.
private def offered := Control.join ⟨[],[]⟩ 100000 [1,2,3]
example : (Control.join offered 100000 [1,3]).rows = [(100000,[1,3])] := by decide +kernel
example : (Control.join offered 100000 [1,3]).pending = [100000] := by decide +kernel
example : (Control.join {offered with pending := []} 100000 [1,2,3,4]).pending = [] :=
  by decide +kernel

-- A join can forget a value. It cannot manufacture an initialized slot
-- or change which source local owns the allocation.
private def slot : Rust.Storage.Homes := [(0,0,.scalar .bool)]

example : Control.provides slot (start 0) ((start 0).spill 0 0) [] := by decide +kernel
example : !Control.provides slot (start 0) (start 0) [0] := by decide +kernel
example : !Control.provides slot (start 0) ((start 0).spill 0 2) [] := by decide +kernel

private def pointerHome : Rust.Storage.Homes := [(2,2,.scalar .non_null)]
private def savedRoot := (start 2).spill 2 0 (.root 0)
example : Control.provides pointerHome savedRoot savedRoot [0] := by decide +kernel
example : !Control.provides pointerHome savedRoot (savedRoot.forgetHome 2) [0] := by decide +kernel
example : !Control.provides pointerHome savedRoot ((start 2).spill 2 0 (.root 1)) [0] :=
  by decide +kernel
example : !Control.provides pointerHome savedRoot (savedRoot.put 0) [0] := by decide +kernel
example : Control.provides pointerHome savedRoot (savedRoot.forgetHome 2) [] := by decide +kernel

-- A product spill carries a separate identity for each field. A
-- register-dependent equality does not survive arbitrary assignments.
private def storedFields : SavedLinks :=
  [([(0,0)], .captured 0 4), ([(0,1),(0,0)], .captured 0 5)]
private def productArg := ((start 1).record 0 [(0,0)] (.captured 0 4)).record 0
  [(0,1),(0,0)] (.captured 0 5)
private def savedFields := productArg.spillAs 2 0 (.saved storedFields)
example : productArg.records 0 storedFields := by decide +kernel
example : ¬ productArg.records 0 [([(0,0)], .captured 0 5)] := by decide +kernel
example : ¬ ((start 1).record 0 [] (.same 1 [])).records 0 [([], .same 1 [])] :=
  by decide +kernel
example : ¬ ((start 1).record 0 [] (.address (identityAddress 1))).records 0
    [([], .address (identityAddress 1))] := by decide +kernel
example : storedFields.atPart [(0,1)] [(0,0)] = some (.captured 0 5) := by decide +kernel
example : storedFields.atPart [(0,1)] [] = none := by decide +kernel
example : storedFields.atPart [(0,0)] [] = some (.captured 0 4) := by decide +kernel
example : Control.provides pointerHome savedFields savedFields [0] := by decide +kernel
example : !Control.provides pointerHome savedFields (savedFields.store 2) [0] := by decide +kernel
example : !Control.provides pointerHome savedFields
    (productArg.spillAs 2 0 (.saved [([(0,0)], .captured 0 4)])) [0] := by decide +kernel
example : Control.provides pointerHome savedFields (savedFields.store 2) [] := by decide +kernel

-- A stack address can be recorded only against its protected pointer
-- register. A later allocation must not reinterpret an old record.
private def twoHomes : Rust.Storage.Homes := [(3,3,.scalar .non_null)] ++ pointerHome
private def addressFields : SavedLinks := [([], .address (identityAddress 2))]
private def addressArg := (start 1).record 0 [] (.address (identityAddress 2))
private def savedAddress := addressArg.saveAs 3 (.saved addressFields)
example : addressArg.records 0 addressFields twoHomes := by decide +kernel
example : ¬ addressArg.records 0 addressFields [(2,4,.scalar .non_null)] := by decide +kernel
example : ¬ addressArg.records 0 addressFields [(4,2,.scalar .non_null)] := by decide +kernel
example : !savedAddress.clearFor 2 twoHomes := by decide +kernel
example : savedAddress.clearFor 4 twoHomes := by decide +kernel
example : (savedAddress.store 3).clearFor 2 twoHomes := by decide +kernel
example : Control.provides twoHomes savedAddress savedAddress [3] := by decide +kernel
example : !Control.provides twoHomes savedAddress (savedAddress.store 3) [3] := by decide +kernel

-- Finding a store proposes the contents of a live slot. Even a
-- syntactically unique store has to be checked on each predecessor.
private def functionPlan (again : Bool) :=
  let d : Rattle.Language.Declarations :=
    ⟨Rattle.Language.x86_64,⟨1⟩,fun _ => none,fun _ => none,0,fun _ => none⟩
  let st := Rattle.Language.Statement.store (.deref (.copy 2) .non_null) (.copy 0)
  let fn : Rattle.Language.Function :=
    ⟨⟨0,[]⟩,[.non_null],.unit,[.unit,.non_null],.seq st (if again then .seq st .skip else .skip)⟩
  Control.anticipated d pointerHome (start 1) fn [((0,[]),.functions [4])]

private def savedFunction (id : Nat) :=
  (start 1).saveAs 2 (.saved [([],.functions [id])])

example : Control.provides pointerHome (functionPlan false) (savedFunction 4) [2] := by decide +kernel
example : !Control.provides pointerHome (functionPlan false) (savedFunction 5) [2] := by decide +kernel
example : !Control.provides pointerHome (functionPlan false) (start 1) [2] := by decide +kernel
example : Control.provides pointerHome (functionPlan false) (start 1) [] := by decide +kernel
example : Control.provides pointerHome (functionPlan true) (savedFunction 5) [2] := by decide +kernel

-- A test can constrain the component from which its operand came.
-- Replacing the owner or the operand invalidates that connection.
private def testedPair := (((start 1).extract 0 0 1 0 [] true).tested (.copy 1) true)
example : testedPair.agrees 1 (.bool true) := by decide +kernel
example : !testedPair.agrees 1 (.bool false) := by decide +kernel
example : (testedPair.put 0).agrees 1 (.bool false) := by decide +kernel
example : (testedPair.put 1).agrees 1 (.bool false) := by decide +kernel
example : !((start 1).tested (.copy 0) false).agrees 0 (.bool true) := by decide +kernel

private def branchFacts (bits : List Bool) : Control.Facts :=
  { rows := [(0,[0])], hints := {}, tags := fun _ => [], homeTags := fun _ => [],
    choices := fun _ => bits.map fun b => ([((0,[(0,0)]),.literal (.bool b))],[]) }

example : Control.supplies [] (start 1) testedPair (branchFacts [false,true]) 0 :=
  by decide +kernel
example : !Control.supplies [] (start 1) testedPair (branchFacts [false]) 0 :=
  by decide +kernel
example : !Control.supplies [] (start 1) (start 1) (branchFacts [false,true]) 0 :=
  by decide +kernel
example : !Control.supplies [] (start 1) testedPair (branchFacts []) 0 :=
  by decide +kernel

-- Keep a different supporting register on each branch. The edge
-- must supply both the address and a live base with the right contract.
private def sourceAddress (root : Nat) : Alias :=
  ⟨root,0,.deref (.copy root) .bool⟩

private def branchOrigin (root entry : Nat) : Control.Links :=
  [((0,[]),.address (sourceAddress root)),((root,[]),.projected entry [])]

private def projectedBranches : Control.Facts :=
  {branchFacts [] with hints := {trackOrigins := true}
                       choices := fun _ => [(branchOrigin 1 21,[]),(branchOrigin 2 22,[])]}

private def supportedAddress (root entry : Nat) :=
  (((start 0).put root).record root [] (.returned entry root)).point 0 (sourceAddress root)

example : Control.supplies [] (start 0) (supportedAddress 1 21) projectedBranches 0 :=
  by decide +kernel
example : Control.supplies [] (start 0) (supportedAddress 2 22) projectedBranches 0 :=
  by decide +kernel
example : !Control.supplies [] (start 0) (supportedAddress 1 22) projectedBranches 0 :=
  by decide +kernel
example : !Control.supplies [] (start 0) ((supportedAddress 1 21).put 1) projectedBranches 0 :=
  by decide +kernel
example : !Control.supplies [] (start 0) ((start 0).point 0 (sourceAddress 1)) projectedBranches 0 :=
  by decide +kernel

-- Two proof rows for a single dispatcher arm execute the same
-- conditional. A repeated test requires a second runtime arm.
open Rattle.Language in
private def branchArms : Arms :=
  let go := fun k => Body.seq (.assign 2 (.operand (.constant (.int .u32) k))) .skip
  let test := fun i => Body.seq (.cond (.copy i) (go 1) (go 2)) .skip
  .arm [0] (test 0) (.arm [1] (test 0) (.otherwise (test 1)))

example : (Control.repeatedTests branchArms [0,0,2,2]).isEmpty := by decide +kernel
example : (Control.repeatedTests branchArms [0,0,1,1,2]).map Prod.fst = [0,1] :=
  by decide +kernel

-- A known allocation does not make a reloaded pointer the address of
-- its own storage. Only an explicit address calculation cancels a deref.
private def reloadedAlias : Rust.Storage.Linear.State :=
  {(start 4).put 5 (addressLink (identityAddress 2)) with pending := [(5,3,[])]}

private def computedAlias :=
  (start 4).hold 3 [] 5 (identityAddress 2) (.deref (.copy 2) .bool)

example : reloadedAlias.alias 5 = computedAlias.alias 5 := by decide +kernel
example : reloadedAlias.projectPointer 5 [.behind,.left] = some (3,[.behind,.left]) :=
  by decide +kernel
example : computedAlias.projectPointer 5 [.behind,.left] = some (3,[.left]) :=
  by decide +kernel
example : (computedAlias.relay 6 5 (3,[])).projectPointer 6 [.behind] = some (3,[]) :=
  by decide +kernel
example : (reloadedAlias.relay 6 5 (3,[])).projectPointer 6 [.behind] = some (3,[.behind]) :=
  by decide +kernel
example : (computedAlias.put 5 (addressLink (identityAddress 2))).placeAlias 5 = none :=
  by decide +kernel
example : (reloadedAlias.storeAccess 5 [.behind]).1 ≠ [] := by decide +kernel
example : (computedAlias.storeAccess 5 [.behind]).1 = [] := by decide +kernel

-- An internal offset can finish address calculation before cleanup.
-- It leaves every destruction event to be checked separately.
private def rangeAlias :=
  (start 4).hold 3 [.behind,.left] 5 (identityAddress 2) (.deref (.copy 2) .bool)

example : rangeAlias.shiftEvents 5 [(3,⟨[.behind,.left,.left],.destroy⟩)] =
    some [(3,⟨[.behind,.left,.left],.destroy⟩)] := by decide +kernel
example : rangeAlias.shiftEvents 5 [(3,⟨[.behind,.right],.destroy⟩)] = none := by decide +kernel
example : rangeAlias.shiftEvents 5 [(2,⟨[.behind,.left],.destroy⟩)] = none := by decide +kernel
example : rangeAlias.shiftEvents 5 [(3,⟨[.behind,.left],.write⟩)] = none := by decide +kernel
example : reloadedAlias.shiftEvents 5 [(3,⟨[.behind],.destroy⟩)] = none := by decide +kernel

-- A tag observation consumes the exact pending address. A pointer
-- loaded from storage or a second pending access cannot be skipped.
example : computedAlias.observedPlace 5 [.behind,.left] = some (3,[.left]) := by decide +kernel
example : computedAlias.observedPlace 5 [.left] = none := by decide +kernel
example : computedAlias.observedPlace 4 [.behind] = none := by decide +kernel
example : reloadedAlias.observedPlace 5 [.behind] = none := by decide +kernel
example : {computedAlias with pending := [(5,3,[]),(4,2,[])]}.observedPlace 5 [.behind] = none :=
  by decide +kernel

-- A store through a saved pointer must retain the additional dereference.
-- The pointer, its home and source name must agree at the write.
private def currentReload := reloadedAlias.saveAs 3 (.saved addressFields)
example : currentReload.storeAccess 5 [.behind,.left] =
    ([],(3,⟨[.behind,.left],.write⟩)) := by decide +kernel
example : ((currentReload.forgetHome 3).storeAccess 5 [.behind]).1 ≠ [] := by decide +kernel
example : ((currentReload.spillAs 3 0 (.saved addressFields)).storeAccess 5 [.behind]).1 ≠ [] :=
  by decide +kernel
example : ((currentReload.saveAs 3 (.saved [([], .address (identityAddress 1))])).storeAccess
    5 [.behind]).1 ≠ [] := by decide +kernel
example : ((currentReload.saveAs 3 (.saved [([(0,0)], .address (identityAddress 2))])).storeAccess
    5 [.behind]).1 ≠ [] := by decide +kernel
example : ({currentReload with pending := [(5,3,[]),(6,1,[])]}.storeAccess 5 [.behind]).1 =
    [(6,1,[])] := by decide +kernel

-- A branch can weaken the index domain at a join but must account for
-- every possible incoming value, with its original integer type.
private def boundedIndex := (start 1).note 0 (some [.int .u8 (.pos 1)])
example : Control.provides [] (start 1) boundedIndex [0] [] [] [(0,Results.below .u8 3)] :=
  by decide +kernel
example : !Control.provides [] (start 1) boundedIndex [0] [] [] [(0,Results.below .u8 1)] :=
  by decide +kernel
example : !Control.provides [] (start 1) boundedIndex [0] [] [] [(0,Results.below .u16 3)] :=
  by decide +kernel
example : !Control.provides [] (start 1) (boundedIndex.put 0) [0] [] [] [(0,Results.below .u8 3)] :=
  by decide +kernel

-- A known Boolean survives writes to other registers. Overwriting that
-- Boolean without a new prediction makes both arms necessary again.
private def flagged := ((start 0).put 2).note 2 (some [.bool true])
example : (flagged.put 3).takes 2 true := by decide +kernel
example : ¬ (flagged.put 3).takes 2 false := by decide +kernel
example : (flagged.put 2).takes 2 false := by decide +kernel
example : (flagged.put 2).takes 2 true := by decide +kernel
example : Control.provides [] (start 0) flagged [2] [(2,true)] := by decide +kernel
example : !Control.provides [] (start 0) flagged [2] [(2,false)] := by decide +kernel
example : !Control.provides [] (start 0) flagged [] [(2,true)] := by decide +kernel
example : !Control.provides [] (start 0) (flagged.put 2) [2] [(2,true)] := by decide +kernel

-- Preserving a pointer also preserves its base. A pointer into a stack
-- home remains anchored by its allocation, even when its value is forgotten.
private def atZero : Alias := ⟨0,0,.deref (.copy 0) .bool⟩
private def points : Control.Links := [((1,[]),.address atZero)]
private def pointing := (start 1).point 1 atZero
example : Control.provides [] (start 1) pointing [0,1] [] points := by decide +kernel
example : !Control.provides [] (start 1) pointing [1] [] points := by decide +kernel
example : !Control.provides [] (start 1) (pointing.put 0) [1] [] points := by decide +kernel
example : Control.provides slot (start 0) ((start 0).point 1 atZero) [1] [] points :=
  by decide +kernel

end

private def returning (ts : Array Rust.MIR.Ty) : Rust.MIR.Function :=
  ⟨"returning",0,ts,⟨.Runtime .Optimized,0,none,#[0],
    #[⟨#[],⟨⟨⟨0⟩,0⟩,.Return⟩,false⟩]⟩,#[]⟩

open Miri.MIR in
private def unusedMarkers (use : StatementKind) (last : TerminatorKind := .Return) : Bool :=
  let f := returning #[.unit,.int .usize,.array 1 2]
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let block : BasicBlock := ⟨#[⟨info,.StorageLive 1⟩,⟨info,use⟩],⟨info,last⟩,false⟩
  let endBlock : BasicBlock := ⟨#[⟨info,.StorageDead 1⟩],⟨info,.Return⟩,true⟩
  let m := {f with body := {f.body with locals := #[0,1,2], basicBlocks := #[block,endBlock]}}
  (Translation.Storage.managed (promotePrivateStorage m).body).isEmpty

example : unusedMarkers .Nop := by decide +kernel
example : !unusedMarkers (.PlaceMention ⟨2,#[.Index 1]⟩) := by decide +kernel
example : !unusedMarkers (.Assign ⟨1,#[]⟩ (.Use (.Copy ⟨2,#[.Index 1]⟩) .No)) := by decide +kernel
example : !unusedMarkers .Nop (.Drop ⟨1,#[]⟩ 1 .Unreachable false none) := by decide +kernel

open Miri.MIR in
private def privateLocal (operations : List StatementKind) (last : TerminatorKind := .Return)
    (after : List StatementKind := [.StorageDead 1]) : Bool :=
  let f := returning #[.unit,.bool,.array 1 1]
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let block := fun (xs : List StatementKind) (t : TerminatorKind) =>
    BasicBlock.mk (xs.toArray.map fun k => ⟨info,k⟩) ⟨info,t⟩ false
  let blocks := #[block operations last,block after .Return]
  let m := {f with body := {f.body with locals := #[0,1,2],basicBlocks := blocks}}
  (Translation.Storage.managed (promotePrivateStorage m).body).isEmpty

open Miri.MIR in
private def localWrite (dst src : Nat) (move := false) : StatementKind :=
  .Assign ⟨dst,#[]⟩ (.Use (if move then .Move ⟨src,#[]⟩ else .Copy ⟨src,#[]⟩) .No)

-- Each block must initialize its own value. It may then read it by
-- value before moving it once. A single escape preserves all markers.
example : privateLocal [.StorageLive 1,localWrite 1 0,localWrite 0 1,localWrite 0 1 true] :=
    by decide +kernel
example : privateLocal [.StorageLive 1,localWrite 1 0,.StorageDead 1] := by decide +kernel
example : !privateLocal [.StorageLive 1,localWrite 0 1,localWrite 1 0] := by decide +kernel
example : !privateLocal [.StorageLive 1,localWrite 1 0,.StorageDead 1,localWrite 0 1] := by decide +kernel
example : !privateLocal [.StorageLive 1,localWrite 1 0,localWrite 0 1 true,localWrite 0 1] :=
    by decide +kernel
example : !privateLocal [.StorageLive 1,localWrite 1 0] (.Goto 1 #[]) [localWrite 0 1] :=
    by decide +kernel
example : !privateLocal [.StorageLive 1,localWrite 1 0,.Assign ⟨0,#[]⟩ (.Ref .Erased .Shared ⟨1,#[]⟩)] :=
    by decide +kernel
example : !privateLocal [.StorageLive 1,localWrite 1 0,.Assign ⟨0,#[]⟩ (.RawPtr .Const ⟨1,#[]⟩)] :=
    by decide +kernel
example : !privateLocal [.StorageLive 1,localWrite 1 0] (.Drop ⟨1,#[]⟩ 1 .Unreachable false none) :=
    by decide +kernel

open Miri.MIR in
private def returnedLoan (throughInput : Bool) :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let place : Place := ⟨1,if throughInput then #[.Deref] else #[]⟩
  let localLoan := StatementKind.Assign ⟨2,#[]⟩ (.Ref .Erased (.Mut .Default) place)
  let ret := StatementKind.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨2,#[.Deref]⟩) .No)
  let block : BasicBlock := ⟨#[⟨info,localLoan⟩,⟨info,ret⟩],⟨info,.Return⟩,false⟩
  let m := returning #[.bool,.ref .Mut 0,.ref .Mut 1]
  let arg := if throughInput then 2 else 1
  let m := {m with body := ⟨.Runtime .Optimized,1,none,#[1,arg,2],#[block]⟩}
  let root : LinkedRoot := ⟨#[m],#[m],#[#[]],#[0],{}⟩
  (sourceEvents m {} 0).map fun (xs,_) =>
    (xs.any (fun e => e matches (2,⟨[.behind,.behind],.lend 2⟩)),
     root.lower.toOption.bind fun f => Scan.pathBounds false root (fun _ _ => (false,true)) f 1 (fun _ => False))

-- The final copy is a reborrow in both cases. Only a loan through
-- the input may escape, and its lender must outlive the result.
example : returnedLoan true = some (true,some [0]) := by decide +kernel
example : returnedLoan false = some (true,none) := by decide +kernel

private def check (m : Rust.MIR.Function) : Bool :=
  let root : LinkedRoot := ⟨#[m],#[m],#[#[]],#[0],{}⟩
  let p : Modes := fun _ _ => (false,false)
  (Rust.translate root.crate).toOption.any fun out =>
    root.lower.toOption.any fun f =>
      let s := (Scan.ResultBounds.project root p (fun _ => False)).bind (some f)
      Scan.typing out m s f && Scan.checkBorrow root p f 1

-- A unique empty product can be assembled recursively, with no Copy
-- permission. An empty array does not require an inhabited element type.
example : check (returning #[.aggregate (.tuple 2) [1,2],.array 2 3,
    .aggregate (.adt "Empty" [0]) []]) := by decide +kernel
example : check (returning #[.array 1 0,.aggregate .never []]) := by decide +kernel

-- Refuse to materialize a nonempty scalar, an uninhabited result, an enum
-- with two choices, or a product with a non-singleton field.
example : !check (returning #[.bool]) := by decide +kernel
example : !check (returning #[.aggregate .never []]) := by decide +kernel
example : !check (returning #[.aggregate (.adt "Choice" [0,0]) []]) := by decide +kernel
example : !check (returning #[.aggregate (.tuple 1) [1],.array 2 1,.bool]) := by decide +kernel

-- The payload can come after the pointer in the source type table.
-- Only an owner or a reference supplies the non-null invariant here.
private def dataPointers : Option (List Rattle.Language.Ty) := do
  let m := returning #[.unit,.boxed 4,.raw .Mut 4,.ref .Mut 4,.bool]
  let f := {m with body := {m.body with locals := #[0,1,2,3], argumentCount := 3}}
  let root : LinkedRoot := ⟨#[f],#[f],#[#[]],#[0],{}⟩
  return (← root.lower.toOption).parameters

example : dataPointers = some [.non_null,.raw_pointer,.non_null] := by decide +kernel

-- A nested unsized tail contributes metadata to a pointer. The wrapper
-- itself still has no by-value representation.
private def tailPointer (fields : List Nat) (arg : Nat := 1) (raw := false) :=
  let ptr : Rust.MIR.Ty := if raw then .raw .Mut 2 else .ref .Not 2
  let m := returning #[.unit,ptr,.aggregate (.adt "Outer" [2]) fields,
    .aggregate (.adt "Inner" [1]) [4],.slice 5,.bool]
  let f := {m with body := {m.body with locals := #[0,arg], argumentCount := 1}}
  (Rust.translate #[f]).toOption.bind fun out => do
    let root : LinkedRoot := ⟨#[f],#[f],#[#[]],#[0],{}⟩
    let target ← root.lower.toOption
    let [t] := target.parameters | none
    let vs := Symbolic.variants (Linked.declarations out) target.generics t
    return vs.map (List.map (List.map (Symbolic.normalize target.generics)))

example : tailPointer [5,3] = some (some [[.non_null,.usize]]) := by decide +kernel
example : tailPointer [5,3] 1 true = some (some [[.raw_pointer,.usize]]) := by decide +kernel
example : tailPointer [5,3] 2 = none := by decide +kernel
example : tailPointer [3,5] = none := by decide +kernel
example : tailPointer [5,2] = none := by decide +kernel

-- The evaluator uses the current values of the fields, including a
-- mix of constant and copied operands. An unknown operand blocks it.
open Rattle.Language Rust.Storage.Linear in
private def assembledPair (known : Bool) :=
  (Rust.translate #[returning #[.unit]]).toOption.bind fun image => do
    let pair := Concrete.instance_of 50 (to_args [.scalar (.int .i8),.scalar (.int .i8)])
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.int .i8],.unit,[],.skip⟩
    let frame := Linked.frame image f [some pair] (.scalar .unit)
    let q := (start 1).note 0 (if known then some [.int .i8 (.pos 4)] else none)
    let v ← Results.exactValue frame q (.construct (.generic 0) 0 [.constant (.int .i8) 3,.copy 0])
    return follow (some v.val) [(0,1)]

example : assembledPair true = some (some (.int .i8 (.pos 4))) := by decide +kernel
example : assembledPair false = none := by decide +kernel

open Rattle.Language Rust.Storage.Linear in
private def choicesOfField :=
  (start 1).note 0 (some [
    .aggregate (.instance_of 50 (to_args [])) 0 (to_values [.bool true,.bool false]),
    .aggregate (.instance_of 50 (to_args [])) 1 (to_values [.bool false]),
    .aggregate (.instance_of 50 (to_args [])) 0 (to_values [.bool false,.bool true])])

example : (choicesOfField.extract 0 1 2).possible 2 = some [.bool false,.bool true] :=
  by decide +kernel
example : ((choicesOfField.extract 0 0 2 1).put 0).possible 2 = some [.bool false] :=
  by decide +kernel
example : ((choicesOfField.extract 0 0 2 1).put 2).possible 2 = none := by decide +kernel
example : ((choicesOfField.put 0).extract 0 1 2).possible 2 = none := by decide +kernel
example : (choicesOfField.extract 0 1 2 1).possible 2 = some [] := by decide +kernel

open Miri.MIR in
private def elidedInput (t : Rust.MIR.Ty) (extra : Array StatementKind)
    (last : TerminatorKind) : Rust.MIR.Function :=
  let f := returning #[.unit,t,.ref .Not 1]
  let use := StatementKind.Assign ⟨2,#[]⟩ (.Ref .Erased .Shared ⟨1,#[]⟩)
  let code := (extra.push use).map (Statement.mk ⟨⟨0⟩,0⟩)
  let bb : BasicBlock := ⟨code,⟨⟨⟨0⟩,0⟩,last⟩,false⟩
  {f with body := {f.body with locals := #[0,1,2], basicBlocks := #[bb]}}

open Miri.MIR in
private def elidedUse (t : Rust.MIR.Ty) (extra : Array StatementKind := #[])
    (last : TerminatorKind := .Return) : Rust.MIR.Function × BorrowInfo :=
  materializeLocals (elidedInput t extra last)
    {reborrows := [1], activations := [(1,0)], regions := {lasting := [1]},
     moved := fun bb n => bb == 0 && n == 1}

private def sizeOfEntry (p : Rust.MIR.Function × BorrowInfo) :=
  p.1.body.basicBlocks[0]?.map (·.statements.size)

private def emptyProduct := Rust.MIR.Ty.aggregate (.adt "Empty" [0]) []

-- Direct batches reuse an expanded source only after comparing it
-- with the original item, including the shifted event offsets.
private def elidedItem : OpenItem :=
  let m := elidedInput emptyProduct #[] .Return
  {name := m.name, definition := 0, dropBody := false,
   types := m.types.map fun t => {display := "field", function := none, shape? := some t}
   constants := #[], storage := #[], spans := #[⟨"returning",0,0⟩], scopes := 1, body := m.body}

private def expanded : Rust.Tools.Import.Prepared :=
  ⟨(elidedUse emptyProduct).1,[],.whole,none,none⟩

example : Rust.Tools.Import.originalSource elidedItem = some (expanded.restore elidedItem) :=
  by rattle_refl

example (bb n : Nat) : (expanded.restore elidedItem).2.moved bb n = false := rfl

-- An inserted prefix cannot turn the old move at zero into a move
-- of the new definition, even when subtraction truncates to zero.
example : let m := shiftedMove (· == 0) 2
          !m 0 && !m 1 && m 2 && !m 3 := by decide +kernel

-- The reconstructed value adds one definition before the borrow, and
-- previous evidence still refers to the same statements and events.
example : sizeOfEntry (elidedUse emptyProduct) = some 2 := by decide +kernel
example : let info := (elidedUse emptyProduct).2
          info.reborrows == [2] && info.activations == [(2,0)] &&
          info.regions.lasting == [2] && info.moved 0 2 && !info.moved 0 1 := by decide +kernel
example : sizeOfEntry (elidedUse .bool) = some 1 := by decide +kernel

-- Only the representation test substitutes unit for marker fields.
-- The source route must still declare their original paths inactive.
open Miri.MIR in
private def markerProduct (other : Rust.MIR.Ty) : Option (Nat × Nat) := do
  let original := elidedInput (.aggregate (.adt "Wrapper" [2]) [3,4]) #[] .Return
  let src := {original with types := (original.types.push .borrowMarker).push other}
  let (m,info) := materializeLocals src {}
  let st ← (← m.body.basicBlocks[0]?).statements[0]?
  let .Assign p v := st.kind | none
  let [(_,r)] ← assignment m info 0 0 p v | none
  guard (m.types[3]? == some .borrowMarker && r.constants.isEmpty && r.links.isEmpty)
  return (r.dest.1,r.inactive.length)

example : markerProduct .unit = some (1,1) := by decide +kernel
example : markerProduct .borrowMarker = some (1,2) := by decide +kernel
example : markerProduct (.ref .Not 0) = none := by decide +kernel
example : markerProduct .bool = none := by decide +kernel
example : sizeOfEntry (elidedUse emptyProduct #[.StorageLive 1]) = some 2 :=
  by decide +kernel
example : sizeOfEntry
    (elidedUse emptyProduct #[.Assign ⟨1,#[]⟩ (.Use (.Move ⟨1,#[]⟩) .No)]) = some 2 :=
  by decide +kernel

example : sizeOfEntry (elidedUse emptyProduct #[] (.Goto 0 #[])) = some 1 := by decide +kernel

-- The local has no storage markers or definitions and only appears
-- at consuming drops. Re-entering the loop needs another definition.
open Miri.MIR in
private def repeatedDrop (t : Rust.MIR.Ty) (extra : Array StatementKind := #[])
    (replace := false) (tamper := false) : Bool × Bool :=
  let f := returning #[.unit,t]
  let site : SourceInfo := ⟨⟨0⟩,0⟩
  let block := fun (xs : Array StatementKind) (term : TerminatorKind) =>
    BasicBlock.mk (xs.map (Statement.mk site)) ⟨site,term⟩ false
  let again := block #[] (.Drop ⟨1,#[]⟩ 1 .Continue false none)
  let blocks := #[block (extra.push .Nop) (.Goto 1 #[]),
    block #[.Nop] (.Drop ⟨1,#[]⟩ 2 .Continue replace none),
    again,
    block #[.Nop] .Return]
  let source := {f with body := {f.body with locals := #[0,1],basicBlocks := blocks}}
  let item : OpenItem := {
    name := "dropped", definition := 0, dropBody := false,
    types := #[], constants := #[], storage := #[], spans := #[], scopes := 1, body := source.body}
  let (out,info) := materializeLocals source
    {reborrows := [1,2,3], activations := [(2,3)], regions := {lasting := [3]},
     moved := fun bb i => bb ≤ 3 && i == 0}
  let m := if tamper then {out with body := {out.body with
    basicBlocks := out.body.basicBlocks.set! 2 again}} else out
  (renewedDrop item m 1,
    out.body.basicBlocks.map (·.statements.size) == #[1,2,1,1] &&
    info.reborrows == [1,3,5] && info.activations == [(3,3)] && info.regions.lasting == [5] &&
    info.moved 0 0 && info.moved 1 1 && !info.moved 1 0 && info.moved 3 0)

example : repeatedDrop emptyProduct = (true,true) := by decide +kernel
example : (repeatedDrop emptyProduct (replace := true)).1 = false := by decide +kernel
example : (repeatedDrop emptyProduct (tamper := true)).1 = false := by decide +kernel
example : (repeatedDrop emptyProduct #[.StorageLive 1]).1 = false := by decide +kernel
example : (repeatedDrop emptyProduct #[.PlaceMention ⟨1,#[]⟩]).1 = false := by decide +kernel
example : (repeatedDrop .bool).1 = false := by decide +kernel

private def referenceEntry (pointer cell : Rust.MIR.Ty) (clear := false)
    (returningArm := false) : Option Bool := do
  let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
  let stop : Miri.MIR.BasicBlock := ⟨#[],⟨info,.Unreachable⟩,false⟩
  let blocks := if returningArm then #[stop,⟨#[],⟨info,.Return⟩,false⟩] else #[stop]
  let f : OpenItem := {
    name := "reference", definition := 1, dropBody := false
    types := #[{display := "()",function := none,shape? := some .unit},
      {display := "pointer",function := none,shape? := some pointer},
      {display := "cell",function := none,shape? := some cell}]
    constants := #[], storage := #[], spans := #[⟨"reference",0,0⟩]
    scopes := 1, body := ⟨.Runtime .Optimized,1,none,#[0,1],blocks⟩ }
  let doc : OpenDocument := ⟨"test","test","test",#[f]⟩
  let c ← (doc.caller 0).toOption
  let m ← c.root.crate[0]?
  let s := (Scan.ResultBounds.project c.root (projectedModes f m) (fun _ => False)).bind (some c.target)
  return Scan.callerCheck (if clear then {c with emptyReferents := []} else c) m s

example : referenceEntry (.ref .Not 2) (.aggregate .never []) = some true := by decide +kernel
example : referenceEntry (.ref .Mut 2) (.aggregate .never []) = some true := by decide +kernel
example : referenceEntry (.ref .Not 2) (.aggregate .never []) true = some false := by decide +kernel
example : referenceEntry (.ref .Not 2) (.aggregate .never []) false true = some false := by decide +kernel
example : referenceEntry (.raw .Not 2) (.aggregate .never []) = some false := by decide +kernel
example : referenceEntry (.ref .Not 2) .bool = some false := by decide +kernel
example : referenceEntry (.ref .Not 2) (.array 0 0) = some false := by decide +kernel

-- A static conflict is evidence about a declaration, never inferred
-- from the unreachable instruction. A proper subset may suffice.
example : !(StaticDomain.blocked {}) := by decide +kernel
example : !(StaticDomain.blocked ⟨[0,1],[[],[0,2]]⟩) := by decide +kernel
example : StaticDomain.blocked ⟨[0,1,2],[[0,3],[2,0]]⟩ := by decide +kernel

private def domainCheck (evidence : Option (Array String × Array Nat)) : Option Bool := do
  let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
  let stop : Miri.MIR.BasicBlock := ⟨#[],⟨info,.Unreachable⟩,false⟩
  let f : OpenItem := {
    name := "domain", definition := 1, dropBody := false
    types := #[{display := "()",function := none,shape? := some .unit}]
    constants := #[], storage := #[], spans := #[⟨"domain",0,0⟩]
    clauseConflict? := evidence
    scopes := 1, body := ⟨.Runtime .Optimized,0,none,#[0],#[stop]⟩ }
  f.check.toOption
  let doc : OpenDocument := ⟨"test","test","test",#[f]⟩
  let c ← (doc.caller 0).toOption
  let m ← c.root.crate[0]?
  let s := (Scan.ResultBounds.project c.root (projectedModes f m) (fun _ => False)).bind (some c.target)
  return Linked.qualifiedCheck c.image c.target s

example : domainCheck none = some false := by decide +kernel
example : domainCheck (some (#["A","B","C"],#[1,2])) = some true := by decide +kernel
example : domainCheck (some (#["A"],#[])) = none := by decide +kernel
example : domainCheck (some (#["A"],#[0,0])) = none := by decide +kernel
example : domainCheck (some (#["A"],#[1])) = none := by decide +kernel
example : domainCheck (some (#[""],#[0])) = none := by decide +kernel

private def unreachableWith (arg : Rust.MIR.Ty) : Bool :=
  let f := returning #[.unit,arg,.aggregate .never []]
  let bb : Miri.MIR.BasicBlock := ⟨#[],⟨⟨⟨0⟩,0⟩,.Unreachable⟩,false⟩
  check {f with body := {f.body with argumentCount := 1, locals := #[0,1], basicBlocks := #[bb]}}

-- An initialized argument of an empty sum contradicts entry. An
-- inhabited argument leaves the unreachable instruction unproved.
example : unreachableWith (.aggregate .never []) := by decide +kernel
example : unreachableWith (.aggregate (.tuple 2) [0,2]) := by decide +kernel
example : unreachableWith (.aggregate .result [2,2]) := by decide +kernel
example : unreachableWith (.array 2 2) := by decide +kernel
example : !unreachableWith .bool := by decide +kernel
example : !unreachableWith (.aggregate .option [0]) := by decide +kernel
example : !unreachableWith (.aggregate .result [2,0]) := by decide +kernel
example : !unreachableWith (.array 2 0) := by decide +kernel

open Miri.MIR in
private def zeroSized (ts : Array Rust.MIR.Ty) : Bool :=
  let m := returning ts
  let st : Statement :=
    ⟨⟨⟨0⟩,0⟩,.Assign ⟨0,#[]⟩ (.Use (.Constant ⟨⟨0⟩,none,.Val .ZeroSized 0⟩) .No)⟩
  let bb : BasicBlock := ⟨#[st],⟨⟨⟨0⟩,0⟩,.Return⟩,false⟩
  (Rust.translate #[{m with body := {m.body with basicBlocks := #[bb]}}]).isOk

-- Materialize all fields of a unique zero-sized value. A scalar field or
-- a second possible variant prevents choosing the value from its type.
example : zeroSized #[.aggregate (.tuple 1) [1],.aggregate (.adt "Empty" [0]) []] :=
  by decide +kernel
example : zeroSized #[.aggregate .option [1],.aggregate (.adt "Never" []) []] :=
  by decide +kernel
example : !zeroSized #[.aggregate (.tuple 1) [1],.bool] := by decide +kernel
example : !zeroSized #[.aggregate .option [1],.unit] := by decide +kernel
example : zeroSized #[.aggregate .result [1,2],.aggregate .never [],.unit] := by decide +kernel
example : !zeroSized #[.aggregate .result [1,1],.aggregate .never []] := by decide +kernel
example : uniqueVariant (returning #[.unit,.aggregate .never []]) .result [1,0] =
    some (1,[0]) := by decide +kernel

-- Constructor elimination follows required fields through products,
-- nonempty arrays and nested sums. One surviving inner case suffices
-- to rule out reconstruction of an outer Option.
private def canRecoverNone (t : Rust.MIR.Ty) : Bool :=
  let f := returning #[.aggregate .option [1],t,.aggregate .never [],.unit,
    .aggregate (.adt "Wrap" [1]) [2]]
  singleton f 6 0 && uniqueVariant f .option [1] == some (0,[])

example : canRecoverNone (.aggregate (.tuple 2) [3,4]) := by decide +kernel
example : canRecoverNone (.aggregate .result [4,2]) := by decide +kernel
example : canRecoverNone (.array 4 3) := by decide +kernel
example : !canRecoverNone (.array 4 0) := by decide +kernel
example : !canRecoverNone (.aggregate .result [4,3]) := by decide +kernel
example : !canRecoverNone (.aggregate .option [4]) := by decide +kernel
example : !canRecoverNone (.aggregate (.tuple 2) [4]) := by decide +kernel
example : !canRecoverNone (.aggregate (.tuple 1) [12]) := by decide +kernel
example : !canRecoverNone (.aggregate (.tuple 1) [1]) := by decide +kernel
example : !canRecoverNone (.raw .Not 4) := by decide +kernel
example : !canRecoverNone (.maybeUninit 4) := by decide +kernel
example : !canRecoverNone (.borrowUnion [4]) := by decide +kernel
example : !canRecoverNone (.aggregate (.frame 0 0 []) [4]) := by decide +kernel
example : uniqueVariant (returning #[.unit,.aggregate .never [],.array 1 1]) .result [2,0] =
    some (1,[0]) := by decide +kernel
example : !emptyType (returning #[.aggregate .never []]) 0 0 := by decide +kernel

-- Distinct slots can represent the same normalized field. Keep
-- array lengths and the full pointer signatures, including mutability.
private def normalizedFields := returning #[
  .unit,.unit,.bool,.array 0 2,.array 1 2,.array 1 3,.array 2 2,
  .boxed 0,.boxed 0,.boxed 1,.fnPtr [0] 2,.fnPtr [0] 2,.fnPtr [1] 2,.fnPtr [0] 1,
  .ref .Not 3,.ref .Not 4,.ref .Not 5,.ref .Mut 4,.raw .Not 4]

private def equivalentField := Rust.TypedBody.Emit.sameField normalizedFields 3
private def equivalentView := Rust.TypedBody.Emit.sameSharedView normalizedFields
example : equivalentField 3 4 := by decide +kernel
example : !equivalentField 3 5 := by decide +kernel
example : !equivalentField 3 6 := by decide +kernel
example : equivalentField 7 8 := by decide +kernel
example : !equivalentField 7 9 := by decide +kernel
example : equivalentField 10 11 := by decide +kernel
example : !equivalentField 10 12 := by decide +kernel
example : !equivalentField 10 13 := by decide +kernel
example : equivalentView 14 15 := by decide +kernel
example : !equivalentView 14 16 := by decide +kernel
example : !equivalentView 14 17 := by decide +kernel
example : !equivalentView 14 18 := by decide +kernel

private def fields := returning #[.bool,.ref .Not 0,.ref .Not 0,.ref .Mut 0,
  .aggregate (.adt "A" [1]) [1],.aggregate (.adt "A" [1]) [2],
  .aggregate (.adt "B" [1]) [2]]
example : Rust.TypedBody.Emit.sameField fields 2 4 5 := by decide +kernel
example : !Rust.TypedBody.Emit.sameField fields 2 4 6 := by decide +kernel
example : !Rust.TypedBody.Emit.sameField fields 2 1 3 := by decide +kernel

open Miri.MIR in
private def twoCalls (kind : Mutability) : Rust.MIR.Function :=
  let arg : SpannedOperand := ⟨⟨0⟩,.Copy ⟨1,#[]⟩⟩
  let call (j k : Nat) :=
    TerminatorKind.Call (.Constant ⟨⟨0⟩,none,.Val .ZeroSized 2⟩)
      #[arg] ⟨j,#[]⟩ (some k) .Continue .Normal ⟨0⟩
  let atCall : SourceInfo := ⟨⟨0⟩,0⟩
  let block := fun op => BasicBlock.mk #[] ⟨atCall,op⟩ false
  ⟨"twice",0,#[.bool,.ref kind 0,.fnDef (.direct 7 [])],
    ⟨.Runtime .Optimized,1,none,#[0,1,0],
      #[block (call 2 1),block (call 0 2),block .Return]⟩,#[]⟩

-- Only the first call needs the original mutable argument again.
example : receiverLoans (twoCalls .Mut) = [(0,0)] := by decide +kernel
example : receiverLoans (twoCalls .Not) = [] := by decide +kernel
example : (prepareReceivers (twoCalls .Mut) {}).toOption.any fun (m,e) =>
    m.body.locals.size == 4 && e.callReborrows == [(0,0)] &&
    (m.body.basicBlocks[0]?.any fun b => b.statements[0]?.any fun s =>
      s.kind matches .Assign ⟨3,#[]⟩ (.Use (.Copy ⟨1,#[]⟩) .No)) := by decide +kernel

open Miri.MIR in
private def projectedReceiver (kind : Mutability) (source dest : Nat) : Bool :=
  let ptr := Rust.MIR.Ty.ref kind 0
  let atSite : SourceInfo := ⟨⟨0⟩,0⟩
  let st := StatementKind.Assign ⟨dest,#[]⟩ (.Use (.Copy ⟨source,#[.Field 0 1]⟩) .Yes)
  let b : BasicBlock := ⟨#[⟨atSite,st⟩],⟨atSite,.Return⟩,false⟩
  let m : Rust.MIR.Function :=
    ⟨"projected",0,#[.bool,ptr,.aggregate (.tuple 1) [1]],
      ⟨.Runtime .Optimized,1,none,#[1,2,1,2],#[b]⟩,#[]⟩
  let info := BorrowInfo.consumeFinalUses {} m (some (fun _ _ => true))
  info.reborrows == [1] && (phasePlan m info 0).any fun (projected,_) =>
    projected.body.basicBlocks[0]?.any fun block => block.statements[0]?.any fun s =>
      s.kind matches .Assign ⟨2,#[]⟩ (.Ref _ (.Mut _) ⟨1,#[.Field 0 1,.Deref]⟩)

-- A retagged field copy can create a loan into a temporary only.
example : projectedReceiver .Mut 1 2 := by decide +kernel
example : !projectedReceiver .Mut 1 0 := by decide +kernel
example : !projectedReceiver .Mut 3 2 := by decide +kernel
example : !projectedReceiver .Not 1 2 := by decide +kernel

open Miri.MIR in
private def sharedTemp (parent : Rust.MIR.Ty) (use : StatementKind) (declared := true) : Bool :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let load := StatementKind.Assign ⟨2,#[]⟩ (.Use (.Copy ⟨1,#[.Deref]⟩) .No)
  let b : BasicBlock := ⟨#[⟨info,load⟩,⟨info,use⟩],⟨info,.Return⟩,false⟩
  let ts : Array Rust.MIR.Ty := #[.unit,.bool,.ref .Mut 1,parent]
  let m : Rust.MIR.Function :=
    ⟨"nested",0,if declared then ts.push (.ref .Not 1) else ts,
      ⟨.Runtime .Optimized,1,none,#[0,3,2,if declared then 4 else 1],#[b]⟩,#[]⟩
  let projected := sharedTemporaries m
  projected.types == ts.push (.ref .Not 1) && projected.body.locals[2]? == some 4 &&
    projected.body.basicBlocks[0]?.any fun bb => bb.statements[0]?.any fun s =>
      s.kind matches .Assign ⟨2,#[]⟩ (.Ref _ .Shared ⟨1,#[.Deref,.Deref]⟩)

-- Project a read-only reborrow only if the parent grants it and all
-- uses agree. A write through the child, an escape or redefinition fails.
example : sharedTemp (.ref .Not 2) (.Assign ⟨3,#[]⟩ (.Ref .Erased .Shared ⟨2,#[.Deref]⟩)) :=
  by decide +kernel
example : sharedTemp (.ref .Not 2) (.Assign ⟨3,#[]⟩ (.Discriminant ⟨2,#[.Deref]⟩)) false :=
  by decide +kernel
example : !sharedTemp (.ref .Not 2) (.Assign ⟨3,#[]⟩ (.Discriminant ⟨2,#[]⟩)) false :=
  by decide +kernel
example : !sharedTemp (.raw .Not 2) (.Assign ⟨3,#[]⟩ (.Ref .Erased .Shared ⟨2,#[.Deref]⟩)) :=
  by decide +kernel
example : !sharedTemp (.ref .Not 2) (.Assign ⟨3,#[]⟩ (.Ref .Erased (.Mut .Default) ⟨2,#[.Deref]⟩)) :=
  by decide +kernel
example : !sharedTemp (.ref .Not 2) (.Assign ⟨3,#[]⟩ (.Use (.Move ⟨2,#[]⟩) .No)) :=
  by decide +kernel
example : !sharedTemp (.ref .Not 2) (.Assign ⟨2,#[]⟩ (.Use (.Copy ⟨1,#[.Deref]⟩) .No)) :=
  by decide +kernel

-- With no pre-existing shared type, the projection can describe a
-- read but must still reject a write or a second definition.
example : sharedTemp (.ref .Not 2)
    (.Assign ⟨3,#[]⟩ (.Use (.Copy ⟨2,#[.Deref]⟩) .No)) false := by decide +kernel
example : !sharedTemp (.ref .Not 2)
    (.Assign ⟨2,#[.Deref]⟩ (.Use (.Copy ⟨3,#[]⟩) .No)) false := by decide +kernel
example : !sharedTemp (.ref .Not 2)
    (.Assign ⟨2,#[]⟩ (.Use (.Copy ⟨1,#[.Deref]⟩) .No)) false := by decide +kernel

-- A raw address of a shared referent can carry the same loan to a
-- subsequent shared borrow. All definitions and uses have to agree,
-- including the temporary cast for a pointer check.
open Miri.MIR in
private def carrier (extra : List StatementKind := []) (kind : RawPtrKind := .Const)
    (source := 1) (base := 0) : Bool :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let take := StatementKind.Assign ⟨3,#[]⟩ (.RawPtr kind ⟨source,#[.Deref]⟩)
  let pass := StatementKind.Assign ⟨4,#[]⟩ (.Use (.Move ⟨3,#[]⟩) .Yes)
  let cast := StatementKind.Assign ⟨5,#[]⟩ (.Cast .PtrToPtr (.Copy ⟨4,#[]⟩) 4)
  let bits := StatementKind.Assign ⟨6,#[]⟩ (.Cast .Transmute (.Copy ⟨5,#[]⟩) 5)
  let borrow := StatementKind.Assign ⟨7,#[]⟩ (.Ref .Erased .Shared ⟨4,#[.Deref]⟩)
  let body := ([take,pass,cast,bits] ++ extra ++ [borrow]).toArray.map (Statement.mk info)
  let m : Rust.MIR.Function :=
    ⟨"address",0,#[.bool,.unit,.ref .Not base,.raw .Not 0,.raw .Not 1,.int .usize,.ref .Mut 0],
      ⟨.Runtime .Optimized,2,none,#[3,2,3,3,3,4,5,2,6],#[⟨body,⟨info,.Return⟩,false⟩]⟩,#[]⟩
  let out := sharedAddresses m
  out.body.locals == #[3,2,3,2,2,4,5,2,6] && out.body.basicBlocks[0]?.any fun b =>
    b.statements[0]?.any fun st => st.kind matches .Assign ⟨3,#[]⟩ (.Use (.Copy ⟨1,#[]⟩) .No)

example : carrier [] := by decide +kernel
example : !carrier [] .Mut := by decide +kernel
example : !carrier [] (source := 2) := by decide +kernel
example : !carrier [] (base := 1) := by decide +kernel
example : !carrier [.Assign ⟨4,#[]⟩ (.Use (.Copy ⟨2,#[]⟩) .No)] := by decide +kernel
example : !carrier [.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨4,#[]⟩) .No)] := by decide +kernel
example : !carrier [.Assign ⟨8,#[]⟩ (.Ref .Erased (.Mut .Default) ⟨4,#[.Deref]⟩)] := by decide +kernel
example : !carrier [.PlaceMention ⟨5,#[.Deref]⟩] := by decide +kernel

open Miri.MIR in
private def tempAddress (kind : RawPtrKind) (path : Array ProjectionElem) :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let load := StatementKind.Assign ⟨2,#[]⟩ (.Use (.Copy ⟨1,#[.Deref]⟩) .No)
  let addr := StatementKind.Assign ⟨3,#[]⟩ (.RawPtr kind ⟨2,path⟩)
  let b : BasicBlock := ⟨#[⟨info,load⟩,⟨info,addr⟩],⟨info,.Return⟩,false⟩
  let m : Rust.MIR.Function :=
    ⟨"addr",0,#[.unit,.bool,.ref .Mut 1,.ref .Not 2,.raw .Not 1],
      ⟨.Runtime .Optimized,1,none,#[0,3,2,4],#[b]⟩,#[]⟩
  (sharedTemporaries m).body.locals[2]? == some 5

example : tempAddress .Const #[.Deref] := by decide +kernel
example : !tempAddress .Const #[] := by decide +kernel
example : !tempAddress .Mut #[.Deref] := by decide +kernel

private def pointerAccess (ptr : Bool) (owner : Nat) (path : Borrow.Places.Path) :=
  (Linear.operandUse ptr false (0,[.behind]) (owner,⟨path,.share 4⟩)).isSome

example : pointerAccess true 0 [.behind,.behind] := by decide +kernel
example : !pointerAccess false 0 [.behind,.behind] := by decide +kernel
example : !pointerAccess true 1 [.behind,.behind] := by decide +kernel
example : !pointerAccess true 0 [.behind] := by decide +kernel

private def wideReference (ty : Rattle.Language.Ty) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let d := Linked.declarations image
    let decl : Rattle.Language.TypeDefinition :=
      ⟨⟨0,[]⟩,[[ty,.usize]],Rattle.Language.default_repr,false⟩
    Rust.Storage.Linear.loanPointer {d with types := fun _ => some decl} (.instance_of 0 .no_args)

example : wideReference .non_null := by decide +kernel
example : !wideReference .raw_pointer := by decide +kernel

open Rattle.Language in
private def offsetsFit (offsets : List Nat) : Bool :=
  let byte := bool_layout x86_64
  fieldBounds (array_shape byte 3) (offsets.map fun i => ⟨i,byte⟩)

example : offsetsFit [0,1,2] := by decide +kernel
example : offsetsFit [2,0,1] := by decide +kernel
example : !offsetsFit [0,1,0] := by decide +kernel
example : !offsetsFit [0,1,3] := by decide +kernel

private def checkTerms (i n : Nat) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let d := Linked.declarations image
    let nullTag : Rattle.Language.Shape :=
      ⟨8,8,true,[[],[]],⟨0,8⟩,[some 0,none],some 1,Rattle.Language.no_niche⟩
    selects d nullTag 1 1 (.scalar .non_null) 0 && !selects d nullTag 1 1 (.scalar .non_null) 1 &&
      !selects d nullTag 1 1 (.scalar .raw_pointer) 0 &&
      Symbolic.literal d ⟨1,[.type_term .bool]⟩ (.generic i) .bool n

-- The type of the literal comes from the declaration. A free parameter
-- cannot be filled in to force a match, and a boolean still needs valid bits.
example : checkTerms 1 1 := by decide +kernel
example : !checkTerms 0 1 := by decide +kernel
example : !checkTerms 1 2 := by decide +kernel

-- Check the proposed assumptions themselves, independently of the proof
-- of safety for a graph projected with those assumptions.
open Miri.MIR in
private def effectTable (result : Nat) (twice : Bool) (info : BorrowInfo := {})
    (components := false) (noArgs := false) (input := 1) (embed := false) (independent := false)
    (holder := false) :=
  let arg : SpannedOperand := ⟨⟨0⟩,.Copy ⟨1,#[]⟩⟩
  let call := TerminatorKind.Call (.Constant ⟨⟨0⟩,none,.Val .ZeroSized 2⟩)
    (if noArgs then #[] else if twice then #[arg,arg] else #[arg]) ⟨0,#[]⟩ (some 1) .Continue .Normal ⟨0⟩
  let atCall : SourceInfo := ⟨⟨0⟩,0⟩
  let f : Rust.MIR.Function :=
    ⟨"apply",0,#[.bool,.ref .Not 0,.fnDef (.direct 7 []),.ref .Mut 0,.borrowMarker,
      .borrowFamily,.ref .Not 5,.ref .Mut 3,.aggregate (.tuple 2) [1,3],
      .unit,.ref .Not 9,.aggregate (.tuple 2) [1,10],.aggregate (.tuple 2) [1,1],
      .aggregate (.adt "Container" [2]) [0,12],.aggregate (.tuple 2) [12,12],
      .aggregate .option [12],.aggregate (.frame 9 1 [⟨[0],none⟩]) [0,12,15],
      .ref .Mut 1,.ref .Mut 3,.aggregate (.tuple 1) [5],.ref .Mut 19,.ref .Mut 5,
      .ref .Not 1,.ref .Not 10,.ref .Not 12],
    ⟨.Runtime .Optimized,1,none,#[result,input],
      #[⟨#[],⟨atCall,call⟩,false⟩,⟨#[],⟨atCall,.Return⟩,false⟩]⟩,#[]⟩
  siteTable f info (if holder then throughHolder f info
    else if independent then independentReference f info
    else if embed then productObligation f info
    else if components then componentObligation f info else obligation f info)

open Miri.MIR in
private def viewTable (result input : Nat) (move : Bool) (hint : Option Borrow.Flow.Slot := none) :=
  let place : Place := ⟨1,#[]⟩
  let arg : SpannedOperand := ⟨⟨0⟩,if move then .Move place else .Copy place⟩
  let call := TerminatorKind.Call (.Constant ⟨⟨0⟩,none,.Val .ZeroSized 2⟩)
    #[arg] ⟨0,#[]⟩ (some 1) .Continue .Normal ⟨0⟩
  let atCall : SourceInfo := ⟨⟨0⟩,0⟩
  let f : Rust.MIR.Function :=
    ⟨"views",0,#[.bool,.ref .Mut 0,.fnDef (.direct 7 []),.slice 0,.ref .Mut 3,
        .aggregate (.tuple 2) [1,4],.ref .Not 3,.aggregate (.tuple 2) [1,1],
        .ref .Mut 1,.unit,.ref .Mut 9,.aggregate (.tuple 2) [1,10]],
      ⟨.Runtime .Optimized,1,none,#[result,input],
        #[⟨#[],⟨atCall,call⟩,false⟩,⟨#[],⟨atCall,.Return⟩,false⟩]⟩,#[]⟩
  let info : BorrowInfo := {resultHint := fun _ => hint}
  siteTable f info fun p => fieldObligation f info p <|> viewObligation f info p

-- An exclusive partition consumes its source and records distinct
-- view paths. A shared slice or an unrelated element type cannot split.
open Borrow.Places in
example : viewTable 5 4 true =
    #[(0,⟨some 2,[],[],[],[],[],[((0,[]),[(field 0,field 0),(field 1,field 1)])],none⟩)] := by decide +kernel
example : viewTable 5 4 false = #[] := by decide +kernel
example : viewTable 5 6 true = #[] := by decide +kernel
example : viewTable 11 4 true = #[] := by decide +kernel

-- Ambiguous siblings need a projected hint naming a real component
-- of the correct type. A call with no such evidence remains unresolved.
open Borrow.Places in
example : viewTable 1 7 true (some (0,field 1)) =
    #[(0,⟨some 2,[((0,field 1),[])],[],[],[],[],[],none⟩)] := by decide +kernel
example : viewTable 1 7 true = #[] := by decide +kernel
example : viewTable 1 7 true (some (0,Borrow.Places.field 2)) = #[] := by decide +kernel
example : viewTable 1 11 true (some (0,Borrow.Places.field 1)) = #[] := by decide +kernel

-- The second argument has exactly the type of the returned reference.
-- The signature can instead propose a view of the first, moved lender.
open Miri.MIR in
private def lenderTable (hint : Option Nat) (move := true) (result := 4) (shared := false) :=
  let receiver : Place := ⟨1,#[]⟩
  let arg : SpannedOperand := ⟨⟨0⟩,if move then .Move receiver else .Copy receiver⟩
  let call := TerminatorKind.Call (.Constant ⟨⟨0⟩,none,.Val .ZeroSized 2⟩)
    #[arg,⟨⟨0⟩,.Copy ⟨2,#[]⟩⟩] ⟨0,#[]⟩ (some 1) .Continue .Normal ⟨0⟩
  let atCall : SourceInfo := ⟨⟨0⟩,0⟩
  let f : Rust.MIR.Function :=
    ⟨"lender",0,#[.bool,.ref .Mut 0,.fnDef (.direct 7 []),.ref .Not 0,
        .aggregate .result [0,3],.aggregate .result [0,1]],
      ⟨.Runtime .Optimized,2,none,#[result,1,3],
        #[⟨#[],⟨atCall,call⟩,false⟩,⟨#[],⟨atCall,.Return⟩,false⟩]⟩,#[]⟩
  let info : BorrowInfo := {returnLender := fun _ => hint}
  siteTable f info (projectedLender f info shared)

example : lenderTable (some 0) =
    #[(0,⟨some 2,[],[],[],[],[],[((0,[]),[([.right,.left,.left],[])])],none⟩)] := by decide +kernel
example : lenderTable none = #[] := by decide +kernel
example : lenderTable (some 1) = #[] := by decide +kernel
example : lenderTable (some 2) = #[] := by decide +kernel
example : lenderTable (some 0) false = #[] := by decide +kernel
example : lenderTable (some 0) true 5 = #[] := by decide +kernel

-- A lifetime can instead identify a copied shared argument. A wrong
-- argument index or an exclusive result cannot use this contract.
example : lenderTable (some 1) (shared := true) =
    #[(0,⟨some 2,[((1,[]),[.right,.left,.left])],[],[],[],[],[],none⟩)] := by decide +kernel
example : lenderTable (some 2) (shared := true) = #[] := by decide +kernel
example : lenderTable (some 1) true 5 true = #[] := by decide +kernel

-- A transfer from a borrowed field requires the matching type and path.
-- Neither the enclosing holder nor an unrelated component can supply it.
private def storedHint (input : Nat) (source : Borrow.Flow.Slot) (result := 1) :=
  effectTable result false {resultHint := fun _ => some source} (input := input) (holder := true)
example : storedHint 22 (0,[.behind]) =
    #[(0,⟨some 2,[((0,[.behind]),[])],[],[],[],[],[],none⟩)] := by decide +kernel
example : storedHint 22 (0,[]) = #[] := by decide +kernel
example : storedHint 22 (1,[.behind]) = #[] := by decide +kernel
example : storedHint 22 (0,[.behind,.left]) = #[] := by decide +kernel
example : storedHint 23 (0,[.behind]) = #[] := by decide +kernel
example : storedHint 22 (0,[.behind]) 3 = #[] := by decide +kernel

open Miri.MIR in
private def familyTable (input result : Nat) (move : Bool) (pair := false) :=
  let arg := fun i => (⟨⟨0⟩,if move then .Move ⟨i,#[]⟩ else .Copy ⟨i,#[]⟩⟩ : SpannedOperand)
  let call := TerminatorKind.Call (.Constant ⟨⟨0⟩,none,.Val .ZeroSized 2⟩)
    (if pair then #[arg 1,arg 2] else #[arg 1]) ⟨0,#[]⟩ (some 1) .Continue .Normal ⟨0⟩
  let atCall : SourceInfo := ⟨⟨0⟩,0⟩
  let f : Rust.MIR.Function :=
    ⟨"families",0,#[.bool,.borrowFamily,.fnDef (.direct 7 []),.slice 1,
        .ref .Mut 3,.ref .Mut 0,.ref .Not 0,.ref .Mut 1],
      ⟨.Runtime .Optimized,(if pair then 2 else 1),none,#[result,input,input],
        #[⟨#[],⟨atCall,call⟩,false⟩,⟨#[],⟨atCall,.Return⟩,false⟩]⟩,#[]⟩
  siteTable f {} (familyObligation f {})

-- The provider grants the whole output family independently. It
-- cannot silently select a matching input as the unique origin.
open Borrow.Places in
example : familyTable 1 1 true true =
    #[(0,⟨some 2,[],[],[],[],[(field 1,1,1,[],true)],[],none⟩)] := by decide +kernel
example : familyTable 1 1 false true = #[] := by decide +kernel
example : familyTable 1 5 true = #[] := by decide +kernel
example : (familyTable 7 4 true).size = 1 := by decide +kernel
example : familyTable 5 4 true = #[] := by decide +kernel
example : familyTable 6 4 true = #[] := by decide +kernel
example : familyTable 4 4 true = #[] := by decide +kernel

-- A provider hint requires immutable data at every direct result write.
-- It cannot make a nonconstant write or a truncated allocation static.
open Miri.MIR in
private def constantResults (bytes : Nat) (mixed := false) : Bool :=
  let site : SourceInfo := ⟨⟨0⟩,0⟩
  let literal : Operand := .Constant ⟨⟨0⟩,none,.Val (.Slice 0 3) 0⟩
  let assign := fun op => Statement.mk site (.Assign ⟨0,#[]⟩ (.Use op .No))
  let blocks := #[BasicBlock.mk #[assign literal] ⟨site,.Goto 1 #[]⟩ false,
    BasicBlock.mk #[assign (if mixed then .Copy ⟨1,#[]⟩ else literal)] ⟨site,.Return⟩ false]
  let ty := fun t => ({display := "",function := none,shape? := some t} : TypeRef)
  let item : OpenItem := {
    name := "constant", definition := 1, dropBody := false
    types := #[ty (.ref .Not 1),ty (.slice 2),ty (.int .u8)]
    constants := #[], storage := #[], spans := #[], scopes := 1
    immutableBytes? := some #[some bytes]
    body := ⟨.Runtime .Optimized,1,none,#[0,0],blocks⟩ }
  item.programResult

example : constantResults 3 = true := by decide +kernel
example : constantResults 2 = false := by decide +kernel
example : constantResults 3 true = false := by decide +kernel

-- Even with a hint the site must require the explicit static effect.
private def constantSite (out : Nat) (hint := true) :=
  effectTable out false {programResult := fun t => hint && t == 2} (components := true) (input := 15)

example : constantSite 1 = #[(0,⟨some 2,[],[[]],[],[],[],[],none⟩)] := by decide +kernel
example : (constantSite 1 false).all (fun (_,o) => o.statics.isEmpty) = true := by decide +kernel
example : (constantSite 3).all (fun (_,o) => o.statics.isEmpty) = true := by decide +kernel

-- A fresh holder of a shared reference must promise both durations.
-- A scalar result, an exclusive child or a competing exclusive lender
-- cannot use that contract.
example : effectTable 17 false (independent := true) =
    #[(0,⟨some 2,[],[[.behind]],[[]],[],[],[],none⟩)] := by decide +kernel
example : effectTable 3 false (independent := true) = #[] := by decide +kernel
example : effectTable 18 false (independent := true) = #[] := by decide +kernel
example : effectTable 17 false (input := 3) (independent := true) = #[] := by decide +kernel
example : effectTable 6 false (input := 5) (independent := true) =
    #[(0,⟨some 2,[],[[],.behind :: Borrow.Places.field 1],[],[],[],[],none⟩)] := by decide +kernel

-- Equal reference types inside a unique wrapper keep their suffixes.
-- Neither two copies of that field nor an optional payload fixes a path.
open Rust.Borrow.Places in
private def wrappedPaths :=
  [((0,field 0),field 1 ++ field 0),((0,field 1),field 1 ++ field 1)]

example : effectTable 13 false (input := 12) (embed := true) =
    #[(0,⟨some 2,wrappedPaths,[],[],[],[],[],none⟩)] := by decide +kernel
example : effectTable 13 true (input := 12) (embed := true) = #[] := by decide +kernel
example : effectTable 14 false (input := 12) (embed := true) = #[] := by decide +kernel
example : effectTable 15 false (input := 12) (embed := true) = #[] := by decide +kernel
open Rust.Borrow.Places in
example : effectTable 16 false (input := 12) (embed := true) =
    #[(0,⟨some 2,wrappedPaths,[],[],[savedPath 1 0 ++ field 0,savedPath 1 0 ++ field 1],[],[],none⟩)] :=
  by decide +kernel

example : effectTable 0 false = #[(0,⟨some 2,[],[],[],[],[],[],none⟩)] := by decide +kernel
example : effectTable 1 false = #[(0,⟨some 2,[((0,[]),[])],[],[],[],[],[],none⟩)] := by decide +kernel
example : effectTable 1 true = #[] := by decide +kernel
example : effectTable 3 false = #[] := by decide +kernel
example : effectTable 1 false {call := fun _ _ => some {returns := [((0,[]),[])]}} = #[] :=
  by decide +kernel

open Rust.Borrow.Flow Rust.Borrow.Places in
private def sharedPaths (paths : List Slot) : List Slot :=
  (enclosingSources (paths.map fun (i,p) => ((i,p),⟨p,false,[],none,none⟩))).map Prod.fst

-- A shared result may be limited to the duration of an enclosing
-- borrow. Siblings and independent arguments have no such common loan.
example : sharedPaths [(0,[.behind,.left]),(0,[])] = [(0,[])] := by decide +kernel
example : sharedPaths [(0,[.left]),(0,[.right])] = [(0,[.left]),(0,[.right])] := by decide +kernel
example : sharedPaths [(0,[]),(1,[.behind])] = [(0,[]),(1,[.behind])] := by decide +kernel

-- A named component can be the unique source for a conditional
-- forwarding contract. Equal source types leave both choices open.
example : effectTable 10 false {} true false 11 =
    #[(0,⟨some 2,[((0,Borrow.Places.field 1),[])],[],[],[],[],[],none⟩)] := by decide +kernel
example : effectTable 1 false {} true false 12 =
    #[(0,⟨some 2,[((0,Borrow.Places.field 0),[]),((0,Borrow.Places.field 1),[])],
      [],[],[],[],[],none⟩)] := by decide +kernel

-- Returning a borrowed view can preserve a separate source for its
-- child. A copied reference of the child's own type can use that source
-- directly. Two candidate children leave only the enclosing bound.
example : effectTable 23 false (components := true) (input := 22) =
    #[(0,⟨some 2,[((0,[]),[]),((0,[.behind]),[.behind])],[],[],[],[],[],none⟩)] :=
  by decide +kernel
example : effectTable 1 false (components := true) (input := 22) =
    #[(0,⟨some 2,[((0,[.behind]),[])],[],[],[],[],[],none⟩)] := by decide +kernel
example : effectTable 1 false (components := true) (input := 24) =
    #[(0,⟨some 2,[((0,[]),[])],[],[],[],[],[],none⟩)] := by decide +kernel

-- Alternative shared origins must all be recorded. A shared input
-- cannot be the source of a mutable result. Without reference inputs,
-- independent shared and exclusive results require distinct contracts.
example : effectTable 1 true {} true = #[(0,⟨some 2,[((0,[]),[]),((1,[]),[])],[],[],[],[],[],none⟩)] :=
  by decide +kernel
example : effectTable 3 false {} true = #[] := by decide +kernel
example : effectTable 1 false {} true true = #[(0,⟨some 2,[],[[]],[],[],[],[],none⟩)] := by decide +kernel
example : effectTable 3 false {} true true = #[(0,⟨some 2,[],[],[[]],[],[],[],none⟩)] := by decide +kernel

-- A marker is empty. An independently owned family needs its exact
-- declaration, including the owner type and the reference label.
example : effectTable 4 false {} true true =
    #[(0,⟨some 2,[],[],[],[Borrow.Places.field 1],[],[],none⟩)] := by decide +kernel
example : effectTable 5 false {} true true =
    #[(0,⟨some 2,[],[],[],[],[(Borrow.Places.field 1,5,5,[],true)],[],none⟩)] := by decide +kernel
-- A borrowed scalar cannot supply a hidden family. This assumption
-- requires an independent provider at every suffix. Two matching
-- exclusive inputs still give no unambiguous transfer.
example : effectTable 5 false {} true false 1 =
    #[(0,⟨some 2,[],[],[],[],[(Borrow.Places.field 1,5,5,[],true)],[],none⟩)] := by decide +kernel
example : effectTable 5 true {} true false 5 = #[] := by decide +kernel
-- The pointee and result have the same type and paths, but the view
-- through a shared reference cannot transfer the exclusive family.
example : effectTable 5 false {} false false 6 = #[] := by decide +kernel
example : effectTable 5 false {} true false 6 =
    #[(0,⟨some 2,[],[],[],[],[(Borrow.Places.field 1,5,5,[],true)],[],none⟩)] := by decide +kernel
example : effectTable 1 false {} true false 3 =
    #[(0,⟨some 2,[],[],[],[],[],[((0,[]),[([],[])])],none⟩)] := by decide +kernel

-- A view of the entire exclusive receiver bounds its nested lender.
-- Two arguments or a simultaneous exclusive result need a different contract.
example : effectTable 1 false {} true false 7 =
    #[(0,⟨some 2,[],[],[],[],[],[((0,[]),[([],[])])],none⟩)] := by decide +kernel
example : effectTable 1 true {} true false 7 = #[] := by decide +kernel
example : effectTable 8 false {} true false 3 = #[] := by decide +kernel

-- Copy a shared pointer held behind another reference. Its exclusive
-- field must stay attached at the original relative path.
open Rust.Borrow.Flow Rust.Borrow.Places in
private def copyCarrier (out : Path) (exclusive detach duplicate : Bool) : Bool :=
  let ptr : Slot := (0,[.behind])
  let cell : Slot := (0,[.behind,.behind,.left])
  let src : Source := {
    accesses := fun _ _ => none
    permissions := permissions (fun _ _ => {copyable := true,writable := true})
    reference := fun i => if i == 1 && detach then some true else some exclusive
    fields := fun i => if i == 0 then [(ptr.2,exclusive),(cell.2,true)] else
      if detach then [] else [(out,true)]
    outlivesResult := fun _ => False }
  let dst : Slot := (1,[])
  let links := if detach then [] else [(ptr,dst)]
  let target : Slot := (1,out)
  let r : Route := {arguments := [⟨ptr,false⟩],dest := dst
                    links := links ++ [(cell,target)] ++ (if duplicate then [(cell,target)] else [])}
  (Origins.transfer src (initialAt src 1) r).isSome

example : copyCarrier [.behind,.left] false false false := by decide +kernel
example : !copyCarrier [.behind,.right] false false false := by decide +kernel
example : !copyCarrier [.behind,.left] true false false := by decide +kernel
example : !copyCarrier [] false true false := by decide +kernel
example : !copyCarrier [.behind,.left] false false true := by decide +kernel

open Rust.Borrow.Flow Rust.Borrow.Places in
private def receiverRoute (q : Path) (move := true) : Route :=
  { arguments := [⟨(0,[]),move⟩]
    dest := (1,[])
    links := [((0,[]),(1,[])),((0,[.behind] ++ field 0 ++ field 1),(1,[.behind] ++ field 1))]
    requires := [((0,[]),.views ⟨[((1,[]),q)],none⟩)] }

open Rust.Borrow.Flow Rust.Borrow.Places in
private def attached (r : Route) : Bool :=
  decide (DirectTransfer r (0,[.behind] ++ field 0 ++ field 1) (1,[.behind] ++ field 1))

-- The nested reference stays behind the returned receiver. A different
-- field, an extra pointer traversal or a missing view invalidates the route.
open Rust.Borrow.Places in
example : attached (receiverRoute (field 0)) && !(attached (receiverRoute (field 1))) &&
    !(attached (receiverRoute (field 0) false)) && !(attached (receiverRoute [.behind])) &&
    !(attached {(receiverRoute (field 0)) with requires := []}) := by decide +kernel

open Rust.Borrow.Places in
example : receiverProjection (0,[]) [] [((0,[.behind] ++ field 0 ++ field 1),[.behind] ++ field 1)] =
    some (field 0) ∧
    receiverProjection (0,[]) [] [((0,[.behind] ++ field 0 ++ field 1),[.behind] ++ field 0)] =
    none := by decide +kernel

-- The outer receiver is unique. Its family still has to stay under
-- the correct field of that receiver when the call unwraps a product.
open Rust.Borrow.Places in
example : effectTable 21 false (components := true) (input := 20) =
    #[(0,⟨some 2,[((0,[.behind] ++ field 0 ++ field 1),[.behind] ++ field 1)],
      [],[],[],[],[((0,[]),[([],field 0)])],none⟩)] := by decide +kernel

private def ownedFamily : Borrow.Flow.Route :=
  ⟨[],(1,[]),[],[],[],[((1,Borrow.Places.field 1),.family (5,5,[],true))],none⟩

example : familyRoute [((1,Borrow.Places.field 1),5,5,[],true)] ownedFamily ∧
    !familyRoute [] ownedFamily ∧
    !familyRoute [((1,Borrow.Places.field 1),4,5,[],true)] ownedFamily ∧
    !familyRoute [((1,Borrow.Places.field 1),5,5,[],true)]
      {ownedFamily with links := [((0,[]),(1,Borrow.Places.field 1))]} := by decide +kernel

private def literal (off : Nat) : OpenDocument :=
  let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
  let op : Miri.MIR.Operand := .Constant ⟨⟨0⟩,none,.Val (.Indirect 0 off) 0⟩
  let assign : Miri.MIR.Statement := ⟨info,.Assign ⟨0,#[]⟩ (.Use op .No)⟩
  let item : OpenItem := {
    name := "symbolic", definition := 1, dropBody := false
    types := #[{display := "bool",function := none,shape? := some .bool}]
    constants := #["N"], storage := #[.typeConstant 0], spans := #[⟨"symbolic",0,0⟩]
    scopes := 1, body := ⟨.Runtime .Optimized,0,none,#[0],#[⟨#[assign],⟨info,.Return⟩,false⟩]⟩ }
  ⟨"test","test","test",#[item]⟩

-- A site-specific assembly call must keep its original operand,
-- output and successor. A missing provider or effect remains open.
open Miri.MIR in
private def assemblyCall (target : Nat) (unwind := false) (extra := false)
    (reference := false) : Option Bool := do
  let item ← (literal 0).bodies[0]?
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let r := InlineAsmRegOrRegClass.RegClass .AArch64 "reg"
  let io := InlineAsmOperand.InOut r false (.Copy ⟨1,#[]⟩) (some ⟨0,#[]⟩)
  let asm : InlineAsmTerminator := ⟨.Asm,#[.String ""],if extra then #[io,io] else #[io],
    ⟨false,false,false,false,false,false,false,false,false⟩,#[],#[target],
    if unwind then .Continue else .Unreachable⟩
  let t := if reference then Rust.MIR.Ty.ref .Not 0 else Rust.MIR.Ty.raw .Not 0
  let f := {item with
    types := item.types.push {display := "pointer",function := none,shape? := some t}
    storage := #[], constants := #[]
    body := ⟨.Runtime .Optimized,1,none,#[1,1],
      #[⟨#[],⟨info,.InlineAsm asm⟩,false⟩,⟨#[],⟨info,.Return⟩,false⟩]⟩}
  let c ← ({literal 0 with bodies := #[f]}).caller 0 |>.toOption
  let [d] := c.imports | none
  let m ← c.root.crate[0]?
  let src := c.conditional.caller.root
  let p := linkedModes src f m
  let s := (Scan.ResultBounds.project src p (fun _ => False)).bind (some c.target)
  return c.assemblySites == [(0,d.entry)] && d.parameters == [.raw_pointer] &&
    d.result == .raw_pointer && (c.conditional.effects.map Prod.fst == #[0]) &&
    !Scan.checkBorrow c.root p c.target 2 && Scan.checkBorrow src p c.target 2 &&
    Scan.callerCheck c m s && !Scan.callerCheck {c with imports := []} m s

example : assemblyCall 1 = some true := by decide +kernel
example : assemblyCall 2 = none := by decide +kernel
example : assemblyCall 1 true = none := by decide +kernel
example : assemblyCall 1 false true = none := by decide +kernel
example : assemblyCall 1 false false true = some false := by decide +kernel

-- Only the reborrow expansion may create this extra binding. Do not
-- extend whole-register mutability to its parent, fields or a stale ID.
open Miri.MIR in
private def scratchPermission (calls : List (Nat × Nat)) (i : Nat) (path : Borrow.Places.Path) :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let arg : SpannedOperand := ⟨⟨0⟩,.Copy ⟨1,#[]⟩⟩
  let call := TerminatorKind.Call (.Constant ⟨⟨0⟩,none,.Val .ZeroSized 2⟩)
    #[arg] ⟨0,#[]⟩ (some 0) .Continue .Normal ⟨0⟩
  let m : Rust.MIR.Function := ⟨"loop",0,#[.bool,.ref .Mut 0,.fnDef (.direct 7 [])],
    ⟨.Runtime .Optimized,1,none,#[0,1],#[⟨#[],⟨info,call⟩,false⟩]⟩,#[]⟩
  let root : LinkedRoot := ⟨#[m],#[m],#[],#[],{callReborrows := calls}⟩
  (literal 0).bodies[0]?.any fun item =>
    PlaceChecks.permission (linkedModes root {item with body := m.body} m) i ⟨path,.write⟩

example : scratchPermission [(0,0)] 2 [] && !scratchPermission [] 2 [] &&
    !scratchPermission [(0,1)] 2 [] && !scratchPermission [(0,0)] 3 [] &&
    !scratchPermission [(0,0)] 0 [] && !scratchPermission [(0,0)] 2 [.left] :=
  by decide +kernel

open Miri.MIR in
private def captured (kind : Mutability) (again duplicate : Bool) : Rust.MIR.Function :=
  let atSite : SourceInfo := ⟨⟨0⟩,0⟩
  let op := Operand.Copy ⟨1,#[]⟩
  let args := if duplicate then #[op,op] else #[op]
  let st : Statement := ⟨atSite,.Assign ⟨2,#[]⟩ (.Aggregate .Tuple args)⟩
  let b : BasicBlock := ⟨#[st],⟨atSite,if again then .Goto 0 #[] else .Return⟩,false⟩
  ⟨"capture",0,#[.unit,.ref kind 0,.aggregate (.tuple 1) [1]],
    ⟨.Runtime .Optimized,1,none,#[0,1,2],#[b]⟩,#[]⟩

private def captureSize (kind : Miri.MIR.Mutability) (again duplicate moved : Bool) :=
  (captureLoans (captured kind again duplicate) {moved := fun _ n => n == 0 && moved}).body.locals.size

example : captureSize .Mut true false false = 4 := by decide +kernel
example : captureSize .Not true false false = 3 := by decide +kernel
example : captureSize .Mut false false false = 3 := by decide +kernel
example : captureSize .Mut true true false = 3 := by decide +kernel
example : captureSize .Mut true false true = 3 := by decide +kernel

open Miri.MIR in
private def captureSlot (changed : Bool) :=
  let src := captured .Mut true false
  let m := captureLoans src {}
  let emitted := emitReborrows m src.body.locals.size
  let root : LinkedRoot := ⟨#[emitted],#[m],#[],#[],{}⟩
  (literal 0).bodies[0]?.any fun item =>
    let item := {item with body := src.body}
    let modes := linkedModes root item emitted
    let extra : Statement := ⟨⟨⟨0⟩,0⟩,.PlaceMention ⟨3,#[]⟩⟩
    let bad := m.body.basicBlocks.map fun b => {b with statements := b.statements.push extra}
    let checked := if changed then {m with body := {m.body with basicBlocks := bad}} else m
    renewedCapture item checked 3 &&
      emitted.body.basicBlocks[0]?.any (fun b => b.statements[0]?.any fun st =>
        st.kind matches .Assign ⟨3,#[]⟩ (.Use (.Copy ⟨1,#[]⟩) .No)) &&
      PlaceChecks.permission modes 3 ⟨[],.write⟩ &&
      !PlaceChecks.permission modes 0 ⟨[],.write⟩ &&
      !PlaceChecks.permission modes 3 ⟨[.left],.write⟩

example : captureSlot false := by decide +kernel
example : !captureSlot true := by decide +kernel

-- The first block consumes a statement number. Only the second block's
-- unique loan can borrow the immutable binding of an exclusive reference.
private def capturePermission (t : Rust.MIR.Ty) (i : Nat) (u : Borrow.Places.Use) :=
  let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
  let loan : Miri.MIR.Statement :=
    ⟨info,.Assign ⟨2,#[]⟩ (.Ref .Erased (.Mut .ClosureCapture) ⟨1,#[]⟩)⟩
  let other : Miri.MIR.Statement :=
    ⟨info,.Assign ⟨2,#[]⟩ (.Ref .Erased (.Mut .Default) ⟨1,#[]⟩)⟩
  let m : Rust.MIR.Function := ⟨"capture",0,#[.bool,t,.ref .Mut 1],
    ⟨.Runtime .Optimized,1,none,#[0,1,2],
      #[⟨#[⟨info,.Nop⟩],⟨info,.Goto 1 #[]⟩,false⟩,
        ⟨#[loan,other],⟨info,.Return⟩,false⟩]⟩,#[]⟩
  (literal 0).bodies[0]?.any fun item => PlaceChecks.permission (projectedModes item m) i u

example : capturePermission (.ref .Mut 0) 0 ⟨[],.lend 2⟩ := by decide +kernel
example : !capturePermission (.ref .Mut 0) 0 ⟨[],.lend 3⟩ := by decide +kernel
example : !capturePermission (.ref .Mut 0) 0 ⟨[],.write⟩ := by decide +kernel
example : !capturePermission (.ref .Mut 0) 0 ⟨[],.destroy⟩ := by decide +kernel
example : !capturePermission (.ref .Mut 0) 2 ⟨[],.lend 2⟩ := by decide +kernel
example : !capturePermission (.ref .Not 0) 0 ⟨[],.lend 2⟩ := by decide +kernel
example : !capturePermission (.ref .Mut 0) 0 ⟨[.left],.lend 2⟩ := by decide +kernel

-- Look up the element type without replacing the emitted index read.
-- Reassignment or moving the read across another instruction loses
-- the justification for capturing this owner's header.
open Miri.MIR in
private def indexedHeader (idx : Nat) (redefined gap : Bool) : Option Place := do
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let stmt := Statement.mk info
  let index := stmt (.Assign ⟨4,#[]⟩ (.Use (.Constant ⟨⟨0⟩,none,.Val (.Scalar (.Int idx 8)) 4⟩) .Yes))
  let capture := stmt (.Assign ⟨2,#[]⟩ (.Use (.Copy ⟨1,#[.Index 4]⟩) .No))
  let extract := stmt (.Assign ⟨3,#[]⟩ (.Cast .BoxDerefTransmute (.Copy ⟨2,#[.Field 0 3]⟩) 3))
  let init := (if redefined then #[index,index] else #[index]).push capture
  let before := if gap then init.push (stmt .Nop) else init
  let b : BasicBlock := ⟨before.push extract,⟨info,.Return⟩,false⟩
  let m : Rust.MIR.Function := ⟨"array",0,#[.bool,.boxed 0,.array 1 2,.raw .Not 0,.int .usize],
    ⟨.Runtime .Optimized,1,none,#[0,2,1,3,4],#[b]⟩,#[]⟩
  let (_,_,p,_) ← Projection.BoxBorrow.headerSource m b before.size 3 0 extract
  return p

example : indexedHeader 1 false false = some ⟨1,#[.Index 4]⟩ := by decide +kernel
example : indexedHeader 2 false false = none := by decide +kernel
example : indexedHeader 1 true false = none := by decide +kernel
example : indexedHeader 1 false true = none := by decide +kernel

-- A temporary used solely for opening a projected owner can be
-- eliminated. Its header and its payload keep the original place.
open Miri.MIR in
private def projectedOwner (projection : Array ProjectionElem) (reuse := false)
    (interfere := false) (bitsOnly := false) (movePayload := false) : Bool := Id.run do
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let stmt := Statement.mk info
  let code := #[stmt (.Assign ⟨2,#[]⟩ (.Use (.Copy ⟨1,projection⟩) .No)),
    stmt (.Assign ⟨3,#[]⟩ (.Cast .BoxDerefTransmute (.Copy ⟨2,#[.Field 0 4]⟩) 4))]
  let extra := if interfere then #[stmt (.Assign ⟨1,#[]⟩ (.Cast .PtrToPtr (.Copy ⟨3,#[]⟩) 5))] else #[]
  let access := if movePayload then Operand.Move else Operand.Copy
  let last := if bitsOnly then stmt (.Assign ⟨4,#[]⟩ (.Cast .PtrToPtr (.Copy ⟨3,#[]⟩) 5))
    else stmt (.Assign ⟨0,#[]⟩ (.Use (access ⟨3,#[.Deref]⟩) .No))
  let more := if reuse then #[stmt (.PlaceMention ⟨2,#[]⟩)] else #[]
  let body := (code ++ extra).push last ++ more
  let m : Rust.MIR.Function := ⟨"header",0,#[.bool,.boxed 0,.aggregate (.tuple 1) [1],
    .ref .Not 2,.raw .Not 0,.raw .Not 2],
    ⟨.Runtime .Optimized,1,none,#[0,if interfere then 5 else 3,1,4,5],
      #[⟨body,⟨info,.Return⟩,false⟩]⟩,#[]⟩
  let out := Projection.restoreBoxBorrows m
  let some block := out.body.basicBlocks[0]? | return false
  let some a := block.statements[0]? | return false
  let some b := block.statements[1]? | return false
  let some c := block.statements[2]? | return false
  unless a.kind matches .Nop do return false
  let .Assign _ (.CopyForDeref header) := b.kind | return false
  if bitsOnly then
    return header == ⟨1,projection.push (.Field 0 4)⟩ && c.kind == last.kind
  let .Assign _ (.Use op _) := c.kind | return false
  return header == ⟨1,projection.push (.Field 0 4)⟩ &&
    op == access ⟨1,projection.push .Deref⟩ &&
    (Projection.readAt out (visitPlace out) 2 b.kind).any fun xs =>
      xs.head? == some (0,⟨.behind :: Borrow.Places.field 0 ++ Borrow.Places.field 0,.inspect⟩)

example : projectedOwner #[.Deref,.Field 0 1] := by decide +kernel
example : projectedOwner #[.Deref,.Field 0 1] (movePayload := true) := by decide +kernel
example : projectedOwner #[.Deref,.Field 0 1] (bitsOnly := true) := by decide +kernel
example : !projectedOwner #[.Deref,.Field 0 1] true (bitsOnly := true) := by decide +kernel
example : !projectedOwner #[.Deref,.Field 0 1] true := by decide +kernel
example : !projectedOwner #[.Deref,.Field 0 1] false true := by decide +kernel
example : !projectedOwner #[.Deref,.Field 0 2] := by decide +kernel
example : Projection.ownerType (⟨"field",0,#[.bool,.boxed 0,.aggregate (.tuple 1) [1]],
    ⟨.Runtime .Optimized,0,none,#[2],#[]⟩,#[]⟩) ⟨0,#[.Field 1 1]⟩ = none := by decide +kernel
example : !projectedOwner #[.Deref,.Downcast none 0,.Field 0 1] := by decide +kernel
example : !projectedOwner #[.Deref,.Index 0] := by decide +kernel

open Miri.MIR in
private def consumesField (box cast later : Bool) :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let t := if box then 1 else 0
  let op := Operand.Copy ⟨1,#[.Field (if box then 0 else 1) t]⟩
  let rv := if cast then Rvalue.Cast .Subtype op t else .Use op .Yes
  let first : BasicBlock := ⟨#[⟨info,.Assign ⟨2,#[]⟩ rv⟩],⟨info,.Goto 1 #[]⟩,false⟩
  let rest := if later then #[Statement.mk info (.PlaceMention ⟨1,#[]⟩)] else #[]
  let m : Rust.MIR.Function := ⟨"consume",0,#[.bool,.boxed 0,.aggregate (.tuple 2) [1,0]],
    ⟨.Runtime .Optimized,1,none,#[0,2,t],#[first,⟨rest,⟨info,.Return⟩,false⟩]⟩,#[]⟩
  (literal 0).bodies[0]?.any fun item =>
    (BorrowInfo.consumeFinalUses {} m (some (finalValue item m))).moved 0 0

example : consumesField true false false := by decide +kernel
example : consumesField true true false := by decide +kernel
example : !consumesField false false false := by decide +kernel
example : !consumesField true false true := by decide +kernel

-- The selected element is consumed at its final use. A pointer to
-- the holder, or another use on a successor, blocks this transfer.
open Miri.MIR in
private def consumesIndex (holder later : Bool) :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let element : Miri.MIR.Place := ⟨1,#[.Index 2]⟩
  let address := if holder then element else {element with projection := #[.Index 2,.Deref]}
  let before : BasicBlock := ⟨#[
    ⟨info,.Assign ⟨4,#[]⟩ (.RawPtr .Const address)⟩],⟨info,.Goto 1 #[]⟩,false⟩
  let first : BasicBlock := ⟨#[
    ⟨info,.Assign ⟨3,#[]⟩ (.Use (.Copy element) .Yes)⟩],⟨info,.Goto 2 #[]⟩,false⟩
  let rest := if later then #[Statement.mk info (.PlaceMention ⟨1,#[]⟩)] else #[]
  let m : Rust.MIR.Function := ⟨"consume",0,
    #[.bool,.ref .Mut 0,.array 1 2,.int .usize,.raw .Not (if holder then 1 else 0)],
    ⟨.Runtime .Optimized,2,none,#[0,2,3,1,4],#[before,first,⟨rest,⟨info,.Return⟩,false⟩]⟩,#[]⟩
  (literal 0).bodies[0]?.any fun item =>
    let info := BorrowInfo.consumeFinalUses {} m (some (finalValue item m))
    (List.range 8).any (info.moved 1)

example : consumesIndex false false := by decide +kernel
example : !consumesIndex true false := by decide +kernel
example : !consumesIndex false true := by decide +kernel

-- The machine representation is Copy. Only the capability inside
-- the wrapper makes the operand linear. A later use prevents transfer.
open Miri.MIR in
private def transfersCapability (linear later : Bool) :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let first : BasicBlock :=
    ⟨#[⟨info,.Assign ⟨2,#[]⟩ (.Use (.Copy ⟨1,#[]⟩) .Yes)⟩],⟨info,.Goto 1 #[]⟩,false⟩
  let rest := if later then #[Statement.mk info (.PlaceMention ⟨1,#[]⟩)] else #[]
  let m : Rust.MIR.Function := ⟨"wrapper",0,
    #[.aggregate (.tuple 1) [1],.raw .Mut 2,if linear then .taskContext else .bool],
    ⟨.Runtime .Optimized,1,none,#[2,0,0],#[first,⟨rest,⟨info,.Return⟩,false⟩]⟩,#[]⟩
  (literal 0).bodies[0]?.any fun item =>
    let item := {item with types := item.types.map fun t => {t with copyable? := some true}}
    (BorrowInfo.consumeFinalUses {} m (some (finalValue item m))).moved 0 0

example : transfersCapability true false := by decide +kernel
example : !transfersCapability true true := by decide +kernel
example : !transfersCapability false false := by decide +kernel

open Rust.Translation.Import in
private def staticSlot (slot : Nat) (storage : Rust.Translation.Import.Storage) (offset := 0) :=
  Constant.mutableBase storage ⟨1,slot,.Val (.Scalar (.Ptr (.Allocation 0 offset false false))) 2,7⟩

-- Compiler allocation identifiers and local storage slots are separate.
example : staticSlot 0 (.allocation 7) = some 2 := by decide +kernel
example : staticSlot 1 (.allocation 0) = none := by decide +kernel
example : staticSlot 0 (.typeConstant 0) = none := by decide +kernel
example : staticSlot 0 (.allocation 7) 1 = none := by decide +kernel

open Miri.MIR in
private def namedCell (extra : Option StatementKind) (action : Borrow.Access) (offset := 0) :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let op : Operand := .Constant ⟨⟨0⟩,none,.Val (.Scalar (.Ptr (.Allocation 11 offset false false))) 1⟩
  let bind : Statement := ⟨info,.Assign ⟨1,#[]⟩ (.Use op .Yes)⟩
  let code := #[bind] ++ extra.toList.toArray.map (fun k => Statement.mk info k)
  let m : Rust.MIR.Function := ⟨"external",0,#[.bool,.raw .Mut 0,.ref .Mut 0],
    ⟨.Runtime .Optimized,0,none,#[0,1,2],#[⟨code,⟨info,.Return⟩,false⟩]⟩,#[]⟩
  visitPlace m .whole ⟨1,#[.Deref]⟩ action

example : namedCell none .copy = some [(1,⟨Borrow.Places.field 1,.copy⟩)] := by decide +kernel
example : namedCell none .write = some [(1,⟨Borrow.Places.field 1,.write⟩)] := by decide +kernel
-- Neither an exclusive loan, a different offset nor a reassignment can use the
-- logical cell name. Normal dereferences require an independent origin.
example : namedCell none (.lend 4) = some [(1,⟨[.behind],.lend 4⟩)] := by decide +kernel
example : namedCell none .move = some [(1,⟨[.behind],.move⟩)] := by decide +kernel
example : namedCell none .copy 1 = some [(1,⟨[.behind],.copy⟩)] := by decide +kernel
example : namedCell (some (.Assign ⟨1,#[]⟩ (.Use (.Copy ⟨1,#[]⟩) .No))) .write =
    some [(1,⟨[.behind],.write⟩)] := by decide +kernel
example : namedCell (some (.Assign ⟨2,#[]⟩ (.Ref .Erased .Shared ⟨1,#[]⟩))) .copy =
    some [(1,⟨[.behind],.copy⟩)] := by decide +kernel

example : namedCell (some (.Assign ⟨2,#[]⟩ (.Ref .Erased .Shared ⟨1,#[.Deref]⟩))) (.share 4) =
    some [(1,⟨Borrow.Places.field 1,.share 4⟩)] := by decide +kernel
example : namedCell (some (.Assign ⟨2,#[]⟩ (.Ref .Erased (.Mut .Default) ⟨1,#[.Deref]⟩))) (.lend 4) =
    some [(1,⟨[.behind],.lend 4⟩)] := by decide +kernel

-- Both bindings name one allocation. After a shared borrow a store
-- through the other binding could be hidden by its distinct local id.
open Miri.MIR in
private def repeatedCell (after : Bool) (finish : TerminatorKind) :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let op : Operand := .Constant ⟨⟨0⟩,none,.Val (.Scalar (.Ptr (.Allocation 11 0 false false))) 1⟩
  let bind := fun i => Statement.mk info (.Assign ⟨i,#[]⟩ (.Use op .Yes))
  let write := Statement.mk info (.Assign ⟨3,#[.Deref]⟩ (.Use (.Copy ⟨0,#[]⟩) .No))
  let loan := Statement.mk info (.Assign ⟨2,#[]⟩ (.Ref .Erased .Shared ⟨1,#[.Deref]⟩))
  let code := #[bind 1,bind 3] ++ (if after then #[loan,write] else #[write,loan])
  let m : Rust.MIR.Function := ⟨"external",0,#[.bool,.raw .Mut 0,.ref .Not 0],
    ⟨.Runtime .Optimized,0,none,#[0,1,2,1],
      #[⟨code,⟨info,finish⟩,false⟩,⟨#[write],⟨info,.Return⟩,true⟩,
        ⟨#[],⟨info,.Return⟩,false⟩]⟩,#[]⟩
  staticCell m 1

example : repeatedCell false .Return = some (11,0) := by decide +kernel
example : repeatedCell true .Return = none := by decide +kernel
example : repeatedCell false (.Goto 0 #[]) = none := by decide +kernel
example : repeatedCell false (.FalseUnwind 2 (.Cleanup 1)) = none := by decide +kernel

private def checkLiteral (imports : Bool) : Bool :=
  ((literal 0).caller 0).toOption.any fun c =>
    (c.root.crate[0]?).any fun m =>
      let p : Modes := fun _ _ => (false,false)
      let s := (Scan.ResultBounds.project c.root p (fun _ => False)).bind (some c.target)
      c.constants.length == 1 && Scan.checkBorrow c.root p c.target 1 &&
        Scan.callerCheck (if imports then c else {c with constants := []}) m s

-- A symbolic constant has no backing bytes. Its contract is required and
-- it cannot provide an arbitrary subobject with a nonzero byte offset.
example : checkLiteral true := by decide +kernel
example : !checkLiteral false := by decide +kernel
example : ((literal 1).caller 0).toOption.isNone := by decide +kernel

-- The unused binder remains in the emitted Rattle function. Replaying
-- with an arbitrary type still requires the declared import.
private def universalLiteral (imports : Bool) (g : Nat → Rattle.Language.Concrete) : Bool := Id.run do
  let d := literal 0
  let some item := d.bodies[0]? | return false
  let types := item.types.push {display := "T",function := none,shape? := some (.param 0)}
  let doc := {d with bodies := #[{item with types}]}
  let .ok c := doc.caller 0 | return false
  let some m := c.root.crate[0]? | return false
  let p : Modes := fun _ _ => (false,false)
  let s := (Scan.ResultBounds.project c.root p (fun _ => False)).bind (some c.target)
  let caller := if imports then c else {c with constants := []}
  return c.target.generics.parameter_count == 1 &&
    Scan.checkArguments false caller m s {} false g

example : ∀ g, universalLiteral true g = true := by rattle_uniform
example : ∀ g, universalLiteral false g = false := by rattle_uniform

-- A returned shared pointer can be dereferenced in the next arm.
-- A plain value contract supplies no bytes and must fail this check.
open Miri.MIR in
private def returnRead (backed : Bool) : Bool := Id.run do
  let some item := (literal 0).bodies[0]? | return false
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let call := TerminatorKind.Call (.Constant ⟨⟨0⟩,none,.Val .ZeroSized 2⟩)
    #[] ⟨1,#[]⟩ (some 1) .Continue .Normal ⟨0⟩
  let load : Statement := ⟨info,.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨1,#[.Deref]⟩) .No)⟩
  let f := {item with
    types := #[{display := "bool",function := none,shape? := some .bool},
      {display := "&bool",function := none,shape? := some (.ref .Not 0)},
      {display := "read",function := some ⟨2,"read",none,none,none⟩}]
    body := ⟨.Runtime .Optimized,0,none,#[0,1],
      #[⟨#[],⟨info,call⟩,false⟩,⟨#[load],⟨info,.Return⟩,false⟩]⟩ }
  let doc : OpenDocument := ⟨"test","test","test",#[f]⟩
  let .ok c := doc.caller 0 | return false
  let some m := c.root.crate[0]? | return false
  let s := (Scan.ResultBounds.project c.root (projectedModes f m) (fun _ => False)).bind (some c.target)
  return !(Scan.resultCells c).isEmpty && Scan.callerCheckWith backed c m s {} backed

example : returnRead true := by decide +kernel
example : !returnRead false := by decide +kernel

private def abstractArgument (shape : Rust.MIR.Ty) (sized : Bool) : Option Bool := do
  let item ← (literal 0).bodies[0]?
  let bb ← item.body.basicBlocks[0]?
  let f := {item with
    types := #[{display := "()", function := none, shape? := some .unit},
      {display := "opaque", function := none, shape? := some shape, sizedFamily? := some sized},
      {display := "bool", function := none, shape? := some .bool}]
    storage := #[], constants := #[]
    body := {item.body with
      locals := #[0,1], argumentCount := 1
      basicBlocks := #[{bb with statements := #[]}]} }
  let _ ← f.check.toOption
  let c ← ({literal 0 with bodies := #[f]}).caller 0 |>.toOption
  return c.representations == [(1,0)] && (← c.root.projected[0]?).types[1]? == some shape &&
    (← c.root.crate[0]?).types[1]? == some (.param 0)

example : abstractArgument (.borrowUnion [2,2]) false = some true := by decide +kernel
example : abstractArgument .borrowFamily true = some true := by decide +kernel
example : abstractArgument .borrowFamily false = none := by decide +kernel
example : abstractArgument .bool true = none := by decide +kernel

open Miri.MIR in
private def threadAccess (ptr : Rust.MIR.Ty) : Option Bool := do
  let item ← (literal 0).bodies[0]?
  let bb ← item.body.basicBlocks[0]?
  let read : Statement := ⟨⟨⟨0⟩,0⟩,.Assign ⟨1,#[]⟩ (.ThreadLocalRef 42)⟩
  let f := {item with
    types := #[{display := "()", function := none, shape? := some .unit},
      {display := "ptr", function := none, shape? := some ptr},
      {display := "bool", function := none, shape? := some .bool}]
    storage := #[], constants := #[]
    body := {item.body with
      locals := #[0,1]
      basicBlocks := #[{bb with statements := #[read,read]}]} }
  let c ← ({literal 0 with bodies := #[f]}).caller 0 |>.toOption
  let [(d,t)] := c.threads | none
  return d.definition == 42 && d.slot == 1 && d.element == 2 &&
    d.mutable == (ptr == .raw .Mut 2) && Scan.callerTypes c d.entry == some ([],t) &&
    (Scan.callerTypes {c with threads := []} d.entry).isNone

example : threadAccess (.ref .Not 2) = some true := by decide +kernel
example : threadAccess (.raw .Mut 2) = some true := by decide +kernel
example : threadAccess (.ref .Mut 2) = none := by decide +kernel

open Miri.MIR in
private def releaseOwner (reporting : Bool) (addressed := false) : Option Bool := do
  let item ← (literal 0).bodies[0]?
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let unwind : UnwindAction := if reporting then .Continue else .Unreachable
  let borrow : Statement := ⟨info,.Assign ⟨2,#[]⟩ (.Ref .Erased .Shared ⟨1,#[]⟩)⟩
  let drop : BasicBlock := ⟨if addressed then #[borrow] else #[],
    ⟨info,.Drop ⟨1,#[]⟩ 1 unwind false none⟩,false⟩
  let f := {item with
    types := #[{display := "()",function := none,shape? := some .unit},
      {display := "Box<bool>",function := none,shape? := some (.boxed 2)},
      {display := "bool",function := none,shape? := some .bool},
      {display := "&Box<bool>",function := none,shape? := some (.ref .Not 1)}]
    storage := #[], constants := #[]
    body := ⟨.Runtime .Optimized,1,none,#[0,1,3],#[drop,⟨#[],⟨info,.Return⟩,false⟩]⟩}
  let c ← ({literal 0 with bodies := #[f]}).caller 0 |>.toOption
  let [(d,t)] := c.releases | none
  let stacked := c.target.body matches .seq (.with_storage ..) .skip
  if addressed then return stacked
  guard (!stacked)
  let m ← c.root.crate[0]?
  let p := linkedModes c.root f m
  let s := (Scan.ResultBounds.project c.root p (fun _ => False)).bind (some c.target)
  return d.owner == 1 && d.element == 2 && d.reporting == reporting && t == .non_null &&
    Scan.callerTypes c d.entry == some ([t],if reporting then .bool else .unit) &&
    Scan.checkBorrow c.root p c.target 2 && Scan.callerCheck c m s &&
    !Scan.callerCheck {c with releases := []} m s &&
    !Scan.callerCheck {c with releases := [({d with reporting := !reporting},t)]} m s

example : releaseOwner true = some true := by decide +kernel
example : releaseOwner false = some true := by decide +kernel
example : releaseOwner true true = some true := by decide +kernel
example : releaseOwner false true = some true := by decide +kernel

open Miri.MIR in
private def readTag (keepRow : Bool) : Option Bool := do
  let item ← (literal 0).bodies[0]?
  let bb ← item.body.basicBlocks[0]?
  let read : Statement := ⟨⟨⟨0⟩,0⟩,.Assign ⟨0,#[]⟩ (.Discriminant ⟨1,#[.Deref]⟩)⟩
  let f := {item with
    types := #[{display := "isize", function := none, shape? := some (.int .isize)},
      {display := "ptr", function := none, shape? := some (.ref .Not 2)},
      {display := "option", function := none, shape? := some (.aggregate .option [3])},
      {display := "bool", function := none, shape? := some .bool}]
    storage := #[], constants := #[]
    body := {item.body with
      argumentCount := 1, locals := #[0,1]
      basicBlocks := #[{bb with statements := #[read]}]} }
  let c ← ({literal 0 with bodies := #[f]}).caller 0 |>.toOption
  let m ← c.root.crate[0]?
  let mode := projectedModes f m
  let s := (Scan.ResultBounds.project c.root mode (fun _ => False)).bind (some c.target)
  let trace := if keepRow then s else {s with accesses := fun _ _ => some ([],[])}
  return Scan.callerCheck c m trace

example : readTag true = some true := by decide +kernel
example : readTag false = some false := by decide +kernel

open Miri.MIR in
private def repeated (len : Nat) : Option Nat := do
  let item ← (literal 0).bodies[0]?
  let st : Statement := ⟨⟨⟨0⟩,0⟩,.Assign ⟨0,#[]⟩ (.Repeat (.Copy ⟨1,#[]⟩) 0)⟩
  let bb ← item.body.basicBlocks[0]?
  let f := {item with
    types := #[{display := "array", function := none, shape? := some (.array 1 3)},
      {display := "bool", function := none, shape? := some .bool}]
    body := {item.body with
      locals := #[0,1], argumentCount := 1
      basicBlocks := #[{bb with statements := #[st]}]}
    repeatLengths? := some #[some (.known len)]}
  let raw ← f.borrowFunction |>.toOption
  let value ← f.forEmission raw |>.toOption
  let .Assign _ (.Repeat _ 0) := (← (← raw.body.basicBlocks[0]?).statements[0]?).kind | none
  let .Assign _ (.Repeat _ n) := (← (← value.body.basicBlocks[0]?).statements[0]?).kind | none
  return n

example : repeated 3 = some 3 := by decide +kernel
example : repeated 2 = none := by decide +kernel

private def wrapper (transparent : Bool) : Option Rust.MIR.Ty := do
  let item ← (literal 0).bodies[0]?
  let nominal := Rust.MIR.Ty.aggregate (.adt "Wrapper" [1]) [1]
  let f := {item with types := #[
    {display := "Wrapper", function := none, shape? := some nominal, manuallyDrop? := some transparent},
    {display := "payload", function := none, shape? := some .bool}]}
  let raw ← f.borrowFunction |>.toOption
  guard (raw.types[0]? == some nominal)
  let value ← f.forEmission raw |>.toOption
  value.types[0]?

example : wrapper true == some (.manuallyDrop 1) := by decide +kernel
example : wrapper false == some (.aggregate (.adt "Wrapper" [1]) [1]) := by decide +kernel

open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow

private def modes : Modes := fun _ _ => (true,true)
private def projected (path : Path) (ret : Nat) : Source where
  accesses _ b :=
    if b == 0 then some ([(0,⟨path,.share 2⟩),(1,⟨[],.write⟩)],[1,2])
    else some ([(ret,⟨[],.move⟩)],[])
  reference i := if i < 2 then some false else none
  outlivesResult _ := False
  permissions := permissions modes

-- The final pointer in an owner chain can end in a scalar load.
-- The allocation needs its own view even without another pointer load.
open Rattle.Language in
private def ownerLeaf (path : Path) (usePointer := true) (overlap := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let finish := if overlap then
      Body.seq (.assign 3 (.load (.deref (.copy 1) .non_null))) .skip else .skip
    let code := Body.seq (.assign 1 (.load (.deref (.copy 0) .non_null)))
      (.seq (.assign 2 (.load (.deref (.copy (if usePointer then 1 else 0)) .bool))) finish)
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[.non_null],.unit,[.non_null,.bool,.non_null],code⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let src := {projected [] 0 with
      reference := fun _ => none
      ownedPath := fun i => if i == 0 then some (field 1) else none
      ownedFields := fun i => if i == 0 then [(path,field 1)] else []}
    (ParameterFields.infer frame src f (nested := true)).any fun a =>
      a.valid frame src f && a.children.any fun ((parent,off),i,child) =>
        i == 0 && off == 0 && a.slot parent == (0,[]) && a.slot child == (0,field 1) &&
        (a.domains.lookup child).any fun cells =>
          cells.any fun cell => cell.offset == 0 && decide (cell.ty = .scalar .bool)

example : ownerLeaf (field 1) := by decide +kernel
example : !ownerLeaf (field 0) := by decide +kernel
example : !ownerLeaf (field 1) false := by decide +kernel
example : !ownerLeaf (field 1) true true := by decide +kernel

-- A suggested edge removal cannot change the trace or make the dispatcher
-- accept a transfer into a missing successor. A runtime flag still needs
-- both edges even if one of them would avoid a loan conflict.
open Rattle.Language Rust.Transfers in
private def branchProof (known : Option Bool) (remove : Control.Omissions) :
    Option (Control.Omissions × Bool) := do
  let image ← (Rust.translate #[returning #[.unit]]).toOption
  let jump := fun k => Body.seq (toBlock 2 k) .skip
  let ret := Body.seq (.return (.constant .unit 0)) .skip
  let test := Body.seq (.cond (.copy 1) (jump 1) (jump 2)) .skip
  let op := match known with
    | some b => Operand.constant .bool b.toNat
    | none => .copy 0
  let decision := Body.seq (.assign 1 (.operand op)) test
  let arms := Arms.arm [0] decision (.otherwise ret)
  let f : Rattle.Language.Function :=
    ⟨⟨0,[]⟩,[.bool],.unit,[.bool,.int .u32],
      .seq (toBlock 2 0) (.seq (.loop (dispatch 2 arms)) .skip)⟩
  let events : List Event := (if known.isSome then [] else [(0,⟨[],.copy⟩)]) ++
    [(1,⟨[],.write⟩),(1,⟨[],.move⟩)]
  let src : Source := {projected [] 1 with
    reference := fun _ => none
    accesses := fun _ j => if j == 0 then some (events,[1,2]) else some ([],[])}
  let F := Linked.frame image f [] (.scalar .unit)
  let calls := DirectCalls.none .empty
  let batch ← Control.registerBatch F src f calls 3 {}
  let reduced := {src with accesses := fun fn j =>
    (src.accesses fn j).map fun (raw,next) => (raw,Control.retain remove j next)}
  return (batch.omissions (),Control.check F reduced f calls 3)

example : branchProof (some true) [(0,2)] = some ([(0,2)],true) := by decide +kernel
example : branchProof (some false) [(0,2)] = some ([(0,1)],false) := by decide +kernel
example : branchProof none [] = some ([],true) := by decide +kernel
example : branchProof none [(0,1)] = some ([],false) := by decide +kernel
example : branchProof none [(0,2)] = some ([],false) := by decide +kernel
example : branchProof (some true) [(0,1),(0,2)] = some ([(0,2)],false) := by decide +kernel

-- The two branches read a scalar component of an initialized nested
-- product. The second switch must be justified by every incoming edge.
open Rattle.Language Rust.Transfers in
private def repeatedWord (row col : Nat) (op : BinaryOp := .eq) (n := 0)
    (test : BinaryOp := .ge) (m := 1) (swap := false) (merge := false) : Bool × Bool := Id.run do
    let some image := (Rust.translate #[returning #[.unit]]).toOption | return (false,false)
    let image := {image with declarations := [⟨50,"Pair",.type_definition (tupleDef 2)⟩]}
    let home := Place.deref (.copy 6) (.generic 2)
    let jump := fun k => Body.seq (toBlock 5 k) .skip
    let check := fun i j cmp bound yes no =>
      Body.seq (.assign 2 (.load (.field_of home 0 i)))
        (.seq (.assign 3 (.extract (.copy 2) 0 j))
          (.seq (.assign 4 (.binary cmp .usize (.copy 3) (.constant .usize bound)))
            (.seq (.cond (.copy 4) (jump yes) (jump no)) .skip)))
    let first := check 0 1 op n (if swap || merge then 1 else 2) (if swap then 2 else 1)
    let arms := Arms.arm [0] first (.arm [1] (check row col test m 2 3)
      (.arm [2] (.seq (.return (.constant .unit 0)) .skip) (.otherwise (.seq .unreachable .skip))))
    let f : Rattle.Language.Function :=
      ⟨⟨0,[.type_term .usize,.named_term 50 [0,0],.named_term 50 [1,1]]⟩,[.generic 2],.unit,
        [.unit,.generic 1,.usize,.bool,.int .u32,.non_null],
        .seq (.with_storage 6 (.generic 2)
          (.seq (.store home (.copy 0)) (.seq (toBlock 5 0) (.seq (.loop (dispatch 5 arms)) .skip)))) .skip⟩
    let reads := fun i => [(0,⟨field i,.copy⟩),(2,⟨[],.write⟩),(2,⟨[],.copy⟩),
      (3,⟨[],.write⟩),(3,⟨[],.copy⟩),(4,⟨[],.write⟩),(4,⟨[],.move⟩)]
    let s : Source := {projected [] 1 with
      reference := fun _ => none
      accesses := fun _ j => match j with
        | 0 => some (reads 0,[1,2])
        | 1 => some (reads row,[2,3])
        | 2 | 3 => some ([],[])
        | _ => none}
    let concrete := Linked.checkFrame image f fun frame =>
      Control.check frame s f (DirectCalls.none .empty) 4
    let symbolic := Symbolic.witness image f && Symbolic.checkCalls image s f (fun _ => none) 4
    return (concrete,symbolic)

example : repeatedWord 0 1 = (true,true) := by decide +kernel
example : repeatedWord 0 1 .lt 3 .ge 3 = (true,true) := by decide +kernel
example : repeatedWord 0 1 .eq 0 .lt 1 true = (true,true) := by decide +kernel
example : repeatedWord 1 1 = (false,false) := by decide +kernel
example : repeatedWord 0 0 = (false,false) := by decide +kernel
example : repeatedWord 0 1 .lt 3 .ge 4 = (false,false) := by decide +kernel
example : repeatedWord 0 1 .eq 0 .ge 1 true = (false,false) := by decide +kernel
example : repeatedWord 0 1 .eq 0 .ge 1 false true = (false,false) := by decide +kernel

open Rust.Storage.Linear in
example : let a : Trail := [(0,0),(0,1)]
    let b : Trail := [(0,1),(0,1)]
    let known := Link.lower .u64 1
    let q := ((start 1).store 6).observeFields 6 [(a,known),(b,.number .u64 0)]
    Control.retains q 6 (.saved [(a,known)]) &&
    !Control.retains q 6 (.saved [(b,known)]) &&
    !Control.retains q 6 (.saved [(a,.lower .u64 3)]) &&
    !Control.retains (q.store 6) 6 (.saved [(a,known)]) &&
    Control.retains (q.store 7) 6 (.saved [(a,known)]) := by decide +kernel

open Rattle.Language Rust.Transfers in
private def guardedDifference (guardedField loadedField bound subtrahend : Nat)
    (reverse := false) (both := false) (proposal : Option Nat := none)
    (edit : Option (Control.Proposal → Control.Proposal) := none)
    (changeTable : Control.Table → Control.Table := id) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let d := Linked.declarations image
    let parent := Concrete.array_of (.scalar (.int (unsigned_word d.target))) 2
    let jump := fun n => Body.seq (toBlock 5 n) .skip
    let ret := Body.seq (.return (.constant .unit 0)) .skip
    let cmp := if reverse then Rvalue.binary .lt .usize (.constant .usize bound) (.copy 1)
      else .binary .ge .usize (.copy 1) (.constant .usize bound)
    let test := Body.seq (.assign 3 (.operand (.copy 0)))
      (.seq (.assign 1 (.extract (.copy 3) 0 guardedField))
        (.seq (.assign 2 cmp) (.seq (.cond (.copy 2) (jump 1) (jump (if both then 1 else 2))) .skip)))
    let read := Body.seq (.assign 4 (.extract (.copy 0) 0 loadedField))
      (.seq (.assign 6 (.binary (.sub .strict) .usize (.copy 4) (.constant .usize subtrahend)))
        (.seq (.assign 7 (.binary (.sub .strict) .usize (.copy 6) (.constant .usize 1))) ret))
    let arms := Arms.arm [0] test (.arm [1] read (.otherwise ret))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.generic 0],.unit,[.usize,.bool,.generic 0,.usize,.int .u32,.usize,.usize],
        .seq (toBlock 5 0) (.seq (.loop (dispatch 5 arms)) .skip)⟩
    let s : Source := {projected [] 1 with
      reference := fun _ => none
      accesses := fun _ j => match j with
        | 0 => some ([(0,⟨[],.copy⟩),(1,⟨[],.write⟩),(1,⟨[],.copy⟩),(2,⟨[],.write⟩),
            (2,⟨[],.move⟩)],[1,2])
        | 1 => some ([(0,⟨[],.copy⟩),(4,⟨[],.write⟩),(4,⟨[],.copy⟩),(6,⟨[],.write⟩),
            (6,⟨[],.copy⟩),(7,⟨[],.write⟩)],[])
        | 2 => some ([],[])
        | _ => none}
    let F := Linked.frame image f [some parent] (.scalar .unit)
    match proposal with
    | none => Control.check F s f (DirectCalls.none .empty) 3 (Ranges.withBounds F s f 3 {})
    | some k =>
        let links : Control.Links := [((0,[(0,loadedField)]),.lower (unsigned_word d.target) k)]
        let batch : Scan.Replay.Rows :=
          { table := (Control.initial s f 3).rows, links := [], bounds := some [(1,links)] }
        let hints := batch.hints {}
        let calls := DirectCalls.none .empty
        match edit with
        | none => (Control.pieces F s f calls 3 hints).all id
        | some change => (Control.registerBatch F s f calls 3 hints).any fun plan =>
            (plan.proposal ()).any fun (table,p) =>
              let claimed := {hints with table := some (changeTable table)}
              (Control.pieces F s f calls 3 claimed (some (change p))).all id

example : guardedDifference 1 1 3 2 := by decide +kernel
example : guardedDifference 0 0 2 2 true := by decide +kernel
example : !guardedDifference 1 0 3 2 := by decide +kernel
example : !guardedDifference 1 1 2 2 := by decide +kernel
example : !guardedDifference 1 1 3 2 false true := by decide +kernel

-- Supplying a bound in a batch never exempts an incoming edge from
-- proving it. A stronger bound or an edge from the false arm fails.
example : guardedDifference 1 1 3 2 (proposal := some 3) := by decide +kernel
example : !guardedDifference 1 1 3 2 (proposal := some 4) := by decide +kernel
example : !guardedDifference 1 1 3 2 false true (some 3) := by decide +kernel
example : !guardedDifference 1 0 3 2 (proposal := some 3) := by decide +kernel

-- Replaying a proposed invariant still checks entry, reachability and
-- the bound supplied by every predecessor. Omitting a reachable row
-- or all its alternatives cannot discharge an instruction.
private def reviseClaim (j : Nat) (edit : Control.RowClaim → Control.RowClaim)
    (p : Control.Proposal) : Control.Proposal :=
  {p with rows := p.rows.map fun (i,c) => (i,if i == j then edit c else c)}

private def replayGuard (edit : Control.Proposal → Control.Proposal) :=
  guardedDifference 1 1 3 2 (proposal := some 3) (edit := some edit)

-- The final liveness table is also only a proposal. Register 6 is
-- assigned inside block 1 and cannot be required at its entry.
private def replayTable (change : Control.Table → Control.Table) :=
  guardedDifference 1 1 3 2 (proposal := some 3) (edit := some id) (changeTable := change)

example : replayTable id := by decide +kernel
example : !replayTable (fun rows => rows.filter (·.1 != 1)) := by decide +kernel
example : !replayTable (fun rows => rows.map fun (j,xs) =>
  (j,if j == 1 then 6 :: xs else xs)) := by decide +kernel
example : !replayTable (fun rows => rows.map fun (j,xs) =>
  (j,if j == 0 then 6 :: xs else xs)) := by decide +kernel
example : replayGuard id := by decide +kernel
example : !replayGuard (reviseClaim 0 fun c => {c with enabled := false}) := by decide +kernel
example : !replayGuard (reviseClaim 1 fun c => {c with enabled := false}) := by decide +kernel
example : !replayGuard (reviseClaim 1 fun c => {c with choices := []}) := by decide +kernel
example : !replayGuard (fun p => {p with rows := p.rows.filter (·.1 != 1)}) := by decide +kernel
example : !guardedDifference 1 1 3 2 (proposal := some 4) (edit := some id) := by decide +kernel

-- A child reborrows the pointer in one field. Check the original
-- receiver, the stored lifetime and the relative writeback after expiry.
private def projectedWrite (permanent mutable equal : Bool) (named : Option Nat := none)
    (stores : Scan.StoreBounds := []) : Bool :=
  let pointer := .behind :: field 0
  let target := pointer ++ [.behind]
  let sibling := .behind :: field 1
  let src : Source := {projected [] 0 with
    reference := fun i => some (decide (i < 2))
    regions := { stores, region := fun slot => if slot.1 == 2 then named else named.map fun _ => 5 }
    fields := fun i => match i with
      | 0 => [(pointer,mutable),(target,!equal),(sibling,false)]
      | 1 => [([.behind],false)]
      | _ => []}
  let before := initialAt src 3
  let values := if permanent then Flow.route before (.promote 2) else before
  let child := issue values ⟨0,1,4,target,true⟩ false
  let put : Route := ⟨[⟨(2,[]),false⟩],(1,[.behind]),[((2,[]),(1,[.behind]))],[],[],[],none⟩
  let released := expire (writeThrough child put) 4
  (Origins.transfer src child put).isSome &&
    (released.lookup (0,target)).bind Origin.root == some (if permanent then .static else .input (2,[])) &&
    (released.lookup (0,sibling)).bind Origin.root == some (.input (0,sibling))

example : projectedWrite true true true := by decide +kernel
example : !projectedWrite false true true := by decide +kernel
example : projectedWrite false true true (some 5) := by decide +kernel
example : !projectedWrite false true true (some 6) := by decide +kernel
example : !projectedWrite true false true := by decide +kernel
example : !projectedWrite true true false := by decide +kernel

-- The origin, destination and each field of a store bound must match.
private def declaredStore (i : Nat) (path : Path) :=
  projectedWrite false true true none [((i,[]),(1,path))]

example : declaredStore 2 [.behind] := by decide +kernel
example : !declaredStore 0 [.behind] := by decide +kernel
example : !declaredStore 2 [.behind,.left] := by decide +kernel
example : !declaredStore 2 [] := by decide +kernel
example : !projectedWrite false true true (some 6) [((2,[]),(1,[.behind]))] := by decide +kernel

private def retainedStore (root : Option Root) (keys : List Rattle.Typing.Key) (limits : List (Option Root)) :=
  let dst : Slot := (1,[.behind])
  let src := {projected [] 0 with regions := {stores := [((0,[]),dst)]}}
  let env : Environment := {initialAt src 2 with
    lookup := fun _ => some ⟨root,keys,true⟩, lenders := fun _ _ => limits}
  let put : Route := ⟨[⟨(2,[]),false⟩],dst,[((2,[]),dst)],[],[],[],none⟩
  (Origins.storeBound src env put (2,[]) dst).isSome

example : retainedStore (some (.input (0,[]))) [] [] := by decide +kernel
example : !retainedStore (some (.input (0,[]))) [7] [] := by decide +kernel
example : !retainedStore (some (.input (0,[]))) [] [none] := by decide +kernel
example : !retainedStore (some .thread) [] [] := by decide +kernel
example : !retainedStore none [] [] := by decide +kernel

open Miri.MIR in
private def erasedView (matched unique : Bool) : Rust.MIR.Function :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let raw : Statement :=
    ⟨info,.Assign ⟨2,#[]⟩ (.Cast .BoxDerefTransmute (.Copy ⟨1,#[.Field 0 2]⟩) 2)⟩
  let take : Statement := ⟨info,.Assign ⟨3,#[]⟩ (.Ref .Erased .Shared ⟨2,#[.Deref]⟩)⟩
  let code := if unique then #[raw,take] else #[raw,take,take]
  ⟨"erasedView",0,#[.borrowFamily,.boxed 0,.raw .Not 0,
    .ref .Not (if matched then 0 else 4),.borrowFamily,.unit],
    ⟨.Runtime .Optimized,1,none,#[5,1,2,3],#[⟨code,⟨info,.Return⟩,false⟩]⟩,#[]⟩

private def viewGuards (matched unique : Bool) :=
  (registerShape (erasedView matched unique) 3).bind fun fields =>
    (fields.find? fun c => c.path == .behind :: field 1).map (·.variants)

-- The hidden component is optional only when the projection can
-- identify the owner, its erased type and the unique borrow.
example : viewGuards true true = some [[.behind]] := by decide +kernel
example : viewGuards false true = some [] := by decide +kernel
example : viewGuards true false = some [] := by decide +kernel

open Miri.MIR in
private def packedView (matched unique duplicate : Bool) : Option (List Path) := do
  let f := erasedView matched unique
  let block ← f.body.basicBlocks[0]?
  let pack : Statement := ⟨⟨⟨0⟩,0⟩,.Assign ⟨4,#[]⟩ (.Aggregate .Tuple #[.Copy ⟨3,#[]⟩])⟩
  let code := block.statements ++ if duplicate then #[pack,pack] else #[pack]
  let body := {f.body with locals := f.body.locals.push 6
                           basicBlocks := #[{block with statements := code}]}
  let packed := {f with body,types := f.types.push (.aggregate (.tuple 1) [3])}
  let fields ← registerShape packed 4
  let payload ← fields.find? fun c => c.path == field 0 ++ .behind :: field 1
  return payload.variants

-- A product must carry the same guard as the erased field it stores.
-- Reassigning the pointer or its carrier precludes this inference.
example : packedView true true false = some [field 0 ++ [.behind]] := by decide +kernel
example : packedView false true false = some [] := by decide +kernel
example : packedView true false false = some [] := by decide +kernel
example : packedView true true true = some [] := by decide +kernel

open Miri.MIR in
private def sliceOrigins (owned move : Bool) (n : Nat) (same := true) (indices := SliceIndices.whole) :
    Option (List (Slot × Slot)) := do
  let op := if move then Operand.Move ⟨1,#[]⟩ else Operand.Copy ⟨1,#[]⟩
  let conv := Rvalue.Cast (.PointerCoercion .Unsize .Implicit) op 5
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let st : Statement := ⟨info,.Assign ⟨2,#[]⟩ conv⟩
  let f : Rust.MIR.Function := ⟨"sliceOrigins",0,
    #[.unit,.ref .Not 0,.array (if same then 1 else 6) n,.slice 1,
      (if owned then .boxed 2 else .ref .Not 2),
      (if owned then .boxed 3 else .ref .Not 3),.ref .Not 0],
    ⟨.Runtime .Optimized,1,none,#[0,4,5],#[⟨#[st],⟨info,.Return⟩,false⟩]⟩,#[]⟩
  let [(_,r)] ← assignment f {indices} 0 0 ⟨2,#[]⟩ conv | none
  return r.links

-- Only a borrowed slice has an outer loan. The box must transfer
-- ownership, and both forms preserve all source elements in order.
example : sliceOrigins true true 2 = some [
    ((0,field 1 ++ elementSlot 0),(2,field 1 ++ [.left])),
    ((0,field 1 ++ elementSlot 1),(2,field 1 ++ [.left]))] := by decide +kernel
example : sliceOrigins false false 2 = some [((0,[]),(2,[])),
    ((0,.behind :: elementSlot 0),(2,[.behind,.left])),
    ((0,.behind :: elementSlot 1),(2,[.behind,.left]))] := by decide +kernel
-- Distinguishing positions in a plain slice must leave every origin
-- in an unrelated slice of references in place.
example : sliceOrigins false false 2 (indices := .positions true 4) =
    sliceOrigins false false 2 := by decide +kernel
example : sliceOrigins true true 2 (indices := .positions false 4) =
    sliceOrigins true true 2 := by decide +kernel
example : sliceOrigins true false 2 = none := by decide +kernel
example : sliceOrigins true true 2 false = none := by decide +kernel
example : sliceOrigins true true 0 = none := by decide +kernel
example : sliceOrigins false false 0 = some [((0,[]),(2,[])),
    ((0,[]),(2,[.behind,.left]))] := by decide +kernel

private def erasedUse (matched absent available expired : Bool) (path : Path) : Bool :=
  let evidence : BorrowEvidence := {permissions := permissions modes, outlives := fun _ => False}
  let s := evidence.source #[erasedView matched true] 0 none
  let slot := (0,field 1 ++ field 1)
  let owner : Environment := {initialAt s 0 with
    absent := fun t => absent && t == slot
    lookup := fun t => if available && t == slot then some ⟨some (.input slot),[],true⟩ else none}
  let view := issue owner ⟨0,3,7,field 1,false⟩ false
  (Origins.operand s (if expired then expire view 7 else view) ⟨(3,path),false⟩).isSome

example : erasedUse true true false false [] := by decide +kernel
example : erasedUse true false true false [] := by decide +kernel
example : !erasedUse true false false false [] := by decide +kernel
example : !erasedUse false true false false [] := by decide +kernel
example : !erasedUse true true false true [] := by decide +kernel
example : !erasedUse true true false false (.behind :: field 1) := by decide +kernel


-- Reborrow an enum with an inactive recursive pointer. The new
-- reference can describe a longer path through the same component.
private def recursivePayload (base : Path) (conditional present sibling : Bool) :=
  let stem := field 0
  let pointer := .behind :: stem
  let leaf := pointer ++ [.behind] ++ field 1
  let src := {projected [] 1 with
    fields := fun i => if i == 1 then [(pointer,false),(leaf,false)] else [(stem,false)]
    variants := fun _ => if conditional then [[.behind]] else []}
  let owner : Environment := {initialAt src 0 with
    absent := fun slot => slot == (0,if sibling then field 1 else stem)
    lookup := fun slot => if present && slot == (0,leaf.drop 1) then some ⟨none,[],false⟩ else none}
  let e := issue owner ⟨0,1,2,[],false⟩ false
  (Origins.operand src e ⟨(1,base),false⟩).isSome

example : recursivePayload [] true false false := by decide +kernel
example : !recursivePayload [] false false false := by decide +kernel
example : !recursivePayload [] true true false := by decide +kernel
example : !recursivePayload [] true false true := by decide +kernel
example : !recursivePayload (.behind :: field 0) true false false := by decide +kernel

-- A typed shared cycle can expose the same fields one level deeper.
-- The outer variant remains a condition on every newly observed path.
private def suffixes (child : Nat) (exclusive : Bool) :=
  let step := .behind :: field 0
  let leaf := .behind :: field 1
  let cs : List Translation.Component :=
    [⟨[],false,[],none,some 2⟩, ⟨step,false,[[.behind]],none,some child⟩,
     ⟨leaf,exclusive,[],none,some 1⟩]
  (Translation.Component.sharedSuffixes cs).find? (fun c => c.path == step ++ leaf)

example : (suffixes 2 false).map (·.variants) = some [[.behind]] := by decide +kernel
example : (suffixes 3 false).isNone := by decide +kernel
example : (suffixes 2 true).isNone := by decide +kernel

-- A shared borrow of a recursive value sees both visible links and
-- the owner's remaining summary. Ambiguous definitions keep the
-- ordinary cutoff and cannot supply this extra dependency.
open Miri.MIR in
private def recursiveView (twice : Bool) (owner := 2) :=
  let f := returning #[.unit,.ref .Not 2,.aggregate (.adt "Chain" [1,0]) [1]]
  let st := StatementKind.Assign ⟨2,#[]⟩ (.Ref .Erased .Shared ⟨1,#[]⟩)
  let code := (if twice then #[st,st] else #[st]).map (Statement.mk ⟨⟨0⟩,0⟩)
  let bb : BasicBlock := ⟨code,⟨⟨⟨0⟩,0⟩,.Return⟩,false⟩
  let m := {f with body := {f.body with locals := #[0,owner,1], basicBlocks := #[bb]}}
  let step := .behind :: field 0
  let tail := step ++ step ++ [.behind] ++ field 1
  (localShape m 2 1).bind fun cs => (cs.find? fun c => c.path == tail).map (·.variants)

example : recursiveView false = some [[.behind],.behind :: field 0 ++ [.behind]] := by decide +kernel
example : recursiveView true = none := by decide +kernel
example : recursiveView false 0 = none := by decide +kernel

-- An exclusive view of a referent through an intermediate pointer
-- keeps the receiver's loan. A sibling result, shared link, expired
-- loan, retained lender or missing loan key is invalid.
private def deepView (exclusive expired split : Bool) (keys : List Rattle.Typing.Key := [])
    (lenders : List (Option Root) := []) :=
  let pointer := .behind :: field 0
  let a : Slot := (1,[])
  let d : Slot := (2,[])
  let src := {projected [] 2 with
    reference := fun _ => some true
    fields := fun i => if i == 1 then [(pointer,exclusive)] else []}
  let owner : Environment := {initialAt src 1 with
    lookup := fun t => if t == (0,field 0) then some ⟨some (.input t),keys,true⟩ else none
    lenders := fun _ _ => lenders}
  let e := issue owner ⟨0,1,3,[],true⟩ false
  let e := if expired then expire e 3 else e
  let view : Reborrows := ⟨[(d,field 0 ++ [.behind])] ++ (if split then [((3,[]),field 1)] else []),none⟩
  let r : Route := ⟨[⟨a,true⟩],d,view.parts.map (fun p => (a,p.1)),[(a,.views view)],[],[],none⟩
  (Origins.view src e r a view).isSome

example : deepView true false false := by decide +kernel
example : !deepView false false false := by decide +kernel
example : !deepView true true false := by decide +kernel
example : !deepView true false true := by decide +kernel
example : !deepView true false false [4] := by decide +kernel
example : !deepView true false false [] [none] := by decide +kernel

-- Borrow one local field through another. Even when the inner
-- pointer has its own loan, the view is local to the frame and
-- depends on both keys. A key cannot be revived by reuse.
private def localView (finish : Option Nat := none) (escape := false)
    (shared := false) (thread := false) (expired := false) (reuse := false) : Option Bool := do
  let ptr := .behind :: field 0
  let a : Slot := (1,[])
  let d : Slot := (2,[])
  let src := {projected [] 2 with
    reference := fun _ => some true
    fields := fun i => if i == 1 then [(ptr,!shared)] else []}
  let named := if escape then some (Root.input a) else none
  let inner := if thread then some Root.thread else named
  let parent := issue (initialAt src 0) ⟨3,0,5,[],true⟩ false (field 0)
  let both := issue parent ⟨0,1,7,[],true⟩ false
  let e := {both with lookup := fun t => (both.lookup t).map fun o =>
    {o with root := if t == a then named else inner}}
  let e := if expired then expire e 5 else e
  let v : Reborrows := ⟨[(d,field 0 ++ [.behind])],none⟩
  let r : Route := {arguments := [⟨a,true⟩], dest := d, links := [(a,d)], requires := [(a,.views v)]}
  let out := writeThrough e r
  let after := (finish.map (expire out)).getD out
  let after := if reuse then issue after ⟨4,3,5,[],true⟩ false else after
  guard (Origins.transfer src e r).isSome
  let o ← after.lookup d
  guard (escape || (o.root.isNone && o.keys.contains 5 && o.keys.contains 7))
  return (Origins.via src after d true).isSome

example : localView (some 9) = some true := by decide +kernel
example : localView (some 7) = some false := by decide +kernel
example : localView (some 5) = some false := by decide +kernel
example : localView (some 5) (reuse := true) = some false := by decide +kernel
example : localView (expired := true) = none := by decide +kernel
example : localView (shared := true) = none := by decide +kernel
example : localView (thread := true) = none := by decide +kernel
example : localView (escape := true) = none := by decide +kernel

-- A captured field has the same event identity when used in an
-- aggregate transfer as in a direct move. A drop is destructive.
private def capturedEvent (access : Access) : Option (List Access) := do
  let f : Rust.MIR.Function := ⟨"owner",0,
    #[.unit,.int .u32,.aggregate (.frame 19 1 []) [1,0],.ref .Mut 2],
    ⟨.Runtime .Optimized,1,none,#[0,3],#[]⟩,#[]⟩
  let p : Miri.MIR.Place := ⟨1,#[.Deref,.Field 0 0]⟩
  return (← visitPlace f .whole p access).map (·.2.action)

example : capturedEvent .move = some [.move] := by decide +kernel
example : capturedEvent .destroy = some [.destroy] := by decide +kernel

-- Taking a conditional payload retires the old lender view even
-- after the receiver expires. A plain return link, a shared receiver,
-- an unconditional cell or a different output field cannot do this.
private def extractPayload (clear exclusive optional moved : Bool)
    (other := false) : Bool :=
  let payload := .right :: field 0
  let nested := .behind :: payload
  let output := if other then field 0 else payload
  let src := {projected [] 2 with
    reference := fun i => if i == 1 then some exclusive else none
    fields := fun i => if i == 1 then [(nested,true)]
      else if i == 0 then [(payload,true)] else [(output,true)]
    variants := fun t => if t.1 == 1 then (if optional then [[.behind]] else []) else [[]]}
  let e := issue (initialAt src 1) ⟨0,1,3,[],exclusive⟩ false
  let r : Route := ⟨[⟨(1,[]),moved⟩],(2,[]),[((1,nested),(2,output))],
    if clear then [((1,[]),.extract)] else [],[],[],none⟩
  let after := expire (writeThrough e r) 3
  (Origins.transfer src e r).isSome &&
    (after.lookup (0,payload)).isNone &&
    (after.lookup (2,output)).bind Origin.root == some (.input (0,payload))

example : extractPayload true true true true := by decide +kernel
example : !extractPayload false true true true := by decide +kernel
example : !extractPayload true false true true := by decide +kernel
example : !extractPayload true true false true := by decide +kernel
example : !extractPayload true true true false := by decide +kernel
example : !extractPayload true true true true true := by decide +kernel

-- After exchanging the entire optional referent, dropping or
-- overwriting the empty value still needs the exclusive parent.
-- Neither a reference nor an absence marker may be invented for
-- an untracked cell. An unconditional parent field blocks the exchange.
private def extractThrough (optional : Bool) (projectedLoan := false) : Bool :=
  let payload := .right :: field 0
  let nested := .behind :: payload
  let path : Path := if projectedLoan then [.behind,.left] else [.behind]
  let original := path ++ payload
  let src := {projected [] 2 with
    reference := fun i => if i < 2 then some true else none
    fields := fun i => if i == 1 then [(nested,true)]
      else if i == 0 then [(original,true)] else [(payload,true)]
    variants := fun t => if t.1 == 1 then [[.behind]]
      else if t.1 == 0 then (if optional then [path] else []) else [[]]}
  let base := initialAt src 1
  let base := {base with lenders := fun s _ =>
    if s == (0,[]) then [some (.input (0,[]))] else []}
  let e := issue base ⟨0,1,3,path,true⟩ false
  let r : Route := {
    arguments := [⟨(1,[]),true⟩], dest := (2,[])
    links := [((1,nested),(2,payload))], requires := [((1,[]),.extract)]}
  let after := expire (writeThrough e r) 3
  (Origins.transfer src e r).isSome &&
    (after.lookup (0,[])).bind Origin.root == some (.input (0,[])) &&
    after.lenders (0,[]) src.kind == [some (.input (0,[]))] &&
    (after.lookup (0,original)).isNone && after.absent (0,original) &&
    !after.absent (0,[.behind,.right,.right]) &&
    (after.lookup (2,payload)).bind Origin.root == some (.input (0,original))

example : extractThrough true := by decide +kernel
example : !extractThrough false := by decide +kernel
example : !extractThrough true true := by decide +kernel

private def checkedRows (rows : SourceRows.Table) (plan : LoanPaths.Plan := []) :=
  let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[.bool],.unit,[.unit],.skip⟩
  let s := {projected [] 0 with reference := fun _ => none}
  SourceRows.bounds rows s modes f (fun _ => False) plan false

-- The table is input evidence. Replaying it still checks the entire
-- reachable graph and rejects a schedule that omits a source access.
private def consumeRow : SourceRows.Row := ⟨0,false,[(0,⟨[],.move⟩)],[1],[]⟩
private def finishRow : SourceRows.Row := ⟨1,false,[],[],[]⟩
example : checkedRows [(0,consumeRow),(1,finishRow)] = some [] := by decide +kernel
example : checkedRows [(0,consumeRow)] = none := by decide +kernel
example : checkedRows [(0,consumeRow),(1,finishRow)] [(0,[])] = none := by decide +kernel
example : checkedRows [(0,consumeRow),(1,{finishRow with events := [(0,⟨[],.copy⟩)]})] =
    none := by decide +kernel

-- A direct batch can use a partial table after comparing every
-- supplied row. Unlisted rows continue to use the original graph.
private def sourceProjection : Rust.Translation.Projection :=
  ⟨{projected [] 0 with returnsAt := fun _ => false},
    fun i => if i == 0 then some (consumeRow.events,[1])
      else if i == 1 then some ([],[]) else none⟩

private def sameRow (r : SourceRows.Row) :=
  (SourceRows.checks sourceProjection [(0,consumeRow),(0,r)]).all id

example : SourceRows.cache sourceProjection [(0,consumeRow)] = sourceProjection :=
  SourceRows.cache_eq (by decide +kernel)
example : (SourceRows.cache sourceProjection [(0,consumeRow)]).rows 1 = some ([],[]) :=
  by decide +kernel
example : sameRow consumeRow := by decide +kernel
example : !sameRow {consumeRow with events := []} := by decide +kernel
example : !sameRow {consumeRow with next := []} := by decide +kernel
example : !sameRow {consumeRow with arm := 1} := by decide +kernel
example : !sameRow {consumeRow with returning := true} := by decide +kernel
example : !sameRow {consumeRow with routes := [(0,⟨[],(0,[]),[],[],[],[],none⟩)]} :=
  by decide +kernel
example : (SourceRows.checks sourceProjection [(2,finishRow)]).all id = false :=
  by decide +kernel

private def cycleReplay (move : Bool) (edges : List FlowCheck.Replay.Edges)
    (cut : Option FlowCheck.Replay.Snapshot := none) (live : FlowCheck.Live.Table := [])
    (paths : Option FlowCheck.Names.Buckets := none) :=
  let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[.bool],.unit,[.unit],.skip⟩
  let metaData := {projected [] 0 with reference := fun _ => none}
  let step := Step.read 0 [] move
  let row := {consumeRow with events := step.source, next := [0]}
  let s := SourceRows.bind [(0,row)] metaData modes (fun _ => False) f
  (FlowCheck.Replay.tests s f modes [(0,[step])] [] {steps := edges.map (·,cut),live,paths}).all id

-- Closing a cycle after a move needs a different initial state. A
-- missing edge, invalid index or leftover work is also rejected.
example : cycleReplay false [[(0,[0])]] := by decide +kernel
example : cycleReplay false [[(0,[])],[(0,[1])]] := by decide +kernel
example : !cycleReplay true [[(0,[0])]] := by decide +kernel
example : cycleReplay false [[(0,[0])]] (paths := some (.leaf [(0,[])])) := by decide +kernel
example : !cycleReplay true [[(0,[0])]] (paths := some (.leaf [(0,[])])) := by decide +kernel
example : !cycleReplay false [[(0,[0])]] (paths := some (.leaf [])) := by decide +kernel
example : !cycleReplay false [[]] := by decide +kernel
example : !cycleReplay false [[(0,[2])]] := by decide +kernel
example : !cycleReplay false [[(0,[])]] := by decide +kernel
example : !cycleReplay false [[(0,[0])],[]] := by decide +kernel

-- A fabricated table cannot omit a read from the entry to a loop.
example : cycleReplay false [[(0,[0])]] (live := [(0,[0])]) := by decide +kernel
example : !cycleReplay false [[(0,[0])]] (live := [(0,[])]) := by decide +kernel
example : !cycleReplay false [[(0,[0])]] (live := [(1,[0])]) := by decide +kernel

private def emptyState : FlowCheck.Replay.Snapshot := {slots := .leaf [], keys := []}
private def invented : FlowCheck.Replay.Snapshot :=
  {emptyState with slots := .leaf [((0,[]),some ⟨some .fresh,[],true⟩,false,[])]}
example : cycleReplay false [[(0,[])],[(0,[1])]] (some emptyState) := by decide +kernel
example : !cycleReplay false [[(0,[])],[(0,[1])]] (some invented) := by decide +kernel
example : !cycleReplay false [[(0,[])],[(0,[1])]]
    (some {emptyState with slots := .leaf [((0,[]),none,true,[])]}) := by decide +kernel
example : !cycleReplay false [[(0,[])],[(0,[1])]]
    (some {emptyState with slots := .leaf [((0,[]),none,false,[some .thread])]}) := by decide +kernel
example : !cycleReplay false [[(0,[])],[(0,[1])]]
    (some {emptyState with pins := [(4,some (0,[.behind]))]}) := by decide +kernel
example : !FlowCheck.Replay.agrees (invented.memory (projected [] 0)) (some emptyState) :=
  by decide +kernel

-- A path beyond the pivot can add a loan, an absence or a lender.
-- Check both directions even if the other memory has empty support.
private def fieldState : FlowCheck.Replay.Snapshot :=
  {emptyState with slots := .split 5 invented.slots (.leaf
    [((5,[]),none,false,[]),((5,[.behind]),none,false,[some .thread])])}
example : (fieldState.env (projected [] 0)).lookup (0,[]) =
    (invented.env (projected [] 0)).lookup (0,[]) := by decide +kernel
example : (fieldState.env (projected [] 0)).lenders (5,[.behind]) (projected [] 0).kind = [some .thread] :=
  by decide +kernel
example : !FlowCheck.Replay.agrees (invented.memory (projected [] 0)) (some fieldState) :=
  by decide +kernel
example : !FlowCheck.Replay.agrees (fieldState.memory (projected [] 0)) (some invented) :=
  by decide +kernel

namespace VisitReplay
open FlowCheck.Replay FlowCheck.Replay.Indexed

private def plan : LoanPaths.Plan := [(0,[.read 0 [] false])]
private def hints : Guide := {steps := [([(0,[])],none),([(0,[])],none),([(0,[2])],none)]}
private def cycle : FlowCheck.Replay.Indexed.Context :=
  let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[.bool],.unit,[.unit],.skip⟩
  let metaData := {projected [] 0 with reference := fun _ => none}
  let row := {consumeRow with events := (Step.read 0 [] false).source, next := [0]}
  let s := SourceRows.bind [(0,row)] metaData modes (fun _ => False) f
  ⟨s,f,modes,plan,[],hints.placeIndex plan⟩

private def input := some cycle
private def visits := rattle_index% hints.steps, plan

-- Two batches with a partial final batch, a fresh successor and a back edge.
rattle_visits checkedCycle := input visits [2]

example : BorrowSafe cycle.src cycle.fn :=
  FlowCheck.Replay.Indexed.sound (c := cycle) (w := visits) rfl (fun _ h => nomatch h)
    (by decide +kernel) (by decide +kernel) checkedCycle

-- A batch may refer to any visit, including one in a later batch.
-- Bounds, actual edges and histories are checked before it can do so.
example : !batch input {visits with representative := .leaf 3} 0 1 := by decide +kernel
example : !batch input {visits with schedule := .leaf []} 0 3 := by decide +kernel
example : !batch input {visits with size := 2} 1 1 := by decide +kernel
example : !batch input {visits with visits := .leaf (visits.visit 0)} 0 1 := by decide +kernel
example : !starts {visits with visits := .leaf (visits.visit 1)} := by decide +kernel
example : !batch none visits 0 1 := by decide +kernel
example : !(approvals (some {cycle with modes := fun _ _ => (false,false)})
    {visits with grants := [(0,[],7)]}).all id := by decide +kernel

private def keyMode : Modes := fun i p =>
  {copyable := false, writable := false, exclusive := fun k => i == 1 && p == [.behind] && k == 7}
example : (requests keyMode [(1,[.behind],7)]).all id := by decide +kernel
example : !(requests keyMode [(1,[.behind],8)]).all id := by decide +kernel
example : !(requests keyMode [(1,[],7)]).all id := by decide +kernel
example : !(requests keyMode [(0,[.behind],7)]).all id := by decide +kernel

end VisitReplay

private def dropOwner (exclusive indirect : Bool) (extra : List Event := []) : Bool :=
  let fn : Rattle.Language.Function := ⟨⟨0,[]⟩,[.non_null],.unit,[.unit,.non_null],.skip⟩
  let target : Path := .behind :: field 0
  let owner := if indirect then 2 else 0
  let borrow : List Event :=
    if indirect then [(0,⟨[.behind],.lend 4⟩),(2,⟨[],.write⟩)] else []
  let src : Source := {projected [] 1 with
    reference := fun i => if i == 0 || i == 2 then some exclusive else none
    fields := fun i => if i == 0 || i == 2 then [(target,false)] else []
    accesses := fun _ _ => some (borrow ++ [(owner,⟨target,.destroy⟩)] ++ extra,[])}
  (FlowCheck.check src fn modes rfl 8).isSome

-- Drop consumes the reference in a field. The old child and the
-- lender cannot read it again, even after a loan has ended.
example : dropOwner true false := by decide +kernel
example : dropOwner true true := by decide +kernel
example : !dropOwner false false := by decide +kernel
example : !dropOwner true true [(2,⟨.behind :: field 0,.copy⟩)] := by decide +kernel
example : !dropOwner true true [(0,⟨.behind :: field 0,.copy⟩)] := by decide +kernel
example : !dropOwner true false [(0,⟨.behind :: field 0,.destroy⟩)] := by decide +kernel
example : !PlaceChecks.verify modes 0 true [⟨.behind :: field 0,.move⟩] := by decide +kernel

-- Moving through a reborrow consumes the exact field of the child
-- and retires the old lender even after the reborrow has ended.
private def takeField (permit writable exclusive : Bool) (duplicate := false)
    (p : Path := .behind :: field 1) : Bool :=
  let modes : Modes := fun i q =>
    {copyable := false, writable, take := i == 1 && q == p && permit}
  let src : Source := {projected [] 0 with
    reference := fun i => some (i >= 2 || exclusive)
    fields := fun i => if i < 2 then [(p,true)] else []
    permissions := permissions modes}
  let e := issue (initialAt src 1) ⟨0,1,4,[.behind],true⟩ false
  let link := ((1,p),(2,[]))
  let r : Route := ⟨[⟨(1,p),true⟩],(2,[]),if duplicate then [link,link] else [link],[],[],[],none⟩
  let out := expire (route e r) 4
  PlaceChecks.permission modes 1 ⟨p,.move⟩ &&
    (Origins.transfer src e r).isSome && (out.lookup (1,p)).isNone &&
    (out.lookup (0,p)).isNone && (out.lookup (0,[])).isNone &&
    (out.lookup (2,[])).bind Origin.root == some (.input (0,p))

example : takeField true true true := by decide +kernel
example : !takeField false true true := by decide +kernel
example : !takeField true false true := by decide +kernel
example : !takeField true true false := by decide +kernel
example : !takeField true true true true := by decide +kernel
example : !takeField true true true false [.behind] := by decide +kernel
example : !takeField true true true false [.behind,.left,.behind] := by decide +kernel

-- Once the owner is retired, writeback still requires both the same
-- original input and the same reference components at the destination.
private def afterTake (owner : Nat) (same : Bool) :=
  let p := .behind :: field 1
  let d := .behind :: field 2
  let src : Source := {projected [] 0 with
    reference := fun _ => some true
    fields := fun i => [(p,true),(d,i == 0 || same)]}
  let e := issue (initialAt src 1) ⟨0,1,4,[.behind],true⟩ false
  let retired := destroyAt e (1,p)
  (Origins.projectedStore src retired (1,d) ⟨some (.input (owner,[])),[4],true⟩).isSome

example : afterTake 0 true := by decide +kernel
example : !afterTake 2 true := by decide +kernel
example : !afterTake 0 false := by decide +kernel

open Miri.MIR in
private def takePermission (exclusive : Bool) (path : Path) :=
  let m := returning #[.ref (if exclusive then .Mut else .Not) 1,
    .aggregate (.frame 0 1 [⟨[0],none⟩]) [2,3,4],.unit,.bool,.aggregate .option [3]]
  ownedCapture m 0 path

example : takePermission true (.behind :: field 1) := by decide +kernel
example : !takePermission false (.behind :: field 1) := by decide +kernel
example : !takePermission true (.behind :: field 0) := by decide +kernel
example : !takePermission true (.behind :: field 2) := by decide +kernel
example : !takePermission true ((.behind :: field 1) ++ [.left]) := by decide +kernel

open Miri.MIR in
private def frameDrop (steps : Array ProjectionElem) (exclusive := true) : Bool :=
  let m := returning #[.ref (if exclusive then .Mut else .Not) 1,
    .aggregate (.frame 0 1 [⟨[1,0],none⟩]) [2,3,4,5],.unit,.bool,
    .aggregate .option [3],.aggregate .option [2]]
  Projection.savedChild m ⟨0,steps⟩

-- The frame records the saved slot for each suspension and the index
-- of the state word separately from the capture fields.
example : frameDrop #[.Deref,.Field 0 3] := by decide +kernel
example : frameDrop #[.Deref,.Downcast none 3,.Field 1 3] := by decide +kernel
example : !frameDrop #[.Deref,.Downcast none 3,.Field 1 2] := by decide +kernel
example : !frameDrop #[.Deref,.Downcast none 4,.Field 1 3] := by decide +kernel
example : !frameDrop #[.Deref,.Field 0 3] false := by decide +kernel
example : !frameDrop #[.Deref,.Field 1 2] := by decide +kernel

open Miri.MIR in
private def savedRange (lo hi : Nat) (exclusive := true) (fromEnd := false) (tag := 3) :=
  let m := returning #[.ref (if exclusive then .Mut else .Not) 1,
    .aggregate (.frame 0 0 [⟨[0],none⟩]) [2,3],.unit,.aggregate .option [4],.array 5 3,.ref .Not 2]
  Projection.savedChild m ⟨0,#[.Deref,.Downcast none tag,.Field 0 4,.Subslice lo hi fromEnd]⟩

example : savedRange 1 3 := by decide +kernel
example : !savedRange 2 1 := by decide +kernel
example : !savedRange 1 4 := by decide +kernel
example : !savedRange 1 3 false := by decide +kernel
example : !savedRange 1 3 true true := by decide +kernel
example : !savedRange 1 3 true false 4 := by decide +kernel

-- The projection records a move. Consumption through a mutable
-- frame additionally needs a well-formed, reference-free saved slot.
open Miri.MIR in
private def frameRead (rest : Array ProjectionElem) (exclusive := true) : Bool :=
  let m := returning #[.ref (if exclusive then .Mut else .Not) 1,
    .aggregate (.frame 0 1 []) [2,3],.int .u32,
    .aggregate (.tuple 2) [4,5],.array 2 2,.ref .Mut 2]
  let place : Miri.MIR.Place := ⟨0,#[.Deref,.Field 0 3] ++ rest⟩
  (visitPlace m .whole place .move).any fun events =>
    events.any (fun e => e.2.action == .move && e.2.path.head? == some .behind) &&
    (Projection.savedPayload m place).any fun t =>
      (shapeWith .whole m m.types.size t).any List.isEmpty

example : frameRead #[.Field 0 4,.ConstantIndex 0 1 false] := by decide +kernel
example : !frameRead #[.Field 0 4,.ConstantIndex 2 3 false] := by decide +kernel
example : !frameRead #[.Field 0 2] := by decide +kernel
example : !frameRead #[.Field 1 5] := by decide +kernel
example : !frameRead #[.Field 1 5,.Deref] := by decide +kernel
example : !frameRead #[.Field 0 4] false := by decide +kernel

open Miri.MIR in
private def replacing (normal unwind : Nat) (exclusive := true) (escape := false) : Bool :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let place := fun i => Place.mk i #[.Deref]
  let write := fun i => Statement.mk info (.Assign (place i) (.Use (.Move ⟨2,#[]⟩) .No))
  let m := returning #[.unit,.ref (if exclusive then .Mut else .Not) 0]
  let body := {m.body with locals := #[0,1,0,1], basicBlocks := #[
    ⟨#[write normal],⟨info,.Return⟩,false⟩,
    ⟨#[write unwind],⟨info,.UnwindResume⟩,true⟩]}
  Projection.replacesPlace {m with body} (place 1) 0 (if escape then .Continue else .Cleanup 1)

example : replacing 1 1 := by decide +kernel
example : !replacing 3 1 := by decide +kernel
example : !replacing 1 3 := by decide +kernel
example : !replacing 1 1 false := by decide +kernel
example : !replacing 1 1 true true := by decide +kernel

open Miri.MIR in
private def replacingThroughField (normal handler : Nat) (other := false)
    (exclusive := true) : Bool :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let m := returning #[.unit,.ref (if exclusive then .Mut else .Not) 2,
    .aggregate (.tuple 2) [3,3],.ref .Mut 0]
  let read := fun i j => Statement.mk info
    (.Assign ⟨i,#[]⟩ (.Use (.Copy ⟨1,#[.Deref,.Field j 3]⟩) .No))
  let put := fun i => Statement.mk info
    (.Assign ⟨i,#[.Deref]⟩ (.Use (.Move ⟨5,#[]⟩) .No))
  let place := Place.mk 2 #[.Deref]
  let body := {m.body with
    argumentCount := 1, locals := #[0,1,3,3,3,0]
    basicBlocks := #[
      ⟨#[read 2 0],⟨info,.Drop place 1 (.Cleanup 2) true none⟩,false⟩,
      ⟨#[read 3 normal,put (if other then 4 else 3)],⟨info,.Return⟩,false⟩,
      ⟨#[read 4 handler,put 4],⟨info,.UnwindResume⟩,true⟩]}
  Projection.replacesPlace (restoreReplacements {m with body}) place 1 (.Cleanup 2)

example : replacingThroughField 0 0 := by decide +kernel
example : !replacingThroughField 1 0 := by decide +kernel
example : !replacingThroughField 0 1 := by decide +kernel
example : !replacingThroughField 0 0 true := by decide +kernel
example : !replacingThroughField 0 0 false false := by decide +kernel

open Rattle.Language in
private def componentMoves (pre : Path) (parts : List Path) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Pair",.type_definition (tupleDef 2)⟩]}
    let pair := Concrete.instance_of 50 (to_args [.scalar .bool,.scalar .bool])
    let parent := Concrete.instance_of 50 (to_args [pair,.scalar .bool])
    (Linear.moveParts (Linked.declarations image) parent pre parts).isSome

example : componentMoves [] [field 1,field 0 ++ field 1] := by decide +kernel
example : componentMoves (field 0) [field 0 ++ field 0,field 0 ++ field 1] := by decide +kernel
example : !componentMoves [] [] := by decide +kernel
example : !componentMoves [] [field 0,field 0] := by decide +kernel
example : !componentMoves [] [field 0,field 0 ++ field 1] := by decide +kernel
example : !componentMoves [] [field 0 ++ field 1,field 0] := by decide +kernel
example : !componentMoves [] [field 0,field 2] := by decide +kernel
example : !componentMoves (field 0) [field 0 ++ field 1,field 1] := by decide +kernel
example : !componentMoves [] [field 0,field 1 ++ [.behind]] := by decide +kernel

open Rattle.Language Rust.Storage.Linear in
private def movePair (first second : Nat) (filled := true) (update : Option Nat := none) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Pair",.type_definition (tupleDef 2)⟩]}
    let pair := Concrete.instance_of 50 (to_args [.scalar .bool,.scalar .bool])
    let loc := Place.deref (.copy 2) (.generic 0)
    let read := fun j => Rvalue.load (.field_of loc 0 j)
    let take := Body.seq (.assign 3 (read first)) (.seq (.assign 4 (read second))
      (.seq (.assign 5 (.binary .eq .bool (.copy 3) (.copy 4))) (.seq (.return (.copy 5)) .skip)))
    let (body,actions) := match update with
      | none => (take,[])
      | some j => ((.seq (.store (.field_of loc 0 j) (.copy 1)) take,
          [(1,⟨[],Access.move⟩),(0,⟨field j,.write⟩)]) : Body × List Event)
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.generic 0,.bool],.bool,[.non_null,.bool,.bool,.bool],body⟩
    let frame := Linked.frame image f [some pair] (.scalar .bool)
    let q := if filled then (start 2).spill 2 0 else start 2
    (Linear.program frame (DirectCalls.none .empty) 2 20 [(2,2,pair)] q
      (actions ++ [(0,⟨[],.move⟩)]) f.body).isSome

example : movePair 0 1 := by decide +kernel
example : movePair 1 0 := by decide +kernel
example : !movePair 0 0 := by decide +kernel
example : !movePair 0 1 false := by decide +kernel
example : movePair 0 1 (update := some 0) := by decide +kernel
example : movePair 0 1 (update := some 1) := by decide +kernel
example : !movePair 1 1 (update := some 1) := by decide +kernel

open Rust.Storage.Linear in
private def cleanup (cap : Bool) (xs : List Event) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[.non_null],.unit,[.unit],.skip⟩
    (Linear.drops (frame := Linked.frame image f [] (.scalar .unit))
      (imports := .one 0 cap []) (n := 1) (edge := terminal) (hs := [])
      (q := start 1) (b := .skip) xs).isSome

-- A storage end can name an uninitialized slot. An erased in-place
-- drop still requires its live exclusive base and a field path.
example : cleanup true [(1,⟨[],.deinit⟩),(0,⟨.behind :: field 0,.destroy⟩)] := by decide +kernel
example : !cleanup true [(2,⟨[],.deinit⟩)] := by decide +kernel
example : !cleanup true [(1,⟨field 0,.deinit⟩)] := by decide +kernel
example : !cleanup false [(0,⟨.behind :: field 0,.destroy⟩)] := by decide +kernel
example : !cleanup true [(0,⟨[.behind],.destroy⟩)] := by decide +kernel
example : !cleanup true [(0,⟨[.behind,.behind],.destroy⟩)] := by decide +kernel
example : !cleanup true [(1,⟨.behind :: field 0,.destroy⟩)] := by decide +kernel

open Rust.Storage.Linear in
private def cleanupHome (filled : Bool) (off : Nat) (trail : Path := [])
    (root := 2) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[.non_null],.unit,[.unit,.non_null],.skip⟩
    let q := if filled then (start 1).spill 2 2 else start 1
    let q := q.point 0 ⟨root,off,.deref (.copy 2) .bool⟩
    (Linear.cleanup (Linked.frame image f [] (.scalar .unit)) .empty [(2,2,.scalar .bool)]
      q (0,⟨.behind :: trail,.destroy⟩)).isSome

-- A stack alias only carries the address. The current home, offset and
-- selected component supply the evidence for a destructive update.
example : cleanupHome true 0 := by decide +kernel
example : !cleanupHome false 0 := by decide +kernel
example : !cleanupHome true 1 := by decide +kernel
example : !cleanupHome true 0 (root := 1) := by decide +kernel
example : !cleanupHome true 0 (field 0) := by decide +kernel
example : !cleanupHome true 0 [.behind] := by decide +kernel

open Rust.Storage.Linear in
private def cleanupResult (cap : Bool) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[.non_null],.unit,[.unit],.skip⟩
    let q := (start 1).record 0 [] (.projected 7 [])
    let args : Rust.References.RegisterTypes :=
      {Rust.References.RegisterTypes.empty with returns := fun _ => .readable (.scalar .bool) cap}
    (Linear.cleanup (Linked.frame image f [] (.scalar .unit)) args [] q (0,⟨[.behind],.destroy⟩)).isSome

example : cleanupResult true := by decide +kernel
example : !cleanupResult false := by decide +kernel

-- The inferred bounds include every enclosing lender. A named result
-- region is still checked even when a caller can supply lifetime facts.
private def lenderBounds (outer : List (Option Root)) (dest : Option Nat := none) :=
  let s := projected [] 1
  let e := {initialAt s 2 with lenders := fun _ _ => outer}
  (Origins.resultRegion s e (2,[]) .static dest).map (·.inputs)

example : lenderBounds [some (.input (1,[])),some (.input (0,[.behind]))] = some [1,0] :=
  by decide +kernel
example : lenderBounds [some .fresh,some .static] = some [] := by decide +kernel
example : lenderBounds [some (.input (2,[]))] = none := by decide +kernel
example : lenderBounds [some (.input (1,[])),none] = none := by decide +kernel
example : lenderBounds [some .thread] = none := by decide +kernel
example : lenderBounds [some (.input (1,[]))] (some 42) = none := by decide +kernel

open Rust.Storage.Linear in
private def loadedPointer (i : Nat) (path : Path) (extra : Pending := []) :=
  let q := {start 0 with pending := (5,1,[.left]) :: extra}
  q.projectPointer 5 [.behind] == some (i,path) &&
    q.canBorrow (.deref (.copy 5) .bool) i path

example : loadedPointer 1 [.left,.behind] := by decide +kernel
example : !loadedPointer 1 [.left] := by decide +kernel
example : !loadedPointer 2 [.left,.behind] := by decide +kernel
example : !loadedPointer 1 [.left,.behind] [(6,0,[])] := by decide +kernel

-- Different locals can match different witnesses at the same program
-- point. The paths of one local must match a single witness together.
private def covered (other pc : Nat) :=
  let fn : Rattle.Language.Function := ⟨⟨0,[]⟩,[.bool,.bool],.unit,[.unit],.skip⟩
  let src : Source := {projected [] 0 with reference := fun _ => none}
  let node := FlowCheck.start src fn
  let names := FlowCheck.Names.index [(0,field 0),(other,field 1)]
  let left := FlowCheck.put node.places (0,⟨field 0,.move⟩)
  let right := FlowCheck.put node.places (other,⟨field 1,.move⟩)
  FlowCheck.covers names 0 node.mem node.places
    [{node with places := left},{node with places := right, pc}]

example : covered 1 0 := by decide +kernel
example : !covered 0 0 := by decide +kernel
example : !covered 1 1 := by decide +kernel

-- A candidate may keep an issued loan through exit only when the
-- proposed schedule never ends it, even on another edge.
example : Scan.retainedLoans
    [(0,[.borrow ⟨0,1,7,[.behind],false⟩,.borrow ⟨2,3,9,[],true⟩]),
     (2,[.finish 2 9])] = [7] := by decide +kernel
example : Scan.retainedLoans
    [(1,[.finish 0 7]),(0,[.borrow ⟨0,1,7,[.behind],false⟩])] = [] := by decide +kernel
example : Scan.retainedLoans [(0,[.finish 0 7])] = [] := by decide +kernel

-- Reissuing a key on a back edge requires a legal end on every incoming
-- path. A stale dereference after the end is invalid even on a later lap.
private def sharedPlaces (touch : Nat) (later lasting : Bool) (otherKey := 5) :=
  let fn : Rattle.Language.Function := ⟨⟨0,[]⟩,[.bool],.unit,[.unit,.non_null],.skip⟩
  let reads : List Event := if later then [(2,⟨[.behind],.copy⟩)] else []
  let src : Source := { projected [] 1 with
    reference := fun i => if i == 2 then some false else none
    regions := {lasting := if lasting then [5] else []}
    accesses := fun _ j => match j with
      | 0 => some ([(0,⟨field 0,.share 5⟩),(0,⟨field 1,.share otherKey⟩),
          (2,⟨[],.write⟩)],[1])
      | _ => some ((0,⟨field touch,.move⟩) :: reads,[]) }
  (FlowCheck.check src fn modes rfl 10).isSome

-- Both shared fields are protected. A disjoint field stays available,
-- and expiry permits moving either field but invalidates the child.
example : sharedPlaces 2 true true := by decide +kernel
example : sharedPlaces 1 false false := by decide +kernel
example : !sharedPlaces 1 true false := by decide +kernel
example : !sharedPlaces 0 false true := by decide +kernel
example : !sharedPlaces 1 false true := by decide +kernel
example : !sharedPlaces 2 true false 6 := by decide +kernel

-- An exclusive subslice suspends access to every selected element
-- through the parent until the last use of the child.
private def lentParts (second touch : Nat) (mutable := true) :=
  let fn : Rattle.Language.Function := ⟨⟨0,[]⟩,[.non_null],.unit,[.unit,.non_null],.skip⟩
  let child (i : Nat) : Path := .behind :: elementSlot i
  let src : Source := {projected [] 1 with
    reference := fun i => if i == 0 then some mutable else if i == 2 then some true else none
    accesses := fun _ j => match j with
      | 0 => some ([(0,⟨child 1,.lend 5⟩),(0,⟨child second,.lend 5⟩),(2,⟨[],.write⟩)],[1])
      | _ => some ([(0,⟨child touch,.copy⟩),(2,⟨[.behind],.copy⟩)],[]) }
  (FlowCheck.check src fn modes rfl 10).isSome

example : lentParts 2 0 := by decide +kernel
example : !lentParts 2 1 := by decide +kernel
example : !lentParts 2 2 := by decide +kernel
example : !lentParts 1 0 := by decide +kernel
example : !lentParts 2 0 false := by decide +kernel

-- A diamond and a back edge revisit the same loan state. The
-- partition budget counts each state once, including the entry.
private def convergingSchedule (fuel : Nat) (missing := false) := Id.run do
  let fn : Rattle.Language.Function := ⟨⟨0,[]⟩,[],.unit,[],.skip⟩
  let src : Source := {projected [] 0 with
    reference := fun _ => none
    accesses := fun _ j => match j with
      | 0 => some ([],[1,2])
      | 1 => some ([],[0,2])
      | 2 => if missing then none else some ([],[0])
      | _ => none}
  let some (plan,copies) := LoanPaths.byLoans src fn 3 fuel | return false
  let expanded := {LoanPaths.copyMetadata 3 src with
    accesses := fun f => LoanPaths.copyRows 3 copies (src.accesses f)}
  return plan.length == 3 && copies.length == 3 &&
    (FlowCheck.check expanded fn modes rfl 3 (some plan)).isSome &&
    (FlowCheck.check expanded fn modes rfl 0 (some plan)).isNone

example : convergingSchedule 3 := by decide +kernel
example : !convergingSchedule 2 := by decide +kernel
example : !convergingSchedule 5 true := by decide +kernel

-- A loan reaches two successors. One still reads the child and the
-- other joins a path on which the loan was never issued. Close it
-- only in the copy that needs the owner's write.
private def edgeEnd (stale lasting : Bool) : Bool := Id.run do
  let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[.bool],.unit,[.unit,.non_null],.skip⟩
  let read : Event := (2,⟨[.behind],.copy⟩)
  let write : Event := (0,⟨[],.write⟩)
  let s : Source := {projected [] 1 with
    reference := fun i => if i == 2 then some false else none
    regions := {lasting := if lasting then [11] else []}
    accesses := fun _ j => match j with
      | 0 => some ([],[1,3])
      | 1 => some ([(0,⟨[],.share 11⟩),(2,⟨[],.write⟩)],[2,3])
      | 2 => some ([read],[])
      | 3 => some (if stale then [write,read] else [write],[])
      | _ => none }
  let some (plan,copies) := LoanPaths.byJoins s f 4 16 | return false
  let expanded := {LoanPaths.copyMetadata 4 s with
    accesses := fun f => LoanPaths.copyRows 4 copies (s.accesses f)}
  return (FlowCheck.check expanded f modes rfl 16 (some plan) (compact := true)).isSome

example : edgeEnd false false := by decide +kernel
example : !edgeEnd true false := by decide +kernel
example : !edgeEnd false true := by decide +kernel

private def loanLoop (stale lasting : Bool) (fuel : Nat := 12) : Bool :=
  let fn : Rattle.Language.Function := ⟨⟨0,[]⟩,[.bool],.unit,[.unit,.non_null],.skip⟩
  let read : Event := (2,⟨[.behind],.copy⟩)
  let write : Event := (0,⟨[],.write⟩)
  let src : Source := { projected [] 1 with
    reference := fun i => if i == 2 then some false else none
    regions := {lasting := if lasting then [11] else []}
    accesses := fun _ j => match j with
      | 0 => some ([(0,⟨[],.share 11⟩),(2,⟨[],.write⟩)],[1])
      | 1 => some (if stale then [write,read] else [read,write],[0,2])
      | _ => some ([],[]) }
  (FlowCheck.check src fn modes rfl fuel).isSome

example : loanLoop false false := by decide +kernel
example : !loanLoop true false := by decide +kernel
example : !loanLoop false true := by decide +kernel
example : !loanLoop false false 1 := by decide +kernel

-- A shared loan covers descendants. Ending it before the move is legal
-- only after its last use and only if the region permits the end.
private def movedChild (stale lasting : Bool) : Bool :=
  let fn : Rattle.Language.Function := ⟨⟨0,[]⟩,[.generic 0],.unit,[.unit,.non_null],.skip⟩
  let read : Event := (2,⟨[.behind],.copy⟩)
  let move : Event := (0,⟨field 0,.move⟩)
  let src : Source := { projected [] 1 with
    reference := fun i => if i == 2 then some false else none
    regions := {lasting := if lasting then [11] else []}
    accesses := fun _ j => match j with
      | 0 => some ([(0,⟨[],.share 11⟩),(2,⟨[],.write⟩)],[1])
      | 1 => some (if stale then [move,read] else [read,move],[])
      | _ => none }
  (FlowCheck.check src fn modes rfl 8).isSome

example : movedChild false false := by decide +kernel
example : !movedChild true false := by decide +kernel
example : !movedChild false true := by decide +kernel

private def sharedRoot : Loan := ⟨0,1,7,[],false⟩
example : LoanPaths.conflict sharedRoot (0,⟨field 0,.write⟩) := by decide +kernel
example : LoanPaths.conflict sharedRoot (0,⟨field 0,.deinit⟩) := by decide +kernel
example : LoanPaths.conflict sharedRoot (0,⟨field 0,.destroy⟩) := by decide +kernel
example : LoanPaths.conflict sharedRoot (0,⟨field 0,.lend 8⟩) := by decide +kernel
example : !LoanPaths.conflict sharedRoot (0,⟨field 0,.copy⟩) := by decide +kernel
example : !LoanPaths.conflict {sharedRoot with path := field 1}
    (0,⟨field 0,.write⟩) := by decide +kernel
example : !LoanPaths.conflict {sharedRoot with path := [.behind]}
    (0,⟨[],.write⟩) := by decide +kernel
example : LoanPaths.conflict {sharedRoot with path := [.behind]}
    (0,⟨[],.move⟩) := by decide +kernel

-- Reissuing a shared loan in a loop must end the previous instance.
-- The entry path has no such loan. An alias of the first instance
-- cannot be used after the next issuance, even with the same key.
private def sharedLoop (stale lasting : Bool) : Bool := Id.run do
  let fn : Rattle.Language.Function :=
    ⟨⟨0,[]⟩,[.bool],.unit,[.unit,.non_null,.non_null],.skip⟩
  let read : Event := (2,⟨[.behind],.copy⟩)
  let alias : Route := ⟨[⟨(2,[]),false⟩],(3,[]),[((2,[]),(3,[]))],[],[],[],none⟩
  let src : Source := { projected [] 1 with
    reference := fun i => if i == 2 || i == 3 then some false else none
    regions := {lasting := if lasting then [11] else []}
    routes := fun i => some (if i == 1 then [(0,alias)] else [])
    accesses := fun _ j => match j with
      | 0 => some ([(0,⟨[],.share 11⟩),(2,⟨[],.write⟩)],[1])
      | 1 => some (alias.events ++ [read],[2])
      | 2 => some ([(0,⟨[],.share 11⟩),(2,⟨[],.write⟩)],[3])
      | 3 => some (if stale then [(3,⟨[.behind],.copy⟩)] else [read],[1])
      | _ => none }
  let some (plan,copies) := LoanPaths.byLoans src fn 4 32 | return false
  let expanded := {LoanPaths.copyMetadata 4 src with
    accesses := fun f => LoanPaths.copyRows 4 copies (src.accesses f)}
  return (FlowCheck.check expanded fn modes rfl 32 (some plan)).isSome

example : sharedLoop false false := by decide +kernel
example : !sharedLoop true false := by decide +kernel
example : !sharedLoop false true := by decide +kernel

-- Reserving an exclusive loan still permits a read before the call
-- on the next block. A different key, path, or an intervening write
-- cannot justify the activation.
private def laterActivation (key : Nat) (path : Path) (write : Bool) :=
  let fn : Rattle.Language.Function := ⟨⟨0,[]⟩,[.bool],.unit,[.unit,.non_null],.skip⟩
  let src : Source := {projected [] 1 with
    reference := fun i => if i == 2 then some true else none
    accesses := fun _ j => match j with
      | 0 => some ([(0,⟨[],.share 11⟩),(2,⟨[],.write⟩)],[1])
      | 1 => some ([(0,⟨[],if write then .write else .copy⟩)],[2])
      | 2 => some ([(0,⟨path,.lend key⟩),(2,⟨[],.move⟩)],[])
      | _ => none }
  (FlowCheck.check src fn modes rfl 12).isSome

example : laterActivation 11 [] false := by decide +kernel
example : !laterActivation 10 [] false := by decide +kernel
example : !laterActivation 11 [.left] false := by decide +kernel
example : !laterActivation 11 [] true := by decide +kernel

-- Row 1 lends to register 2. Row 3 overwrites the owner and is also
-- reachable without the loan. Ending the loan before leaving row 1
-- would invalidate the read on the other branch into row 4.
private def loanDiamond (separate stale lasting : Bool) (joins := false) : Bool := Id.run do
  let fn : Rattle.Language.Function := ⟨⟨0,[]⟩,[.bool],.unit,[.unit,.non_null],.skip⟩
  let read : Event := (2,⟨[.behind],.copy⟩)
  let write : Event := (0,⟨[],.write⟩)
  let src : Source := { projected [] 1 with
    reference := fun i => if i == 2 then some false else none
    regions := {lasting := if lasting then [11] else []}
    accesses := fun _ j => match j with
      | 0 => some ([],[1,2])
      | 1 => some ([(0,⟨[],.share 11⟩),(2,⟨[],.write⟩)],[3,4])
      | 2 => some ([],[3])
      | 3 => some (if stale then [write,read] else [write],[])
      | 4 => some ([read],[])
      | _ => none }
  if !separate then return (FlowCheck.check src fn modes rfl 20).isSome
  let partition := if joins then LoanPaths.byJoins src fn 5 20 else LoanPaths.byLoans src fn 5 20
  let some (plan,copies) := partition | return false
  let expanded := {LoanPaths.copyMetadata 5 src with
    accesses := fun f => LoanPaths.copyRows 5 copies (src.accesses f)}
  return (FlowCheck.check expanded fn modes rfl 20 (some plan)).isSome

example : !loanDiamond false false false := by decide +kernel
example : loanDiamond true false false := by decide +kernel
example : !loanDiamond true true false := by decide +kernel
example : !loanDiamond true false true := by decide +kernel
example : loanDiamond true false false true := by decide +kernel
example : !loanDiamond true true false true := by decide +kernel
example : !loanDiamond true false true true := by decide +kernel
example : LoanPaths.copyRows 3 [(0,1)] (fun _ => some ([],[1,3])) 0 = none :=
  by decide +kernel

-- A recurring initializer reuses the root slot. The fact cannot be
-- attached to an argument or used to modify fields of the binding.
private def recurring (indices : Array Nat) : Option (Bool × Bool) := do
  let item ← (literal 0).bodies[0]?
  let f := {item with
    renewedLocals? := some indices
    body := {item.body with argumentCount := 1, locals := #[0,0,0]}}
  let _ ← f.check.toOption
  let m ← f.borrowFunction.toOption
  let p := projectedModes f m
  return ((p 2 []).2,(p 2 [.left]).2)

example : recurring #[2] = some (true,false) := by decide +kernel
example : recurring #[] = some (false,false) := by decide +kernel
example : recurring #[0] = none ∧ recurring #[1] = none ∧ recurring #[3] = none ∧
    recurring #[2,2] = none := by decide +kernel

-- A mutable source field can survive as a private scalar after
-- optimization. Its evidence is separate from renewed initializers.
private def fragmentSlot (table : Array (Nat × Array Nat)) (t := 1)
    (mutableSlots : Array Nat := #[]) (renewed : Array Nat := #[]) : Option (Bool × Bool × Bool) := do
  let item ← (literal 0).bodies[0]?
  let f := {item with
    types := item.types.push {display := "i32",function := none,shape? := some (.int .i32)}
    mutableLocals? := some mutableSlots
    renewedLocals? := some renewed
    mutableFragments? := some table
    body := {item.body with argumentCount := 1, locals := #[0,1,t]}}
  let _ ← f.check.toOption
  let m ← f.borrowFunction.toOption
  let p := projectedModes f m
  return ((p 2 []).writable,(p 2 [.left]).writable,(p 2 [.behind]).writable)

example : fragmentSlot #[(2,#[0,1])] = some (true,false,false) := by decide +kernel
example : fragmentSlot #[] = some (false,false,false) := by decide +kernel
example : fragmentSlot #[(0,#[1])] = none ∧ fragmentSlot #[(1,#[1])] = none ∧
    fragmentSlot #[(3,#[1])] = none ∧ fragmentSlot #[(2,#[])] = none ∧
    fragmentSlot #[(2,#[0]),(2,#[1])] = none ∧ fragmentSlot #[(2,#[1])] 0 = none ∧
    fragmentSlot #[(2,#[1])] 1 #[2] = none ∧ fragmentSlot #[(2,#[1])] 1 #[] #[2] = none :=
  by decide +kernel

-- The outer loan is read on every iteration. Only the second key
-- must be released before re-entering the header.
private def nestedLoop (keepChild : Bool) : Bool :=
  let fn : Rattle.Language.Function :=
    ⟨⟨0,[]⟩,[.bool,.bool],.unit,[.unit,.non_null,.non_null],.skip⟩
  let src : Source := { projected [] 2 with
    reference := fun i => if i == 3 || i == 4 then some false else none
    regions := {lasting := if keepChild then [12] else []}
    accesses := fun _ j => match j with
      | 0 => some ([(0,⟨[],.share 11⟩),(3,⟨[],.write⟩)],[1])
      | 1 => some ([(3,⟨[.behind],.copy⟩),(1,⟨[],.share 12⟩),(4,⟨[],.write⟩)],[2])
      | _ => some ([(4,⟨[.behind],.copy⟩)],[1]) }
  (FlowCheck.check src fn modes rfl 12).isSome

example : nestedLoop false := by decide +kernel
example : !nestedLoop true := by decide +kernel

private def partLoop (restore : Bool) : Bool :=
  let fn : Rattle.Language.Function := ⟨⟨0,[]⟩,[.bool],.unit,[.unit],.skip⟩
  let read : Event := (0,⟨[.right],.copy⟩)
  let put : Event := (0,⟨[.left],.write⟩)
  let src : Source := { projected [] 1 with
    reference := fun _ => none
    accesses := fun _ j => match j with
      | 0 => some ([(0,⟨[.left],.move⟩)],[1])
      | _ => some (if restore then [read,put] else [read],[0]) }
  (FlowCheck.check src fn modes rfl 8).isSome

-- The sibling stays readable. On the back edge the moved field must
-- have been initialized before the next iteration can move it again.
example : partLoop true := by decide +kernel
example : !partLoop false := by decide +kernel

private def sharedSources (other : Nat) (exclusive split : Bool) (escape := true) : Bool :=
  let a : Flow.Slot := (0,[.left])
  let b : Flow.Slot := (other,[.right])
  let d : Flow.Slot := (2,[])
  let src : Source := {projected [] 0 with
    reference := fun i => if i == 2 then some false else none
    fields := fun i => if i < 2 then [([.left],false),([.right],exclusive)] else []
    regions := {region := fun x => if split && x == b then some 1 else none}}
  let r : Route := ⟨[⟨a,false⟩,⟨b,false⟩],d,[(a,d),(b,d)],[],[],[],none⟩
  let env := initialAt src 2
  (Origins.transfer src env r).isSome &&
    (!escape || (Origins.resultSlot src 2 (route env r) 2 d).map (·.inputs.eraseDups) ==
      some [0,other].eraseDups)

-- Different parameters can supply a shared local. Returning that value
-- requires separate evidence for each possible origin.
example : sharedSources 1 false false false := by decide +kernel
example : !sharedSources 0 true false false := by decide +kernel
example : !sharedSources 0 false true false := by decide +kernel
example : sharedSources 0 false false := by decide +kernel
example : sharedSources 1 false false := by decide +kernel
example : !sharedSources 1 false true := by decide +kernel
example : !sharedSources 1 true false := by decide +kernel
example : !sharedSources 0 true false := by decide +kernel
example : !sharedSources 0 false true := by decide +kernel

-- A consuming effect can leave strictly nested components unobserved.
-- It cannot turn a read, a copy, or a result-bearing route into a drop.
private def consumingEffect (ignored : List Path) (move := true) (out := false)
    (direct := false) : Bool :=
  let src : Source := {projected [] 0 with
    reference := fun i => if direct && i == 1 then some false else none
    fields := fun i => if i == 1 then [([.left],false),([.right],true)] else []}
  let a : Input := ⟨(1,[]),move⟩
  let r : Route := {
    arguments := if out then [a] else []
    effectInput := if out then none else some a
    dest := (2,[])
    links := []
    requires := ignored.map fun p => ((1,p),.unread) }
  (Origins.transfer src (initialAt src 0) r).isSome

example : consumingEffect [[.left],[.right]] := by decide +kernel
example : !consumingEffect [] := by decide +kernel
example : !consumingEffect [[.left]] := by decide +kernel
example : !consumingEffect [[.left],[.right]] false := by decide +kernel
example : !consumingEffect [[.left],[.right]] true true := by decide +kernel
example : !consumingEffect [[.left],[.right],[]] true false true := by decide +kernel
example : !consumingEffect [[.left],[.right],[.behind]] := by decide +kernel

open Rattle.Language Rust.Transfers in
private def pureDrop (reg dst : Nat) (load : Bool) : Bool :=
  ((literal 0).caller 0).toOption.any fun c =>
    let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
    let drop : Miri.MIR.BasicBlock := ⟨#[],⟨info,.Drop ⟨1,#[]⟩ 1 .Continue false none⟩,false⟩
    let m : Rust.MIR.Function := ⟨"dispose",0,#[.unit,.ref .Not 0,.aggregate (.tuple 1) [1]],
      ⟨.Runtime .Optimized,1,none,#[0,2],#[drop,⟨#[],⟨info,.Return⟩,false⟩]⟩,#[]⟩
    let jump := Body.seq (toBlock reg dst) .skip
    let code := if load then Body.seq (.assign 2 (.load (.deref (.copy 0) .non_null))) jump else jump
    let body := Body.seq (toBlock 3 0) (.seq (.loop (dispatch 3 (.arm [0] code (.otherwise .skip)))) .skip)
    Scan.silentDrops {c with target := {c.target with body},root := {c.root with projected := #[m]}} == [0]

example : pureDrop 3 1 false := by decide +kernel
example : !pureDrop 3 1 true := by decide +kernel
example : !pureDrop 3 2 false := by decide +kernel
example : !pureDrop 2 1 false := by decide +kernel

open Rattle.Language Rust.Transfers in
private def replacingJump (target normal cleanup : Nat) (read := false) (replace := true)
    (effect := false) :=
  ((literal 0).caller 0).toOption.any fun c =>
    let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
    let place := fun i => Miri.MIR.Place.mk i #[.Deref]
    let drop := Miri.MIR.TerminatorKind.Drop (place 1) 1 (.Cleanup 2) replace none
    let write := fun i => Miri.MIR.Statement.mk info (.Assign (place i) (.Use (.Move ⟨2,#[]⟩) .No))
    let m := returning #[.unit,.bool,.ref .Mut 1]
    let m := {m with body := ⟨.Runtime .Optimized,3,none,#[0,2,1,2],#[
      ⟨#[],⟨info,drop⟩,false⟩,⟨#[write normal],⟨info,.Return⟩,false⟩,
      ⟨#[write cleanup],⟨info,.UnwindResume⟩,true⟩]⟩}
    let jump := Body.seq (toBlock 4 target) .skip
    let code := if read then Body.seq (.assign 5 (.load (.deref (.copy 0) .bool))) jump else jump
    let body := Body.seq (toBlock 4 0) (.seq (.loop (dispatch 4 (.arm [0] code (.otherwise .skip)))) .skip)
    let effectInfo := {c.root.info with
      dropEffects := fun _ => if effect then some {normal := {}} else none}
    let caller := {c with
      target := {c.target with body}
      root := {c.root with projected := #[m], info := effectInfo}}
    let projected := (Scan.withDiscards caller).root.info
    Scan.silentDrops caller == [0] && sourceEvents m projected 0 == some ([],[1,2]) &&
      [1,2].all fun j => (sourceEvents m projected j).any fun (xs,_) =>
        xs.any fun e => e matches (0,⟨[.behind],.write⟩)

-- Both replacements remain visible. Observing the old value, changing
-- the jump or missing either restoring write invalidates the proposal.
example : replacingJump 1 1 1 := by decide +kernel
example : !replacingJump 1 1 1 true := by decide +kernel
example : !replacingJump 1 1 1 false false := by decide +kernel
example : !replacingJump 1 1 1 (effect := true) := by decide +kernel
example : !replacingJump 2 1 1 := by decide +kernel
example : !replacingJump 1 3 1 := by decide +kernel
example : !replacingJump 1 1 3 := by decide +kernel

open Rattle.Language Rust.Transfers in
private def replacingHome (stmt : Statement) (homes := [3,4]) (base := 3) :=
  let address := Statement.assign 1 (.address_of (.deref (.copy base) .bool))
  let tail := Body.seq stmt (.seq (toBlock 5 2) .skip)
  Scan.replacementSetup homes 5 2 1 (.seq address tail)

-- Building the replacement can use another slot. It cannot touch
-- the old base, consume the fresh pointer or read intervening memory.
example : replacingHome (.store (.deref (.copy 4) .bool) (.copy 6)) := by decide +kernel
example : !replacingHome (.store (.deref (.copy 3) .bool) (.copy 6)) := by decide +kernel
example : !replacingHome (.store (.deref (.copy 4) .bool) (.copy 1)) := by decide +kernel
example : !replacingHome (.assign 7 (.operand (.copy 3))) := by decide +kernel
example : !replacingHome (.assign 7 (.operand (.copy 1))) := by decide +kernel
example : !replacingHome (.assign 7 (.load (.deref (.copy 4) .bool))) := by decide +kernel
example : !replacingHome (.assign 7 (.operand (.copy 6))) [4] := by decide +kernel

open Rattle.Language Rust.Transfers in
private def beforeJump (x : Nat) (rv : Rvalue) :=
  Scan.independentJump 0 3 1 (.seq (.assign x rv) (.seq (toBlock 3 1) .skip))

example : beforeJump 2 (.operand (.constant .bool 0)) := by decide +kernel
example : !beforeJump 0 (.operand (.constant .bool 0)) := by decide +kernel
example : !beforeJump 2 (.operand (.copy 0)) := by decide +kernel
example : !beforeJump 2 (.operand (.copy 3)) := by decide +kernel
example : !beforeJump 2 (.load (.deref (.copy 4) .bool)) := by decide +kernel

-- Stores before a silent drop still need their ordinary access events.
-- A parameter spill, a foreign pointer or the owner itself cannot
-- supply an independent stack slot.
open Rattle.Language Rust.Transfers in
private def writeBeforeJump (base idx addr ptr value : Nat) (spill := false) :=
  let slot := Place.deref (.copy 4) (.generic 0)
  let init := if spill then Body.seq (.store slot (.copy 0)) .skip else .skip
  let body := Body.seq (.with_storage 4 (.generic 0) init) .skip
  let p := Place.element_of (.deref (.copy base) (.generic 0)) (.copy idx)
  let code := Body.seq (.assign addr (.address_of p))
    (.seq (.store (.deref (.copy ptr) .usize) (.copy value)) (.seq (toBlock 6 1) .skip))
  Scan.independentJump 0 6 1 code body

example : writeBeforeJump 4 2 5 5 3 := by decide +kernel
example : !writeBeforeJump 4 2 5 5 3 true := by decide +kernel
example : !writeBeforeJump 1 2 5 5 3 := by decide +kernel
example : !writeBeforeJump 0 2 5 5 3 := by decide +kernel
example : !writeBeforeJump 4 0 5 5 3 := by decide +kernel
example : !writeBeforeJump 4 2 0 0 3 := by decide +kernel
example : !writeBeforeJump 4 2 4 4 3 := by decide +kernel
example : !writeBeforeJump 4 2 5 4 3 := by decide +kernel
example : !writeBeforeJump 4 2 5 5 0 := by decide +kernel
example : !writeBeforeJump 4 2 5 5 6 := by decide +kernel
example : !writeBeforeJump 4 2 6 6 3 := by decide +kernel

-- Field one is released while the reference in field zero is unread.
-- A Box whose payload contains another reference is ineligible.
open Rattle.Language Rust.Transfers in
private def releaseSibling (k arg entry : Nat) (elem := 0) (report := false) :=
  ((literal 0).caller 0).toOption.any fun c =>
    let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
    let blocks : Array Miri.MIR.BasicBlock :=
      #[⟨#[],⟨info,.Drop ⟨1,#[]⟩ 1 .Continue false none⟩,false⟩,⟨#[],⟨info,.Return⟩,false⟩]
    let m : Rust.MIR.Function := ⟨"siblings",0,#[.bool,.ref .Not 0,.boxed elem,.aggregate (.tuple 2) [1,2]],
      ⟨.Runtime .Optimized,0,none,#[0,3],blocks⟩,#[]⟩
    let load := Statement.assign 2 (.load (.field_of (.deref (.copy 1) (.generic 0)) 0 k))
    let code := Body.seq load (.seq (.call 3 (.function entry []) [.copy arg]) (.seq (toBlock 4 1) .skip))
    let loop := Body.seq (toBlock 4 0) (.seq (.loop (dispatch 4 (.arm [0] code (.otherwise .skip)))) .skip)
    let caller := {c with
      target := {c.target with body := .seq (.with_storage 1 (.generic 0) loop) .skip}
      root := {c.root with projected := #[m]}
      releases := [(⟨7,2,elem,report⟩,.non_null)]}
    Scan.releasedFields caller == [(0,7)] &&
      ((Scan.withDiscards caller).root.info.silentDrop 0)

example : releaseSibling 1 2 7 := by decide +kernel
example : !releaseSibling 0 2 7 := by decide +kernel
example : !releaseSibling 1 1 7 := by decide +kernel
example : !releaseSibling 1 2 8 := by decide +kernel
example : !releaseSibling 1 2 7 1 := by decide +kernel
example : !releaseSibling 1 2 7 0 true := by decide +kernel

-- The payload moves before release. The actual release call must
-- consume the same pointer, with an import for that owner and payload.
open Rattle.Language Rust.Transfers in
private def afterTransfer (entry arg : Nat) (declared := true) (elem := 1) (report := false) :=
  ((literal 0).caller 0).toOption.any fun c =>
    let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
    let header : Miri.MIR.Statement :=
      ⟨info,.Assign ⟨2,#[]⟩ (.Cast .BoxDerefTransmute (.Copy ⟨1,#[.Field 0 3]⟩) 3)⟩
    let pick : Miri.MIR.Statement :=
      ⟨info,.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨2,#[.Deref]⟩) .No)⟩
    let blocks : Array Miri.MIR.BasicBlock :=
      #[⟨#[header],⟨info,.Goto 1 #[]⟩,false⟩,
        ⟨#[pick],⟨info,.Drop ⟨1,#[]⟩ 2 .Continue false none⟩,false⟩,
        ⟨#[],⟨info,.Return⟩,false⟩]
    let m : Rust.MIR.Function := ⟨"release",0,#[.bool,.ref .Mut 0,.boxed 1,.raw .Not 1],
      ⟨.Runtime .Optimized,1,none,#[1,2,3],blocks⟩,#[]⟩
    let code := Body.seq (.assign 3 (.load (.deref (.copy 2) .non_null)))
      (.seq (.assign 1 (.operand (.copy 3))) (.seq (.assign 4 (.operand (.copy 0)))
        (.seq (.call 5 (.function entry []) [.copy arg]) (.seq (toBlock 6 2) .skip))))
    let body := Body.seq (toBlock 6 0) (.seq (.loop (dispatch 6 (.arm [1] code (.otherwise .skip)))) .skip)
    let caller := {c with
      target := {c.target with body}
      root := {c.root with projected := #[m]}
      releases := if declared then [(⟨7,2,elem,report⟩,.non_null)] else []}
    let info := (Scan.withDiscards caller).root.info
    Scan.releasedFields caller == [(1,7)] && (sourceEvents m info 1).any fun (xs,_) =>
      xs == [(2,⟨[],.copy⟩),(0,⟨field 1,.move⟩),(1,⟨[],.write⟩),
        (0,⟨field 0,.move⟩),(0,⟨[],.deinit⟩)]

example : afterTransfer 7 4 := by decide +kernel
example : !afterTransfer 8 4 := by decide +kernel
example : !afterTransfer 7 3 := by decide +kernel
example : !afterTransfer 7 4 false := by decide +kernel
example : !afterTransfer 7 4 true 0 := by decide +kernel
example : !afterTransfer 7 4 (report := true) := by decide +kernel

-- A temporary can carry the transferred pointer while its referent
-- is reborrowed for the result. The release must not see the payload.
open Rattle.Language Rust.Transfers in
private def throughTransfer (read dst : Nat) (explicit := false) (extraMove := false) :=
  ((literal 0).caller 0).toOption.any fun c =>
    let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
    let st := fun kind => Miri.MIR.Statement.mk info kind
    let header := st (.Assign ⟨2,#[]⟩ (.Cast .BoxDerefTransmute (.Copy ⟨1,#[.Field 0 4]⟩) 4))
    let pick := st (.Assign ⟨3,#[]⟩ (.Use (.Copy ⟨2,#[.Deref]⟩) .No))
    let result := st (.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨3,#[.Deref]⟩) .No))
    let blocks : Array Miri.MIR.BasicBlock :=
      #[⟨#[header],⟨info,.Goto 1 #[]⟩,false⟩,
        ⟨#[pick,result],⟨info,.Drop ⟨1,#[]⟩ 2 .Continue false none⟩,false⟩,
        ⟨#[],⟨info,.Return⟩,false⟩]
    let m : Rust.MIR.Function := ⟨"transfer",0,#[.bool,.ref .Mut 0,.ref .Mut 1,.boxed 2,.raw .Not 2],
      ⟨.Runtime .Optimized,1,none,#[1,3,4,2],blocks⟩,#[]⟩
    let release := Body.seq (.assign 6 (.operand (.copy 0)))
      (.seq (.call 7 (.function 8 []) [.copy 6]) (.seq (toBlock 9 2) .skip))
    let code := Body.seq (.assign 4 (.load (.deref (.copy 2) .non_null)))
      (.seq (.assign 3 (.operand (.copy 4)))
        (.seq (.assign dst (.load (.deref (.copy read) .non_null)))
          (.seq (.assign 1 (.operand (.copy dst))) release)))
    let body := Body.seq (toBlock 9 0) (.seq (.loop (dispatch 9 (.arm [1] code (.otherwise .skip)))) .skip)
    let facts : BorrowInfo := {
      reborrows := if explicit then [2] else []
      moved := fun j k => extraMove && j == 1 && k == 3}
    let caller := {c with
      target := {c.target with body}
      root := {c.root with projected := #[m],info := facts.consumeFinalUses m (some fun _ _ => true)}
      releases := [(⟨8,3,2,false⟩,.non_null)]}
    let evidence := (Scan.withDiscards caller).root.info
    Scan.releasedFields caller == [(1,8)] && (routesAt m evidence 1).isSome &&
      (sourceEvents m evidence 1).any fun (xs,_) =>
        xs == [(2,⟨[],.copy⟩),(0,⟨field 1,.move⟩),(3,⟨[],.write⟩),
          (3,⟨[.behind,.behind],.lend 3⟩),(1,⟨[],.write⟩),
          (0,⟨field 0,.move⟩),(0,⟨[],.deinit⟩)]

example : throughTransfer 3 5 := by decide +kernel
example : !throughTransfer 0 5 := by decide +kernel
example : !throughTransfer 2 5 := by decide +kernel
example : !throughTransfer 3 0 := by decide +kernel
example : !throughTransfer 3 2 := by decide +kernel
example : !throughTransfer 3 3 := by decide +kernel
example : !throughTransfer 3 9 := by decide +kernel
example : !throughTransfer 3 5 (explicit := true) := by decide +kernel
example : !throughTransfer 3 5 (extraMove := true) := by decide +kernel

-- The pointer used by the load and the allocation passed to the
-- provider must both come from the same field of the spilled input.
open Rattle.Language Rust.Transfers in
private def transferComponent (k ptr arg entry : Nat) (report := false) :=
  ((literal 0).caller 0).toOption.any fun c =>
    let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
    let st := fun kind => Miri.MIR.Statement.mk info kind
    let fieldCopy := st (.Assign ⟨2,#[]⟩ (.Use (.Copy ⟨1,#[.Field 1 2]⟩) .No))
    let header := st (.Assign ⟨3,#[]⟩ (.Cast .BoxDerefTransmute (.Copy ⟨2,#[.Field 0 3]⟩) 3))
    let pick := st (.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨3,#[.Deref]⟩) .No))
    let blocks : Array Miri.MIR.BasicBlock :=
      #[⟨#[fieldCopy,header],⟨info,.Goto 1 #[]⟩,false⟩,
        ⟨#[pick],⟨info,.Drop ⟨1,#[]⟩ 2 .Continue false none⟩,false⟩,
        ⟨#[],⟨info,.Return⟩,false⟩]
    let m : Rust.MIR.Function := ⟨"owner",0,#[.bool,.ref .Mut 0,.boxed 1,.raw .Not 1,
        .aggregate (.tuple 2) [1,2]],
      ⟨.Runtime .Optimized,1,none,#[1,4,2,3],blocks⟩,#[]⟩
    let home := Place.deref (.copy 8) (.generic 0)
    let code := Body.seq (.assign 4 (.load (.deref (.copy ptr) .non_null)))
      (.seq (.assign 1 (.operand (.copy 4))) (.seq (.assign 5 (.load (.field_of home 0 k)))
        (.seq (.call 6 (.function entry []) [.copy arg]) (.seq (toBlock 9 2) .skip))))
    let loop := Body.seq (toBlock 9 0) (.seq (.loop (dispatch 9 (.arm [1] code (.otherwise .skip)))) .skip)
    let caller := {c with
      target := {c.target with body := .seq (.with_storage 8 (.generic 0) (.seq (.store home (.copy 0)) loop)) .skip}
      root := {c.root with projected := #[m]}
      releases := [(⟨7,2,1,report⟩,.non_null)]}
    let info := (Scan.withDiscards caller).root.info
    ownedFields m 0 == [(field 1,field 1)] && Scan.releasedFields caller == [(1,7)] &&
      (routesAt m info 1).isSome && (sourceEvents m info 1).any fun (xs,_) =>
        xs == [(0,⟨field 1 ++ field 1,.move⟩),(1,⟨[],.write⟩),
          (0,⟨field 1 ++ field 0,.move⟩),(0,⟨[],.deinit⟩)]

example : transferComponent 1 3 5 7 := by decide +kernel
example : !transferComponent 0 3 5 7 := by decide +kernel
example : !transferComponent 1 2 5 7 := by decide +kernel
example : !transferComponent 1 3 4 7 := by decide +kernel
example : !transferComponent 1 3 5 8 := by decide +kernel
example : !transferComponent 1 3 5 7 true := by decide +kernel

-- The exclusive loan ends before the binding dies. A live loan of
-- the payload, a borrowed header or any later use blocks the sequence.
private def finishHeader (before after : List Use) (endKey := 1) :=
  PlaceChecks.check (fun _ _ => (true,true)) 1 [] (fun _ => available)
    (before ++ [⟨field 0,.lend 1⟩,⟨[],.endLoan endKey⟩,⟨[],.deinit⟩] ++ after)

example : finishHeader [⟨field 1,.move⟩] [] := by decide +kernel
example : !finishHeader [⟨field 0,.move⟩] [] := by decide +kernel
example : !finishHeader [⟨field 1,.share 2⟩] [] := by decide +kernel
example : !finishHeader [⟨field 1,.move⟩] [] 3 := by decide +kernel
example : !finishHeader [⟨field 1,.move⟩] [⟨[],.inspect⟩] := by decide +kernel
example : !finishHeader [⟨field 1,.move⟩] [⟨field 0,.inspect⟩] := by decide +kernel

open Rattle.Language Rust.Transfers in
private def useHeader (provider receiver : Nat) (report := false) (arg := 2) (target := 1) :=
  ((literal 0).caller 0).toOption.any fun c =>
    let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
    let form : Miri.MIR.Statement :=
      ⟨info,.Assign ⟨2,#[]⟩ (.Ref .Erased (.Mut .Default) ⟨1,#[]⟩)⟩
    let fn : Miri.MIR.Operand := .Constant ⟨⟨0⟩,none,.Val .ZeroSized 3⟩
    let call : Miri.MIR.TerminatorKind := .Call fn #[⟨⟨0⟩,.Move ⟨2,#[]⟩⟩] ⟨3,#[]⟩ (some 1)
      .Continue .Misc ⟨0⟩
    let m : Rust.MIR.Function := ⟨"release",0,#[.unit,.boxed 0,.ref .Mut 1,.fnDef (.direct 9 [])],
      ⟨.Runtime .Optimized,0,none,#[0,1,2,0],
        #[⟨#[form],⟨info,call⟩,false⟩,⟨#[],⟨info,.Return⟩,false⟩]⟩,#[]⟩
    let code := Body.seq (.assign 2 (.address_of (.deref (.copy receiver) .non_null)))
      (.seq (.call 3 (.function 7 []) [.copy arg]) (.seq (toBlock 4 target) .skip))
    let loop := Body.seq (toBlock 4 0) (.seq (.loop (dispatch 4 (.arm [0] code (.otherwise .skip)))) .skip)
    let d : Rust.Translation.Import.Declaration := {
      slot := 3, name := "", definition := provider, entry := 7, reporting := report,
      assembly := none, parameters := [.non_null], result := .unit}
    let caller := {c with
      imports := [d]
      target := {c.target with body := .seq (.with_storage 1 .non_null loop) .skip}
      root := {c.root with projected := #[m]}}
    let root := (Scan.withDiscards caller).root
    Scan.headerReleases caller == [(0,7)] && releaseLoan root 1 1 &&
      !releaseLoan root 1 2 && !releaseLoan root 2 1 && !releaseLoan caller.root 1 1 &&
      (sourceEvents m root.info 0).any fun (xs,_) =>
        xs == [(1,⟨field 0,.lend 1⟩),(2,⟨[],.write⟩),(2,⟨[],.move⟩),
          (3,⟨[],.write⟩),(1,⟨[],.deinit⟩)]

example : useHeader 9 1 := by decide +kernel
example : !useHeader 8 1 := by decide +kernel
example : !useHeader 9 2 := by decide +kernel
example : !useHeader 9 1 true := by decide +kernel
example : !useHeader 9 1 (arg := 1) := by decide +kernel
example : !useHeader 9 1 (target := 0) := by decide +kernel

open Rust.Storage.Linear Rattle.Language in
private def loadedOwner (ptr owner : Nat) (path : Path) (address := false) (changed := false) :=
  let ref := Link.stored 8 [] 1 (1,field 1)
  let q := {start 3 with
    links := fun i p => if i == 2 && p.isEmpty then some ref else none
    filled := fun i => i == 1}
  let q := if changed then q.store 1 else q
  let place := Place.field_of (.deref (.copy 2) .unit) 0 1
  q.viaOwner References.RegisterTypes.empty (.assign 3 (if address then .address_of place else .load place))
    [(ptr,⟨[],.copy⟩),(owner,⟨path,if address then .share 3 else .move⟩)]

example : loadedOwner 2 1 (field 1 ++ field 1) =
    some [(1,⟨field 1 ++ field 1,.move⟩)] := by decide +kernel
example : loadedOwner 2 1 (field 1 ++ field 1) true =
    some [(2,⟨.behind :: field 1,.share 3⟩)] := by decide +kernel
example : loadedOwner 2 0 (field 1 ++ field 1) = none := by decide +kernel
example : loadedOwner 0 1 (field 1 ++ field 1) = none := by decide +kernel
example : loadedOwner 2 1 (field 1 ++ field 0) true = none := by decide +kernel
example : loadedOwner 2 1 (field 1 ++ field 1) (changed := true) = none := by decide +kernel

section
open Rust.Storage.Linear Rattle.Language

-- Inspecting an inner owner through a reloaded stack pointer names
-- its payload. Neither an unrelated home nor a stale name may match.
private def nestedStack (base slot : Nat) (outer path : Path) (changed := false)
    (read := false) :=
  let imports := {References.RegisterTypes.empty with
    contents := fun i _ => if i == 1 || i == 3 then some (field 1) else none}
  let loaded := {start 4 with
    filled := fun i => i == 1
    links := fun i p => if i == 2 && p.isEmpty then some (.stored 9 [] slot (1,field 1)) else none
    pending := [(3,1,outer)]}
  let seen := loaded.put 4 (erasedLink (loaded.inspection imports 3))
  let seen := if changed then seen.store 1 else seen
  let place := Place.field_of (.deref (.copy 4) .unit) 0 0
  seen.viaOwner imports (.assign 5 (if read then .load place else .address_of place))
    [(base,⟨[],.copy⟩),(1,⟨path,if read then .copy else .share 5⟩)]

private def outerField := field 1 ++ field 0
private def innerField := outerField ++ field 1 ++ field 0

example : nestedStack 2 1 outerField innerField =
    some [(4,⟨.behind :: field 0,.share 5⟩)] := by decide +kernel
example : nestedStack 2 0 outerField innerField = none := by decide +kernel
example : nestedStack 3 1 outerField innerField = none := by decide +kernel
example : nestedStack 2 1 (field 0) innerField = none := by decide +kernel
example : nestedStack 2 1 outerField (outerField ++ field 0) = none := by decide +kernel
example : nestedStack 2 1 outerField innerField true = none := by decide +kernel
example : nestedStack 2 1 outerField innerField (read := true) = none := by decide +kernel
example : (Link.inspected 1 1 innerField).outside 1 = false := by decide +kernel
example : (Link.inspected 1 1 innerField).outside 2 = true := by decide +kernel
example : (Link.inspected 1 1 innerField).supported (· == 1) (· == 2) = false := by decide +kernel

end

section
-- A release splits after the header loan. Only the normal edge can
-- write a result. Both edges move the same receiver and retire the owner.
private def cleanupSite : HeaderCall := ⟨1,2,3,4,9,1,some 2,[],none⟩

example : cleanupSite.events none [(6,⟨[],.move⟩),(1,⟨[],.lend 2⟩),(2,⟨[],.write⟩)] =
    some [(6,⟨[],.move⟩),(1,⟨field 0,.lend 2⟩),(2,⟨[],.write⟩)] := by decide +kernel
example : cleanupSite.events (some true) [(2,⟨[],.move⟩),(3,⟨[],.write⟩)] =
    some [(2,⟨[],.move⟩),(3,⟨[],.write⟩),(1,⟨[],.deinit⟩)] := by decide +kernel
example : cleanupSite.events (some false) [(2,⟨[],.move⟩)] =
    some [(2,⟨[],.move⟩),(1,⟨[],.deinit⟩)] := by decide +kernel
example : cleanupSite.events (some false) [(2,⟨[],.move⟩),(3,⟨[],.write⟩)] = none := by decide +kernel
example : cleanupSite.events (some true) [(2,⟨[],.move⟩)] = none := by decide +kernel
example : cleanupSite.events (some false) [(4,⟨[],.move⟩)] = none := by decide +kernel
example : cleanupSite.events none [(1,⟨[],.lend 1⟩),(3,⟨[],.write⟩)] = none := by decide +kernel

-- The physical pointer is a separate source read. It must identify
-- the same owner field on the normal and exceptional exits.
private def nestedSite : HeaderCall :=
  {cleanupSite with ownerPath := outerField, pointer := some (6,field 0)}

private def nestedIssue (ptr : Nat) (pre : Path) :=
  nestedSite.events none [(ptr,⟨[],.copy⟩),(1,⟨pre,.lend 2⟩),(2,⟨[],.write⟩)]

example : nestedIssue 6 outerField =
    some [(6,⟨[],.copy⟩),(1,⟨outerField ++ field 0,.lend 2⟩),(2,⟨[],.write⟩)] := by decide +kernel
example : nestedIssue 5 outerField = none := by decide +kernel
example : nestedIssue 6 (field 1 ++ field 1) = none := by decide +kernel
example : nestedSite.events none [(1,⟨outerField,.lend 2⟩),(2,⟨[],.write⟩)] = none := by decide +kernel
example : nestedSite.events (some true) [(2,⟨[],.move⟩),(3,⟨[],.write⟩)] =
    some [(2,⟨[],.move⟩),(3,⟨[],.write⟩),(1,⟨outerField,.deinit⟩)] := by decide +kernel
example : nestedSite.events (some false) [(2,⟨[],.move⟩)] =
    some [(2,⟨[],.move⟩),(1,⟨outerField,.deinit⟩)] := by decide +kernel

open Rattle.Language Rust.Storage.Linear in
private def releaseField (dst : Nat) (fieldNo : Nat) (retire : Path) (stale := false) :=
  let q := {start 7 with
    filled := fun i => i == 1
    links := fun i p => if i == 6 && p.isEmpty then some (.stored 9 [] 1 (1,field 1)) else none}
  let q := if stale then q.store 1 else q
  let place := Place.field_of (.deref (.copy 6) .unit) 0 fieldNo
  q.viaOwner References.RegisterTypes.empty (.assign dst (.address_of place))
    [(6,⟨[],.copy⟩),(1,⟨outerField ++ field 0,.lend 2⟩),(2,⟨[],.write⟩),
      (2,⟨[],.move⟩),(3,⟨[],.write⟩),(1,⟨retire,.deinit⟩)]

example : (releaseField 2 0 outerField).isSome := by decide +kernel
example : releaseField 5 0 outerField = none := by decide +kernel
example : releaseField 2 1 outerField = none := by decide +kernel
example : releaseField 2 0 [] = none := by decide +kernel
example : releaseField 2 0 outerField true = none := by decide +kernel

open Rattle.Language Rust.Transfers in
private def outcomeRelease (dest landing : Nat) :=
  let yes := Body.seq (.assign dest (.extract (.copy 8) 1 0)) (.seq (toBlock 4 1) .skip)
  let no := Body.seq (toBlock 4 landing) .skip
  Scan.releaseExit cleanupSite 4 8 (.seq (.assign 6 (.variant_of (.copy 8)))
    (.seq (.switch (.copy 6) (.arm [1] yes (.otherwise no))) .skip))

example : outcomeRelease 3 2 := by decide +kernel
example : !outcomeRelease 3 1 := by decide +kernel
example : !outcomeRelease 2 2 := by decide +kernel

-- Restrict an existing call route only for the move of a live
-- receiver. No additional constraint or transfer may disappear.
private def narrowedRelease (normal : Bool) (routes : List (Nat × Route)) :=
  let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
  let form : Miri.MIR.Statement :=
    ⟨info,.Assign ⟨2,#[]⟩ (.Ref .Erased (.Mut .Default) ⟨1,#[]⟩)⟩
  let fn : Miri.MIR.Operand := .Constant ⟨⟨0⟩,none,.Val .ZeroSized 4⟩
  let call : Miri.MIR.TerminatorKind := .Call fn #[⟨⟨0⟩,.Move ⟨2,#[]⟩⟩] ⟨3,#[]⟩ (some 1)
    (.Cleanup 2) .Misc ⟨0⟩
  let m : Rust.MIR.Function := ⟨"release",0,#[.unit,.boxed 3,.ref .Mut 1,.ref .Mut 0,.fnDef (.direct 9 [])],
    ⟨.Runtime .Optimized,0,none,#[0,1,2,0],
      #[⟨#[form],⟨info,call⟩,false⟩,⟨#[],⟨info,.Return⟩,false⟩,
        ⟨#[],⟨info,.UnwindResume⟩,true⟩]⟩,#[]⟩
  headerRoute m {releaseAfter := (· == 0)} 0 2 normal routes

private def priorHeader : Route := {arguments := [⟨(2,[]),true⟩], dest := (3,[]), links := []}
private def checkUnread (rs : Option (List (Nat × Route))) : Bool := Id.run do
  let some [(2,r)] := rs | return false
  return r.inputs == priorHeader.inputs && !r.writesResult && r.unread == [(2,.behind :: field 1)]

example : checkUnread (narrowedRelease true [(2,priorHeader)]) := by decide +kernel
example : checkUnread (narrowedRelease false []) := by decide +kernel
example : narrowedRelease true [] = none := by decide +kernel
example : narrowedRelease true [(1,priorHeader)] = none := by decide +kernel
example : narrowedRelease true [(2,{priorHeader with links := [((2,[]),(3,[]))]})] =
    none := by decide +kernel
example : narrowedRelease true [(2,{priorHeader with requires := [((2,[]),.outsideFrame)]})] =
    none := by decide +kernel

end

-- Recovering the logical owner gives the physical write its source
-- name. The provider must separately supply an exclusive share.
open Rattle.Language Rust.Storage.Linear in
private def reloadedWrite (cap : Bool) (owner := 1) (changed := false) (ptr := 2) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[],.unit,[.unit,.non_null,.raw_pointer],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let place := Place.deref (.copy 2) .bool
    let imports := {References.RegisterTypes.empty with
      returns := fun e => if e.id == 7 then .readable (.scalar .bool) cap else .value}
    let base := {start 3 with
      filled := fun i => i == 1
      links := fun i p => if i == 2 && p.isEmpty then some (.stored 7 [] 1 (1,field 1)) else none}
    let q := if changed then base.store 1 else base
    let raw := [(ptr,⟨[],.copy⟩),(owner,⟨field 1,.write⟩)]
    (Linear.writer frame imports [] q place).any fun writer =>
      q.viaOwner imports (.store place (.constant .bool 1)) raw ==
        some [(writer.name,⟨writer.path,.write⟩)]

example : reloadedWrite true := by decide +kernel
example : !reloadedWrite false := by decide +kernel
example : !reloadedWrite true 0 := by decide +kernel
example : !reloadedWrite true (changed := true) := by decide +kernel
example : !reloadedWrite true (ptr := 0) := by decide +kernel


open Rattle.Language Rust.Storage.Linear in
private def spillInput (contents : Option Path) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let home := Place.deref (.copy 1) .non_null
    let body := Body.seq (.with_storage 1 .non_null
      (.seq (.store home (.copy 0))
        (.seq (.assign 2 (.load home))
          (.seq (.assign 3 (.operand (.copy 2)))
            (.seq (.assign 4 (.load (.deref (.copy 3) .bool))) .skip))))) .skip
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.non_null],.bool,[.non_null,.non_null,.raw_pointer,.bool],body⟩
    let frame := Linked.frame image f [] (.scalar .bool)
    let base := {References.RegisterTypes.empty with
      contents := fun i d => if i == 0 && d == 0 then contents else none}
    let args := Footprints.infer frame f base
    let q := (start 1).spill 1 0 (.root 0)
    let links := Control.loadedLinks frame args [(1,1,.scalar .non_null)] q [] home
    decide (args.fields 0 = [(0,.scalar .bool)]) &&
      links == [([],.address (identityAddress 0))]

example : spillInput (some (field 1)) := by decide +kernel
example : !spillInput none := by decide +kernel

open Rattle.Language Rust.Transfers in
private def takeBeforeDrop (shared extra replace : Bool) (index : Nat) : Bool :=
  ((literal 0).caller 0).toOption.any fun c =>
    let atSite : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
    let pick : Miri.MIR.Statement :=
      ⟨atSite,.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨1,#[.Field 0 1]⟩) .No)⟩
    let drop : Miri.MIR.BasicBlock :=
      ⟨#[pick],⟨atSite,.Drop ⟨1,#[]⟩ 1 .Continue replace none⟩,false⟩
    let ptr := Rust.MIR.Ty.ref (if shared then .Not else .Mut) 0
    let m : Rust.MIR.Function := ⟨"take",0,#[.unit,ptr,.aggregate (.tuple 1) [1]],
      ⟨.Runtime .Optimized,1,none,#[1,2],#[drop,⟨#[],⟨atSite,.Return⟩,false⟩]⟩,#[]⟩
    let jump := Body.seq (toBlock 3 1) .skip
    let next := if extra then Body.seq (.assign 2 (.extract (.copy 0) 0 0)) jump else jump
    let code := Body.seq (.assign 1 (.extract (.copy 0) 0 index)) next
    let body := Body.seq (toBlock 3 0) (.seq (.loop (dispatch 3 (.arm [0] code (.otherwise .skip)))) .skip)
    let caller := {c with target := {c.target with body},root := {c.root with projected := #[m]}}
    let info := (Scan.withSilentDrops caller).root.info
    Scan.silentDrops caller == [0] && (sourceEvents m info 0).any fun (xs,next) =>
      next == [1] && xs matches [(0,⟨_,.move⟩),(1,⟨[],.write⟩),(0,⟨[],.deinit⟩)]

example : takeBeforeDrop false false false 0 := by decide +kernel
example : !takeBeforeDrop true false false 0 := by decide +kernel
example : !takeBeforeDrop false true false 0 := by decide +kernel
example : !takeBeforeDrop false false true 0 := by decide +kernel
example : !takeBeforeDrop false false false 1 := by decide +kernel

private def alternatives (exclusive : Bool) (limit : Nat) :=
  let fn : Rattle.Language.Function := ⟨⟨0,[]⟩,[.non_null,.non_null],.non_null,[.non_null],.skip⟩
  let a : Flow.Slot := (0,[])
  let b : Flow.Slot := (1,[])
  let d : Flow.Slot := (2,[])
  let r : Route := ⟨[⟨a,false⟩,⟨b,false⟩],d,[(a,d),(b,d)],[],[],[],none⟩
  let base : Source := {projected [] 0 with
    reference := fun i => some (i == 1 && exclusive)
    routes := fun _ => some [(0,r)]
    accesses := fun _ _ => some (r.events ++ [(2,⟨[],.move⟩)],[])}
  if Scan.splitOrigins base [0] limit then
    (LoanPaths.check (base.distinguish 1) fn modes rfl 2).map (·.inputs.eraseDups)
  else none

-- Each possible result contributes its own outlives obligation.
example : alternatives false 2 = some [0,1] := by decide +kernel
example : alternatives false 1 = none := by decide +kernel
example : alternatives true 2 = none := by decide +kernel

-- Shared alternatives stay usable until the first contributing loan
-- ends. Their receiver bounds also survive the assignment.
private def sharedJoin (ending : Option Nat) (exclusive absent : Bool)
    (common := false) : Bool :=
  let src : Source := {projected [] 0 with reference := fun i => some (i == 1 && exclusive)}
  let a : Flow.Slot := (0,[])
  let b : Flow.Slot := (1,[])
  let d : Flow.Slot := (2,[])
  let r : Route := ⟨[⟨a,false⟩,⟨b,false⟩],d,[(a,d),(b,d)],[],[],[],none⟩
  let env : Flow.Environment := {
    lookup := fun s => if s == a then some ⟨some (.input a),[6],true⟩
      else if s == b then some ⟨some (.input (if common then a else b)),[7],true⟩ else none
    active := fun k => some ⟨⟨3,if k == 6 then 0 else 1,k,[],false⟩,false⟩
    absent := fun i => i == b && absent
    lenders := fun s _ => [some (.input s)] }
  let next := route env r
  let check := match ending with
    | none => next
    | some k => expire next k
  (Origins.transfer src env r).isSome && (Origins.via src check d false).isSome &&
    (check.lookup d).any (fun o => o.keys == [6,7] &&
      o.root == some (if common then .input a else .choices a [b])) &&
    check.lenders d src.kind == [some (.input a),some (.input b)]

example : sharedJoin none false false := by decide +kernel
example : sharedJoin none false false true := by decide +kernel
example : !sharedJoin (some 6) false false := by decide +kernel
example : !sharedJoin (some 7) false false := by decide +kernel
example : !sharedJoin none true false := by decide +kernel
example : !sharedJoin none false true := by decide +kernel

private def escaping (path : Path) (ret : Nat) (fuel : Nat) (plan : Option LoanPaths.Plan := none) :=
  let fn : Rattle.Language.Function := ⟨⟨0,[]⟩,[.non_null],.non_null,[.non_null],.skip⟩
  (LoanPaths.check (projected path ret) fn modes rfl fuel plan).map (·.inputs.eraseDups)

-- A reference to the input's pointee can escape with its lifetime bound.
-- A loan of the input binding, a wrong return slot, or a cutoff cannot.
example : escaping [.behind] 1 2 = some [0] := by decide +kernel
example : escaping [] 1 2 = none := by decide +kernel
example : escaping [.behind] 0 2 = none := by decide +kernel
example : escaping [.behind] 1 1 = none := by decide +kernel

-- A proposed schedule cannot skip an event, fabricate a loan end,
-- or return a different register on one of the two outgoing paths.
example : escaping [.behind] 1 2 (some [(0,[])]) = none := by decide +kernel
example : escaping [.behind] 1 2 (some [(1,[.finish 0 17,.giveBack 1])]) = none := by decide +kernel
example : escaping [.behind] 1 2 (some [(2,[.giveBack 0])]) = none := by decide +kernel
example : escaping [.behind] 1 2 (some [(2,[.giveBack 1])]) = some [0] := by decide +kernel

private def releaseAtConflict (stale lasting : Bool) (observe := false) : Bool :=
  let fn : Rattle.Language.Function := ⟨⟨0,[]⟩,[.bool],.unit,[.unit,.non_null],.skip⟩
  let read : Event := if observe then (2,⟨[],.header⟩) else (2,⟨[.behind],.copy⟩)
  let consume : Event := (0,⟨[],.move⟩)
  let s : Source := {
    projected [] 0 with
    reference := fun i => if i == 2 then some false else none
    regions := {lasting := if lasting then [7] else []}
    accesses := fun _ j => match j with
      | 0 => some ([(0,⟨[],.share 7⟩),(2,⟨[],.write⟩)],[1])
      | _ => some (if stale then [consume,read] else [read,consume],[]) }
  (LoanPaths.check s fn modes rfl 2).isSome

-- A consuming access on the next edge can end a short loan. Expiring
-- a lasting loan or subsequently dereferencing the child is forbidden.
example : releaseAtConflict false false := by decide +kernel
example : !releaseAtConflict true false := by decide +kernel
example : !releaseAtConflict false true := by decide +kernel
example : releaseAtConflict false false true := by decide +kernel
example : !releaseAtConflict true false true := by decide +kernel

private def branchLoan (stale lasting : Bool) : Bool :=
  let fn : Rattle.Language.Function := ⟨⟨0,[]⟩,[.bool],.unit,[.unit,.non_null],.skip⟩
  let s : Source := {
    projected [] 0 with
    reference := fun i => if i == 2 then some false else none
    regions := {lasting := if lasting then [7] else []}
    accesses := fun _ j => match j with
      | 0 => some ([],[1,2])
      | 1 => some ([(0,⟨[],.share 7⟩),(2,⟨[],.write⟩)],[3])
      | 2 => some ([],[3])
      | _ => some ([(0,⟨[],.move⟩)] ++ (if stale then [(2,⟨[.behind],.copy⟩)] else []),[]) }
  (LoanPaths.check s fn modes rfl 3).isSome

example : branchLoan false false := by decide +kernel
example : !branchLoan true false := by decide +kernel
example : !branchLoan false true := by decide +kernel

-- The two uses of local 40 must stay in order across a sparse partition.
example : PlaceChecks.partition modes 1 8 0 64
    [(40,⟨[],.write⟩),(0,⟨[],.move⟩),(40,⟨[],.move⟩)] := by decide +kernel
example : !PlaceChecks.partition modes 1 8 0 64
    [(40,⟨[],.move⟩),(0,⟨[],.move⟩),(40,⟨[],.write⟩)] := by decide +kernel

-- Inline observation may coexist with a live loan beyond a dereference.
-- A normal read or inspection still checks the entire subtree.
example : PlaceChecks.verify modes 0 true
    [⟨[.behind,.left],.lend 7⟩,⟨[],.header⟩,release 7,⟨[],.move⟩] := by decide +kernel
example : PlaceChecks.verify modes 0 true
    [⟨[.left,.behind,.left],.lend 7⟩,⟨[.left],.header⟩] := by decide +kernel
example : !PlaceChecks.verify modes 0 true
    [⟨[.behind,.left],.lend 7⟩,⟨[],.inspect⟩] := by decide +kernel
example : !PlaceChecks.verify modes 0 true
    [⟨[.behind,.left],.lend 7⟩,⟨[],.copy⟩] := by decide +kernel
example : !PlaceChecks.verify modes 0 true
    [⟨[.behind,.left],.lend 7⟩,⟨[.behind],.header⟩] := by decide +kernel
example : !PlaceChecks.verify modes 0 true
    [⟨[.left],.lend 7⟩,⟨[],.header⟩] := by decide +kernel
example : !PlaceChecks.verify modes 0 true
    [⟨[],.lend 7⟩,⟨[.left],.header⟩] := by decide +kernel
example : !PlaceChecks.verify modes 0 true
    [⟨[.left],.move⟩,⟨[],.header⟩] := by decide +kernel
example : !PlaceChecks.verify modes 0 false [⟨[],.header⟩] := by decide +kernel
example : !LoanPaths.conflict ⟨0,1,7,[.behind,.left],true⟩ (0,⟨[],.header⟩) := by decide +kernel
example : LoanPaths.conflict ⟨0,1,7,[.behind,.left],true⟩ (0,⟨[],.inspect⟩) := by decide +kernel
example : LoanPaths.conflict ⟨0,1,7,[.left],true⟩ (0,⟨[],.header⟩) := by decide +kernel

-- A sibling remains readable while an exclusive loan is live. Moving
-- the parent needs an end, and a partial move must first be repaired.
example : PlaceChecks.verify modes 0 true
    [⟨[.left],.lend 7⟩,⟨[.right],.copy⟩,release 7,⟨[],.move⟩] := by decide +kernel
example : !PlaceChecks.verify modes 0 true [⟨[.left],.lend 7⟩,⟨[],.move⟩] := by decide +kernel
example : !PlaceChecks.verify modes 0 true [⟨[.left],.move⟩,⟨[],.copy⟩] := by decide +kernel
example : PlaceChecks.verify modes 0 true
    [⟨[.left],.move⟩,⟨[.left],.write⟩,⟨[],.copy⟩] := by decide +kernel

open Rattle.Language in
private def branchSuffix (i : Local) (abort allowed : Bool) (suffix : Linear.Trace := []) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let arm := if abort then Body.seq (.abort .user_abort) .skip else .skip
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.bool,.bool],.bool,[.bool],
       .seq (.cond (.copy 0) arm arm) (.seq (.return (.copy i)) .skip)⟩
    let s : Source := {projected [] 0 with
      accesses := fun _ _ =>
        some ((0,⟨[],.copy⟩) :: (if abort then suffix else [(1,⟨[],.move⟩)]),[])}
    let args : References.RegisterTypes := {References.RegisterTypes.empty with
      effects := fun op => match op with | .abort .user_abort => allowed | _ => false}
    Linear.check (Linked.frame image f [] (.scalar .bool)) s f args

-- A normal continuation must use the recorded, live register. An abort
-- skips the suffix but still needs its explicit effect permission.
example : branchSuffix 1 false false := by decide +kernel
example : !branchSuffix 0 false false := by decide +kernel
example : !branchSuffix 2 false false := by decide +kernel
example : branchSuffix 2 true true := by decide +kernel
example : !branchSuffix 2 true false := by decide +kernel
example : branchSuffix 2 true true [(2,⟨[],.write⟩)] := by decide +kernel
example : !branchSuffix 2 true false [(2,⟨[],.write⟩)] := by decide +kernel
example : !branchSuffix 2 true true [(2,⟨[],.copy⟩)] := by decide +kernel
example : branchSuffix 2 true true [(1,⟨[],.move⟩)] := by decide +kernel
example : !branchSuffix 2 true true [(2,⟨[],.move⟩)] := by decide +kernel
example : !branchSuffix 2 true false [(1,⟨[],.move⟩)] := by decide +kernel

open Rattle.Language in
private def constantBranch (bits : Nat) (allowed : Bool) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[],.unit,[.unit],
        .seq (.cond (.constant .bool bits) .skip (.seq (.abort .user_abort) .skip))
          (.seq (.return (.constant .unit 0)) .skip)⟩
    let s : Source := {projected [] 0 with accesses := fun _ _ => some ([],[])}
    let args := {References.RegisterTypes.empty with
      effects := fun op => match op with | .abort .user_abort => allowed | _ => false}
    Linear.check (Linked.frame image f [] (.scalar .unit)) s f args

example : constantBranch 1 false := by decide +kernel
example : !constantBranch 0 false := by decide +kernel
example : constantBranch 0 true := by decide +kernel
example : !constantBranch 2 true := by decide +kernel

open Rattle.Language in
private def switchSuffix (i : Local) (badDefault : Bool) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let other := if badDefault then Body.seq (.return (.copy 2)) .skip else .skip
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.int .u32,.bool],.bool,[.bool],
       .seq (.switch (.copy 0) (.arm [0] .skip (.otherwise other)))
         (.seq (.return (.copy i)) .skip)⟩
    let s : Source := {projected [] 0 with
      accesses := fun _ _ => some ([(0,⟨[],.copy⟩),(1,⟨[],.move⟩)],[])}
    Linear.check (Linked.frame image f [] (.scalar .bool)) s f .empty

example : switchSuffix 1 false := by decide +kernel
example : !switchSuffix 2 false := by decide +kernel
example : !switchSuffix 1 true := by decide +kernel

open Rattle.Language Rust.Transfers in
private def joinCheck (bypass cycle : Bool) (table : Option Control.Table := none)
    (splitRows := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let jump := fun n => Body.seq (toBlock 2 n) .skip
    let put := Body.seq (.assign 1 (.operand (.constant .bool 1))) (jump 3)
    let last := if cycle then jump 0 else Body.seq (.return (.copy 1)) .skip
    let arms : Arms := .arm [0] (.seq (.cond (.copy 0) (jump 1) (jump 2)) .skip)
      (.arm [1] put (.arm [2] (if bypass then jump 3 else put) (.otherwise last)))
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.bool],.bool,[.bool,.int .u32],.seq (toBlock 2 0) (.seq (.loop (dispatch 2 arms)) .skip)⟩
    let s : Source := {
      projected [] 1 with
      reference := fun _ => none
      accesses := fun _ j => match j with
        | 0 => some ([(0,⟨[],.copy⟩)],[1,2])
        | 1 => some ([(1,⟨[],.write⟩)],[3])
        | 2 => some (if bypass then [] else [(1,⟨[],.write⟩)],[3])
        | _ => if cycle then some ([],[0]) else some ([(1,⟨[],.move⟩)],[]) }
    let frame := Linked.frame image f [] (.scalar .bool)
    if splitRows then (Control.pieces frame s f (DirectCalls.none .empty) 4 {table}).all id
    else Control.check frame s f (DirectCalls.none .empty) 4 {table}

-- Both predecessors must establish the return register. The back edge
-- needs only the parameter, which remains available along both paths.
example : joinCheck false false := by decide +kernel
example : !joinCheck true false := by decide +kernel
example : joinCheck true true := by decide +kernel

-- A later write ends a register's incoming lifetime. The sparse copy
-- of the loop still needs its back edge and the read on the exit.
open Rattle.Language in
private def sparseLive : Control.Table :=
  let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[.bool,.bool],.bool,[.bool],.skip⟩
  let s : Source := {projected [] 2 with
    accesses := fun _ j => match j with
      | 0 => some ([],[97])
      | 97 => some ([(2,⟨[],.write⟩)],[98,111])
      | 98 => some ([(1,⟨[],.copy⟩)],[97])
      | 111 => some ([(2,⟨[],.move⟩)],[])
      | _ => none}
  Control.trim s f {} [(0,[0,1]),(97,[0,1,2]),(98,[0,1,2]),(111,[0,1,2])]

example : sparseLive = [(0,[1]),(97,[1]),(98,[1]),(111,[2])] := by decide +kernel

private def compactJoin : Control.Table := [(0,[0]),(1,[]),(2,[]),(3,[1])]
example : joinCheck false false (some compactJoin) := by decide +kernel
example : !joinCheck true false (some compactJoin) := by decide +kernel
example : !joinCheck false false (some (compactJoin.take 3)) := by decide +kernel

-- Splitting the row checks still requires both predecessors and a closed table.
example : joinCheck false false (some compactJoin) true := by decide +kernel
example : !joinCheck true false (some compactJoin) true := by decide +kernel
example : !joinCheck false false (some (compactJoin.take 3)) true := by decide +kernel

-- An activation belongs to the reserved argument of the actual call.
-- It checks the original key and place, and can be consumed only once.
open Rattle.Language in
private def activated (events : List Event) (symbolic : Bool) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let code := Body.seq (.store (.deref (.copy 2) .bool) (.copy 0))
      (.seq (.assign 3 (.address_of (.deref (.copy 2) .bool)))
        (.seq (.call 1 (.function 90 []) [.copy 3]) (.seq (.return (.copy 1)) .skip)))
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.bool],.unit,[.unit,.non_null,.non_null],.seq (.with_storage 2 .bool code) .skip⟩
    let raw : List Event := [(0,⟨[],.share 11⟩),(3,⟨[],.write⟩)] ++ events ++
      [(3,⟨[],.move⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)]
    let s : Source := {projected [] 1 with
      reference := fun i => if i == 3 then some true else none
      accesses := fun _ _ => some (raw,[])}
    if symbolic then
      Symbolic.witness image f &&
        Symbolic.checkCalls image s f (fun _ => some ([.non_null],.unit)) 1
    else
      let frame := Linked.frame image f [] (.scalar .unit)
      let sig := fun _ : Nat => some ([Concrete.scalar .non_null],Concrete.scalar .unit)
      Linear.check frame s f (withCalls .empty sig) (signatures .empty sig)

private def activation : Event := (0,⟨[],.lend 11⟩)
example : activated [activation] false := by decide +kernel
example : activated [activation] true := by decide +kernel
example : !activated [(0,⟨[],.lend 12⟩)] false := by decide +kernel
example : !activated [(0,⟨[.left],.lend 11⟩)] true := by decide +kernel
example : !activated [activation,activation] false := by decide +kernel

-- The call occurs two dispatch edges after the reservation. Writing
-- the child cancels the evidence even if the pointer value is unchanged.
open Rattle.Language Rust.Transfers in
private def dispatchedReservation (key : Nat) (overwrite symbolic : Bool)
    (batched := false) (missingRow : Option Nat := none) (disable : Option Nat := none) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let create := Body.seq (.assign 3 (.address_of (.deref (.copy 2) .bool)))
      (.seq (toBlock 4 1) .skip)
    let next := Body.seq (toBlock 4 2) .skip
    let middle := if overwrite then Body.seq (.assign 3 (.operand (.copy 3))) next else next
    let call := Body.seq (.call 1 (.function 90 []) [.copy 3]) (.seq (.return (.copy 1)) .skip)
    let arms := Arms.arm [0] create (.arm [1] middle (.arm [2] call (.otherwise (.seq .unreachable .skip))))
    let code := Body.seq (.store (.deref (.copy 2) .bool) (.copy 0))
      (.seq (toBlock 4 0) (.seq (.loop (dispatch 4 arms)) .skip))
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.bool],.unit,[.unit,.non_null,.non_null,.int .u32],.seq (.with_storage 2 .bool code) .skip⟩
    let s : Source := {projected [] 1 with
      reference := fun i => if i == 3 then some true else none
      accesses := fun _ j => match j with
        | 0 => some ([(0,⟨[],.share 11⟩),(3,⟨[],.write⟩)],[1])
        | 1 => some (if overwrite then [(3,⟨[],.copy⟩),(3,⟨[],.write⟩)] else [],[2])
        | 2 => some ([(0,⟨[],.lend key⟩),(3,⟨[],.move⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)],[])
        | _ => none }
    if symbolic then
      let sig : Symbolic.Signatures := fun _ => some ([.non_null],.unit)
      Symbolic.witness image f && (if batched then
        let rows := (Control.initial s f 3).rows.filter fun r => some r.1 != missingRow
        let proposal := (Symbolic.proposeCalls image s f sig 3 Symbolic.noMethods {}).bind (·.proposal)
        let proposed := proposal.map fun facts =>
          {facts with rows := facts.rows.map fun (j,r) =>
            (j,if some j == disable then {r with enabled := false} else r)}
        let p := some (Symbolic.CallPlan.mk rows false proposed)
        let tests := Symbolic.callTests p image s f sig 3 Symbolic.noMethods {}
        tests.length == Symbolic.taskCount p && tests.all id
      else Symbolic.checkCalls image s f sig 3)
    else
      let frame := Linked.frame image f [] (.scalar .unit)
      let sig := fun _ : Nat => some ([Concrete.scalar .non_null],Concrete.scalar .unit)
      Control.check frame s f (signatures .empty sig) 3

example : dispatchedReservation 11 false false := by decide +kernel
example : dispatchedReservation 11 false true := by decide +kernel

-- Splitting declarations preserves the checked transition, including
-- the reservation key. A proposal cannot omit the entry or any successor.
example : dispatchedReservation 11 false true true := by decide +kernel
example : !dispatchedReservation 12 false true true := by decide +kernel
example : !dispatchedReservation 11 true true true := by decide +kernel
example : !dispatchedReservation 11 false true true (some 0) := by decide +kernel
example : !dispatchedReservation 11 false true true (some 1) := by decide +kernel
example : !dispatchedReservation 11 false true true (some 2) := by decide +kernel
-- Keeping the table key while disabling the row also fails.
example : !dispatchedReservation 11 false true true (disable := some 0) := by decide +kernel
example : !dispatchedReservation 11 false true true (disable := some 1) := by decide +kernel
example : !dispatchedReservation 11 false true true (disable := some 2) := by decide +kernel

example : !dispatchedReservation 12 false false := by decide +kernel
example : !dispatchedReservation 11 true false := by decide +kernel
example : !dispatchedReservation 11 true true := by decide +kernel

open Rattle.Language in
private def hasReservation (dst arg : Local) : Bool :=
  let q := (Storage.Linear.start 1).issue 2 ⟨0,0,.deref (.copy 0) .bool⟩ 0 [] (.share 11)
  ((q.put dst).activation (.call 1 (.function 90 []) [.copy arg]) activation).isSome

example : hasReservation 3 2 := by decide +kernel
example : !hasReservation 2 2 := by decide +kernel
example : !hasReservation 0 2 := by decide +kernel
example : !hasReservation 3 0 := by decide +kernel

-- The physical offset can vary with a layout substitution. The base
-- remains necessary even when the subsequent call only consumes a pointer.
open Rattle.Language in
private def abstractReservation (dst : Local) : Bool :=
  let start := Storage.Linear.start 1
  let q := start.issue 2 ⟨0,8,.deref (.copy 0) .bool⟩ 0 [] (.share 11)
  let kept := q.withLinks (start.install 2 Storage.Linear.untracked)
  ((kept.put dst).activation (.call 1 (.function 90 []) [.copy 2]) activation).isSome

example : abstractReservation 3 := by decide +kernel
example : !abstractReservation 2 := by decide +kernel
example : !abstractReservation 0 := by decide +kernel

-- Taking an address may forget its own offset. A component equality
-- survives precisely when the register holding it survives.
open Rust.Storage.Linear in
private def keptComponent (dst : Nat) : Bool :=
  let q := componentStart 1 [((0,[(0,0)]),3)]
  let next := (q.put dst).withLinks (q.install dst untracked)
  next.links 0 [(0,0)] == some (.captured 0 3)

example : keptComponent 1 := by decide +kernel
example : !keptComponent 0 := by decide +kernel

open Rattle.Language Rust.Storage.Linear in
private def protectedPointer (off : Nat) (cap write : Bool) (overwrite := false)
    (holder := 3) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[.non_null],.unit,[.non_null],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let args := {References.RegisterTypes.one holder true [] with
      nested := fun i d => if i == 3 && d == off then some (cap,.scalar .bool) else none}
    let q := componentStart 1 [((0,[]),3)]
    let before := if overwrite then q.put 0 else q
    (Linear.reader frame args [] before (.deref (.copy 0) .non_null)).any fun r =>
      let after := r.after 1 []
      let ref := Place.deref (.copy 1) .bool
      if write then (Linear.writer frame args [] after ref).isSome
      else (Linear.reader frame args [] after ref).isSome

example : protectedPointer 0 false false := by decide +kernel
example : protectedPointer 0 true true := by decide +kernel
example : !protectedPointer 0 false true := by decide +kernel
example : !protectedPointer 1 true false := by decide +kernel
example : !protectedPointer 0 true false true := by decide +kernel
example : !protectedPointer 0 true false false 4 := by decide +kernel

open Rattle.Language Symbolic.Positions in
private def componentUse (exclusive : Bool) (op : Symbolic.Positions.Use) (slot := 3) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[],.unit,[.non_null,.bool],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let args := {References.RegisterTypes.empty with
      nested := fun i j => if i == 0 && j == 3 then some (exclusive,.scalar .bool) else none}
    let r : RequestAt := ⟨⟨0,.bool,[],.deref (.copy 0) .bool,op⟩,0,slot⟩
    (r.certify frame args).isSome

example : componentUse false (.read 1) := by decide +kernel
example : !componentUse false (.read 0) := by decide +kernel
example : !componentUse false .address 4 := by decide +kernel
example : componentUse false .address := by decide +kernel
example : componentUse true (.write .bool) := by decide +kernel
example : !componentUse false (.write .bool) := by decide +kernel

open Rattle.Language Rust.Transfers in
private def genericResult (slot binder : Nat) (wrongPath := false)
    (replace := false) (write := false) (exclusive := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let place := Place.deref (.copy 1) (.generic 0)
    let first := Body.seq (.call 1 (.function 12 []) []) (.seq (toBlock 4 1) .skip)
    let ret := Body.seq (.return (.copy 3)) .skip
    let read := Body.seq (.assign 2 (.load place)) (.seq (.assign 3 (.operand (.copy 2)))
      (if write then .seq (.store place (.copy 3)) ret else ret))
    let next := if replace then Body.seq (.call 1 (.function 13 []) []) read else read
    let arms := Arms.arm [0] first (.arm [1] next (.otherwise (.seq .unreachable .skip)))
    let f : Rattle.Language.Function :=
      ⟨⟨2,[]⟩,[],.generic 0,[.generic 0,.non_null,.generic 0,.generic 0,.int .u32],
        .seq (toBlock 4 0) (.seq (.loop (dispatch 4 arms)) .skip)⟩
    let s : Source := {projected [] 0 with
      reference := fun i => if i == 1 then some false else none
      accesses := fun _ j => match j with
        | 0 => some ([(1,⟨[],.write⟩)],[1])
        | 1 => some ((if replace then [(1,⟨[],.write⟩)] else []) ++
            [(1,⟨if wrongPath then [] else [.behind],.copy⟩),(3,⟨[],.write⟩)] ++
            (if write then [(3,⟨[],.copy⟩),(1,⟨[.behind],.write⟩)] else []) ++
            [(3,⟨[],.move⟩)],[])
        | _ => none}
    let sig : Symbolic.Signatures :=
      fun id => if id == 12 || id == 13 then some ([],.non_null) else none
    let rules : Symbolic.ResultRules :=
      fun id => if id == slot then some (.whole (.generic binder) exclusive) else none
    (Symbolic.checkResultsAt image s f sig 2 Symbolic.noMethods {}
      [.scalar .bool,.scalar .bool] rules).isSome

-- The witness instantiates both binders with Bool. The provider,
-- symbolic pointee and live pointer still have to agree.
example : genericResult 12 0 := by decide +kernel
example : !genericResult 13 0 := by decide +kernel
example : !genericResult 12 1 := by decide +kernel
example : !genericResult 12 0 true := by decide +kernel
example : !genericResult 12 0 false true := by decide +kernel
example : !genericResult 12 0 false false true := by decide +kernel
example : genericResult 12 0 false false true true := by decide +kernel
example : !genericResult 12 1 false false true true := by decide +kernel
example : !genericResult 12 0 true false true true := by decide +kernel
example : !genericResult 12 0 false true true true := by decide +kernel

open Rattle.Language Rust.Transfers in
private def genericComponent (trail : Rust.Storage.Linear.Trail) (binder := 0) (use := 1) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Pair",.type_definition (tupleDef 2)⟩]}
    let start := Body.seq (.call 5 (.function 12 []) []) (.seq (toBlock 4 1) .skip)
    let place := Place.deref (.copy 1) (.generic 0)
    let body := Body.seq (.assign 6 (.extract (.copy 5) 0 use))
      (.seq (.assign 1 (.operand (.copy 6)))
      (.seq (.assign 2 (.load place)) (.seq (.assign 3 (.operand (.copy 2)))
      (.seq (.return (.copy 3)) .skip))))
    let arms := Arms.arm [0] start (.arm [1] body (.otherwise (.seq .unreachable .skip)))
    let f : Rattle.Language.Function :=
      ⟨⟨2,[.type_term .non_null,.named_term 50 [2,2]]⟩,[],.generic 0,
        [.generic 0,.non_null,.generic 0,.generic 0,.int .u32,.generic 3,.non_null],
        .seq (toBlock 4 0) (.seq (.loop (dispatch 4 arms)) .skip)⟩
    let s : Source := {projected [] 0 with
      reference := fun i => if i == 1 then some false else none
      accesses := fun _ j => match j with
        | 0 => some ([(5,⟨[],.write⟩)],[1])
        | 1 => some ([(5,⟨field use,.copy⟩),(1,⟨[],.write⟩),
            (1,⟨[.behind],.copy⟩),(3,⟨[],.write⟩),(3,⟨[],.move⟩)],[])
        | _ => none}
    let sig : Symbolic.Signatures := fun id => if id == 12 then some ([],.generic 3) else none
    let rules : Symbolic.ResultRules :=
      fun id => if id == 12 then some (.views [(trail,.generic binder,false)]) else none
    (Symbolic.checkResultsAt image s f sig 2 Symbolic.noMethods {}
      [.scalar .bool,.scalar .bool] rules).isSome

-- Equal pointer types do not make the neighboring field readable.
example : genericComponent [(0,1)] := by decide +kernel
example : genericComponent [(0,0)] 0 0 := by decide +kernel
example : !genericComponent [(0,0)] := by decide +kernel
example : !genericComponent [(1,1)] := by decide +kernel
example : !genericComponent [(0,1),(0,0)] := by decide +kernel
example : !genericComponent [(0,1)] 1 := by decide +kernel

open Rattle.Language Rust.Transfers in
private def genericCall (arg result : Nat) (missingWrite := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let call := Body.seq (.call 1 (.function 12 []) [.copy 0]) (.seq (toBlock 2 1) .skip)
    let ret := Body.seq (.return (.copy 1)) .skip
    let arms := Arms.arm [0] call (.arm [1] ret (.otherwise (.seq .unreachable .skip)))
    let f : Rattle.Language.Function :=
      ⟨⟨2,[]⟩,[.generic 0],.generic 1,[.generic 1,.int .u32],
        .seq (toBlock 2 0) (.seq (.loop (dispatch 2 arms)) .skip)⟩
    let s : Source := {
      projected [] 1 with
      reference := fun _ => none
      accesses := fun _ j => match j with
        | 0 => some ([(0,⟨[],.move⟩)] ++ (if missingWrite then [] else [(1,⟨[],.write⟩)]),[1])
        | 1 => some ([(1,⟨[],.move⟩)],[])
        | _ => none }
    let sig : Symbolic.Signatures :=
      fun id => if id == 12 then some ([.generic arg],.generic result) else none
    Symbolic.witness image f && Symbolic.checkCalls image s f sig 2

-- Both type parameters are u8 in the witness. The call must still match
-- the two independent binders, and the edge must carry the result write.
example : genericCall 0 1 := by decide +kernel
example : !genericCall 1 1 := by decide +kernel
example : !genericCall 0 0 := by decide +kernel
example : !genericCall 0 2 := by decide +kernel
example : !genericCall 0 1 true := by decide +kernel

open Rattle.Language in
private def inspectProduct (metadata result : Ty) (index := 1) (data := Ty.raw_pointer) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Pair",.type_definition (tupleDef 2)⟩]}
    let f : Rattle.Language.Function :=
      ⟨⟨1,[.type_term .non_null,.type_term data,.type_term metadata,.type_term result,
          .named_term 50 [1,3],.named_term 50 [2,4]]⟩,[.generic 5],.generic 6,[data,metadata,.generic 6],
        .seq (.assign 1 (.extract (.copy 0) 0 0))
        (.seq (.assign 2 (.extract (.copy 0) 0 index))
        (.seq (.assign 3 (.construct (.generic 6) 0 [.copy 1,.copy 2]))
        (.seq (.return (.copy 3)) .skip)))⟩
    let s : Source := {projected [] 3 with
      reference := fun _ => none
      accesses := fun _ _ => some ([(0,⟨[],.inspect⟩),(3,⟨[],.write⟩),(3,⟨[],.move⟩)],[])}
    Symbolic.witness image f && Symbolic.check image s f

-- Both data and metadata must be drawn from the same typed header.
example : inspectProduct .usize .usize := by decide +kernel
example : inspectProduct .non_null .non_null := by decide +kernel
example : !inspectProduct .usize .non_null := by decide +kernel
example : !inspectProduct .bool .bool := by decide +kernel
example : !inspectProduct .non_null .non_null 0 := by decide +kernel
example : !inspectProduct .usize .usize 1 .non_null := by decide +kernel

open Rattle.Language in
private def genericField (j result source : Nat) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Pair",.type_definition (tupleDef 2)⟩]}
    let f : Rattle.Language.Function :=
      ⟨⟨2,[.named_term 50 [0,1]]⟩,[.generic 2],.generic result,[.generic result],
        .seq (.assign 1 (.extract (.copy 0) 0 j)) (.seq (.return (.copy 1)) .skip)⟩
    let s : Source := {projected [] 1 with
      reference := fun _ => none
      accesses := fun _ _ => some ([(0,⟨field source,.move⟩)],[])}
    Symbolic.witness image f && Symbolic.check image s f

-- Neither equality in the sample substitution nor reading a neighboring
-- field justifies projecting a different component.
example : genericField 1 1 1 := by decide +kernel
example : !genericField 1 0 1 := by decide +kernel
example : !genericField 1 1 0 := by decide +kernel
example : !genericField 2 1 2 := by decide +kernel

open Rattle.Language in
private def genericArray (element count : Nat) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨2,[.const_term count,.array_term element 2]⟩,[.generic 0,.generic 0],.generic 3,[.generic 3],
        .seq (.assign 2 (.construct (.generic 3) 0 [.copy 0,.copy 1]))
          (.seq (.return (.copy 2)) .skip)⟩
    let s : Source := {projected [] 1 with
      reference := fun _ => none
      accesses := fun _ _ => some ([(0,⟨[],.move⟩),(1,⟨[],.move⟩),
        (2,⟨[],.write⟩),(2,⟨[],.move⟩)],[])}
    Symbolic.witness image f && Symbolic.check image s f

-- A fixed array length leaves the element binder abstract.
example : genericArray 0 2 := by decide +kernel
example : !genericArray 1 2 := by decide +kernel
example : !genericArray 0 1 := by decide +kernel
example : !genericArray 0 3 := by decide +kernel

-- The count is an argument. Separate element binders can have the
-- same witness type without agreeing at every other instantiation.
open Rattle.Language in
private def repeatArray (elem : Nat) (n : Concrete) (wrong := false)
    (vector := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let decl := if vector then Term.simd_term elem 2 else Term.array_term elem 2
    let t := Ty.generic 3
    let f : Rattle.Language.Function :=
      ⟨⟨3,[decl]⟩,[.generic 0],t,[t],
        .seq (.assign 1 (.intrinsic (.repeat (if wrong then .generic 1 else t)) [.copy 0]))
          (.seq (.return (.copy 1)) .skip)⟩
    let s : Source := {projected [] 1 with
      reference := fun _ => none
      accesses := fun _ _ => some ([(0,⟨[],.move⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)],[])}
    let byte := Concrete.scalar (.int .u8)
    Symbolic.witness image f && Symbolic.witnessWith image f [byte,byte,n] &&
      Symbolic.check image s f

example : repeatArray 0 (.a_const 0) := by decide +kernel
example : repeatArray 0 (.a_const 3) := by decide +kernel
example : !repeatArray 1 (.a_const 3) := by decide +kernel
example : !repeatArray 0 (.scalar .usize) := by decide +kernel
example : !repeatArray 0 (.a_const 3) true := by decide +kernel
example : !repeatArray 0 (.a_const 4) (vector := true) := by decide +kernel

open Rattle.Language in
private def counted (bound : Nat) (depth := 1) (step := 1) (start := 0) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let loopBody := Body.seq (.assign 1 (.binary .eq .usize (.copy 0) (.copy 2)))
      (.seq (.cond (.copy 1) (.seq (.exit depth) .skip) .skip)
        (.seq (.assign 0 (.binary (.add .strict) .usize (.copy 0) (.copy 3))) .skip))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[],.usize,[.usize,.bool,.usize,.usize],
        .seq (.assign 0 (.operand (.constant .usize start)))
          (.seq (.assign 2 (.operand (.constant .usize bound)))
            (.seq (.assign 3 (.operand (.constant .usize step)))
              (.seq (.block (.seq (.loop loopBody) .skip)) (.seq (.return (.copy 0)) .skip))))⟩
    let s : Source := {projected [] 0 with
      reference := fun _ => none
      accesses := fun _ _ => some ([],[])}
    Symbolic.witness image f && Symbolic.check image s f

example : counted 2 := by decide +kernel
example : counted 0 := by decide +kernel
example : !counted 2 2 := by decide +kernel
example : !counted 1 (step := 0) := by decide +kernel
example : !counted 1 (start := 18446744073709551615) := by decide +kernel

-- Forgetting an offset preserves the source name. Only readdressing
-- that same computed place may transfer its pending operand.
open Rust.Storage.Linear Rattle.Language in
private def readdress (computed : Bool) (same : Bool) : Pending :=
  let q := (start 1).readAt 0 [] 1
  let q := {q with computed := fun i => computed && i == 1}
  (q.hold 0 (if same then [] else [.left]) 2 (identityAddress 1)
    (.deref (.copy 1) .unit)).pending

example : readdress true true = [(2,0,[])] := by decide +kernel
example : readdress false true = [(2,0,[]),(1,0,[])] := by decide +kernel
example : readdress true false = [(2,0,[.left]),(1,0,[])] := by decide +kernel

-- Select two elements with a symbolic stride. Each pending address
-- is formed again before the operand consumes its source move.
open Rattle.Language in
private def indexedMoves (first second : Nat) (length := 2) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let t := Ty.generic 2
    let step := fun i (tail : Body) =>
      Body.seq (.assign 2 (.operand (.constant .usize i)))
        (.seq (.assign 3 (.address_of (.element_of (.deref (.copy 1) t) (.copy 2))))
          (.seq (.assign 4 (.address_of (.deref (.copy 3) (.generic 0))))
            (.seq (.assign 5 (.operand (.copy 4))) tail)))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[.const_term length,.array_term 0 1]⟩,[t],.unit,
        [.non_null,.usize,.non_null,.non_null,.non_null],
        .seq (.with_storage 1 t
          (.seq (.store (.deref (.copy 1) t) (.copy 0))
            (step first (step second (.seq (.return (.constant .unit 0)) .skip))))) .skip⟩
    let s : Source := {projected [] 0 with
      reference := fun _ => none
      accesses := fun _ _ => some ([(0,⟨[],.move⟩)],[])}
    Symbolic.witness image f && Symbolic.check image s f

set_option maxRecDepth 4096 in
example : indexedMoves 0 1 := by decide +kernel
example : !indexedMoves 0 0 := by decide +kernel
example : !indexedMoves 1 0 := by decide +kernel
example : !indexedMoves 0 2 := by decide +kernel
example : !indexedMoves 0 1 3 := by decide +kernel

open Rattle.Language in
private def symbolicOverflow (flag literal : Nat) (op : WideOp) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Pair",.type_definition (tupleDef 2)⟩]}
    let f : Rattle.Language.Function :=
      ⟨⟨1,[.type_term .usize,.type_term .bool,.const_term 1,.named_term 50 [1,flag]]⟩,
        [.usize],.generic 4,[.usize,.generic 4],
        .seq (.assign 1 (.const_value literal))
          (.seq (.assign 2 (.intrinsic (.wide op (.generic 4)) [.copy 0,.copy 1]))
            (.seq (.return (.copy 2)) .skip))⟩
    let s : Source := {projected [] 1 with
      reference := fun _ => none
      accesses := fun _ _ => some ([(0,⟨[],.copy⟩),(2,⟨[],.write⟩),(2,⟨[],.move⟩)],[])}
    Symbolic.witness image f && Symbolic.check image s f

-- Check both fields and the literal's index in the instantiated term table.
example : symbolicOverflow 2 3 .overflowing_add := by decide +kernel
example : symbolicOverflow 2 3 .overflowing_mul := by decide +kernel
example : !symbolicOverflow 1 3 .overflowing_sub := by decide +kernel
example : !symbolicOverflow 2 0 .overflowing_add := by decide +kernel
example : !symbolicOverflow 2 2 .overflowing_add := by decide +kernel

open Rattle.Language in
private def genericPlace (j sourceIdx : Nat) (load : Option Nat) (holder := true) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Pair",.type_definition (tupleDef 2)⟩]}
    let p := Place.field_of (.deref (.copy 0) (.generic 2)) 0 j
    let ty := (load.map Ty.generic).getD .non_null
    let rv := if load.isSome then Rvalue.load p else .address_of p
    let f : Rattle.Language.Function :=
      ⟨⟨2,[.named_term 50 [0,1]]⟩,[.non_null],ty,[ty],
        .seq (.assign 1 rv) (.seq (.return (.copy 1)) .skip)⟩
    let event := if load.isSome then Access.copy else .share 1
    let s : Source := {projected [] 1 with
      reference := fun i => if holder && i == 0 then some false else none
      accesses := fun _ _ =>
        some ([(0,⟨.behind :: field sourceIdx,event⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)],[])}
    Symbolic.witness image f && Symbolic.checkCalls image s f (fun _ => none) 1

-- The holder, field number, symbolic result type and physical layout all
-- matter. Both binders instantiate to the same byte in the sample frame.
example : genericPlace 1 1 none := by decide +kernel
example : genericPlace 1 1 (some 1) := by decide +kernel
example : !genericPlace 1 1 (some 0) := by decide +kernel
example : !genericPlace 1 0 none := by decide +kernel
example : !genericPlace 1 1 none false := by decide +kernel
example : !genericPlace 2 2 none := by decide +kernel

open Rattle.Language in
private def genericWrite (j sourceIdx binder : Nat) (exclusive := true) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Pair",.type_definition (tupleDef 2)⟩]}
    let p := Place.field_of (.deref (.copy 0) (.generic 2)) 0 j
    let f : Rattle.Language.Function :=
      ⟨⟨2,[.named_term 50 [0,1]]⟩,[.non_null,.generic binder],.unit,[],
        .seq (.store p (.copy 1)) (.seq (.return (.constant .unit 0)) .skip)⟩
    let s : Source := {projected [] 1 with
      reference := fun i => if i == 0 then some exclusive else none
      accesses := fun _ _ =>
        some ([(1,⟨[],.move⟩),(0,⟨.behind :: field sourceIdx,.write⟩)],[])}
    Symbolic.witness image f && Symbolic.checkCalls image s f (fun _ => none) 1

-- The value must match the declared type even if both parameters have
-- the same witness. A shared holder cannot supply the write permission.
example : genericWrite 1 1 1 := by decide +kernel
example : !genericWrite 1 1 0 := by decide +kernel
example : !genericWrite 1 0 1 := by decide +kernel
example : !genericWrite 1 1 1 false := by decide +kernel
example : !genericWrite 2 2 1 := by decide +kernel

open Rattle.Language in
private def genericHolder (first : Ty) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let wide : TypeDefinition := ⟨⟨0,[]⟩,[[first,.usize]],default_repr,false⟩
    let image := {image with declarations := [⟨50,"Wide",.type_definition wide⟩]}
    let f : Rattle.Language.Function :=
      ⟨⟨1,[.named_term 50 []]⟩,[.generic 1],.generic 1,[.generic 1],.seq (.return (.copy 0)) .skip⟩
    let s : Source := {projected [] 0 with accesses := fun _ _ => some ([(0,⟨[],.move⟩)],[])}
    (Symbolic.parameters s f).roots.isEmpty && Symbolic.witness image f &&
      Symbolic.checkCalls image s f (fun _ => none) 1

example : genericHolder .non_null := by decide +kernel
example : !genericHolder .raw_pointer := by decide +kernel

open Rattle.Language in
private def symbolAt (v : Rvalue) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[],.non_null,[.non_null],.seq (.assign 0 v) (.seq (.return (.copy 0)) .skip)⟩
    let s : Source := {projected [] 0 with
      reference := fun _ => none
      accesses := fun _ _ => some ([(0,⟨[],.write⟩),(0,⟨[],.move⟩)],[])}
    Symbolic.witnessWith image f [.witness_of 50 .no_args] && Symbolic.check image s f

example : symbolAt (.table_pointer 0) := by decide +kernel
example : !symbolAt (.table_pointer 1) := by decide +kernel
example : symbolAt (.function_pointer (.function 6 [])) := by decide +kernel

open Rattle.Language Rust.Transfers in
private def indirectJoin (targets : Option (List Nat)) (allow matchType read : Bool) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let arm := fun id => Body.seq (.assign 2 (.function_pointer (.function id [])))
      (.seq (toBlock 3 3) .skip)
    let choose := Body.seq (.cond (.copy 0) (.seq (toBlock 3 1) .skip) (.seq (toBlock 3 2) .skip)) .skip
    let use := Body.seq (.assign 4 (.operand (.copy 2)))
      (.seq (.call 1 (.indirect (.copy 4)) []) (.seq (.return (.copy 1)) .skip))
    let arms := Arms.arm [0] choose (.arm [1] (arm 6) (.arm [2] (arm 8) (.otherwise use)))
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.bool],.bool,[.bool,.non_null,.int .u32,.non_null],
        .seq (toBlock 3 0) (.seq (.loop (dispatch 3 arms)) .skip)⟩
    let s : Source := {projected [] 1 with
      reference := fun _ => none
      accesses := fun _ j => match j with
        | 0 => some ([(0,⟨[],.copy⟩)],[1,2])
        | 1 | 2 => some ([(2,⟨[],.write⟩)],[3])
        | 3 => some ((if read then [(2,⟨[],.copy⟩)] else []) ++
            [(1,⟨[],.write⟩),(1,⟨[],.move⟩)],[])
        | _ => none}
    let frame := Linked.frame image f [] (.scalar .bool)
    let sig := fun id : Nat =>
      if id == 6 then some ([],Concrete.scalar .bool)
      else if id == 8 && allow then some ([],.scalar (if matchType then .bool else .unit))
      else none
    let links := match targets with
      | some ids => [((2,[]),Storage.Linear.Link.functions ids)]
      | none => Control.linksFor frame .empty f
    Control.check frame s f (signatures .empty sig) 4 {links}

-- A path can contribute only a subset of the possible callees. Each
-- possible callee must have the same declared signature.
example : indirectJoin none true true true := by decide +kernel
example : !indirectJoin (some [6]) true true true := by decide +kernel
example : !indirectJoin (some []) true true true := by decide +kernel
example : !indirectJoin none false true true := by decide +kernel
example : !indirectJoin none true false true := by decide +kernel
example : !indirectJoin none true true false := by decide +kernel

open Rattle.Language Rust.Transfers in
private def methodCall (impl : Bool) (trait index : Nat) (link : Bool)
    (arg : Nat := 0) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let d : DropImport := ⟨0,1,7,50,51,52⟩
    let image := {image with declarations :=
      if impl then [⟨50,"external",.impl d.impl⟩] else []}
    let pass := Body.seq (.assign 4 (.address_of (.deref (.copy 2) (.generic 0))))
      (.seq (.call 5 (.method (.known 1) trait index []) [.copy 4]) (.seq (toBlock 3 1) .skip))
    let ret := Body.seq (.return (.constant .unit 0)) .skip
    let arms := Arms.arm [0] pass (.arm [1] ret (.otherwise (.seq .unreachable .skip)))
    let code := Body.seq (.store (.deref (.copy 2) (.generic 0)) (.copy 0))
      (.seq (toBlock 3 0) (.seq (.loop (dispatch 3 arms)) .skip))
    let f : Rattle.Language.Function :=
      ⟨⟨2,[]⟩,[.generic 0],.unit,[.unit,.non_null,.int .u32,.non_null,.unit],
        .seq (.with_storage 2 (.generic 0) code) .skip⟩
    let s : Source := {
      projected [] 1 with
      reference := fun _ => none
      accesses := fun _ j => match j with
        | 0 => some ([(arg,⟨[],.move⟩)],[1])
        | 1 => some ([],[])
        | _ => none }
    let methods : Symbolic.Methods := fun _ => if link then some ([.non_null],.unit) else none
    let byte := Concrete.scalar (.int .u8)
    Symbolic.witnessWith image f [byte,.witness_of 50 (to_args [byte])] &&
      Symbolic.checkCalls image s f (fun _ => none) 2 methods

-- The method needs an implementation, the requested trait and slot,
-- a declared ABI and a source use of the addressed parameter.
example : methodCall true 7 0 true := by decide +kernel
example : !methodCall false 7 0 true := by decide +kernel
example : !methodCall true 8 0 true := by decide +kernel
example : !methodCall true 7 2 true := by decide +kernel
example : !methodCall true 7 0 false := by decide +kernel
example : !methodCall true 7 0 true 1 := by decide +kernel

open Rattle.Language in
private def returnTags (empty : Bool) : List Value :=
  let out := (Rust.translate #[returning #[.unit]]).toOption
  (out.map fun image =>
    let image := {image with declarations := [⟨50,"Empty",.type_definition (layout .never)⟩]}
    let payload := if empty then Concrete.instance_of 50 (to_args []) else .scalar .bool
    Results.tags (Linked.declarations image) [[],[payload]]).getD []

example : returnTags true = Storage.Linear.indices 1 := by decide +kernel
example : returnTags false = Storage.Linear.indices 2 := by decide +kernel

example : Scan.suggestedByte "u8::MAX" = some 255 := by decide +kernel
example : Scan.suggestedByte "10_u8" = some 10 := by decide +kernel
example : Scan.suggestedByte "256_u8" = none := by decide +kernel
example : Scan.suggestedByte "0_i8" = none := by decide +kernel
example : Scan.suggestedByte "N_u8" = none := by decide +kernel

-- A finite split must cover all values even with out-of-order cuts.
example : (Control.intervals .u8 [10,8,10,250]).map List.length = [10,0,0,240,6] :=
  by decide +kernel

open Rattle.Language Rust.Transfers in
private def belowImport (rule : Rust.References.ResultRule) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let ret := Body.seq (.return (.constant .unit 0)) .skip
    let test := Body.seq (.cond (.copy 3) ret (.seq .unreachable .skip)) .skip
    let cmp := Body.seq (.assign 3 (.binary .le (.int .u8) (.copy 0) (.copy 2))) test
    let arm := Body.seq (.call 2 (.function 52 []) []) cmp
    let arms := Arms.arm [0] arm (.otherwise (.seq .unreachable .skip))
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.int .u8],.unit,[.unit,.int .u8,.bool,.int .u32],
        .seq (toBlock 4 0) (.seq (.loop (dispatch 4 arms)) .skip)⟩
    let s : Source := {projected [] 0 with
      reference := fun _ => none
      accesses := fun _ _ => some ([(0,⟨[],.copy⟩),(3,⟨[],.write⟩),(3,⟨[],.move⟩)],[])}
    let args := {Rust.References.RegisterTypes.empty with returns := fun _ => rule}
    let sig := signatures args (fun i => if i == 52 then some ([],.scalar (.int .u8)) else none)
    Control.checkFinite (Linked.frame image f [] (.scalar .unit)) s f sig 1 {} 0 .u8 [255]

-- Only an explicit upper bound makes the trap impossible. Changing the
-- imported value by one leaves a real counterexample in the last group.
example : belowImport (.known (.int .u8 (.pos 255))) := by decide +kernel
example : !belowImport (.known (.int .u8 (.pos 254))) := by decide +kernel
example : !belowImport .value := by decide +kernel

open Rattle.Language in
private def tagSwitch (payload : Nat) (missing : Bool) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations :=
      [⟨50,"Choice",.type_definition optionDef⟩,⟨51,"Empty",.type_definition (layout .never)⟩]}
    let ret := Body.seq (.return (.constant .unit 0)) .skip
    let arms := Arms.arm [0] ret (.otherwise (if missing then .seq .unreachable .skip else ret))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[.named_term 51 [],.named_term 50 [payload]]⟩,[.generic 2],.unit,[.unit,.generic 1,.int .u32],
        .seq (.assign 3 (.variant_of (.copy 0))) (.seq (.switch (.copy 3) arms) .skip)⟩
    let s : Source := {projected [] 1 with
      reference := fun _ => none
      accesses := fun _ _ => some ([(0,⟨[],.inspect⟩)],[])}
    Symbolic.witness image f && Symbolic.check image s f

-- The same switch is exhaustive for an empty payload. Its default is
-- reachable for an unconstrained type parameter.
example : tagSwitch 1 true := by decide +kernel
example : !tagSwitch 0 true := by decide +kernel
example : tagSwitch 0 false := by decide +kernel

-- The tag of a captured sum is read from a typed holder. The
-- discriminant is a temporary, and all declared variants are possible.
open Rattle.Language Rust.Transfers in
private def inputTag (path : Path) (labels : List Nat) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let bad := Body.seq .unreachable .skip
    let arms := Arms.arm labels (.seq (toBlock 2 1) .skip) (.otherwise bad)
    let check := Body.seq (.assign 1 (.variant_at (.deref (.copy 0) (.generic 1)))) (dispatch 1 arms)
    let ret := Body.seq (.return (.constant .unit 0)) .skip
    let rows := Arms.arm [0] check (.arm [1] ret (.otherwise bad))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[.named_term 50 [0]]⟩,[.non_null],.unit,[.int .u32,.int .u32],
        .seq (toBlock 2 0) (.seq (.loop (dispatch 2 rows)) .skip)⟩
    let s : Source := {projected [] 0 with
      reference := fun i => if i == 0 then some false else none
      accesses := fun _ j => if j == 0 then some ([(0,⟨path,.inspect⟩)],[1]) else some ([],[])}
    (Symbolic.checkFieldsAt image s f (fun _ => none) 2 (fun _ => none) {}
      [.scalar .bool] (fun _ => [])).isSome

example : inputTag [.behind] [0,1] := by decide +kernel
example : !inputTag [.behind] [0] := by decide +kernel
example : !inputTag [.behind,.left] [0,1] := by decide +kernel

-- A register result with no component links needs no traversal of
-- the array. A constructor copying a pointer still has a field link.
open Rattle.Language Rust.Storage.Linear in
private def savedArray (construct : Bool) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let D := Linked.declarations image
    let q := {(start 1) with links := fun _ => captureLink 0 1}
    let op := if construct then Rvalue.construct (.generic 0) 0 [.copy 0]
      else .intrinsic (.repeat (.generic 0)) [.constant (.int .u8) 0]
    let ty := if construct then Concrete.array_of (.scalar .non_null) 1
      else .array_of (.scalar (.int .u8)) 125001
    let stmt := Statement.assign 2 op
    let after := (q.put 2 (q.resultLinks stmt)).note 2 none
    let support := Linear.rootOnly q 2 stmt none
    let links := Linear.savedLinks D [] after 2 ty [] support
    if construct then support.isNone && decide (links = [([(0,0)],.captured 0 1)])
    else support.isSome && links.isEmpty

example : savedArray true := by decide +kernel
example : savedArray false := by decide +kernel

-- A second read of a protected holder must agree with the first. When
-- the second pointer names another holder, both unequal cases must
-- still type-check. Reject any trap on a reachable alternative.
open Rattle.Language Rust.Transfers in
private def observedTwice (other : Bool) (trap : Nat) (exclusive := false)
    (wrongSource := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let parent := Concrete.instance_of 50 (to_args [.scalar .bool])
    let second := if other then 1 else 0
    let jump := fun j => Body.seq (toBlock 4 j) .skip
    let test : Nat → Nat → Nat → Nat → Body := fun i x yes no =>
      let ptr := Place.deref (.copy i) (.generic 0)
      .seq (.assign x (.variant_at ptr)) (dispatch x (.arm [0] (jump yes) (.otherwise (jump no))))
    let bad := Body.seq .unreachable .skip
    let done := Body.seq (.return (.constant .unit 0)) .skip
    let rows := Arms.arm [0] (test 0 2 1 2) (.arm [1] (test second 3 3 trap)
      (.arm [2] (test second 3 4 3) (.arm [3] done (.otherwise bad))))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.non_null,.non_null],.unit,[.int .u32,.int .u32,.int .u32],
        .seq (toBlock 4 0) (.seq (.loop (dispatch 4 rows)) .skip)⟩
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let s : Source := {projected [] 0 with
      reference := fun i => if i < 2 then some exclusive else none
      accesses := fun _ j =>
        if j == 0 then some ([(0,⟨[.behind],.inspect⟩)],[1,2])
        else if j == 1 || j == 2 then
          some ([(if wrongSource then 1 else second,⟨[.behind],.inspect⟩)],[3,4])
        else some ([],[])}
    (ParameterFields.certify frame s f .empty (fun _ => none) 5 {}).isSome

example : observedTwice false 4 := by decide +kernel
example : !observedTwice true 4 := by decide +kernel
example : !observedTwice true 3 := by decide +kernel
example : observedTwice false 4 true := by decide +kernel
example : !observedTwice true 4 true := by decide +kernel
example : !observedTwice false 4 false true := by decide +kernel

-- A stored header can publish a region only through the original
-- shared pointer. Reusing the register or changing the holder, slot,
-- or type of the referenced cell cannot recover that publication.
open Rattle.Language Rust.Storage.Linear in
private def publishedHeader (holder off : Nat) (write := false) (overwrite := false) (mismatch := false) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let t := Concrete.instance_of 50 (to_args [.scalar .raw_pointer,.scalar (.int .u64)])
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.non_null],.unit,[],.skip⟩
    let F := Linked.frame image f [some t] (.scalar .unit)
    let args := {References.RegisterTypes.empty with
      roots := [3,4]
      nested := fun i d => if i == 3 && d == 8 then some (write,if mismatch then .scalar .unit else t) else none
      headers := [((holder,off),⟨7,[(0,1)],.atLeast 1⟩)]}
    let q := (start 1).record 0 [] (.captured 3 8)
    let q := if overwrite then q.put 0 else q
    (Linear.regionHeader F args [] q (.deref (.copy 0) (.generic 0))).any fun hit =>
      let out := hit.after 1 []
      out.links 1 [] == some (.parameter 7) &&
        out.links 1 [(0,1)] == some (.lower .u64 1) && (out.links 1 [(0,0)]).isNone

example : publishedHeader 3 8 := by decide +kernel
example : !publishedHeader 4 8 := by decide +kernel
example : !publishedHeader 3 0 := by decide +kernel
example : !publishedHeader 3 8 true := by decide +kernel
example : !publishedHeader 3 8 false true := by decide +kernel
example : !publishedHeader 3 8 false false true := by decide +kernel

open Rust.Storage.Linear in
private def headerAlternatives (limit : Nat) :=
  let layout : ParameterFields.Layout := {slots := [],bindings := [],cells := []}
  let plan : Scan.HeaderPlan :=
    {layout, requests := [⟨2,0,.scalar .bool⟩,⟨2,8,.scalar .bool⟩], cutoff := 2}
  (plan.cases .empty 2 .grouped limit).map fun views =>
    (views.map fun a => a.headers.map fun (_,h) => (h.publication,h.bound)).eraseDups.length

example : headerAlternatives 9 = some 9 := by decide +kernel
example : headerAlternatives 8 = none := by decide +kernel

open Rust.Storage.Linear in
private def copiedMeasure :=
  ((((start 3).record 0 [(0,1)] (.number .u64 0)).record 1 [] (.same 0 [(0,1)])).record
    2 [] (.same 1 []))

example : Ranges.comparedLink copiedMeasure 2 2 [] = some (.number .u64 0) := by decide +kernel
example : Ranges.comparedLink (copiedMeasure.put 0) 2 2 [] = none := by decide +kernel
example : Ranges.comparedLink (copiedMeasure.put 1) 2 2 [] = none := by decide +kernel
example : (Ranges.comparedLink copiedMeasure 1 2 []).bind (Ranges.determined .ge .u64 1) = none :=
  by decide +kernel

-- A pointer slot identifies a protected cell by both its holder and
-- its byte offset. Only stable, read-only views carry a selected tag.
open Rattle.Language Rust.Storage.Linear in
private def protectedVariant (k : Nat) (r := 3) (d := 8) (write := false) (overwritten := false) :=
  (Rust.translate #[returning #[.unit]]).toOption.map fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let parent := Concrete.instance_of 50 (to_args [.scalar .bool])
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.non_null],.unit,[],.skip⟩
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let args := {References.RegisterTypes.empty with
      roots := [3,4]
      nested := fun a off => if a == 3 && off == 8 then some (write,parent) else none
      nestedTags := [((r,d),k)]}
    let q := (start 1).record 0 [] (.captured 3 8)
    let q := if overwritten then q.put 0 else q
    let p := Place.deref (.copy 0) (.generic 0)
    let tag := (Linear.nestedTagCell frame args [] q p).bind (·.1)
    let selected := Linear.projectedView frame args [] q (.field_of p 1 0)
    (tag,selected.isSome)

example : protectedVariant 1 = some (some 1,true) := by decide +kernel
example : protectedVariant 0 = some (some 0,false) := by decide +kernel
example : protectedVariant 1 4 = some (none,false) := by decide +kernel
example : protectedVariant 1 3 0 = some (none,false) := by decide +kernel
example : protectedVariant 1 3 8 true = some (none,false) := by decide +kernel
example : protectedVariant 1 3 8 false true = some (none,false) := by decide +kernel

-- Both observations must apply to the same protected cell. Selecting
-- the outer variant permits reading the inner tag, not its payload.
open Rattle.Language Rust.Storage.Linear in
private def protectedPath (tags : List (Trail × Nat)) (changed := false) :=
  (Rust.translate #[returning #[.unit]]).toOption.map fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let child := Concrete.instance_of 50 (to_args [.scalar .bool])
    let parent := Concrete.instance_of 50 (to_args [child])
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.non_null],.unit,[],.skip⟩
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let args := {References.RegisterTypes.empty with
      roots := [3]
      views := fun r => if r == 3 then [⟨0,parent,none,tags,[]⟩] else []}
    let q := (start 1).record 0 [] (.captured 0 3)
    let q := if changed then q.put 0 else q
    let inside := Place.field_of (.deref (.copy 0) (.generic 0)) 1 0
    let tag := (Linear.tagCell frame args [] q inside).bind (·.1)
    let load := Linear.reader frame args [] q (.field_of inside 1 0)
    (tag,load.isSome)

example : protectedPath [([],1),([(1,0)],1)] = some (some 1,true) := by decide +kernel
example : protectedPath [([],1),([(1,0)],0)] = some (some 0,false) := by decide +kernel
example : protectedPath [([],1),([(1,1)],1)] = some (none,false) := by decide +kernel
example : protectedPath [([(1,0)],1)] = some (none,false) := by decide +kernel
example : protectedPath [([],1),([(1,0)],1)] true = some (none,false) := by decide +kernel

private def mixedChoices (limit : Nat) :=
  let layout : ParameterFields.Layout := {slots := [],bindings := [],cells := []}
  let ty := Rattle.Language.Concrete.instance_of 50 (Rattle.Language.to_args [.scalar .bool])
  let sites := [((2,none,[]),ty,2),((2,some 0,[]),ty,2),((2,some 8,[]),ty,2)]
  (ParameterFields.splitViews layout sites limit).map fun layouts =>
    (layouts.map fun a => (((a.domains.lookup 2).bind List.head?).bind (·.variant),
      a.nestedTags.lookup (2,0),a.nestedTags.lookup (2,8))).eraseDups.length

example : mixedChoices 8 = some 8 := by decide +kernel
example : mixedChoices 7 = none := by decide +kernel

private def nestedChoices (limit : Nat) :=
  let layout : ParameterFields.Layout := {slots := [],bindings := [],cells := []}
  let ty := Rattle.Language.Concrete.instance_of 50 (Rattle.Language.to_args [.scalar .bool])
  let sites := [((2,none,[]),ty,2),((2,none,[(1,0)]),ty,3)]
  (ParameterFields.splitViews layout sites limit).map fun layouts => layouts.map fun a =>
    let tags := ((a.domains.lookup 2).bind List.head?).map (·.tags) |>.getD []
    (tags.lookup [],tags.lookup [(1,0)],tags.lookup [(1,1)])

-- The first variant has no inner tag. The other has three cases.
-- The inner tag cannot justify a projection of its sibling.
example : nestedChoices 4 = some [(some 0,none,none),(some 1,some 0,none),
    (some 1,some 1,none),(some 1,some 2,none)] := by decide +kernel
example : nestedChoices 3 = none := by decide +kernel

private def variantChoices (limit : Nat) :=
  let layout : ParameterFields.Layout := {slots := [],bindings := [],cells := []}
  let ty := Rattle.Language.Concrete.instance_of 50 (Rattle.Language.to_args [.scalar .bool])
  let sites := [((2,none,[]),ty,2),((3,none,[]),ty,2)]
  (ParameterFields.splitViews layout sites limit).map fun layouts => layouts.map fun a =>
    [2,3].filterMap fun r => ((a.domains.lookup r).bind List.head?).bind (·.variant)

example : variantChoices 4 = some [[0,0],[0,1],[1,0],[1,1]] := by decide +kernel
example : variantChoices 3 = none := by decide +kernel

open Rattle.Language Rust.Transfers in
private def payloadSwitch (label field : Nat) (merged := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let ret := Body.seq (.return (.constant .unit 0)) .skip
    let yes := Body.seq (toBlock 5 1) .skip
    let no := Body.seq (toBlock 5 2) .skip
    let invalid := Body.seq (toBlock 5 3) .skip
    let cases := Arms.arm [label] yes (.arm [0] (if merged then yes else no) (.otherwise invalid))
    let test := Body.seq (.assign 2 (.variant_of (.copy 0)))
      (.seq (.assign 3 (.truncating_cast (.int .u32) .isize (.copy 2)))
        (.seq (.assign 4 (.operand (.copy 3))) (dispatch 4 cases)))
    let read := Body.seq (.assign 6 (.extract (.copy 0) 1 field))
      (.seq (.assign 7 (.operand (.copy 6))) ret)
    let arms := Arms.arm [0] test (.arm [1] read (.arm [2] ret (.otherwise (.seq .unreachable .skip))))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[.named_term 50 [0]]⟩,[.generic 1],.unit,
        [.unit,.int .u32,.isize,.isize,.int .u32,.generic 0,.generic 0],
        .seq (toBlock 5 0) (.seq (.loop (dispatch 5 arms)) .skip)⟩
    let s : Source := {projected [] 1 with
      reference := fun _ => none
      accesses := fun _ j => match j with
        | 0 => some ([(0,⟨[],.inspect⟩),(3,⟨[],.write⟩),(3,⟨[],.move⟩)],[1,2,3])
        | 1 => some ([(0,⟨[.right,.left,.left],.copy⟩),(7,⟨[],.write⟩)],[])
        | 2 | 3 => some ([],[])
        | _ => none}
    Symbolic.witness image f && Symbolic.checkCalls image s f (fun _ => none) 4

-- The selected label, field and every incoming edge must agree.
example : payloadSwitch 1 0 := by decide +kernel
example : !payloadSwitch 0 0 := by decide +kernel
example : !payloadSwitch 1 1 := by decide +kernel
example : !payloadSwitch 1 0 true := by decide +kernel

-- A stack product contains two options. Only one has an empty payload.
-- Both checkers must justify each omitted branch at the exact field.
open Rattle.Language Rust.Transfers in
private def storedChoice (tested allowed : Nat) (both := false) (wrongPath := false) :
    Bool × Bool := Id.run do
    let some image := (Rust.translate #[returning #[.unit]]).toOption | return (false,false)
    let image := {image with declarations :=
      [⟨50,"Choice",.type_definition optionDef⟩,⟨51,"Empty",.type_definition (layout .never)⟩,
       ⟨52,"Pair",.type_definition (tupleDef 2)⟩]}
    let home := Place.deref (.copy 6) (.generic 4)
    let jump := fun n => Body.seq (toBlock 5 n) .skip
    let labels := if both then [0,1] else [allowed]
    let test := Body.seq (.assign 2 (.variant_at (.field_of home 0 tested)))
      (dispatch 2 (.arm labels (jump 1) (.otherwise (jump 2))))
    let arms := Arms.arm [0] test (.arm [1] (.seq (.return (.constant .unit 0)) .skip)
      (.otherwise (.seq .unreachable .skip)))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[.named_term 51 [],.named_term 50 [1],.named_term 50 [0],.named_term 52 [2,3]]⟩,
        [.generic 4],.unit,[.generic 1,.int .u32,.generic 2,.generic 3,.int .u32,.non_null],
        .seq (.with_storage 6 (.generic 4)
          (.seq (.store home (.copy 0)) (.seq (toBlock 5 0) (.seq (.loop (dispatch 5 arms)) .skip)))) .skip⟩
    let s : Source := {projected [] 1 with
      reference := fun _ => none
      accesses := fun _ j => match j with
        | 0 => some ([(0,⟨field (if wrongPath then 1 else tested),.inspect⟩)],[1,2])
        | 1 | 2 => some ([],[])
        | _ => none}
    let concrete := Linked.checkFrameAt image f [.scalar .bool] fun frame =>
      Control.check frame s f (DirectCalls.none .empty) 3
    let symbolic := Symbolic.witness image f && Symbolic.checkCalls image s f (fun _ => none) 3
    return (concrete,symbolic)

example : storedChoice 0 0 = (true,true) := by decide +kernel
example : storedChoice 0 1 = (false,false) := by decide +kernel
example : storedChoice 1 0 = (false,false) := by decide +kernel
example : storedChoice 1 1 = (false,false) := by decide +kernel
example : storedChoice 1 1 true = (true,true) := by decide +kernel
example : storedChoice 0 0 false true = (false,false) := by decide +kernel

open Rattle.Language Rust.Transfers in
private def storedPayload (label field : Nat) (merged := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let parent := Concrete.instance_of 50 (to_args [.scalar .bool])
    let home := Place.deref (.copy 8) (.generic 0)
    let ret := Body.seq (.return (.constant .unit 0)) .skip
    let jump := fun n => Body.seq (toBlock 5 n) .skip
    let cases := Arms.arm [label] (jump 1) (.arm [0] (jump (if merged then 1 else 2)) (.otherwise (jump 3)))
    let test := Body.seq (.assign 2 (.variant_at home))
      (.seq (.assign 3 (.truncating_cast (.int .u32) .isize (.copy 2)))
        (.seq (.assign 4 (.operand (.copy 3))) (dispatch 4 cases)))
    let read := Body.seq (.assign 6 (.load (.field_of home 1 field)))
      (.seq (.assign 7 (.operand (.copy 6))) ret)
    let arms := Arms.arm [0] test (.arm [1] read (.arm [2] ret (.otherwise (.seq .unreachable .skip))))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.generic 0],.unit,[.unit,.int .u32,.isize,.isize,.int .u32,.bool,.bool,.non_null],
        .seq (.with_storage 8 (.generic 0)
          (.seq (.store home (.copy 0)) (.seq (toBlock 5 0) (.seq (.loop (dispatch 5 arms)) .skip)))) .skip⟩
    let s : Source := {projected [] 1 with
      reference := fun _ => none
      accesses := fun _ j => match j with
        | 0 => some ([(0,⟨[],.inspect⟩),(3,⟨[],.write⟩),(3,⟨[],.move⟩)],[1,2,3])
        | 1 => some ([(0,⟨[.right,.left,.left],.copy⟩),(7,⟨[],.write⟩)],[])
        | 2 | 3 => some ([],[])
        | _ => none}
    Control.check (Linked.frame image f [some parent] (.scalar .unit)) s f (DirectCalls.none .empty) 4

-- Both outputs of a tag switch can reach a join only when neither
-- requires the other variant's bytes.
example : storedPayload 1 0 := by decide +kernel
example : !storedPayload 0 0 := by decide +kernel
example : !storedPayload 1 1 := by decide +kernel
example : !storedPayload 1 0 true := by decide +kernel

-- Match both independent options in a pair. The first tag must survive
-- the test on the second option, in either order. No tag may be reused
-- as evidence for its sibling or survive a write to the home.
open Rattle.Language Rust.Transfers in
private def pairedPayload (first second : Nat) (merge := false) (wrong := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations :=
      [⟨50,"Choice",.type_definition optionDef⟩,⟨51,"Pair",.type_definition (tupleDef 2)⟩]}
    let home := Place.deref (.copy 8) (.generic 2)
    let ret := Body.seq (.return (.constant .unit 0)) .skip
    let jump := fun n => Body.seq (toBlock 5 n) .skip
    let test := fun j n => Body.seq (.assign 2 (.variant_at (.field_of home 0 j)))
      (dispatch 2 (.arm [1] (jump n) (.otherwise (jump (if merge then n else 3)))))
    let read := fun j x y rest => Body.seq (.assign x (.load (.field_of (.field_of home 0 j) 1 0)))
      (.seq (.assign y (.operand (.copy x))) rest)
    let arms := Arms.arm [0] (test first 1) (.arm [1] (test second 2)
      (.arm [2] (read 0 3 4 (read 1 6 7 ret)) (.otherwise ret)))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[.named_term 50 [0],.named_term 51 [1,1]]⟩,[.generic 2],.unit,
        [.unit,.int .u32,.generic 0,.generic 0,.int .u32,.generic 0,.generic 0,.non_null],
        .seq (.with_storage 8 (.generic 2)
          (.seq (.store home (.copy 0)) (.seq (toBlock 5 0) (.seq (.loop (dispatch 5 arms)) .skip)))) .skip⟩
    let payload := fun j => field j ++ [.right,.left,.left]
    let s : Source := {projected [] 1 with
      reference := fun _ => none
      accesses := fun _ j => match j with
        | 0 => some ([(0,⟨field first,.inspect⟩)],[1,3])
        | 1 => some ([(0,⟨field (if wrong then first else second),.inspect⟩)],[2,3])
        | 2 => some ([(0,⟨payload 0,.copy⟩),(4,⟨[],.write⟩),(0,⟨payload 1,.copy⟩),(7,⟨[],.write⟩)],[])
        | 3 => some ([],[])
        | _ => none}
    Symbolic.witness image f && Symbolic.checkCalls image s f (fun _ => none) 4

example : pairedPayload 0 1 := by decide +kernel
example : pairedPayload 1 0 := by decide +kernel
example : !pairedPayload 0 0 := by decide +kernel
example : !pairedPayload 1 1 := by decide +kernel
example : !pairedPayload 0 1 true := by decide +kernel
example : !pairedPayload 0 1 false true := by decide +kernel

open Rust.Storage.Linear in
example : let a : Trail := [(0,0)]
    let b : Trail := [(0,1)]
    let q := ((start 1).observeTag 8 2 1 a).observeTag 8 3 0 b
    Control.selectedHome q 8 1 a && Control.selectedHome q 8 0 b &&
    !Control.selectedHome q 8 0 a && !Control.selectedHome q 8 1 b &&
    !Control.selectedHome (q.store 8) 8 1 a && !Control.selectedHome (q.store 8) 8 0 b &&
    Control.selectedHome (q.store 9) 8 1 a := by decide +kernel

open Rattle.Language Rust.Transfers in
private def repeatedTag (hint : Option Nat) (precise := true) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let parent := Concrete.instance_of 50 (to_args [.scalar .bool])
    let home := Place.deref (.copy 8) (.generic 0)
    let ret := Body.seq (.return (.constant .unit 0)) .skip
    let jump := fun n => Body.seq (toBlock 5 n) .skip
    let test := fun yes no => Body.seq (.assign 2 (.variant_at home))
      (.seq (.assign 3 (.truncating_cast (.int .u32) .isize (.copy 2)))
        (.seq (.assign 4 (.operand (.copy 3)))
          (dispatch 4 (.arm [1] (jump yes) (.otherwise (jump no))))))
    let arms := Arms.arm [0] (test 1 2) (.arm [1] (test 2 3)
      (.arm [2] ret (.otherwise (.seq .unreachable .skip))))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.generic 0],.unit,[.unit,.int .u32,.isize,.isize,.int .u32,.bool,.bool,.non_null],
        .seq (.with_storage 8 (.generic 0)
          (.seq (.store home (.copy 0)) (.seq (toBlock 5 0) (.seq (.loop (dispatch 5 arms)) .skip)))) .skip⟩
    let s : Source := {projected [] 1 with
      reference := fun _ => none
      accesses := fun _ j => match j with
        | 0 | 1 => some ([(0,⟨if precise then [.right,.right] else [.right],.inspect⟩),
            (3,⟨[],.write⟩),(3,⟨[],.move⟩)],if j == 0 then [1,2] else [2])
        | 2 => some ([],[])
        | _ => none}
    Control.check (Linked.frame image f [some parent] (.scalar .unit)) s f (DirectCalls.none .empty) 4
      {selected := fun j => if j == 1 then (hint.map fun k => (8,k)).toList else []}

-- The missing second edge is justified only by the incoming tag.
example : repeatedTag (some 1) := by decide +kernel
example : !repeatedTag (some 0) := by decide +kernel
example : !repeatedTag none := by decide +kernel
example : !repeatedTag (some 1) false := by decide +kernel

open Rust.Borrow.Flow in
example : Flags.Tags.mark 0 [(0,⟨[],.inspect⟩),(0,⟨[],.inspect⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)] =
    [(0,⟨[],.inspect⟩),(0,⟨[.right,.right],.inspect⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)] :=
  by decide +kernel

open Rust.Storage.Linear in
example : let q := (start 1).observeTag 8 2 1
    Control.selectedHome q 8 1 && !(Control.selectedHome (q.store 8) 8 1) &&
    Control.selectedHome (q.store 9) 8 1 := by decide +kernel

open Rattle.Language Rust.Storage.Linear in
private def spilledChoice (overwrite : Bool) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let parent := Concrete.instance_of 50 (to_args [.scalar .bool])
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.unit,[.generic 0,.generic 0,.non_null],.skip⟩
    let F := Linked.frame image f [some parent] (.scalar .unit)
    let built := (start 0).put 1 ((start 0).productLinks 1 [.constant .bool 0])
    let copied := built.put 2 (built.operandLinks (.copy 1))
    let q := if overwrite then copied.put 2 else copied
    let rest := Body.seq (.store (.deref (.copy 3) (.generic 0)) (.copy 2)) .skip
    (Linear.destination F [(3,3,parent)] q 2 parent rest).any fun out =>
      Control.selectedHome out.next 3 1 && !Control.selectedHome out.next 3 0 &&
      !Control.selectedHome (out.next.store 3) 3 1

example : spilledChoice false := by decide +kernel
example : !spilledChoice true := by decide +kernel

open Rattle.Language Rust.Storage.Linear in
private def keepTag (dst : Local) :=
  let q := (start 1).put 1 (tagLink 0)
  ((q.put dst).links 1 []).isSome

example : keepTag 2 := by decide +kernel
example : !keepTag 0 := by decide +kernel
example : !keepTag 1 := by decide +kernel

open Rattle.Language Rust.Storage.Linear in
private def samePointer (ty : Ty) (j : Nat) (ready := true) (busy := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[ty],.unit,[.unit],.skip⟩
    let parent := Concrete.array_of (.scalar .bool) 2
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let q := start (if ready then 1 else 0)
    let q := if busy then {q with pending := [(0,0,[])]} else q
    let p := Place.field_of (.deref (.copy 0) (.generic 0)) 0 j
    (Linear.address frame .empty [] q p 0 (.behind :: field j)).isSome &&
      (Linear.cell frame .empty [] q p).isNone

-- Zero offset preserves a non-null pointer, with no load permission.
example : samePointer .non_null 0 := by decide +kernel
example : !samePointer .non_null 1 := by decide +kernel
example : !samePointer .non_null 0 false := by decide +kernel
example : !samePointer .non_null 0 true true := by decide +kernel
example : !samePointer .raw_pointer 0 := by decide +kernel

-- Only the extracted field supplies the nested pointer. The other
-- input can occupy a different offset of the same holder.
open Rattle.Language in
private def productTarget (k j : Nat) (exclusive : Nat → Bool := fun _ => false) : Footprints.Targets :=
  ((Rust.translate #[returning #[.unit]]).toOption.map fun image =>
    let body := Body.seq (.assign 2 (.construct (.generic 0) 0 [.copy 0,.copy 1]))
      (.seq (.assign 3 (.extract (.copy 2) k j))
        (.seq (.assign 4 (.load (.deref (.copy 3) .bool))) .skip))
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.non_null,.non_null],.unit,
      [.generic 0,.non_null,.bool],body⟩
    let parent := Concrete.array_of (.scalar .non_null) 2
    let F := Linked.frame image f [some parent] (.scalar .unit)
    ParameterFields.loadedTargets F f [(0,7,0),(1,7,8)] exclusive).getD []

example : productTarget 0 0 = [((7,0),false,.scalar .bool)] := by decide +kernel
example : productTarget 0 1 = [((7,8),false,.scalar .bool)] := by decide +kernel
example : productTarget 0 1 (· == 1) = [((7,8),true,.scalar .bool)] := by decide +kernel
example : productTarget 0 1 (· == 0) = [((7,8),false,.scalar .bool)] := by decide +kernel
example : productTarget 1 1 = [] := by decide +kernel
example : productTarget 0 2 = [] := by decide +kernel

-- The copied pointer has no original projection syntax. Both a live
-- stack allocation and a published allocation can establish the same
-- checked element at byte offset four. Neither permits a type change,
-- a misaligned offset, an overrun or a read without storage evidence.
open Rattle.Language Rust.Storage.Linear in
private def displacedRead (stack available : Bool) (off : Nat) (t : Ty) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.non_null],.unit,[.non_null,.non_null],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let parent := Concrete.array_of (.scalar (.int .u32)) 2
    let hs := if stack then [(0,0,parent)] else []
    let args := {References.RegisterTypes.empty with
      returns := fun _ => if !stack && available then .readable parent else .value}
    let q := if stack then (if available then (start 1).store 0 else start 1)
      else (start 1).record 0 [] (.returned 9 0)
    let q := q.point 1 ⟨0,off,.deref (.copy 2) t⟩
    (Linear.reader frame args hs q (.deref (.copy 1) t)).any fun read =>
      read.name == 1 && read.path == [.behind]

example : ∀ stack : Bool, displacedRead stack true 4 (.int .u32) = true := by decide +kernel
example : ∀ stack : Bool, displacedRead stack true 2 (.int .u32) = false := by decide +kernel
example : ∀ stack : Bool, displacedRead stack true 8 (.int .u32) = false := by decide +kernel
-- A numeric view of fully initialized stack bytes needs no component
-- identity. A published array still supplies only its declared members.
example : displacedRead true true 4 (.int .i32) = true := by decide +kernel
example : displacedRead false true 4 (.int .i32) = false := by decide +kernel
example : ∀ stack : Bool, displacedRead stack true 4 .non_null = false := by decide +kernel
example : ∀ stack : Bool, displacedRead stack false 4 (.int .u32) = false := by decide +kernel

-- The input holder keeps its original share. A derived address must
-- identify the same interval of the selected variant. The source event
-- must still name the register through which the load takes place.
open Rattle.Language Rust.Storage.Linear in
private def variantRead (k : Option Nat) (derived : Bool) (delta := 0) (cap := true) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let parent := Concrete.instance_of 50 (to_args [.scalar (.int .u32)])
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.non_null],.unit,[.non_null],.skip⟩
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    (Products.payloadAt (Linked.declarations image) parent 1 0).any fun child =>
      let field := Place.field_of (.deref (.copy 0) (.generic 0)) 1 0
      let q := (start 1).record 0 [] (.captured 0 2)
      let q := q.point 1 ⟨0,child.offset + delta,field⟩
      let args := {References.RegisterTypes.one 2 cap [] with
        views := fun d => if d == 2 then [⟨0,parent,none,k.toList.map ([],·),[]⟩] else []}
      let p := if derived then Place.deref (.copy 1) (.int .u32) else field
      (Linear.reader frame args [] q p).any fun read =>
        read.name == (if derived then 1 else 0) &&
          read.path == (if derived then [.behind] else [.behind,.right,.left,.left])

example : variantRead (some 1) false := by decide +kernel
example : variantRead (some 1) true := by decide +kernel
example : variantRead (some 1) true 0 false := by decide +kernel
example : !variantRead (some 0) false := by decide +kernel
example : !variantRead (some 0) true := by decide +kernel
example : !variantRead none true := by decide +kernel
example : !variantRead (some 1) true 1 := by decide +kernel

open Rattle.Language Rust.Storage.Linear in
private def viewExtent (off : Nat) (published := true) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[.non_null],.unit,[.unit],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let q := {start 1 with links := fun _ => captureLink 0 2}
    let args := {References.RegisterTypes.one 2 false [] with
      views := fun d => if d == 2 && published then [⟨8,.scalar .bool,none,[],[]⟩] else []}
    (Linear.withinAllocation frame args [] q 1 0 off).isSome &&
      (Linear.cell frame args [] q (.deref (.copy 0) .bool)).isNone

-- Address arithmetic through the final byte of the view is justified.
-- The holder supplies no read of the gap between base and field.
example : viewExtent 9 := by decide +kernel
example : !viewExtent 10 := by decide +kernel
example : !viewExtent 8 false := by decide +kernel

open Rattle.Language Rust.Storage.Linear in
private def payloadSlot (k : Nat) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    singlePayload (Linked.declarations image) (.instance_of 50 (to_args [.scalar .bool])) k

example : payloadSlot 1 := by decide +kernel
example : !payloadSlot 0 := by decide +kernel
example : !payloadSlot 2 := by decide +kernel

-- A read independent of the tag must work for every possible
-- constructor, and supplies no permission to change the payload.
open Rattle.Language Rust.Storage.Linear in
private def commonPayload (left : Concrete) (right : Option Concrete) (k : Nat) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let defn := if right.isSome then resultDef else optionDef
    let image := {image with declarations := [⟨50,"Choice",.type_definition defn⟩]}
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.unit,[.non_null],.skip⟩
    let parent := Concrete.instance_of 50 (to_args (left :: right.toList))
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let q := (start 1).record 0 [] (.projected 9 [])
    let args := {References.RegisterTypes.empty with returns := fun _ => .readable parent true}
    let p := Place.field_of (.deref (.copy 0) (.generic 0)) k 0
    (Linear.cell frame args [] q p).isSome && (Linear.writer frame args [] q p).isNone

example : commonPayload (.scalar (.int .u8)) (some (.scalar (.int .u8))) 0 := by decide +kernel
example : commonPayload (.scalar (.int .u8)) (some (.scalar (.int .u8))) 1 := by decide +kernel
example : !commonPayload (.scalar (.int .u8)) (some (.scalar (.int .u8))) 2 := by decide +kernel
example : !commonPayload (.scalar (.int .u8)) (some (.scalar (.int .i8))) 0 := by decide +kernel
example : !commonPayload (.scalar (.int .u32)) none 1 := by decide +kernel

open Rattle.Language Rust.Storage.Linear in
private def payloadWrite (child : Concrete) (ty : Ty) (tag : Nat) (filled := true) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.unit,[.unit,.non_null,.non_null],.skip⟩
    let parent := Concrete.instance_of 50 (to_args [child])
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let q := (if filled then (start 0).store 1 else start 0).observeTag 1 3 tag
    let p := Place.field_of (.deref (.copy 1) (.generic 0)) 1 0
    let hs := [(1,1,parent)]
    (Linear.writer frame .empty hs q p).any fun direct =>
      !(Control.selectedHome direct.next 1 tag) &&
      (Products.readable frame q.sources p).any fun field =>
        let next := q.point 2 ⟨1,field.offset,p⟩
        (Linear.writer frame .empty hs next (.deref (.copy 2) ty)).isSome

-- A write can preserve a tag by leaving its bytes untouched or by
-- reestablishing the tag from a valid non-null pointer.
example : payloadWrite (.scalar (.int .u32)) (.int .u32) 1 := by decide +kernel
example : !payloadWrite (.scalar (.int .u32)) (.int .u32) 0 := by decide +kernel
example : !payloadWrite (.scalar (.int .u32)) (.int .u32) 1 false := by decide +kernel
example : payloadWrite (.scalar .non_null) .non_null 1 := by decide +kernel
example : !payloadWrite (.scalar .non_null) .non_null 0 := by decide +kernel
example : !payloadWrite (.scalar .non_null) .non_null 1 false := by decide +kernel

-- A discriminant read through a register names that register but
-- refines its physical home. The stored tag alone cannot validate an
-- unrelated field address, a stale payload or a different displacement.
open Rattle.Language Rust.Storage.Linear in
private def aliasedChoice (base delta tag : Nat) (stale := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.unit,[.unit,.non_null,.non_null,.non_null],.skip⟩
    let parent := Concrete.instance_of 50 (to_args [.scalar (.int .u32)])
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let home := Place.deref (.copy 1) (.generic 0)
    let alias := Place.deref (.copy 2) (.generic 0)
    let hs := [(1,1,parent)]
    let q := ((start 0).store 1).point 2 ⟨1,base,home⟩
    (Linear.observedSite frame .empty hs q alias).any fun site =>
      site.root == 1 && site.name == 2 && site.path == [.behind] && site.trail.isEmpty &&
      let q := q.observeTag site.root 4 tag site.trail
      (Products.readable frame q.sources (.field_of home 1 0)).any fun part =>
        let q := if stale then q.store 1 else q
        let q := q.point 3 ⟨1,part.offset + delta,.field_of alias 1 0⟩
        let target := Place.deref (.copy 3) (.int .u32)
        (Linear.cell frame .empty hs q target).isSome &&
          (Linear.writer frame .empty hs q target).any fun writer =>
            writer.name == 3 && writer.path == [.behind] && !Control.selectedHome writer.next 1 tag

example : aliasedChoice 0 0 1 := by decide +kernel
example : !aliasedChoice 1 0 1 := by decide +kernel
example : !aliasedChoice 0 1 1 := by decide +kernel
example : !aliasedChoice 0 0 0 := by decide +kernel
example : !aliasedChoice 0 0 1 true := by decide +kernel

open Rattle.Language Rust.Storage.Linear in
private def nestedChoice (observed field tag : Nat) (overwrite := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let parent := Concrete.array_of (.instance_of 50 (to_args [.scalar (.int .u32)])) 2
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.unit,[.unit,.non_null,.int .u32],.skip⟩
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let q := ((start 0).store 1).observeTag 1 2 tag [(0,observed)]
    let q := if overwrite then q.store 1 else q
    let p := Place.field_of (.field_of (.deref (.copy 1) (.generic 0)) 0 field) 1 0
    let hs := [(1,1,parent)]
    (Linear.cell frame .empty hs q p).isSome &&
      (Linear.writer frame .empty hs q p).any fun w =>
        !(Control.selectedHome w.next 1 tag [(0,observed)])

example : nestedChoice 1 1 1 := by decide +kernel
example : !nestedChoice 0 1 1 := by decide +kernel
example : !nestedChoice 1 1 0 := by decide +kernel
example : !nestedChoice 1 1 1 true := by decide +kernel

open Rattle.Language Rust.Storage.Linear in
private def variantAddress (k j : Nat) (path : Borrow.Places.Path) (filled := true) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.unit,[.unit,.non_null],.skip⟩
    let parent := Concrete.instance_of 50 (to_args [.scalar .bool])
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let q := if filled then (start 0).spill 1 0 else start 0
    let p := Place.field_of (.deref (.copy 1) (.generic 0)) k j
    (Linear.address frame .empty [(1,1,parent)] q p 0 path).isSome &&
      (Linear.cell frame .empty [(1,1,parent)] q p).isNone

-- Naming a variant field does not allow loading it from an unrefined sum.
example : variantAddress 1 0 [.right,.left,.left] := by decide +kernel
example : !variantAddress 0 0 [.left,.left] := by decide +kernel
example : !variantAddress 1 1 [.right,.left,.right,.left] := by decide +kernel
example : !variantAddress 2 0 [.right,.right,.left,.left] := by decide +kernel
example : !variantAddress 1 0 [.left,.left] := by decide +kernel
example : !variantAddress 1 0 [.right,.left,.left] false := by decide +kernel

-- Both continuations evaluate the function pointer before the value.
-- Its scratch copy has to consume the same source operand on each edge.
open Rattle.Language Rust.Transfers in
private def indirectReport (entry : Nat) (onFailure : Linear.Trace) (storeOnFailure := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Outcome",.type_definition optionDef⟩]}
    let jump := fun i => Body.seq (toBlock 2 i) .skip
    let use := callReport 3 4 1 (.indirect (.copy 6)) [.copy 0] (jump 1) (jump 2)
    let report := Body.seq (.assign 5 (.function_pointer (.function entry [])))
      (.seq (.assign 6 (.operand (.copy 5))) use)
    let arms := Arms.arm [0] report (.arm [1] (.seq (.return (.copy 1)) .skip)
      (.otherwise (.seq (.return (.constant .bool 0)) .skip)))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.bool],.bool,[.bool,.int .u32,.generic 0,.int .u32,.non_null,.non_null],
        .seq (toBlock 2 0) (.seq (.loop (dispatch 2 arms)) .skip)⟩
    let write : Linear.Trace := [(1,⟨[],.write⟩)]
    let s : Source := {projected [] 1 with
      reference := fun _ => none
      accesses := fun _ j => match j with
        | 0 => some ([(5,⟨[],.write⟩)],[3,4])
        | 1 => some ([(1,⟨[],.move⟩)],[])
        | 2 => some ([],[])
        | 3 => some ([(5,⟨[],.move⟩),(0,⟨[],.copy⟩)] ++ write,[1])
        | 4 => some (onFailure ++ (if storeOnFailure then write else []),[2])
        | _ => none}
    let status := Concrete.instance_of 50 (to_args [.scalar .bool])
    Control.check (Linked.frame image f [some status] (.scalar .bool)) s f
      (signatures .empty fun id => if id == 6 then some ([.scalar .bool],status) else none) 3

private def callbackReads : Linear.Trace := [(5,⟨[],.move⟩),(0,⟨[],.copy⟩)]
example : indirectReport 6 callbackReads := by decide +kernel
example : !indirectReport 7 callbackReads := by decide +kernel
example : !indirectReport 6 callbackReads.tail := by decide +kernel
example : !indirectReport 6 callbackReads.reverse := by decide +kernel
example : !indirectReport 6 callbackReads true := by decide +kernel

open Rattle.Language Rust.Transfers in
private def reportCheck (omitRead writeUnwind returnUnwind : Bool)
    (symbolic := false) (payload : Rattle.Language.Ty := .bool) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Outcome",.type_definition optionDef⟩]}
    let jump := fun n => Body.seq (toBlock 2 n) .skip
    let ret := Body.seq (.return (.copy 1)) .skip
    let report := callReport 3 4 1 (.function 6 []) [.copy 0] (jump 1) (jump 2)
    let arms : Arms := .arm [0] report (.arm [1] ret (.otherwise
      (if returnUnwind then ret else .seq (.return (.constant .bool 0)) .skip)))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.bool],.bool,[.bool,.int .u32,.generic 0,.int .u32],
        .seq (toBlock 2 0) (.seq (.loop (dispatch 2 arms)) .skip)⟩
    let read : Linear.Trace := [(0,⟨[],.copy⟩)]
    let write : Linear.Trace := [(1,⟨[],.write⟩)]
    let s : Source := {
      projected [] 1 with
      reference := fun _ => none
      accesses := fun _ j => match j with
        | 0 => some ([],[3,4])
        | 1 => some ([(1,⟨[],.move⟩)],[])
        | 2 => some (if returnUnwind then [(1,⟨[],.move⟩)] else [],[])
        | 3 => some (read ++ write,[1])
        | 4 => some ((if omitRead then [] else read) ++ (if writeUnwind then write else []),[2])
        | _ => none }
    let status := Concrete.instance_of 50 (to_args [.scalar .bool])
    if symbolic then
      let g := {f with
        generics := ⟨1,[.type_term payload,.named_term 50 [1]]⟩
        variables := [.bool,.int .u32,.generic 2,.int .u32]}
      Symbolic.witness image g &&
        Symbolic.checkCalls image s g (fun _ => some ([.bool],.generic 2)) 3
    else
      Control.check (Linked.frame image f [some status] (.scalar .bool)) s f
        (signatures .empty (fun _ => some ([.scalar .bool],status))) 3

-- Both exits read the argument. The unwind edge cannot initialize the
-- destination in its trace or let the handler read the missing payload.
example : reportCheck false false false := by decide +kernel
example : !reportCheck true false false := by decide +kernel
example : !reportCheck false true false := by decide +kernel
example : !reportCheck false false true := by decide +kernel
example : reportCheck false false false true := by decide +kernel
example : !reportCheck false false false true .unit := by decide +kernel
example : !reportCheck true false false true := by decide +kernel
example : !reportCheck false true false true := by decide +kernel
example : !reportCheck false false true true := by decide +kernel

open Rattle.Language in
private def carried (ty : Concrete) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Slice",.type_definition sliceRefDef⟩]}
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.generic 0],.unit,[.unit],.skip⟩
    let frame := Linked.frame image f [some ty] (.scalar .unit)
    let s : Source := { projected [] 1 with reference := fun i => if i == 0 then some false else none }
    let args := Footprints.infer frame f (.one 0 false [(0,.scalar .bool)])
    holdersMatch frame s f args && (args.cellsAt 0).isEmpty && args.roots.isEmpty &&
      !rootsMatch frame s f args

-- A wide pointer can travel as a value. It provides no cells and cannot
-- substitute for a plain pointer in a derivation that follows origins.
example : carried (.instance_of 50 .no_args) := by decide +kernel
example : !carried (.scalar .non_null) := by decide +kernel
example : !carried (.scalar .bool) := by decide +kernel

open Rattle.Language in
private def addressValue (rv : Rvalue) (env : Option Concrete) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[],.non_null,[.non_null],.seq (.assign 0 rv) (.seq (.return (.copy 0)) .skip)⟩
    let s : Source := {
      projected [] 0 with
      reference := fun _ => none
      accesses := fun _ _ => some ([(0,⟨[],.write⟩),(0,⟨[],.move⟩)],[]) }
    Linear.check (Linked.frame image f [env] (.scalar .non_null)) s f

-- Table pointers require an implementation witness in the environment.
-- A non-null scalar or a missing term cannot name a table.
example : addressValue (.table_pointer 0) (some (.witness_of 7 .no_args)) := by decide +kernel
example : !addressValue (.table_pointer 0) (some (.scalar .non_null)) := by decide +kernel
example : !addressValue (.table_pointer 0) none := by decide +kernel
example : addressValue (.function_pointer (.function 3 [])) none := by decide +kernel

open Rattle.Language in
private def cellCheck (hasCell overwrite : Bool) (path : Path) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let read := Body.seq (.assign 2 (.load (.deref (.copy 0) .bool)))
      (.seq (.assign 1 (.operand (.copy 2))) (.seq (.return (.copy 1)) .skip))
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.non_null],.bool,[.bool,.bool],
        if overwrite then .seq (.assign 0 (.operand (.copy 0))) read else read⟩
    let s : Source := {
      projected [] 1 with
      reference := fun i => if i == 0 then some false else none
      accesses := fun _ _ =>
        let initial := if overwrite then [(0,⟨[],.copy⟩),(0,⟨[],.write⟩)] else []
        some (initial ++ [(0,⟨path,.copy⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)],[]) }
    let frame := Linked.frame image f [] (.scalar .bool)
    let base := References.RegisterTypes.one 0 false []
    let args := if hasCell then Footprints.infer frame f base else base
    Linear.check frame s f args

-- A live non-null register alone supplies no bytes. A register that has
-- been overwritten must be linked to a holder again before dereferencing.
example : cellCheck true false [.behind] := by decide +kernel
example : !cellCheck false false [.behind] := by decide +kernel
example : !cellCheck true false [] := by decide +kernel
example : !cellCheck true true [.behind] := by decide +kernel

open Rattle.Language in
private def overlappingReads (exclusive : Bool) (count : Nat) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let parent := Concrete.array_of (.scalar .bool) 2
    let p := Place.deref (.copy 0) (.generic 0)
    let child := p.field_of 0 1
    let body := Body.seq (.assign 1 (.load p))
      (.seq (.assign 2 (.load child))
        (.seq (.assign 3 (.load child)) (.seq (.return (.copy 3)) .skip)))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.non_null],.bool,[.generic 0,.bool,.bool],body⟩
    let s : Source := { projected [] 1 with
      reference := fun i => if i == 0 then some exclusive else none
      accesses := fun _ _ => some ([(0,⟨[.behind],.copy⟩),(1,⟨[],.write⟩),
        (0,⟨.behind :: field 1,.copy⟩),(2,⟨[],.write⟩),
        (0,⟨.behind :: field 1,.copy⟩),(3,⟨[],.write⟩),(3,⟨[],.move⟩)],[]) }
    let frame := Linked.frame image f [some parent] (.scalar .bool)
    let args := Footprints.infer frame f (.one 0 exclusive [])
    (args.cellsAt 0).length == count && Linear.check frame s f args

-- The repeated field needs one read share, in addition to the share of
-- the parent. Two overlapping whole shares cannot give such an entry.
example : overlappingReads false 2 := by decide +kernel
example : !overlappingReads false 1 := by decide +kernel
example : !overlappingReads true 2 := by decide +kernel
example : !overlappingReads true 0 := by decide +kernel

-- A component of a product parameter has its own pointer, access
-- mode and holder. The control-flow proof checks the extraction and
-- the same pointer must reach the second block.
open Rattle.Language Rust.Transfers in
private def fieldEntry (source extracted : Nat) (exclusive store : Bool)
    (terminal := false) (extraEdge := false) (batch := false) (productPath := false) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let ptr := Place.deref (.copy 2) .bool
    let beginRow := fun tail => Body.seq (.assign 3 (.extract (.copy 0) 0 extracted))
      (.seq (.assign 2 (.operand (.copy 3))) tail)
    let first := beginRow (.seq (toBlock 4 1) .skip)
    let last := if store then
        Body.seq (.store ptr (.constant .bool 1)) (.seq (.return (.constant .bool 0)) .skip)
      else .seq (.assign 1 (.load ptr)) (.seq (.return (.copy 1)) .skip)
    let arms := Arms.arm [0] first (.arm [1] last (.otherwise (.seq .unreachable .skip)))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.generic 0],.bool,[.bool,.non_null,.non_null,.int .u32],
        if terminal then beginRow last else .seq (toBlock 4 0) (.seq (.loop (dispatch 4 arms)) .skip)⟩
    let path := if productPath then field source else elementSlot source
    let init : List Borrow.Places.Event := [(0,⟨path,.copy⟩),(2,⟨[],.write⟩)]
    let finish : List Borrow.Places.Event := if store then [(2,⟨[.behind],.write⟩)]
      else [(2,⟨[.behind],.copy⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)]
    let s : Source := {projected [] 0 with
      reference := fun _ => none
      fields := fun i => if i == 0 then [(path,exclusive)] else []
      accesses := fun _ j =>
        if terminal then some (init ++ finish,if extraEdge then [1] else [])
        else if j == 0 then some (init,[1]) else some (finish,[])}
    let frame := Linked.frame image f [some (.array_of (.scalar .non_null) 2)] (.scalar .bool)
    let sig := fun _ : Nat => (none : Option (List Concrete × Concrete))
    if batch then
      (ParameterFields.infer frame s f).any fun a =>
        let h : Control.Hints := {links := a.links frame f .empty sig}
        (ParameterFields.prepare frame s f .empty sig 2 h a).any fun p =>
          p.tests.length == 3 && p.tests.all id
    else (ParameterFields.certify frame s f .empty sig 2 {}).isSome

example : fieldEntry 1 1 false false (batch := true) := by decide +kernel
example : fieldEntry 0 0 true true (batch := true) := by decide +kernel
example : !fieldEntry 1 1 false true (batch := true) := by decide +kernel
example : !fieldEntry 0 1 true false (batch := true) := by decide +kernel

example : !fieldEntry 1 1 false false (productPath := true) := by decide +kernel
example : fieldEntry 1 1 false false := by decide +kernel
example : fieldEntry 0 0 true true := by decide +kernel
example : !fieldEntry 1 1 false true := by decide +kernel
example : !fieldEntry 0 1 true false := by decide +kernel
example : !fieldEntry 2 2 true true := by decide +kernel

example : fieldEntry 1 1 false false true := by decide +kernel
example : fieldEntry 0 0 true true true := by decide +kernel
example : !fieldEntry 1 1 false true true := by decide +kernel
example : !fieldEntry 0 1 true false true := by decide +kernel
example : !fieldEntry 0 0 true true true true := by decide +kernel

-- A whole pointer can be passed through a product and extracted in
-- another block. The holder still controls access through that copy.
open Rattle.Language Rust.Transfers in
private def packedArgument (cap : Option Bool) (index : Nat) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let first := Body.seq (.assign 2 (.construct (.generic 0) 0 [.copy 0])) (.seq (toBlock 5 1) .skip)
    let last := Body.seq (.assign 3 (.extract (.copy 2) 0 index))
      (.seq (.assign 4 (.operand (.copy 3)))
        (.seq (.store (.deref (.copy 4) .bool) (.constant .bool 1))
          (.seq (.return (.constant .bool 0)) .skip)))
    let arms := Arms.arm [0] first (.arm [1] last (.otherwise (.seq .unreachable .skip)))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.non_null],.bool,[.bool,.generic 0,.non_null,.non_null,.int .u32],
        .seq (toBlock 5 0) (.seq (.loop (dispatch 5 arms)) .skip)⟩
    let s : Source := {projected [] 0 with
      reference := fun i => if i == 0 then cap else none
      accesses := fun _ j =>
        if j == 0 then some ([(0,⟨[],.move⟩),(2,⟨[],.write⟩)],[1])
        else some ([(2,⟨field index,.move⟩),(4,⟨[],.write⟩),(4,⟨[.behind],.write⟩)],[])}
    let frame := Linked.frame image f [some (.array_of (.scalar .non_null) 1)] (.scalar .bool)
    (ParameterFields.certify frame s f .empty (fun _ => none) 2 {}).isSome

example : packedArgument (some true) 0 := by decide +kernel
example : !packedArgument (some true) 1 := by decide +kernel
example : !packedArgument (some false) 0 := by decide +kernel
example : !packedArgument none 0 := by decide +kernel

-- Without a frame update, only an exclusive receiver of a non-returning
-- body rules out completion. Both suspended states remain possible.
open Miri.MIR in
private def frameStates (last : TerminatorKind) (exclusive : Bool) (arg : Nat) :=
  let f := returning #[.unit,.ref (if exclusive then .Mut else .Not) 2,
    .aggregate (.frame 0 0 [⟨[],none⟩,⟨[],none⟩]) [3],.int .u32]
  let block : BasicBlock := ⟨#[],⟨⟨⟨0⟩,0⟩,last⟩,false⟩
  let m := {f with body := {f.body with argumentCount := 2, locals := #[0,1,1], basicBlocks := #[block]}}
  (Scan.parameterLimits m (arg,[])).map (·.values)

example : frameStates .Unreachable true 0 = [[0,3,4]] := by decide +kernel
example : frameStates .Return true 0 = [[0,1,3,4]] := by decide +kernel
example : frameStates .Unreachable false 0 = [[0,1,3,4]] := by decide +kernel
example : frameStates .Unreachable true 1 = [[0,1,3,4]] := by decide +kernel

-- The set of legal states comes from the input holder. An extra
-- state can reach the default arm and every write must stay in range.
open Rattle.Language Rust.Transfers in
private def domainEntry (states : List Nat) (written : Nat) (exclusive : Bool)
    (abort : Bool := false) (permitted : Bool := false) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let ptr := Place.deref (.copy 2) (.int .u32)
    let first := Body.seq (.assign 3 (.extract (.copy 0) 0 0))
      (.seq (.assign 2 (.operand (.copy 3))) (.seq (toBlock 4 1) .skip))
    let select := Arms.arm [0,1] (.seq (toBlock 4 2) .skip)
      (.otherwise (.seq (toBlock 4 3) .skip))
    let read := Body.seq (.assign 1 (.load ptr)) (dispatch 1 select)
    let finish := if abort then Statement.abort .user_abort else .return (.constant .unit 0)
    let store := Body.seq (.store ptr (.constant (.int .u32) written)) (.seq finish .skip)
    let bad := Body.seq .unreachable .skip
    let arms := Arms.arm [0] first (.arm [1] read (.arm [2] store (.arm [3] bad (.otherwise bad))))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.generic 0],.unit,[.int .u32,.non_null,.non_null,.int .u32],
        .seq (toBlock 4 0) (.seq (.loop (dispatch 4 arms)) .skip)⟩
    let s : Source := {projected [] 0 with
      reference := fun _ => none
      fields := fun i => if i == 0 then [(elementSlot 0,exclusive)] else []
      accesses := fun _ j => match j with
        | 0 => some ([(0,⟨elementSlot 0,.copy⟩),(2,⟨[],.write⟩)],[1])
        | 1 => some ([(2,⟨[.behind],.copy⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)],[2,3])
        | 2 => some ([(2,⟨[.behind],.write⟩)],[])
        | _ => some ([],[])}
    let frame := Linked.frame image f [some (.array_of (.scalar .non_null) 1)] (.scalar .unit)
    let args := {Rust.References.RegisterTypes.empty with
      effects := fun op => permitted && (op matches .abort .user_abort)}
    (ParameterFields.certify frame s f args (fun _ => none) 4 {}
      (fun _ => [⟨[],.u32,states,[]⟩])).isSome

example : domainEntry [0,1] 1 true := by decide +kernel
example : !domainEntry [0,1] 2 true := by decide +kernel
example : !domainEntry [0,1,2] 1 true := by decide +kernel
example : !domainEntry [0,1] 1 false := by decide +kernel
example : domainEntry [0,1] 2 true true true := by decide +kernel
example : !domainEntry [0,1] 2 true true false := by decide +kernel
example : !domainEntry [0,1] 2 false true true := by decide +kernel
example : !domainEntry [0,1] 2 true false true := by decide +kernel

-- Substituting the unrelated type parameter leaves the input's domain
-- fixed. Each successful store has to restore that domain.
open Rattle.Language Rust.Transfers in
private def symbolicDomain (states : List Nat) (written : Nat) (exclusive := true) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let ptr := Place.deref (.copy 0) (.int .u32)
    let select := Arms.arm [0,1] (.seq (toBlock 3 1) .skip)
      (.otherwise (.seq (toBlock 3 2) .skip))
    let read := Body.seq (.assign 1 (.load ptr)) (dispatch 1 select)
    let store := Body.seq (.assign 2 (.operand (.constant (.int .u32) written)))
      (.seq (.store ptr (.copy 2)) (.seq (.return (.constant .unit 0)) .skip))
    let bad := Body.seq .unreachable .skip
    let arms := Arms.arm [0] read (.arm [1] store (.arm [2] bad (.otherwise bad)))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.non_null],.unit,[.int .u32,.int .u32,.int .u32,.generic 0],
        .seq (toBlock 3 0) (.seq (.loop (dispatch 3 arms)) .skip)⟩
    let s : Source := {projected [] 0 with
      reference := fun i => if i == 0 then some exclusive else none
      accesses := fun _ j => match j with
        | 0 => some ([(0,⟨[.behind],.copy⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)],[1,2])
        | 1 => some ([(0,⟨[.behind],.write⟩)],[])
        | _ => some ([],[])}
    (Symbolic.checkFieldsAt image s f (fun _ => none) 3 (fun _ => none) {}
      [.scalar .bool] (fun _ => [⟨[],.u32,states,[]⟩])).isSome

example : symbolicDomain [0,1] 1 := by decide +kernel
example : !symbolicDomain [0,1] 2 := by decide +kernel
example : !symbolicDomain [0,1,2] 1 := by decide +kernel
example : !symbolicDomain [0,1] 1 false := by decide +kernel

open Rattle.Language in
private def nestedCheck (write overwrite : Bool) (path : Path)
    (spec : Option (Bool × Concrete) := none) (member : Option Nat := none)
    (uniform := false) (edges : List Nat := []) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let scalar := if uniform && !write then Ty.generic 0 else .bool
    let inner := match member with
      | none => Place.deref (.copy 2) scalar
      | some j => Place.field_of (.deref (.copy 2) (.generic 0)) 0 j
    let last := if write then
        Body.seq (.store inner (.constant .bool 1)) (.seq (.return (.constant .bool 0)) .skip)
      else .seq (.assign 1 (.load inner)) (.seq (.return (.copy 1)) .skip)
    let body := Body.seq (.assign 3 (.load (.deref (.copy 0) .non_null)))
      (.seq (.assign 2 (.operand (.copy 3)))
        (if overwrite then .seq (.assign 2 (.operand (.copy 0))) last else last))
    let f : Rattle.Language.Function :=
      ⟨⟨(uniform || member.isSome).toNat,[]⟩,[.non_null],scalar,[scalar,.non_null,.non_null],body⟩
    let s : Source := {projected [] 1 with
      reference := fun i => if i == 0 then some write else none
      accesses := fun _ _ =>
        let extra := if overwrite then [(0,⟨[],.copy⟩),(2,⟨[],.write⟩)] else []
        let use := if write then [(2,⟨path,.write⟩)] else
          [(2,⟨path,.copy⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)]
        some ([(0,⟨[.behind],.copy⟩),(2,⟨[],.write⟩)] ++ extra ++ use,edges)}
    if uniform then
      (Symbolic.checkFieldsAt image s f (fun _ => none) 1 (fun _ => none) {}
        [.array_of (.scalar .bool) 2] (fun _ => [])).isSome
    else
      let frame := Linked.frame image f (member.toList.map fun _ => some (.array_of (.scalar .bool) 2))
        (.scalar .bool)
      let inferred := Footprints.infer frame f (.one 0 write [])
      let args := if spec.isSome then {inferred with nested := fun _ _ => spec} else inferred
      (args.cellsAt 0).isEmpty && Linear.check frame s f args

-- The slot is owned once. A store also needs the target's full share.
example : nestedCheck false false [.behind] := by decide +kernel
example : nestedCheck true false [.behind] := by decide +kernel
example : !nestedCheck false true [.behind] := by decide +kernel
example : !nestedCheck false false [] := by decide +kernel
example : !nestedCheck true false [.behind] (some (false,.scalar .bool)) := by decide +kernel
example : !nestedCheck false false [.behind] (some (false,.scalar .unit)) := by decide +kernel
example : nestedCheck false false (.behind :: field 1) none (some 1) := by decide +kernel
example : nestedCheck true false (.behind :: field 1) none (some 1) := by decide +kernel
example : !nestedCheck true true (.behind :: field 1) none (some 1) := by decide +kernel
example : !nestedCheck true false (.behind :: field 0) none (some 1) := by decide +kernel
example : !nestedCheck true false (.behind :: field 1)
    (some (false,.array_of (.scalar .bool) 2)) (some 1) := by decide +kernel
example : !nestedCheck false false (.behind :: field 0) none (some 1) := by decide +kernel
example : !nestedCheck false false (.behind :: field 2) none (some 2) := by decide +kernel
example : !nestedCheck false false (.behind :: field 1)
    (some (false,.array_of (.scalar .bool) 1)) (some 1) := by decide +kernel

-- The same instructions and trace are checked at every supported
-- substitution. The terminal proof cannot ignore an outgoing edge.
example : nestedCheck false false [.behind] (uniform := true) := by decide +kernel
example : nestedCheck true false [.behind] (uniform := true) := by decide +kernel
example : !nestedCheck true true [.behind] (uniform := true) := by decide +kernel
example : !nestedCheck false false [] (uniform := true) := by decide +kernel
example : !nestedCheck true false [.behind] (uniform := true) (edges := [0]) := by decide +kernel

open Rattle.Language in
private def holderChain (offset : Option Nat := some 0) (overwrite := false)
    (intermediate := true) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image => Id.run do
    let last := Body.seq (.assign 1 (.load (.deref (.copy 3) .bool)))
      (.seq (.return (.copy 1)) .skip)
    let second := Body.seq (.assign 5 (.load (.deref (.copy 2) .non_null)))
      (.seq (.assign 3 (.operand (.copy 5))) last)
    let body := Body.seq (.assign 4 (.load (.deref (.copy 0) .non_null)))
      (.seq (.assign 2 (.operand (.copy 4)))
        (if overwrite then .seq (.assign 2 (.operand (.copy 0))) second else second))
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.non_null],.bool,[.bool,.non_null,.non_null,.non_null,.non_null],body⟩
    let s : Source := {projected [] 1 with
      reference := fun i => if i == 0 then some false else none
      fields := fun i => if i == 0 then
        (if intermediate then [([.behind],false)] else []) ++ [([.behind,.behind],false)] else []
      accesses := fun _ _ =>
        let extra := if overwrite then [(0,⟨[],.copy⟩),(2,⟨[],.write⟩)] else []
        some ([(0,⟨[.behind],.copy⟩),(2,⟨[],.write⟩)] ++ extra ++
          [(2,⟨[.behind],.copy⟩),(3,⟨[],.write⟩),(3,⟨[.behind],.copy⟩),
           (1,⟨[],.write⟩),(1,⟨[],.move⟩)],[])}
    let F := Linked.frame image f [] (.scalar .bool)
    let some a := ParameterFields.infer F s f (fun _ => []) true | return false
    let links := a.children.flatMap fun ((r,_),target) =>
      offset.toList.map fun d => ((r,d),target)
    let checked := {a with children := links}
    return (ParameterFields.certifyLayout F s f .empty (fun _ => none) 1 {} checked).isSome

-- Following a pointer requires the exact next holder and byte offset.
example : holderChain (some 0) := by decide +kernel
example : !holderChain none := by decide +kernel
example : !holderChain (some 8) := by decide +kernel
example : !holderChain (some 0) true := by decide +kernel
example : !holderChain (some 0) false false := by decide +kernel

-- A pointer inside a shared holder can supply both an enum and a
-- field read. The two views may overlap, and both must be present.
open Rattle.Language in
private def sharedChoice (tag payload : Bool) (exclusive := false) (slot := true) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Choice",.type_definition optionDef⟩]}
    let parent := Place.deref (.copy 2) (.generic 1)
    let body := Body.seq (.assign 3 (.load (.deref (.copy 0) .non_null)))
      (.seq (.assign 2 (.operand (.copy 3)))
        (.seq (.assign 4 (.variant_at parent))
          (.seq (.assign 1 (.load (.field_of parent 1 0)))
            (.seq (.return (.copy 1)) .skip))))
    let f : Rattle.Language.Function :=
      ⟨⟨0,[.type_term .bool,.named_term 50 [0]]⟩,[.non_null],.bool,
        [.bool,.non_null,.non_null,.int .u32],body⟩
    let s : Source := {projected [] 1 with
      reference := fun i => if i == 0 then some false else none
      fields := fun i => if i == 0 && slot then [([.behind],exclusive)] else []
      accesses := fun _ _ =>
        some ([(0,⟨[.behind],.copy⟩),(2,⟨[],.write⟩),(2,⟨[.behind],.inspect⟩),
          (2,⟨[.behind,.right] ++ field 0,.copy⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)],[])}
    Linked.checkFrameAt image f [] fun F => Id.run do
      let some a := ParameterFields.infer F s f (fun _ => []) true | return false
      let some (_,_,child) := a.children.head? | return false
      let some cells := a.domains.lookup child | return false
      let wanted := cells.filter fun v => if v.ty = .scalar .bool then payload else tag
      let checked := {a with domains := (child,wanted) :: a.domains.filter (·.1 != child)}
      return (ParameterFields.certifyLayout F s f .empty (fun _ => none) 1 {} checked).isSome

example : sharedChoice true true := by decide +kernel
example : !sharedChoice false true := by decide +kernel
example : !sharedChoice true false := by decide +kernel
example : !sharedChoice true true true := by decide +kernel
example : !sharedChoice true true false false := by decide +kernel

open Rattle.Language in
private def restorePointer (input : Ty) (access : Borrow.Access) (dereference := false) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let rv := if dereference then Rvalue.load (.deref (.copy 2) .non_null)
      else Rvalue.operand (.copy 2)
    let body := Body.seq (.assign 2 (.operand (.copy 0)))
      (.seq (.assign 1 rv) (.seq (.return (.copy 1)) .skip))
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[input],.non_null,[.non_null,.raw_pointer],body⟩
    let s : Source := {projected [] 1 with
      accesses := fun _ _ =>
        some ([(0,⟨[],access⟩),(2,⟨[],.write⟩),
               (2,⟨if dereference then [.behind] else [],.copy⟩),
               (1,⟨[],.write⟩),(1,⟨[],.move⟩)],[])}
    let frame := Linked.frame image f [] (.scalar .non_null)
    Linear.check frame s f

-- A raw copy can recover the original value type. This evidence
-- cannot turn an arbitrary raw pointer into a reference or read a cell.
example : restorePointer .non_null .copy := by decide +kernel
example : restorePointer .non_null .move := by decide +kernel
example : !restorePointer .raw_pointer .copy := by decide +kernel
example : !restorePointer .non_null .copy true := by decide +kernel

open Rattle.Language in
private def nestedAddress (overwrite : Bool) (path : Path) (short := false) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let place := Place.deref (.copy 2) .bool
    let body := Body.seq (.assign 3 (.load (.deref (.copy 0) .non_null)))
      (.seq (.assign 2 (.operand (.copy 3))) (.seq (.assign 1 (.address_of place)) .skip))
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.non_null],.non_null,[.non_null,.raw_pointer,.non_null],body⟩
    let frame := Linked.frame image f [] (.scalar .non_null)
    let inferred := Footprints.infer frame f (.one 0 false [])
    let args := if short then {inferred with nested := fun _ _ => some (false,.scalar .unit)}
      else inferred
    let q := (Storage.Linear.start 1).put 3 (Storage.Linear.captureLink 0 0)
    let q := q.put 2 (q.links 3)
    let q := if overwrite then q.put 2 else q
    (Linear.directAddress frame args [] q place 2 path).isSome

example : nestedAddress false [.behind] := by decide +kernel
example : !nestedAddress true [.behind] := by decide +kernel
example : !nestedAddress false [] := by decide +kernel
example : !nestedAddress false [.behind] true := by decide +kernel

open Rattle.Language in
private def derivedField (offset : Nat) (path : Path) (tracked := true) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let array := Concrete.array_of (.scalar .bool) 2
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[],.unit,[.non_null,.raw_pointer],.skip⟩
    let frame := Linked.frame image f [some array] (.scalar .unit)
    let src := Place.deref (.copy 0) (.generic 0)
    let p := Place.field_of (.deref (.copy 1) (.generic 0)) 0 1
    let q := (Storage.Linear.start 0).hold 0 [] 1 ⟨0,offset,src⟩ src
    let q := if tracked then q else q.put 1
    (Linear.directAddress frame .empty [(0,0,array)] q p 0 path).isSome

example : derivedField 0 (field 1) := by decide +kernel
example : !derivedField 1 (field 1) := by decide +kernel
example : !derivedField 0 (field 0) := by decide +kernel
example : !derivedField 0 (field 1) false := by decide +kernel

open Rattle.Language in
private def relayAccess (name : Option Path) (owner : Local) (path : Path) (consume := true) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let body := Body.seq (.assign 4 (.load (.deref (.copy 0) .non_null)))
      (.seq (.assign 3 (.operand (.copy 4)))
        (.seq (.assign 2 (.operand (.copy 3)))
          (.seq (.assign 1 (.address_of (.deref (.copy 2) .bool)))
            (.seq (.return (.copy 1)) .skip))))
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.non_null],.non_null,[.non_null,.raw_pointer,.non_null,.non_null],body⟩
    let s : Source := {projected [] 1 with
      reference := fun i => if i == 0 then some false else none
      accesses := fun _ _ =>
        let read := if consume then [(0,⟨.behind :: field 0,.inspect⟩)] else []
        some (read ++ [(2,⟨[],.write⟩),(owner,⟨path,.share 2⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)],[])}
    let frame := Linked.frame image f [] (.scalar .non_null)
    let base := References.RegisterTypes.one 0 false []
    let args := Footprints.infer frame f
      {base with contents := fun i d => if i == 0 && d == 0 then name else none}
    Linear.check frame s f args

-- A copy carries one pending access, including the original owner and
-- the projected name of the pointee. Neither can be chosen at use time.
private def payloadPath : Path := .behind :: field 1
example : relayAccess (some payloadPath) 0 payloadPath := by decide +kernel
example : !relayAccess none 0 payloadPath := by decide +kernel
example : !relayAccess (some payloadPath) 2 payloadPath := by decide +kernel
example : !relayAccess (some payloadPath) 0 [.behind] := by decide +kernel
example : !relayAccess (some payloadPath) 0 payloadPath false := by decide +kernel

-- An owned input supplies a separate storage contract. Its pointer
-- copy still needs a read and a matching access to the named payload.
open Rattle.Language in
private def ownerAccess (path : Option Path) (read := true) (cell := true) (address := false) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let target := Place.deref (.copy 2) .bool
    let code := if address then
        Body.seq (.assign 1 (.address_of target)) (.seq (.return (.copy 1)) .skip)
      else
        .seq (.assign 3 (.load target)) (.seq (.assign 1 (.operand (.copy 3)))
          (.seq (.return (.copy 1)) .skip))
    let body := Body.seq (.assign 2 (.operand (.copy 0))) code
    let ty := if address then Ty.non_null else .bool
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.non_null],ty,[ty,.raw_pointer,.bool],body⟩
    let s : Source := {projected [] 1 with
      reference := fun _ => none
      ownedPath := fun i => if i == 0 then path else none
      accesses := fun _ _ =>
        let reads := if read then [(2,⟨[],.copy⟩)] else []
        let use := if address then Access.share 2 else .copy
        some ([(0,⟨field 0,.inspect⟩),(2,⟨[],.write⟩)] ++ reads ++
          [(0,⟨field 1,use⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)],[])}
    let frame := Linked.frame image f [] (.scalar ty)
    let base := {References.RegisterTypes.empty with
      contents := fun i d => if i == 0 && d == 0 then some (field 1) else none}
    let args := Footprints.infer frame f base
    let args := if cell then args else {args with fields := fun _ => []}
    holdersMatch frame s f args && Linear.check frame s f args

example : ownerAccess (some (field 1)) := by decide +kernel
example : ownerAccess (some (field 1)) (address := true) := by decide +kernel
example : !ownerAccess none := by decide +kernel
example : !ownerAccess (some (field 0)) := by decide +kernel
example : !ownerAccess (some (field 1)) (read := false) := by decide +kernel
example : !ownerAccess (some (field 1)) (cell := false) := by decide +kernel
example : !ownerAccess (some (field 1)) (cell := false) (address := true) := by decide +kernel

-- A raw copy from a returned pointer must keep both its base and
-- the provider's read share. A source name alone conveys neither.
open Rattle.Language in
private def ownerResult (rule : References.ResultRule) (path : Path) (replace := false) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let read := Body.seq (.assign 3 (.load (.deref (.copy 2) .bool)))
      (.seq (.assign 0 (.operand (.copy 3))) (.seq (.return (.copy 0)) .skip))
    let tail := if replace then Body.seq (.call 1 (.function 9 []) []) read else read
    let body := Body.seq (.call 1 (.function 9 []) []) (.seq (.assign 2 (.operand (.copy 1))) tail)
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[],.bool,[.bool,.non_null,.raw_pointer,.bool],body⟩
    let s : Source := {projected [] 0 with
      accesses := fun _ _ => some (
        [(1,⟨[],.write⟩),(1,⟨field 0,.inspect⟩),(2,⟨[],.write⟩)] ++
        (if replace then [(1,⟨[],.write⟩)] else []) ++
        [(2,⟨[],.copy⟩),(1,⟨path,.copy⟩),(0,⟨[],.write⟩),(0,⟨[],.move⟩)],[])}
    let frame := Linked.frame image f [] (.scalar .bool)
    let base := {References.RegisterTypes.empty with
      contents := fun i d => if i == 1 && d == 0 then some (field 1) else none
      returns := fun fn => if fn.id == 9 then rule else .value}
    let sig := fun id : Nat => if id == 9 then some ([],Concrete.scalar .non_null) else none
    Linear.check frame s f (withCalls base sig) (signatures base sig)

example : ownerResult (.readable (.scalar .bool)) (field 1) := by decide +kernel
example : !ownerResult .value (field 1) := by decide +kernel
example : !ownerResult (.storage (.scalar .bool) (field 1)) (field 1) := by decide +kernel
example : !ownerResult (.readable (.scalar .unit)) (field 1) := by decide +kernel
example : !ownerResult (.readable (.scalar .bool)) (field 0) := by decide +kernel
example : !ownerResult (.readable (.scalar .bool)) (field 1) true := by decide +kernel

-- Each arm binds the same register to a different published result.
-- A later assignment overwrites that register while its copy stays live.
open Rattle.Language Rust.Transfers in
private def joinedReads (left right : References.ResultRule) (swap := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let jump := fun n => Body.seq (toBlock 5 n) .skip
    let choose := Body.seq (.cond (.copy 0) (jump 1) (jump 2)) .skip
    let make := fun id => Body.seq (.call 2 (.function id []) []) (jump 3)
    let read := Body.seq (.assign 3 (.operand (.copy 2)))
      (.seq (.call 2 (.function 11 []) [])
      (.seq (.assign 4 (.load (.deref (.copy 3) .bool)))
      (.seq (.assign 1 (.operand (.copy 4))) (.seq (.return (.copy 1)) .skip))))
    let arms := Arms.arm [0] choose (.arm [1] (make 9) (.arm [2] (make 10) (.otherwise read)))
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.bool],.bool,[.bool,.non_null,.non_null,.bool,.int .u32],
        .seq (toBlock 5 0) (.seq (.loop (dispatch 5 arms)) .skip)⟩
    let s : Source := {projected [] 1 with
      reference := fun _ => none
      accesses := fun _ j => match j with
        | 0 => some ([(0,⟨[],.copy⟩)],if swap then [2,1] else [1,2])
        | 1 | 2 => some ([(2,⟨[],.write⟩)],[3])
        | 3 => some ([(2,⟨[],.copy⟩),(3,⟨[],.write⟩),(2,⟨[],.write⟩),
            (3,⟨[.behind],.copy⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)],[])
        | _ => none}
    let frame := Linked.frame image f [] (.scalar .bool)
    let base := {References.RegisterTypes.empty with
      returns := fun fn => if fn.id == 9 then left else if fn.id == 10 then right else .value}
    let sig := fun _ : Nat => some ([],Concrete.scalar .non_null)
    let args := withCalls base sig
    let hints := Control.originPlans args f (Control.linksFor frame args f)
    hints.any fun (links,trackOrigins) =>
      Control.check frame s f (signatures base sig) 4 {links,trackOrigins}

example : joinedReads (.readable (.scalar .bool)) (.readable (.scalar .bool)) := by decide +kernel
example : !joinedReads .value (.readable (.scalar .bool)) := by decide +kernel
example : !joinedReads (.readable (.scalar .bool)) .value true := by decide +kernel
example : !joinedReads (.readable (.scalar .unit)) (.readable (.scalar .bool)) := by decide +kernel
example : !joinedReads (.readable (.scalar .bool)) (.storage (.scalar .bool) [.behind]) := by decide +kernel

section
open Rust.Storage.Linear

-- A join may forget ownership. It must preserve the publisher and
-- component, and cannot turn a plain projection back into an owner.
example : Link.accepts (.projected 9 [(1,0)]) (some (.returned 9 1 [(1,0)])) := by decide +kernel
example : Link.accepts (.projected 9 [(1,0)])
    (some (.stored 9 [(1,0)] 1 (2,.behind :: field 1))) := by decide +kernel
example : ¬ Link.accepts (.projected 9 [(1,0)]) (some (.returned 9 1 [(1,1)])) := by decide +kernel
example : ¬ Link.accepts (.projected 9 [(1,0)]) (some (.returned 8 1 [(1,0)])) := by decide +kernel
example : ¬ Link.accepts (.returned 9 1 [(1,0)]) (some (.projected 9 [(1,0)])) := by decide +kernel
example : ¬ Link.accepts (.returned 9 1 [(1,0)]) (some (.returned 9 2 [(1,0)])) := by decide +kernel

-- A merge may forget provenance or the checked nonzero fact. It
-- cannot invent either fact or change the publication or its offset.
example : Link.accepts .nonzero (some (.interior 9 8 true)) := by decide +kernel
example : ¬ Link.accepts .nonzero (some (.interior 9 8)) := by decide +kernel
example : Link.accepts (.interior 9 8) (some (.interior 9 8 true)) := by decide +kernel
example : ¬ Link.accepts (.interior 9 8 true) (some (.interior 9 8)) := by decide +kernel
example : ¬ Link.accepts (.interior 9 8) (some (.interior 9 4 true)) := by decide +kernel
example : ¬ Link.accepts (.interior 9 8) (some (.interior 8 8 true)) := by decide +kernel

private def carriedResult :=
  let original := (start 0).put 1 (fun _ => some (.returned 9 1 [(1,0)]))
  original.put 2 (original.links 1)

-- Keep the exact result path, with no writable token or stale alias.
example : carriedResult.records 2 [([],.projected 9 [(1,0)])] := by decide +kernel
example : ¬ carriedResult.records 2 [([],.returned 9 1 [(1,0)])] := by decide +kernel
example : ¬ carriedResult.records 2 [([],.projected 9 [])] := by decide +kernel
example : (carriedResult.put 1).links 2 [] = some (.projected 9 [(1,0)]) := by decide +kernel
example : (carriedResult.put 2).links 2 [] = none := by decide +kernel

-- The displacement is relative to the original published pointer.
-- A home can save the same field from distinct calls on different paths.
open Rattle.Language in
private def interiorSpill (base : Link) (off : Nat) :=
  let prior := (start 0).put 1 (fun _ => some base)
  prior.point 2 ⟨1,off,.deref (.copy 1) .bool⟩

example : (interiorSpill (.returned 9 1) 1).records 2 [([],.interior 9 1)] := by decide +kernel
example : (interiorSpill (.interior 9 2) 1).records 2 [([],.interior 9 3)] := by decide +kernel
example : ¬ (interiorSpill (.projected 9 []) 1).records 2 [([],.interior 9 0)] := by decide +kernel
example : ¬ (interiorSpill (.projected 9 []) 1).records 2 [([],.interior 8 1)] := by decide +kernel
example : ¬ (interiorSpill (.projected 9 [(0,1)]) 1).records 2 [([],.interior 9 1)] := by decide +kernel
example : ¬ (interiorSpill (.returned 9 1) 1).records 2 [([],.projected 9 [])] := by decide +kernel

open Rattle.Language in
private def savedRead (off : Nat) (entry := 9) (elem : Concrete := .scalar .bool) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[],.unit,[.non_null],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let args := {References.RegisterTypes.empty with
      returns := fun fn => if fn.id == entry then .readable (.array_of elem 2) true else .value}
    let q := (start 1).record 0 [] (.interior 9 off)
    let p := Place.deref (.copy 0) .bool
    (Linear.cell frame args [] q p).isSome && (Linear.writer frame args [] q p).isNone

example : savedRead 0 := by decide +kernel
example : savedRead 1 := by decide +kernel
example : !savedRead 2 := by decide +kernel
example : !savedRead 1 8 := by decide +kernel
example : !savedRead 1 9 (.scalar (.int .u8)) := by decide +kernel

-- Two alternatives cannot supply one another's stack facts. The second
-- write to the same home replaces its previous publication.
open Rattle.Language in
private def savedAlternatives (first next : Nat) (offset := 1) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[],.unit,[.unit,.non_null,.non_null,.non_null],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let homes : Rust.Storage.Homes := [(3,3,.scalar .non_null)]
    let write := Statement.store (.deref (.copy 3) .non_null) (.copy 2)
    let known := fun id off => [((1,[]),Link.returned id 1),((2,[]),
      Link.address ⟨1,off,.deref (.copy 1) .bool⟩)]
    let save := fun links saved => (Control.advanceLinks frame .empty homes (start 0)
      (links,saved) (Control.originSteps write)).2
    let before := save (known first 0) []
    let after := save (known next offset) before
    let facts : Control.Facts :=
      { rows := [(0,[3])], hints := {}, tags := fun _ => [], homeTags := fun _ => [],
        choices := fun _ => [([],before)] }
    let out := (start 0).saveAs 3 (.saved (Control.forRegister after 3))
    decide (before = [((3,[]),.interior first 0)] ∧ after = [((3,[]),.interior next offset)]) &&
      Control.supplies homes (start 0) out facts 0

example : savedAlternatives 8 8 0 := by decide +kernel
example : !savedAlternatives 8 9 0 := by decide +kernel
example : !savedAlternatives 8 8 1 := by decide +kernel

private def recoveredCopy (off : Nat) (name : Nat) (path : Path) :=
  let contents := fun (i d : Nat) =>
    if i == 1 && d == 8 then some (field 1 ++ field 1)
    else if i == 2 && d == 0 then some (.behind :: field 1) else none
  let base := {References.RegisterTypes.empty with contents}
  let stack := (start 0).point 2 ⟨1,8,.deref (.copy 1) .unit⟩
  stack.put 4 (stack.fromSlot base 1 off name path (fun _ => some (.projected 7 [(1,0)])))

-- A saved publication is named only at its declared location. The
-- enclosing home and any derived register are both invalidation points.
example : (recoveredCopy 8 1 (field 1)).links 4 [] =
    some (.stored 7 [(1,0)] 1 (1,field 1 ++ field 1)) := by decide +kernel
example : (recoveredCopy 8 2 [.behind]).links 4 [] =
    some (.stored 7 [(1,0)] 1 (2,.behind :: field 1)) := by decide +kernel
example : (recoveredCopy 0 2 [.behind]).links 4 [] = some (.projected 7 [(1,0)]) := by decide +kernel
example : (recoveredCopy 8 1 (field 0)).links 4 [] = some (.projected 7 [(1,0)]) := by decide +kernel
example : ((recoveredCopy 8 2 [.behind]).forgetHome 1).links 4 [] = none := by decide +kernel
example : ((recoveredCopy 8 2 [.behind]).put 2).links 4 [] = none := by decide +kernel
end

open Rattle.Language in
private def publishedRead (rule : References.ResultRule) (entry : Nat) (path : Path)
    (member : Option Nat := none) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let source := match member with
      | none => Place.deref (.copy 2) .bool
      | some j => Place.field_of (.deref (.copy 2) (.generic 0)) 0 j
    let body := Body.seq (.call 1 (.function 9 []) [])
      (.seq (.assign 2 (.operand (.copy 1)))
      (.seq (.assign 3 (.load source))
      (.seq (.assign 0 (.operand (.copy 3))) (.seq (.return (.copy 0)) .skip))))
    let f : Rattle.Language.Function :=
      ⟨⟨member.isSome.toNat,[]⟩,[],.bool,[.bool,.non_null,.non_null,.bool],body⟩
    let s : Source := {projected [] 0 with
      accesses := fun _ _ => some (
        [(2,⟨[],.write⟩),(2,⟨path,.copy⟩),(0,⟨[],.write⟩),(0,⟨[],.move⟩)],[])}
    let frame := Linked.frame image f (member.toList.map fun _ => some (.array_of (.scalar .bool) 2))
      (.scalar .bool)
    let base := {References.RegisterTypes.empty with
      returns := fun fn => if fn.id == entry then rule else .value}
    let sig := fun id : Nat => if id == 9 then some ([],Concrete.scalar .non_null) else none
    Linear.check frame s f (withCalls base sig) (signatures base sig)

-- The callee, declared cell and source dereference must all match.
example : publishedRead (.readable (.scalar .bool)) 9 [.behind] := by decide +kernel
example : !publishedRead .value 9 [.behind] := by decide +kernel
example : !publishedRead (.readable (.scalar .unit)) 9 [.behind] := by decide +kernel
example : !publishedRead (.readable (.scalar .bool)) 8 [.behind] := by decide +kernel
example : !publishedRead (.readable (.scalar .bool)) 9 [] := by decide +kernel
example : publishedRead (.readable (.array_of (.scalar .bool) 2)) 9
    (.behind :: field 1) (some 1) := by decide +kernel
example : !publishedRead (.readable (.array_of (.scalar .bool) 1)) 9
    (.behind :: field 1) (some 1) := by decide +kernel
example : !publishedRead .value 9 (.behind :: field 1) (some 1) := by decide +kernel

example : !publishedRead (.storage (.scalar .bool) [.behind]) 9 [.behind] := by decide +kernel

open Rattle.Language in
private def useReturnedField (rule : References.ResultRule) (write := false) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let ptr := Place.deref (.copy 2) .bool
    let load := Body.seq (.assign 3 (.load ptr))
      (.seq (.assign 0 (.operand (.copy 3))) (.seq (.return (.copy 0)) .skip))
    let body := Body.seq (.call 1 (.function 9 []) [])
      (.seq (.assign 2 (.extract (.copy 1) 0 1))
        (if write then .seq (.store ptr (.constant .bool 1)) load else load))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[],.bool,[.bool,.generic 0,.non_null,.bool],body⟩
    let s : Source := {projected [] 0 with
      accesses := fun _ _ => some (
        [(2,⟨[],.write⟩)] ++ (if write then [(2,⟨[.behind],.write⟩)] else []) ++
        [(2,⟨[.behind],.copy⟩),(0,⟨[],.write⟩),(0,⟨[],.move⟩)],[])}
    let pair := Concrete.array_of (.scalar .non_null) 2
    let frame := Linked.frame image f [some pair] (.scalar .bool)
    let base := {References.RegisterTypes.empty with returns := fun _ => rule}
    let sig := fun id : Nat => if id == 9 then some ([],pair) else none
    Linear.check frame s f (withCalls base sig) (signatures base sig)

example : useReturnedField (.views [([(0,1)],.scalar .bool,false)]) := by decide +kernel
example : !useReturnedField (.views [([(0,0)],.scalar .bool,false)]) := by decide +kernel
example : !useReturnedField (.views [([(1,1)],.scalar .bool,false)]) := by decide +kernel
example : !useReturnedField (.views [([(0,1)],.scalar .unit,false)]) := by decide +kernel
example : !useReturnedField .value := by decide +kernel

-- A full share on a sibling or on a different arm cannot authorize this write.
example : useReturnedField (.views [([(0,1)],.scalar .bool,true)]) true := by decide +kernel
example : !useReturnedField (.views [([(0,1)],.scalar .bool,false)]) true := by decide +kernel
example : !useReturnedField (.views
    [([(0,0)],.scalar .bool,true), ([(0,1)],.scalar .bool,false)]) true := by decide +kernel
example : !useReturnedField (.views [([(1,1)],.scalar .bool,true)]) true := by decide +kernel

-- Replacing a published value requires a full share. The store
-- restores the cell invariant, so the next load can read it again.
open Rattle.Language in
private def updatePublished (rule : References.ResultRule) (path : Path) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let ptr := Place.deref (.copy 2) .bool
    let body := Body.seq (.call 1 (.function 9 []) [])
      (.seq (.assign 2 (.operand (.copy 1)))
      (.seq (.store ptr (.constant .bool 1))
      (.seq (.assign 0 (.load ptr)) (.seq (.return (.copy 0)) .skip))))
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[],.bool,[.bool,.raw_pointer,.raw_pointer],body⟩
    let s : Source := {projected [] 0 with
      accesses := fun _ _ => some ([(2,⟨[],.write⟩),(2,⟨path,.write⟩),
        (2,⟨[.behind],.copy⟩),(0,⟨[],.write⟩),(0,⟨[],.move⟩)],[])}
    let frame := Linked.frame image f [] (.scalar .bool)
    let base := {References.RegisterTypes.empty with returns := fun _ => rule}
    let sig := fun id : Nat => if id == 9 then some ([],Concrete.scalar .raw_pointer) else none
    Linear.check frame s f (withCalls base sig) (signatures base sig)

example : updatePublished (.readable (.scalar .bool) true) [.behind] := by decide +kernel
example : !updatePublished (.readable (.scalar .bool)) [.behind] := by decide +kernel
example : !updatePublished (.readable (.scalar .unit) true) [.behind] := by decide +kernel
example : !updatePublished (.readable (.scalar .bool) true) [] := by decide +kernel
example : !updatePublished .value [.behind] := by decide +kernel

-- All uses of an erased entry must agree on the source type slot and
-- the concrete cell. An outcome wrapper needs its own success contract.
open Rattle.Language in
private def resultImport (cell : Option (Nat × Ty)) (reporting := false) :
    Rust.Translation.Import.Declaration :=
  {slot := 2, name := "", definition := 3, entry := 7, reporting, assembly := none,
   parameters := [.non_null], result := .non_null, exclusiveResult := cell}

example : Scan.exclusiveResults [resultImport (some (1,.bool)), resultImport (some (1,.bool))] =
    [(7,1,.bool)] := by decide +kernel
example : Scan.exclusiveResults [resultImport (some (1,.bool)), resultImport (some (2,.bool))] =
    [] := by decide +kernel
example : Scan.exclusiveResults [resultImport (some (1,.bool)), resultImport (some (1,.unit))] =
    [] := by decide +kernel
example : Scan.exclusiveResults [resultImport (some (1,.bool)), resultImport none] =
    [] := by decide +kernel
example : Scan.exclusiveResults [resultImport (some (1,.bool)) true] = [] := by decide +kernel

-- A thin owner allows both requests. Report the full share alone
-- when selected and fall back to the read share on disagreement.
private def ownerImport (candidate := true) :=
  {resultImport (if candidate then some (1,.bool) else none) with pointee := some (1,.bool)}

example : (Scan.resultPermissions [ownerImport] false false).map (·.pointee) =
    [some (1,.bool)] := by decide +kernel
example : Scan.exclusiveResults (Scan.resultPermissions [ownerImport] false false) =
    [] := by decide +kernel
example : (Scan.resultPermissions [ownerImport] false true).map (·.pointee) =
    [some (1,.bool)] := by decide +kernel
example : Scan.exclusiveResults (Scan.resultPermissions [ownerImport] false true) =
    [] := by decide +kernel
example : (Scan.resultPermissions [ownerImport] false true true).map (·.pointee) =
    [none] := by decide +kernel
example : Scan.exclusiveResults (Scan.resultPermissions [ownerImport] false true true) =
    [(7,1,.bool)] := by decide +kernel
example : (Scan.resultPermissions [ownerImport, ownerImport false] false true true).map (·.pointee) =
    [some (1,.bool),some (1,.bool)] := by decide +kernel

private def fieldImport (cap : Bool) (slot := 1) (reporting := false) :=
  {resultImport none reporting with views := [([(1,0)],slot,.bool,cap)]}

example : (Scan.agreedViews [fieldImport true, fieldImport true]).length = 1 := by decide +kernel
example : Scan.agreedViews [fieldImport true, fieldImport false] = [] := by decide +kernel
example : Scan.agreedViews [fieldImport false, fieldImport true] = [] := by decide +kernel
example : Scan.agreedViews [fieldImport true, fieldImport true 2] = [] := by decide +kernel
example : Scan.agreedViews [fieldImport true, fieldImport true 1 true] = [] := by decide +kernel
example : Scan.agreedViews [fieldImport true, resultImport none] = [] := by decide +kernel

open Rattle.Language in
private def initializeResult (rule : References.ResultRule) (owner : Nat) (path : Path)
    (replace := false) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let store := Body.seq (.assign 3 (.address_of (.deref (.copy 2) .unit)))
      (.seq (.store (.deref (.copy 3) .bool) (.constant .bool 1))
      (.seq (.return (.constant .unit 0)) .skip))
    let call := Statement.call 1 (.function 9 []) []
    let body := Body.seq call (.seq (.assign 2 (.operand (.copy 1)))
      (if replace then .seq call store else store))
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[],.unit,[.unit,.non_null,.raw_pointer,.raw_pointer],body⟩
    let s : Source := {projected [] 0 with
      accesses := fun _ _ => some ([(1,⟨[],.write⟩),(1,⟨[],.inspect⟩),(2,⟨[],.write⟩)] ++
        (if replace then [(1,⟨[],.write⟩)] else []) ++ [(2,⟨[],.copy⟩),(owner,⟨path,.write⟩)],[])}
    let frame := Linked.frame image f [] (.scalar .unit)
    let base := {References.RegisterTypes.empty with returns := fun _ => rule}
    let sig := fun id : Nat => if id == 9 then some ([],Concrete.scalar .non_null) else none
    Linear.check frame s f (withCalls base sig) (signatures base sig)

-- Initialization requires the declared writable cell and the source
-- path under the original owner, even through a raw pointer temporary.
example : initializeResult (.storage (.scalar .bool) [.left]) 1 [.left] := by decide +kernel
example : !initializeResult (.storage (.scalar .bool) [.left]) 1 [.left] true := by decide +kernel
example : !initializeResult .value 1 [.left] := by decide +kernel
example : !initializeResult (.readable (.scalar .bool)) 1 [.left] := by decide +kernel
example : !initializeResult (.storage (.scalar .unit) [.left]) 1 [.left] := by decide +kernel
example : !initializeResult (.storage (.scalar .bool) [.left]) 1 [] := by decide +kernel
example : !initializeResult (.storage (.scalar .bool) [.left]) 2 [.left] := by decide +kernel
example : !initializeResult (.storage (.scalar .bool) [.left] [(1,0)]) 1 [.left] := by decide +kernel

open Rattle.Language Rust.Transfers in
private def reportedStorage (trail : Rust.Storage.Linear.Trail) (onUnwind : Bool) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Outcome",.type_definition optionDef⟩]}
    let jump := fun n => Body.seq (toBlock 2 n) .skip
    let ret := Body.seq (.return (.constant .unit 0)) .skip
    let store := Body.seq (.store (.deref (.copy 1) .bool) (.constant .bool 1)) ret
    let report := callReport 3 4 1 (.function 6 []) [] (jump 1) (jump 2)
    let arms : Arms := .arm [0] report (.arm [1] store (.otherwise (if onUnwind then store else ret)))
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[],.unit,[.unit,.non_null,.int .u32,.generic 0,.int .u32],
        .seq (toBlock 2 0) (.seq (.loop (dispatch 2 arms)) .skip)⟩
    let write : Linear.Trace := [(1,⟨[.left],.write⟩)]
    let s : Source := {projected [] 0 with
      accesses := fun _ j => match j with
        | 0 => some ([],[3,4])
        | 1 => some (write,[])
        | 2 => some (if onUnwind then write else [],[])
        | 3 => some ([(1,⟨[],.write⟩)],[1])
        | 4 => some ([],[2])
        | _ => none}
    let status := Concrete.instance_of 50 (to_args [.scalar .non_null])
    let frame := Linked.frame image f [some status] (.scalar .unit)
    let base := {References.RegisterTypes.empty with
      returns := fun _ => .storage (.scalar .bool) [.left] trail}
    let sig := fun _ : Nat => some ([],status)
    Control.check frame s f (signatures base sig) 3
      {links := Control.linksFor frame (withCalls base sig) f}

example : reportedStorage [(1,0)] false := by decide +kernel
example : !reportedStorage [(0,0)] false := by decide +kernel
example : !reportedStorage [] false := by decide +kernel
example : !reportedStorage [(1,0)] true := by decide +kernel

-- An old pointer copy cannot initialize the result of a later call
-- to the same entry in the same register.
open Rust.Storage.Linear in
example :
    let ret := Rattle.Language.Statement.call 1 (.function 9 []) []
    let a := (start 0).put 1 ((start 0).resultLinks ret)
    let b := a.put 2 (a.links 1)
    let c := b.put 1 (b.resultLinks ret)
    b.links 2 [] = some (.returned 9 1) ∧ c.links 2 [] = some (.projected 9 []) ∧
      c.links 1 [] = some (.returned 9 1) := by decide +kernel

open Rattle.Language in
private def abortCheck (allowed : Option AbortKind) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let stop := fun k => Body.seq (.abort k) .skip
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[],.unit,[],stop .user_abort⟩
    let s : Source := { projected [] 0 with
      reference := fun _ => none
      accesses := fun _ _ => some ([],[]) }
    let frame := Linked.frame image f [] (.scalar .unit)
    let args := match allowed with
      | none => References.RegisterTypes.empty
      | some k => Footprints.infer frame {f with body := stop k} .empty
    Linear.check frame s f args

-- An abort must appear explicitly in the effect interface, with the right kind.
example : abortCheck (some .user_abort) := by decide +kernel
example : !abortCheck (some .heap_overflow) := by decide +kernel
example : !abortCheck none := by decide +kernel

open Rattle.Language in
private def exposureCheck (allowed : Bool) (arg : Rattle.Language.Ty) (op : Rattle.Language.Intrinsic := .expose_provenance)
    (result : Rattle.Language.Ty := .usize) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let code := Body.seq (.assign 1 (.intrinsic op [.copy 0])) (.seq (.return (.copy 1)) .skip)
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[arg],.usize,[result],code⟩
    let s : Source := { projected [] 0 with
      reference := fun _ => none
      accesses := fun _ _ => some ([(0,⟨[],.copy⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)],[]) }
    let frame := Linked.frame image f [] (.scalar (.int .u64))
    let args := if allowed then Footprints.infer frame f .empty else References.RegisterTypes.empty
    Linear.check frame s f args

-- Exposing a pointer requires the primitive contract even when the
-- address is well typed. Reading its bits directly remains pure.
example : exposureCheck true .raw_pointer := by decide +kernel
example : exposureCheck true .non_null := by decide +kernel
example : !exposureCheck false .raw_pointer := by decide +kernel
example : exposureCheck false .raw_pointer .addr := by decide +kernel
example : !exposureCheck true .usize := by decide +kernel
example : !exposureCheck true .raw_pointer .expose_provenance .bool := by decide +kernel
example : !exposureCheck true .usize .with_exposed_provenance := by decide +kernel

open Rattle.Language in
private def constantCheck (ty : Concrete) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.usize,[],.skip⟩
    let frame := Linked.frame image f [some ty] (.scalar (.int .u64))
    (Arithmetic.check frame (.const_value 0)).isSome

example : constantCheck (.a_const 42) := by decide +kernel
example : !constantCheck (.a_const (2^64)) := by decide +kernel
example : !constantCheck (.scalar .bool) := by decide +kernel

open Rattle.Language in
private def inspectBits (op : BinaryOp) (path : Path) (ty : Rattle.Language.Ty := .raw_pointer)
    (dst : Rattle.Language.Ty := ty) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let mask := Body.seq (.assign 3 (.binary op .usize (.copy 2) (.constant .usize 7)))
      (.seq (.return (.copy 3)) .skip)
    let read := Body.seq (.assign 2 (.intrinsic .addr [.copy 1])) mask
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[ty],.usize,[dst,.usize,.usize],.seq (.assign 1 (.operand (.copy 0))) read⟩
    let s : Source := { projected [] 0 with
      reference := fun _ => none
      accesses := fun _ _ => some ([(0,⟨path,.inspect⟩),(1,⟨[],.write⟩),
        (1,⟨[],.copy⟩),(2,⟨[],.write⟩),(2,⟨[],.copy⟩),(3,⟨[],.write⟩),(3,⟨[],.move⟩)],[]) }
    Linear.check (Linked.frame image f [] (.scalar (.int .u64))) s f

example : inspectBits .bit_and (field 0) := by decide +kernel
example : inspectBits .bit_or [] := by decide +kernel
example : inspectBits .bit_xor (field 0) := by decide +kernel
example : inspectBits .bit_nand (field 0) := by decide +kernel
example : !inspectBits .bit_and (field 1) := by decide +kernel
example : !inspectBits .bit_and (field 0) .non_null := by decide +kernel
example : inspectBits .bit_and (field 0) .non_null .raw_pointer := by decide +kernel
example : !inspectBits .bit_and (field 1) .non_null .raw_pointer := by decide +kernel
example : !inspectBits .bit_and (field 0) .raw_pointer .non_null := by decide +kernel

open Rattle.Language in
private def reborrowPair (srcMeta dstMeta : Rattle.Language.Ty) (path : Path)
    (owner := 0) (read := true) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let src : TypeDefinition := ⟨⟨0,[]⟩,[[.non_null,srcMeta]],default_repr,false⟩
    let dst : TypeDefinition := ⟨⟨0,[]⟩,[[.raw_pointer,dstMeta]],default_repr,false⟩
    let image := {image with declarations :=
      [⟨50,"Reference",.type_definition src⟩,⟨51,"Pointer",.type_definition dst⟩]}
    let base := Concrete.instance_of 50 (to_args [])
    let ptr := Concrete.instance_of 51 (to_args [])
    let finish := Body.seq (.assign 4 (.construct (.generic 0) 0 [.copy 2,.copy 3]))
      (.seq (.return (.copy 4)) .skip)
    let fields := Body.seq (.assign 3 (.extract (.copy 1) 0 1))
      (.seq (.assign 2 (.extract (.copy 1) 0 0)) finish)
    let f : Rattle.Language.Function :=
      ⟨⟨2,[]⟩,[.generic 0],.generic 0,[.generic 1,.non_null,dstMeta,.generic 0],
        .seq (.assign 1 (.intrinsic (.transmute (.generic 0) (.generic 1)) [.copy 0])) fields⟩
    let raw : Linear.Trace := if read then [(1,⟨[],.copy⟩)] else []
    let s : Source := {projected [] 1 with
      reference := fun _ => none
      accesses := fun _ _ => some ([(0,⟨field 0,.inspect⟩),(1,⟨[],.write⟩)] ++ raw ++
        [(owner,⟨path,.share 5⟩),(4,⟨[],.write⟩),(4,⟨[],.move⟩)],[])}
    Linear.check (Linked.frame image f [some base,some ptr] base) s f

example : reborrowPair .usize .usize (field 1) := by decide +kernel
example : reborrowPair .non_null .non_null (field 1) 0 false := by decide +kernel
example : !reborrowPair .usize .usize (field 0) := by decide +kernel
example : !reborrowPair .usize .usize (field 1) 1 := by decide +kernel
example : !reborrowPair .usize .non_null (field 1) := by decide +kernel

open Rattle.Language in
private def scalarOp (t u : Rattle.Language.Ty) (op : Option BinaryOp) (compare := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let rv := match op with
      | some b => Rvalue.binary b t (.copy 0) (.copy 1)
      | none => Rvalue.unary .not t (.copy 0)
    let dest := if compare then Ty.bool else t
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[t,u],dest,[dest],.seq (.assign 2 rv) (.seq (.return (.copy 2)) .skip)⟩
    let rhs : Linear.Trace := if op.isSome then [(1,⟨[],.copy⟩)] else []
    let s : Source := { projected [] 2 with
      reference := fun _ => none
      accesses := fun _ _ =>
        some ((0,⟨[],.copy⟩) :: rhs ++ [(2,⟨[],.write⟩),(2,⟨[],.move⟩)],[]) }
    let result := if dest == .bool then Concrete.scalar .bool else .scalar (.int .i8)
    Linear.check (Linked.frame image f [] result) s f

-- Shift counts have their own integer type. Strict shifts still need a bound.
example : scalarOp (.int .i8) (.int .u32) (some (.shr .wrapping)) := by decide +kernel
example : scalarOp (.int .i8) (.int .i16) (some (.shl .wrapping)) := by decide +kernel
example : !scalarOp (.int .i8) (.int .u32) (some (.shr .strict)) := by decide +kernel
example : !scalarOp (.int .i8) .bool (some (.shl .wrapping)) := by decide +kernel
example : scalarOp .bool .bool (some .bit_and) := by decide +kernel
example : !scalarOp .bool (.int .i8) (some .eq) := by decide +kernel
example : !scalarOp .bool .bool (some (.add .wrapping)) := by decide +kernel
example : scalarOp .bool .unit none := by decide +kernel
example : scalarOp (.int .i8) .unit none := by decide +kernel

example : scalarOp .raw_pointer .raw_pointer (some .eq) true := by decide +kernel
example : scalarOp .non_null .non_null (some .lt) true := by decide +kernel
example : !scalarOp .raw_pointer .usize (some .eq) true := by decide +kernel
example : scalarOp (.float .binary32) (.float .binary32) (some .ne) true := by decide +kernel
example : scalarOp (.float .binary64) (.float .binary64) (some .ge) true := by decide +kernel
example : !scalarOp (.float .binary64) (.float .binary32) (some .eq) true := by decide +kernel

open Rattle.Language Rust.Transfers in
private def guardedDivision (op test : BinaryOp) (cut : Nat) (onTrue : Bool)
    (divisor : Nat := 0) (reset := false) (abortAllowed := true) (flip := false) (replacement := 0) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let stop := Body.seq (.abort .user_abort) .skip
    let jump := Body.seq (toBlock 4 1) .skip
    let a := Operand.copy 0
    let b := Operand.constant .usize cut
    let testRow := Body.seq (.assign 2 (.binary test .usize (if flip then b else a) (if flip then a else b)))
      (.seq (.cond (.copy 2) (if onTrue then jump else stop) (if onTrue then stop else jump)) .skip)
    let use := Body.seq (.assign 3 (.binary op .usize (.copy 1) (.copy divisor)))
      (.seq (.return (.copy 3)) .skip)
    let code := if reset then Body.seq (.assign 0 (.operand (.constant .usize replacement))) use else use
    let arms := Arms.arm [0] testRow (.otherwise code)
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.usize,.usize],.usize,[.bool,.usize,.int .u32],
        .seq (toBlock 4 0) (.seq (.loop (dispatch 4 arms)) .skip)⟩
    let s : Source := {projected [] 3 with
      reference := fun _ => none
      accesses := fun _ j => match j with
        | 0 => some ([(0,⟨[],.copy⟩),(2,⟨[],.write⟩),(2,⟨[],.move⟩)],[1])
        | 1 => some ((if reset then [(0,⟨[],.write⟩)] else []) ++
            [(1,⟨[],.copy⟩),(divisor,⟨[],.copy⟩),(3,⟨[],.write⟩),(3,⟨[],.move⟩)],[])
        | _ => none}
    let inputs := {References.RegisterTypes.empty with
      effects := fun op => abortAllowed && (op matches .abort .user_abort)}
    Linked.checkFrame image f fun frame =>
      Control.check frame s f (DirectCalls.none inputs) 2

-- Either branch can establish the bound. Changing the operand, taking
-- a weaker guard, or overwriting the divisor invalidates it.
example : guardedDivision (.div .strict) .eq 0 false := by decide +kernel
example : guardedDivision (.rem .strict) .ge 1 true := by decide +kernel
example : guardedDivision (.div .strict) .lt 2 false := by decide +kernel
example : guardedDivision (.div .strict) .lt 0 true (flip := true) := by decide +kernel
example : guardedDivision (.div .strict) .ge 4 false (flip := true) := by decide +kernel
example : !guardedDivision (.div .strict) .ge 4 true (flip := true) := by decide +kernel
example : guardedDivision (.div .strict) .eq 0 false (reset := true) (replacement := 1) := by decide +kernel
example : !guardedDivision (.div .strict) .eq 0 true := by decide +kernel
example : !guardedDivision (.rem .strict) .ge 0 true := by decide +kernel
example : !guardedDivision (.div .strict) .eq 0 false 1 := by decide +kernel
example : !guardedDivision (.div .strict) .eq 0 false 0 true := by decide +kernel
example : !guardedDivision (.div .strict) .eq 0 false 0 false false := by decide +kernel

-- Starting from 1 ≤ length, the false edge of length ≥ 2 singles out 1.
-- Without the earlier guard a length of zero is also possible.
example : Ranges.fromGuard .ge 2 1 false = .exact 1 := by decide +kernel
example : Ranges.fromGuard .ge 2 0 false = .atLeast 0 := by decide +kernel
example : Ranges.fromGuard .eq 1 1 false = .atLeast 2 := by decide +kernel
example : Ranges.fromGuard .eq 1 0 false = .atLeast 0 := by decide +kernel

open Rattle.Language in
private def divideBy (op : BinaryOp) (n : Nat) (ty : Ty := .int .i8) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let body := Body.seq (.assign 1 (.binary op (.int .i8) (.copy 0) (.constant ty n)))
      (.seq (.return (.copy 1)) .skip)
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[.int .i8],.int .i8,[.int .i8],body⟩
    let s : Source := { projected [] 1 with
      reference := fun _ => none
      accesses := fun _ _ => some ([(0,⟨[],.copy⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)],[]) }
    Linear.check (Linked.frame image f [] (.scalar (.int .i8))) s f

-- The dividend is arbitrary. All bit patterns include the signed
-- minimum, so -1 cannot be accepted as a universally safe divisor.
example : divideBy (.div .strict) 1 := by decide +kernel
example : divideBy (.rem .strict) 2 := by decide +kernel
example : divideBy (.div .strict) 254 := by decide +kernel
example : divideBy (.rem .strict) 128 := by decide +kernel
example : !divideBy (.div .strict) 0 := by decide +kernel
example : !divideBy (.rem .strict) 255 := by decide +kernel
example : !divideBy (.div .strict) 2 (.int .u8) := by decide +kernel

-- The sign bit and the all-ones bit pattern encode the minimum
-- and minus one. The second guard excludes their simultaneous use.
open Rattle.Language Rust.Transfers in
private def checkedSigned (op : BinaryOp) (zeroTest := 0) (neg := 255) (minimum := 128)
    (invert := false) (reset : Option Nat := none) (wrongEdge := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let stop := Body.seq (.abort .user_abort) .skip
    let jump := fun j => Body.seq (toBlock 7 j) .skip
    let ty := Ty.int .i8
    let cmp := fun x i value =>
      Statement.assign x (.binary (if invert then .ne else .eq) ty (.copy i) (.constant ty value))
    let first := Body.seq (cmp 3 0 zeroTest)
      (.seq (.cond (.copy 3) (if invert then jump 1 else stop) (if invert then stop else jump 1)) .skip)
    let mix := if invert then BinaryOp.bit_or else .bit_and
    let normal := invert != wrongEdge
    let second := Body.seq (cmp 4 0 neg) (.seq (cmp 5 1 minimum)
      (.seq (.assign 6 (.binary mix .bool (.copy 4) (.copy 5)))
        (.seq (.cond (.copy 6) (if normal then jump 2 else stop) (if normal then stop else jump 2)) .skip)))
    let use := Body.seq (.assign 2 (.binary op ty (.copy 1) (.copy 0)))
      (.seq (.return (.copy 2)) .skip)
    let last := match reset with
      | none => use
      | some i => .seq (.assign i (.operand (.constant ty (if i == 0 then 0 else 128)))) use
    let arms := Arms.arm [0] first (.arm [1] second (.otherwise last))
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[ty,ty],ty,[ty,.bool,.bool,.bool,.bool,.int .u32],
        .seq (toBlock 7 0) (.seq (.loop (dispatch 7 arms)) .skip)⟩
    let s : Source := {projected [] 2 with
      reference := fun _ => none
      accesses := fun _ j => match j with
        | 0 => some ([(0,⟨[],.copy⟩),(3,⟨[],.write⟩),(3,⟨[],.move⟩)],[1])
        | 1 => some ([(0,⟨[],.copy⟩),(4,⟨[],.write⟩),(1,⟨[],.copy⟩),(5,⟨[],.write⟩),
            (4,⟨[],.move⟩),(5,⟨[],.move⟩),(6,⟨[],.write⟩),(6,⟨[],.move⟩)],[2])
        | 2 => some ((reset.toList.map fun i => (i,⟨[],.write⟩)) ++
            [(1,⟨[],.copy⟩),(0,⟨[],.move⟩),(2,⟨[],.write⟩),(2,⟨[],.move⟩)],[])
        | _ => none}
    let inputs := {References.RegisterTypes.empty with
      effects := fun op => op matches .abort .user_abort}
    Linked.checkFrame image f fun frame =>
      Control.check frame s f (DirectCalls.none inputs) 3

example : checkedSigned (.div .strict) := by decide +kernel
example : checkedSigned (.rem .strict) := by decide +kernel
example : checkedSigned (.div .strict) (invert := true) := by decide +kernel
example : !checkedSigned (.rem .strict) (wrongEdge := true) := by decide +kernel
example : !checkedSigned (.div .strict) (zeroTest := 1) := by decide +kernel
example : !checkedSigned (.rem .strict) (neg := 254) := by decide +kernel
example : !checkedSigned (.div .strict) (minimum := 127) := by decide +kernel
example : !checkedSigned (.rem .strict) (reset := some 0) := by decide +kernel
example : !checkedSigned (.div .strict) (reset := some 1) := by decide +kernel

-- Saturating conversion is total for integers and IEEE values, including
-- NaNs. The Rattle operation has neither a Boolean input nor a float target.
open Rattle.Language in
private def saturates (src dst : Ty) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[src],dst,[dst],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    (expression frame (.saturating_cast src dst (.copy 0))).isSome

example : saturates (.float .binary64) .isize := by decide +kernel
example : saturates (.float .binary32) (.int .u128) := by decide +kernel
example : saturates (.int .i128) (.int .u8) := by decide +kernel
example : !saturates .bool (.int .u8) := by decide +kernel
example : !saturates (.int .i8) (.float .binary32) := by decide +kernel

open Rattle.Language in
private def repeatedArray (count fuel : Nat) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let ty := Concrete.array_of (.scalar (.int .u8)) count
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.generic 0,[.generic 0],.skip⟩
    let frame := Linked.frame image f [some ty] ty
    checkSpill (Linked.declarations image) fuel ty &&
      (expression frame (.intrinsic (.repeat (.generic 0)) [.constant (.int .u8) 0])).isSome

-- Every nonempty array needs the element round trip. The size bound
-- applies before an array is accepted, even for a single repeated byte.
example : repeatedArray 125001 2 := by decide +kernel
example : !repeatedArray 125001 1 := by decide +kernel
example : repeatedArray 0 1 := by decide +kernel
example : !repeatedArray (2^64) 2 := by decide +kernel

open Rattle.Language in
private def byteStorage (t : Concrete) (count : Nat) (fuel := 2) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let D := Linked.declarations image
    let a := Concrete.array_of (.maybe_uninit_of t) count
    checkSpill D fuel a && Products.bounded D fuel a

-- The inner layout fixes byte count and alignment only. A spill
-- preserves even the bytes of an uninitialized pointer or zero-sized value.
example : byteStorage (.scalar .non_null) 5 := by decide +kernel
example : byteStorage (.scalar .unit) 1 := by decide +kernel
example : !byteStorage (.scalar (.generic 0)) 1 := by decide +kernel
example : !byteStorage (.scalar .bool) 5 1 := by decide +kernel
example : !byteStorage (.scalar .raw_pointer) (2^64) := by decide +kernel

open Rattle.Language in
private def checkedWord (op : BinaryOp) (x y : Nat) (result : Ty := .usize) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let body := Body.seq (.assign 1 (.operand (.constant .usize x)))
      (.seq (.assign 2 (.operand (.constant .usize y)))
      (.seq (.assign 0 (.binary op .usize (.copy 1) (.copy 2)))
        (.seq (.return (.copy 0)) .skip)))
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[],result,[result,.usize,.usize],body⟩
    let s : Source := {projected [] 0 with
      accesses := fun _ _ => some ([(0,⟨[],.write⟩),(0,⟨[],.move⟩)],[])}
    let c := if result == .bool then Concrete.scalar .bool else .scalar (.int .u64)
    Linear.check (Linked.frame image f [] c) s f

example : checkedWord (.sub .strict) 5 5 := by decide +kernel
example : !checkedWord (.sub .strict) 4 5 := by decide +kernel
example : !checkedWord (.sub .strict) 5 4 .bool := by decide +kernel
example : checkedWord (.div .strict) 19 3 := by decide +kernel
example : !checkedWord (.div .strict) 19 0 := by decide +kernel
example : !scalarOp (.int .i8) (.int .i8) (some (.sub .strict)) := by decide +kernel

open Rattle.Language in
private def projectedValue (index : Nat) (reads : Linear.Trace) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let array := Concrete.array_of (.scalar .bool) 2
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.generic 0],.bool,[.bool,.generic 0],
        .seq (.assign 2 (.operand (.copy 0)))
          (.seq (.assign 1 (.extract (.copy 2) 0 index)) (.seq (.return (.copy 1)) .skip))⟩
    let s : Source := { projected [] 1 with
      reference := fun _ => none
      accesses := fun _ _ => some (reads ++ [(1,⟨[],.write⟩),(1,⟨[],.move⟩)],[]) }
    Linear.check (Linked.frame image f [some array] (.scalar .bool)) s f

-- The hidden register is not an extra source read. The read of the
-- original product must be present, and the projection still needs a type.
example : projectedValue 1 [(0,⟨[],.copy⟩)] := by decide +kernel
example : !projectedValue 1 [] := by decide +kernel
example : !projectedValue 2 [(0,⟨[],.copy⟩)] := by decide +kernel
example : !projectedValue 1 [(0,⟨[],.copy⟩),(2,⟨[],.copy⟩)] := by decide +kernel

open Rattle.Language in
private def takeAddress (target : Ty) (actions : Linear.Trace) (stack := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let ptr := if stack then 2 else 0
    let p := Place.deref (.copy ptr) .bool
    let code := Body.seq (.assign 1 (.address_of p)) (.seq (.return (.constant .unit 0)) .skip)
    let body := if stack then
      Body.seq (.with_storage 2 .bool (.seq (.store p (.copy 0)) code)) .skip else code
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[if stack then .bool else .non_null],.unit,[target,.non_null],body⟩
    let s : Source := {projected [] 0 with
      accesses := fun _ _ => some (actions ++ [(1,⟨[],.write⟩)],[])}
    Linear.check (Linked.frame image f [] (.scalar .unit)) s f

-- Producing a raw address observes the pointer, never the pointee.
-- Stack storage already supplies its own address. A reference still
-- needs the corresponding loan, and neither operation can move the base.
example : takeAddress .raw_pointer [(0,⟨[],.inspect⟩)] := by decide +kernel
example : takeAddress .raw_pointer [(0,⟨[],.copy⟩)] := by decide +kernel
example : takeAddress .raw_pointer [] true := by decide +kernel
example : !takeAddress .raw_pointer [] := by decide +kernel
example : !takeAddress .raw_pointer [(0,⟨[.behind],.inspect⟩)] := by decide +kernel
example : !takeAddress .raw_pointer [(0,⟨[],.move⟩)] := by decide +kernel
example : !takeAddress .non_null [(0,⟨[],.inspect⟩)] := by decide +kernel
example : takeAddress .non_null [(0,⟨[.behind],.share 3⟩)] := by decide +kernel

open Rattle.Language in
private def writeBack (name : Nat) (path : Path) (ty : Ty := .bool) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let home := Place.deref (.copy 1) .bool
    let finish := Body.seq (.assign 3 (.load home)) (.seq (.return (.copy 3)) .skip)
    let store := Body.seq (.store (.deref (.copy 2) ty) (.copy 0)) finish
    let inner := Body.seq (.store home (.copy 0)) (.seq (.assign 2 (.address_of home)) store)
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[.bool],.bool,[.non_null,.non_null,.bool],.seq (.with_storage 1 .bool inner) .skip⟩
    let s : Source := {projected [] 0 with
      accesses := fun _ _ => some ([(0,⟨[],.lend 1⟩),(2,⟨[],.write⟩),(0,⟨[],.copy⟩),
        (name,⟨path,.write⟩),(0,⟨[],.copy⟩)],[])}
    Linear.check (Linked.frame image f [] (.scalar .bool)) s f

-- A write through a derived pointer must name the dereference, match
-- the home type and restore a decodable value for the subsequent load.
example : writeBack 2 [.behind] := by decide +kernel
example : !writeBack 0 [] := by decide +kernel
example : !writeBack 2 [] := by decide +kernel
example : !writeBack 2 [.behind] .usize := by decide +kernel

open Rattle.Language in
private def elementCheck (i : Nat) (path : Path) (write := false) (owner := 0) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let array := Concrete.array_of (.scalar .bool) 2
    let p := Place.deref (.copy 1) (.generic 0)
    let load := Body.seq (.assign 4 (.load (.deref (.copy 3) .bool))) (.seq (.return (.copy 4)) .skip)
    let access := if write then
        Body.seq (.store (.deref (.copy 3) .bool) (.constant .bool 1)) (.seq (.return (.constant .bool 1)) .skip)
      else load
    let address := Body.seq (.assign 3 (.address_of (.element_of p (.copy 2)))) access
    let inner := Body.seq (.store p (.copy 0)) (.seq (.assign 2 (.operand (.constant .usize i))) address)
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.generic 0],.bool,[.non_null,.usize,.non_null,.bool],
        .seq (.with_storage 1 (.generic 0) inner) .skip⟩
    let s : Source := { projected [] 0 with
      reference := fun _ => none
      accesses := fun _ _ => some ([(owner,⟨path,if write then .write else .copy⟩)],[]) }
    Linear.check (Linked.frame image f [some array] (.scalar .bool)) s f

-- The address calculation is internal. The load consumes the array
-- access, including any specific index carried by the source evidence.
example : elementCheck 1 [.left] := by decide +kernel
example : elementCheck 1 (.left :: field 1) := by decide +kernel
example : !elementCheck 1 (.left :: field 0) := by decide +kernel
example : !elementCheck 2 [.left] := by decide +kernel

-- A store consumes the destination path. The scratch address is
-- neither an extra source operand nor the owner of the array.
example : elementCheck 1 (.left :: field 1) true := by decide +kernel
example : !elementCheck 1 (.left :: field 0) true := by decide +kernel
example : !elementCheck 1 [.behind] true 3 := by decide +kernel

open Rattle.Language in
private def fullRange (base : Nat) (remove off : Nat) (path : Path) (data := Ty.non_null) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let image := {image with declarations := [⟨50,"Header",.type_definition (tupleDef 2)⟩]}
    let code := Body.seq (.assign 3 (.extract (.copy 0) 0 0))
      (.seq (.assign 4 (.extract (.copy base) 0 1))
      (.seq (.assign 5 (.binary (.sub .strict) .usize (.copy 4) (.constant .usize remove)))
      (.seq (.assign 6 (.operand (.constant .isize off)))
      (.seq (.assign 7 (.intrinsic .offset [.copy 3,.copy 6]))
      (.seq (.assign 2 (.construct (.generic 2) 0 [.copy 7,.copy 5]))
      (.seq (.return (.copy 2)) .skip))))))
    let f : Rattle.Language.Function :=
      ⟨⟨0,[.type_term data,.type_term .usize,.named_term 50 [0,1]]⟩,
        [.generic 2,.generic 2],.generic 2,
        [.generic 2,.raw_pointer,.usize,.usize,.isize,.raw_pointer],code⟩
    let s : Source := { projected [] 2 with
      reference := fun _ => none
      accesses := fun _ _ => some ([(0,⟨path,.share 2⟩),(2,⟨[],.write⟩),(2,⟨[],.move⟩)],[]) }
    Linked.checkFrame image f fun frame => Linear.check frame s f

-- The address and the length of a full reborrow must refer to the
-- same header. With no positive length or extent there can be no skip.
example : fullRange 0 0 0 [.behind] := by decide +kernel
example : !fullRange 1 0 0 [.behind] := by decide +kernel
example : !fullRange 0 1 0 [.behind] := by decide +kernel
example : !fullRange 0 0 1 [.behind] := by decide +kernel
example : !fullRange 0 0 0 [.behind,.right] := by decide +kernel
example : !fullRange 0 0 0 [.behind] .raw_pointer := by decide +kernel

section
open Rust.Storage.Linear
private def pendingField := (start 1).extract 0 0 1

-- Reusing a temporary after a field access cannot erase a pending
-- read or hide an ordinary source assignment.
example : !pendingField.reusable 1 := by decide +kernel
example : !pendingField.hidden 1 := by decide +kernel
example : pendingField.flush.reusable 1 := by decide +kernel
example : !(pendingField.flush.put 1).reusable 1 := by decide +kernel
example : !((start 2).extract 0 0 1).flush.reusable 1 := by decide +kernel
end

open Rattle.Language Rust.Transfers in
private def indexAcross (i : Nat) (reads : Linear.Trace) (claim : Option Nat := none) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let home := Place.deref (.copy 1) (.generic 0)
    let init := Body.seq (.assign 2 (.operand (.constant .usize i))) (.seq (toBlock 5 1) .skip)
    let get := Body.seq (.assign 3 (.address_of (.element_of home (.copy 2))))
      (.seq (.assign 4 (.load (.deref (.copy 3) .bool))) (.seq (.return (.copy 4)) .skip))
    let arms := Arms.arm [0] init (.otherwise get)
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.generic 0],.bool,[.non_null,.usize,.non_null,.bool,.int .u32],
        .seq (.with_storage 1 (.generic 0)
          (.seq (.store home (.copy 0)) (.seq (toBlock 5 0) (.seq (.loop (dispatch 5 arms)) .skip)))) .skip⟩
    let s : Source := {projected [] 0 with
      reference := fun _ => none
      accesses := fun _ j => match j with
        | 0 => some ([(2,⟨[],.write⟩)],[1])
        | 1 => some (reads ++ [(0,⟨.left :: field 1,.copy⟩)],[])
        | _ => none}
    let frame := Linked.frame image f [some (.array_of (.scalar .bool) 2)] (.scalar .bool)
    let links := match claim with
      | some k => [((2,[]),Storage.Linear.Link.number .u64 k)]
      | none => Control.linksFor frame .empty f
    Control.check frame s f (DirectCalls.none .empty) 2 {links}

-- The incoming edge must prove the proposed value, and the source
-- reads the visible index before the selected array component.
example : indexAcross 1 [(2,⟨[],.copy⟩)] := by decide +kernel
example : !indexAcross 1 [] := by decide +kernel
example : !indexAcross 1 [(0,⟨[],.copy⟩)] := by decide +kernel
example : !indexAcross 0 [(2,⟨[],.copy⟩)] (some 1) := by decide +kernel

open Rattle.Language Rust.Transfers in
private def remainderAcross (modulus : Nat) (path : Path) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let home := Place.deref (.copy 2) (.generic 0)
    let operand := Rvalue.binary (.rem .strict) .usize (.copy 1) (.constant .usize modulus)
    let init := Body.seq (.assign 3 operand) (.seq (toBlock 6 1) .skip)
    let get := Body.seq (.assign 4 (.address_of (.element_of home (.copy 3))))
      (.seq (.assign 5 (.load (.deref (.copy 4) .bool))) (.seq (.return (.copy 5)) .skip))
    let arms := Arms.arm [0] init (.otherwise get)
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.generic 0,.usize],.bool,[.non_null,.usize,.non_null,.bool,.int .u32],
        .seq (.with_storage 2 (.generic 0)
          (.seq (.store home (.copy 0)) (.seq (toBlock 6 0) (.seq (.loop (dispatch 6 arms)) .skip)))) .skip⟩
    let s : Source := {projected [] 0 with
      reference := fun _ => none
      accesses := fun _ j => match j with
        | 0 => some ([(1,⟨[],.copy⟩),(3,⟨[],.write⟩)],[1])
        | 1 => some ([(3,⟨[],.copy⟩),(0,⟨path,.copy⟩)],[])
        | _ => none}
    let frame := Linked.frame image f [some (.array_of (.scalar .bool) 2)] (.scalar .bool)
    Control.check frame s f (DirectCalls.none .empty) 2

-- Every residue must select an in-bounds element and justify the same
-- source access. The computation must also be defined on all inputs.
example : remainderAcross 2 [.left] := by decide +kernel
example : !remainderAcross 3 [.left] := by decide +kernel
example : !remainderAcross 0 [.left] := by decide +kernel
example : !remainderAcross 2 (.left :: field 0) := by decide +kernel

open Rattle.Language in
private def cursorCheck (i len : Nat) (path : Path) (published := true) (checkObject := true) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[],.unit,[.non_null,.non_null,.usize],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let args := {References.RegisterTypes.empty with
      returns := fun fn => if published && fn.id == 9 then
        .readable (.array_of (.scalar .bool) 2) else .value}
    let q : Storage.Linear.State := { Storage.Linear.start 3 with
      pending := [(1,0,field 0)]
      links := fun x p => match x,p with
        | 0,[(0,1)] => some (.number .u64 len)
        | 1,[] => some (.returned 9 1)
        | 2,[] => some (.number .u64 i)
        | _,_ => none }
    (!checkObject || (Linear.objectAt frame args [] q 1 (.array_of (.scalar .bool) len)).isSome) &&
      (Linear.address frame args [] q (.further (.deref (.copy 1) .bool) (.copy 2)) 0 path).isSome

example : cursorCheck 1 2 [.behind,.left] := by decide +kernel
example : cursorCheck 1 2 ([.behind,.left] ++ field 1) := by decide +kernel
example : !cursorCheck 1 2 ([.behind,.left] ++ field 0) := by decide +kernel
example : !cursorCheck 2 2 [.behind,.left] := by decide +kernel
example : !cursorCheck 1 3 [.behind,.left] := by decide +kernel
example : !cursorCheck 1 2 [.behind,.left] false := by decide +kernel
-- Pointer formation alone requires the displacement to fit. A longer
-- claimed length cannot make an out-of-allocation displacement valid.
example : cursorCheck 1 3 [.behind,.left] (checkObject := false) := by decide +kernel
example : !cursorCheck 3 4 [.behind,.left] (checkObject := false) := by decide +kernel

open Rattle.Language in
private def regionRead (index length : Nat) (source := 0) (data := 0)
    (input := true) (supplied := true) (overwrite := false)
    (declared : Storage.Linear.Trail := []) (actual : Storage.Linear.Trail := [])
    (other : Option Storage.Linear.Trail := none) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[],.unit,[.non_null,.non_null,.usize,.non_null],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let view : References.RegionView := ⟨[(0,0)],[(0,1)],.scalar .bool,none,.grouped,none,[]⟩
    let region := {Storage.Linear.regionAt declared view with length := other.getD declared ++ view.length}
    let args := {References.RegisterTypes.empty with
      regions := if input && supplied then [(0,view)] else []
      returns := fun fn => if !input && supplied && fn.id == 9 then .indexed region else .value}
    let q : Storage.Linear.State := { Storage.Linear.start 4 with
      pending := [(1,0,field 0)]
      links := fun x p => match x,p with
        | 0,[] | 3,[] => some (if input then .parameter 0 else
            if actual.isEmpty then .returned 9 x else .projected 9 actual)
        | 0,[(0,1)] => some (.lower .u64 length)
        | 1,[] => some (.same source [(0,data)])
        | 2,[] => some (.number .u64 index)
        | _,_ => none }
    let q := if overwrite then q.put 0 (fun _ => none) else q
    (Linear.address frame args [] q (.further (.deref (.copy 1) .bool) (.copy 2))
      0 [.behind,.left]).isSome

example : regionRead 1 2 := by decide +kernel
example : regionRead 1 2 (input := false) := by decide +kernel
-- Only a matching live publication can supply both parts of a header.
example : regionRead 1 2 (input := false) (declared := [(1,0)]) (actual := [(1,0)]) := by decide +kernel
example : regionRead 1 2 (input := false) (declared := [(1,0),(0,2)])
    (actual := [(1,0),(0,2)]) := by decide +kernel
example : !regionRead 1 2 (input := false) (declared := [(1,0)]) (actual := [(0,0)]) := by decide +kernel
example : !regionRead 1 2 (input := false) (declared := [(1,0)]) (actual := [(1,0)])
    (other := some [(1,1)]) := by decide +kernel
example : !regionRead 1 2 (input := false) (declared := [(1,0)]) (actual := [(1,0)])
    (overwrite := true) := by decide +kernel
example : !regionRead 2 2 := by decide +kernel
example : !regionRead 0 0 := by decide +kernel
example : !regionRead 1 2 (source := 3) := by decide +kernel
example : !regionRead 1 2 (data := 1) := by decide +kernel
example : !regionRead 1 2 (supplied := false) := by decide +kernel
example : !regionRead 1 2 (input := false) (supplied := false) := by decide +kernel
example : !regionRead 1 2 (overwrite := true) := by decide +kernel

open Rattle.Language in
private def cursorLoad (idx : Nat) (reads : Linear.Trace) (path : Path) (published := true) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let cell := Place.further (.deref (.copy 1) .bool) (.copy 2)
    let load := Body.seq (.assign 4 (.address_of cell))
      (.seq (.assign 5 (.load (.deref (.copy 4) .bool))) (.seq (.return (.copy 5)) .skip))
    let body := Body.seq (.assign 3 (.binary (.sub .strict) .usize (.constant .usize 2) (.copy 2)))
      (.seq (.assign 3 (.binary (.sub .strict) .usize (.copy 3) (.constant .usize 1))) load)
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[],.bool,[.non_null,.non_null,.usize,.usize,.non_null,.bool],body⟩
    let frame := Linked.frame image f [] (.scalar .bool)
    let args := {References.RegisterTypes.empty with
      returns := fun fn => if published && fn.id == 9 then
        .readable (.array_of (.scalar .bool) 2) else .value}
    let q : Storage.Linear.State := { Storage.Linear.start 3 with
      pending := [(1,0,field 0)]
      links := fun x p => match x,p with
        | 0,[(0,1)] => some (.number .u64 2)
        | 1,[] => some (.returned 9 1)
        | 2,[] => some (.number .u64 idx)
        | _,_ => none }
    (Linear.segment frame (signatures args (fun _ => none)) 0 .closed 9 [] q
      (reads ++ [(0,⟨path,.copy⟩)]) body).isSome

-- The index read feeds both the range check and the address calculation.
-- Loading the selected element still needs the exact publication and path.
example : cursorLoad 1 [(2,⟨[],.copy⟩)] [.behind,.left] := by decide +kernel
example : !cursorLoad 1 [] [.behind,.left] := by decide +kernel
example : !cursorLoad 1 [(2,⟨[],.copy⟩)] [.behind,.left] false := by decide +kernel
example : !cursorLoad 1 [(2,⟨[],.copy⟩)] ([.behind,.left] ++ field 0) := by decide +kernel
example : !cursorLoad 2 [(2,⟨[],.copy⟩)] [.behind,.left] := by decide +kernel

-- Check a position relative to an unknown length. A second subtraction
-- from the same live field must recover the exact distance.
open Rattle.Language in
private def distanceCheck (n : Nat) (owner := 0) (field := 1)
    (overwrite := false) (dest := 2) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[],.unit,[.non_null,.usize,.usize,.usize,.non_null],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let q : Storage.Linear.State := { Storage.Linear.start 5 with
      links := fun x p => match x,p with
        | 0,[(0,1)] => some (.lower .u64 3)
        | 1,[] => some (.same 0 [(0,1)])
        | 3,[] => some (.same owner [(0,field)])
        | _,_ => none }
    ((Ranges.difference frame q dest 1 (.constant .usize n)).bind fun step =>
      let q := (q.put dest).refined [step.1]
      let q := if overwrite then q.put 0 else q
      (Ranges.difference frame q 3 3 (.copy dest)).map fun again =>
        ((q.put 3).refined [again.1]).links 3 [] == some (.number .u64 n)).getD false

example : distanceCheck 3 := by decide +kernel
example : distanceCheck 0 := by decide +kernel
example : !distanceCheck 4 := by decide +kernel
example : !distanceCheck 1 (owner := 4) := by decide +kernel
example : !distanceCheck 1 (field := 0) := by decide +kernel
example : !distanceCheck 1 (dest := 0) := by decide +kernel
example : !distanceCheck 1 (overwrite := true) := by decide +kernel

open Rattle.Language in
private def regionElementCheck (d : Nat) (access : Option Bool) (store := false)
    (owner := 0) (part := 1) (data := 0) (supply := true) (overwrite := false)
    (path : Path := [.behind,.left]) (kind := IntTy.u64) (lower := false)
    (order := References.ElementIndexing.grouped) (fixed := false) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let cursor := Place.further (.deref (.copy 1) .bool) (.copy 2)
    let selected := Place.deref (.copy 3) .bool
    let more := if store then
        Body.seq (.assign 4 (.address_of selected))
          (.seq (.store (.deref (.copy 4) .bool) (.constant .bool 1)) (.seq (.return (.constant .bool 0)) .skip))
      else Body.seq (.assign 5 (.load selected)) (.seq (.return (.copy 5)) .skip)
    let body := Body.seq (.assign 3 (.address_of cursor)) more
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[],.bool,[.non_null,.non_null,.usize,.non_null,.non_null,.bool],body⟩
    let frame := Linked.frame image f [] (.scalar .bool)
    let view : References.RegionView := ⟨[(0,0)],[(0,1)],.scalar .bool,access,order,none,[]⟩
    let args := { References.RegisterTypes.empty with
      returns := fun fn => if supply && fn.id == 9 then .indexed view else .value }
    let q : Storage.Linear.State := { Storage.Linear.start 3 with
      pending := [(1,0,field 0)]
      hidden := (· == 2)
      links := fun x p => match x,p with
        | 0,[] => some (.returned 9 0)
        | 0,[(0,1)] => if fixed then some (.lower .u64 3) else none
        | 1,[] => some (.same 0 [(0,data)])
        | 2,[] => if fixed then some (.number kind d)
          else some (.distance owner [(0,part)] kind (if lower then .atLeast d else .exact d))
        | _,_ => none }
    let q := if overwrite then q.put 0 else q
    let events : Linear.Trace := if store then
      [(0,⟨path,.lend 1⟩),(4,⟨[],.write⟩),(4,⟨[.behind],.write⟩)] else [(0,⟨path,.copy⟩)]
    (Linear.segment frame (signatures args (fun _ => none)) 0 .closed 12 [] q events body).isSome

example : regionElementCheck 1 (some false) := by decide +kernel
example : regionElementCheck 3 (some true) := by decide +kernel
example : regionElementCheck 2 (some true) (store := true) := by decide +kernel
example : !regionElementCheck 2 (some false) (store := true) := by decide +kernel
example : !regionElementCheck 0 (some true) := by decide +kernel
example : !regionElementCheck 1 none := by decide +kernel
example : !regionElementCheck 1 (some false) (owner := 1) := by decide +kernel
example : !regionElementCheck 1 (some false) (part := 0) := by decide +kernel
example : !regionElementCheck 1 (some false) (data := 1) := by decide +kernel
example : !regionElementCheck 1 (some false) (supply := false) := by decide +kernel
example : !regionElementCheck 1 (some false) (overwrite := true) := by decide +kernel
example : !regionElementCheck 1 (some false) (path := [.behind]) := by decide +kernel
example : !regionElementCheck 1 (some false) (kind := .u32) := by decide +kernel

example : regionElementCheck 1 (some false) (lower := true) := by decide +kernel
example : !regionElementCheck 0 (some true) (lower := true) := by decide +kernel
example : !regionElementCheck 1 (some false) (lower := true) (part := 0) := by decide +kernel
example : !regionElementCheck 1 (some false) (lower := true) (overwrite := true) := by decide +kernel

example : regionElementCheck 3 (some false) (order := .fromEnd)
    (path := .behind :: elementSlot 2) := by decide +kernel
example : !regionElementCheck 3 (some false) (order := .fromEnd)
    (path := .behind :: elementSlot 1) := by decide +kernel
example : !regionElementCheck 3 (some false) (order := .fromEnd) := by decide +kernel
example : !regionElementCheck 3 (some false) (order := .fromEnd) (lower := true)
    (path := .behind :: elementSlot 2) := by decide +kernel
example : !regionElementCheck 3 (some false) (order := .fromStart)
    (path := .behind :: elementSlot 2) := by decide +kernel
example : !regionElementCheck 3 (some false)
    (path := .behind :: elementSlot 2) := by decide +kernel
example : regionElementCheck 2 (some true) (order := .fromStart) (fixed := true)
    (path := .behind :: elementSlot 2) (store := true) := by decide +kernel
example : !regionElementCheck 2 (some false) (order := .fromEnd) (fixed := true)
    (path := .behind :: elementSlot 2) := by decide +kernel
example : !regionElementCheck 2 (some false) (order := .fromStart) (fixed := true)
    (path := .behind :: elementSlot 1) := by decide +kernel
example : !regionElementCheck 3 (some true) (order := .fromStart) (fixed := true)
    (path := .behind :: elementSlot 3) := by decide +kernel

open Rattle.Language in
private def shiftedIndex (d n : Nat) (kind := IntTy.u64)
    (part := 1) (lower := false) (overwrite := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[],.unit,[.non_null,.usize],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let gap : Storage.Linear.Distance := if lower then .atLeast d else .exact d
    let q := (Storage.Linear.start 2).refined
      [.lower 0 [(0,1)] .u64 4,.distance 1 0 [(0,part)] kind gap]
    let q := if overwrite then q.put 0 else q
    (Ranges.difference frame q 1 1 (.constant .usize n)).any fun step =>
      ((q.put 1).refined [step.1]).links 1 [] == some (.distance 0 [(0,1)] .u64 (.exact (d+n)))

example : shiftedIndex 1 3 := by decide +kernel
example : shiftedIndex 3 0 := by decide +kernel
example : !shiftedIndex 3 2 := by decide +kernel
example : !shiftedIndex 3 1 (kind := .u32) := by decide +kernel
example : !shiftedIndex 3 1 (part := 0) := by decide +kernel
example : !shiftedIndex 3 1 (lower := true) := by decide +kernel
example : !shiftedIndex 3 1 (overwrite := true) := by decide +kernel

-- A true comparison of two runtime values establishes a positive
-- distance. Reuse requires the same live operand and the same field.
open Rattle.Language in
private def orderedGap (yes := true) (part := 1) (dst := 4)
    (overwrite : Option Nat := none) (op := BinaryOp.lt) : Bool := Id.run do
  let some image := (Rust.translate #[returning #[.unit]]).toOption | return false
  let image := {image with declarations := [⟨50,"Pair",.type_definition (tupleDef 2)⟩]}
  let f : Rattle.Language.Function :=
    ⟨⟨0,[.type_term .usize,.named_term 50 [0,0]]⟩,[.generic 1,.usize],.unit,
      [.usize,.usize,.bool],.skip⟩
  return Linked.checkFrame image f fun frame => Id.run do
    let q := (Storage.Linear.start 4).refined [.same 2 [] 0 [(0,1)],.same 3 [] 0 [(0,part)]]
    let ty := Concrete.scalar (.int .u64)
    let some ⟨[passed,failed],_⟩ := Ranges.classify frame q dst .skip
      (.assign dst (.binary op .usize (.copy 1) (.copy 2))) [.copy 1,.copy 2] [ty,ty]
      | return false
    let q := (q.put dst).refined (if yes then passed else failed)
    let q := (overwrite.map q.put).getD q
    let some ⟨step,_⟩ := Ranges.difference frame q 3 3 (.copy 1) | return false
    let q := (q.put 3).refined [step]
    return q.links 3 [] == some (.lower .u64 1) &&
      (Ranges.difference frame q 3 3 (.constant .usize 1)).isSome &&
      (Ranges.difference frame q 3 3 (.constant .usize 2)).isNone

example : orderedGap (yes := true) := by decide +kernel
example : !orderedGap (yes := false) := by decide +kernel
example : !orderedGap (part := 0) := by decide +kernel
example : !orderedGap (dst := 0) := by decide +kernel
example : !orderedGap (dst := 1) := by decide +kernel
example : !orderedGap (overwrite := some 0) := by decide +kernel
example : !orderedGap (overwrite := some 1) := by decide +kernel
example : !orderedGap (op := .ge) := by decide +kernel
example : !orderedGap (op := .eq) := by decide +kernel

open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Denotation in
private def runtimeIndexField (component : Nat) (name := 0) (root := 0) (stale := false)
    (offset := 1) : Bool := Id.run do
  let some image := (Rust.translate #[returning #[.unit]]).toOption | return false
  let image := {image with declarations := [⟨50,"Pair",.type_definition (tupleDef 2)⟩]}
  let f : Rattle.Language.Function :=
    ⟨⟨0,[.type_term .bool,.named_term 50 [0,0]]⟩,[],.unit,[.generic 1,.non_null],.skip⟩
  return Linked.checkFrame image f fun frame => Id.run do
    let some elem := concrete (context_for frame) (.generic 1) | return false
    let view : References.RegionView := ⟨[(0,0)],[(0,1)],elem,some false,.grouped,none,[]⟩
    let args := { References.RegisterTypes.empty with
      returns := fun fn => if fn.id == 9 then .indexed view else .value }
    let q := (Storage.Linear.start 1).record 0 [] (.returned 9 0)
    let q := q.cursor 1 root view .u64 (layout_for (Linked.declarations image) elem).size
    let q := if stale then q.put 0 else q
    let p := Place.field_of (.deref (.copy 1) (.generic 1)) 0 1
    let path := [.behind,.left] ++ field component
    let some ⟨ref,_⟩ := Linear.directAddress frame args [] q p name path | return false
    return ref.root == 1 && ref.offset == offset

example : runtimeIndexField 1 := by decide +kernel
example : !runtimeIndexField 0 := by decide +kernel
example : !runtimeIndexField 1 (name := 1) := by decide +kernel
example : !runtimeIndexField 1 (stale := true) := by decide +kernel
example : !runtimeIndexField 1 (root := 1) := by decide +kernel

-- Positions at the same end need only their own length tests.
-- Opposite ends can coincide at the shorter allowed lengths.
example : (SliceIndices.pattern 4 0).constant 2 3 false = some 2 := by decide +kernel
example : (SliceIndices.pattern 0 4).constant 2 2 true = some 1 := by decide +kernel
example : (SliceIndices.pattern 4 0).constant 2 2 false = none := by decide +kernel
example : (SliceIndices.pattern 0 4).constant 2 1 true = none := by decide +kernel
example : (SliceIndices.pattern 0 4).constant 0 4 true = none := by decide +kernel
example : (SliceIndices.pattern 2 2).constant 1 3 false = none := by decide +kernel
example : (SliceIndices.pattern 2 2).constant 2 3 true = none := by decide +kernel

open Miri.MIR in
private def patternSource (a b : ProjectionElem) (refElem := false) : Rust.MIR.Function :=
  let head : SourceInfo := ⟨⟨0⟩,0⟩
  let shared : Statement := ⟨head,.Assign ⟨2,#[]⟩ (.Ref .Erased .Shared ⟨1,#[.Deref,a]⟩)⟩
  let unique : Statement := ⟨head,.Assign ⟨3,#[]⟩ (.Ref .Erased (.Mut .Default) ⟨1,#[.Deref,b]⟩)⟩
  ⟨"patternSource",0,#[.unit,.bool,.slice (if refElem then 4 else 1),.ref .Mut 2,.ref .Not 1,.ref .Mut 1],
    ⟨.Runtime .Optimized,1,none,#[0,3,4,5],
      #[⟨#[shared,unique],⟨head,.Return⟩,false⟩]⟩,#[]⟩

open Miri.MIR in
private def patternSlots (a b : ProjectionElem) (refElem := false) : Option (Path × Path) := do
  let f := patternSource a b refElem
  let plan ← SliceIndices.inferPattern f
  let (_,p) ← slotOf f ⟨1,#[.Deref,a]⟩ plan
  let (_,q) ← slotOf f ⟨1,#[.Deref,b]⟩ plan
  guard (pathTypeAt f plan true q.length 3 q == some 1)
  return (p,q)

example : patternSlots (.ConstantIndex 3 4 false) (.ConstantIndex 2 3 false) =
    some (.behind :: elementSlot 3,.behind :: elementSlot 2) := by decide +kernel
example : patternSlots (.ConstantIndex 4 4 true) (.ConstantIndex 2 2 true) =
    some (.behind :: elementSlot 3,.behind :: elementSlot 1) := by decide +kernel
-- The exclusive position gets its own slot. Other positions share
-- the interior, provided the minimum length rules out coincidence.
example : patternSlots (.ConstantIndex 0 2 false) (.ConstantIndex 1 2 true) =
    some (.behind :: elementSlot 1,.behind :: elementSlot 0) := by decide +kernel
example : patternSlots (.ConstantIndex 1 2 true) (.ConstantIndex 0 2 false) =
    some (.behind :: elementSlot 1,.behind :: elementSlot 0) := by decide +kernel
example : patternSlots (.ConstantIndex 0 1 false) (.ConstantIndex 1 1 true) = none := by decide +kernel
example : patternSlots (.ConstantIndex 1 1 true) (.ConstantIndex 0 1 false) = none := by decide +kernel
example : patternSlots (.ConstantIndex 1 2 false) (.ConstantIndex 1 2 true) = none := by decide +kernel
example : patternSlots (.ConstantIndex 1 2 false) (.ConstantIndex 1 2 false) = none := by decide +kernel
example : patternSlots (.Index 2) (.ConstantIndex 1 2 false) = none := by decide +kernel
example : patternSlots (.Subslice 0 1 true) (.ConstantIndex 1 2 false) = none := by decide +kernel
example : patternSlots (.ConstantIndex 0 2 false) (.ConstantIndex 1 2 false) true = none := by decide +kernel

-- A residual interval excludes all named positions, even when a
-- shorter pattern or a later reborrow uses another minimum length.
open Miri.MIR in
private def remainderPath (a : ProjectionElem) (lo hi : Nat) (refs := false) : Option Path := do
  let interval := ProjectionElem.Subslice lo hi true
  let f := patternSource a interval refs
  let plan ← SliceIndices.inferPattern f
  let (_,p) ← slotOf f ⟨1,#[.Deref,interval]⟩ plan
  guard (pathTypeAt f plan true p.length 3 p == some 2)
  return p

example : remainderPath (.ConstantIndex 1 2 false) 2 0 = some [.behind,.right] := by decide +kernel
example : remainderPath (.ConstantIndex 2 2 true) 0 2 = some [.behind,.right] := by decide +kernel
example : remainderPath (.ConstantIndex 2 2 true) 4 1 = none := by decide +kernel
example : remainderPath (.ConstantIndex 1 2 false) 1 4 = none := by decide +kernel
example : remainderPath (.ConstantIndex 1 2 false) 2 0 true = none := by decide +kernel
example : (References.ElementIndexing.fromEnd (some 2)).path 7 5 = .behind :: elementSlot 1 :=
  by decide +kernel
example : (References.ElementIndexing.fromEnd (some 2)).path 7 4 = [.behind,.right] :=
  by decide +kernel
example : (References.ElementIndexing.fromStart (some 2)).path 7 2 = [.behind,.right] :=
  by decide +kernel

-- Rebuilding a wide loan reads both components of the same header.
-- Both extraction orders are valid, but swapping the fields is not.
open Rattle.Language in
private def rebuildWide (first : Nat) (action : Borrow.Access) (path : Path)
    (src := 0) (data := 1) (metadata := 2) (second := 0) : Bool :=
  let code := Body.seq (.assign (if first == 1 then 1 else 2) (.extract (.copy src) 0 second))
    (.seq (.assign 3 (.construct (.generic 0) 0 [.copy data,.copy metadata])) .skip)
  (Linear.header (Storage.Linear.start 1) (if first == 1 then 2 else 1) 0 0 first code
    [(0,⟨path,action⟩),(3,⟨[],.write⟩)]).isSome

example : rebuildWide 1 (.share 1) [.behind] := by decide +kernel
example : rebuildWide 0 (.lend 1) [.behind] (second := 1) := by decide +kernel
example : !rebuildWide 1 (.share 1) [] := by decide +kernel
example : !rebuildWide 1 .header [.behind] := by decide +kernel
example : !rebuildWide 1 (.share 1) [.behind] (src := 4) := by decide +kernel
example : !rebuildWide 1 (.lend 1) [.behind] (data := 2) (metadata := 1) := by decide +kernel
example : !rebuildWide 1 (.share 1) [.behind] (second := 1) := by decide +kernel

-- At the end, a pointer to an empty remainder can be formed. The
-- proof of its extent supplies no element for a load or store there.
open Rattle.Language in
private def regionCut (bytes cut : Nat) (back := false) (minLength := 2) (data := 0)
    (length := 0) (lenPart := 1) (position := 3) (name : Path := [.behind,.right])
    (exact := true) (visible := false) (provide := true) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[],.unit,[.non_null,.non_null,.usize,.raw_pointer],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let order : References.ElementIndexing :=
      if back then .fromEnd (some 2) else .fromStart (some 2)
    let view : References.RegionView :=
      ⟨[(0,0)],[(0,1)],.scalar (.int .u32),some false,order,none,[]⟩
    let args := { References.RegisterTypes.empty with
      regions := if provide then [(0,view)] else [] }
    let q : Storage.Linear.State := { Storage.Linear.start 3 with
      pending := [(1,0,field 0)]
      hidden := fun x => x == 2 && !visible
      links := fun x p => match x,p with
        | 0,[] => some (.parameter 0)
        | 0,[(0,1)] => some (.lower .u64 minLength)
        | 1,[] => some (.same data [(0,0)])
        | 2,[] => some (.distance length [(0,lenPart)] .u64
            (if exact then .exact cut else .atLeast cut))
        | _,_ => none }
    let tail := Body.seq (.assign 4 (.construct (.generic 0) 0 [.copy position,.copy 2])) .skip
    (Linear.withinAllocation frame args [] q 5 1 bytes).isSome &&
      (Linear.shifted frame args q 3 1 bytes tail [(0,⟨name,.lend 5⟩)]).isSome &&
      (Linear.cell frame args [] (q.prepare 3 [] Storage.Linear.nonzeroLink)
        (.deref (.copy 3) (.int .u32))).isNone

example : regionCut 8 2 := by decide +kernel
example : regionCut 0 2 true := by decide +kernel
example : regionCut 8 4 true 4 := by decide +kernel
example : !regionCut 4 2 := by decide +kernel
example : !regionCut 4 2 true := by decide +kernel
example : !regionCut 9 3 false 3 := by decide +kernel
example : !regionCut 8 1 := by decide +kernel
example : !regionCut 8 2 false 1 := by decide +kernel
example : !regionCut 8 2 (data := 5) := by decide +kernel
example : !regionCut 8 2 (length := 5) := by decide +kernel
example : !regionCut 8 2 (lenPart := 0) := by decide +kernel
example : !regionCut 8 2 (position := 1) := by decide +kernel
example : !regionCut 8 2 (name := .behind :: elementSlot 0) := by decide +kernel
example : !regionCut 8 2 (exact := false) := by decide +kernel
example : !regionCut 8 2 (visible := true) := by decide +kernel
example : !regionCut 8 2 (provide := false) := by decide +kernel

-- A loan of the whole referent can cover a proper subslice even
-- when a narrower residual loan would overlap a named position.
example : regionCut 4 2 (name := [.behind]) := by decide +kernel
example : !regionCut 4 2 (name := [.behind,.left]) := by decide +kernel
example : !regionCut 5 2 (name := [.behind]) := by decide +kernel
example : !regionCut 8 1 (name := [.behind]) := by decide +kernel
example : !regionCut 4 2 (name := [.behind]) (provide := false) := by decide +kernel
example : !regionCut 4 2 (name := [.behind]) (length := 1) := by decide +kernel

open Rattle.Language in
private def savedLoan (i : Nat) (path : Path) (reset := false) (source := 1) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let body := Body.seq (.assign 3 (.address_of (.deref (.copy 2) .bool)))
      (.seq (.return (.copy 3)) .skip)
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[],.non_null,[.non_null,.non_null,.non_null,.non_null],body⟩
    let frame := Linked.frame image f [] (.scalar .non_null)
    let args := {References.RegisterTypes.empty with
      returns := fun fn => if fn.id == 9 then .readable (.scalar .bool) else .value}
    let q : Storage.Linear.State := { Storage.Linear.start 3 with
      filled := (· == 1)
      links := fun x p =>
        if x == 2 && p.isEmpty then some (.stored 9 [] source (1,field 1)) else none}
    let q := if reset then q.store 1 else q
    (Linear.segment frame (signatures args (fun _ => none)) 0 .closed 6 [] q
      [(i,⟨path,.share 5⟩),(3,⟨[],.write⟩),(3,⟨[],.move⟩)] body).isSome

-- Borrowing through a saved pointer keeps the home and full component path.
example : savedLoan 1 (field 1) := by decide +kernel
example : !savedLoan 0 (field 1) := by decide +kernel
example : !savedLoan 1 (field 0) := by decide +kernel
example : !savedLoan 1 (field 1) true := by decide +kernel
example : !savedLoan 1 (field 1) false 0 := by decide +kernel

open Rattle.Language in
private def shiftedAddress (bytes : Nat) (path : Path) (published := true) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let body := Body.seq (.assign 3 (.intrinsic .offset [.copy 1,.copy 2]))
      (.seq (.assign 4 (.operand (.copy 3))) (.seq (.return (.copy 4)) .skip))
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[],.non_null,[.non_null,.raw_pointer,.isize,.raw_pointer,.non_null],body⟩
    let frame := Linked.frame image f [] (.scalar .non_null)
    let args := {References.RegisterTypes.empty with
      returns := fun fn => if published && fn.id == 9 then
        .readable (.array_of (.scalar .bool) 2) else .value}
    let q : Storage.Linear.State := { Storage.Linear.start 3 with
      pending := [(1,0,field 0)]
      hidden := (· == 2)
      links := fun x p => match x,p with
        | 1,[] => some (.returned 9 1)
        | 2,[] => some (.number .i64 bytes)
        | _,_ => none }
    (Linear.segment frame (signatures args (fun _ => none)) 0 .closed 6 [] q
      [(0,⟨path,.share 1⟩),(4,⟨[],.write⟩),(4,⟨[],.move⟩)] body).isSome

-- A one-past address may start an empty tail. This proves no load there.
example : shiftedAddress 2 [.behind] := by decide +kernel
example : !shiftedAddress 3 [.behind] := by decide +kernel
example : !shiftedAddress 1 [] := by decide +kernel
example : !shiftedAddress 1 [.behind] false := by decide +kernel

open Rattle.Language in
private def displacedField (bytes : Nat) (path : Path) (published := true) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let array := Concrete.array_of (.scalar .bool) 2
    let p := Place.field_of (.deref (.copy 0) (.generic 0)) 0 1
    let body := Body.seq (.assign 2 (.address_of p))
      (.seq (.assign 3 (.intrinsic .offset [.copy 2,.copy 1]))
        (.seq (.assign 4 (.address_of (.deref (.copy 3) .bool))) (.seq (.return (.copy 4)) .skip)))
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[],.non_null,[.non_null,.isize,.raw_pointer,.raw_pointer,.non_null],body⟩
    let frame := Linked.frame image f [some array] (.scalar .non_null)
    let args := {References.RegisterTypes.empty with
      returns := fun fn => if published && fn.id == 9 then .readable array else .value}
    let q : Storage.Linear.State := { Storage.Linear.start 2 with
      hidden := (· == 1)
      links := fun x p => match x,p with
        | 0,[] => some (.returned 9 0)
        | 1,[] => some (.number .i64 bytes)
        | _,_ => none }
    (Linear.segment frame (signatures args (fun _ => none)) 0 .closed 8 [] q
      [(0,⟨path,.share 1⟩),(4,⟨[],.write⟩),(4,⟨[],.move⟩)] body).isSome

-- The field starts at byte one. The displacement must account for
-- this offset, and its loan must still refer to the selected field.
example : displacedField 1 (.behind :: field 1) := by decide +kernel
example : !displacedField 2 (.behind :: field 1) := by decide +kernel
example : !displacedField 0 (.behind :: field 0) := by decide +kernel
example : !displacedField 1 (.behind :: field 1) false := by decide +kernel

open Rattle.Language in
private def indexedField (idx member : Nat) (path : Path) (borrow := false) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let item := Concrete.array_of (.scalar .bool) 2
    let array := Concrete.array_of item 2
    let p := Place.deref (.copy 1) (.generic 0)
    let child := Place.field_of (.deref (.copy 3) (.generic 1)) 0 member
    let expr := if borrow then Rvalue.address_of child else Rvalue.load child
    let access := Body.seq (.assign 4 expr) (.seq (.return (.copy 4)) .skip)
    let address := Body.seq (.assign 3 (.address_of (.element_of p (.copy 2)))) access
    let inner := Body.seq (.store p (.copy 0)) (.seq (.assign 2 (.operand (.constant .usize idx))) address)
    let ty := if borrow then Ty.non_null else Ty.bool
    let f : Rattle.Language.Function :=
      ⟨⟨2,[]⟩,[.generic 0],ty,[.non_null,.usize,.non_null,ty],
        .seq (.with_storage 1 (.generic 0) inner) .skip⟩
    let s : Source := { projected [] 0 with
      reference := fun _ => none
      accesses := fun _ _ => some ((if borrow then
          [(0,⟨path,.share 2⟩),(4,⟨[],.write⟩),(4,⟨[],.move⟩)]
        else [(0,⟨path,.copy⟩)]),[]) }
    let result := if borrow then Concrete.scalar .non_null else .scalar .bool
    Linear.check (Linked.frame image f [some array,some item] result) s f

-- Computing the element address consumes only the indexed prefix.
-- The field access has to supply the entire remaining suffix.
example : indexedField 1 0 (.left :: field 1 ++ field 0) true := by decide +kernel
example : indexedField 1 1 (.left :: field 1 ++ field 1) := by decide +kernel
example : !indexedField 1 0 (.left :: field 0 ++ field 0) true := by decide +kernel
example : !indexedField 1 1 (.left :: field 1 ++ field 0) := by decide +kernel
example : !indexedField 2 0 (.left :: field 2 ++ field 0) := by decide +kernel
example : !indexedField 1 0 (.left :: field 1) true := by decide +kernel

-- Store a pair of pointers, then immediately reload one field. Only
-- the matching component of the stored register supplies the link.
open Rattle.Language in
private def reloadLink (select source fromHome : Nat) (write := true)
    (payload : Option Path := none) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let pair := Concrete.array_of (.scalar .non_null) 2
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.generic 0],.unit,[.non_null,.non_null],.skip⟩
    let frame := Linked.frame image f [some pair] (.scalar .unit)
    let q : Rust.Storage.Linear.State := {Rust.Storage.Linear.start 1 with
      links := fun i path => if i == 0 && path == [(0,source)] then some (.projected 5 [(1,0)]) else none}
    let p := Place.field_of (.deref (.copy fromHome) (.generic 0)) 0 select
    let raw := [(0,⟨[],.move⟩)] ++ (if write then [(1,⟨[],.write⟩)] else [])
    let cells := {Rust.References.RegisterTypes.empty with contents := fun _ _ => payload}
    (Linear.reload frame cells [(1,1,pair)] q (.deref (.copy 1) (.generic 0)) 0 2 p raw).any fun step =>
      step.next.pending == [(2,1,field select)] && step.rest.isEmpty &&
      match payload with
      | none => step.next.links 2 [] == some (.projected 5 [(1,0)])
      | some pre =>
        step.next.publishedName cells 2 2 [.behind] == (1,pre) &&
        (step.next.store 1).links 2 [] == none &&
        (step.next.store 3).links 2 [] == step.next.links 2 []

example : reloadLink 1 1 1 := by decide +kernel
example : !reloadLink 0 1 1 := by decide +kernel
example : !reloadLink 2 2 1 := by decide +kernel
example : !reloadLink 1 1 2 := by decide +kernel
example : !reloadLink 1 1 1 false := by decide +kernel
example : reloadLink 1 1 1 true (some (field 1 ++ field 1)) := by decide +kernel
example : !reloadLink 1 1 1 true (some (field 0 ++ field 1)) := by decide +kernel

-- Replacing a field requires an initialized product. A reborrow
-- must select the written field and preserve the register used by
-- the store. A later write to the allocation invalidates the name.
open Rattle.Language in
private def reloadThrough (ready : Bool) (fieldId source index addr : Nat) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let pair := Concrete.array_of (.scalar .non_null) 2
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.non_null],.unit,[.non_null,.non_null,.non_null],.skip⟩
    let frame := Linked.frame image f [some pair] (.scalar .unit)
    let q : Rust.Storage.Linear.State := {Rust.Storage.Linear.start 1 with
      filled := fun i => i == 1 && ready
      links := fun i p => if i == 0 && p.isEmpty then some (.projected 5 [(1,0)]) else none}
    let get := fun i => Place.field_of (.deref (.copy 1) (.generic 0)) 0 i
    let raw := [(0,⟨[],.move⟩),(1,⟨field fieldId,.write⟩),(1,⟨field source,.share 1⟩),(addr,⟨[],.write⟩)]
    let cells := {Rust.References.RegisterTypes.empty with
      contents := fun i _ => if i == addr then some (.behind :: field 1) else none}
    (Linear.reload frame cells [(1,1,pair)] q (get fieldId) 0 2 (get index) raw
        (some (addr,.non_null))).any fun step =>
      step.next.publishedName cells 2 2 [.behind] == (addr,.behind :: field 1) &&
      (step.next.store 1).links 2 [] == none && (step.next.put addr).links 2 [] == none

example : reloadThrough true 1 1 1 3 := by decide +kernel
example : !reloadThrough false 1 1 1 3 := by decide +kernel
example : !reloadThrough true 1 1 0 3 := by decide +kernel
example : !reloadThrough true 1 0 1 3 := by decide +kernel
example : !reloadThrough true 1 1 1 0 := by decide +kernel

open Rattle.Language in
private def productCheck (i j : Nat) (path : Path) (update : Option Path := none) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let array := Concrete.array_of (.array_of (.scalar .bool) 3) 2
    let p := Place.field_of (.field_of (.deref (.copy 1) (.generic 0)) 0 i) 0 j
    let read := Body.seq (.assign 2 (.load p)) (.seq (.return (.copy 2)) .skip)
    let code := if update.isSome then Body.seq (.store p (.constant .bool 1)) read else read
    let f : Rattle.Language.Function :=
      ⟨⟨1,[]⟩,[.generic 0],.bool,[.non_null,.bool],
        .seq (.with_storage 1 (.generic 0)
          (.seq (.store (.deref (.copy 1) (.generic 0)) (.copy 0)) code)) .skip⟩
    let s : Source := { projected [] 0 with
      reference := fun _ => none
      accesses := fun _ _ => some ((update.toList.map fun w => (0,⟨w,.write⟩)) ++ [(0,⟨path,.copy⟩)],[]) }
    Linear.check (Linked.frame image f [some array] (.scalar .bool)) s f

-- A nested load must be in bounds at each level and carry the exact
-- two source projections after the spill.
example : productCheck 1 2 (field 1 ++ field 2) := by decide +kernel
example : !productCheck 1 2 (field 2 ++ field 1) := by decide +kernel
example : !productCheck 1 3 (field 1 ++ field 3) := by decide +kernel
example : !productCheck 2 0 (field 2 ++ field 0) := by decide +kernel

-- A field store reestablishes the enclosing type for the next load.
example : productCheck 1 2 (field 1 ++ field 2) (some (field 1 ++ field 2)) := by decide +kernel
example : !productCheck 1 2 (field 1 ++ field 2) (some (field 2 ++ field 1)) := by decide +kernel

open Rattle.Language Rust.Storage.Linear in
private def canUpdate (i : Nat) (filled : Bool) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let parent := Concrete.array_of (.scalar .bool) 2
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[],.unit,[.unit,.non_null],.skip⟩
    let frame := Linked.frame image f [some parent] (.scalar .unit)
    let q := if filled then (start 0).spill 1 0 else start 0
    let p := Place.field_of (.deref (.copy 1) (.generic 0)) 0 i
    (Linear.partWriter frame .empty [(1,1,parent)] q p).isSome

example : canUpdate 1 true := by decide +kernel
example : !canUpdate 1 false := by decide +kernel
example : !canUpdate 2 true := by decide +kernel

-- A capture or variant path identifies a declared field, and writable
-- access must survive each dereference in the path.
private def fieldAccess (mutable : Bool) : Option Nat :=
  let kind := if mutable then Miri.MIR.Mutability.Mut else .Not
  let m := returning #[.ref kind 1,.aggregate (.closure 0 1 []) [2],.bool]
  pathTypeFor m true 3 0 [.behind,.left,.left]

example : fieldAccess true = some 2 := by decide +kernel
example : fieldAccess false = none := by decide +kernel
example : projectedField (.aggregate (.adt "Sum" [1,2]) [1,2,3]) 1 0 = some 2 := by decide +kernel
example : projectedField (.aggregate (.adt "Sum" [1,2]) [1,2,3]) 0 1 = none := by decide +kernel

private def framePaths := returning #[
  .aggregate (.frame 0 1 [⟨[0],none⟩]) [1,2,3], .bool, .ref .Not 1,
  .aggregate .option [4], .boxed 1, .array 1 3, .slice 1, .array 2 1]

private def storedArray (shared := false) : Rust.MIR.Function :=
  returning #[
    .ref (if shared then .Not else .Mut) 1,
    .aggregate (.frame 0 1 [⟨[0],none⟩]) [2,3,4], .bool, .ref .Mut 2,
    .aggregate .option [5], .array 6 2, .aggregate (.tuple 2) [2,3]]

private def storedPart := Rattle.Typing.Side.behind :: savedPath 1 0

example : ownedCapture storedArray 0 storedPart := by decide +kernel
example : ownedCapture storedArray 0 (storedPart ++ elementSlot 1 ++ field 1) := by decide +kernel
example : !ownedCapture (storedArray true) 0 storedPart := by decide +kernel
example : !ownedCapture storedArray 0 (.behind :: field 0) := by decide +kernel
example : !ownedCapture storedArray 0 (.behind :: field 2) := by decide +kernel
example : !ownedCapture storedArray 0 (storedPart ++ elementSlot 2) := by decide +kernel
example : !ownedCapture storedArray 0 (storedPart ++ elementSlot 1 ++ field 2) := by decide +kernel
example : !ownedCapture storedArray 0
    (storedPart ++ elementSlot 1 ++ field 1 ++ [.behind]) := by decide +kernel

-- The call result may be used to assemble a frame field. The field
-- write remains due. An ordinary visible local cannot be borrowed
-- as scratch space and a visible read cannot be skipped.
open Rust.Storage.Linear in
private def reportOutput (n : Nat) (events : Linear.Trace) :=
  let q := start n
  (Linear.bindOutput q 1 untracked .skip 1 (q.put 1) .skip events).map fun b =>
    (b.next.hidden 1,b.remaining.length)

example : reportOutput 1 [(0,⟨storedPart,.write⟩)] = some (true,1) := by decide +kernel
example : reportOutput 2 [(0,⟨storedPart,.write⟩)] = none := by decide +kernel
example : reportOutput 1 [(1,⟨[],.copy⟩)] = none := by decide +kernel
example : reportOutput 2 [(1,⟨[],.write⟩)] = some (false,0) := by decide +kernel

open Rattle.Language in
example : Scan.fixedJump 3 (.seq (.assign 5 (.operand (.copy 0)))
    (.seq (.assign 3 (.operand (.constant (.int .u32) 7))) .skip)) = some 7 := by decide +kernel
open Rattle.Language in
example : Scan.fixedJump 3 (.seq (.cond (.copy 0) .skip .skip)
    (.seq (.assign 3 (.operand (.constant (.int .u32) 7))) .skip)) = none := by decide +kernel

-- Rattle numbers the state word before all of the captured fields.
example : frameField 2 2 = 0 ∧ frameField 2 0 = 1 ∧ frameField 2 1 = 2 := by decide +kernel
example : pathType framePaths 5 0 (field 0) = some 1 := by decide +kernel
example : pathType framePaths 5 0 (field 1) = some 2 := by decide +kernel
example : pathType framePaths 10 0 (savedPath 1 0 ++ field 1) = some 1 := by decide +kernel
example : pathType framePaths 10 0 (savedPath 1 1) = none := by decide +kernel
example : savedPath 1 0 = field 2 ++ [.right] ++ field 0 := by decide +kernel
example : savedAt 1 1 (field 1 ++ [.right] ++ field 0) = none := by decide +kernel
example : savedAt 1 1 (field 2 ++ field 0) = none := by decide +kernel
example : pathType framePaths 10 0 ([.right,.right,.right] ++ field 0) = none := by decide +kernel
example : pathType framePaths 5 5 [.left] = some 1 := by decide +kernel
example : pathType framePaths 5 6 [.left] = some 1 := by decide +kernel
example : pathType framePaths 5 7 (elementSlot 1) = none := by decide +kernel
example : pathTypeFor framePaths true 5 7 (elementSlot 0 ++ [.behind]) = none := by decide +kernel

-- A fixed position into a slice backed by a home must still certify
-- the header, the complete element type and size, and the current index.
open Rattle.Language in
private def stackCursor (idx : Nat) (len := 2) (storage := 2) (wrong := false)
    (filled := true) (off := 0) (source := 0) (part := 0)
    (name : Path := [.behind,.left]) (checkObject := true) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[],.unit,[.non_null,.non_null,.usize,.non_null],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let homes : Rust.Storage.Homes :=
      [(3,3,.array_of (if wrong then .scalar (.int .u8) else .scalar .bool) storage)]
    let q : Storage.Linear.State := { Storage.Linear.start 3 with
      pending := [(1,source,field part)]
      filled := fun i => i == 3 && filled
      links := fun i p => match i,p with
        | 0,[(0,1)] => some (.lower .u64 len)
        | 1,[] => some (.address ⟨3,off,.deref (.copy 3) .bool⟩)
        | 2,[] => some (.number .u64 idx)
        | _,_ => none }
    let pos := Place.further (.deref (.copy 1) .bool) (.copy 2)
    (!checkObject || (Linear.objectAt frame .empty homes q 1 (.array_of (.scalar .bool) len)).isSome) &&
      (Linear.address frame .empty homes q pos 0 name).any fun got =>
        got.1.root == 3 && got.1.offset == idx

example : stackCursor 0 := by decide +kernel
example : stackCursor 1 (name := .behind :: elementSlot 1) := by decide +kernel
example : !stackCursor 1 (name := .behind :: elementSlot 0) := by decide +kernel
example : !stackCursor 2 := by decide +kernel
example : !stackCursor 0 (len := 3) := by decide +kernel
example : !stackCursor 0 (wrong := true) := by decide +kernel
example : !stackCursor 0 (filled := false) := by decide +kernel
example : !stackCursor 0 (off := 1) := by decide +kernel
example : !stackCursor 0 (source := 1) := by decide +kernel
example : !stackCursor 0 (part := 1) := by decide +kernel
-- A zero displacement preserves a live non-null pointer even when the
-- pointed-to object is uninitialised or has a different layout.
example : stackCursor 0 (filled := false) (checkObject := false) := by decide +kernel
example : stackCursor 0 (wrong := true) (checkObject := false) := by decide +kernel

-- The original place mentions a scratch register. Recover the member
-- from the allocation and displacement, including both array strides.
open Rattle.Language in
private def interiorMember (off : Nat) (published write : Bool) (cap := true)
    (view : Ty := .int .u32) : Bool :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let f : Rattle.Language.Function :=
      ⟨⟨0,[]⟩,[],.unit,[.non_null,.non_null,.usize,.non_null],.skip⟩
    let frame := Linked.frame image f [] (.scalar .unit)
    let parent : Concrete := .array_of (.array_of (.scalar (.int .u32)) 2) 3
    let homes : Rust.Storage.Homes := if published then [] else [(3,3,parent)]
    let args := {References.RegisterTypes.empty with
      returns := fun fn => if published && fn.id == 9 then .readable parent cap else .value}
    let q : Storage.Linear.State := { Storage.Linear.start 4 with
      filled := fun i => i == 3 && !published
      links := fun i p => match i,p with
        | 1,[] => some (.address ⟨3,off,.deref (.copy 1) (.int .u32)⟩)
        | 3,[] => if published then some (.returned 9 3) else none
        | _,_ => none }
    let p := Place.deref (.copy 1) view
    if write then (Linear.writer frame args homes q p).isSome
    else (Linear.cell frame args homes q p).isSome

example : interiorMember 12 false false := by decide +kernel
example : interiorMember 12 false true := by decide +kernel
example : interiorMember 20 true true := by decide +kernel
example : interiorMember 12 true false false := by decide +kernel
example : !interiorMember 12 true true false := by decide +kernel
example : interiorMember 12 false true (view := .int .i32) := by decide +kernel
example : !interiorMember 12 true true (view := .int .i32) := by decide +kernel
example : !interiorMember 12 false true (view := .bool) := by decide +kernel
example : !interiorMember 24 true false := by decide +kernel
example : !interiorMember 11 false true := by decide +kernel

open Rust.Storage.Linear in
example : (Link.lower .u64 2).accepts (some (.lower .u64 3)) := by decide +kernel
open Rust.Storage.Linear in
example : (Link.lower .u64 2).accepts (some (.number .u64 3)) := by decide +kernel
open Rust.Storage.Linear in
example : !(Link.lower .u64 2).accepts (some (.lower .u64 1)) := by decide +kernel
open Rust.Storage.Linear in
example : !(Link.lower .u64 2).accepts (some (.number .u32 3)) := by decide +kernel

-- A move from a fixed array index leaves the other indices intact.
-- If there is any dynamic index, retain the overlapping representation.
private def indexedArray (dynamic : Bool) :=
  let f := returning #[.bool,.array 0 2,.int .usize]
  let st := Miri.MIR.StatementKind.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨1,#[.Index 2]⟩) .Yes)
  let ops := if dynamic then #[Miri.MIR.Statement.mk ⟨⟨0⟩,0⟩ st] else #[]
  let blocks : Array Miri.MIR.BasicBlock := #[⟨ops,⟨⟨⟨0⟩,0⟩,.Return⟩,false⟩]
  {f with body := {f.body with locals := #[0,1,2],argumentCount := 2,basicBlocks := blocks}}

private def atIndex (dynamic : Bool) (i : Nat) :=
  visitPlace (indexedArray dynamic) .whole ⟨1,#[.ConstantIndex i 2 false]⟩ .move

open Rattle.Language in
private def groupedLoad (off len : Nat) (elem : Concrete := .scalar .bool) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let arr := Concrete.array_of (.scalar .bool) 3
    let src : Storage.PartOf (Linked.declarations image) arr .value 0 arr .value := .refl
    (Products.rebase src off (.array_of elem len)).isSome

example : groupedLoad 1 2 := by decide +kernel
example : groupedLoad 3 0 := by decide +kernel
example : !groupedLoad 2 2 := by decide +kernel
example : !groupedLoad 1 2 (.scalar (.int .u8)) := by decide +kernel

private def arrayCleanup (path : Path) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    (Linear.component (Linked.declarations image) path.length (.array_of (.scalar .bool) 2) path).isSome

example : arrayCleanup (elementSlot 1) := by decide +kernel
example : !arrayCleanup (elementSlot 2) := by decide +kernel
example : !arrayCleanup (elementSlot 0 ++ field 1) := by decide +kernel

open Rattle.Language Rust.Storage.Linear in
private def issueRange (first off len : Nat) (owner := 0) :=
  (Rust.translate #[returning #[.unit]]).toOption.any fun image =>
    let parent := Concrete.array_of (.scalar .bool) 4
    let sub := Concrete.array_of (.scalar .bool) len
    let f : Rattle.Language.Function := ⟨⟨1,[]⟩,[.non_null],.unit,[.raw_pointer,.non_null],.skip⟩
    let frame := Linked.frame image f [some parent,some sub] (.scalar .unit)
    let q := (start 1).displace 1 0 [.behind] ⟨0,0,.deref (.copy 0) (.generic 0)⟩ off
    let target := Place.deref (.copy 1) (.generic 1)
    let raw := elementAccesses owner [.behind] first 2 (.lend 4) ++ [(2,⟨[],.write⟩)]
    (Linear.issueArgs frame [] q ⟨0,off,target⟩ target 0 [.behind] (.scalar .non_null) raw).isSome

example : issueRange 1 1 2 := by decide +kernel
example : !issueRange 1 2 2 := by decide +kernel
example : !issueRange 3 3 2 := by decide +kernel
example : !issueRange 1 1 1 := by decide +kernel
example : !issueRange 1 1 2 3 := by decide +kernel

private def rangeMove (dynamic : Bool) (lo hi : Nat) :=
  visitPlace (indexedArray dynamic) .whole ⟨1,#[.Subslice lo hi false]⟩ .move

example : visitPlace (indexedArray false) .whole ⟨1,#[.Subslice 0 2 false]⟩ (.share 3) =
    some [(0,⟨elementSlot 0,.share 3⟩),(0,⟨elementSlot 1,.share 3⟩)] := by decide +kernel
example : visitPlace (indexedArray true) .whole ⟨1,#[.Subslice 0 2 false]⟩ (.share 3) =
    some [(0,⟨[],.share 3⟩)] := by decide +kernel
example : Linear.elementStart [] [(0,⟨elementSlot 2,.share 3⟩)] 0 0 = 2 := by decide +kernel

example : visitPlace (indexedArray false) .whole ⟨1,#[.Subslice 0 2 false]⟩ .destroy =
    some [(0,⟨elementSlot 0,.destroy⟩),(0,⟨elementSlot 1,.destroy⟩)] := by decide +kernel
example : rangeMove false 1 2 = some [(0,⟨elementSlot 1,.move⟩)] := by decide +kernel
example : rangeMove false 0 2 = some [(0,⟨elementSlot 0,.move⟩),
    (0,⟨elementSlot 1,.move⟩)] := by decide +kernel
example : rangeMove false 1 1 = some [] := by decide +kernel
example : rangeMove false 1 3 = none := by decide +kernel
example : rangeMove true 1 2 = some [(0,⟨[],.move⟩)] := by decide +kernel

example : atIndex false 0 = some [(0,⟨elementSlot 0,.move⟩)] := by decide +kernel
example : atIndex false 1 = some [(0,⟨elementSlot 1,.move⟩)] := by decide +kernel
example : atIndex true 1 = some [(0,⟨[.left],.move⟩)] := by decide +kernel
example : pathType framePaths 5 5 (elementSlot 2) = some 1 := by decide +kernel
example : pathType framePaths 5 5 (elementSlot 3) = none := by decide +kernel

private def actions (v : Miri.MIR.Rvalue) : Option (List Access) :=
  Projection.readAt (returning #[.aggregate .option [1], .ref .Mut 2, .bool])
    (fun _ a => some [a]) 0 (.Assign ⟨1,#[]⟩ v)

example : actions (.Discriminant ⟨0,#[]⟩) = some [.inspect,.write] := by decide +kernel
example : actions (.Use (.Copy ⟨0,#[]⟩) .No) = some [.copy,.write] := by decide +kernel
open Miri.MIR in
private def rawActions (base : Rust.MIR.Ty) (kind : RawPtrKind) (elem : Rust.MIR.Ty := .bool) :
    Option (List Access) :=
  let dest := if kind == .Mut then Mutability.Mut else .Not
  let f := returning #[.raw dest 2,base,elem,.bool]
  let m := {f with body := {f.body with argumentCount := 1, locals := #[0,1]}}
  Projection.readAt m (fun _ a => some [a]) 0 (.Assign ⟨0,#[]⟩ (.RawPtr kind ⟨1,#[.Deref]⟩))

example : rawActions (.ref .Mut 2) .Const = some [.inspect,.write] := by decide +kernel
example : rawActions (.ref .Mut 2) .Mut = some [.inspect,.write] := by decide +kernel
example : rawActions (.raw .Mut 2) .Const = some [.copy,.write] := by decide +kernel
example : rawActions (.raw .Mut 2) .Mut = some [.copy,.write] := by decide +kernel
example : rawActions (.raw .Mut 2) .FakeForPtrMetadata = some [.inspect,.write] := by decide +kernel

example : rawActions (.ref .Mut 2) .FakeForPtrMetadata (.slice 3) = some [.header,.write] :=
  by decide +kernel
example : rawActions (.ref .Not 2) .FakeForPtrMetadata (.slice 3) = some [.header,.write] :=
  by decide +kernel
example : rawActions (.ref .Not 2) .Const (.slice 3) = some [.inspect,.write] := by decide +kernel
example : rawActions (.ref .Mut 2) .FakeForPtrMetadata = some [.inspect,.write] := by decide +kernel

-- Cost is charged for each visit to the join. A cycle cannot be
-- discharged by the finite tree checker.
private def diamond : Rust.Borrow.Places.Graph Rust.Borrow.Places.Event
  | 0 => some ([],[1,2])
  | 1 | 2 => some ([],[3])
  | 3 => some ([],[])
  | _ => none
example : Scan.fitsTree diamond 5 := by decide +kernel
example : !Scan.fitsTree diamond 4 := by decide +kernel
example : !Scan.fitsTree (fun _ => some ([],[0])) 8 := by decide +kernel

private def choices (last : Access) : Rust.Borrow.Places.Graph Rust.Borrow.Places.Event
  | 0 => some ([],[1,2])
  | 1 => some ([(0,⟨[],.copy⟩)],[])
  | 2 => some ([(0,⟨[],last⟩)],[])
  | _ => none

example : SameTrace (choices .copy) 0 [(0,⟨[],.copy⟩)] := Linear.trace_sound (by decide +kernel)
example : Linear.trace (choices .move) = none := by decide +kernel
example : Linear.trace diamond = none := by decide +kernel
example : Linear.trace (fun _ => some ([],[0])) = none := by decide +kernel

end Tests.JudgmentScan
