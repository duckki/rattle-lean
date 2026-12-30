-- Local: Check interference between aliases of external storage.
import Rust.Proofs.Coverage.GraphReplay
import Rust.Proofs.Coverage.SourceRows

namespace Tests.StorageAliases
open Rust.Coverage Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places Rattle.Typing
open Rust.Translation

-- A driver that supplies the access rows still uses the original
-- storage contract. No cache can split the aliases.
example (s : Source) (rows : SourceRows.Table) (p : Modes) (out : OutlivesResult)
    (f : Rattle.Language.Function) :
    (SourceRows.bind rows s p out f).storageGroups = s.storageGroups := rfl

private def modes : Modes := fun _ _ => {copyable := true,writable := true}
private def target : Rattle.Language.Function :=
  ⟨⟨0,[]⟩,[.non_null,.non_null],.non_null,[.non_null,.non_null],.skip⟩

-- The alias use is in a successor block. The child is used afterwards
-- so ending its loan before the access cannot justify the store.
private def check (reverse exclusive release : Bool) (operation : Nat → Step)
    (paths : Option FlowCheck.Names.Buckets := none) :=
  let i := if reverse then 1 else 0
  let j := if reverse then 0 else 1
  let first : List Step := [.borrow ⟨i,3,7,field 1,exclusive⟩]
  let later : List Step := [.read 3 [.behind] false,.finish i 7]
  let second := if release then later ++ [operation j] else operation j :: later
  let plan : LoanPaths.Plan := [(0,first),(1,second)]
  let src : Source := {
    accesses := fun _ k => (plan.lookup k).map (fun xs => (xs.flatMap Step.source,if k == 0 then [1] else []))
    returnsAt := fun _ => false
    routes := fun k => (plan.lookup k).map (routing · 0)
    permissions := permissions modes
    reference := fun k => if k == 3 then some exclusive else none
    storageGroups := [[(0,field 1),(1,field 1)]]
    outlivesResult := fun _ => False}
  let guide : FlowCheck.Replay.Guide := {steps := [([(1,[])],none),([],none)],paths}
  ((LoanPaths.confirm src target modes rfl 4 plan).isSome,
   (FlowCheck.Replay.tests src target modes plan [] guide).all id)

example : ∀ reverse exclusive release : Bool,
    check reverse exclusive release (fun j => .write j (field 1)) = (release,release) := by
  decide +kernel

example : ∀ reverse exclusive : Bool,
    check reverse exclusive false (fun j => .read j (field 1) false) = (!exclusive,!exclusive) := by
  decide +kernel

-- Missing and misrouted paths must fail even when the schedule is
-- otherwise valid. An extra unobserved slot does not hide a conflict.
private def indexed (release : Bool) (tree : FlowCheck.Names.Buckets) :=
  (check false true release (fun j => .write j (field 1)) (some tree)).2

private def slots := [(0,field 1),(0,[]),(1,field 1),(3,[]),(3,[Side.behind]),(9,[])]

example : indexed true (.leaf slots) := by decide +kernel
example : !indexed false (.leaf slots) := by decide +kernel
example : !indexed true (.leaf slots.tail) := by decide +kernel
example : !indexed true (.split 0 (.leaf []) (.leaf slots)) := by decide +kernel

-- Reading the other pointer itself does not dereference it.
example : ∀ reverse : Bool,
    check reverse true false (fun j => .read j (field 0) false) = (true,true) := by
  decide +kernel

-- Disjoint fields on the same register can also contain aliases.
-- The single-binding exemption must not apply to a second payload.
example : !compatibleAccess [(0,field 0),(0,field 1)]
    ⟨⟨0,3,7,field 0,false⟩,false⟩ (0,⟨field 1,.write⟩) := by decide +kernel

private def reservation (activateFirst write : Bool) :=
  let a : Loan := ⟨0,3,7,field 1,true⟩
  let use := if write then Step.write 1 (field 1) else Step.read 1 (field 1) false
  let steps : List Step := [.reserve a] ++ (if activateFirst then [.activate a,use] else [use,.activate a]) ++
    [.read 3 [.behind] false,.finish 0 7]
  let src : Source := {
    accesses := fun _ i => if i == 0 then some (steps.flatMap Step.source,[]) else none
    returnsAt := fun _ => false
    routes := fun i => if i == 0 then some (routing steps 0) else none
    permissions := permissions modes
    reference := fun i => if i == 3 then some true else none
    storageGroups := [[(0,field 1),(1,field 1)]]
    outlivesResult := fun _ => False}
  (LoanPaths.confirm src target modes rfl 4 [(0,steps)]).isSome

example : ∀ early write : Bool, reservation early write = (!early && !write) := by decide +kernel

-- When an alias conflicts, a proposed end is checked before the use.
-- A use of the child after such an end must still be rejected.
private def scheduled (late : Bool) :=
  let read := Step.read 3 [.behind] false
  let write := Step.write 1 (field 1)
  let first := Step.borrow ⟨0,3,7,field 1,true⟩
  let steps := if late then [first,write,read] else [first,read,write]
  let src : Source := {
    accesses := fun _ i => if i == 0 then some (steps.flatMap Step.source,[]) else none
    returnsAt := fun _ => false
    routes := fun i => if i == 0 then some (routing steps 0) else none
    permissions := permissions modes
    reference := fun i => if i == 3 then some true else none
    storageGroups := [[(0,field 1),(1,field 1)]]
    outlivesResult := fun _ => False}
  let proposal := (LoanPaths.schedule src.storageGroups [] steps).2
  (LoanPaths.confirm src target modes rfl 4 [(0,proposal)]).isSome

example : scheduled false := by decide +kernel
example : !scheduled true := by decide +kernel

open Miri.MIR in
private def projected (other : Nat) (offset : Nat) (ordinary : Bool) :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let bind := fun i id delta =>
    let op : Operand := .Constant ⟨⟨0⟩,none,.Val (.Scalar (.Ptr (.Allocation id delta false false))) 1⟩
    Statement.mk info (.Assign ⟨i,#[]⟩ (.Use op .Yes))
  let loan := Statement.mk info (.Assign ⟨2,#[]⟩ (.Ref .Erased .Shared ⟨1,#[.Deref]⟩))
  let write := Statement.mk info (.Assign ⟨3,#[.Deref]⟩ (.Use (.Copy ⟨0,#[]⟩) .No))
  let copy := Statement.mk info (.Assign ⟨3,#[]⟩ (.Use (.Copy ⟨1,#[]⟩) .No))
  let code := #[bind 1 11 0,bind 3 other offset,loan] ++ (if ordinary then #[copy] else #[]) ++ #[write]
  let m : Rust.MIR.Function := ⟨"external",0,#[.bool,.raw .Mut 0,.ref .Not 0],
    ⟨.Runtime .Optimized,0,none,#[0,1,2,1],#[⟨code,⟨info,.Return⟩,false⟩]⟩,#[]⟩
  cellGroups m

-- Allocation indices alone never prove disjointness. Nonzero offsets
-- and ordinary assignments cannot establish a stable base.
example : projected 11 0 false = [[(3,field 1),(1,field 1)]] := by decide +kernel
example : projected 12 0 false = projected 11 0 false := by decide +kernel
example : projected 11 1 false = [] := by decide +kernel
example : projected 11 0 true = [] := by decide +kernel

-- Retiring one owned field must neither revive its moved contents nor
-- retire a sibling. No retirement may bypass a loan or a dereference.
private def retires (xs : List Step) :=
  let src : Source := {
    accesses := fun _ i => if i == 0 then some (xs.flatMap Step.source,[]) else none
    returnsAt := fun _ => false
    routes := fun i => if i == 0 then some (routing xs 0) else none
    permissions := permissions modes
    reference := fun i => if i == 3 then some false else none
    outlivesResult := fun _ => False}
  (LoanPaths.confirm src target modes rfl 4 [(0,xs)]).isSome

example : retires [.read 0 (field 0 ++ field 1) true, .deinit 0 (field 0), .read 0 (field 1) false] :=
  by decide +kernel
example : !retires [.deinit 0 (field 0), .read 0 (field 0 ++ field 1) false] := by decide +kernel
example : !retires [.deinit 0 (field 0), .read 0 [] false] := by decide +kernel
example : retires [.deinit 0 (field 0), .write 0 (field 0), .read 0 [] false] := by decide +kernel
example : !retires [.deinit 0 [.behind]] := by decide +kernel
example : !retires [.borrow ⟨0,3,7,field 0,false⟩, .deinit 0 (field 0)] := by decide +kernel
example : retires [.borrow ⟨0,3,7,field 0,false⟩, .finish 0 7, .deinit 0 (field 0)] := by decide +kernel

example : retires [.borrow ⟨0,3,7,field 1,false⟩, .deinit 0 (field 0), .read 3 [.behind] false,
    .finish 0 7] := by decide +kernel
example : !retires [.borrow ⟨0,3,7,field 0,false⟩, .deinit 0 (field 0 ++ field 1)] := by decide +kernel
example : !retires [.borrow ⟨0,3,7,field 1 ++ field 0,false⟩, .deinit 0 (field 1)] := by decide +kernel
example : !retires [.borrow ⟨0,3,7,field 1,false⟩, .deinit 0] := by decide +kernel
example : !retires [.borrowParts ⟨0,3,7,field 1,false⟩ (field 0) [],
    .deinit 0 (field 0)] := by decide +kernel

-- Row 1 moves an input. Row 2 leaves it intact. A single witness at
-- their join is enough only when no later row can inspect that input.
private def merge (read : Bool) (future : Option FlowCheck.Future) :=
  let plan : LoanPaths.Plan := [(0,[]),(1,[.read 0 [] true]),(2,[]),
    (3,if read then [.read 0 [] false] else [])]
  let succ := fun k : Nat => if k == 0 then [1,2] else if k == 3 then [] else [3]
  let src : Source := {
    accesses := fun _ k => (plan.lookup k).map (fun xs => (xs.flatMap Step.source,succ k))
    returnsAt := fun _ => false
    routes := fun k => (plan.lookup k).map (routing · 0)
    permissions := permissions modes
    reference := fun _ => none
    outlivesResult := fun _ => False}
  let guide : FlowCheck.Replay.Guide := {
    steps := [([(1,[]),(2,[])],none),([(3,[])],none),([],none),([(3,[0])],none)]
    live := [(0,[0]),(1,[0]),(2,[0]),(3,[0])]
    future}
  (FlowCheck.Replay.tests src target modes plan [] guide).all id

private def demands : FlowCheck.Future := .node 0 1 .empty (.node 1 1 .empty .empty)

example : merge false (some demands) := by decide +kernel
example : !merge false none := by decide +kernel
example : !merge true (some demands) := by decide +kernel
example : !merge false (some (.node 1 1 .empty .empty)) := by decide +kernel

-- A back edge to a demanding row and a scheduled loan end both
-- require the local even when there is no corresponding source read.
private def names : FlowCheck.Names :=
  {FlowCheck.Names.index [(0,[])] 0 with future := some demands}

example : !names.check 3 [] [1] := by decide +kernel
example : !names.check 3 [.finish 0 7] [] := by decide +kernel
example : names.check 1 [.finish 0 7] [0] := by decide +kernel

end Tests.StorageAliases
