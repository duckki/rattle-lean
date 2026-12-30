-- Local: A checked Rust 1.100.1 loop updating and returning a reference through &mut.
import Rust.Proofs.BorrowSafety.Origins
import Rust.Proofs.BorrowSafety.Routes
import Rust.Proofs.Coverage.LinkedCrate
import Rust.Proofs.Coverage.OriginTransfers

namespace Tests.Rust.StoreLoop
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places Rust.Coverage
open Rust.Translation Miri.MIR
open Rattle.Typing (Side)
set_option maxHeartbeats 2500000

private def block (term : TerminatorKind) (stmts : Array Statement := #[]) : BasicBlock :=
  ⟨stmts,⟨⟨⟨0⟩,0⟩,term⟩,false⟩

private def assign (dst src : Place) : Statement :=
  ⟨⟨⟨0⟩,0⟩,.Assign dst (.Use (.Copy src) .Yes)⟩

def mir : Rust.MIR.Function :=
  let target : Place := ⟨1,#[.Deref]⟩
  ⟨
    "ref_store",
    0,
    #[.bool,.ref .Not 0,.ref .Mut 1],
    ⟨
      .Runtime .Optimized,
      3,
      none,
      #[1,2,0,1],
      #[
        block (.Goto 1 #[]),
        block (.SwitchInt (.Copy ⟨2,#[]⟩) ⟨#[.Case 0 3],2⟩),
        block (.Goto 1 #[]) #[assign target ⟨3,#[]⟩],
        block .Return #[assign ⟨0,#[]⟩ target]
      ]
    ⟩,
    #[]
  ⟩

private def cell : Slot := (0,[.behind])
private def value : Slot := (2,[])
private def result : Slot := (3,[])
private def copyRef (a b : Slot) : Route := ⟨[⟨a,false⟩],b,[(a,b)],[],[],[],none⟩
private def store := copyRef value cell
private def load := copyRef cell result

def facts (region : Option Nat) (_ : Nat) : BorrowEvidence where
  permissions i p := ⟨i = 1 ∨ i = 2 ∨ (i,p) = cell,(i,p) = cell⟩
  outlives i := i = 0 ∨ i = 2
  info := {regions := {region := fun s => if s = value then some 0 else region}}

private def src := (facts (some 0) 0).source #[mir] 0

private def fn :=
  {
    (linkedFunction #[mir] 0).get (by decide +kernel) with
      parameters := [.non_null,.bool,.non_null]
  }

private def graph : Graph Step
  | 0 => some ([],[1])
  | 1 => some ([.read 1 [] false],[3,2])
  | 2 => some ([.route store],[1])
  | 3 => some ([.route load,.giveBack 3],[])
  | _ => none

private theorem matched : Matches src fn graph := by
  refine ⟨fun b => b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3,.inl rfl,?_⟩
  rintro _ (rfl|rfl|rfl|rfl)
  · exact ⟨[],[1],rfl,by decide +kernel,by simp,by simp,by simp,rfl,by simp⟩
  · refine ⟨[.read 1 [] false],[3,2],rfl,by decide +kernel,by simp,?_,by simp,rfl,by simp⟩
    intro i u h
    simp [Step.events] at h
    rw [h.1]
    decide +kernel
  · refine ⟨[.route store],[1],rfl,by decide +kernel,by simp,?_,by simp,rfl,by simp⟩
    intro i u h
    simp [Step.events,store,copyRef,Route.events,Input.event,value,cell] at h
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide +kernel
  · refine ⟨[.route load,.giveBack 3],[],rfl,by decide +kernel,by simp,?_,by simp,
      by decide +kernel,fun _ _ => rfl⟩
    intro i u h
    simp [Step.events,load,copyRef,Route.events,Input.event,cell,result] at h
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide +kernel

private def input (s : Slot) : Origin := ⟨some (.input s),[],true⟩

-- The old reference and the newly stored reference have different
-- roots. The loop preserves the disjunction without forgetting either.
private structure Inv (s : Point) : Prop where
  locals : s.locals = (entry src fn).locals
  ptr : s.env.lookup (0,[]) = some (input (0,[]))
  arg : s.env.lookup value = some (input value)
  held : ∃ root, (root = cell ∨ root = value) ∧ s.env.lookup cell = some (input root)
  present : s.env.absent cell = false
  supplied : s.env.absent value = false
  cellBounds : s.env.lenders cell src.kind = []
  valueBounds : s.env.lenders value src.kind = []
  running : s.env.scope.isSome = true

private theorem running {env x} (open_ : env.scope.isSome = true)
    (ok : AllowedAt src fn.parameters.length env x) : Flow.Allowed src fn env x :=
  joint_of_open open_ ok (by intro k a _ group mem; cases mem)

private theorem ready (e : Environment) (s : Slot) : Ready e (input s) :=
  ⟨rfl,by simp [input]⟩

private theorem ptr {s : Point} (h : Inv s) (exclusive : Bool)
    : Via src s.env 0 exclusive :=
  ⟨_,true,h.ptr,ready _ _,rfl,fun _ => rfl⟩

private theorem store_ok {s : Point} (h : Inv s) : CanRoute src s.env store := by
  refine ⟨
    ?_,
    .inr ⟨⟨ptr h true,trivial⟩,?_⟩,
    .inl (by decide),?_,?_,
    by simp [store,copyRef]
  ⟩
  · intro op mem
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨trivial,?_⟩
    intro item hi
    change item ∈ [(value,false)] at hi
    obtain rfl := List.mem_singleton.mp hi
    rw [Environment.inactive_of_lookup h.arg,h.supplied]
    exact ⟨⟨_,false,h.arg,ready _ _,rfl,id⟩,fun _ _ => rfl⟩
  · intro _
    right; right
    constructor
    · intro o ho
      change o ∈ [(0,[])].filterMap s.env.lookup at ho
      simp [h.ptr] at ho
      subst o
      exact .inl ⟨rfl,rfl⟩
    · intro a b link _
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp link)
      exact ⟨_,h.arg,.inl rfl,.inl rfl⟩
  · intro item hi
    change item ∈ [(cell,false)] at hi
    obtain rfl := List.mem_singleton.mp hi
    exact ⟨_,.head _⟩
  · intro a b link
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp link)
    refine ⟨⟨_,.head _,by decide⟩,by decide,?_⟩
    rw [Environment.inactive_of_lookup h.arg,h.supplied]
    exact ⟨_,false,h.arg,ready _ _,rfl,rfl,by rw [WithinRegion,h.valueBounds]; exact ⟨0,rfl,.refl _⟩,by simp⟩

private theorem returned {s : Point} (h : Inv s)
    : Follows src fn s.env [.route load,.giveBack 3] := by
  obtain ⟨root,which,get⟩ := h.held
  have named : src.regions.region root = some 0 := by rcases which with rfl|rfl <;> rfl
  refine ⟨
    running h.running ⟨?_,.inl (by decide),.inl (by decide),?_,?_,by simp [load,copyRef]⟩,
    running h.running ⟨rfl,?_⟩,
    trivial
  ⟩
  · intro op mem
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨⟨ptr h false,trivial⟩,?_⟩
    intro item hi
    change item ∈ [(cell,false)] at hi
    obtain rfl := List.mem_singleton.mp hi
    rw [Environment.inactive_of_lookup get,h.present]
    exact ⟨⟨_,false,get,ready _ _,rfl,id⟩,fun _ _ => rfl⟩
  · intro item hi
    change item ∈ [(result,false)] at hi
    obtain rfl := List.mem_singleton.mp hi
    exact ⟨_,.head _⟩
  · intro a b link
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp link)
    refine ⟨⟨_,.head _,by decide⟩,by decide,?_⟩
    rw [Environment.inactive_of_lookup get,h.present]
    exact ⟨_,false,get,ready _ _,rfl,rfl,by rw [WithinRegion,h.cellBounds]; exact ⟨0,named,.refl _⟩,by simp⟩
  · intro p m kind
    cases p
    case cons => contradiction
    refine ⟨input root,.input root,?_,ready _ _,rfl,?_,?_,?_⟩
    · change (joinedOrigin s.env load cell result).map id = _
      rw [joinedOrigin,get]
      rfl
    · rcases which with rfl|rfl <;> decide
    · rcases which with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
    · have noBounds : (Flow.update s.env (.route load)).lenders (3,[]) src.kind = [] := h.cellBounds
      rw [WithinRegion,noBounds]
      exact ⟨0,named,.refl _⟩

private theorem back {s : Point} (h : Inv s) : Inv (s.after [.route store]) := by
  have unchanged : view s.env store.dest value = value := by
    have noParents : owners s.env 0 = [] := by simp [owners,Environment.origins,h.ptr,input]
    simp [view,store,copyRef,cell,noParents]
  refine ⟨
    ?_,
    by
      change (s.env.lookup (0,[])).map id = _
      rw [h.ptr]
      rfl,
    by
      change ((route s.env store).lookup (view s.env store.dest value)).map id = _
      rw [unchanged, Option.map_id]
      exact h.arg,
    ⟨value,.inr rfl,by
      change (joinedOrigin s.env store value cell).map id = _
      rw [joinedOrigin,h.arg]
      rfl⟩,
    (Environment.inactive_of_lookup h.arg).trans h.supplied,
    by
      change (route s.env store).absent (view s.env store.dest value) = _
      rw [unchanged]
      exact h.supplied,
    h.valueBounds,
    by
      change (route s.env store).lenders (view s.env store.dest value) src.kind = _
      rw [unchanged]
      exact h.valueBounds,
    h.running
  ⟩
  simp only [Point.after,h.locals]
  funext i
  match i with
  | 0 =>
      change some (advance (fun _ => available) ⟨[.behind],.write⟩) = some (fun _ => available)
      apply congrArg some
      funext q
      simp [advance]
  | 1 | 2 | _ + 3 => rfl

private theorem branch {s : Point} (h : Inv s) : Inv (s.after [.read 1 [] false]) := by
  refine ⟨?_,h.ptr,h.arg,h.held,h.present,h.supplied,h.cellBounds,h.valueBounds,h.running⟩
  simp only [Point.after,h.locals]
  funext i
  match i with
  | 0 | 1 | _ + 2 => rfl

private theorem blocks : InductiveBlocks src fn graph (fun b s => b < 4 ∧ Inv s) := by
  refine ⟨⟨by decide,rfl,rfl,rfl,⟨cell,.inl rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  rintro b s ⟨hb,h⟩
  have cases4 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases cases4 with rfl|rfl|rfl|rfl
  · refine ⟨[],[1],rfl,⟨trivial,?_⟩,?_⟩
    · intro i _
      rw [h.locals]
      match i with
      | 0 | 1 | 2 | _ + 3 => trivial
    · intro j hj
      obtain rfl := List.mem_singleton.mp hj
      exact ⟨by decide,h⟩
  · refine ⟨[.read 1 [] false],[3,2],rfl,⟨⟨running h.running ⟨rfl,trivial⟩,trivial⟩,?_⟩,?_⟩
    · intro i _
      rw [h.locals]
      match i with
      | 1 => exact ⟨⟨.inl rfl,by simp⟩,initial_allowed _,trivial⟩
      | 0 | 2 | _ + 3 => trivial
    · intro j hj
      refine ⟨?_,branch h⟩
      simp at hj
      omega
  · refine ⟨[.route store],[1],rfl,⟨⟨running h.running (store_ok h),trivial⟩,?_⟩,?_⟩
    · intro i _
      rw [h.locals]
      match i with
      | 0 => exact ⟨⟨rfl,by simp⟩,initial_allowed _,trivial⟩
      | 2 => exact ⟨⟨.inr (.inl rfl),by intro h; contradiction⟩,initial_allowed _,trivial⟩
      | 1 | _ + 3 => trivial
    · intro j hj
      obtain rfl := List.mem_singleton.mp hj
      exact ⟨by decide,back h⟩
  · refine ⟨[.route load,.giveBack 3],[],rfl,⟨returned h,?_⟩,by simp⟩
    intro i _
    rw [h.locals]
    match i with
    | 0 => exact ⟨⟨.inr (.inr rfl),by intro h; contradiction⟩,initial_allowed _,trivial⟩
    | 3 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | 1 | 2 | _ + 4 => trivial

theorem covered : LinkedCrateCoverage #[mir] (facts (some 0)) := by
  refine ⟨by decide +kernel,?_⟩
  intro i hi
  obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  exact ⟨fn,by decide +kernel,borrow_safe_iff_certified.mpr ⟨graph,matched,_,blocks⟩⟩

-- The loop can exit immediately. Checking only that path would miss
-- the first store, which is reached after a single copy of the test.
private theorem required {region : Option Nat}
    (h : LinkedCrateCoverage #[mir] (facts region))
    : region = some 0 := by
  obtain ⟨f,eq,safe⟩ := h.2 0 (by decide)
  have lowered : linkedFunction #[mir] 0 = some fn := by decide +kernel
  cases Option.some.inj (eq.symm.trans lowered)
  let source := (facts region 0).source #[mir] 0
  have row (b : Nat) : source.accesses fn b = sourceEvents mir (facts region 0).info b := by
    unfold source BorrowEvidence.source Projection.bind
    rw [lowered]
    simp [BorrowEvidence.project,facts,guard]
  have path : Reaches (source.accesses fn) 2 [(1,⟨[],.copy⟩)] :=
    .edge (i := 1) (prior := []) (xs := [(1,⟨[],.copy⟩)]) (next := [3,2])
      (.edge (prior := []) (xs := []) (next := [1]) .entry
        (by rw [row]; rfl) (by decide))
      (by rw [row]; rfl) (by decide)
  obtain ⟨xs,_,before,_,prefixEq,flow,ok⟩ :=
    reachable_route source fn safe 2 _ path [(0,store)] rfl 0 store (.head _)
  have same := copies_preserve_origins source fn before flow (by
    rw [prefixEq]
    simp)
  rw [same] at ok
  rcases store_lifetime source _ store ok (by decide) rfl value cell (.head _) rfl with
    ⟨k,_,receiver,_⟩ | enclosed | ⟨o,get,_,origin⟩
  · cases receiver
  · exact False.elim (List.not_mem_nil enclosed.1)
  have supplied : (Flow.initial source fn).lookup value = some (input value) := rfl
  cases Option.some.inj (supplied.symm.trans get)
  obtain ⟨root,fromRoot,_,lifetime⟩ := origin
  obtain rfl : Root.input value = root := Option.some.inj fromRoot
  rcases lifetime value ⟨rfl,List.Subset.refl _⟩ with ⟨impossible,_⟩ | ⟨a,b,name,dest,bound⟩
  · exact False.elim (List.not_mem_nil impossible)
  have noBounds : ∀ {x y}, Outlives source.regions x y → x = y := by
    intro x y rel
    induction rel with
    | refl => rfl
    | declared impossible => exact False.elim impossible
    | trans _ _ left right => exact left.trans right
  exact dest.trans
    (congrArg some ((noBounds bound).symm.trans (Option.some.inj name).symm))

theorem missing_region : ¬ LinkedCrateCoverage #[mir] (facts none) :=
  fun h => nomatch required h

-- The destination has a named lifetime. The replacement has a distinct
-- lifetime with no outlives edge, as in the short variant of ref_store.rs.
theorem too_short : ¬ LinkedCrateCoverage #[mir] (facts (some 1)) := by
  intro h
  have bad := required h
  contradiction

end Tests.Rust.StoreLoop

namespace Tests.Rust.StoreLoop
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places Rust.Coverage
open Rust.Translation Miri.MIR
set_option maxHeartbeats 3000000

-- Two mutable reborrows of the cell, followed by *child = replacement.
-- Only the replacement's lifetime may escape. A stale parent view
-- would therefore fail the final return check.
private def nested : Rust.MIR.Function :=
  let take (src dst : Nat) : Statement :=
    ⟨⟨⟨0⟩,0⟩,.Assign ⟨dst,#[]⟩ (.Ref .Erased (.Mut .Default) ⟨src,#[.Deref]⟩)⟩
  let st := #[take 1 4,take 4 5,assign ⟨5,#[.Deref]⟩ ⟨3,#[]⟩,assign ⟨0,#[]⟩ ⟨1,#[.Deref]⟩]
  {
    mir with
      body := {mir.body with locals := #[1,2,0,1,2,2],basicBlocks := #[block .Return st]}
  }

private def description :=
  borrowSource #[nested] 0 (fun _ _ => ⟨True,True⟩) (· = 2) (facts (some 0) 0).info

private def function :=
  {
    (linkedFunction #[nested] 0).get (by decide +kernel) with
      parameters := [.non_null,.bool,.non_null]
  }

private def first : Loan := ⟨0,4,1,[.behind],true⟩
private def second : Loan := ⟨4,5,2,[.behind],true⟩
private def lastCell : Slot := (5,[.behind])
private def replace := copyRef value lastCell

private def path : List Step :=
  [
    .borrow first,
    .borrow second,
    .route replace,
    .finish 4 2,
    .finish 0 1,
    .route load,
    .giveBack 3
  ]

private def child :=
  issue (issue (Flow.initial description function) first false) second false

private def stored := Flow.update child (.route replace)
private def released := expire (expire stored 2) 1

private theorem nested_accesses
    : description.accesses function 0 = some (path.flatMap Step.source,[]) := by
  decide +kernel

private theorem nested_routes : description.routes 0 = some (routing path 0) := by
  decide +kernel

example : released.lookup cell = some (input value) := rfl
example : released.lookup (4,[.behind]) = some (input value) := rfl

example : ¬ Via description released 5 true :=
  expiry description (expire stored 2) 5 1 ⟨some (.input (0,[])),[2,1],false⟩ rfl
    (.tail _ (.head _)) true

private theorem chain
    : ProjectedStore description child lastCell ⟨some (.input (0,[])),[2,1],true⟩ :=
  ((Origins.projectedStore description child lastCell ⟨some (.input (0,[])),[2,1],true⟩).get
    (by decide +kernel)).down

private theorem canReplace : CanRoute description child replace := by
  refine ⟨?_,.inr ⟨⟨?_,trivial⟩,?_⟩,.inl (by decide),?_,?_,by simp [replace,copyRef]⟩
  · intro op h
    obtain rfl := List.mem_singleton.mp h
    refine ⟨trivial,?_⟩
    intro item hi
    change item ∈ [(value,false)] at hi
    obtain rfl := List.mem_singleton.mp hi
    exact ⟨⟨input value,false,rfl,ready _ _,rfl,id⟩,fun _ _ => rfl⟩
  · refine ⟨⟨some (.input (0,[])),[2,1],true⟩,true,rfl,⟨rfl,?_⟩,rfl,id⟩
    intro k hk
    simp at hk
    rcases hk with rfl|rfl
    · exact ⟨second,rfl⟩
    · exact ⟨first,rfl⟩
  · intro _
    right; right
    constructor
    · intro o ho
      change o ∈ [⟨some (.input (0,[])),[2,1],true⟩] at ho
      obtain rfl := List.mem_singleton.mp ho
      exact .inr ⟨rfl,by decide,chain⟩
    · intro a b link _
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp link)
      exact ⟨input value,rfl,.inl rfl,.inl rfl⟩
  · intro item hi
    change item ∈ [(lastCell,false)] at hi
    obtain rfl := List.mem_singleton.mp hi
    exact ⟨_,.head _⟩
  · intro a b link
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp link)
    exact ⟨⟨_,.head _,by decide⟩,by decide,input value,false,rfl,ready _ _,rfl,rfl,
      ⟨0,rfl,.refl _⟩,by simp⟩

private theorem canReturn
    : Escapes description function (Flow.update released (.route load)) result :=
  ⟨input value,.input value,rfl,ready _ _,rfl,by decide,rfl,0,rfl,.refl _⟩
end Tests.Rust.StoreLoop

namespace Tests.Rust.StoreLoop
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places Rust.Coverage
set_option maxHeartbeats 3000000

private theorem canReadBack : CanRoute description released load := by
  refine ⟨?_,.inl (by decide),.inl (by decide),?_,?_,by simp [load,copyRef]⟩
  · intro op h
    obtain rfl := List.mem_singleton.mp h
    refine ⟨⟨⟨input (0,[]),true,rfl,ready _ _,rfl,fun _ => rfl⟩,trivial⟩,?_⟩
    intro item hi
    change item ∈ [(cell,false)] at hi
    obtain rfl := List.mem_singleton.mp hi
    exact ⟨⟨input value,false,rfl,ready _ _,rfl,id⟩,fun _ _ => rfl⟩
  · intro item hi
    change item ∈ [(result,false)] at hi
    obtain rfl := List.mem_singleton.mp hi
    exact ⟨_,.head _⟩
  · intro a b link
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp link)
    exact ⟨⟨_,.head _,by decide⟩,by decide,input value,false,rfl,ready _ _,rfl,rfl,
      ⟨0,rfl,.refl _⟩,by simp⟩

theorem nested_safe : Rust.BorrowSafe description function := by
  refine ⟨single path,single_checks ?_ ?_ ?_⟩
  · refine ⟨fun i => i = 0,rfl,?_⟩
    rintro _ rfl
    refine ⟨path,[],rfl,nested_accesses,by simp,?_,?_,nested_routes,fun _ _ => rfl⟩
    · intro i u h
      have small : i < 6 := by
        simp [path,Step.events,Loan.issue,Loan.bindChild,replace,first,second,
          load,copyRef,Route.events,Input.event,value,cell,lastCell,result] at h
        rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
      exact Nat.lt_of_lt_of_le small (by decide +kernel)
    · simp [path]
  · refine ⟨⟨rfl,by decide,rfl,⟨?_,trivial⟩,⟨0,rfl,.refl _⟩⟩,
        ⟨rfl,by decide,rfl,⟨?_,trivial⟩,⟨0,rfl,.refl _⟩⟩,
        canReplace,⟨second,false,rfl,rfl,by decide +kernel⟩,
        ⟨first,false,rfl,rfl,by decide +kernel⟩,canReadBack,⟨rfl,?_⟩,trivial⟩
    · exact ⟨input (0,[]),true,rfl,ready _ _,rfl,id⟩
    · refine ⟨⟨some (.input (0,[])),[1],true⟩,true,rfl,⟨rfl,?_⟩,rfl,id⟩
      intro k hk
      obtain rfl := List.mem_singleton.mp hk
      exact ⟨first,rfl⟩
    · intro p m kind
      cases p
      case nil => exact canReturn
      case cons => contradiction
  · intro j _
    match j with
    | 0 =>
        refine ⟨
          ⟨trivial,by intro h; contradiction⟩,
          initial_allowed _,
          ⟨trivial,by intro h; contradiction⟩,
          trivial,
          ⟨trivial,by intro h; contradiction⟩,?_,
          trivial
        ⟩
        have ended : advance (advance (fun _ => available) ⟨[.behind],.lend 1⟩) (release 1) =
            (fun _ => available) := by
          funext q
          simp only [release,advance]
          split <;> try split
          all_goals rfl
        change Places.Allowed (advance (advance (fun _ => available)
          ⟨[.behind],.lend 1⟩) (release 1)) ⟨[.behind],.copy⟩
        rw [ended]
        exact initial_allowed _
    | 1 | _ + 6 => trivial
    | 2 | 5 => exact ⟨⟨trivial,by intro h; contradiction⟩,initial_allowed _,trivial⟩
    | 3 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | 4 =>
        exact ⟨
          ⟨trivial,by intro h; contradiction⟩,
          initial_allowed _,
          ⟨trivial,by intro h; contradiction⟩,
          trivial,
          trivial
        ⟩

end Tests.Rust.StoreLoop
