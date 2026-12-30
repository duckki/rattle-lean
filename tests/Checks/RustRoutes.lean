-- Local: Check reference components and region constraints on translated MIR.
import Checks.RustPlaces

namespace Tests.Rust.Routes
set_option maxHeartbeats 3000000
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places _root_.Rust.Translation
open Tests.Rust.Places
open Miri.MIR

private def info : SourceInfo := ⟨⟨0⟩,0⟩

-- A forwarding assignment must be unique across all blocks. A loan
-- can leave the assignment available only under the framed check.
private def assigned (later : List StatementKind) : Rust.MIR.Function :=
  let init := Statement.mk info (.Assign ⟨2,#[]⟩ (.Use (.Copy ⟨1,#[]⟩) .No))
  let next := later.toArray.map (Statement.mk info)
  ⟨"assigned",0,#[.unit,.int .u8,.ref .Mut 1,.raw .Mut 1],
    ⟨.Runtime .Optimized,1,none,#[0,1,1,2,3],
      #[⟨#[init],⟨info,.Goto 1 #[]⟩,false⟩,⟨next,⟨info,.Return⟩,false⟩]⟩,#[]⟩

-- The suffix starts after the copy of 1. Reaching block zero
-- again must recheck that copy, even on a cleanup or imaginary edge.
private def lastRead (next : TerminatorKind) (kill := false) : Option Unit :=
  let m := assigned []
  let clear : Statement := ⟨info,.StorageDead 1⟩
  let branch : BasicBlock := ⟨if kill then #[clear] else #[],⟨info,next⟩,false⟩
  let done : BasicBlock := ⟨#[],⟨info,.Return⟩,false⟩
  let blocks := (m.body.basicBlocks.set! 1 branch).push done
  Projection.finalUse {m with body := {m.body with basicBlocks := blocks}} 0 1 (some 1)

example : lastRead (.Goto 1 #[]) = some () := by decide +kernel
example : lastRead (.FalseEdge 2 2) = some () := by decide +kernel
example : lastRead (.FalseEdge 2 0) = none := by decide +kernel
example : lastRead (.FalseUnwind 2 (.Cleanup 0)) = none := by decide +kernel
example : lastRead (.FalseUnwind 2 (.Cleanup 0)) true = some () := by decide +kernel
example : lastRead (.Goto 3 #[]) = none := by decide +kernel

private def loanOfSecond : StatementKind :=
  .Assign ⟨3,#[]⟩ (.Ref .Erased (.Mut .Default) ⟨2,#[]⟩)

example : (localValue (assigned []) 2).isSome := by decide +kernel
example : (localValue (assigned []) 1).isNone := by decide +kernel
example : (localValue (assigned [.Assign ⟨2,#[]⟩ (.Use (.Copy ⟨1,#[]⟩) .No)]) 2).isNone :=
  by decide +kernel
example : (localValue (assigned [loanOfSecond]) 2).isNone := by decide +kernel
example : (localValue (assigned [loanOfSecond]) 2 true).isSome := by decide +kernel
example : (localValue (assigned [.Assign ⟨4,#[]⟩ (.RawPtr .Mut ⟨2,#[]⟩)]) 2 true).isNone :=
  by decide +kernel
example : (localValue (assigned [loanOfSecond,.Assign ⟨1,#[]⟩ (.Use (.Copy ⟨2,#[]⟩) .No)])
    2 true).isNone := by decide +kernel

def splitMir : Rust.MIR.Function :=
  let take (i : Nat) : Statement :=
    ⟨info,.Assign ⟨i + 2,#[]⟩ (.Ref .Erased (.Mut .Default) ⟨1,#[.Deref,.Field i 0]⟩)⟩
  let pack : Statement :=
    ⟨info,.Assign ⟨0,#[]⟩ (.Aggregate .Tuple #[.Copy ⟨2,#[]⟩,.Copy ⟨3,#[]⟩])⟩
  ⟨
    "split",
    0,
    #[
      .int .u8,
      .ref .Mut 0,
      .aggregate (.tuple 2) [1,1],
      .aggregate (.tuple 2) [0,0],
      .ref .Mut 3
    ],
    ⟨
      .Runtime .Optimized,
      1,
      none,
      #[2,4,1,1],
      #[⟨#[take 0,take 1,pack],⟨info,.Return⟩,false⟩]
    ⟩,
    #[]
  ⟩

def splitInfo : BorrowInfo where
  moved bb n := bb == 0 && (n == 4 || n == 5)
  regions :=
    {
      region :=
        fun (i,p) =>
          if i = 0 then
            some 0
          else if i = 1 then
            some (if p = field 0 then 1 else 2)
          else
            none
      bound := fun a b => b = a + 1
    }

def splitSource (src : Rust.MIR.Function) :=
  borrowSource #[src] 0 splitPermissions (· = 0) splitInfo

private def src := splitSource splitMir

private def fn :=
  {(lower splitMir).get (by decide +kernel) with parameters := [.non_null]}

private def left : Loan := ⟨0,2,1,first,true⟩
private def right : Loan := ⟨0,3,2,second,true⟩

private def pack (move : Bool) : Route :=
  ⟨
    [⟨(2,[]),move⟩,⟨(3,[]),move⟩],(1,[]),
    [((2,[]),(1,field 0)),((3,[]),(1,field 1))],[],[],[],
    none
  ⟩

private def steps : List Step :=
  [.borrow left,.borrow right,.route (pack true),.giveBack 1]

private def start := Flow.initial src fn
private def refs := issue (issue start left false) right false
private def packed := route refs (pack true)
private def a : Origin := ⟨some (.input (0,[])),[1],true⟩
private def b : Origin := ⟨some (.input (0,[])),[2],true⟩

private theorem readyA : Ready refs a := by
  refine ⟨rfl,?_⟩
  intro k hk
  obtain rfl := List.mem_singleton.mp hk
  exact ⟨left,rfl⟩

private theorem readyB : Ready refs b := by
  refine ⟨rfl,?_⟩
  intro k hk
  obtain rfl := List.mem_singleton.mp hk
  exact ⟨right,rfl⟩

private theorem firstBound : Outlives src.regions 0 1 := .declared rfl

private theorem secondBound : Outlives src.regions 0 2 :=
  .trans firstBound (.declared rfl)

private theorem pack_ok : CanRoute src refs (pack true) := by
  refine ⟨?_,.inl (by simp [pack]),.inl (by decide),?_,?_,?_⟩
  · intro op mem
    simp [pack] at mem
    rcases mem with rfl | rfl
    · change True ∧ ∀ item ∈ [(((2,[]),true) : Slot × Bool)], _
      refine ⟨trivial,?_⟩
      intro item h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨⟨a,true,rfl,readyA,rfl,fun _ => rfl⟩,fun h => by contradiction⟩
    · change True ∧ ∀ item ∈ [(((3,[]),true) : Slot × Bool)], _
      refine ⟨trivial,?_⟩
      intro item h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨⟨b,true,rfl,readyB,rfl,fun _ => rfl⟩,fun h => by contradiction⟩
  · intro item mem
    change item ∈ [((1,field 0),true),((1,field 1),true)] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨(2,[]),.head _⟩
    · exact ⟨(3,[]),.tail _ (.head _)⟩
  · intro s dst h
    simp [pack] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨⟨⟨(2,[]),true⟩,.head _,by decide⟩,by decide,a,true,rfl,readyA,rfl,rfl,
        ⟨0,rfl,firstBound⟩,by decide⟩
    · exact ⟨⟨⟨(3,[]),true⟩,.tail _ (.head _),by decide⟩,by decide,b,true,rfl,readyB,rfl,rfl,
        ⟨0,rfl,secondBound⟩,by decide⟩
  · simp [pack]

private theorem follows : Follows src fn start steps := by
  refine ⟨
    ⟨rfl,by decide,rfl,⟨?_,trivial⟩,trivial⟩,
    ⟨rfl,by decide,rfl,⟨?_,trivial⟩,trivial⟩,
    pack_ok,
    ⟨rfl,?_⟩,
    trivial
  ⟩
  · exact ⟨⟨some (.input (0,[])),[],true⟩,true,rfl,⟨rfl,by simp⟩,rfl,fun _ => rfl⟩
  · exact ⟨⟨some (.input (0,[])),[],true⟩,true,rfl,⟨rfl,by simp⟩,rfl,fun _ => rfl⟩
  · intro p m kind
    cases p
    case nil => contradiction
    rename_i x xs
    change [ (field 0,true),(field 1,true) ].lookup (x :: xs) = some m at kind
    by_cases h : x :: xs = field 0
    · rw [h]
      exact ⟨a,.input (0,[]),rfl,readyA,rfl,by decide,rfl,0,rfl,firstBound⟩
    by_cases e : x :: xs = field 1
    · rw [e]
      exact ⟨b,.input (0,[]),rfl,readyB,rfl,by decide,rfl,0,rfl,secondBound⟩
    simp [List.lookup,beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr e] at kind

theorem split_safe
    : ∃ f, lower splitMir = some f ∧ Rust.BorrowSafe (splitSource splitMir) f := by
  refine ⟨fn,by decide +kernel,single steps,single_checks ?_ follows ?_⟩
  · refine ⟨fun i => i = 0,rfl,?_⟩
    rintro _ rfl
    refine ⟨steps,[],rfl,by decide +kernel,by simp,?_,?_,by decide +kernel,fun _ _ => rfl⟩
    · intro i u h
      simp [steps,Step.events,left,right,Loan.issue,Loan.bindChild,pack,Route.events,
        Input.event] at h
      rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide +kernel
    · simp [steps]
  · intro i _
    match i with
    | 0 => exact split_ok
    | 1 | 2 | 3 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | _ + 4 => trivial

-- Releasing one loan invalidates exactly the field that depended on it.
example : ¬ ViaSlot src (expire packed 1) (1,field 0) true :=
  field_expiry src packed _ 1 a rfl (by decide) true

example : ViaSlot src (expire packed 1) (1,field 1) true := by
  refine ⟨b,true,rfl,⟨rfl,?_⟩,rfl,fun _ => rfl⟩
  intro k h
  obtain rfl := List.mem_singleton.mp h
  exact ⟨right,rfl⟩

-- The raw optimized Copy operands cannot be made legal by changing
-- the witness or ending a loan before the tuple construction.
example (f : Rattle.Language.Function)
    : ¬ Rust.BorrowSafe (borrowSource #[splitMir] 0 splitPermissions (· = 0)) f := by
  intro safe
  obtain ⟨_,bad⟩ := entry_route _ _ safe [(4,pack false)] (by decide +kernel)
    4 _ (.head _)
  have op := bad.1 _ (.head _)
  have conflict := op.2 ((2,[]),true) (.head _)
  exact Bool.false_ne_true (conflict.2 rfl (by decide)).symm

-- Remove just the second outlives edge. The first result could still
-- escape, but the second result cannot, for any choice of loan ends.
private def short :=
  {src with regions := {src.regions with bound := fun a b => a = 0 ∧ b = 1}}

private theorem short_bound {i j : Nat} (h : Outlives short.regions i j)
    : i = j ∨ i = 0 ∧ j = 1 := by
  induction h with
  | refl => exact .inl rfl
  | declared h => exact .inr h
  | trans _ _ h k => omega

example : ¬ Rust.BorrowSafe short fn := by
  intro safe
  have path : Rust.Borrow.Flow.Returns (short.accesses fn) short.returnsAt 0 :=
    .here (xs := steps.flatMap Step.source) (by decide +kernel) rfl
  rcases component_lifetime _ _ safe path (field 1) true rfl rfl with ⟨⟨i,p⟩,_,root,fit⟩|seen
  case inr =>
    obtain ⟨b,prior,table,n,r,path,found,mem,lasting⟩ := seen
    have only : ∀ j xs, Rust.Borrow.Flow.Reaches (short.accesses fn) j xs → j = 0 := by
      intro j xs h
      induction h with
      | entry => rfl
      | edge _ row step ih =>
          rw [ih] at row
          have pathRow : short.accesses fn 0 = some (steps.flatMap Step.source,[]) := by decide +kernel
          cases Option.some.inj (pathRow.symm.trans row)
          contradiction
    obtain rfl := only b prior path
    have routes : short.routes 0 = some [(4,pack true)] := by decide +kernel
    cases Option.some.inj (found.symm.trans routes)
    cases List.mem_singleton.mp mem
    exact lasting rfl
  change i = 0 at root
  subst i
  obtain ⟨n,eq,reach⟩ := fit
  change some 0 = some n at eq
  cases eq
  have impossible := short_bound (j := 2) reach
  omega

end Tests.Rust.Routes

namespace Tests.Rust.Routes.Call
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places _root_.Rust.Translation
open Miri.MIR
open Rattle.Language (Function local_types)

def forward (callee : DefId) : Rust.MIR.Function :=
  let invoke : TerminatorKind :=
    .Call (.Constant ⟨⟨0⟩,none,.Val .ZeroSized 2⟩) #[⟨⟨0⟩,.Copy ⟨1,#[]⟩⟩]
      ⟨0,#[]⟩ (some 1) .Continue .Normal ⟨0⟩
  ⟨
    "forward_ref",
    0,
    #[.bool,.ref .Not 0,.fnDef (.direct callee [])],
    ⟨
      .Runtime .Optimized,
      1,
      none,
      #[1,1],
      #[⟨#[],⟨info,invoke⟩,false⟩,⟨#[],⟨info,.Return⟩,false⟩]
    ⟩,
    #[]
  ⟩

def contract (id : DefId) : BorrowInfo where
  call bb target :=
    if bb == 0 && target == id then
      some {returns := [((0,[]),[])],requires := [((0,[]),1)]}
    else
      none
  regions := {region := fun s => some s.1,bound := fun a b => b = a + 1}

def fromCrate (crate : Rust.MIR.Crate) (i callee : Nat)
    (target : Option Function := linkedFunction crate i) :=
  borrowSource crate i (fun _ _ => ⟨True,False⟩) (· = 0) (contract callee) target

def pass : Route := {direct 0 1 false with requires := [((0,[]),.region 1)]}

private def graph : Graph Step
  | 0 => some ([.route pass],[1])
  | 1 => some ([.giveBack 1],[])
  | _ => none

private def steps : List Step := [.route pass,.giveBack 1]

theorem safeTarget (crate : Rust.MIR.Crate) (idx callee : Nat) (f : Function)
    (target : Option Function) (found : crate[idx]? = some (forward callee))
    (arity : f.parameters.length = 1) (bound : 1 < (local_types f).length)
    (summary : routesAt (forward callee) (contract callee) 0 = some [(0,pass)])
    (entry : (fromCrate crate idx callee target).accesses f 0 = some (pass.events,[1]))
    (exit : (fromCrate crate idx callee target).accesses f 1 = some ([(1,⟨[],.move⟩)],[]))
    : Rust.BorrowSafe (fromCrate crate idx callee target) f := by
  unfold fromCrate borrowSource at *
  rw [found] at entry exit ⊢
  refine ⟨graph,linear_checks (xs := steps) ?_ ?_ ?_ ?_⟩
  · refine ⟨fun i => i = 0 ∨ i = 1,.inl rfl,?_⟩
    rintro _ (rfl | rfl)
    · refine ⟨[.route pass],[1],rfl,entry,by simp,?_,by simp,?_,by simp⟩
      · intro i u mem
        simp [Step.events,pass,direct,Route.events,Input.event] at mem
        rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩
        · exact Nat.lt_trans (by decide : 0 < 1) bound
        · exact bound
      · exact summary
    · exact ⟨[.giveBack 1],[],rfl,exit,by simp,by
        intro i u mem
        simp [Step.events] at mem
        exact mem.1.symm ▸ bound,by simp,by with_unfolding_all rfl,fun _ _ => by rw [arity]; rfl⟩
  · let o : Origin := ⟨some (.input (0,[])),[],true⟩
    have lifetime : Outlives (contract callee).regions 0 1 := .declared rfl
    unfold Flow.initial
    rw [arity]
    refine ⟨⟨?_,.inl (by decide),.inl (by decide),?_,?_,?_,?_⟩,⟨arity.symm,?_⟩,trivial⟩
    · intro op mem
      obtain rfl := List.mem_singleton.mp mem
      refine ⟨trivial,?_⟩
      intro item h
      change item ∈ [((0,[]),false)] at h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨⟨o,false,rfl,⟨rfl,by simp [o]⟩,rfl,fun h => h⟩,fun _ _ => rfl⟩
    · intro item h
      change item ∈ [((1,[]),false)] at h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨_,.head _⟩
    · intro s dst h
      simp [pass,direct] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨⟨_,.head _,by decide⟩,by decide,o,false,rfl,⟨rfl,by simp [o]⟩,rfl,rfl,
        ⟨0,rfl,lifetime⟩,by simp⟩
    · simp [pass,direct]
    · intro s n h
      simp [pass] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨⟨_,.head _,by decide⟩,o,rfl,⟨rfl,by simp [o]⟩,0,rfl,lifetime⟩
    · intro p m h
      cases p
      case cons => contradiction
      exact ⟨o,.input (0,[]),rfl,⟨rfl,by simp [o]⟩,rfl,by simp [Root.Within,arity],rfl,0,rfl,lifetime⟩
  · intro i _
    rw [arity]
    match i with
    | 0 => exact ⟨⟨trivial,by intro h; contradiction⟩,initial_allowed _,trivial⟩
    | 1 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | _ + 2 => trivial
  · intro ys path
    cases path with
    | stop get sub =>
        cases get
        exact sub.trans ⟨[.giveBack 1],rfl⟩
    | edge get mem rest =>
        cases get
        obtain rfl := List.mem_singleton.mp mem
        cases rest with
        | stop get sub =>
            cases get
            obtain ⟨zs,eq⟩ := sub
            exact ⟨zs,congrArg (List.cons (Step.route pass)) eq⟩
        | edge get mem => cases get; contradiction

theorem safe (crate : Rust.MIR.Crate) (idx callee : Nat) (f : Function)
    (found : crate[idx]? = some (forward callee)) (arity : f.parameters.length = 1)
    (bound : 1 < (local_types f).length)
    (summary : routesAt (forward callee) (contract callee) 0 = some [(0,pass)])
    (entry : (fromCrate crate idx callee).accesses f 0 = some (pass.events,[1]))
    (exit : (fromCrate crate idx callee).accesses f 1 = some ([(1,⟨[],.move⟩)],[]))
    : Rust.BorrowSafe (fromCrate crate idx callee) f := by
  exact safeTarget _ _ _ _ (linkedFunction crate idx) found arity bound summary entry exit

example (f : Function)
    : ¬ Rust.BorrowSafe (borrowSource #[forward 0] 0 (fun _ _ => ⟨True,False⟩) (· = 0))
          f := by
  rintro ⟨_,⟨⟨_,start,rows⟩,_⟩,_⟩
  obtain ⟨_,_,_,_,_,_,_,routes,_⟩ := rows 0 start
  contradiction

end Tests.Rust.Routes.Call

namespace Tests.Rust.Routes
open Miri.MIR Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places _root_.Rust.Translation
set_option maxHeartbeats 3000000

-- Replace just one reference in an initialized pair.
private def replaceField : Rust.MIR.Function :=
  let put : Statement :=
    ⟨info,.Assign ⟨2,#[.Field 0 1]⟩ (.Ref .Erased .Shared ⟨1,#[.Deref]⟩)⟩
  ⟨
    "replace_field",
    0,
    #[.int .u8,.ref .Not 0,.aggregate (.tuple 2) [1,1],.unit],
    ⟨.Runtime .Optimized,2,none,#[3,1,2],#[⟨#[put],⟨info,.Return⟩,false⟩]⟩,
    #[]
  ⟩

private def fieldLoan : Loan := ⟨0,1,1,[.behind],false⟩
private def putField := Step.borrowField fieldLoan .left [.left]

private def fieldSrc :=
  borrowSource #[replaceField] 0 (fun _ _ => ⟨True,True⟩) (fun _ => False)

-- A shared reborrow through a program or thread constant may outlive
-- its binding. The original lifetime and every enclosing loan survive.
private def constantParent (root : Root) (keys : List Nat := []) : Environment where
  active _ := none
  lookup t := if t == (0,[]) then some ⟨some root,keys,true⟩ else none

private def afterRebind (root : Root) :=
  expire (issue (constantParent root [7]) fieldLoan false) fieldLoan.key

example : ((afterRebind .static).origins 1).map Origin.keys = some [7] := by decide +kernel
example : ((afterRebind .thread).origins 1).bind Origin.root = some .thread := by decide +kernel
example : ((afterRebind .thread).origins 1).map Origin.valid = some true := by decide +kernel
example : ((expire (afterRebind .static) 7).origins 1).map Origin.valid = some false := by decide +kernel
example : ((afterRebind (.input (0,[]))).origins 1).map Origin.valid = some false := by decide +kernel
example : (originOf (constantParent .fresh) fieldLoan).keys = [1] := by decide +kernel
example : (originOf (constantParent .static) {fieldLoan with mutable := true}).keys = [1] :=
  by decide +kernel
example : (originOf (constantParent .static) {fieldLoan with path := []}).keys = [1] :=
  by decide +kernel
example : ¬ EscapesAt fieldSrc 2 (expire (issue (constantParent .thread) fieldLoan false) 1)
    (1,[]) := by
  rintro ⟨o,r,h,_,eq,_,bad,_⟩
  have read : some (Origin.mk (some .thread) [] true) = some o := h
  cases read
  cases eq
  exact bad

private def fieldFn := (linkedFunction #[replaceField] 0).get (by decide +kernel)

example : fieldSrc.accesses fieldFn 0 = some (putField.source,[]) := by
  have found : linkedFunction #[replaceField] 0 = some fieldFn :=
    (Option.some_get _).symm
  unfold fieldSrc borrowSource
  rw [found]
  simp only [Option.bind_eq_bind,Option.bind_some,guard,↓reduceIte]
  decide +kernel

example : Flow.Allowed fieldSrc fieldFn (Flow.initial fieldSrc fieldFn) putField := by
  refine ⟨rfl,by decide,.inl (by decide),rfl,⟨?_,trivial⟩,trivial⟩
  have arity : fieldFn.parameters.length = 2 := by decide +kernel
  refine ⟨⟨some (.input (0,[])),[],true⟩,false,?_,⟨rfl,by simp⟩,rfl,fun e => e⟩
  unfold Flow.initial
  rw [arity]
  rfl

example (env : Environment)
    : (update env putField).lookup (1,field 1) = env.lookup (1,field 1) :=
  ((field_issue env fieldLoan .left [.left]).2.2.1 _ (by decide)).1

-- Simulate an implicit method receiver, followed by argument evaluation.
private def receiver (kind : MutBorrowKind) (u : UnwindAction) : Rust.MIR.Function :=
  let borrow : Statement :=
    ⟨info,.Assign ⟨2,#[]⟩ (.Ref .Erased (.Mut kind) ⟨1,#[.Deref]⟩)⟩
  let arg : Statement := ⟨info,.Assign ⟨3,#[]⟩ (.Use (.Copy ⟨1,#[.Deref]⟩) .No)⟩
  let call : TerminatorKind :=
    .Call (.Constant ⟨⟨0⟩,none,.Val .ZeroSized 3⟩)
      #[⟨⟨0⟩,.Move ⟨2,#[]⟩⟩,⟨⟨0⟩,.Copy ⟨3,#[]⟩⟩] ⟨0,#[]⟩ (some 1) u .Normal ⟨0⟩
  ⟨
    "receiver",
    0,
    #[.int .u8,.ref .Mut 0,.unit,.fnDef (.direct 1 [])],
    ⟨
      .Runtime .Optimized,
      1,
      none,
      #[2,1,1,0],
      #[
        ⟨#[borrow,arg],⟨info,call⟩,false⟩,
        ⟨#[],⟨info,.Return⟩,false⟩,
        ⟨#[],⟨info,.UnwindResume⟩,true⟩
      ]
    ⟩,
    #[]
  ⟩

private def phases : BorrowInfo where
  activations := [(1,0)]
  call _ _ := some {returns := []}

private def invoke : Route := ⟨[⟨(2,[]),true⟩,⟨(3,[]),false⟩],(1,[]),[],[],[],[],none⟩

private def argument : List Step :=
  let a := {fieldLoan with child := 2, mutable := true}
  [.reserve a,.read 0 [.behind] false,.write 3 [],.activate a]

example : sourceEvents (receiver .TwoPhaseBorrow .Continue) {} 0 = none := by
  decide +kernel

example
    : sourceEvents (receiver .TwoPhaseBorrow .Continue)
        {phases with activations := [(1,1)]} 0
      = none := by decide +kernel

example
    : sourceEvents (receiver .TwoPhaseBorrow .Continue) phases 0
      = some (argument.flatMap Step.source ++ invoke.events,[1]) := by decide +kernel

example : routesAt (receiver .TwoPhaseBorrow .Continue) phases 0 = some [(5,invoke)] := by
  decide +kernel

example
    : sourceEvents (receiver .Default (.Cleanup 2)) phases 0
      = some (argument.flatMap Step.source,[3,4]) := by decide +kernel

example
    : sourceEvents (receiver .Default (.Cleanup 2)) phases 3
      = some (invoke.events,[1]) := by decide +kernel

example
    : sourceEvents (receiver .Default (.Cleanup 2)) phases 4
      = some (invoke.inputs.map Input.event,[2]) := by decide +kernel

-- The same executable body, with two possible source histories for
-- the erased borrow kind. The target consumes both arguments.
namespace Receiver
open Rattle.Language (local_types)
open Tests.Rust.Places

private def target : Rust.MIR.Function :=
  let put : Statement := ⟨info,.Assign ⟨1,#[.Deref]⟩ (.Use (.Copy ⟨2,#[]⟩) .No)⟩
  ⟨
    "put",
    0,
    #[.int .u8,.ref .Mut 0,.unit],
    ⟨.Runtime .Optimized,2,none,#[2,1,0],#[⟨#[put],⟨info,.Return⟩,false⟩]⟩,
    #[]
  ⟩

private def crate := #[receiver .Default .Continue,target]
private def caller := (linkedFunction crate 0).get (by decide +kernel)

private def history (info : BorrowInfo) :=
  borrowSource crate 0 (fun i => if i = 0 then byteRef else fun _ => ⟨i = 3,False⟩)
    (fun _ => False) info

private theorem arity : caller.parameters.length = 1 := by decide +kernel
private theorem linked : linkedFunction crate 0 = some caller := (Option.some_get _).symm

private def explicit := {phases with activations := []}

theorem immediate_rejected : ¬ Rust.BorrowSafe (history explicit) caller := by
  refine read_during_exclusive _ _ 0 2 1 [.behind] 3 invoke.events [1] invoke []
    (by rw [arity]; decide)
    (by decide)
    ?_
    (by decide +kernel)
    (.head _)
  unfold history borrowSource
  rw [linked]
  simp only [Option.bind_eq_bind,Option.bind_some,guard,↓reduceIte]
  decide +kernel

private def steps := argument ++ [.route invoke]

private def blocks : Graph Step
  | 0 => some (steps,[1])
  | 1 => some ([],[])
  | _ => none

private theorem matches_caller : Matches (history phases) caller blocks := by
  refine ⟨fun i => i = 0 ∨ i = 1,.inl rfl,?_⟩
  rintro _ (rfl | rfl)
  · refine ⟨steps,[1],rfl,?_,by simp,?_,by simp [steps,argument],by decide +kernel,by simp⟩
    · unfold history borrowSource
      rw [linked]
      simp only [Option.bind_eq_bind,Option.bind_some,guard,↓reduceIte]
      decide +kernel
    · have bound : 3 < (local_types caller).length := by decide +kernel
      intro i u h
      have ids : i ∈ (steps.flatMap Step.events).map Prod.fst := List.mem_map.mpr ⟨_,h,rfl⟩
      change i ∈ [0,2,0,3,0,0,2,3,1] at ids
      apply Nat.lt_of_le_of_lt _ bound
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ids
      rcases ids with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · refine ⟨[],[],rfl,?_,by simp,by simp,by simp,by decide +kernel,?_⟩
    · unfold history borrowSource
      rw [linked]
      simp only [Option.bind_eq_bind,Option.bind_some,guard,↓reduceIte]
      decide +kernel
    · rw [arity]
      intro _ h
      contradiction

private theorem ordered
    : Follows (history phases) caller (Flow.initial (history phases) caller) steps := by
  let child := {fieldLoan with child := 2, mutable := true}
  let env := Flow.initial (history phases) caller
  have root : Via (history phases) env 0 true := by
    refine ⟨⟨some (.input (0,[])),[],true⟩,true,?_,⟨rfl,by simp⟩,rfl,fun _ => rfl⟩
    unfold env Flow.initial
    rw [arity]
    rfl
  let pending := issue env child true
  have shared : Via (history phases) pending 0 false := by
    obtain ⟨o,m,get,ready,kind,_⟩ := root
    refine ⟨o,m,get,?_,kind,by simp⟩
    unfold env Flow.initial at get
    rw [arity] at get
    change some ⟨some (.input (0,[])),[],true⟩ = some o at get
    cases get
    exact ⟨rfl,by simp⟩
  have via : Via (history phases) pending 0 true := by
    obtain ⟨o,m,get,ready,kind,_⟩ := shared
    have typed : (history phases).reference 0 = some true := rfl
    exact ⟨o,true,get,ready,typed,fun _ => rfl⟩
  refine ⟨
    ⟨rfl,rfl,by decide,rfl,⟨root,trivial⟩,trivial⟩,
    ⟨rfl,shared,trivial⟩,
    ⟨rfl,trivial⟩,
    ⟨rfl,rfl,via,trivial⟩,
    ⟨?_,.inl (by decide),.inl (by decide),?_,?_,?_⟩,
    trivial
  ⟩
  · intro op mem
    simp [invoke] at mem
    rcases mem with rfl | rfl
    · refine ⟨trivial,?_⟩
      intro item h
      change item ∈ [((2,[]),true)] at h
      obtain rfl := List.mem_singleton.mp h
      refine ⟨⟨originOf env child,true,rfl,⟨rfl,?_⟩,rfl,fun _ => rfl⟩,by simp⟩
      intro key hk
      unfold env Flow.initial at hk
      rw [arity] at hk
      change key ∈ [1] at hk
      obtain rfl := List.mem_singleton.mp hk
      exact ⟨child,rfl⟩
    · exact ⟨rfl,trivial⟩
  · intro item h
    contradiction
  · simp [invoke]
  · simp [invoke]

theorem two_phase_safe : Rust.BorrowSafe (history phases) caller := by
  refine ⟨blocks,linear_checks (xs := steps) matches_caller ordered ?_ ?_⟩
  · intro i _
    rw [arity]
    match i with
    | 0 => exact receiver_permissions
    | 1 => trivial
    | 2 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | 3 => exact ⟨⟨rfl,by intro h; contradiction⟩,initial_allowed _,trivial⟩
    | _ + 4 => trivial
  · intro ys path
    cases path with
    | stop get sub => cases get; exact sub
    | edge get mem rest =>
        cases get
        obtain rfl := List.mem_singleton.mp mem
        cases rest with
        | stop get sub =>
            cases get
            simp at sub
            simp [sub]
        | edge get mem => cases get; contradiction

end Receiver
end Tests.Rust.Routes

-- Local: rustc 1.100.1 erases the entire reborrow of x in replace(x, *x).
-- The caller never uses x again. Its last use can consume the reference.
namespace Tests.Rust.Routes.Replace
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places Rust.Coverage
open _root_.Rust.Translation Miri.MIR Tests.Rust.Places
open Rattle.Language (local_types)
set_option maxHeartbeats 3500000

def mir : Rust.MIR.Function :=
  let arg : Statement := ⟨info,.Assign ⟨2,#[]⟩ (.Use (.Copy ⟨1,#[.Deref]⟩) .Yes)⟩
  let call : TerminatorKind :=
    .Call (.Constant ⟨⟨0⟩,none,.Val .ZeroSized 2⟩)
      #[⟨⟨0⟩,.Copy ⟨1,#[]⟩⟩,⟨⟨0⟩,.Move ⟨2,#[]⟩⟩] ⟨0,#[]⟩ (some 1) .Continue .Normal ⟨0⟩
  ⟨
    "replace",
    0,
    #[.int .u8,.ref .Mut 0,.fnDef (.memory "mem_replace")],
    ⟨
      .Runtime .Optimized,
      1,
      none,
      #[0,1,0],
      #[⟨#[arg],⟨info,call⟩,false⟩,⟨#[],⟨info,.Return⟩,false⟩]
    ⟩,
    #[]
  ⟩

def facts (consume : Bool) (_ : Nat) : BorrowEvidence where
  permissions i := if i = 0 then byteRef else fun _ => ⟨False,False⟩
  outlives _ := False
  info := {moved := fun bb n => consume && bb == 0 && n == 2}

private def call (consume : Bool) : Route :=
  ⟨[⟨(0,[]),consume⟩,⟨(2,[]),true⟩],(1,[]),[],[],[],[],none⟩

-- Literal Copy would duplicate a mutable reference. No graph, including
-- one with different loan ends, can authorize this call operand.
theorem literal_copy : ¬ LinkedCrateCoverage #[mir] (facts false) := by
  rintro ⟨_,covered⟩
  obtain ⟨f,_,safe⟩ := covered 0 (by decide)
  obtain ⟨_,ok⟩ := entry_route _ _ safe [(2,call false)] (by decide +kernel) 2 (call false) (.head _)
  have first := ok.1 _ (.head _)
  have bad := first.2 ((0,[]),true) (.head _)
  exact Bool.false_ne_true (bad.2 rfl (by decide)).symm

private def caller := (linkedFunction #[mir] 0).get (by decide +kernel)
private def src := (facts true 0).source #[mir] 0
private def before : List Step := [.read 0 [.behind] false,.write 2 [],.route (call true)]

private def blocks : Graph Step
  | 0 => some (before,[1])
  | 1 => some ([.read 1 [] true],[])
  | _ => none

private theorem arity : caller.parameters.length = 1 := by decide +kernel

private theorem matched : Matches src caller blocks := by
  have bound : 2 < (local_types caller).length := by decide +kernel
  refine ⟨fun i => i = 0 ∨ i = 1,.inl rfl,?_⟩
  rintro _ (rfl | rfl)
  · refine ⟨before,[1],rfl,by decide +kernel,by simp,?_,by simp [before],by decide +kernel,by simp⟩
    intro i u h
    simp [before,Step.events,call,Route.events,Input.event] at h
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> apply Nat.lt_of_le_of_lt _ bound <;> decide
  · refine ⟨[.read 1 [] true],[],rfl,by decide +kernel,by simp,?_,by simp,by decide +kernel,?_⟩
    · intro i u h
      simp [Step.events] at h
      rw [h.1]
      exact Nat.lt_trans (by decide : 1 < 2) bound
    · rw [arity]
      intro _ h
      contradiction

theorem covered : LinkedCrateCoverage #[mir] (facts true) := by
  refine ⟨by decide +kernel,?_⟩
  intro i h
  have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
  subst i
  refine ⟨caller,(Option.some_get _).symm,blocks,linear_checks
    (xs := before ++ [.read 1 [] true]) matched ?_ ?_ ?_⟩
  · have via : Via src (Flow.initial src caller) 0 false := by
      refine ⟨⟨some (.input (0,[])),[],true⟩,true,?_,⟨rfl,by simp⟩,rfl,fun _ => rfl⟩
      unfold Flow.initial
      rw [arity]
      rfl
    refine ⟨⟨rfl,via,trivial⟩,⟨rfl,trivial⟩,
      ⟨?_,.inl (by decide),.inl (by decide),?_,by simp [call],by simp [call]⟩,
      ⟨rfl,trivial⟩,trivial⟩
    · intro op mem
      simp [call] at mem
      rcases mem with rfl|rfl
      · refine ⟨trivial,?_⟩
        intro item h
        change item ∈ [((0,[]),true)] at h
        obtain rfl := List.mem_singleton.mp h
        exact ⟨via,by simp⟩
      · exact ⟨rfl,trivial⟩
    · intro item h
      contradiction
  · intro j _
    rw [arity]
    have take : ∀ p : Path → Permissions, Accepts p (fun _ => available) [⟨[],.move⟩] :=
      fun p => ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    match j with
    | 0 => exact ⟨⟨rfl,by intro h; contradiction⟩,initial_allowed _,take byteRef⟩
    | 1 => exact take (src.permissions 1)
    | 2 => exact take (src.permissions 2)
    | _ + 3 => trivial
  · intro ys path
    cases path with
    | stop get sub => cases get; exact sub.trans (List.prefix_append _ _)
    | edge get mem rest =>
        cases get
        obtain rfl := List.mem_singleton.mp mem
        cases rest with
        | stop get sub => cases get; exact (List.prefix_append_right_inj _).mpr sub
        | edge get mem => cases get; contradiction

end Tests.Rust.Routes.Replace

namespace Tests.Rust.Routes.Tail
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places _root_.Rust.Translation
open Miri.MIR
set_option maxHeartbeats 3500000

-- Both functions tail-call the same scalar-returning function. No
-- returned alias or lifetime premise in its summary can distinguish them.
private def caller (own : Bool) : Rust.MIR.Function :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let take : Statement := ⟨info,.Assign ⟨2,#[]⟩ (.Ref .Erased .Shared ⟨1,#[]⟩)⟩
  let callee : Operand := .Constant ⟨⟨0⟩,none,.Val .ZeroSized 2⟩
  let arg : Operand := .Move ⟨if own then 2 else 1,#[]⟩
  let call := TerminatorKind.TailCall callee #[⟨⟨0⟩,arg⟩] ⟨0⟩
  let bb : BasicBlock := ⟨if own then #[take] else #[],⟨info,call⟩,false⟩
  let locals := if own then #[0,0,1] else #[0,1]
  ⟨
    "relay",
    0,
    #[.bool,.ref .Not 0,.fnDef (.direct 1 [])],
    ⟨.Runtime .Optimized,1,none,locals,#[bb]⟩,
    #[]
  ⟩

private def read : Rust.MIR.Function :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let get : Statement := ⟨info,.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨1,#[.Deref]⟩) .Yes)⟩
  ⟨
    "read",
    0,
    #[.bool,.ref .Not 0],
    ⟨.Runtime .Optimized,1,none,#[0,1], #[⟨#[get],⟨info,.Return⟩,false⟩]⟩,
    #[]
  ⟩

private def crate (own : Bool) := #[caller own,read]

private def src (own : Bool) :=
  borrowSource (crate own) 0 (fun _ _ => ⟨False,False⟩) (fun _ => False)
    {call := fun _ _ => some {returns := []}}

private def invoke (i : Nat) : Route :=
  ⟨[⟨(i,[]),true⟩],(1,[]),[],[((i,[]),.outsideFrame)],[],[],none⟩

private def result (own : Bool) : Option Rattle.Machine.Outcome := do
  let mir ← (Rust.translate (crate own)).toOption
  let (out,[]) ← (mir.interpret "relay" 2000 [.bool true]).toOption | none
  return out

#guard result true == some .faulted

theorem rejects_local
    : ∃ f, linkedFunction (crate true) 0 = some f ∧ ¬ Rust.BorrowSafe (src true) f := by
  let f := (linkedFunction (crate true) 0).get (by decide +kernel)
  refine ⟨f,Option.some_get _ |>.symm,?_⟩
  exact local_tail _ _ 0 2 1 (invoke 2).events [1] (invoke 2) [(2,invoke 2)]
    rfl (by decide +kernel) (by decide +kernel) (.head _) (.head _)

private def graph : Graph Step
  | 0 => some ([.route (invoke 0)],[1])
  | 1 => some ([.read 1 [] true],[])
  | _ => none

theorem forwards_input
    : ∃ f, linkedFunction (crate false) 0 = some f ∧ Rust.BorrowSafe (src false) f := by
  let f := {(linkedFunction (crate false) 0).get (by decide +kernel) with parameters := [.non_null]}
  refine ⟨
    f,
    by decide +kernel,
    graph,
    linear_checks (xs := [.route (invoke 0),.read 1 [] true]) ?_ ?_ ?_ ?_
  ⟩
  · refine ⟨fun i => i = 0 ∨ i = 1,.inl rfl,?_⟩
    rintro _ (rfl|rfl)
    · refine ⟨_,_,rfl,by decide +kernel,by simp,?_,by simp,by decide +kernel,by simp⟩
      intro i u mem
      simp [Step.events,invoke,Route.events,Input.event] at mem
      rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide +kernel
    · refine ⟨_,_,rfl,by decide +kernel,by simp,?_,by simp,by decide +kernel,?_⟩
      · intro i u mem
        simp [Step.events] at mem
        rw [mem.1]
        decide +kernel
      · intro _ h
        contradiction
  · let o : Origin := ⟨some (.input (0,[])),[],true⟩
    refine ⟨⟨?_,.inl (by decide),.inl (by decide),?_,by simp [invoke],by simp [invoke],?_⟩,⟨rfl,trivial⟩,trivial⟩
    · intro op h
      obtain rfl := List.mem_singleton.mp h
      refine ⟨trivial,?_⟩
      intro item mem
      change item ∈ [((0,[]),false)] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨⟨o,false,rfl,⟨rfl,by simp [o]⟩,rfl,fun h => h⟩,by simp⟩
    · intro item mem
      contradiction
    · intro s req h
      simp [invoke] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨⟨_,.head _,by decide⟩,.inr ⟨o,_,rfl,⟨rfl,by simp [o]⟩,rfl⟩⟩
  · intro j _
    match j with
    | 0 | 1 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | _ + 2 => trivial
  · intro ys path
    cases path with
    | stop row pre => cases row; exact pre.trans ⟨[.read 1 [] true],rfl⟩
    | edge row step rest =>
        cases row
        obtain rfl := List.mem_singleton.mp step
        cases rest with
        | stop row pre => cases row; exact (List.prefix_append_right_inj _).mpr pre
        | edge row step => cases row; contradiction

end Tests.Rust.Routes.Tail

namespace Tests.Rust.Routes.Wrapper
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places Rust.Coverage
open _root_.Rust.Translation Miri.MIR
set_option maxHeartbeats 3500000

private def info : SourceInfo := ⟨⟨0⟩,0⟩

def shared : Rust.MIR.Function :=
  let coerce : Statement := ⟨info,.Assign ⟨0,#[]⟩ (.Reborrow 2 .Not ⟨1,#[]⟩)⟩
  ⟨
    "as_shared",
    0,
    #[
      .int .u8,
      .ref .Not 0,
      .aggregate (.adt "Shared" [1]) [1],
      .ref .Mut 0,
      .aggregate (.adt "Exclusive" [1]) [3]
    ],
    ⟨.Runtime .Optimized,1,none,#[2,4],#[⟨#[coerce],⟨info,.Return⟩,false⟩]⟩,
    #[]
  ⟩

def exclusive : Rust.MIR.Function :=
  let take (dst src : Nat) : Statement :=
    ⟨info,.Assign ⟨dst,#[]⟩ (.Reborrow 2 .Mut ⟨src,#[]⟩)⟩
  ⟨
    "as_exclusive",
    0,
    #[.int .u8,.ref .Mut 0,.aggregate (.adt "Exclusive" [1]) [1]],
    ⟨.Runtime .Optimized,1,none,#[2,2,2],#[⟨#[take 2 1,take 0 2],⟨info,.Return⟩,false⟩]⟩,
    #[]
  ⟩

private def get (owner temp key : Nat) (unique : Bool) : Loan :=
  ⟨owner,temp,key,field 0 ++ [.behind],unique⟩

private def pack (temp dst : Nat) : Route :=
  ⟨[⟨(temp,[]),true⟩],(dst,[]),[((temp,[]),(dst,field 0))],[],[],[],none⟩

-- The second reborrow crosses the first wrapper's field. Each move
-- consumes a fresh reference temporary and leaves the owner intact.
private def chain : List Step :=
  [
    .borrow (get 0 3 1 true),
    .route (pack 3 2),
    .borrow (get 2 4 3 true),
    .route (pack 4 1),
    .giveBack 1
  ]

example : sourceEvents exclusive {} 0 = some (chain.flatMap Step.source,[]) := by
  decide +kernel

example : routesAt exclusive {} 0 = some (routing chain 0) := by decide +kernel

-- The loan expansion needs a unique parent and a single reference
-- result. Execution copies bits independently of that analysis.
private def noUnique := {shared with types := shared.types.set! 3 (.ref .Not 0)}

private def pairResult :=
  {shared with types := shared.types.set! 2 (.aggregate (.adt "Pair" [2]) [1,1])}

#guard (Rust.translate #[noUnique]).isOk
#guard !noUnique.expandReborrows.isOk
#guard !pairResult.expandReborrows.isOk
#guard (sourceEvents noUnique {} 0).isNone
#guard (sourceEvents pairResult {} 0).isNone

def facts (_ : Nat) : BorrowEvidence where
  permissions _ _ := ⟨False,False⟩
  outlives i := i = 0

private def src := (facts 0).source #[shared] 0
private def take := get 0 2 1 false
private def steps : List Step := [.borrow take,.route (pack 2 1),.giveBack 1]
private def arg : Root := .input (0,field 0)
private def child : Origin := ⟨some arg,[1],true⟩

-- No Copy or writes to the mutable wrapper are required. The reference
-- returned inside Shared retains both the input field and the new loan.
theorem shared_covered : LinkedCrateCoverage #[shared] facts := by
  refine ⟨by decide +kernel,?_⟩
  intro i hi
  obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  let f := (linkedFunction #[shared] 0).get (by decide +kernel)
  have arity : f.parameters.length = 1 := by decide +kernel
  let issued := issue (Flow.initial src f) take false
  have argKind : src.kind (0,field 0) = some true := by decide +kernel
  have resultKind : src.kind (1,field 0) = some false := by decide +kernel
  have atChild : issued.lookup (2,[]) = some child := by
    change some (originOf (Flow.initial src f) take) = some child
    have fields : src.fields 0 = [(field 0,true)] := by decide +kernel
    simp [originOf,loanKeys,take,get,parents,dereferences,field,Flow.initial,initialAt,arity,
      Source.kind,fields, child,arg]
  have ready : Ready issued child := by
    refine ⟨rfl,?_⟩
    intro k mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨take,rfl⟩
  refine ⟨f,(Option.some_get _).symm,single steps,single_checks ?_ ?_ ?_⟩
  · refine ⟨fun i => i = 0,rfl,?_⟩
    rintro _ rfl
    refine ⟨steps,[],rfl,by decide +kernel,by simp,?_,?_,by decide +kernel,?_⟩
    · intro i u h
      simp [steps,take,get,Step.events,Loan.issue,Loan.bindChild,pack,Route.events,
        Input.event]
        at h
      rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide +kernel
    · simp [steps]
    · intro _ _; rw [arity]; rfl
  · change Follows src f (Flow.initial src f) steps
    refine ⟨⟨rfl,by decide,rfl,⟨?_,trivial⟩,trivial⟩,?_,⟨arity.symm,?_⟩,trivial⟩
    · refine ⟨⟨some arg,[],true⟩,true,?_,⟨rfl,by simp⟩,Source.accessKind_of_kind argKind,fun _ => rfl⟩
      change (Flow.initial src f).lookup (0,field 0) = _
      simp [Flow.initial,initialAt,arity,argKind,arg]
    · refine ⟨?_,.inl (by decide),.inl (by decide),?_,?_,by simp [pack]⟩
      · intro op h
        obtain rfl := List.mem_singleton.mp h
        refine ⟨trivial,?_⟩
        intro item h
        change item ∈ [((2,[]),false)] at h
        obtain rfl := List.mem_singleton.mp h
        exact ⟨⟨child,false,atChild,ready,rfl,id⟩,by simp⟩
      · intro item mem
        rw [show src.components (pack 2 1).dest = [((1,field 0),false)] by decide +kernel] at mem
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨_,.head _⟩
      · intro s dst pair
        simp [pack] at pair
        obtain ⟨rfl,rfl⟩ := pair
        exact ⟨⟨_,.head _,by decide⟩,by decide,child,false,atChild,ready,rfl,resultKind,trivial,by simp⟩
    · intro p m kind
      cases p with
      | nil => contradiction
      | cons a p =>
          change (src.fields 1).lookup (a :: p) = some m at kind
          rw [show src.fields 1 = [(field 0,false)] by decide +kernel] at kind
          by_cases h : a :: p = field 0
          · rw [h]
            simp only [show src.conditional (1,[]) (1,field 0) = false by decide +kernel,
              Bool.false_and,Bool.false_eq_true,ite_false]
            exact ⟨child,arg,atChild,ready,rfl,by simp [arg,Root.Within,arity],rfl,trivial⟩
          simp [List.lookup,beq_eq_false_iff_ne.mpr h] at kind
  · intro i _
    rw [arity]
    match i with
    | 0 => exact ⟨⟨trivial,by intro h; contradiction⟩,initial_allowed _,trivial⟩
    | 1 | 2 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | _ + 3 => trivial

end Tests.Rust.Routes.Wrapper

namespace Tests.Rust.Routes.Projected

open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places
open Rust.Coverage.Origins
open Rattle.Typing (Side)

private def receiver : Loan := ⟨0,1,4,field 0,true⟩

private def view (p : Path) : Route :=
  ⟨[⟨(1,[]),true⟩],(2,[]),[((1,[]),(2,[])),
    ((1,.behind :: (field 1 ++ field 0)),(2,.behind :: field 0))],
    [((1,[]),.views ⟨[((2,[]),p)],none⟩)],[],[],none⟩

private def returned := view (field 1)

private def places (different := false) : Source := {
  accesses := fun _ _ => none
  permissions := fun _ _ => ⟨True,True⟩
  outlivesResult := fun _ => False
  reference := fun i => if i == 1 || i == 2 then some true else none
  fields := fun
    | 0 => [(field 0 ++ field 1 ++ field 0,false)]
    | 1 => [(.behind :: (field 1 ++ field 0),false)]
    | 2 => [(.behind :: field 0,false)]
    | _ => []
  regions := {region := fun (i,_) => if different && i == 2 then some 1 else none} }

private def permits (step : Step) (r := returned) (different := false)
    (intervening : List Step := []) : Bool :=
  let src := places different
  let first := Flow.update (initialAt src 0) step
  let after := Flow.update (intervening.foldl Flow.update first) (.route r)
  ownerPath after 2 0 == field 0 ++ field 1 &&
    (localStore src after (2,[.behind])).isSome

example : permits (.borrow receiver) := by decide +kernel
example : permits (.reserve receiver) (intervening := [.activate receiver]) := by decide +kernel
example : !permits (.reserve receiver) := by decide +kernel
example : !permits (.borrowParts receiver (field 1) []) := by decide +kernel
example : !permits (.borrow receiver) (intervening := [.write 1 []]) := by decide +kernel
example : !permits (.borrow receiver) (intervening := [.finish 0 4]) := by decide +kernel
example : !permits (.borrow receiver) (different := true) := by decide +kernel
example : !permits (.borrow receiver) (r := view (field 0)) := by decide +kernel
example : !permits (.borrow receiver) (r := view [.behind]) := by decide +kernel
example : !permits (.borrow receiver) (r := ⟨returned.arguments,returned.dest,returned.links,[],[],[],none⟩) := by decide +kernel
example : !permits (.borrow receiver) (r :=
    ⟨[⟨(1,[]),false⟩],returned.dest,returned.links,returned.requires,[],[],none⟩) := by decide +kernel

end Tests.Rust.Routes.Projected
