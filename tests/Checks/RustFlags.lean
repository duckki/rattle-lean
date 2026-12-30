-- Local: Conditional moves in Rust 1.100.1, before and after tracking the drop flag.
import Rust.Proofs.BorrowSafety.Initialization
import Rust.Proofs.Coverage.Diagnostics
import Rust.Proofs.Coverage.LoanPaths

namespace Tests.Rust.Flags
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places Rust.Coverage
open Rust.Translation Miri.MIR
set_option maxHeartbeats 4000000

private def assign (i : Nat) (r : Rvalue) : Statement :=
  ⟨⟨⟨0⟩,0⟩,.Assign ⟨i,#[]⟩ r⟩

private def set (v : Nat) :=
  assign 4 (.Use (.Constant ⟨⟨0⟩,none,.Val (.Scalar (.Int v 1)) 2⟩) .Yes)

private def take (i : Nat) := Operand.Move ⟨i,#[]⟩

private def switch (i a b : Nat) :=
  TerminatorKind.SwitchInt (.Copy ⟨i,#[]⟩) ⟨#[.Case 0 a],b⟩

private def block (xs : Array Statement) (t : TerminatorKind) : BasicBlock :=
  ⟨xs,⟨⟨⟨0⟩,0⟩,t⟩,false⟩

def maybe : Rust.MIR.Function :=
  ⟨
    "maybe",
    0,
    #[.boxed 3,.aggregate .option [0],.bool,.int .u8],
    ⟨
      .Runtime .Optimized,
      2,
      none,
      #[1,0,2,0,2],
      #[
        block #[set 0,set 1] (switch 2 2 1),
        block
          #[
            set 0,
            assign 3 (.Use (take 1) .Yes),
            assign 0 (.Aggregate (.Adt 1 1 #[.Type 0] none none) #[take 3])
          ]
          (.Goto 3 #[]),
        block #[assign 0 (.Aggregate (.Adt 1 0 #[.Type 0] none none) #[])] (.Goto 3 #[]),
        block #[] (switch 4 4 5),
        block #[] .Return,
        block #[] (.Drop ⟨1,#[]⟩ 4 .Continue false none)
      ]
    ⟩,
    #[]
  ⟩

private def discriminant : Rust.MIR.Function :=
  let check := block #[assign 5 (.Discriminant ⟨0,#[]⟩)] (switch 5 4 5)
  {maybe with body := {maybe.body with
    locals := maybe.body.locals.push 3
    basicBlocks := maybe.body.basicBlocks.set! 3 check}}

private def tagEdges (i : Nat) (events : List Event) (edges : List Nat) :=
  (Flags.refined discriminant [0] 18 (fun _ => some (events,edges)) i).map Prod.snd

-- The result local is logical slot two. Only an actual final write
-- to the whole result can establish a constructor tag on the jump.
example : Flags.Tags.candidates discriminant = [0] := by decide +kernel
example : tagEdges 1 [(2,⟨[],.write⟩)] [3] = some [39] := by decide +kernel
example : tagEdges 2 [(2,⟨[],.write⟩)] [3] = some [21] := by decide +kernel
example : tagEdges 1 [(0,⟨[],.write⟩)] [3] = some [3] := by decide +kernel
example : tagEdges 1 [(2,⟨[.left],.write⟩)] [3] = some [3] := by decide +kernel
example : tagEdges 1 [(2,⟨[],.write⟩),(2,⟨[],.lend 1⟩)] [3] = some [3] := by decide +kernel
example : Flags.Tags.constructor (block #[assign 0 (.Aggregate (.Adt 1 2 #[] none none) #[])]
    (.Goto 3 #[])) 0 = none := by decide +kernel
example : Flags.Tags.constructor (block #[assign 0 (.Aggregate (.Adt 1 0 #[] none none) #[])]
    .Return) 0 = none := by decide +kernel

private def testTag : List Event := [(2,⟨[],.inspect⟩),(5,⟨[],.write⟩),(5,⟨[],.copy⟩)]
example : tagEdges 39 testTag [4,5] = some [41] := by decide +kernel
example : tagEdges 21 testTag [4,5] = some [22] := by decide +kernel
example : tagEdges 3 testTag [4,5] = some [22,41] := by decide +kernel
example : tagEdges 39 ((2,⟨[],.write⟩) :: testTag) [4,5] = some [22,41] := by decide +kernel

-- If a local constructor has already selected a single target,
-- preserve the tag at that target even after the old flag is reset.
example : tagEdges 39 ((2,⟨[],.write⟩) :: testTag) [4] = some [22] := by decide +kernel
example : tagEdges 3 testTag [5] = some [41] := by decide +kernel
example : tagEdges 3 testTag [7] = some [7] := by decide +kernel
example : tagEdges 3 testTag [4,7] = some [4,7] := by decide +kernel

-- A drop of another local preserves private flags, including on the
-- synthetic return edge. A borrow of the flag itself disables refinement.
example : Flags.candidates maybe = [4] := by decide +kernel
example : Flags.refined maybe [4] 18 (fun _ => some ([],[4])) 41 = some ([],[40]) :=
  by decide +kernel
example : Flags.refined maybe [4] 18 (fun _ => some ([],[4])) 42 = some ([],[40]) :=
  by decide +kernel

private def exposed := {maybe with body := {maybe.body with
  basicBlocks := maybe.body.basicBlocks.push
    (block #[assign 3 (.RawPtr .Mut ⟨4,#[]⟩)] .Return)}}

example : Flags.candidates exposed = [] := by decide +kernel
example : Flags.refined exposed [4] 21 (fun _ => some ([],[4])) 47 = some ([],[4]) :=
  by decide +kernel

private def combined :=
  {discriminant with body := {discriminant.body with
    basicBlocks := discriminant.body.basicBlocks.set! 4 (block #[] (switch 4 1 2))}}

private def joint (flags : List Nat) (i : Nat) (events : List Event) (edges : List Nat) :=
  (Flags.refined combined flags 18 (fun _ => some (events,edges)) i).map Prod.snd

-- A constructor and a flag assignment in the same row establish both
-- facts, irrespective of the digit order in the path index.
example : joint [4,0] 1 [(2,⟨[],.write⟩)] [3] = some [129] := by decide +kernel
example : joint [0,4] 1 [(2,⟨[],.write⟩)] [3] = some [93] := by decide +kernel
example : joint [4,0] 129 testTag [4,5] = some [131] := by decide +kernel
-- With only the Boolean known, both variants remain possible. Each
-- successor retains the Boolean, including across the next switch.
example : joint [4,0] 39 testTag [4,5] = some [94,149] := by decide +kernel
example : joint [4,0] 94 [(4,⟨[],.copy⟩)] [1,2] = some [92] := by decide +kernel
example : joint [4,0] 4 [(4,⟨[],.copy⟩)] [1,2] = some [1,2] := by decide +kernel
-- Adding a tag must never make an exposed Boolean private.
example : Flags.refined exposed [4,0] 21 (fun _ => some ([],[4])) 47 = some ([],[4]) :=
  by decide +kernel

private def flagField : Place := ⟨1,#[.Deref,.Downcast none 1,.Field 0 1]⟩

private def fieldConstant (v : Nat) : Statement :=
  Statement.mk ⟨⟨0⟩,0⟩
    (.Assign flagField (.Use (.Constant ⟨⟨0⟩,none,.Val (.Scalar (.Int v 1)) 1⟩) .Yes))

private def projectedWith (writes : Array Statement) : Rust.MIR.Function :=
  let test := TerminatorKind.SwitchInt (.Copy flagField) ⟨#[.Case 0 2],3⟩
  ⟨"field",0,#[.unit,.bool,.aggregate .option [1],.ref .Mut 2],
    ⟨.Runtime .Optimized,1,none,#[0,3],
      #[block writes (.Goto 1 #[]),block #[] test,block #[] .Return,block #[] .Return]⟩,#[]⟩

private def projected := projectedWith #[fieldConstant 1]

private def flagPath : Path := .behind :: .right :: field 0

private def projectedEdges (j : Nat) (xs : List Event) (ns : List Nat := [2,3]) :=
  (Flags.refined projected [3] 12 (fun _ => some (xs,ns)) j).map Prod.snd

-- The field on the first edge is known true. The same switch with
-- an unknown value, a changed parent or no matching read keeps both
-- exits. A sibling write leaves the recorded field intact.
example : Flags.projectedFlags projected = [3] := by decide +kernel
example : projectedEdges 0 [(0,⟨flagPath,.write⟩)] [1] = some [25] := by decide +kernel
example : projectedEdges 25 [(0,⟨flagPath,.copy⟩)] = some [27] := by decide +kernel
example : projectedEdges 1 [(0,⟨flagPath,.copy⟩)] = some [2,3] := by decide +kernel
example : projectedEdges 25 [] = some [26,27] := by decide +kernel
example : projectedEdges 25 [(0,⟨[.behind],.write⟩),(0,⟨flagPath,.copy⟩)] = some [2,3] :=
  by decide +kernel
example : projectedEdges 25 [(0,⟨flagPath,.lend 7⟩),(0,⟨flagPath,.copy⟩)] = some [2,3] :=
  by decide +kernel
example : projectedEdges 25 [(0,⟨.behind :: .right :: field 1,.write⟩),(0,⟨flagPath,.copy⟩)] =
    some [27] := by decide +kernel

-- An entry proposal applies only to the named test, and a reaching
-- store overrides the proposed value. The dispatcher checks whether
-- the corresponding input and edge evidence is actually available.
private def proposed (bit : Bool) (row : Nat) (read := true) :=
  let flags := [Flags.excluding projected 3 bit]
  let xs : List Event := if read then [(0,⟨flagPath,.copy⟩)] else []
  (Flags.refined projected flags 12 (fun _ => some (xs,[2,3])) row).map Prod.snd

example : proposed true 1 = some [2] := by decide +kernel
example : proposed false 1 = some [3] := by decide +kernel
example : proposed true 25 = some [27] := by decide +kernel
example : proposed false 13 = some [14] := by decide +kernel
example : proposed true 1 false = some [2,3] := by decide +kernel

-- A parent write cannot reset the flag to the entry condition.
example : Flags.refined projected [Flags.excluding projected 3 true] 12
    (fun _ => some ([(0,⟨[.behind],.write⟩),(0,⟨flagPath,.copy⟩)],[2,3])) 25 = none :=
  by decide +kernel

example : Flags.refined projected [Flags.excluding projected 3 true] 12
    (fun _ => some ([(0,⟨[.behind],.write⟩),(0,⟨flagPath,.copy⟩)],[2,3])) 1 = none :=
  by decide +kernel
example : Flags.refined projected [Flags.excluding projected 3 true] 12
    (fun _ => some ([(0,⟨[],.write⟩),(0,⟨flagPath,.copy⟩)],[2,3])) 1 =
      some ([(0,⟨[],.write⟩),(0,⟨flagPath,.copy⟩)],[2]) := by decide +kernel

-- Repeated constant stores use the final value only when all of the
-- overlapping changes match. An unmatched write or loan loses the fact.
private def twice (a b : Nat) (xs : List Event) :=
  let m := projectedWith #[fieldConstant a,fieldConstant b]
  Flags.fieldStep m 0 (0,flagPath) (some true) xs

private def fieldChange : Event := (0,⟨flagPath,.write⟩)

example : twice 1 0 [fieldChange,fieldChange] = some false := by decide +kernel
example : twice 0 1 [fieldChange,fieldChange] = some true := by decide +kernel
example : twice 0 1 [fieldChange] = none := by decide +kernel
example : twice 1 0 [fieldChange,fieldChange,fieldChange] = none := by decide +kernel
example : twice 0 1 [fieldChange,(0,⟨[.behind],.write⟩)] = none := by decide +kernel
example : twice 1 0 [fieldChange,(0,⟨flagPath,.lend 3⟩)] = none := by decide +kernel
example : twice 1 2 [fieldChange,fieldChange] = none := by decide +kernel

def facts (_ : Nat) : BorrowEvidence where
  permissions i _ := ⟨i = 1 ∨ i = 4,i = 4⟩
  outlives _ := False
  flags := [4]

private def p := (facts 0).project #[maybe] 0
private def start : List Step := [.write 4 [],.write 4 [],.read 1 [] false]

private def keep : List Step :=
  [.write 4 [],.read 0 [] true,.write 3 [],.read 3 [] true,.write 2 []]

private def skip : List Step := [.write 2 []]
private def testFlag : List Step := [.read 4 [] false]
private def drop : List Step := [.read 0 [] true]
private def ret : List Step := [.read 2 [] true]

-- Row ids are bb + 18 * state. In particular, both copies of bb3
-- execute the very same switch arm. Only one can reach the drop.
private def plan : Plan
  | 0 => start
  | 37 => keep
  | 38 => skip
  | 21 | 39 => testFlag
  | 41 => drop
  | _ => ret

private def edges : Nat → List Nat
  | 0 => [38,37]
  | 37 => [21]
  | 38 => [39]
  | 21 => [22]
  | 39 => [41]
  | 41 => [4]
  | _ => []

private def past : Nat → List Step
  | 37 | 38 => start
  | 21 => start ++ keep
  | 39 => start ++ skip
  | 22 => start ++ keep ++ testFlag
  | 41 => start ++ skip ++ testFlag
  | 4 => start ++ skip ++ testFlag ++ drop
  | _ => []

private def live := [0,37,38,21,39,22,41,4]

private theorem row (b : Nat) (h : b ∈ live)
    : p.rows b = some ((plan b).flatMap Step.source,edges b) := by
  simp [live] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem seen {b prior} (h : Flow.Visit p.rows plan b prior)
    : b ∈ live ∧ prior = past b := by
  induction h with
  | start => exact ⟨by decide,rfl⟩
  | @next i j prior xs js _ found mem ih =>
      obtain ⟨hi,rfl⟩ := ih
      cases Option.some.inj ((row i hi).symm.trans found)
      simp [live] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [edges] at mem
      all_goals first
        | obtain rfl := mem; exact ⟨by decide,rfl⟩
        | rcases mem with rfl|rfl <;> exact ⟨by decide,rfl⟩

private theorem aligned (b) (h : b ∈ live)
    : DescribesRow p.metadata 2 5 b (plan b) ((plan b).flatMap Step.source)
        (edges b) := by
  simp [live] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    refine ⟨rfl,?_,?_,by decide +kernel,fun _ impossible => by contradiction⟩
    · intro i u mem
      simp [plan,start,keep,skip,testFlag,drop,ret,Step.events] at mem
      repeat' (apply Or.elim mem <;> clear mem <;> intro mem)
      all_goals obtain ⟨rfl,_⟩ := mem; decide
    · simp [plan,start,keep,skip,testFlag,drop,ret]

private theorem allowed (b) (h : b ∈ live) (env : Environment) (s) (mem : s ∈ plan b)
    : JointStep p.metadata 2 env s := by
  have groups : p.metadata.storageGroups = [] := by decide +kernel
  simp [live] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [plan,start,keep,skip,testFlag,drop,ret] at mem
  all_goals repeat' (apply Or.elim mem <;> clear mem <;> intro mem)
  all_goals
    subst s
    exact jointStep_iff.mpr ⟨⟨rfl,trivial⟩,by simp [CompatibleStorage,groups],fun _ => rfl⟩

private theorem place (b) (h : b ∈ live) (i : Nat) (lt : i < 5)
    : AcceptsFrom (p.metadata.permissions i) (decide (i < 2))
        (uses (past b ++ plan b) i) := by
  have five : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  simp [live] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases five with rfl|rfl|rfl|rfl|rfl
  all_goals
    first
    | trivial
    | exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | exact ⟨⟨.inl rfl,by intro bad; contradiction⟩,initial_allowed _,trivial⟩
    | repeat' first
        | exact trivial
        | refine ⟨⟨rfl,by intro bad; contradiction⟩,initial_allowed _,?_⟩
        | exact ⟨⟨.inr rfl,by intro bad; contradiction⟩,initial_allowed _,trivial⟩

theorem source_checked : SourceChecked #[maybe] facts := by
  intro i src atIndex
  have hi := (Array.getElem?_eq_some_iff.mp atIndex).choose
  obtain rfl : i = 0 := by simpa using hi
  cases atIndex
  refine ⟨by decide +kernel,plan,?_⟩
  change ¬ Diagnostic p.metadata p.rows 2 5 plan
  intro bad
  cases bad with
  | missing v none =>
      rw [row _ (seen v).1] at none
      contradiction
  | mismatch v found wrong =>
      have h := (seen v).1
      cases Option.some.inj ((row _ h).symm.trans found)
      exact wrong (aligned _ h)
  | origin v eq wrong =>
      apply wrong
      apply allowed _ (seen v).1
      rw [eq]; simp
  | place v lt wrong =>
      obtain ⟨h,rfl⟩ := seen v
      exact wrong ((trace_characterization _ _ _).mp (place _ h _ lt))

theorem open_covered (env) : OpenCrateCoverage #[maybe] env facts :=
  open_coverage_of_source_checked _ _ source_checked env

theorem linked : LinkedFrames #[maybe] := by
  refine ⟨by decide +kernel,?_⟩
  intro i src atIndex
  have hi := (Array.getElem?_eq_some_iff.mp atIndex).choose
  obtain rfl : i = 0 := by simpa using hi
  cases atIndex
  let f := (linkedFunction #[maybe] 0).get (by decide +kernel)
  exact ⟨f,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem covered : LinkedCrateCoverage #[maybe] facts :=
  linked_coverage_of_source_checked _ _ linked source_checked

def coarse (i : Nat) := {facts i with flags := []}

-- Without path specialization the walk 0,1,3,5 moves the box into
-- Some and drops it a second time. No placement of loan ends can help.
theorem untracked : ¬ LinkedCrateCoverage #[maybe] coarse := by
  intro all
  obtain ⟨f,found,safe⟩ := all.2 0 (by decide)
  obtain ⟨fn,get,_,bound⟩ := linked.2 0 maybe rfl
  cases Option.some.inj (found.symm.trans get)
  let s := (coarse 0).source #[maybe] 0
  let events := fun (xs : List Step) => xs.flatMap Step.source
  let trace := events start ++ (events keep ++ (events testFlag ++ events drop))
  have row (b : Nat) : s.accesses f b = ((coarse 0).project #[maybe] 0).rows b := by
    simp [s,BorrowEvidence.source,Projection.bind,found,guard]
  have bad : Walk (s.accesses f) 0 trace :=
    .edge (j := 1) (next := [2,1]) (xs := events start) (by rw [row]; decide +kernel) (by decide)
      (.edge (j := 3) (next := [3]) (xs := events keep) (by rw [row]; decide +kernel) (by decide)
        (.edge (j := 5) (next := [4,5]) (xs := events testFlag) (by rw [row]; decide +kernel)
          (by decide) (.stop (next := [4]) (by rw [row]; decide +kernel))))
  have impossible :=
    after_move s f (fun i => onLocal i trace) ⟨_,bad,fun _ _ => rfl⟩ safe 0
      (Nat.lt_of_lt_of_le (show 0 < maybe.body.locals.size by decide) bound) [] [⟨[],.move⟩] ⟨[],.move⟩ [] rfl rfl
  contradiction

-- The tag of an inline enum has its own path, past the final
-- variant. Keep all address reads, including a pointer register.
private def tagged : Rust.MIR.Function :=
  ⟨"tag",0,#[.unit,.aggregate .option [0],.aggregate (.tuple 1) [1]],
    ⟨.Runtime .Optimized,0,none,#[0,2],#[]⟩,#[]⟩

private def selectTag (i : Nat) (path : Path) (a : Access) :=
  projectedTag tagged ⟨1,#[.Field i 1]⟩ [(3,⟨[],.copy⟩),(1,⟨path,a⟩)]

example : selectTag 0 (field 0) .inspect =
    [(3,⟨[],.copy⟩),(1,⟨field 0 ++ [.right,.right],.inspect⟩)] := by decide +kernel
example : selectTag 1 (field 0) .inspect =
    [(3,⟨[],.copy⟩),(1,⟨field 0,.inspect⟩)] := by decide +kernel
example : selectTag 0 (field 0) .move =
    [(3,⟨[],.copy⟩),(1,⟨field 0,.move⟩)] := by decide +kernel
example : selectTag 0 [.behind] .inspect =
    [(3,⟨[],.copy⟩),(1,⟨[.behind],.inspect⟩)] := by decide +kernel

-- Two branches share one successor. Key 7 reaches every arm of
-- both branches. Key 8 reaches only the first pair, so retaining
-- it on either of those arms would schedule a spurious end.
private def arriving (j : Nat) : Option (List Rattle.Typing.Key) := do
  let rows : List (Nat × List Step × List Nat) := [
    (0,[.borrow ⟨0,1,7,[],false⟩],[1,2]),
    (1,[.borrow ⟨2,3,8,[],false⟩],[3,4]),
    (2,[],[4,5]), (3,[],[]), (4,[],[]), (5,[],[])]
  let groups := LoanPaths.branchGroups (rows.map (·.2.2))
  let known ← LoanPaths.arrivals [] rows groups 8
  return (← known[j]?).map (·.key)

example : [3,4,5].map arriving = [some [7],some [7],some [7]] := by decide +kernel

end Tests.Rust.Flags
