-- Local: Conditional moves in Rust 1.100.1, before and after tracking the drop flag.
import Rust.Proofs.BorrowSafety.Initialization
import Rust.Proofs.Coverage.Diagnostics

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
    : AllowedAt p.metadata 2 env s := by
  simp [live] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [plan,start,keep,skip,testFlag,drop,ret] at mem
  all_goals repeat' (apply Or.elim mem <;> clear mem <;> intro mem)
  all_goals subst s; exact ⟨rfl,trivial⟩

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

end Tests.Rust.Flags
