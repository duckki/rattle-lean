-- Local: Whole-function borrow safety for Rust 1.100.1 dynamic indexing of shared references.
import Rust.Proofs.Coverage.Rebinding
import Rust.Proofs.BorrowSafety.Alternatives

namespace Tests.Rust.Index
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places Rust.Coverage
open Rust.Translation Miri.MIR
set_option maxHeartbeats 2500000

private def info : SourceInfo := ⟨⟨0⟩,0⟩
private def index : Operand := .Copy ⟨2,#[]⟩
private def lengthOp : Operand := .Constant ⟨⟨0⟩,none,.Val (.Scalar (.Int 2 8)) 3⟩

def mir : Rust.MIR.Function :=
  let test : Statement := ⟨info,.Assign ⟨3,#[]⟩ (.BinaryOp .Lt index lengthOp)⟩
  let check :=
    TerminatorKind.Assert (.Move ⟨3,#[]⟩) true (.BoundsCheck lengthOp index) 1 .Continue
  let take : Statement := ⟨info,.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨1,#[.Index 2]⟩) .Yes)⟩
  ⟨
    "ref_index",
    0,
    #[.bool,.ref .Not 0,.array 1 2,.int .usize],
    ⟨
      .Runtime .Optimized,
      2,
      none,
      #[1,2,3,0],
      #[⟨#[test],⟨info,check⟩,false⟩,⟨#[take],⟨info,.Return⟩,false⟩]
    ⟩,
    #[]
  ⟩

def facts (_ : Nat) : BorrowEvidence where
  permissions i p := ⟨i = 1 ∨ (i = 0 ∧ p = [.left]),False⟩
  outlives i := i = 0
  info := {regions := {region := fun _ => some 0}}

private def elem (n : Nat) : Slot := (0,elementSlot n)
private def result : Slot := (2,[])

private def get : Route :=
  ⟨
    [⟨(1,[]),false⟩,⟨(0,[.left]),false⟩],
    result,[(elem 0,result),(elem 1,result)],[],[],[],
    none
  ⟩

private def src := (facts 0).source #[mir] 0

private def fn :=
  {
    (linkedFunction #[mir] 0).get (by decide +kernel) with
      parameters := [.generic 3,.usize]
  }

private def before : List Step := [.read 1 [] false,.write 3 [],.read 3 [] true]
private def afterCheck : List Step := [.route get,.giveBack 2]

private def graph : Graph Step
  | 0 => some (before,[1])
  | 1 => some (afterCheck,[])
  | _ => none

private theorem matched : Matches src fn graph := by
  refine ⟨fun b => b = 0 ∨ b = 1,.inl rfl,?_⟩
  rintro _ (rfl|rfl)
  · refine ⟨before,[1],rfl,by decide +kernel,by simp,?_,by simp [before],rfl,by simp⟩
    intro i u h
    simp [before,Step.events] at h
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide +kernel
  · refine ⟨afterCheck,[],rfl,by decide +kernel,by simp,?_,by simp [afterCheck],
      by decide +kernel,?_⟩
    · intro i u h
      simp [afterCheck,Step.events,get,Route.events,Input.event,result] at h
      rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide +kernel
    · rw [show fn.parameters.length = 2 by decide +kernel]
      exact fun _ _ => rfl

private def env := before.foldl Flow.update (Flow.initial src fn)
private def original (n : Nat) : Origin := ⟨some (.input (elem n)),[],true⟩

private theorem ready (e : Environment) (n : Nat) : Ready e (original n) :=
  ⟨rfl,by simp [original]⟩

private theorem canTake : CanRoute src env get := by
  refine ⟨?_,.inl (by decide),.inr ?_,?_,?_,by simp [get]⟩
  · intro op h
    simp [get] at h
    rcases h with rfl|rfl
    · exact ⟨rfl,trivial⟩
    refine ⟨trivial,?_⟩
    intro pair hp
    change pair ∈ [(elem 0,false),(elem 1,false)] at hp
    simp at hp
    rcases hp with rfl|rfl
    · exact ⟨⟨original 0,false,rfl,ready _ _,rfl,id⟩,fun _ _ => rfl⟩
    · exact ⟨⟨original 1,false,rfl,ready _ _,rfl,id⟩,fun _ _ => rfl⟩
  · intro s t d hs ht _
    simp [get] at hs ht
    rcases hs with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rcases ht with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact ⟨rfl,rfl,original 0,original 0,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,original 0,original 1,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,original 1,original 0,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,original 1,original 1,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro pair hp
    change pair ∈ [(result,false)] at hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨_,.head _⟩
  · intro s d h
    simp [get] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨⟨_,.tail _ (.head _),by decide⟩,by decide,original 0,false,rfl,ready _ _,
        rfl,rfl,⟨0,rfl,.refl _⟩,by simp⟩
    · exact ⟨⟨_,.tail _ (.head _),by decide⟩,by decide,original 1,false,rfl,ready _ _,
        rfl,rfl,⟨0,rfl,.refl _⟩,by simp⟩

private theorem escapes : Escapes src fn (route env get) result :=
  ⟨original 0,.input (elem 0),rfl,ready _ _,rfl,by decide +kernel,rfl,0,rfl,.refl _⟩

-- The representative is the first element. The theorem must also
-- justify the second element, which is never selected by List.find?.
example
    : ∃ o root,
        env.lookup (elem 1) = some o
        ∧ Ready env o
        ∧ o.root = some root
        ∧ Root.InScope fn root
        ∧ Root.MayReturn src result root
        ∧ src.regions.Satisfies (some root) (src.regions.region result) :=
  alternative_escape src fn env get canTake _ _ (.tail _ (.head _)) escapes

-- Altering the lifetime of only the second element prevents the
-- projection from using the first as a representative.
private def distinct : Regions where
  region s := if s = elem 1 then some 1 else some 0

example : ¬ CanRoute {src with regions := distinct} env get := by
  intro ok
  have uniform := ok.2.2.1.resolve_left (by decide)
  obtain ⟨_,_,a,b,ha,hb,_,_,same,_⟩ :=
    uniform (elem 0) (elem 1) result (.head _) (.tail _ (.head _)) (by decide)
  have e0 : env.lookup (elem 0) = some (original 0) := rfl
  have e1 : env.lookup (elem 1) = some (original 1) := rfl
  cases Option.some.inj (e0.symm.trans ha)
  cases Option.some.inj (e1.symm.trans hb)
  contradiction

theorem covered : LinkedCrateCoverage #[mir] facts := by
  refine ⟨by decide +kernel,?_⟩
  intro i hi
  obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  refine ⟨
    fn,
    by decide +kernel,
    graph,
    linear_checks (xs := before ++ afterCheck) matched ?_ ?_ ?_
  ⟩
  · apply (follows_append _ _ _ _ _).mpr
    refine ⟨⟨⟨rfl,trivial⟩,⟨rfl,trivial⟩,⟨rfl,trivial⟩,trivial⟩,canTake,⟨?_,?_⟩,trivial⟩
    · decide +kernel
    · intro p m kind
      cases p
      case nil => exact escapes
      case cons => contradiction
  · intro j _
    rw [show fn.parameters.length = 2 by decide +kernel]
    match j with
    | 0 => exact ⟨⟨.inr ⟨rfl,rfl⟩,by intro h; contradiction⟩,initial_allowed _,trivial⟩
    | 1 =>
        exact ⟨
          ⟨.inl rfl,by intro h; contradiction⟩,
          initial_allowed _,
          ⟨.inl rfl,by intro h; contradiction⟩,
          initial_allowed _,
          trivial
        ⟩
    | 2 | 3 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | _ + 4 => trivial
  · intro xs path
    cases path with
    | stop row sub => cases row; exact sub.trans (List.prefix_append _ _)
    | edge row step rest =>
        cases row
        obtain rfl := List.mem_singleton.mp step
        cases rest with
        | stop row sub => cases row; exact (List.prefix_append_right_inj _).mpr sub
        | edge row step => cases row; contradiction

end Tests.Rust.Index

namespace Tests.Rust.Index
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places Rust.Coverage
open Rust.Translation Miri.MIR
set_option maxHeartbeats 4000000

-- Each element may have a different origin. The second lifetime only
-- needs to outlive the result. No equality between the two is required.
def distinctFacts (long : Prop) (_ : Nat) : BorrowEvidence :=
  {
    facts 0 with
      distinguishOrigins := true
      info := {regions := {distinct with bound := fun a b => a = 1 ∧ b = 0 ∧ long}}
  }

private def separate (long : Prop) := (distinctFacts long 0).source #[mir] 0
private def selected (i : Nat) := {get with links := [(elem i,result)]}
private def done (i : Nat) : List Step := [.route (selected i),.giveBack 2]

private def casesGraph : Graph Step
  | 0 => some ([],[6])
  | 6 => some (before,[1])
  | 1 => some ([],[7,13])
  | 7 => some (done 0,[])
  | 13 => some (done 1,[])
  | _ => none

private theorem casesMatch : Matches (separate True) fn casesGraph := by
  refine ⟨fun i => i ∈ [0,6,1,7,13],by decide,?_⟩
  intro i h
  simp at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨[],[6],rfl,by decide +kernel,by simp,by simp,by simp,rfl,by simp⟩
  · refine ⟨before,[1],rfl,by decide +kernel,by simp,?_,by simp [before],rfl,by simp⟩
    intro i u mem
    simp [before,Step.events] at mem
    rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide +kernel
  · exact ⟨[],[7,13],rfl,by decide +kernel,by simp,by simp,by simp,rfl,by simp⟩
  all_goals
    refine ⟨_,[],rfl,by decide +kernel,by simp,?_,by simp [done],by decide +kernel,?_⟩
    · intro i u mem
      simp [done,selected,get,result,Step.events,Route.events,Input.event] at mem
      rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide +kernel
    · rw [show fn.parameters.length = 2 by decide +kernel]
      exact fun _ _ => rfl

private theorem exitOk (i : Nat) (hi : i = 0 ∨ i = 1)
    : ValidBlock (separate True) fn ((entry (separate True) fn).after before)
        (done i) := by
  have fits : (separate True).regions.Satisfies (original i).root
      ((separate True).regions.region result) := by
    rcases hi with rfl|rfl
    · exact ⟨0,rfl,.refl _⟩
    · exact ⟨1,rfl,.declared ⟨rfl,rfl,trivial⟩⟩
  have look : env.lookup (elem i) = some (original i) := by rcases hi with rfl|rfl <;> rfl
  have transfer : CanRoute (separate True) env (selected i) := by
    refine ⟨?_,.inl (by change _ ∉ ([] : Path); decide),.inl (by simp [selected]),?_,?_,by simp [selected,get]⟩
    · intro op h
      simp [selected,get] at h
      rcases h with rfl|rfl
      · exact ⟨rfl,trivial⟩
      refine ⟨trivial,?_⟩
      intro pair hp
      change pair ∈ [(elem 0,false),(elem 1,false)] at hp
      simp at hp
      rcases hp with rfl|rfl
      · exact ⟨⟨original 0,false,rfl,ready _ _,rfl,id⟩,fun _ _ => rfl⟩
      · exact ⟨⟨original 1,false,rfl,ready _ _,rfl,id⟩,fun _ _ => rfl⟩
    · intro item mem
      change item ∈ [(result,false)] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_,.head _⟩
    · intro s d h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      refine ⟨⟨_,.tail _ (.head _),?_⟩,by change Under result result; decide,original i,false,look,ready _ _,?_,rfl,fits,by simp⟩
      · rcases hi with rfl|rfl <;> decide
      · rcases hi with rfl|rfl <;> rfl
  refine ⟨⟨transfer,⟨by decide +kernel,?_⟩,trivial⟩,?_⟩
  · intro p m kind
    cases p
    case cons => contradiction
    refine ⟨original i,.input (elem i),?_,ready _ _,rfl,?_,rfl,fits⟩
    · rcases hi with rfl|rfl <;> rfl
    · change 0 < fn.parameters.length
      decide +kernel
  · intro j _
    unfold Point.after entry
    rw [show fn.parameters.length = 2 by decide +kernel]
    match j with
    | 0 => exact ⟨⟨.inr ⟨rfl,rfl⟩,by intro h; contradiction⟩,initial_allowed _,trivial⟩
    | 1 => exact ⟨⟨.inl rfl,by intro h; contradiction⟩,initial_allowed _,trivial⟩
    | 2 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | 3 | _ + 4 => trivial

theorem different_origins : LinkedCrateCoverage #[mir] (distinctFacts True) := by
  refine ⟨by decide +kernel,?_⟩
  intro i hi
  obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  let start := entry (separate True) fn
  let inv := fun b s => ((b = 0 ∨ b = 6) ∧ s = start) ∨
    ((b = 1 ∨ b = 7 ∨ b = 13) ∧ s = start.after before)
  refine ⟨
    fn,
    by decide +kernel,
    casesGraph,(block_characterization _ _ _).mpr ⟨casesMatch,inv,.inl ⟨.inl rfl,rfl⟩,?_⟩
  ⟩
  rintro b s (⟨rfl|rfl,rfl⟩|⟨rfl|rfl|rfl,rfl⟩)
  · refine ⟨[],[6],rfl,⟨trivial,?_⟩,by simp [inv];rfl⟩
    intro j _
    change CheckAt _ (atEntry _) []
    cases decide (j < fn.parameters.length) <;> trivial
  · refine ⟨
      before,[1],
      rfl,
      ⟨⟨⟨rfl,trivial⟩,⟨rfl,trivial⟩,⟨rfl,trivial⟩,trivial⟩,?_⟩,
      by simp [inv]
    ⟩
    intro j _
    unfold start entry
    rw [show fn.parameters.length = 2 by decide +kernel]
    match j with
    | 0 | 2 | _ + 4 => trivial
    | 1 => exact ⟨⟨.inl rfl,by intro h; contradiction⟩,initial_allowed _,trivial⟩
    | 3 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
  · refine ⟨[],[7,13],rfl,⟨trivial,?_⟩,?_⟩
    · intro j _
      change CheckAt _ _ []
      cases (start.after before).locals j <;> trivial
    · intro j hj
      simp at hj
      exact .inr ⟨.inr hj,rfl⟩
  · exact ⟨done 0,[],rfl,exitOk 0 (.inl rfl),by simp⟩
  · exact ⟨done 1,[],rfl,exitOk 1 (.inr rfl),by simp⟩

end Tests.Rust.Index

namespace Tests.Rust.Index
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places Rust.Coverage
set_option maxHeartbeats 4000000

-- Even though the first candidate can escape, a missing bound for the
-- second one rules out every possible placement of loan ends.
theorem short_alternative : ¬ LinkedCrateCoverage #[mir] (distinctFacts False) := by
  intro coverage
  obtain ⟨f,linked,safe⟩ := coverage.2 0 (by decide)
  have same : f = fn := Option.some.inj (linked.symm.trans (by decide +kernel))
  subst f
  let raw := _root_.Rust.Translation.borrowSource #[mir] 0
    (distinctFacts False 0).permissions (distinctFacts False 0).outlives (distinctFacts False 0).info
  let graph := raw.distinguish 6
  have attached : Rust.BorrowSafe graph fn := by
    obtain ⟨g,h⟩ := safe
    refine ⟨g,rebind graph.accesses rfl ?_ h h.1.1.fits⟩
    have linked : Rust.Translation.linkedFunction #[mir] 0 = some fn := by decide +kernel
    funext b
    simp only [graph,raw,Source.distinguish,Source.branch,
      Rust.Translation.BorrowEvidence.source, Rust.Translation.BorrowEvidence.project,
      Rust.Translation.Projection.bind, Rust.Translation.borrowSource,linked,
      Option.bind_eq_bind,Option.bind_some]
    simp [guard,Source.alternatives,branchRows,Source.selections,distinctFacts]
    <;> rfl
  have reach : Reaches (graph.accesses fn) 1 (before.flatMap Step.source) := by
    have first : Reaches (graph.accesses fn) 6 [] :=
      .edge .entry (xs := []) (next := [6]) (by decide +kernel) (.head _)
    exact .edge first (xs := before.flatMap Step.source) (next := [1]) (by decide +kernel) (.head _)
  obtain ⟨xs,_,past,_,history,flow,ok⟩ :=
    all_selections raw 6 fn attached 1 _ (by decide) reach [(0,get)] (by decide +kernel)
      0 get (.head _) (selected 1) (by decide +kernel)
  have untouched := untouched_input graph fn past (elem 1) flow (by
    rw [history,List.take_zero,List.append_nil]
    intro e h
    simp [before,Step.source,Step.events] at h
    rcases h with rfl|rfl|rfl <;> decide)
  have checked := (ok.2.2.2.2.1 (elem 1) result (.head _)).2.2
  rw [untouched.2,ite_eq_right (by decide : ¬ false = true)] at checked
  obtain ⟨o,_,lookup,_,_,_,fits,_⟩ := checked
  have start : (Flow.initial graph fn).lookup (elem 1) = some (original 1) := rfl
  cases Option.some.inj (lookup.symm.trans (untouched.1.trans start))
  have fits := fits.primary
  change ∃ a, some 1 = some a ∧ Outlives graph.regions a 0 at fits
  obtain ⟨a,h,rel⟩ := fits
  have eq : ∀ {x y}, Outlives graph.regions x y → x = y := by
    intro x y p
    induction p with
    | refl => rfl
    | declared bound => exact bound.2.2.elim
    | trans _ _ l r => exact l.trans r
  exact Nat.one_ne_zero ((Option.some.inj h).trans (eq rel))

end Tests.Rust.Index
