-- Local: Kernel checks for crate coverage against both panic strategies in Rust 1.100.1.
import Rust.Proofs.BorrowSafety.Origins
import Rust.Proofs.Coverage.Values
import Rust.Proofs.Coverage.Rebinding

namespace Tests.Rust.Universal
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places Rust.Coverage
open Rust.Translation Miri.MIR
set_option maxHeartbeats 3000000

private def block (t : TerminatorKind) (cleanup : Bool := false) : BasicBlock :=
  ⟨#[],⟨⟨⟨0⟩,0⟩,t⟩,cleanup⟩

private def dropArg (i target : Nat) (u : UnwindAction) : TerminatorKind :=
  .Drop ⟨i,#[]⟩ target u false none

def dropTwo (unwind : Bool) : Rust.MIR.Function :=
  let body :=
    if unwind then
      #[
        block (dropArg 2 1 (.Cleanup 3)),
        block (dropArg 1 2 .Continue),
        block .Return,
        block (dropArg 1 4 (.Terminate .InCleanup)) true,
        block .UnwindResume true
      ]
    else
      #[block (dropArg 2 1 .Unreachable),block (dropArg 1 2 .Unreachable),block .Return]
  ⟨"drop_two",1,#[.unit,.param 0],⟨.Runtime .Optimized,2,none,#[0,1,1],body⟩,#[]⟩

def drops (_ : Nat) : BorrowEvidence where
  permissions _ _ := ⟨False,False⟩
  outlives _ := False

section
variable (u : Bool)
private def crate := #[dropTwo u]
private def src := (drops 0).source (crate u) 0

private def fn :=
  {
    (linkedFunction (crate u) 0).get (by cases u <;> decide +kernel) with
      parameters := [.generic 0,.generic 0]
  }

private def take (i : Nat) : Event := (i,⟨[],.move⟩)

local notation "S" => src u
local notation "F" => fn u
private def targets := if u then [1,3] else [1]

private theorem first : (S).accesses F 0 = some ([take 1],targets u) := by
  cases u <;> decide +kernel

private theorem second : (S).accesses F 1 = some ([take 0],[2]) := by
  cases u <;> decide +kernel

private theorem last : (S).accesses F 2 = some ([],[]) := by cases u <;> decide +kernel

private theorem cleanup : (src true).accesses (fn true) 3 = some ([take 0],[4]) := by
  decide +kernel

private theorem resume : (src true).accesses (fn true) 4 = some ([],[]) := by
  decide +kernel

private theorem values : ValueBody S F := by
  refine ⟨
    by cases u <;> rfl,
    fun b => b = 0 ∨ b = 1 ∨ b = 2 ∨ (u = true ∧ (b = 3 ∨ b = 4)),
    .inl rfl,?_
  ⟩
  have valid (i : Nat) (bound : i = 0 ∨ i = 1) : ∀ e ∈ [take i], ValueEvent S F e := by
    intro e h
    obtain rfl := List.mem_singleton.mp h
    refine ⟨?_,?_,List.not_mem_nil,.inr (.inl rfl)⟩
    · rcases bound with rfl|rfl <;> cases u <;> decide +kernel
    · rcases bound with rfl|rfl <;> cases u <;> rfl
  rintro _ (rfl|rfl|rfl|⟨rfl,rfl|rfl⟩)
  · exact ⟨_,_,first u,by cases u <;> rfl,by cases u <;> simp [targets],valid 1 (.inr rfl)⟩
  · exact ⟨_,_,second u,by cases u <;> rfl,by simp,valid 0 (.inl rfl)⟩
  · exact ⟨_,_,last u,by cases u <;> rfl,by simp,by simp⟩
  · exact ⟨_,_,cleanup,rfl,by simp,valid 0 (.inl rfl)⟩
  · exact ⟨_,_,resume,rfl,by simp,by simp⟩

private theorem traces : ValueTraces S F := by
  intro xs walk i _
  have shape : xs = [take 1] ∨ xs = [take 1,take 0] := by
    cases walk with
    | stop row => rw [first] at row; cases row; exact .inl rfl
    | @edge _ j _ _ _ row step rest =>
        rw [first] at row
        cases row
        have branch : ∃ k, (S).accesses F j = some ([take 0],[k]) ∧ (S).accesses F k = some ([],[]) := by
          have hj : j = 1 ∨ (u = true ∧ j = 3) := by
            cases u <;> simpa [targets] using step
          rcases hj with rfl | ⟨rfl,rfl⟩
          · exact ⟨_,second u,last u⟩
          · exact ⟨_,cleanup,resume⟩
        obtain ⟨_,mid,done⟩ := branch
        right
        cases rest with
        | stop row => rw [mid] at row; cases row; rfl
        | edge row step rest =>
            rw [mid] at row
            cases row
            obtain rfl := List.mem_singleton.mp step
            cases rest with
            | stop row => rw [done] at row; cases row; rfl
            | edge row step => rw [done] at row; cases row; contradiction
  apply (trace_characterization _ _ _).mp
  rcases shape with rfl|rfl
  · match i with
    | 1 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | 0 | _ + 2 => trivial
  · match i with
    | 0 | 1 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | _ + 2 => trivial

private theorem covered : LinkedCrateCoverage #[dropTwo u] drops := by
  refine ⟨by cases u <;> decide +kernel,?_⟩
  intro i hi
  obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  exact ⟨
    F,
    by cases u <;> decide +kernel,(value_characterization _ _ (values u)).mpr (traces u)
  ⟩

-- Retain the linked proof, including its cleanup paths. Bounds refer
-- only to the two original arguments. The loan witness stays abstract.
theorem open_drops (env : Nat → Rust.Structural.Interface)
    : OpenCrateCoverage #[dropTwo u] env drops := by
  apply linked_to_open _ _ (covered u) _ _ env
  · intro f member
    simp only [Array.mem_singleton] at member
    subst f
    cases u <;> decide +kernel
  intro i raw found body linked
  have hi := (Array.getElem?_eq_some_iff.mp found).choose
  have : i = 0 := by simpa using hi
  subst i
  cases found
  have atIndex : linkedFunction #[dropTwo u] 0 = some (fn u) := by cases u <;> decide +kernel
  cases Option.some.inj (linked.symm.trans atIndex)
  refine ⟨by cases u <;> rfl,?_⟩
  let live := fun b : Nat => b = 0 ∨ b = 1 ∨ b = 2 ∨ (u = true ∧ (b = 3 ∨ b = 4))
  have rows (b : Nat) (hb : live b) :
      ∃ xs next, (S).accesses F b = some (xs,next) ∧ (∀ j ∈ next, live j) ∧
        (∀ j v, (j,v) ∈ xs → j < 3) := by
    rcases hb with rfl | rfl | rfl | ⟨rfl,rfl|rfl⟩
    · exact ⟨_,_,first u,by cases u <;> simp [targets,live],by simp [take]⟩
    · exact ⟨_,_,second u,by simp [live],by simp [take]⟩
    · exact ⟨_,_,last u,by simp,by simp⟩
    · exact ⟨_,_,cleanup,by simp [live],by simp [take]⟩
    · exact ⟨_,_,resume,by simp,by simp⟩
  intro b prior reach xs next row
  have seen : live b := by
    clear row
    induction reach with
    | entry => exact .inl rfl
    | edge _ edge mem ih =>
        obtain ⟨_,_,other,closed,_⟩ := rows _ ih
        cases Option.some.inj (other.symm.trans edge)
        exact closed _ mem
  obtain ⟨_,_,other,_,bounds⟩ := rows _ seen
  cases Option.some.inj (other.symm.trans row)
  exact bounds
end

theorem abort_covered : LinkedCrateCoverage #[dropTwo false] drops := covered false
theorem unwind_covered : LinkedCrateCoverage #[dropTwo true] drops := covered true

-- The real Rust input links and executes. Its promoted value is an
-- immutable static. A borrow of it has no parameter as its origin.
private def promotedAt (ty : Rust.MIR.Ty) (bits : Nat) : Rust.MIR.Crate :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let ptr : Operand :=
    .Constant ⟨⟨0⟩,none,.Val (.Scalar (.Ptr (.Allocation 0 0 true true))) 1⟩
  let assign (dst : Nat) (x : Operand) : BasicBlock :=
    ⟨#[⟨info,.Assign ⟨dst,#[]⟩ (.Use x .Yes)⟩],⟨info,.Return⟩,false⟩
  let callee : Operand := .Constant ⟨⟨0⟩,none,.Val .ZeroSized 2⟩
  let call := block (.Call callee #[] ⟨1,#[]⟩ (some 1) .Continue .Normal ⟨0⟩)
  let load := assign 0 (.Copy ⟨1,#[.Deref]⟩)
  #[
    ⟨
      "static_ref",
      0,
      #[ty,.ref .Not 0],
      ⟨.Runtime .Optimized,0,none,#[1],#[assign 0 ptr]⟩,
      #[⟨0,.scalar bits⟩]
    ⟩,
    ⟨
      "read",
      0,
      #[ty,.ref .Not 0,.fnDef (.direct 0 [])],
      ⟨.Runtime .Optimized,0,none,#[0,1],#[call,load]⟩,
      #[]
    ⟩
  ]

def promoted := promotedAt .bool 1

theorem promoted_translates : (Rust.translate promoted).isOk = true := by decide +kernel

-- The caller gets only the summary that static_ref returns a shared
-- reference with independent storage. Neither function has arguments.
def staticFacts (i : Nat) : BorrowEvidence where
  permissions j p := ⟨i = 1 ∧ j = 1 ∧ p = [.behind],False⟩
  outlives _ := False
  info :=
    {
      regions := {region := fun _ => some 0}
      call :=
        fun bb callee =>
          if i == 1 && bb == 0 && callee == 0 then
            some {returns := [],statics := [[]]}
          else
            none
    }

private def source (i : Nat) := (staticFacts i).source promoted i

private def staticFn :=
  {(linkedFunction promoted 0).get (by decide +kernel) with parameters := []}

private def readFn :=
  {(linkedFunction promoted 1).get (by decide +kernel) with parameters := []}

private def immutable : Origin := ⟨some .static,[],true⟩

private theorem static_safe : Rust.BorrowSafe (source 0) staticFn :=
  static_return _ _ rfl (by decide +kernel) rfl rfl (by decide +kernel) rfl

-- Check the result paths used at the call in read against the callee.
theorem promoted_summary
    : ∃ f g summary,
        linkedFunction promoted 0 = some f
        ∧ Checks (source 0) f g
        ∧ (staticFacts 1).info.call 0 0 = some summary
        ∧ ∀ p ∈ summary.statics, ReturnsStatic (source 0) f g p := by
  obtain ⟨g,checks⟩ := static_safe
  refine ⟨staticFn,g,{returns := [],statics := [[]]},by decide +kernel,checks,rfl,?_⟩
  intro p mem
  obtain rfl := List.mem_singleton.mp mem
  exact static_summary _ _ _ _ checks (fun _ _ => id) rfl rfl

private def reads : List Step := [.read 1 [.behind] false,.write 0 [],.read 0 [] true]

private def caller : Graph Step
  | 0 => some ([.route (Route.promote 1)],[1])
  | 1 => some (reads,[])
  | _ => none

private theorem read_safe : Rust.BorrowSafe (source 1) readFn := by
  refine ⟨caller,linear_checks (xs := .route (Route.promote 1) :: reads) ?_ ?_ ?_ ?_⟩
  · refine ⟨fun i => i = 0 ∨ i = 1,.inl rfl,?_⟩
    rintro _ (rfl|rfl)
    · refine ⟨[.route (Route.promote 1)],[1],rfl,by decide +kernel,by simp,?_,by simp,rfl,by simp⟩
      intro i u mem
      simp [Step.events,Route.events,Route.promote] at mem
      rw [mem.1]
      decide +kernel
    · refine ⟨reads,[],rfl,by decide +kernel,by simp,?_,by simp [reads],rfl,?_⟩
      · intro i u mem
        simp [Step.events,reads] at mem
        rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide +kernel
      · intro _ h; contradiction
  · exact ⟨can_promote _ _ _ rfl rfl,
      ⟨rfl,⟨immutable,false,rfl,⟨rfl,by simp [immutable]⟩,rfl,id⟩,trivial⟩,
      ⟨rfl,trivial⟩,⟨rfl,trivial⟩,trivial⟩
  · intro i _
    match i with
    | 0 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | 1 => exact ⟨⟨⟨rfl,rfl,rfl⟩,by intro h; contradiction⟩,initial_allowed _,trivial⟩
    | _ + 2 => trivial
  · intro ys path
    cases path with
    | stop get sub => cases get; exact sub.trans ⟨reads,rfl⟩
    | edge get mem rest =>
        cases get
        obtain rfl := List.mem_singleton.mp mem
        cases rest with
        | stop row sub =>
            cases row
            obtain ⟨zs,eq⟩ := sub
            exact ⟨zs,congrArg (List.cons (Step.route (Route.promote 1))) eq⟩
        | edge row edge => cases row; contradiction

theorem promoted_covered : LinkedCrateCoverage promoted staticFacts := by
  refine ⟨promoted_translates,?_⟩
  intro i hi
  change i < 2 at hi
  match i with
  | 0 => exact ⟨staticFn,by decide +kernel,static_safe⟩
  | 1 => exact ⟨readFn,by decide +kernel,read_safe⟩
  | _ + 2 => omega

theorem missing_summary : ¬ LinkedCrateCoverage promoted drops := by
  intro h
  obtain ⟨_,_,_,⟨⟨_,entry,rows⟩,_⟩,_⟩ := h.2 1 (by decide +kernel)
  obtain ⟨xs,_,_,_,_,_,_,route,_⟩ := rows 0 entry
  change none = some (routing xs 0) at route
  contradiction

-- The import here is a family of MIR inputs, one for each possible
-- promoted byte. Linking, projection and checking are all conclusions.
def byteCrate (n : Fin 256) := (promotedAt (.int .u8) n.val).extract 0 1

private def byteFn :=
  {(linkedFunction (byteCrate 0) 0).get (by decide +kernel) with parameters := []}

-- Check the same 256 inputs in groups. Each kernel reduction can
-- discard the intermediate linked bodies before checking the next group.
private theorem byte_groups {P : Fin 256 → Prop}
    (groups : ∀ hi lo : Fin 16, P ⟨hi.val * 16 + lo.val, by omega⟩)
    : ∀ n, P n := by
  intro n
  have h := groups ⟨n.val / 16, by omega⟩ ⟨n.val % 16, by omega⟩
  have eq : (⟨n.val / 16 * 16 + n.val % 16, by omega⟩ : Fin 256) = n := by
    apply Fin.ext
    simp
    omega
  exact eq ▸ h

private theorem byte_import
    : ∀ n : Fin 256,
        (Rust.translate (byteCrate n)).isOk = true
        ∧ linkedFunction (byteCrate n) 0 = some byteFn
        ∧ ((drops 0).source (byteCrate n) 0).accesses byteFn 0
          = some ([(0,⟨[],.write⟩),(0,⟨[],.move⟩)],[]) := by
  apply byte_groups
  iterate 16
    refine Fin.forall_fin_succ.mpr ⟨?_,?_⟩
    · as_aux_lemma => decide +kernel
  exact fun i => Fin.elim0 i

theorem byte_coverage
    : Rust.Correctness.LinkedProgramCoverage (fun _ : Fin 256 => True)
        (fun n => some (byteCrate n)) (fun _ => drops) := by
  intro n _
  obtain ⟨linked,found,events⟩ := byte_import n
  refine ⟨byteCrate n,rfl,linked,?_⟩
  intro i bound
  change i < 1 at bound
  obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bound)
  exact ⟨byteFn,found,static_return _ _ rfl (by decide +kernel) rfl rfl events rfl⟩

-- No fabricated static lifetime can turn a shared promotion into a mutable reference.
example (src : Source) (env : Environment) (i : Nat)
    (mutable : src.reference i = some true)
    : ¬ CanRoute src env (Route.promote i) := by
  intro ok
  have kind := (ok.2.2.2.2.2.1 _ (.head _)).2.1
  exact Bool.noConfusion (Option.some.inj (mutable.symm.trans kind))

end Tests.Rust.Universal
