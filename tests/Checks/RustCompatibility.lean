-- Local: Static borrow evidence and Rattle Safe for actual open typed-body lowerings.
import Rust.Proofs.Compatibility.Function
import Checks.RustRoutes

namespace Tests.Rust.Compatibility
open Rattle Rattle.Language Rattle.Assertions Rattle.Triples Rattle.Triples.State
open Rattle.Typing Rattle.Checker Rattle.Ownership Rattle.Denotation Rattle.Sep.Statements
open Rust.Borrow.Places Rust.Borrow.Flow Rust.Coverage _root_.Rust.Translation
open _root_.Rust.Compatibility Rust.Proofs Rust.Transfers

example : Rust.Correctness.FunctionCharacterization := function_characterization
example : Rust.Correctness.CoverageCriterion := coverage_criterion

def iface (_ : Nat) : Rust.Structural.Interface where
  first := 1
  table :=
    ⟨
      [],[],[],[
        .scalar (.int .u32),
        .scalar .non_null,
        .named 50 ⟨[],[0]⟩,
        .named 50 ⟨[],[1]⟩
      ],
      4
    ⟩
  word := 0
  wordType := rfl
  result := 2
  ty := fun t => t
  tempType := fun _ => 0
  projectionType := fun _ _ => 0
  repeatCount := fun i => i
  staticId := fun i => i
  checks := fun _ => false
  boolean := 0
  float := fun _ => false
  primitive := fun _ _ => .direct 51 ⟨[],[]⟩
  resolve := fun _ _ => some (.direct 10 ⟨[],[]⟩)

private def spin : Rust.MIR.Function :=
  ⟨
    "spin",
    0,
    #[.int .u32],
    ⟨.Runtime .Optimized,0,none,#[0],#[⟨#[],⟨⟨⟨0⟩,0⟩,.Goto 0 #[]⟩,false⟩]⟩,
    #[]
  ⟩

private def facts (_ : Nat) : BorrowEvidence where
  permissions _ _ := ⟨False,False⟩
  outlives _ := False

private def code := (embeddedFunction #[spin] iface 0).get (by decide +kernel)
private def src := (facts 0).openSource #[spin] iface 0
private def blocks : Graph Step := fun _ => some ([],[0])

private theorem projected : src.accesses code 0 = some ([],[0]) := by
  have linked : embeddedFunction #[spin] iface 0 = some code := (Option.some_get _).symm
  simp only [src,BorrowEvidence.openSource,BorrowEvidence.source,
    Rust.Translation.Projection.bind,facts, linked,Option.bind_eq_bind,Option.bind_some]
  decide +kernel

private theorem checked : Rust.BorrowSafe src code := by
  refine ⟨blocks,(reachable_blocks _ _ _).mpr ⟨?_,?_⟩⟩
  · refine ⟨(· = 0),rfl,?_⟩
    rintro _ rfl
    exact ⟨[],[0],rfl,projected,by simp,by simp,by simp,by decide +kernel,by simp⟩
  · intro i p _ xs next h
    cases h
    refine ⟨trivial,?_⟩
    intro i _
    change CheckAt _ _ []
    cases p.locals i <;> trivial

private theorem covered : OpenCrateCoverage #[spin] iface facts := by
  intro i hi
  have : i = 0 := by simp at hi; exact hi
  subst i
  exact ⟨code,(Option.some_get _).symm,checked⟩

private def spinArms :=
  Arms.arm [0] (toBlock 0 0 ⨾ .skip) (.otherwise (.unreachable ⨾ .skip))

private theorem shape
    : code.body
      = (.with_storage 2 (.int .u32) (toBlock 0 0 ⨾ .loop (dispatch 0 spinArms) ⨾ .skip)
          ⨾ .skip) := by decide +kernel

variable {C : Type} {D : Declarations} {interpret : C → Pred C}
  {claims : RunClaims} {contracts : Contracts C}
  {Z : Scene D (Stored.setting interpret D claims contracts)} {laws : HolderLaws Z}
  {s : Checker.State} {around : Around} {goal : Ends → Models → Prop}

private def zero := Value.int .u32 (.pos 0)

private theorem reset (F : Frame D) (l : Locals) (locals : F.locals = local_types code)
    : (run_statement (context_for F) F.locals (toBlock 0 0) l).raw.out.1
      = .ret (.normally (Denotation.update l 0 zero)) := by
  have layout : local_types code = .int .u32 :: .generic 2 :: .non_null :: scratchTypes := by decide +kernel
  rw [locals,layout]
  rfl

-- No block triple is assumed. Derive the resources for the stack scope,
-- the initial dispatch and each back edge, including repeated visits.
theorem spin_safe (locals : Z.typing.frame.locals = local_types code)
    (partialClaim : ¬ IsTotal Z.typing.fold)
    (ledger
      : Z.typing.carried
        = (Stored.setting interpret D claims contracts).logic.obligations
            Z.typing.thread.id [])
    : Safe laws s around goal
        (.about .to_go_on (.before_body code.body .in_function)) := by
  apply open_safety_compatibility _ _ _ covered 0 spin rfl code (Option.some_get _).symm
  intro g matched W hw hg ended started l knows X
  let L := (Stored.setting interpret D claims contracts).logic
  let H := held (hypotheses Z.typing (Checker.context_of Z s around W []) ended)
  have split : ∃ rest, H = L.obligations Z.typing.thread.id [] ∗ rest := by
    simp only [H,hypotheses,besides_variables,held,ledger,L]
    rw [← sep_assoc,← sep_assoc,← sep_assoc,← sep_assoc,
      sep_comm _ (L.obligations _ _),sep_assoc]
    exact ⟨_,rfl⟩
  have empty (R : Pred C) : Entails (R ∗ H) (free L X.claim.thread (R ∗ H)) := by
    obtain ⟨rest,h⟩ := split
    rw [h,← sep_assoc,sep_comm R _,sep_assoc]
    exact empty_obligations _ _ _
  rw [shape]
  have dest : local_type Z.typing.frame 2 = some (.scalar .non_null) := by
    rw [local_type,locals,show (local_types code)[2]? = some .non_null by decide +kernel]; rfl
  refine Setup.stack (c := .scalar (.int .u32)) dest rfl rfl ?_
  intro ptr hptr keep
  let slot := Rust.References.StorageFor C D (.scalar (.int .u32)) ptr ∗ keep
  let own : OwnershipAt C := fun _ _ _ => slot ∗ H
  refine Setup.start
    (.partialClaim partialClaim)
    own
    (by decide)
    (reset _ _ locals)
    rfl
    (by dsimp only [own,slot]; rw [sep_assoc]; exact entails_refl _)
    ?_
  intro i p hi visits xs next row valid here selected
  change i < 1 at hi
  obtain rfl : i = 0 := by omega
  obtain ⟨live,start,closed⟩ := matched
  obtain ⟨ys,ns,atZero,source,_⟩ := closed 0 start
  have same : next = [0] :=
    (congrArg Prod.snd (Option.some.inj (row.symm.trans atZero))).trans
      (congrArg Prod.snd (Option.some.inj (source.symm.trans projected)))
  subst next
  apply trailing_skip (s := toBlock 0 0) rfl
  apply Triple.of_ret (reset _ here locals)
  apply (empty slot).then'
  apply under_free
  exact fun _ _ h =>
    ⟨
      0,
      p.after xs,
      ⟨
        .direct (by simp) (by decide),
        zero,
        by
          simp [Denotation.update,eqb],
        rfl
      ⟩,
      h
    ⟩

namespace External
open Tests.Rust.Routes.Call

-- The sole function calls an external symbol. Its argument and returned
-- reference have one shared origin. No implementation is linked.
private def crate := #[forward 10]

private def evidence (_ : Nat) : BorrowEvidence where
  permissions _ _ := ⟨True,False⟩
  outlives := (· = 0)
  info := contract 10

#guard (Rust.translate crate).isOk == false

theorem coverage (env : Nat → Rust.Structural.Interface)
    : OpenCrateCoverage crate env evidence := by
  intro i hi
  change i < 1 at hi
  obtain rfl : i = 0 := by omega
  obtain ⟨f,atIndex,arity,bound⟩ := embedded_frame crate env 0 (forward 10) rfl (by decide +kernel)
  refine ⟨f,atIndex,?_⟩
  change 2 ≤ (local_types f).length at bound
  apply safeTarget crate 0 10 f (embeddedFunction crate env 0) rfl arity bound
    (by decide +kernel)
  all_goals
    simp only [fromCrate,borrowSource,atIndex,Option.bind_eq_bind,Option.bind_some]
    simp [crate,guard]
    <;> decide +kernel

private def noSummary (i : Nat) : BorrowEvidence :=
  {evidence i with info := {contract 10 with call := fun _ _ => none}}

-- Success at lowering cannot substitute for the absent result summary.
theorem needs_summary (env : Nat → Rust.Structural.Interface)
    : ¬ OpenCrateCoverage crate env noSummary := by
  intro all
  obtain ⟨_,_,_,⟨⟨_,start,rows⟩,_⟩,_⟩ := all 0 (by decide)
  obtain ⟨_,_,_,_,_,_,_,routes,_⟩ := rows 0 start
  contradiction

theorem forward_safe (env : Nat → Rust.Structural.Interface)
    (f : Language.Function) (lowered : embeddedFunction crate env 0 = some f)
    (resources
      : ResourcesFor laws s around goal ((evidence 0).openSource crate env 0) f 2)
    : Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function)) :=
  open_safety_compatibility _ _ _ (coverage env) 0 (forward 10) rfl f lowered resources

end External
end Tests.Rust.Compatibility
