-- Local: Static borrow evidence and Rattle Safe for actual open typed-body lowerings.
import Rust.Proofs.Compatibility.RuntimeEntry
import Rust.Proofs.Compatibility.References.Scalars
import Rust.Proofs.Compatibility.Control.Calls
import Rust.Proofs.Compatibility.Typing
import Checks.RustRoutes

namespace Tests.Rust.Compatibility
open Rattle Rattle.Language Rattle.Assertions Rattle.Triples Rattle.Triples.State
open Rattle.Typing Rattle.Checker Rattle.Ownership Rattle.Denotation Rattle.Sep.Statements
open Rust.Borrow.Places Rust.Borrow.Flow Rust.Coverage _root_.Rust.Translation
open _root_.Rust.Compatibility Rust.Proofs Rust.Transfers

example : Rust.Correctness.FunctionCharacterization := function_characterization
example : Rust.Correctness.CoverageCriterion := coverage_criterion

-- A freely chosen Source can ignore the target entirely. Coverage must
-- fix the access projection from the input before asking for loan ends.
theorem unconstrained_source : ∃ src, ∀ f, Rust.BorrowSafe src f := by
  let src : Source := {
    accesses := fun _ _ => some ([],[])
    permissions := fun _ _ => ⟨False,False⟩
    reference := fun _ => none
    outlivesResult := fun _ => False
  }
  refine ⟨src,fun f => ⟨single [],single_checks ?_ trivial ?_⟩⟩
  · refine ⟨(· = 0),rfl,?_⟩
    rintro _ rfl
    exact ⟨[],[],rfl,rfl,by simp,by simp,by simp,rfl,fun _ h => by contradiction⟩
  · intro i _
    cases decide (i < f.parameters.length) <;> trivial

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

private theorem checked : Checks src code blocks := by
  apply (reachable_blocks _ _ _).mpr
  constructor
  · refine ⟨(· = 0),rfl,?_⟩
    rintro _ rfl
    exact ⟨[],[0],rfl,projected,by simp,by simp,by simp,by decide +kernel,by simp⟩
  · intro i p _ xs next h
    cases h
    refine ⟨trivial,?_⟩
    intro i _
    change CheckAt _ _ []
    cases p.locals i <;> trivial

example : OpenCrateCoverage #[spin] iface facts := by
  intro i hi
  have : i = 0 := by simp at hi; exact hi
  subst i
  exact ⟨code,(Option.some_get _).symm,blocks,checked⟩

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

open Rust.Storage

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
  apply dispatch_compatibility _ _ 1 _ checked
  apply resources_of_conditions (plan := .stack 2 (.int .u32) (.start 0 spinArms)) shape
  intro W hw hg ended started l knows X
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
  have dest : local_type Z.typing.frame 2 = some (.scalar .non_null) := by
    rw [local_type,locals,show (local_types code)[2]? = some .non_null by decide +kernel]; rfl
  refine ⟨dest,.scalar (.int .u32),rfl,rfl,?_⟩
  intro ptr hptr keep
  let slot := Rust.References.StorageFor C D (.scalar (.int .u32)) ptr ∗ keep
  have pc : local_type Z.typing.frame 0 = some (.scalar (.int .u32)) := by
    rw [local_type,locals,show (local_types code)[0]? = some (.int .u32) by decide +kernel]; rfl
  let own : OwnershipAt C := fun _ _ _ => slot ∗ H
  refine ⟨by decide,pc,.partialClaim partialClaim,own,?_,?_⟩
  · dsimp only [own,slot]
    rw [sep_assoc]
    exact entails_refl _
  intro i p hi visits xs next row _ here selected
  change i < 1 at hi
  obtain rfl : i = 0 := by omega
  cases row
  apply Rust.Instructions.jump _ _ (pc := 0) (n := 0) pc (by decide)
  apply Entails.then' (empty slot)
  apply under_free
  intro v r h
  exact ⟨
    0,
    _,
    ⟨
      .direct (by simp) (by decide),
      .int .u32 (.pos 0),
      by simp [Denotation.update,eqb],
      rfl
    ⟩,
    h
  ⟩

example : Rust.Correctness.RuntimeEntrySoundness laws s around goal :=
  runtime_entry_soundness

-- The unreachable fallback of spin is harmless because it cannot be selected.
-- The very same arm would have an impossible precondition if reached.
example {L : Logic (space C)} {c : Claim} {l : Locals} {P : Pred C}
    {Q : Flow → Pred C} {ctx : Denotation.Context} {types : List Ty}
    (possible : ∃ v r, P.holds v r)
    : ¬ Rust.Instructions.body L c ctx types (blockAt 1 spinArms) l P Q := by
  intro run
  obtain ⟨v,r,h⟩ := possible
  exact (Rust.Instructions.unreachable_iff L c ctx types .skip l P Q).mp run v r h

namespace Identity
open Rust.References

-- The compiler emits a move for identity<T> and a copy for echo(bool).
-- Interpret T as bool in the structural interface. Only echo has Copy
-- permission in the source evidence.
def input (move : Bool) : Rust.MIR.Function :=
  if move then
    Tests.Rust.Translation.source (.Move ⟨1,#[]⟩)
  else
    {
      Tests.Rust.Translation.source (.Copy ⟨1,#[]⟩) with
        name := "echo", parameters := 0, types := #[.bool]
    }

def env (i : Nat) : Rust.Structural.Interface :=
  {
    iface i with
      table := ⟨[],[],[],[.scalar (.int .u32),.scalar .bool,.named 50 ⟨[],[1]⟩],3⟩
      ty := fun _ => 1
      tempType :=
        fun k =>
          match k.port with
          | .status => 2
          | _ => 1
      boolean := 1
  }

-- Split immediately after the result store. The successor must recover
-- both stack homes and the fact that the result now contains a value.
def program (split move : Bool) : Rust.MIR.Function :=
  let src := input move
  if split then
    let block := src.body.basicBlocks[0]'(by cases move <;> decide)
    let jump := {block with terminator := {block.terminator with kind := .Goto 1 #[]}}
    let done := {block with statements := #[]}
    {src with body := {src.body with basicBlocks := #[jump,done]}}
  else
    src

private def arms (split : Bool) :=
  let done := report 7 4 5 .bool (.generic 2)
  let other := Arms.otherwise (.unreachable ⨾ .skip)
  if split then
    Arms.arm [0] (transfer 8 7 2 3 .bool (toBlock 1 1 ⨾ .skip)) (.arm [1] done other)
  else
    Arms.arm [0] (transfer 8 7 2 3 .bool done) other

def target (split : Bool) : Language.Function :=
  ⟨
    ⟨0,[.type_term (.int .u32),.type_term .bool,.named_term 50 [1]]⟩,
    [.bool],
    .generic 2,
    [.int .u32,.bool,.bool,.bool,.generic 2,.generic 2,.non_null,.non_null]
    ++ scratchTypes,
    .with_storage 7 .bool
      (.with_storage 8 .bool
          (.store (.deref (.copy 8) .bool) (.copy 0)
            ⨾ toBlock 1 0
            ⨾ .loop (dispatch 1 (arms split))
            ⨾ .skip)
        ⨾ .skip)
    ⨾ .skip
  ⟩

def fn := target false

theorem lowered_program (split move : Bool)
    : embeddedFunction #[program split move] env 0 = some (target split) := by
  cases split <;> cases move <;> decide +kernel

theorem lowered (move : Bool) : embeddedFunction #[input move] env 0 = some fn :=
  lowered_program false move

private def evidence (move : Bool) : BorrowEvidence where
  permissions _ _ := ⟨move = false,False⟩
  outlives _ := False

def source (src : Rust.MIR.Function) (move : Bool) :=
  (evidence move).openSource #[src] env 0

private def steps (move : Bool) : List Step :=
  [.read 0 [] move,.write 1 [],.read 1 [] true]

def graph (split move : Bool) : Graph Step :=
  if split then
    fun
    | 0 => some ([.read 0 [] move,.write 1 []],[1])
    | 1 => some ([.read 1 [] true],[])
    | _ => none
  else
    single (steps move)

private theorem path (split move : Bool) (ys : List Step)
    (h : PrefixOf (graph split move) 0 ys)
    : ys <+: steps move := by
  cases split
  · cases h with
    | stop get sub => cases get; exact sub
    | edge get mem => cases get; contradiction
  · cases h with
    | stop get sub =>
        cases get
        exact sub.trans (List.prefix_append _ [Step.read 1 [] true])
    | edge get mem tail =>
        cases get
        cases List.mem_singleton.mp mem
        cases tail with
        | stop get sub =>
            cases get
            obtain ⟨rest,eq⟩ := sub
            exact ⟨rest,by rw [List.append_assoc,eq]; rfl⟩
        | edge get mem => cases get; contradiction

theorem checked_program (split move : Bool)
    : Checks (source (program split move) move) (target split) (graph split move) := by
  refine linear_checks (xs := steps move) ?_ ?_ ?_ (path split move)
  · cases split
    · refine ⟨(· = 0),rfl,?_⟩
      rintro _ rfl
      refine ⟨steps move,[],rfl,?_,by simp,?_,by simp [steps],?_,?_⟩
      · cases move <;> decide +kernel
      · intro i u h
        simp [steps,Step.events] at h
        rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
      · cases move <;> decide +kernel
      · intro _ h
        cases move <;> contradiction
    · refine ⟨(· < 2),by decide,?_⟩
      intro i hi
      match i with
      | 0 =>
          refine ⟨[.read 0 [] move,.write 1 []],[1],rfl,?_,by simp,?_,by simp,?_,by simp⟩
          · cases move <;> decide +kernel
          · intro i u h
            simp [Step.events] at h
            rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
          · cases move <;> decide +kernel
      | 1 =>
          refine ⟨[.read 1 [] true],[],rfl,?_,by simp,?_,by simp,?_,?_⟩
          · cases move <;> decide +kernel
          · intro i u h
            simp [Step.events] at h
            cases h.1
            decide
          · cases move <;> decide +kernel
          · intro _ h
            cases move <;> contradiction
      | _ + 2 => omega
  · cases split <;> cases move <;> exact ⟨⟨rfl,trivial⟩,⟨rfl,trivial⟩,⟨rfl,trivial⟩,trivial⟩
  · intro i hi
    match i with
    | 0 =>
        cases move
        · exact ⟨⟨rfl,by simp⟩,initial_allowed _,trivial⟩
        · exact ⟨⟨trivial,by simp⟩,initial_allowed _,trivial⟩
    | 1 => exact ⟨⟨trivial,by simp⟩,initial_allowed _,trivial⟩
    | _ + 2 => trivial

theorem checked (move : Bool)
    : Checks (source (input move) move) fn (single (steps move)) :=
  checked_program false move

-- Remove the assignment. The structural check still succeeds, but no
-- insertion of loan ends can initialize the result before the return.
private def missing : Rust.MIR.Function :=
  {
    input false with
      body := ⟨.Runtime .Optimized,1,none,#[0,0], #[⟨#[],⟨⟨⟨0⟩,0⟩,.Return⟩,false⟩]⟩
  }

theorem return_without_assignment
    : ∃ f,
        embeddedFunction #[missing] env 0 = some f
        ∧ ¬ Rust.BorrowSafe (source missing false) f := by
  let f := (embeddedFunction #[missing] env 0).get (by decide +kernel)
  refine ⟨f,(Option.some_get _).symm,?_⟩
  intro safe
  let events : List Rust.Borrow.Places.Event := [(1,⟨[],.move⟩)]
  have row : (source missing false).accesses f 0 = some (events,[]) := by decide +kernel
  have init := function_initialization _ _ (fun i => onLocal i events)
    ⟨events,.stop row,fun _ _ => rfl⟩ safe 1 (by decide +kernel)
  rw [show f.parameters.length = 1 by decide +kernel] at init
  exact Bool.noConfusion init

private def count (split : Bool) := if split then 2 else 1

private theorem row_of_reach {split move : Bool} {j prior events next}
    (reach : Reaches ((source (program split move) move).accesses (target split)) j prior)
    (row
      : (source (program split move) move).accesses (target split) j = some (events,next))
    : ∃ xs, graph split move j = some (xs,next) ∧ xs.flatMap Step.events = events := by
  obtain ⟨live,start,closed⟩ := (checked_program split move).1.1
  have atRow : live j := by
    clear row
    induction reach with
    | entry => exact start
    | edge _ get mem ih =>
        obtain ⟨_,_,_,access,edges,_⟩ := closed _ ih
        cases Option.some.inj (access.symm.trans get)
        exact edges _ mem
  obtain ⟨xs,_,get,access,_⟩ := closed j atRow
  cases Option.some.inj (access.symm.trans row)
  refine ⟨xs,get,?_⟩
  cases split
  <;> cases j with
  | zero => cases get; rfl
  | succ j => cases j <;> first | contradiction | cases get; rfl

private theorem progress (split move : Bool)
    : Rust.DispatchProgress Z (source (program split move) move) (target split) := by
  apply progress_of_order (if split then [0,1] else [0])
  cases split <;> cases move <;> decide +kernel

theorem typed (split move : Bool) (entry : Entry laws s around goal (target split))
    (wrap
      : ∀ v,
          HasType D (.scalar .bool) v
          → HasType D Z.typing.frame.result (success Z.typing.frame.result v))
    : Rust.WellTyped Z.typing.frame (source (program split move) move) (target split)
        .values := by
  let F := Z.typing.frame
  have slot7 : local_type F 7 = some (.scalar .non_null) := by
    rw [local_type,show F.locals = _ from entry.locals]; rfl
  have slot8 : local_type F 8 = some (.scalar .non_null) := by
    rw [local_type,show F.locals = _ from entry.locals]; rfl
  have boolReg (i : Local) (hi : i ∈ [0,2,3,4]) : local_type F i = some (.scalar .bool) := by
    rw [local_type,show F.locals = _ from entry.locals]
    simp at hi
    rcases hi with rfl|rfl|rfl|rfl <;> rfl
  have status : local_type F 5 = some F.result := by
    rw [local_type,show F.locals = _ from entry.locals]
    exact entry.result
  have pc : local_type F 1 = some (.scalar (.int .u32)) := by
    rw [local_type,show F.locals = _ from entry.locals]; rfl
  let homes : Homes := [(0,8,.scalar .bool),(1,7,.scalar .bool)]
  have keep (i : Nat) (h : i < 7) : Preserves homes i := by
    intro j a c mem
    simp [homes] at mem
    rcases mem with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩
    · exact Nat.ne_of_gt (Nat.lt_trans h (by decide : 7 < 8))
    exact Nat.ne_of_gt h
  refine .stack (count := count split) trivial ?_
  refine .stack
    (i := 1)
    (c := .scalar .bool)
    (by simp)
    (by simp [Rust.Storage.Preserves] <;> grind)
    (by change 1 ≤ 7; decide)
    slot7 rfl rfl rfl ?_
  refine .stack
    (i := 0)
    (c := .scalar .bool)
    (by simp; grind)
    (by simp [Rust.Storage.Preserves] <;> grind)
    (by change 1 ≤ 8; decide)
    slot8 rfl rfl rfl ?_
  refine .spill
    (.head _)
    (by change 0 < 1; decide)
    (boolReg 0 (by decide))
    rfl rfl Write.bool_storable ?_
  refine .dispatch (by cases split <;> decide) rfl pc (keep 1 (by decide)) ?_ ?_
  · intro i a c mem
    simp at mem
    rcases mem with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> rfl
  have done (edge) : StackOps F RegisterTypes.empty homes 1 edge 1 (entrySources RegisterTypes.empty) [(1,⟨[],.move⟩)]
      (report 7 4 5 .bool (.generic 2)) :=
    .finish (by rw [show F.locals = _ from entry.locals]; cases split <;> decide) (.tail _ (.head _)) rfl rfl (boolReg 4 (by decide))
      entry.result status wrap
  apply Rows.fixed
  intro j prior events next _ reach row
  obtain ⟨xs,get,rfl⟩ := row_of_reach reach row
  match j with
  | 0 =>
      cases split <;> cases get
      all_goals
        refine .assign (d := .scalar .bool)
          (events := [(0,⟨[],readMode move⟩)]) (params := [.scalar .bool]) (regs := [2])
          (before := fun tail => .assign 2 (.load (.deref (.copy 8) .bool)) ⨾ tail)
          (op := fun tail => .assign 3 (.operand (.copy 2)) ⨾ tail)
          (.load (move := move) (by rw [show F.locals = _ from entry.locals]; decide)
            (.head _) (keep 2 (by decide)) (by simp) rfl rfl (boolReg 2 (by decide)) .nil)
          .value (.tail _ (.head _)) (keep 3 (by decide)) rfl rfl Write.bool_storable
          (boolReg 3 (by decide)) .copy ?_
      · rw [replace_same (sources := Rust.Inputs.values.sources) (i := 1) (o := .value) rfl]; exact done _
      · exact .jump (by decide) ⟨⟨1,by simp,rfl,by change 1 < 2; decide⟩,replace_same rfl⟩
  | 1 => cases split <;> cases get; exact done _
  | _ + 2 => cases split <;> contradiction

theorem safe_program (split move : Bool) (entry : Entry laws s around goal (target split))
    (wrap
      : ∀ v,
          HasType D (.scalar .bool) v
          → HasType D Z.typing.frame.result (success Z.typing.frame.result v))
    : Safe laws s around goal
        (.about .to_go_on (.before_body (target split).body .in_function)) :=
  type_soundness _ _ _ (typed split move entry wrap) (.values entry) trivial
    ⟨_,checked_program split move⟩ (progress split move)

theorem safe (move : Bool) (entry : Entry laws s around goal fn)
    (wrap
      : ∀ v,
          HasType D (.scalar .bool) v
          → HasType D Z.typing.frame.result (success Z.typing.frame.result v))
    : Safe laws s around goal (.about .to_go_on (.before_body fn.body .in_function)) :=
  safe_program false move entry wrap

end Identity

namespace UntilZero
open Rust.References

-- Zero reaches the arm that copies and returns the argument. A nonzero
-- input takes the back edge indefinitely without writing the result home.
private def mir : Rust.MIR.Function :=
  let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
  let test : Miri.MIR.TerminatorKind := .SwitchInt (.Copy ⟨1,#[]⟩) ⟨#[.Case 0 1],0⟩
  let assign : Miri.MIR.Statement := ⟨info,.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨1,#[]⟩) .Yes)⟩
  ⟨
    "until_zero",
    0,
    #[.int .u32],
    ⟨
      .Runtime .Optimized,
      1,
      none,
      #[0,0],
      #[⟨#[],⟨info,test⟩,false⟩,⟨#[assign],⟨info,.Return⟩,false⟩]
    ⟩,
    #[]
  ⟩

private def env (i : Nat) : Rust.Structural.Interface :=
  {
    iface i with
      tempType :=
        fun k =>
          match k.port with
          | .status => 2
          | _ => 0
  }

private def cases : Arms :=
  .arm [0] (toBlock 1 1 ⨾ .skip) (.otherwise (toBlock 1 0 ⨾ .skip))

private def branches : Arms :=
  .arm [0] (.assign 2 (.load (.deref (.copy 9) (.int .u32))) ⨾ dispatch 2 cases)
    (.arm [1] (transfer 9 8 3 4 (.int .u32) (report 8 5 6 (.int .u32) (.generic 2)))
      (.otherwise (.unreachable ⨾ .skip)))

private def fn : Language.Function :=
  ⟨
    ⟨
      0,[
        .type_term (.int .u32),
        .type_term .non_null,
        .named_term 50 [0],
        .named_term 50 [1]
      ]
    ⟩,
    [.int .u32],
    .generic 2,
    [
      .int .u32,
      .int .u32,
      .int .u32,
      .int .u32,
      .int .u32,
      .generic 2,
      .generic 2,
      .non_null,
      .non_null
    ]
    ++ scratchTypes,
    .with_storage 8 (.int .u32)
      (.with_storage 9 (.int .u32)
          (.store (.deref (.copy 9) (.int .u32)) (.copy 0)
            ⨾ toBlock 1 0
            ⨾ .loop (dispatch 1 branches)
            ⨾ .skip)
        ⨾ .skip)
    ⨾ .skip
  ⟩

private theorem lowered : embeddedFunction #[mir] env 0 = some fn := by decide +kernel

private def source :=
  borrowSource #[mir] 0 (fun _ _ => ⟨True,False⟩) (fun _ => False) {} (some fn)

private def graph : Graph Step
  | 0 => some ([.read 0 [] false],[1,0])
  | 1 => some ([.read 0 [] false,.write 1 [],.read 1 [] true],[])
  | _ => none

private theorem first : source.accesses fn 0 = some ([(0,⟨[],.copy⟩)],[1,0]) := by
  decide +kernel

private theorem last
    : source.accesses fn 1
      = some ([(0,⟨[],.copy⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)],[]) := by decide +kernel

-- No topological order can discharge this back edge.
example (order : List Nat) : orderedRows source fn order = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  rw [orderedRows,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at ok
  have check := ok.2 0 ok.1
  simp [first] at check

-- The rank alternative itself fails, independently of the certificate.
example (h : Rust.DispatchProgress Z source fn) : ¬ IsTotal Z.typing.fold := by
  rcases h 1 branches rfl with ⟨rank,decrease⟩ | ⟨partialClaim,_⟩
  · exact False.elim (Nat.lt_irrefl _ (decrease _ _ _ _ .entry first 0 (by simp)))
  · exact partialClaim

private theorem checkedLoop : Checks source fn graph := by
  apply (reachable_blocks _ _ _).mpr
  constructor
  · refine ⟨(· < 2),by decide,?_⟩
    intro i hi
    match i with
    | 0 =>
        refine ⟨
          [.read 0 [] false],[1,0],
          rfl,
          first,
          by simp,?_,
          by simp,
          by decide +kernel,
          by simp
        ⟩
        intro i u h
        simp [Step.events] at h
        cases h.1
        decide
    | 1 =>
        refine ⟨
          [.read 0 [] false,.write 1 [],.read 1 [] true],[],
          rfl,
          last,
          by simp,?_,
          by simp,
          by decide +kernel,?_
        ⟩
        · intro i u h
          simp [Step.events] at h
          rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
        · intro _ h
          contradiction
    | _ + 2 => omega
  intro i p here xs next get
  have point : p = Rust.Borrow.Flow.entry source fn := by
    clear get
    induction here with
    | entry => rfl
    | @edge i p ys targets j _ row mem ih =>
        subst p
        match i with
        | 0 =>
            cases row
            unfold Point.after
            congr 1
            funext i
            cases i <;> rfl
        | 1 => cases row; contradiction
        | _ + 2 => contradiction
  subst p
  match i with
  | 0 =>
      cases get
      refine ⟨⟨⟨rfl,trivial⟩,trivial⟩,?_⟩
      intro i _
      cases i
      · exact ⟨⟨trivial,by simp⟩,initial_allowed _,trivial⟩
      · trivial
  | 1 =>
      cases get
      refine ⟨⟨⟨rfl,trivial⟩,⟨rfl,trivial⟩,⟨rfl,trivial⟩,trivial⟩,?_⟩
      intro i _
      match i with
      | 0 | 1 => exact ⟨⟨trivial,by simp⟩,initial_allowed _,trivial⟩
      | _ + 2 => trivial
  | _ + 2 => contradiction

private def word := Concrete.scalar (.int .u32)

private theorem typed (entry : Entry laws s around goal fn)
    (wrap
      : ∀ v,
          HasType D word v
          → HasType D Z.typing.frame.result (success Z.typing.frame.result v))
    : Rust.WellTyped Z.typing.frame source fn .values := by
  let F := Z.typing.frame
  have reg (i : Nat) (hi : i < 6) : local_type F i = some word := by
    rw [local_type,show F.locals = _ from entry.locals]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | _ + 6 => omega
  have slot (i : Nat) (hi : i = 8 ∨ i = 9) : local_type F i = some (.scalar .non_null) := by
    rw [local_type,show F.locals = _ from entry.locals]
    rcases hi with rfl|rfl <;> rfl
  have status : local_type F 6 = some F.result := by
    rw [local_type,show F.locals = _ from entry.locals]
    exact entry.result
  let homes : Homes := [(0,9,word),(1,8,word)]
  have keep (i : Nat) (h : i < 8) : Preserves homes i := by
    intro j a c mem
    simp [homes] at mem
    grind
  refine .stack (count := 2) trivial ?_
  refine .stack (i := 1) (c := word) (by simp) (by simp [Rust.Storage.Preserves])
    (by decide) (slot 8 (by decide)) rfl rfl rfl ?_
  refine .stack
    (i := 0)
    (c := word)
    (by simp; grind)
    (by simp [Rust.Storage.Preserves] <;> grind)
    (by decide)
    (slot 9 (by decide))
    rfl rfl rfl ?_
  refine .spill (.head _) (by decide) (reg 0 (by decide)) rfl rfl Write.u32_storable ?_
  refine .dispatch (by decide) rfl (reg 1 (by decide)) (keep 1 (by decide)) ?_ ?_
  · intro i a c mem
    simp at mem
    rcases mem with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> rfl
  apply Rows.fixed
  intro j _ events next bound _ row
  change j < 2 at bound
  match j with
  | 0 =>
      cases Option.some.inj (first.symm.trans row)
      refine .switch (kind := .u32) (x := 2) (cases := cases)
        (before := fun tail => .assign 2 (.load (.deref (.copy 9) (.int .u32))) ⨾ tail)
        (.load
          (move := false)
          (by rw [entry.locals]; decide)
          (.head _)
          (keep 2 (by decide))
          (by decide)
          rfl rfl
          (reg 2 (by decide))
          .nil) ?_
      intro bits
      unfold cases
      rw [blockAt]
      cases is_some (Language.find (eqb bits) [0])
      · exact .jump (by decide) ⟨⟨0,by simp,rfl,by decide⟩,rfl⟩
      · exact .jump (by decide) ⟨⟨1,by simp,rfl,by decide⟩,rfl⟩
  | 1 =>
      cases Option.some.inj (last.symm.trans row)
      refine .assign
        (d := word)
        (events := [(0,⟨[],.copy⟩)])
        (params := [word])
        (regs := [3])
        (before := fun tail => .assign 3 (.load (.deref (.copy 9) (.int .u32))) ⨾ tail)
        (op := fun tail => .assign 4 (.operand (.copy 3)) ⨾ tail)
        (.load
          (move := false)
          (by rw [entry.locals]; decide)
          (.head _)
          (keep 3 (by decide))
          (by simp)
          rfl rfl
          (reg 3 (by decide))
          .nil)
        .value
        (.tail _ (.head _))
        (keep 4 (by decide))
        rfl rfl Write.u32_storable
        (reg 4 (by decide))
        .copy ?_
      exact .finish
        (by rw [entry.locals]; decide)
        (.tail _ (.head _))
        rfl rfl
        (reg 5 (by decide))
        entry.result status wrap
  | _ + 2 => omega

theorem safe (entry : Entry laws s around goal fn)
    (wrap
      : ∀ v,
          HasType D word v
          → HasType D Z.typing.frame.result (success Z.typing.frame.result v))
    (partialClaim : ¬ IsTotal Z.typing.fold)
    (ledger
      : Z.typing.carried
        = (Stored.setting interpret D claims contracts).logic.obligations
            Z.typing.thread.id [])
    : embeddedFunction #[mir] env 0 = some fn
      ∧ Rust.BorrowSafe source fn
      ∧ Safe laws s around goal
          (.about .to_go_on (.before_body fn.body .in_function)) := by
  have borrow : Rust.BorrowSafe source fn := ⟨graph,checkedLoop⟩
  refine ⟨
    lowered,
    borrow,
    type_soundness _ _ _ (typed entry wrap) (.values entry) trivial borrow ?_
  ⟩
  intro _ _ _
  exact .inr ⟨partialClaim,emp,by rw [sep_emp,ledger]⟩

end UntilZero

namespace External
open Tests.Rust.Routes.Call

-- The sole function calls an external symbol. Its argument and returned
-- reference have one shared origin. No implementation is linked.
def crate := #[forward 21]

def evidence (_ : Nat) : BorrowEvidence where
  permissions _ _ := ⟨True,False⟩
  outlives := (· = 0)
  info := contract 21

#guard (Rust.translate crate).isOk == false

theorem coverage (env : Nat → Rust.Structural.Interface)
    : OpenCrateCoverage crate env evidence := by
  intro i hi
  change i < 1 at hi
  obtain rfl : i = 0 := by omega
  obtain ⟨f,atIndex,arity,bound⟩ := embedded_frame crate env 0 (forward 21) rfl (by decide +kernel)
  refine ⟨f,atIndex,?_⟩
  change 2 ≤ (local_types f).length at bound
  apply safeTarget crate 0 21 f (embeddedFunction crate env 0) rfl arity bound
    (by decide +kernel)
  all_goals
    simp only [fromCrate,borrowSource,atIndex,Option.bind_eq_bind,Option.bind_some]
    simp [crate,guard]
    <;> decide +kernel

open Rust.References

-- The open caller's result and the callee's payload are both references.
def interface (i : Nat) : Rust.Structural.Interface :=
  {
    iface i with
      result := 3
      ty := fun _ => 1
      tempType :=
        fun k =>
          match k.port with
          | .status => 3
          | _ => 1
  }

private def invokeArm :=
  .assign 2 (.load (.deref (.copy 9) .non_null))
  ⨾ callReport 3 13 4 (.function 41 []) [.copy 2]
      (.store (.deref (.copy 8) .non_null) (.copy 4) ⨾ toBlock 1 1 ⨾ .skip)
      (.assign 7 (.construct (.generic 3) 0 []) ⨾ .return (.copy 7) ⨾ .skip)

def lowered := (embeddedFunction crate interface 0).get (by decide +kernel)

private def frame :=
  Rust.Structural.frame {interface 0 with first := crate.size} (forward 21).body

private def blocks := (forward 21).body.basicBlocks.toList

private def branches : Arms :=
  .arm [0] invokeArm
    (.arm [1] (report 8 5 6 .non_null (.generic 3)) (.otherwise (.unreachable ⨾ .skip)))

private theorem lowered_body : lowered.body = (frame.plan blocks branches).body := by
  decide +kernel

private abbrev ptrTy := Concrete.scalar .non_null

def projectedSource := (evidence 0).openSource crate interface 0

def signature (result : Concrete) : RegisterTypes where
  roots := [0]
  cap _ := false
  fields _ := [(0,.scalar .bool)]
  cellCalls := [⟨⟨41,[]⟩,[ptrTy],result,[(0,0)]⟩]
  returns _ := .reportAlias ptrTy 0

theorem found : embeddedFunction crate interface 0 = some lowered :=
  (Option.some_get _).symm

theorem parameters : lowered.parameters.length = 1 := by decide +kernel

private theorem first : projectedSource.accesses lowered 0 = some (pass.events,[1]) := by
  decide +kernel

private theorem last
    : projectedSource.accesses lowered 1 = some ([(1,⟨[],.move⟩)],[]) := by decide +kernel

private theorem progress : Rust.DispatchProgress Z projectedSource lowered :=
  progress_of_order [0,1] (by decide +kernel)

-- Both arms and the complete stack prologue are those of the open lowering.
-- A successful result is spilled to the result home before the jump.
private theorem typed {F : Frame D}
    (locals : F.locals = local_types lowered)
    (result : concrete (context_for F) lowered.result = some F.result)
    (wrap : ∀ v, HasType D ptrTy v → HasType D F.result (success F.result v))
    : Rust.FrameTyping F frame blocks branches projectedSource lowered
        (.registers (signature F.result)) := by
  have types : local_types lowered =
      [.non_null,.int .u32,.non_null,.generic 3,.non_null,.non_null,.generic 3,.generic 3,
        .non_null,.non_null] ++ scratchTypes := by decide +kernel
  rw [show lowered.result = .generic 3 by decide +kernel] at result
  have tmp (i : Nat) (hi : i ∈ [0,2,4,5,8,9]) : local_type F i = some ptrTy := by
    rw [local_type,locals,types]
    simp at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have status (i : Nat) (hi : i ∈ [3,6,7]) : local_type F i = some F.result := by
    rw [local_type,locals,types]
    simp at hi
    rcases hi with rfl|rfl|rfl <;> exact result
  have word (i : Nat) (hi : i ∈ [1,13]) : local_type F i = some (.scalar (.int .u32)) := by
    rw [local_type,locals,types]
    simp at hi
    rcases hi with rfl|rfl <;> rfl
  let homes : Homes := [(0,9,ptrTy),(1,8,ptrTy)]
  have keep (i : Nat) (h : i ∈ [1,2,3,4,13]) : Preserves homes i := by
    intro j a c mem
    simp [homes] at mem
    simp at h
    grind
  refine ⟨rfl,fun _ => ptrTy,?_,⟨rfl,by simp [signature],?_,?_⟩,?_⟩
  · refine ⟨?_,fun _ _ => rfl,fun _ _ => Write.non_null_storable⟩
    intro i h
    change i < 2 at h
    match i with
    | 0 | 1 => rfl
    | _ + 2 => omega
  · intro i h
    obtain rfl : i = 0 := List.mem_singleton.mp h
    exact ⟨by rw [parameters]; decide,tmp 0 (by decide),
      .inl (by change projectedSource.reference 0 = some false; decide +kernel)⟩
  · intro i h _
    rw [parameters] at h
    obtain rfl : i = 0 := by omega
    simp [signature]
  change Rows F _ lowered projectedSource 2 homes 1 branches
  let atBlock := fun n : Nat =>
    if n = 0 then entrySources (signature F.result)
    else replace (entrySources (signature F.result)) 1 (.root 0)
  refine ⟨fun n t => t = atBlock n,rfl,?_⟩
  rintro j _ events next bound _ row _ rfl
  rw [parameters]
  change j < 2 at bound
  match j with
  | 0 =>
      cases Option.some.inj (first.symm.trans row)
      let op := fun tail => callReport 3 13 4 (.function 41 []) [.copy 2] tail
        (propagate 7 (.generic 3))
      refine .assign
        (d := ptrTy)
        (events := [(0,⟨[],.copy⟩)])
        (params := [ptrTy])
        (regs := [2])
        (before := fun tail => .assign 2 (.load (.deref (.copy 9) .non_null)) ⨾ tail)
        (op := op)
        (.load
          (move := false)
          (by rw [locals,types]; decide)
          (.head _)
          (keep 2 (by decide))
          (by simp)
          rfl rfl
          (tmp 2 (by decide))
          .nil)
        (.root 0)
        (.tail _ (.head _))
        (keep 4 (by decide))
        rfl rfl rfl
        (tmp 4 (by decide))
        ?_ ?_
      · exact .call (status := F.result)
          (.declared (callee := ⟨41,[]⟩) rfl (fun _ => rfl) (fun _ => rfl)
            (.cell (site := ⟨⟨41,[]⟩,[ptrTy],F.result,[(0,0)]⟩) (.head _) (by simp)
              (by rintro n i h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
                  exact ⟨.head _,rfl⟩)) (.alias (n := 0) rfl) (status 3 (by decide)) (keep 3 (by decide))
            (word 13 (by decide)) (keep 13 (by decide)) (by decide))
          result (status 7 (by decide)) id
      · exact .jump (by decide) ⟨⟨1,by simp,rfl,by decide⟩,rfl⟩
  | 1 =>
      cases Option.some.inj (last.symm.trans row)
      exact .finish
        (by rw [locals,types]; decide)
        (.tail _ (.head _))
        rfl rfl
        (tmp 5 (by decide))
        result
        (status 6 (by decide))
        wrap
  | _ + 2 => omega

/-- The actual caller is safe under the shared input and callee contracts.
    Both return paths and the dispatch rank are discharged internally. -/
theorem forward_entry {P : Value → Pred C}
    (input : ReferenceInput Z s around lowered 0 P false [(0,.scalar .bool)])
    (wrap
      : ∀ v,
          HasType D ptrTy v
          → HasType D Z.typing.frame.result (success Z.typing.frame.result v))
    (calls : Rust.SoundCalls Z (.registers (signature Z.typing.frame.result)))
    : Rust.BorrowSafe projectedSource lowered
      ∧ Safe laws s around goal
          (.about .to_go_on (.before_body lowered.body .in_function)) := by
  obtain ⟨f,h,borrow⟩ := coverage interface 0 (by decide)
  cases Option.some.inj (h.symm.trans found)
  have rows := typed input.frame.locals input.frame.result wrap
  have program := rows.wellTyped (b := (forward 21).body) (env := {interface 0 with first := crate.size}) (by decide +kernel)
    (input.frame.locals.trans (by decide +kernel)) parameters lowered_body
  refine ⟨borrow,type_soundness _ _ _ program ?_ calls borrow progress⟩
  refine .registers (P := fun _ => P) ⟨⟨input.frame,?_,?_,rfl,by simp [signature,NestedCells]⟩,?_⟩
  · simpa [signature] using input.holder
  · simpa [signature] using input.own
  intro base w ty
  simpa [signature,bundle,sep_emp] using input.result (.ptr (base 0)) w ty

private def noSummary (i : Nat) : BorrowEvidence :=
  {evidence i with info := {contract 21 with call := fun _ _ => none}}

private theorem no_graph (env : Nat → Rust.Structural.Interface)
    (f : Language.Function) (g : Graph Step)
    : ¬ Matches ((noSummary 0).openSource crate env 0) f g := by
  rintro ⟨_,start,rows⟩
  obtain ⟨_,_,_,_,_,_,_,routes,_⟩ := rows 0 start
  contradiction

-- Success at lowering cannot substitute for the absent result summary.
theorem needs_summary (env : Nat → Rust.Structural.Interface)
    : ¬ OpenCrateCoverage crate env noSummary := by
  intro all
  obtain ⟨f,_,g,checked⟩ := all 0 (by decide)
  exact no_graph env f g checked.1.1

-- The result summary supplies the checked graph. The ownership contract
-- for the external call remains a separate obligation on that graph.
theorem forward_safe (env : Nat → Rust.Structural.Interface)
    : ∃ f g,
        embeddedFunction crate env 0 = some f
        ∧ Checks ((evidence 0).openSource crate env 0) f g
        ∧ (ResourcesFor laws s around goal ((evidence 0).openSource crate env 0) f 2 g
            → Safe laws s around goal
                (.about .to_go_on (.before_body f.body .in_function))) :=
  open_dispatch_compatibility _ _ _ (coverage env) 0 (forward 21) rfl

end External
namespace Cleanup
open Rust.References

-- Two reads occur on both projected edges of the same call. Only the
-- successful edge initializes the result. The cleanup arm resumes unwinding.
private def mir : Rust.MIR.Function :=
  let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
  let invoke : Miri.MIR.TerminatorKind :=
    .Call (.Constant ⟨⟨0⟩,none,.Val .ZeroSized 1⟩)
      #[⟨⟨0⟩,.Copy ⟨1,#[]⟩⟩,⟨⟨0⟩,.Copy ⟨2,#[]⟩⟩]
      ⟨0,#[]⟩ (some 1) (.Cleanup 2) .Normal ⟨0⟩
  ⟨
    "fallible",
    0,
    #[.int .u32,.fnDef (.direct 10 [])],
    ⟨
      .Runtime .Optimized,
      2,
      none,
      #[0,0,0],
      #[
        ⟨#[],⟨info,invoke⟩,false⟩,
        ⟨#[],⟨info,.Return⟩,false⟩,
        ⟨#[],⟨info,.UnwindResume⟩,true⟩
      ]
    ⟩,
    #[]
  ⟩

private def env (i : Nat) : Rust.Structural.Interface :=
  {
    iface i with
      tempType :=
        fun k =>
          match k.port with
          | .status => 2
          | _ => 0
  }

private def fn := (embeddedFunction #[mir] env 0).get (by decide +kernel)
private def frame := Rust.Structural.frame (env 0) mir.body
private def blocks := mir.body.basicBlocks.toList

private def source :=
  borrowSource #[mir] 0 (fun _ _ => ⟨True,False⟩) (fun _ => False) {} (some fn)

private def pair : List Rust.Borrow.Places.Event := [(0,⟨[],.copy⟩),(1,⟨[],.copy⟩)]
private def writtenPair := pair ++ [(2,⟨[],.write⟩)]

private theorem start : source.accesses fn 0 = some ([],[3,4]) := by decide +kernel

private theorem done : source.accesses fn 1 = some ([(2,⟨[],.move⟩)],[]) := by
  decide +kernel

private theorem panic : source.accesses fn 2 = some ([],[]) := by decide +kernel

private theorem normal : source.accesses fn 3 = some (writtenPair,[1]) := by
  decide +kernel

private theorem unwind : source.accesses fn 4 = some (pair,[2]) := by decide +kernel

private def loadArgs (tail : Body) : Body :=
  .assign 3 (.load (.deref (.copy 11) (.int .u32)))
  ⨾ .assign 4 (.load (.deref (.copy 12) (.int .u32)))
  ⨾ tail

private def branches : Arms :=
  .arm [0]
    (loadArgs
      (callReport 5 16 6 (.function 41 []) [.copy 3,.copy 4]
        (.store (.deref (.copy 10) (.int .u32)) (.copy 6) ⨾ toBlock 2 1 ⨾ .skip)
        (toBlock 2 2 ⨾ .skip)))
    (.arm [1] (report 10 7 8 (.int .u32) (.generic 2))
      (.arm [2] (propagate 9 (.generic 2)) (.otherwise (.unreachable ⨾ .skip))))

private theorem body : fn.body = (frame.plan blocks branches).body := by decide +kernel

private def graph : Graph Step
  | 0 => some ([],[3,4])
  | 1 => some ([.read 2 [] true],[])
  | 2 => some ([],[])
  | 3 => some ([.read 0 [] false,.read 1 [] false,.write 2 []],[1])
  | 4 => some ([.read 0 [] false,.read 1 [] false],[2])
  | _ => none

private theorem checked : Checks source fn graph := by
  apply (reachable_blocks _ _ _).mpr
  constructor
  · refine ⟨(· < 5),by decide,?_⟩
    intro i hi
    match i with
    | 0 => exact ⟨[],[3,4],rfl,start,by simp,by simp,by simp,by decide +kernel,by simp⟩
    | 1 =>
        refine ⟨[.read 2 [] true],[],rfl,done,by simp,?_,by simp,by decide +kernel,?_⟩
        · intro i u h
          simp [Step.events] at h
          cases h.1; decide +kernel
        · intro _ h; rw [show source.contains fn.parameters.length [] = false by decide +kernel] at h; contradiction
    | 2 =>
        exact ⟨
          [],[],
          rfl,
          panic,
          by simp,
          by simp,
          by simp,
          by decide +kernel,
          by intro h; cases h.2
        ⟩
    | 3 =>
        refine ⟨
          [.read 0 [] false,.read 1 [] false,.write 2 []],[1],
          rfl,
          normal,
          by simp,?_,
          by simp,
          by decide +kernel,
          by simp
        ⟩
        intro i u h
        simp [Step.events] at h
        rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide +kernel
    | 4 =>
        refine ⟨
          [.read 0 [] false,.read 1 [] false],[2],
          rfl,
          unwind,
          by simp,?_,
          by simp,
          by decide +kernel,
          by simp
        ⟩
        intro i u h
        simp [Step.events] at h
        rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide +kernel
    | _ + 5 => omega
  intro i p here xs next get
  let entry := Rust.Borrow.Flow.entry source fn
  let atPoint : Nat → Point := fun n => match n with
      | 1 => entry.after [.read 0 [] false,.read 1 [] false,.write 2 []]
      | 2 => entry.after [.read 0 [] false,.read 1 [] false]
      | _ => entry
  have point : p = atPoint i := by
    clear get
    induction here with
    | entry => rfl
    | @edge i p ys targets j _ row mem ih =>
        subst p
        match i with
        | 0 =>
            cases row
            simp at mem
            rcases mem with rfl|rfl <;> rfl
        | 1 | 2 => cases row; contradiction
        | 3 | 4 => cases row; cases List.mem_singleton.mp mem; rfl
        | _ + 5 => contradiction
  subst p
  match i with
  | 0 | 2 =>
      cases get
      refine ⟨trivial,?_⟩
      intro i _
      change CheckAt _ _ []
      exact (fun st => show CheckAt _ st [] from by cases st <;> trivial) _
  | 1 =>
      cases get
      refine ⟨⟨⟨rfl,trivial⟩,trivial⟩,?_⟩
      intro i _
      simp only [atPoint,entry,Rust.Borrow.Flow.entry,Point.after,
        show fn.parameters.length = 2 by decide +kernel]
      match i with
      | 2 => exact ⟨⟨trivial,by simp⟩,initial_allowed _,trivial⟩
      | 0 | 1 | _ + 3 => trivial
  | 3 =>
      cases get
      refine ⟨⟨⟨rfl,trivial⟩,⟨rfl,trivial⟩,⟨rfl,trivial⟩,trivial⟩,?_⟩
      intro i _
      simp only [atPoint,entry,Rust.Borrow.Flow.entry,Point.after,
        show fn.parameters.length = 2 by decide +kernel]
      match i with
      | 0 | 1 => exact ⟨⟨trivial,by simp⟩,initial_allowed _,trivial⟩
      | 2 | _ + 3 => trivial
  | 4 =>
      cases get
      refine ⟨⟨⟨rfl,trivial⟩,⟨rfl,trivial⟩,trivial⟩,?_⟩
      intro i _
      simp only [atPoint,entry,Rust.Borrow.Flow.entry,Point.after,
        show fn.parameters.length = 2 by decide +kernel]
      match i with
      | 0 | 1 => exact ⟨⟨trivial,by simp⟩,initial_allowed _,trivial⟩
      | _ + 2 => trivial
  | _ + 5 => contradiction

private abbrev word := Concrete.scalar (.int .u32)

private def signature (t : Concrete) : RegisterTypes :=
  {
    RegisterTypes.empty with
      calls :=
        fun callee params status => callee = ⟨41,[]⟩ ∧ params = [word,word] ∧ status = t
      returns := fun _ => .report word
  }

-- An unwind edge that claims the success-only store cannot type the call.
example : ¬ successor source fn 3 [3,4] (some writtenPair) 2 := by
  rintro ⟨j,h,_,next,row,k,mem,eq,_⟩
  simp at h
  rcases h with rfl|rfl
  · cases Option.some.inj (normal.symm.trans row)
    cases List.mem_singleton.mp mem
    contradiction
  · cases Option.some.inj (unwind.symm.trans row)

private theorem typed {F : Frame D}
    (locals : F.locals = local_types fn)
    (result : concrete (context_for F) fn.result = some F.result)
    (wrap : ∀ v, HasType D word v → HasType D F.result (success F.result v))
    (fail : HasType D F.result (outcome F.result none))
    : Rust.FrameTyping F frame blocks branches source fn
        (.registers (signature F.result)) := by
  have types
      : local_types fn
        = [
            .int .u32,
            .int .u32,
            .int .u32,
            .int .u32,
            .int .u32,
            .generic 2,
            .int .u32,
            .int .u32,
            .generic 2,
            .generic 2,
            .non_null,
            .non_null,
            .non_null
          ]
          ++ scratchTypes := by
    decide +kernel
  rw [show fn.result = .generic 2 by decide +kernel] at result
  have reg (i : Nat) (hi : i ∈ [3,4,6,7,16]) : local_type F i = some word := by
    rw [local_type,locals,types]; simp at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl
  have status (i : Nat) (hi : i ∈ [5,8,9]) : local_type F i = some F.result := by
    rw [local_type,locals,types]; simp at hi
    rcases hi with rfl|rfl|rfl <;> exact result
  let homes : Homes := [(1,12,word),(0,11,word),(2,10,word)]
  have keep (i : Nat) (h : i ∈ [3,4,5,6,16]) : Preserves homes i := by
    intro j a c mem
    simp [homes] at mem
    simp at h
    grind
  refine ⟨rfl,fun _ => word,?_,⟨rfl,by simp [signature,RegisterTypes.empty],?_,?_⟩,?_⟩
  · refine ⟨?_,fun _ _ => rfl,fun _ _ => Write.u32_storable⟩
    intro i h
    change i < 3 at h
    match i with
    | 0 | 1 | 2 => rfl
    | _ + 3 => omega
  · intro i h; contradiction
  · intro i h
    rw [show fn.parameters.length = 2 by decide +kernel] at h
    match i with
    | 0 | 1 => intro h; contradiction
    | _ + 2 => omega
  change Rows F _ fn source 3 homes 2 branches
  apply Rows.fixed
  intro j _ events next bound _ row
  rw [show fn.parameters.length = 2 by decide +kernel]
  change j < 3 at bound
  match j with
  | 0 =>
      cases Option.some.inj (start.symm.trans row)
      refine .cleanup (o := .value) (j := 2) (d := word) (params := [word,word])
        (regs := [3,4]) (events := pair) (origins := [.value,.value]) (before := loadArgs)
        (status := F.result) ?_ (.tail _ (.tail _ (.head _))) (keep 6 (by decide)) rfl rfl
        Write.u32_storable (reg 6 (by decide)) ?_ (by decide) ?_ (by decide) ?_
      · exact .load (move := false) (by rw [locals,types]; decide)
          (.tail _ (.head _)) (keep 3 (by decide)) (by decide) rfl rfl (reg 3 (by decide))
          (.load (move := false) (by rw [locals,types]; decide)
            (.head _) (keep 4 (by decide)) (by decide) rfl rfl (reg 4 (by decide)) .nil)
      · exact .declared (callee := ⟨41,[]⟩) rfl (fun _ => rfl) (fun _ => rfl)
          (.plain ⟨rfl,rfl,rfl⟩) .value (status 5 (by decide)) (keep 5 (by decide))
          (reg 16 (by decide)) (keep 16 (by decide)) (by decide)
      · exact ⟨⟨3,by simp,by decide,[1],normal,1,by simp,rfl,by decide⟩,replace_same rfl⟩
      · exact ⟨⟨4,by simp,by decide,[2],unwind,2,by simp,rfl,by decide⟩,rfl⟩
  | 1 =>
      cases Option.some.inj (done.symm.trans row)
      exact .finish
        (by rw [locals,types]; decide)
        (.tail _ (.tail _ (.head _)))
        rfl rfl
        (reg 7 (by decide))
        result
        (status 8 (by decide))
        wrap
  | 2 =>
      cases Option.some.inj (panic.symm.trans row)
      exact .resume result (status 9 (by decide)) fail
  | _ + 3 => omega

-- The normal and cleanup rows must precede the blocks they jump to.
private theorem progress : Rust.DispatchProgress Z source fn :=
  progress_of_order [0,3,4,1,2] (by decide +kernel)

example : orderedRows source fn [0,1,2] = false := by decide +kernel
example : orderedRows source fn [0,1,2,3,4] = false := by decide +kernel

theorem safe {P : Local → Value → Pred C}
    (input : RegisterInput Z s around fn (signature Z.typing.frame.result) P)
    (wrap
      : ∀ v,
          HasType D word v
          → HasType D Z.typing.frame.result (success Z.typing.frame.result v))
    (fail : HasType D Z.typing.frame.result (outcome Z.typing.frame.result none))
    (calls : Rust.SoundCalls Z (.registers (signature Z.typing.frame.result)))
    : embeddedFunction #[mir] env 0 = some fn
      ∧ Rust.BorrowSafe source fn
      ∧ Safe laws s around goal
          (.about .to_go_on (.before_body fn.body .in_function)) := by
  have rows := typed input.frame.locals input.frame.result wrap fail
  have program := rows.wellTyped (b := mir.body) (env := env 0) (by decide +kernel) (input.frame.locals.trans (by decide +kernel))
    (by decide +kernel) body
  have borrow : Rust.BorrowSafe source fn := ⟨graph,checked⟩
  exact ⟨(Option.some_get _).symm,borrow,type_soundness _ _ _ program
    (.registers input) calls borrow progress⟩

end Cleanup

namespace Lending
open Rust.References

private def call (loans : List (Nat × Local)) : CellCall :=
  ⟨⟨41,[]⟩,[.scalar .non_null,.scalar .non_null],.scalar .bool,loans⟩

private def sig (loans : List (Nat × Local)) : RegisterTypes where
  roots := [0,1]
  cap i := i == 0
  fields _ := [(0,.scalar .bool)]
  cellCalls := [call loans]

private def ptr : Concrete := .scalar .non_null
private def homes : Homes := [(0,8,ptr),(1,9,ptr)]

private theorem keep {x : Nat} (small : x < 8) : Preserves homes x := by
  intro i a d h
  simp [homes] at h
  grind

-- Overwrite the first reference with the second and read through it.
-- The second root is shared, even though the overwritten root was exclusive.
example {D : Declarations} {F : Frame D} (edge)
    (bound : 1 < F.locals.length)
    (addr : ∀ i, 2 ≤ i → i ≤ 4 → local_type F i = some ptr)
    (bit : local_type F 5 = some (.scalar .bool))
    (dest : local_type F 6 = some F.result) (ret : F.result = .scalar .bool)
    : StackOps F (sig []) homes 7 edge 2 (entrySources (sig []))
        [(1,⟨[],.copy⟩),(0,⟨[],.write⟩),(0,⟨[.behind],.copy⟩)]
        (transfer 9 8 2 3 .non_null
          (follow 8 4 .non_null
            (.assign 5 (.load (.deref (.copy 4) .bool))
              ⨾ .assign 6 (.operand (.copy 5))
              ⨾ .return (.copy 6)
              ⨾ .skip))) := by
  refine .assign (d := ptr) (params := [ptr]) (regs := [2]) (events := [(1,⟨[],.copy⟩)])
    (before := fun tail => .assign 2 (.load (.deref (.copy 9) .non_null)) ⨾ tail)
    (op := fun tail => .assign 3 (.operand (.copy 2)) ⨾ tail)
    (.load (move := false) bound (.tail _ (.head _)) (keep (by decide)) (by simp)
      rfl rfl (addr 2 (by decide) (by decide)) .nil)
    (.root 1) (.head _) (keep (by decide)) rfl rfl rfl (addr 3 (by decide) (by decide))
    .copyFrom ?_
  refine .returnValue (params := [.scalar .bool]) (regs := [5])
    (before :=
      fun tail =>
        follow 8 4 .non_null (.assign 5 (.load (.deref (.copy 4) .bool)) ⨾ tail))
    (op := fun tail => .assign 6 (.operand (.copy 5)) ⨾ tail)
    (.through (pre := []) (root := 1) (move := false) ?_ (by simp) (keep (by decide))
      (by simp) bit .nil)
    dest (keep (by decide)) ?_
  · exact ⟨Nat.zero_lt_of_lt bound,.whole (.head _) rfl,keep (by decide),addr 4 (by decide) (by decide),
      ⟨0,.base rfl,.head _⟩,rfl⟩
  · rw [ret]; exact .copy

example {D : Declarations} (F : Frame D) (place path c)
    : ¬ Rust.Storage.Through F (sig []) homes
          (replace (entrySources (sig [])) 0 (.root 1)) 0 0 4 (.deref (.copy 8) .non_null)
          [] place path c := by
  intro ref
  cases ref.pointer.base_origin

-- The order of arguments can differ from that of the caller's holders.
example
    : CallSite (sig [(0,1),(1,0)]) [.root 1,.root 0]
        ⟨41,[]⟩ [.scalar .non_null,.scalar .non_null] (.scalar .bool) := by
  refine .cell (site := call [(0,1),(1,0)]) (.head _) (by decide) ?_
  intro n i mem
  simp [call] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [sig]

-- A single exclusive footprint cannot be handed over twice.
example (callee params result)
    : ¬ CallSite (sig [(0,0),(1,0)]) [.root 0,.root 0] callee params result := by
  intro site
  cases site with
  | plain h => contradiction
  | cell mem unique _ =>
      obtain rfl := List.mem_singleton.mp mem
      simp [call] at unique

end Lending

namespace Guards
open Rust.References (RegisterTypes)

private def good := toBlock 0 1 ⨾ .skip
private def trap := .unreachable ⨾ .skip

-- Assert(false, expected = false) negates its operand before testing it.
-- Its failure arm cannot be entered.
example {D : Declarations} {F : Frame D}
    (input : local_type F 1 = some (.scalar .bool))
    (tmp : local_type F 2 = some (.scalar .bool))
    : StackOps F RegisterTypes.empty [] 0 (fun _ n _ => n = 1) 3
        (entrySources RegisterTypes.empty) []
        (.assign 1 (.operand (.constant .bool 0))
          ⨾ .assign 2 (.unary .not .bool (.copy 1))
          ⨾ .cond (.copy 2) good trap
          ⨾ .skip) := by
  refine .test (x := 1)
    (before := fun tail => .assign 1 (.operand (.constant .bool 0)) ⨾ tail)
    (.literal (v := .bool false) (by simp [Rust.Storage.Preserves]) (by simp) input rfl
      ⟨rfl,_,rfl⟩ .nil)
    (.negated tmp (by simp [Rust.Storage.Preserves])) ?_
  rintro (_|_) ⟨_,fact⟩
  · exact .jump (n := 1) (by decide) rfl
  · obtain ⟨v,eq,holds⟩ := fact 0 _ rfl
    cases Option.some.inj eq
    change Value.bool true = .bool false at holds; contradiction

-- Only the actual key may discharge a switch with a trapping default.
example {D : Declarations} {F : Frame D}
    (input : local_type F 1 = some (.scalar (.int .u32)))
    : StackOps F RegisterTypes.empty [] 0 (fun _ n _ => n = 1) 3
        (entrySources RegisterTypes.empty) []
        (.assign 1 (.operand (.constant (.int .u32) 7))
          ⨾ dispatch 1 (.arm [7] good (.otherwise trap))) := by
  obtain ⟨literal,typed⟩ := block_number (F := F) (n := 7) (by decide)
  refine .switchOn (x := 1) (kind := .u32) (cases := .arm [7] good (.otherwise trap))
    (before := fun tail => .assign 1 (.operand (.constant (.int .u32) 7)) ⨾ tail)
    (.literal (by simp [Rust.Storage.Preserves]) (by simp) input literal typed .nil) ?_
  rintro bits ⟨_,v,_,fact,select⟩
  obtain ⟨_,eq,holds⟩ := fact 0 _ rfl
  cases Option.some.inj eq
  change v = .int .u32 (.pos 7) at holds
  subst v
  change some 7 = some bits at select
  cases select
  exact .jump (n := 1) (by decide) rfl

-- Unknown Boolean values still admit both outcomes.
example (b : Bool) (base : Local → Pointer) : Origins base [.value] [.bool b] := by
  rintro (_|n) o h
  · cases h; exact ⟨_,rfl,trivial⟩
  · contradiction

end Guards

namespace Trap

-- Runtime shape and an honest, empty borrow projection do not exclude a
-- reachable trap. This is a hand-built MIR input, independent of rustc.
private def mir : Rust.MIR.Function :=
  ⟨
    "trap",
    0,
    #[.int .u32],
    ⟨.Runtime .Optimized,0,none,#[0],#[⟨#[],⟨⟨⟨0⟩,0⟩,.Unreachable⟩,false⟩]⟩,
    #[]
  ⟩

private def fn := (embeddedFunction #[mir] iface 0).get (by decide +kernel)

private def source :=
  borrowSource #[mir] 0 (fun _ _ => ⟨False,False⟩) (fun _ => False) {} (some fn)

private def graph : Graph Step := fun _ => some ([],[])

private def arms :=
  Arms.arm [0] (.unreachable ⨾ .skip) (.otherwise (.unreachable ⨾ .skip))

private theorem checked : Checks source fn graph := by
  apply (reachable_blocks _ _ _).mpr
  constructor
  · refine ⟨(· = 0),rfl,?_⟩
    rintro _ rfl
    exact ⟨[],[],rfl,by decide +kernel,by simp,by simp,by simp,by decide +kernel,
      by simp [show source.returnsAt 0 = false by decide +kernel]⟩
  · intro i p _ xs next h
    cases h
    refine ⟨trivial,?_⟩
    intro i _
    change CheckAt _ _ []
    cases p.locals i <;> trivial

theorem borrow_safe_trap (ctx : Denotation.Context) (l : Locals)
    : Rust.Structural.runtime mir.body = true
      ∧ embeddedFunction #[mir] iface 0 = some fn
      ∧ Rust.BorrowSafe source fn
      ∧ dispatchBody fn.body = (toBlock 0 0 ⨾ .loop (dispatch 0 arms) ⨾ .skip)
      ∧ Rattle.Trees.root (run_body ctx (local_types fn) (blockAt 0 arms) l) = .fault :=
  ⟨by decide +kernel,(Option.some_get _).symm,⟨graph,checked⟩,by decide +kernel,by rfl⟩

end Trap

end Tests.Rust.Compatibility
