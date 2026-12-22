-- Local: Regression proofs for the Rust adaptation of Rattle.
import Checks.RustTranslation
import Rust.Translation.Projection.Paths
import Rust.Proofs

open Rust.Translation.Projection (ordered orderedPaths paths referenceInput)

namespace Tests.Rust.Edges
open Rattle Rattle.Language Rattle.Denotation Rattle.Triples Rattle.Assertions
open Rattle.Sep.Statements Rattle.Typing Rattle.Checker Rattle.Ownership
open Rust.Proofs Rust.Transfers Rust.References

private def place (i : Local) := Place.deref (.copy i) .bool
private def pc (n : Nat) := Value.int .u32 (.pos n)
private def jump (n : Nat) : Body := toBlock 4 n ⨾ .skip

private def fork : Body :=
  .assign 3 (.address_of (place 0)) ⨾ .cond (.copy 1) (jump 1) (jump 2) ⨾ .skip

private def fetch : Body :=
  .assign 5 (.load (place 3)) ⨾ .assign 2 (.operand (.copy 5)) ⨾ jump 3

private def put : Body :=
  .assign 6 (.operand (.constant .bool 1))
  ⨾ .store (place 0) (.copy 6)
  ⨾ .assign 2 (.operand (.constant .bool 0))
  ⨾ jump 3

private def exitBlock : Body := .return (.copy 2) ⨾ .skip

private def arms :=
  Arms.arm [0] fork
    (.arm [1] fetch
      (.arm [2] put (.arm [3] exitBlock (.otherwise (.unreachable ⨾ .skip)))))

def fn : Language.Function :=
  ⟨
    ⟨0,boolRefTerms ++ [.type_term (.int .u32)]⟩,[.non_null,.bool],
    .bool,[.bool,.non_null,.int .u32,.bool,.bool] ++ scratchTypes,
    toBlock 4 0 ⨾ .loop (dispatch 4 arms) ⨾ .skip
  ⟩

private def rank (x : Locals) : Nat :=
  match x 4 with
  | some (.int .u32 (.pos 0)) => 2
  | some (.int .u32 (.pos 3)) => 0
  | _ => 1

private def atBlock (p : Pointer) (x : Locals) :=
  (x 4 = some (pc 0) ∧ x 0 = some (.ptr p) ∧ ∃ b, x 1 = some (.bool b))
  ∨ (x 4 = some (pc 1) ∧ x 3 = some (.ptr p))
  ∨ (x 4 = some (pc 2) ∧ x 0 = some (.ptr p))
  ∨ (x 4 = some (pc 3) ∧ ∃ b, x 2 = some (.bool b))

open Rattle.Triples.State
variable {C : Type} {D : Declarations} {F : Frame D} {m : RunClaims}
  {L : Logic (space C)} {c : Claim} {carry : Pred C} {l : Locals}

private theorem body {p : Pointer} {T : Flow → Pred C}
    (machine : L.machine_state = machine_state C m) (locals : F.locals = local_types fn)
    (arg : l 0 = some (.ptr p)) (typed : HasType D (.scalar .non_null) (.ptr p))
    (flag : ∃ b, l 1 = some (.bool b))
    (done
      : ∀ b,
          Entails (Writable C D (.scalar .bool) (.ptr p) ∗ carry)
            (T (.returning (.bool b))))
    : Triple L c (Writable C D (.scalar .bool) (.ptr p) ∗ carry)
        (run_body (context_for F) F.locals fn.body l) T := by
  let P := Writable C D (.scalar .bool) (.ptr p) ∗ carry
  let J := fun x => given (atBlock p x) P
  have first : (run_statement (context_for F) F.locals (toBlock 4 0) l).raw.out.1 =
      .ret (.normally (Denotation.update l 4 (pc 0))) := by rw [locals]; rfl
  unfold fn
  rw [run_body]
  change Triple _ _ _ (run_statement _ _ _ _ >>= _) _
  rw [bind_return first,and_then]
  apply trailing_skip rfl
  apply consequence (P := J (Denotation.update l 4 (pc 0))) _
    (loop_wf (J := J) (measure rank).wf _) (fun _ => entails_refl _)
  · exact fun _ _ h => ⟨.inl ⟨rfl,arg,flag⟩,h⟩
  intro x
  apply Rust.Proofs.with_fact
  rintro (⟨whereAt,source,b,test⟩|⟨whereAt,child⟩|⟨whereAt,owner⟩|⟨whereAt,b,out⟩)
  · apply dispatch_step whereAt (k := 0) rfl
    have dest : local_type F 3 = some (.scalar .non_null) := by rw [local_type,locals]; rfl
    have addr : Located F x (place 0) p (.scalar .bool) :=
      (Projection.base (ty := .bool) rfl).locate source
    let y := Denotation.update x 3 (.ptr p)
    change Triple _ _ _ (run_body _ _ fork _) _
    rw [fork,run_body]
    change Triple _ _ _ (run_statement _ _ _ _ >>= _) _
    rw [bind_return (borrow_statement addr typed dest),and_then]
    apply trailing_skip rfl
    have bit : y 1 = some (.bool b) := test
    simp only [run_statement,Denotation.read,show Denotation.update x 3 (.ptr p) 1 =
      some (.bool b) from bit,Language.bind,as_bool]
    rw [bind_return (a := b) rfl]
    have two : rank x = 2 := by rw [rank,whereAt]; rfl
    cases b
    · apply Triple.of_ret (a := .normally (Denotation.update y 4 (pc 2)))
      · rw [locals]; rfl
      · exact fun _ _ h => ⟨show rank _ < rank x from by rw [two]; exact Nat.lt_succ_self 1,
          .inr (.inr (.inl ⟨rfl,source⟩)),h⟩
    · apply Triple.of_ret (a := .normally (Denotation.update y 4 (pc 1)))
      · rw [locals]; rfl
      · exact fun _ _ h => ⟨show rank _ < rank x from by rw [two]; exact Nat.lt_succ_self 1,
          .inr (.inl ⟨rfl,rfl⟩),h⟩
  · apply dispatch_step whereAt (k := 1) rfl
    have addr : Located F x (place 3) p (.scalar .bool) :=
      (Projection.base (ty := .bool) rfl).locate child
    have dest : local_type F 5 = some (.scalar .bool) := by rw [local_type,locals]; rfl
    change Triple _ _ _ (run_body _ _ fetch _) _
    rw [fetch,run_body]
    apply bind_when (Rust.References.Read.load_statement (exclusive := true) machine addr rfl dest)
    rintro _ ⟨v,ok,rfl⟩
    obtain ⟨b,rfl⟩ : ∃ b, v = .bool b := by
      obtain ⟨_,_,enc⟩ := ok
      cases v <;> first | exact ⟨_,rfl⟩ | contradiction
    let y := Denotation.update (Denotation.update x 5 (.bool b)) 2 (.bool b)
    apply Triple.of_ret (a := .normally (Denotation.update y 4 (pc 3)))
    · rw [locals]; cases b <;> rfl
    · have one : rank x = 1 := by rw [rank,whereAt]; rfl
      exact fun _ _ h => ⟨show rank _ < rank x from by rw [one]; exact Nat.zero_lt_one,
        .inr (.inr (.inr ⟨rfl,b,rfl⟩)),h⟩
  · apply dispatch_step whereAt (k := 2) rfl
    let y := Denotation.update x 6 (.bool true)
    have init : (run_statement (context_for F) F.locals
        (.assign 6 (.operand (.constant .bool 1))) x).raw.out.1 = .ret (.normally y) := by
      rw [locals]; rfl
    have addr : Located F y (place 0) p (.scalar .bool) :=
      (Projection.base (ty := .bool) rfl).locate owner
    change Triple _ _ _ (run_body _ _ put _) _
    rw [put,run_body]
    change Triple _ _ _ (run_statement _ _ _ _ >>= _) _
    rw [bind_return init,and_then,run_body]
    apply bind_when (Rust.References.Write.store_statement (src := .copy 6) (x := .bool true)
      machine addr rfl Rust.References.Write.bool_storable rfl ⟨rfl,_,rfl⟩)
    rintro _ rfl
    let z := Denotation.update y 2 (.bool false)
    apply Triple.of_ret (a := .normally (Denotation.update z 4 (pc 3)))
    · rw [locals]; rfl
    · have one : rank x = 1 := by rw [rank,whereAt]; rfl
      exact fun _ _ h => ⟨show rank _ < rank x from by rw [one]; exact Nat.zero_lt_one,
        .inr (.inr (.inr ⟨rfl,false,rfl⟩)),h⟩
  · apply dispatch_step whereAt (k := 3) rfl
    change Triple _ _ _ (run_body _ _ exitBlock _) _
    apply Triple.of_ret (a := .returning (.bool b))
    case post => exact done b
    simp only [exitBlock,run_body,run_statement,late_method,is_some,reserving,
      Denotation.read,out]
    rfl

theorem branch_safe {interpret : C → Pred C} {contracts : Contracts C}
    {Z : Scene D (Stored.setting interpret D m contracts)} {laws : HolderLaws Z}
    {s : Checker.State} {around : Around} {goal : Ends → Models → Prop}
    (entry : FrameMatches Z s around fn)
    (ref : ReferenceTo Z s 0 (Writable C D (.scalar .bool)))
    (post
      : ∀ p b,
          Entails (Writable C D (.scalar .bool) (.ptr p) ∗ Z.typing.carried)
            ((activation (Stored.setting interpret D m contracts) Z.typing).post
              (.bool b)))
    : Safe laws s around goal (.about .to_go_on (.before_body fn.body .in_function)) := by
  have src : local_type Z.typing.frame 0 = some (.scalar .non_null) := by
    rw [local_type,entry.locals]; rfl
  have test : local_type Z.typing.frame 1 = some (.scalar .bool) := by
    rw [local_type,entry.locals]; rfl
  apply reference_body entry (by decide) src ref
  intro l v arg typed ready
  obtain ⟨p,rfl⟩ : ∃ p, v = .ptr p := by
    obtain ⟨_,_,enc⟩ := typed
    cases v <;> first | exact ⟨_,rfl⟩ | contradiction
  obtain ⟨w,read,_,_,enc⟩ := ready 1 _ test rfl
  have flag : ∃ b, l 1 = some (.bool b) := by
    cases w <;> first | exact ⟨_,read⟩ | contradiction
  apply body (m := m) rfl entry.locals arg typed flag
  intro b
  have result : HasType D Z.typing.frame.result (.bool b) := by
    rw [← Option.some.inj entry.result]
    exact ⟨rfl,_,rfl⟩
  exact fun _ _ h => ⟨result,post p b _ _ h⟩

open Rust.Borrow (Permissions available Authorized CanRead CanWrite Describes)
open Rust.Borrow.Places

private def take : Loan := ⟨0,3,1,[.behind],false⟩

def pathsWithEnds : List (List Rust.Borrow.Places.Event) :=
  [
    [
      take.issue,
      take.bindChild,
      take.finish,(1,⟨[],.copy⟩),(0,⟨[.behind],.write⟩),
      (2,⟨[],.write⟩),(2,⟨[],.move⟩)
    ],
    [
      take.issue,
      take.bindChild,(1,⟨[],.copy⟩),(3,⟨[.behind],.copy⟩),
      take.finish,
      (2,⟨[],.write⟩),(2,⟨[],.move⟩)
    ]
  ]

def dispatches : List (List Use) :=
  List.replicate 2 (List.replicate 3 [⟨[],.write⟩,⟨[],.copy⟩]).flatten

-- The load and constant each create a temporary on just one arm.
private def traces (src : Rust.MIR.Function) (i : Local) : Option (List (List Use)) :=
  match i with
  | 4 => paths src (some 4) i
  | 5 => some [[],[⟨[],.write⟩,⟨[],.copy⟩]]
  | 6 => some [[⟨[],.write⟩,⟨[],.copy⟩],[]]
  | _ => ((orderedPaths src).bind branchLoans).map (List.map (onLocal i))

def evidence (src : Rust.MIR.Function) : Describes Use :=
  fun b i xs =>
    (Tests.Rust.Translation.result src).map (·.body) = some b
    ∧ ∃ cases, traces src i = some cases ∧ xs ∈ cases

def perms (i : Local) (q : Path) : Permissions :=
  ⟨i ≠ 0, i = 4 ∨ (i = 0 ∧ Side.behind ∈ q)⟩

theorem covered (src : Rust.MIR.Function)
    (code : Tests.Rust.Translation.result src = some fn)
    (seen : (orderedPaths src).bind branchLoans = some pathsWithEnds)
    (reg : paths src (some 4) 4 = some dispatches)
    : Rust.Coverage.Covered (some fn) (evidence src) perms := by
  refine ⟨fn,rfl,?_⟩
  intro i hi
  by_cases active : i < 7
  case neg =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt active)
    rw [Nat.add_comm]
    have quiet : traces src (j+7) = some [[],[]] := by
      unfold traces
      rw [seen]
      rfl
    simp [BorrowSafe,Rust.Borrow.OnLocal,evidence,code,quiet,fn,AcceptsFrom,fromEntry,
      afterInitialization,Accepts]
  have bound : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases bound with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  <;> simp [BorrowSafe,Rust.Borrow.OnLocal,evidence,code,traces,seen,reg,pathsWithEnds,
        onLocal, take,Loan.issue,Loan.bindChild,Loan.finish,dispatches,
        List.replicate_succ,fn, AcceptsFrom,fromEntry,afterInitialization,Option.elim,
        Accepts,Rust.Borrow.Places.Typed,perms, Authorized,Allowed,Accessible,
        Rust.Borrow.Places.advance,release, available,CanRead,CanWrite]
  intro pre _ _
  split <;> simp

-- The entry with a write followed by a use on that arm cannot be justified.
example : ¬ AcceptsFrom (perms 0) true [take.issue.2,⟨[.behind],.write⟩,release 1] := by
  intro h
  have blocked := h.2.2.2.1.2 [] (by simp)
  exact List.cons_ne_nil _ _ blocked.2

def liveOut (src : Rust.MIR.Function) :=
  (ordered src).bind (returnedLoans src.body.argumentCount (referenceInput src))

-- A local stack address has no input reference to carry its lifetime.
example
    : returnedLoans 1 (fun _ _ => true) [(0,⟨[],.share 1⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)]
      = none :=
  rfl

example
    : returnedLoans 1 (fun _ _ => false)
        [(0,⟨[.behind],.share 1⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)]
      = none :=
  rfl

-- A copied child could escape. Refuse the entire set of paths when
-- only one path needs alias evidence.
example
    : branchLoans [
        [take.issue,take.bindChild],
        [take.issue,take.bindChild,(3,⟨[],.copy⟩)]
      ]
      = none :=
  rfl

end Tests.Rust.Edges
