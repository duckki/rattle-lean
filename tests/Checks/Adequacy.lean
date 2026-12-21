-- Local: Lean regression checks for Rattle adequacy.
import Rattle.Logic.Sep.Adequate.Adequacy
import Rattle.Logic.Checker.Function
import Rattle.Logic.Checker.Planting
import Rattle.Logic.Typing.Holders.Stored

namespace Tests.Adequacy
open Rattle Rattle.Assertions Rattle.Language Rattle.Denotation Rattle.Triples
open Rattle.Ownership Rattle.Sep.Adequate

private def D : Declarations := ⟨x86_64,⟨1⟩,fun _ => none,fun _ => none,0,fun _ => none⟩

private def fn : Language.Function :=
  ⟨⟨0,[]⟩,[],.bool,[],.seq (.return (.constant .bool 1)) .skip⟩

private def program : Program :=
  ⟨D,fun _ => some fn,[],fun _ => none,no_foreign_code⟩

private def main : Invocation := .call ⟨0,[]⟩ [] (.scalar .bool)

private def claims : State.RunClaims where
  static_pointer _ := none
  fold := ⟨true, none, some (.above_both .no_calls .no_calls), false⟩
  is_free _ := false
  Allowed events := events = []
  system_calls _ := none
  may_hang _ := false
  sets_back _ := false
  Final how _ := how = .with_result (.bool true)
  joins_all := true
  retires_main := false

private def contract : State.Contracts Empty where
  Ghost i := PLift (i = main)
  fold _ _ := ⟨true, none, some .no_calls, false⟩
  pre _ _ _ := emp
  post _ _ _ x := given (x = .bool true) emp

private def L := (Stored.setting Empty.elim D claims contract).logic
private def S := support Empty.elim D claims contract

section Body
open Rattle.Checker Rattle.Sep.Statements Rattle.Typing

private abbrev R := Triples.State.space Empty
private def setting := Stored.setting Empty.elim D claims contract
private def token : Token := ⟨[], fun _ => entire⟩

private def frame : Frame D where
  valid := ⟨⟨3,rfl⟩,⟨4,rfl⟩,⟨3,rfl⟩,⟨12,rfl⟩,by decide,by decide⟩
  known := ⟨D.types,D.impls,fun _ _ => id,fun _ _ => id,0,Nat.zero_le _⟩
  environment := []
  locals := []
  result := .scalar .bool

private def Z (me : Nat) : Scene D setting where
  target := rfl
  tables := ⟨fun _ => ⟨true,false,[]⟩,fun _ => none,0,0,[],[],1,0⟩
  types _ :=
    ⟨
      .scalar .bool,
      fun _ _ => never,
      fun _ _ _ => never,
      fun _ _ _ => never,
      fun _ _ _ => never,
      fun _ _ _ _ => emp,
      fun _ => emp,
      fun _ _ => emp
    ⟩
  typing :=
    {
      frame := frame
      fold := contract.fold main ⟨rfl⟩
      thread := ⟨me,0,[],.whole,none,[],⟨.unbounded,.unbounded⟩⟩
      carried := emp
      token := token
      returned := emp
      post := fun v => given (v = .bool true) emp
    }
  parameters _ := []
  fixed_atoms := id
  token := token
  others := []
  frame _ _ := none
  stack := .in_function

private theorem entries (me : Nat) : Planting.Entries (Z me) (.undivided R) := by
  intro t
  constructor
  · intro _ _
    refine ⟨fun _ => Holders.forget,fun _ => .inl (fun _ => ?_)⟩
    change Entails (emp (R := R)) (emp ∗ emp)
    rw [sep_emp]
    exact entails_refl _
  · exact fun _ _ => ⟨fun _ => Holders.forget,fun _ => .inl (fun _ => entails_refl _)⟩
  · trivial
  · intro _ h; contradiction
  · intro _ h; contradiction

private def laws (me : Nat) : HolderLaws (Z me) :=
  Planting.holders_of_entries (Z me) (.undivided R)
    (Holders.Stored.loan_rules Empty.elim D claims contract) (entries me)

private def initialState : Checker.State := ⟨[],[],[],[],0⟩
private def slots := unscoped (fun _ => ⟨0,.no_provenance⟩)
private def W : World setting := ⟨id,[],fun _ => True,fun _ _ => .number 0,[]⟩

private theorem safe (me : Nat)
    : Checker.Safe (laws me) initialState slots (fun _ _ => True)
        (.about .to_go_on (.before_body fn.body .in_function)) := by
  apply safe_iff.mpr
  intro _ _ _ _ _ _ _ _
  apply Triple.of_ret (a := Flow.returning (.bool true))
  · rfl
  · change Entails _ (given _ (emp ∗ emp ∗ given _ emp))
    simp only [emp_sep]
    exact fun _ _ _ => ⟨⟨rfl,_,rfl⟩,trivial,trivial⟩

-- Each permitted call starts in a checker world and discharges Safe at
-- the body position. No reduction of the callee tree is needed here.
private theorem checked : CheckedProgram setting program where
  target := rfl
  platform := rfl
  calls := by
    intro callee args result me z
    have eq : Invocation.call callee args result = main := z.down
    cases eq
    refine ⟨fn,Z me,_,Holders.Stored.loan_rules Empty.elim D claims contract,entries me,
      initialState,slots,fun _ _ => True,rfl,⟨?_⟩,safe me⟩
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,W,[],fun _ h => by contradiction,fun _ _ => trivial,
      ⟨fun _ _ h => by contradiction⟩,?_,?_⟩
    · change Entails (emp (R := R)) ((emp ∗ emp) ∗ emp ∗ emp ∗
        observed Empty (fun _ => True) ∗ emp ∗ emp ∗ emp ∗ emp)
      simp only [emp_sep,sep_emp]
      exact fun _ _ _ => ⟨[],⟨trivial,fun _ _ => trivial⟩,trivial⟩
    · intro v _
      change Entails (emp ∗ emp ∗ given _ emp) (given _ (emp (R := R)))
      simp only [emp_sep]
      exact entails_refl _

private theorem verified : Bodies L program := checked.bodies
end Body

private theorem load {p : Program} (noStatics : p.statics = []) : Started S p main := by
  apply started noStatics (fun _ => rfl) rfl
  intro v r hr
  refine ⟨PLift.up rfl,⟨fun h => h,.inl ⟨.first_below,fun h => h⟩⟩,(State.space Empty).unit,r,
    (State.space Empty).comm ((State.space Empty).right_unit _),trivial,?_⟩
  rintro a u grow s t j ⟨rfl,_⟩
  exact main_finishes (D := D) (interpret := Empty.elim) (m := claims) (contracts := contract)
    (fun _ => rfl) u t ((main_rights L).mono grow j hr)

private theorem start : Initialized S program main := (load rfl).initialized

example (events) : ¬ Machine.MayEnd program main .faulted events :=
  (adequate (S := S) verified start).no_fault events

example (x events) (ends : Machine.MayEnd program main (.returned x) events)
    : x = .bool true := by
  have h : Ending.with_result x = .with_result (.bool true) :=
    (checked.adequate start).outcome _ _ ends
  exact Ending.with_result.inj h

open Rattle.Machine Rattle.Machine.Thread

-- Changing only the body preserves the loader and its resources. A
-- concrete three-step fault refutes the body contract via adequacy.
private def bad : Program :=
  {program with functions := fun _ => some {fn with body := .seq .unreachable .skip}}

private theorem faults : MayEnd bad main .faulted [] := by
  let z : Placement bad.declarations.target :=
    ⟨fun _ => 0,fun _ => 0,fun _ _ => ⟨0,Nat.zero_lt_succ _⟩,fun _ _ => ⟨0,Nat.zero_lt_succ _⟩⟩
  refine ⟨.running [new_thread main] (initial []),⟨z,rfl⟩,⟨?_⟩⟩
  refine .first_step (.schedules _ _ 0 (new_thread main) rfl rfl
    (.moves (.calls main Trees.pure []))) ?_
  refine .first_step (.schedules _ _ 0 _ rfl rfl
    (.moves (.reserves .for_frame _ [Trees.pure]))) ?_
  exact .first_step (.schedules _ _ 0 (at_node .fault [Trees.pure]) rfl rfl
    (.halts _ .faulted rfl)) (.no_steps _)

example : ¬ Bodies L bad :=
  fun b => (adequate b (load (p := bad) rfl).initialized).no_fault [] faults

-- Fair progress comes from the very same body derivation as safety.
-- No inspection of the concrete scheduler or instruction sequence.
private theorem whole : Keeps S program main := stored_keeps verified (load rfl)

example : EndsFairly L program main := whole.ends_fairly rfl

example : OthersReturn L program main := whole.others_return rfl
example : ThreadsReturn L program main := whole.threads_return rfl rfl

-- Equal measures cannot justify a recursive call, even between total rows.
example (f : Fold) (m : Measure) (size : f.measure = some m) : ¬ CanCall f f := by
  have no_cycle (n : Measure) : ¬ Below ByDepth n n := by
    induction n using measure_wf.induction with
    | h n ih => exact fun h => ih n h h
  exact fun call => no_cycle m (call.smaller size size)

example (f : Fold) (total : IsTotal f) : ¬ CanCall f partial_fold := by
  intro call
  have := (call.total total).1
  contradiction

-- A retry may wait for a strictly earlier place on the same level.
-- Reversing the wait would introduce a cycle in the ledger.
private def earlier : Obligation := ⟨0,⟨12,2,0,none,1⟩⟩
private def later : Obligation := ⟨1,⟨16,2,1,none,1⟩⟩

example : MayAwait [later] (.is_kept earlier) := by
  intro o h
  rw [List.mem_singleton] at h
  subst o
  exact .inr ⟨rfl,by decide⟩

example : ¬ MayAwait [earlier] (.is_kept later) :=
  fun ok =>
    (by unfold Precedes; decide : ¬ Precedes later.futex earlier.futex)
      (ok earlier List.mem_cons_self)

-- Noticing the same credit twice cannot finance two different debts.
example (F : State.Pred Empty) (news : News)
    (valid : Valid (heard L news ∗ F))
    (a : .is_noticed 0 (.is_kept earlier) ∈ news)
    (b : .is_noticed 0 (.is_kept later) ∈ news)
    : False := by
  have same := Ledger.spent_once (interpret := Empty.elim) (D := D)
    (m := claims) (contracts := contract) valid a b
  have eq := congrArg Obligation.name (Milestone.is_kept.inj same)
  contradiction

-- A total invocation under an unrestricted partial program. The loader
-- supplies both writable and shared static bytes and three retry credits.
section StaticCall

private def linked : Program :=
  {
    program with
      statics :=
        [
          ⟨0,[],.bool,.scalar_constant .bool 1,true⟩,
          ⟨1,[],.bool,.scalar_constant .bool 0,false⟩
        ]
  }

private def placement : Placement linked.declarations.target :=
  ⟨
    fun id => 16 + id,
    fun _ => 0,
    fun _ _ => ⟨0,Nat.zero_lt_succ _⟩,
    fun _ _ => ⟨0,Nat.zero_lt_succ _⟩
  ⟩

private def limit : Fold := ⟨false,some fun _ => false,some .no_calls,false⟩

private def partialClaims : State.RunClaims :=
  {
    claims with
      fold := partial_fold,
      retires_main := true,
      static_pointer := static_from linked placement
  }

private def localContract : State.Contracts Empty where
  Ghost i := PLift (i = main) × Bool
  fold _ row :=
    if row.2 then
      limit
    else
      {partial_fold with measure := some .no_calls, runs_on := true}
  pre _ _ _ := statics_bytes Empty linked placement linked.statics ∗ first_credits Empty 3
  post me i row := contract.post me i row.1

private abbrev A := (Stored.setting Empty.elim D partialClaims localContract).logic
private abbrev supported := support Empty.elim D partialClaims localContract

private theorem loaded_pair : ∃ mem, initial_memory linked placement = .done mem :=
  ⟨_,rfl⟩

private theorem linked_bodies : Bodies A linked where
  target := rfl
  platform := rfl
  meets := by
    intro i me z
    have e : i = main := z.1.down
    subst i
    apply Triple.reserve (room := .for_frame) (next := _) rfl
    exact Triple.of_ret (a := .bool true) rfl (fun _ _ _ => ⟨rfl,trivial⟩)

private def proof
    : Proved Empty.elim D partialClaims localContract linked placement main := by
  apply Proved.standard 3 (fun _ _ => id) rfl
  apply (Proved.retiring (interpret := Empty.elim) (D := D) (contracts := localContract)
    (m := partialClaims) rfl).then'
  apply Assertions.frame (entails_refl _)
  rw [sep_comm,← sep_assoc]
  let P := statics_bytes Empty linked placement linked.statics ∗ first_credits Empty 3
  rintro v r ⟨a,b,j,⟨x,y,u,pre,_⟩,rights⟩
  -- Start with the weaker row, which permits blocking and aborting.
  refine ⟨(PLift.up rfl,false),⟨id,.inl trivial⟩,a,b,j,
    P.mono (fun _ => id) u pre,?_⟩
  rintro x v' grow c d t ⟨rfl,_⟩
  exact main_finishes (D := D) (interpret := Empty.elim) (m := partialClaims)
    (contracts := localContract) (fun _ => rfl) v' d ((main_rights A).mono grow t rights)

private theorem narrower (z : A.Ghost main) : Includes (A.fold main z) limit := by
  obtain ⟨_,flag⟩ := z
  cases flag
  · exact fun _ => rfl
  · exact fun _ => id

private theorem total : AlwaysTotal A main := by
  intro me z
  apply Entails.then' _ shift_intro
  exact fun _ _ h => ⟨(z.1,true),⟨⟨rfl,rfl⟩,narrower z⟩,h⟩

private theorem within : AlwaysWithin A limit main := by
  intro me z
  apply Entails.then' _ shift_intro
  exact fun _ _ h => ⟨(z.1,true),⟨fun _ => id,narrower z⟩,h⟩

example : may_deadlock A.program_fold = true := rfl
example : may_deadlock (A.fold main (PLift.up rfl,false)) = true := rfl
example : ¬ Allows limit (.abort .user_abort) := by intro h; contradiction

example
    : ∃ mem,
        initial_memory linked placement = .done mem
        ∧ Keeps supported linked main (· = first_state main mem)
        ∧ CallReturns A linked main main (· = first_state main mem)
        ∧ CallIsWithin linked limit main main (· = first_state main mem) := by
  obtain ⟨mem,ok⟩ := loaded_pair
  exact ⟨mem,ok,proof.adequacy ok linked_bodies,
    proof.total_call_returns ok linked_bodies total,
    proof.limited_call_is_within ok linked_bodies within⟩

example : (static_from linked placement 1) = some (Memory.pointer_into 1 17) := rfl

-- The wrong placement cannot reuse a proof that names the original addresses.
example
    : ¬ Nonempty
          (Proved Empty.elim D partialClaims localContract linked
            {placement with of_static := fun i => 24 + i} main) := by
  rintro ⟨other⟩
  have e := other.pointers 0 (Memory.pointer_into 0 16) rfl
  change some (Memory.pointer_into 0 24) = some (Memory.pointer_into 0 16) at e
  cases e

-- Duplicate identifiers fault during loading, before any body can run.
private def duplicate : Program :=
  {linked with statics := linked.statics ++ linked.statics}

example : ¬ Started supported duplicate main := fun h => h.defined placement rfl

end StaticCall

-- The existing sibling is outside the call's limit. A child of the
-- selected thread inherits it.
example
    : let k := fun _ : Bool => Trees.pure (Value.bool true)
      let parent := at_node (.op (.inl (.spawn main 0)) k) []
      let step :=
        Step.schedules (program := program) [parent,new_thread main] (initial [])
          0 parent rfl rfl (.spawns main k [])
      let group := heirs_after step (· = 0)
      group 0 ∧ ¬ group 1 ∧ group 2 := by exact ⟨rfl,(show (1 : Nat) ≠ 0 by decide),rfl⟩

end Tests.Adequacy
