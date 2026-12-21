-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Statements/Rules.antt
-- Reference: rattle/logic/semantics/denotation/src/Denotation.antt
-- Reference: rattle/logic/sep/src/Adequate/Pool.antt
module

public import Rattle.Logic.Checker.Body
public import Rattle.Logic.Checker.Planting
public import Rattle.Logic.Sep.Statements.Symbolic
public import Rattle.Logic.Sep.Adequate.Runs

@[expose] public section
namespace Rattle.Checker
open Rattle.Assertions Rattle.Denotation Rattle.Language Rattle.Triples
  Rattle.Triples.Bind Rattle.Sep.Statements Rattle.Typing Rattle.Ownership

variable {D : Declarations} {R : Resources.{0}} {S : Setting R} {Z : Scene D S}
  {laws : HolderLaws Z} {s : State} {around : Around} {goal : Ends → Models → Prop}
  {p : Program} {f : Language.Function} {X : Activation D R} {L : Logic R}
  {P : Assertion R} {Q : Value → Assertion R}

private theorem at_index {tys : List Ty} {i : Nat} {ty : Ty} (test : Ty → Bool)
    (all : Language.all test tys = true) (found : tys[i]? = some ty)
    : test ty = true := by
  induction tys generalizing i with
  | nil => simp at found
  | cons t ts ih =>
      have h := Bool.and_eq_true_iff.mp all
      cases i with
      | zero => cases found; exact h.1
      | succ i => exact ih h.2 (i := i) found

private theorem has_started (F : Frame D) (locals : F.locals = local_types f)
    (can : can_start (context_for F) f = true)
    : Started F := by
  constructor
  intro i c eq
  unfold local_type at eq
  rw [locals] at eq
  obtain ⟨ty,found,con⟩ := Option.bind_eq_some_iff.mp eq
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp can).2).2
  have h := at_index _ all found
  change is_some (Language.bind (concrete_type D.target F.environment ty) (layout_of D)) = true at h
  rw [con] at h
  change is_some (layout_of D c) = true at h
  unfold HasLayout layout_for
  cases he : layout_of D c with
  | none => rw [he] at h; contradiction
  | some => rfl

-- At the outermost continuation, statement execution returns a flow.
-- The callee instead checks the returned value. Both binds use the
-- same body tree, even when it makes calls or never returns.
private theorem check_return {t : Code Flow} {ty : Ty}
    (result : concrete (context_for X.frame) ty = some X.frame.result)
    (post : ∀ v, HasType D X.frame.result v → Entails (X.post v) (Q v))
    (body : Triple L X.claim P (t >>= Trees.pure) (post_of X .in_function))
    : Triple L X.claim P
        (t >>= fun a => or_fault (returned_value (context_for X.frame) ty a)) Q := by
  let done := fun a => or_fault (returned_value (context_for X.frame) ty a)
  let rel := fun (x : Code Flow) (y : Code Value) =>
    ∃ u : Code Flow, (u >>= Trees.pure) = x ∧ (u >>= done) = y
  have preserves : Preserves rel := by
    rintro _ _ ⟨u,rfl,rfl⟩
    rw [root_bind,root_bind]
    cases Trees.root u with
    | ret a => exact .ret
    | fault => exact .fault
    | choose n k => exact .choice fun i => ⟨k i,rfl,rfl⟩
    | op o k => exact .op fun i => ⟨k i,rfl,rfl⟩
  apply body.transport preserves ⟨t,rfl,rfl⟩ (entails_refl _)
  rintro a _ ⟨u,eq,rfl⟩
  have returned := congrArg Trees.root eq
  rw [root_bind] at returned
  change _ = Trees.Node.ret a at returned
  cases hu : Trees.root u with
  | ret b =>
      rw [hu] at returned
      change Trees.Node.ret b = Trees.Node.ret a at returned
      cases returned
      have hu' : u = Trees.pure a := (rebuild u).symm.trans (congrArg Trees.node hu)
      rw [hu',Bind.pure_bind]
      cases a with
      | returning v =>
          rintro view r ⟨typed,h⟩
          have e : done (.returning v) = Trees.pure v := by
            simp only [done,returned_value,(has_type_iff result).mpr typed,only_if,
              Bool.cond_true,or_fault]
          exact ⟨v,e.symm,post v typed view r h⟩
      | _ => exact fun _ _ h => False.elim h
  | _ => rw [hu] at returned; cases returned

private theorem reserve_if {c : Claim} {t : Code Value} (b : Bool) (room : Room)
    (run : Triple L c P t Q)
    : Triple L c P (reserving b room t) Q := by
  cases b
  · exact run
  · exact Triple.reserve (next := fun _ => t) (room := room) (root_node _) run

-- function_rule at the body position, before the administrative advances.
theorem function_rule {args : List Value} {params : List Concrete}
    (env : Denotation.context_of D f params = some (context_for X.frame))
    (locals : X.frame.locals = local_types f)
    (typed : have_types (context_for X.frame) args f.parameters = true)
    (result : concrete (context_for X.frame) f.result = some X.frame.result)
    (post : ∀ v, HasType D X.frame.result v → Entails (X.post v) (Q v))
    (body
      : Started X.frame
        → Triple L X.claim P
            (code_at X.frame (fun i => args[i]?) .to_go_on
              (.before_body f.body .in_function))
            (post_of X (.before_body f.body .in_function)))
    : Triple L X.claim P (denotation D f params args X.frame.result) Q := by
  unfold denotation prologue
  apply reserve_if
  apply reserve_if
  have checks : check_result (context_for X.frame) f X.frame.result = some () := by
    simp [check_result,result,Language.bind,only_if,same_type]
  simp only [env,or_fault,Triples.Bind.pure_bind,goes_on,result,holds_of,same_type,
    decide_true,typed,Bool.true_and,Bool.not_true,Bool.and_false,Bool.or_false]
  cases can : can_start (context_for X.frame) f with
  | false =>
      constructor
      apply Leads.by_step
      rintro _ _ _ ⟨rfl,_⟩
      simp only [tree_rule,Bool.cond_false,Denotation.aborting,root_node]
      exact ⟨trivial,trivial,trivial⟩
  | true =>
      simp only [Bool.cond_true,checks,or_fault,Triples.Bind.pure_bind,run_function,typed,
        only_if]
      have h := body (has_started X.frame locals can)
      simp only [code_at,resume,and_then,locals] at h
      exact check_return result post h

/-- The facts connecting an invocation to the state at the first MIR position.
    Pre and post are entailments, with no execution or simulation premise. -/
structure CallEntry (laws : HolderLaws Z) (s : State) (around : Around)
    (goal : Ends → Models → Prop) (f : Language.Function) (callee : Callee)
    (args : List Value) (result : Concrete) (me : Nat)
    (z : S.logic.Ghost (.call callee args result)) where
  environment
    : Denotation.context_of D f callee.generic_args = some (context_for Z.typing.frame)
  locals : Z.typing.frame.locals = local_types f
  arguments : have_types (context_for Z.typing.frame) args f.parameters = true
  result_type
    : concrete (context_for Z.typing.frame) f.result = some Z.typing.frame.result
  expected : Z.typing.frame.result = result
  claim : (activation S Z.typing).claim = ⟨me,S.logic.fold (.call callee args result) z⟩
  world : World S
  ended : List Nat
  holds : Holds laws s around world
  always : Always world goal
  knows : Knows D world.assigned (fun i => args[i]?)
  pre
    : Entails (S.logic.pre me (.call callee args result) z)
        (held (hypotheses Z.typing (context_of Z s around world []) ended))
  post
    : ∀ v,
        HasType D Z.typing.frame.result v
        → Entails ((activation S Z.typing).post v)
            (S.logic.post me (.call callee args result) z v)

theorem Safe.call {callee : Callee} {args : List Value} {result : Concrete} {me : Nat}
    {z : S.logic.Ghost (.call callee args result)}
    (safe : Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function)))
    (entry : CallEntry laws s around goal f callee args result me z)
    : Triple S.logic ⟨me,S.logic.fold (.call callee args result) z⟩
        (S.logic.pre me (.call callee args result) z)
        (denotation D f callee.generic_args args result)
        (S.logic.post me (.call callee args result) z) := by
  rw [← entry.claim]
  have eq := entry.expected
  subst result
  apply function_rule (X := activation S Z.typing) entry.environment entry.locals
    entry.arguments entry.result_type entry.post
  intro begun
  exact consequence entry.pre
    (safe_iff.mp safe entry.world entry.holds entry.always entry.ended begun _ entry.knows trivial)
    (fun _ => entails_refl _)

-- Contract rows of an all-MIR program. The chosen type entries determine
-- every holder. Foreign callees can instead use Adequate.Bodies directly.
def CheckedCall (S : Setting R) (p : Program) (callee : Callee)
    (args : List Value) (result : Concrete) (me : Nat)
    (z : S.logic.Ghost (.call callee args result))
    : Prop :=
  ∃ (f : Language.Function) (Z : Scene p.declarations S)
    (T : Planting.Descriptions R) (B : Holders.LoanRules S) (types : Planting.Entries Z T)
    (s : State) (around : Around) (goal : Ends → Models → Prop),
    let laws := Planting.holders_of_entries Z T B types
    p.functions callee.id = some f
    ∧ Nonempty (CallEntry laws s around goal f callee args result me z)
    ∧ Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function))

structure CheckedProgram (S : Setting R) (p : Program) : Prop where
  target : p.declarations.target = S.logic.target
  platform : p.system_calls = S.logic.system_calls
  calls : ∀ callee args result me z, CheckedCall S p callee args result me z

theorem CheckedProgram.bodies (program : CheckedProgram S p)
    : Sep.Adequate.Bodies S.logic p where
  target := program.target
  platform := program.platform
  meets := by
    rintro ⟨callee,args,result⟩ me z
    obtain ⟨f,_,_,_,_,_,_,_,found,⟨entry⟩,safe⟩ := program.calls callee args result me z
    rw [enter,found,tree_for]
    exact safe.call entry

theorem CheckedProgram.adequate {support : Sep.Adequate.Support S.logic} {i : Invocation}
    (program : CheckedProgram S p) (init : Sep.Adequate.Initialized support p i)
    : Sep.Adequate.Guarantees support p i :=
  Sep.Adequate.adequate program.bodies init

end Rattle.Checker
