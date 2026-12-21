-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From sep/src/Statements/{Control,Steps}.antt.
module

public import Rattle.Logic.Sep.Statements.Symbolic
public import Rattle.Logic.Triples.Bind

@[expose] public section
namespace Rattle.Sep.Statements
open Rattle.Assertions Rattle.Denotation Rattle.Language Rattle.Triples
  Rattle.Triples.Bind
variable {D : Declarations} {R : Resources.{0}} {L : Logic R} {X : Activation D R}
  {P : Assertion R} {A : Assigned} {s : Stack R} {l : Locals}

private theorem reserving_bind {B C : Type} {t : Code B} {k : B → Code C}
    {Q : C → Assertion R} (needed : Bool) (room : Room)
    (h : Triple L X.claim P (t >>= k) Q)
    : Triple L X.claim P (reserving needed room t >>= k) Q := by
  cases needed
  · exact h
  · exact Triple.reserve (bind_operation (o := .inl (.reserve room))
      (next := fun _ => t) (Bind.root_node _) k) h

private theorem advancing (p : Position R)
    : RunsFrom L X P l (advance p) → RunsFrom L X P l p := by
  fun_cases advance p <;> try exact fun h => h
  case case1 =>
    intro h _
    simp only [RunsFrom,code_at,resume,and_then,run_statement,post_of] at *
    apply reassociate
    simp only [Bind.pure_bind]
    exact h trivial
  case case5 =>
    intro h _
    simp only [RunsFrom,code_at,resume,and_then,run_body,post_of] at *
    apply reassociate
    apply reserving_bind (X := X)
    exact h trivial
  all_goals
    intro h e
    simp only [RunsFrom,code_at,resume,after_iteration,absorb,at_join,and_then,
      run_statement,run_body,Result,post_of,Bind.pure_bind] at *
    first
    | exact h e
    | exact bind_triple (h e) fun _ => Triple.ret (entails_refl _)

theorem from_advanced (p : Position R) (n : Nat) (h : Executes L X P A (advance_by n p))
    : Executes L X P A p := by
  induction n generalizing p with
  | zero => exact h
  | succ n ih =>
      exact ⟨fun start l knows => advancing p ((ih (advance p) h).it start l knows)⟩

theorem from_settled {f : Focus} (h : Executes L X P A (settled f s))
    : Executes L X P A (.about f s) :=
  from_advanced _ 32 h

theorem Executes.weaken {Q : Assertion R} {p : Position R} (h : Executes L X P A p)
    (pre : Entails Q P)
    : Executes L X Q A p := by
  cases p
  constructor
  intro start l knows typed
  exact consequence pre (h.it start l knows typed) fun _ => entails_refl _

-- A logical update may borrow the world, but must give it back and
-- preserve any framed resources before the next instruction.
theorem Executes.update {Q : Assertion R} {p : Position R} (h : Executes L X Q A p)
    (pre : Entails (L.world ∗ P) (upd (L.world ∗ Q)))
    : Executes L X P A p := by
  cases p
  constructor
  intro start l knows typed
  constructor
  apply Leads.by_way_of _ (h.it start l knows typed).leads
  apply Leads.by_ghost
  rintro _ u r ⟨rfl,hp⟩ v grow m rm join mint w n z later b total k world
  let rest := L.outer ∗ L.machine_state w n ∗ L.mint
  have run : Entails (everything L w n ∗ L.mint ∗ P) (upd (everything L w n ∗ L.mint ∗ Q)) := by
    have perm (B : Assertion R) : everything L w n ∗ L.mint ∗ B = (L.world ∗ B) ∗ rest := by
      unfold everything rest
      ac_rfl
    rw [perm,perm]
    exact upd_frame pre
  have ready := P.mono (fun i g => later i (grow i g)) (R.right_unit _) hp
  have keep := L.mint.mono later (R.right_unit _) mint
  intro f ok
  obtain ⟨y,⟨b',rm',k',world',m',r',j',mint',q⟩,valid⟩ := run z total
    ⟨b,rm,R.comm k,world,m,r,R.comm join,keep,ready⟩ f ok
  exact ⟨y,⟨b',rm',k',world',m',r',j',mint',rfl,q⟩,valid⟩

theorem Executes.cases {p : Position R} {I : Type} {Q : I → Assertion R}
    (h : ∀ i, Executes L X (Q i) A p)
    : Executes L X (someA Q) A p := by
  cases p
  constructor
  intro start l knows typed
  constructor
  apply Leads.by_cases I (fun i => at_tree _ (Q i)) _ (fun i => (h i |>.it start l knows typed).leads)
  exact fun _ _ _ ⟨e,i,q⟩ => ⟨i,e,q⟩

theorem refute {p : Position R} (bad : Entails P never) : Executes L X P A p := by
  cases p
  constructor
  intro _ _ _ _
  exact ⟨skip fun _ v r ⟨_,hp⟩ => False.elim (bad v r hp)⟩

theorem returning {src : Operand} {v : Value}
    (code : operand_in X.frame A src = some (X.frame.result,v))
    (h : Executes L X P A (settled (.to_return v) s))
    : Executes L X P A (.about (.to_run (.«return» src)) s) := by
  constructor
  intro start l knows _
  obtain ⟨read,typed⟩ := operand_reads knows _ code
  simp only [code_at,run_statement,read,Language.bind,or_fault,Bind.pure_bind]
  exact (from_settled h).it start l knows typed

theorem finishing {v : Value} (h : Entails P (X.post v))
    : Executes L X P A (.about (.to_return v) .in_function) :=
  ⟨fun _ _ _ typed => Triple.ret (fun w r hp => ⟨typed,h w r hp⟩)⟩

theorem aborting (allowed : X.claim.fold.may_abort = true)
    : Executes L X P A (.about (.to_run (.abort .user_abort)) s) := by
  constructor
  intro _ _ _ _
  constructor
  apply Leads.by_step
  rintro _ _ _ ⟨rfl,_⟩
  simp only [tree_rule,code_at,run_statement,Denotation.aborting,root_bind,root_node,
    Trees.graft]
  exact ⟨allowed,allowed,trivial⟩

theorem branching {src : Operand} {t f : Body} {b : Bool}
    (code : operand_in X.frame A src = some (.scalar .bool,.bool b))
    (next : Executes L X P A (settled .to_go_on (.before_body (cond b t f) s)))
    : Executes L X P A (.about (.to_run (.cond src t f)) s) := by
  constructor
  intro start l knows _
  have read := (operand_reads knows _ code).1
  simp only [code_at,run_statement,read,Language.bind,as_bool,or_fault,Bind.pure_bind]
  have h := (from_settled next).it start l knows trivial
  cases b <;> exact h

-- For a pure rvalue, the symbolic computation must predict a typed
-- value in every local environment realizing the assignment table.
def Computes (F : Frame D) (A : Assigned) (r : Rvalue) (c : Concrete) (v : Value) :=
  ∀ l,
    Knows D A l
    → run_rvalue D.target r (evaluate (context_for F) l r) = Trees.pure v ∧ HasType D c v

theorem Computes.operand {src : Operand} {c : Concrete} {v : Value}
    (code : operand_in X.frame A src = some (c,v))
    : Computes X.frame A (.operand src) c v := by
  intro l knows
  obtain ⟨read,typed⟩ := operand_reads knows _ code
  exact ⟨by rw [evaluate,read]; rfl, typed⟩

theorem assigning {x : Nat} {r : Rvalue} {c : Concrete} {v : Value}
    (dest : local_type X.frame x = some c) (rhs : Computes X.frame A r c v)
    (next : Executes L X P ((x,(c,v)) :: A) (settled .to_go_on s))
    : Executes L X P A (.about (.to_run (.assign x r)) s) := by
  constructor
  intro start l knows _
  obtain ⟨result,typed⟩ := rhs l knows
  simp only [code_at,run_statement,show (context_for X.frame).declarations = D from rfl,
    result,Bind.pure_bind,finish_with,write_value dest typed,Language.bind,or_fault]
  exact (from_settled next).it start _ (knows.assign typed) trivial

end Rattle.Sep.Statements
