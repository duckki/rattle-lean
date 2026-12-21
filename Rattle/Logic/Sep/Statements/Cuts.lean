-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From sep/src/Statements/{Rules,Steps,Loops}.antt.
-- Reference: rattle/logic/sep/src/Triple.antt
-- The tree equations for joining and iterating are proved by Leads transport.
module

public import Rattle.Logic.Sep.Statements.Steps

@[expose] public section
namespace Rattle.Sep.Statements
open Rattle.Assertions Rattle.Denotation Rattle.Language Rattle.Triples
  Rattle.Triples.Bind Rattle.Trees
variable {D : Declarations} {R : Resources.{0}} {L : Logic R} {X : Activation D R}
  {P : Assertion R} {A : Assigned} {s : Stack R} {c : Claim} {B : Type}

structure Invariant (R : Resources) where
  Ghost : Type
  locals : Ghost → List (Nat × Value)
  holds : Ghost → Assertion R
  size : Ghost → Nat

-- The computed statement either reaches a cut with new locals or passes
-- through the rest of the stack. Only the former needs a new proof.
private theorem through_cut (splitFlow : Flow → Locals ⊕ Flow) (k : Flow → Code B)
    (back : Locals → Code B) (target : Code Flow → Code B)
    (step
      : ∀ t,
          root (target t)
          = graft (fun f => root (Sum.elim back k (splitFlow f))) target (root t))
    {t : Code Flow} {post : Locals ⊕ B → Assertion R} {O : Code B → Assertion R}
    (ways : Triple L c P (t >>= fun f => absorb k (splitFlow f)) post)
    (next : ∀ l, Leads L c (at_tree (back l) (post (.inl l))) O)
    (done : ∀ b, Entails (post (.inr b)) (O (Trees.pure b)))
    : Leads L c (at_tree (target t) P) O := by
  let route := fun f => absorb k (splitFlow f)
  let tag := fun b : B => (Trees.pure (.inr b) : Code (Locals ⊕ B))
  let rel := fun x y => (∃ u : Code Flow, (u >>= route) = x ∧ target u = y) ∨ (y >>= tag) = x
  have pass (y : Code B) : Related rel (root (y >>= tag)) (root y) := by
    rw [root_bind]
    cases root y with
    | ret => exact .ret
    | fault => exact .fault
    | choose => exact .choice fun _ => .inr rfl
    | op => exact .op fun _ => .inr rfl
  have preserves : Preserves rel := by
    rintro x y (⟨u,rfl,rfl⟩ | rfl)
    · rw [root_bind,step]
      cases root u with
      | ret f =>
          simp only [graft,route]
          cases splitFlow f with
          | inl l => exact .ret
          | inr f => exact pass (k f)
      | fault => exact .fault
      | choose n q => exact .choice fun i => .inl ⟨q i,rfl,rfl⟩
      | op o q => exact .op fun i => .inl ⟨q i,rfl,rfl⟩
    · exact pass _
  have passed (y : Code B) (r : Locals ⊕ B) (eq : (y >>= tag) = Trees.pure r)
      : Sum.elim back Trees.pure r = y := by
    have result := congrArg root eq
    rw [root_bind] at result
    change _ = Node.ret r at result
    cases e : root y with
    | ret b =>
        rw [e] at result
        change Node.ret (.inr b) = Node.ret r at result
        cases result
        exact (congrArg node e.symm).trans (rebuild _)
    | _ => rw [e] at result; cases result
  have arrived (r : Locals ⊕ B) (y : Code B) (e : rel (Trees.pure r) y)
      : Sum.elim back Trees.pure r = y := by
    rcases e with ⟨u,eq,rfl⟩ | e
    · have result := congrArg root eq
      rw [root_bind] at result
      change _ = Node.ret r at result
      cases hu : root u with
      | ret f =>
          have hu' : u = Trees.pure f := (rebuild u).symm.trans (congrArg node hu)
          rw [hu',Bind.pure_bind] at eq
          rw [← rebuild (target u),step,hu]
          simp only [graft,rebuild]
          unfold route at eq
          generalize splitFlow f = a at eq ⊢; cases a with
          | inl l =>
              have ret := congrArg root eq
              change Node.ret (.inl l) = Node.ret r at ret
              cases ret
              rfl
          | inr f => exact passed (k f) r eq
      | _ => rw [hu] at result; cases result
    · exact passed y r e
  apply Leads.by_way_of _ (Leads.by_way_of (ways.leads.transport preserves) _)
  · apply skip
    rintro _ _ _ ⟨rfl,p⟩
    exact ⟨_,.inl ⟨t,rfl,rfl⟩,rfl,p⟩
  · apply Leads.by_cases (Locals ⊕ B) (fun r => at_tree (Sum.elim back Trees.pure r) (post r))
    · rintro _ _ _ ⟨_,e,r,rfl,h⟩
      exact ⟨r,arrived r _ e,h⟩
    · rintro (l|b)
      · exact next l
      · apply skip
        rintro _ _ _ ⟨rfl,h⟩
        exact done b _ _ h

theorem arrive {l : Locals} (cut : Cut R) (g : cut.Ghost) (allowed : cut.Allowed g)
    (eq : HasValues A (cut.assigned g)) (knows : Knows D A l)
    : Entails (cut.holds g ∗ held cut.kept) (at_cut D cut l) :=
  fun _ _ h => ⟨g,⟨allowed,knows.has_values eq⟩,h⟩

private theorem at_meeting {cut : Cut R} {l : Locals} {t : Code B}
    {O : Code B → Assertion R}
    (next
      : ∀ g,
          cut.Allowed g
          → Knows D (cut.assigned g) l
          → Leads L c (at_tree t (cut.holds g ∗ held cut.kept)) O)
    : Leads L c (at_tree t (at_cut D cut l)) O := by
  let State := {g : cut.Ghost // cut.Allowed g ∧ Knows D (cut.assigned g) l}
  apply Leads.by_cases State (fun g => at_tree t (cut.holds g.val ∗ held cut.kept))
  · rintro _ _ _ ⟨e,g,ok,h⟩
    exact ⟨⟨g,ok⟩,e,h⟩
  · exact fun g => next _ g.property.1 g.property.2

theorem join_rule {statement : Statement} (cut : Cut R)
    (inside : Executes L X P A (settled (.to_run statement) (.before_join cut s)))
    (rest
      : ∀ g,
          Executes L X (cut.holds g ∗ held cut.kept) (cut.assigned g)
            (settled .to_go_on s))
    : Executes L X P A (.about (.to_run statement) s) := by
  constructor
  intro begun l knows _
  let k := resume X.frame s
  let back := fun l => k (.normally l)
  have ways := (from_settled inside).it begun l knows trivial
  constructor
  apply through_cut at_join k back (fun t => t >>= k) _ ways
  · intro now
    apply at_meeting (cut := cut) (D := D)
    exact fun g _ has => ((from_settled (rest g)).it begun now has trivial).leads
  · exact fun b _ _ h => ⟨b,rfl,h⟩
  · intro t
    rw [root_bind]
    cases root t with
    | ret f => cases f <;> rfl
    | _ => rfl

-- An edge can pay for progress either by descent or by discharging the
-- thread's obligations. The second alternative requires a partial claim.
structure Progress {G : Type} (L : Logic R) (c : Claim) (I : G → Assertion R)
    (Next : G → G → Prop) where
  Falls : G → G → Prop
  descends : ∀ g, Acc (fun z y => Falls y z) g
  each_round
    : ∀ g h,
        Next g h → Falls g h ∨ (¬ IsTotal c.fold ∧ Entails (I h) (free L c.thread (I h)))

theorem all_alike {G : Type} (L : Logic R) (c : Claim) (I : G → Assertion R)
    (Next : G → G → Prop)
    (kind
      : (∀ g, Acc (fun z y => Next y z) g)
        ∨ (¬ IsTotal c.fold ∧ ∀ g, Entails (I g) (free L c.thread (I g))))
    : Nonempty (Progress L c I Next) := by
  rcases kind with descends | ⟨partialClaim,empty⟩
  · exact ⟨Next,descends,fun _ _ h => .inl h⟩
  · exact ⟨fun _ _ => False,fun _ => .intro _ fun _ h => False.elim h,
      fun _ h _ => .inr ⟨partialClaim,empty h⟩⟩

private def circuit (run : Locals → Code Flow) (k : Flow → Code B) (t : Code Flow) :=
  let step := fun l => run l >>= fun f => Trees.pure (after_iteration f)
  generate (grow_iterate step) (t >>= fun f => Trees.pure (after_iteration f)) >>= k

private def again (run : Locals → Code Flow) (k : Flow → Code B) (l : Locals) :=
  let step := fun l => run l >>= fun f => Trees.pure (after_iteration f)
  generate (grow_iterate step) (Trees.pure (.inl l)) >>= k

private theorem root_again (run : Locals → Code Flow) (k : Flow → Code B) (l : Locals)
    : root (again run k l) = .choose (.fin 0) fun _ => circuit run k (run l) := by
  unfold again
  rw [root_bind,generated]
  rfl

private theorem circuit_step (run : Locals → Code Flow) (k : Flow → Code B)
    (t : Code Flow)
    : root (circuit run k t)
      = graft (fun f => root (Sum.elim (again run k) k (after_iteration f)))
          (circuit run k) (root t) := by
  unfold circuit
  rw [root_bind,generated,grow_iterate,root_bind]
  cases root t with
  | ret f =>
      simp only [graft]
      cases after_iteration f with
      | inl => exact (root_again _ _ _).symm
      | inr => rfl
  | _ => rfl

theorem loop_with_progress {body : Body} (cut : Cut R)
    (Next : cut.Ghost → cut.Ghost → Prop)
    (progress : Progress L X.claim (fun g => cut.holds g ∗ held cut.kept) Next)
    (each
      : ∀ g,
          Executes L X (cut.holds g ∗ held cut.kept) (cut.assigned g)
            (settled .to_go_on
              (.before_body body (.in_loop {cut with Allowed := Next g} s))))
    (g : cut.Ghost) (eq : HasValues A (cut.assigned g))
    : Executes L X (cut.holds g ∗ held cut.kept) A (.about (.to_run (.loop body)) s) := by
  constructor
  intro begun initial knows _
  let run := run_body (context_for X.frame) X.frame.locals body
  let k := resume X.frame s
  let whole := fun l => circuit run k (run l)
  let I := fun h => cut.holds h ∗ held cut.kept
  let entry := {cut with Allowed := fun _ => True}
  let top := fun t => someA fun l => at_tree (whole l) (at_cut D entry l) t
  let done := at_return (post_of X s)
  let more := fun t => free L X.claim.thread (tree_rule L X.claim top t)
  let stop := fun t => either (done t) (given (¬ IsTotal X.claim.fold) (more t))
  have turn
      : ∀ y,
        ∀ l,
          Knows D (cut.assigned y) l
          → Leads L X.claim (at_tree (whole l) (I y)) stop := by
    intro y
    induction y
      using (show WellFounded
                    (fun z y =>
                      progress.Falls y z) from ⟨progress.descends⟩).induction with
    | h y ih =>
        intro l has
        have ways := (from_settled (each y)).it begun l has trivial
        apply through_cut after_iteration k (again run k) (circuit run k)
          (circuit_step run k) (t := run l) ways
        · intro now
          apply at_meeting (cut := {cut with Allowed := Next y}) (D := D)
          intro z allowed known
          rcases progress.each_round y z allowed with smaller | ⟨part,empty⟩
          · apply Leads.by_way_of _ (ih z smaller now known)
            apply Leads.by_step
            rintro _ _ _ ⟨rfl,h⟩
            rw [tree_rule,root_again]
            exact fun _ => ⟨rfl,h⟩
          · apply skip
            rintro _ v r ⟨rfl,h⟩
            refine ⟨false,part,?_⟩
            change (more (again run k now)).holds v r
            unfold more tree_rule
            rw [root_again]
            apply under_free (P := I z) _ _ v r (empty _ _ h)
            exact fun _ _ p _ => ⟨now,rfl,z,⟨trivial,known⟩,p⟩
        · exact fun b _ _ h => ⟨true,b,rfl,h⟩
  have cycle : Leads L X.claim top stop := by
    apply Leads.by_cases Locals (fun l => at_tree (whole l) (at_cut D entry l))
      (fun _ => entails_refl _)
    intro l
    apply at_meeting
    exact fun y _ has => turn y l has
  constructor
  apply Leads.by_way_of (turn g initial (knows.has_values eq)) _
  apply Leads.by_cases Bool
    (fun b t => if b then done t else given (¬ IsTotal X.claim.fold) (more t))
  · rintro _ _ _ ⟨b,h⟩
    exact ⟨b,h⟩
  · rintro (_|_)
    · apply Leads.by_cases (PLift (¬ IsTotal X.claim.fold)) (fun _ => more)
      · exact fun _ _ _ ⟨p,h⟩ => ⟨⟨p⟩,h⟩
      · intro part
        apply Leads.by_repeating part.down top (fun _ => entails_refl _)
        apply Leads.by_way_of cycle
        apply skip
        rintro _ _ _ ⟨(_|_),h⟩
        · exact ⟨false,h.2⟩
        · exact ⟨true,h⟩
    · exact skip fun _ => entails_refl _

theorem loop_statement_rule {body : Body} (cut : Cut R)
    (Next : cut.Ghost → cut.Ghost → Prop)
    (kind
      : (∀ g, Acc (fun z y => Next y z) g)
        ∨ (¬ IsTotal X.claim.fold
            ∧ ∀ g,
                Entails (cut.holds g ∗ held cut.kept)
                  (free L X.claim.thread (cut.holds g ∗ held cut.kept))))
    (each
      : ∀ g,
          Executes L X (cut.holds g ∗ held cut.kept) (cut.assigned g)
            (settled .to_go_on
              (.before_body body (.in_loop {cut with Allowed := Next g} s))))
    (g : cut.Ghost) (eq : HasValues A (cut.assigned g))
    : Executes L X (cut.holds g ∗ held cut.kept) A (.about (.to_run (.loop body)) s) := by
  obtain ⟨progress⟩ := all_alike L X.claim (fun h => cut.holds h ∗ held cut.kept) Next kind
  exact loop_with_progress cut Next progress each g eq

end Rattle.Sep.Statements
