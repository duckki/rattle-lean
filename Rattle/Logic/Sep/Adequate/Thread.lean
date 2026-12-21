-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Finite safety for Rattle's call stack. See sep/src/Adequate/Thread.antt.
module

public import Rattle.Logic.Sep.Adequate.Progress

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Trees
  Rattle.Triples
variable {R : Resources.{0}} {L : Logic R} {w : World} {n me : Nat} {v : View}
  {P Q F G : Assertion R} {c : Claim}

open Machine.Thread

abbrev Root := Node (Op ⊕ₛ Call) Value Computation
abbrev Within (limit f : Fold) := ∀ b, Allows f b → Allows limit b

theorem includes {a b : Fold} (h : Includes a b) : Within a b := by
  unfold Includes at h
  cases e : a.only with
  | some _ => rw [e] at h; exact h
  | none =>
      rw [e] at h
      intro op allow
      cases op with
      | abort k => cases k <;> simp [Allows,e] <;> exact h allow
      | on_world r =>
          cases r <;> simp [Allows,e]
          rename_i o
          cases o <;> simp
      | _ => simp [Allows,e]

def rule (L : Logic R) (me : Nat) (f : Fold)
    : (op : Operation) → (Answer op → Assertion R) → Assertion R
  | .inr i,K => starts L f me i K
  | .inl b,K => once_allowed L ⟨me,f⟩ (.inl b) K

theorem to_rule (f : Fold) (me : Nat) (op : Operation) (K : Answer op → Assertion R)
    : Entails (once_allowed L ⟨me,f⟩ op K) (rule L me f op K) := by
  cases op with
  | inl => exact entails_refl _
  | inr i =>
      rintro v r ⟨z,can,m⟩
      refine ⟨z,can.1,?_⟩
      change (match (L.fold i z).measure with
        | none => free L me (meets_row L me i z K)
        | some _ => meets_row L me i z K).holds v r at m
      split at m
      · obtain ⟨a,b,j,x,y⟩ := m
        exact y v (fun _ => id) a _ (R.comm j) x
      · exact m

-- An active derivation keeps the resources of its callers in J. Only
-- the caller that resumes can spend its postcondition and its frame.
inductive Handles (L : Logic R) (me : Nat) : Thread → Assertion R → Prop where
  | weaken {t P Q} : Entails P Q → Handles L me t Q → Handles L me t P
  | run {f : Fold} {cs : List Caller} {I : Line R} {post : Value → Assertion R}
    {J : Assertion R} (t : Computation)
    : Within L.program_fold f → Leads L ⟨me,f⟩ I (at_return post)
      → (∀ x, Handles L me (at_node (.ret x) cs) (post x ∗ J))
      → Handles L me (at_node (root t) cs) (I t ∗ J)
  | resume {x : Value} {k : Caller} {cs P}
    : Handles L me (at_node (root (k x)) cs) P
      → Handles L me (at_node (.ret x) (k :: cs)) P
  | end_thread {f : Fold} {x : Value}
    : Within L.program_fold f → Handles L me (at_node (.ret x) []) (finishes L ⟨me,f⟩ x)
  | action {f : Fold} {cs} {op : Operation} {k : Answer op → Computation}
    {K : Answer op → Assertion R} {J : Assertion R}
    : Within L.program_fold f → MayDo f op
      → (∀ x, Handles L me (at_node (root (k x)) cs) (K x ∗ J))
      → Handles L me (at_node (.op op k) cs) (rule L me f op K ∗ J)
  | dozing {t P J} : Handles L me t (P ∗ J) → Handles L me t (on_waking L me P ∗ J)

theorem starts_thread {i : Invocation} {f : Fold} (lim : Within L.program_fold f)
    : Handles L me (new_thread i) (starts L f me i (finishes L ⟨me,f⟩)) := by
  have e : Entails (starts L f me i (finishes L ⟨me,f⟩))
      (rule L me f (.inr i) (finishes L ⟨me,f⟩) ∗ emp) := by
    rw [sep_emp]; exact entails_refl _
  apply Handles.weaken e
  apply Handles.action (op := .inr i) (K := finishes L ⟨me,f⟩) (J := emp) lim trivial
  intro x
  rw [sep_emp]
  exact Handles.end_thread lim

def Occupied (L : Logic R) (me : Nat) (w : World) (n : Nat) (F : Assertion R)
    (t : Thread) :=
  ∃ P, Handles L me t P ∧ Live L w n (w.history.views me) P F

def Ready (L : Logic R) (me : Nat) (w : World) (n : Nat) (F : Assertion R) : Thread → Prop
  | at_node .fault _ => False
  | at_node (.ret x) [] =>
      ∃ f,
        Within L.program_fold f ∧ Live L w n (w.history.views me) (finishes L ⟨me,f⟩ x) F
  | at_node (.ret x) (k :: cs) => Occupied L me w n F (at_node (root (k x)) cs)
  | at_node (.choose _ k) cs => ∀ i, Occupied L me w n F (at_node (root (k i)) cs)
  | at_node (.op op k) cs =>
      ∃ f K J,
        Within L.program_fold f
        ∧ MayDo f op
        ∧ (∀ x, Handles L me (at_node (root (k x)) cs) (K x ∗ J))
        ∧ Live L w n (w.history.views me) (rule L me f op K ∗ J) F

private theorem prepared {cs : List Caller} {I : Line R} {post : Value → Assertion R}
    {f : Fold} {J : Assertion R} (lim : Within L.program_fold f)
    (d : Leads L ⟨me,f⟩ I (at_return post))
    (ret : ∀ x, Handles L me (at_node (.ret x) cs) (post x ∗ J)) (s : Root)
    (h : Live L w n (w.history.views me) (node_rule L ⟨me,f⟩ (fun _ => never) I s ∗ J) F)
    : Ready L me w n F (at_node s cs) := by
  cases s with
  | ret | fault =>
      obtain ⟨_,_,_,_,⟨_,_,_,bad,_⟩,_⟩ := h
      exact False.elim bad
  | choose arity k =>
      intro i
      exact ⟨_,Handles.run (k i) lim d ret,
        h.mapAt (frame (fun _ _ g => g i) (entails_refl _))⟩
  | op op k =>
      rw [Live,at_sep,sep_assoc] at h
      let K := fun x => I (k x)
      have g : Valid (at_view (given (MayDo f op) (once_allowed L ⟨me,f⟩ op K))
          (w.history.views me) ∗ _) := h
      obtain ⟨may,good⟩ := g.factAt
      have action := good.mapAt (to_rule f me op K)
      rw [← sep_assoc,← at_sep] at action
      exact ⟨f,K,J,lim,may,fun x => Handles.run (k x) lim d ret,action⟩

theorem get_ready (o : ObjectiveState L) {t : Thread} (awake : awaken me w = w)
    (h : Occupied L me w n F t)
    : Ready L me w n F t := by
  obtain ⟨P,good,live⟩ := h
  induction good with
  | weaken e _ ih => exact ih (live.mapAt e)
  | resume sub _ => exact ⟨_,sub,live⟩
  | end_thread lim => exact ⟨_,lim,live⟩
  | action lim may next _ => exact ⟨_,_,_,lim,may,next,live⟩
  | @dozing t P J _ ih =>
      rw [Live,at_sep,sep_assoc] at live
      have x : Live L w n (w.history.views me) (on_waking L me P)
          (at_view J (w.history.views me) ∗ F) := Valid.permute (by ac_rfl) live
      have y : Entails (on_waking L me P)
          (wand (everything L w n) (upd (everything L w n ∗ P))) := by
        intro v r h
        have z := h w n
        rwa [awake] at z
      have z := x.mapAt y
      have e := (o.all w n).at_eq (w.history.views me)
      have g : Valid (at_view (wand (everything L w n) (upd (everything L w n ∗ P)))
          (w.history.views me) ∗ at_view (everything L w n) (w.history.views me) ∗
          L.mint ∗ at_view J (w.history.views me) ∗ F) := by
        conv => rhs; rhs; lhs; rw [e]
        exact z
      have a := g.applyAt.updateAt (entails_refl _)
      rw [at_sep,e] at a
      apply ih
      rw [Live,at_sep]
      exact Valid.permute (by ac_rfl) a
  | @run f cs I post J t lim d ret ih =>
      rw [Live,at_sep] at live
      have x : Live L w n (w.history.views me) (I t)
          (at_view J (w.history.views me) ∗ F) := Valid.permute (by ac_rfl) live
      rcases progress o d x with done | ⟨K,tail,step⟩
      · obtain ⟨a,yes⟩ := done.extractAt
        obtain ⟨eq,p⟩ := yes.factAt
        subst t
        apply ih a
        rw [Live,at_sep]
        exact Valid.permute (by ac_rfl) p
      · apply prepared lim tail ret
        rw [Live,at_sep]
        unfold tree_rule at step
        exact Valid.permute (by ac_rfl) step

end Rattle.Sep.Adequate
