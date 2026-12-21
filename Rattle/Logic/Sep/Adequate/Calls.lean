-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Adequate/Thread.antt
-- Reference: rattle/logic/sep/src/Adequate/Calls.antt
-- Entering a body consumes a smaller measure, or exposes an empty
-- obligation account for an unmeasured jump.
module

public import Rattle.Logic.Sep.Adequate.Prepare
public import Rattle.Logic.Sep.Adequate.Start

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Trees
  Rattle.Triples

variable {R : Resources.{0}} {L : Logic R} {p : Program} {me : Nat} {f : Fold}

open Machine.Thread
variable {scope : Scope} {w : World} {n : Nat} {F P Q J : Assertion R} {t : Thread}
  {news : News} {a b rest : Plan} {cs : List Caller}

theorem Budget.done {op : Job} (h : Budget L p me f op) : Offers op [] := by
  cases h; assumption

theorem Budget.reply {op : Job} (h : Budget L p me f op) : Offers op [tick] := by
  cases h; assumption

private theorem enter_row {i : Invocation} {z : L.Ghost i} {K : Value → Assertion R}
    {k : Caller} {op job : Job} {cost : Plan} (lim : Allowed L me scope f)
    (inc : Includes f (L.fold i z)) (total : Strict L me scope → IsTotal (L.fold i z))
    (next : ∀ x, Paced L p me scope (at_node (root (k x)) cs) rest (K x ∗ J))
    (h : AtSeat L w n me (meets_row L me i z K ∗ J) F)
    (money : Budget L p me (L.fold i z) op)
    (d
      : Rated L ⟨me,L.fold i z⟩ op (at_tree (enter p i) (L.pre me i z))
          (at_return (L.post me i z)) cost)
    (pay
      : Offers job (cost ++ [tick])
        ∨ CanReset L p me scope w n F (at_node (.op (.inr i) k) cs) (job :: rest))
    : ∃ b,
        LocalMove L p me scope w n F news (at_node (.op (.inr i) k) cs) (job :: rest) b
        ∧ Sitting L p me scope w n F (at_node (root (enter p i)) (k :: cs)) b := by
  let W := allA fun v => wand (L.post me i z v) (K v)
  have e : Entails (meets_row L me i z K ∗ J)
      (at_tree (enter p i) (L.pre me i z) (enter p i) ∗ W ∗ J) := by
    unfold meets_row
    rw [sep_assoc]
    exact frame (fun _ _ hp => ⟨rfl,hp⟩) (entails_refl _)
  refine ⟨
    cost ++ tick :: rest,?_,
    _,
    .run (enter p i)
      ⟨
        fun o a =>
          lim.program o (includes inc o a),
        total,
        fun l e o a => lim.limited l e o (includes inc o a)
      ⟩
      money d ?_,
    h.mapAt e
  ⟩
  · rcases pay with offer|reset
    · have g : LocalMove L p me scope w n F news (at_node (.op (.inr i) k) cs)
          (job :: rest) ((cost ++ [tick]) ++ rest) := .pick offer
      simpa using g
    · exact .jump reset
  intro s
  apply Paced.ret
  intro v
  apply Paced.resume
  apply Paced.weaken _ (next v)
  rw [← sep_assoc,sep_comm (L.post me i z v)]
  exact frame (Entails.then' (frame (fun _ _ h => h v) (entails_refl _)) apply_wand)
    (entails_refl _)

theorem move_local {s : Thread} (bodies : Bodies L p) (move : ThreadStep p t s)
    (g : Exposed L p me scope t a P) (h : AtSeat L w n me P F)
    : ∃ b, LocalMove L p me scope w n F news t a b ∧ Sitting L p me scope w n F s b := by
  cases move with
  | chooses _ _ _ i =>
      cases g with
      | choose e next =>
          exact ⟨_,pop e,_,next i,h.mapAt (frame (fun _ _ h => h i) (entails_refl _))⟩
  | returns =>
      cases g with
      | resume d => exact ⟨_,pop_tick,_,d,h⟩
  | reserves =>
      cases g with
      | action _ ac next =>
          cases ac with
          | usual money => exact ⟨_,pop money.done,_,next (),h⟩
  | calls i k cs =>
      cases g with
      | @action f job _ K _ _ rest J _ lim ac next =>
          cases ac with
          | first each =>
              obtain ⟨z,hz⟩ := (separate h).extractAt
              obtain ⟨⟨inc,total⟩,r⟩ := hz.factAt
              obtain ⟨_,_,money,d,pay⟩ := each z total
              exact enter_row lim inc total next (combine r) money d (.inl pay)
          | usual money may =>
              have live
                  : AtSeat L w n me (calls L f me i K)
                      (at_view J (w.history.views me) ∗ F) :=
                separate h
              obtain ⟨z,hz⟩ := live.extractAt
              obtain ⟨call,row⟩ := hz.factAt
              have total := fun e => call.total (lim.2 e)
              cases e : (L.fold i z).measure with
              | some m =>
                  rw [e] at row
                  let r : Row L f := ⟨i,z,call,m,e⟩
                  cases money with
                  | mk _ _ paid d pay =>
                      exact enter_row lim call.1 total next (combine row) (paid r) (d r)
                        (.inl (pay r))
              | none =>
                  rw [e] at row
                  have reset
                      : CanReset L p me scope w n F (at_node (.op (.inr i) k) cs)
                          (job :: rest) := by
                    refine ⟨
                      fun s => ?_,
                      free L me (meets_row L me i z K) ∗ J,?_,
                      discard.then' discard,?_
                    ⟩
                    · have on := (total s).1
                      simp [e] at on
                    · apply Paced.weaken _
                        (Paced.action (op := .inr i) lim (.usual money may) next)
                      apply frame _ (entails_refl _)
                      intro v r hr
                      refine ⟨z,call,?_⟩
                      rw [e]
                      exact hr
                    · rw [emp_sep]; exact combine row
                  obtain ⟨inner,paid⟩ := budget bodies me (L.fold i z)
                  obtain ⟨cost,d⟩ := rate inner (bodies.meets i me z).leads
                  exact enter_row lim call.1 total next (combine (row.mapAt free_out))
                    paid d (.inr reset)

theorem main_open {i} (total : Strict L 0 scope → IsTotal L.program_fold)
    : Entails (main_call L i)
        (opening L L.program_fold 0 scope i (finishes L ⟨0,L.program_fold⟩)) := by
  rintro v r ⟨z,h,g⟩
  refine ⟨z,⟨h.1,fun s => h.total (total s)⟩,?_⟩
  split at g
  · exact free_out (L := L) (me := 0) v r g
  · exact g

end Rattle.Sep.Adequate
