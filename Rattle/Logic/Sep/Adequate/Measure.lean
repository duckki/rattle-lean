-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From triples/src/Measure.antt and sep/src/Adequate/Thread.antt.
module

public import Rattle.Logic.Triples.Rule

@[expose] public section
namespace Rattle.Triples

private theorem lex_finite (P : Nat → Nat → Prop)
    (step : ∀ a b, (∀ i j, i < a ∨ (i = a ∧ j < b) → P i j) → P a b)
    (a b : Nat)
    : P a b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a outer =>
      induction b using Nat.strongRecOn with
      | ind b inner =>
          apply step
          rintro i j (lt | ⟨rfl,lt⟩)
          · exact outer _ lt _
          · exact inner _ lt

theorem precedes_wf : WellFounded Precedes := by
  have all := lex_finite (fun i j => ∀ f : Futex, f.level = i → f.place = j → Acc Precedes f)
    (by
      intro i j ih f e h
      subst i j
      exact .intro f fun g hg => ih _ _ hg g rfl rfl)
  exact ⟨fun f => all _ _ f rfl rfl⟩

theorem shallower_wf : WellFounded IsShallower := by
  have finite := lex_finite (fun i j => Acc IsShallower (.bounded i j))
    (by
      intro i j ih
      constructor
      rintro (_ | ⟨k,l⟩) h
      · exact ih _ _ h
      · contradiction)
  constructor
  rintro (⟨i,j⟩ | _)
  · exact finite _ _
  constructor
  rintro (⟨i,j⟩ | _) h
  · exact finite _ _
  · contradiction

private def Children (R : Measure → Measure → Prop) : Measure → Prop
  | .no_calls => True
  | .above_both a b => Acc R a ∧ Acc R b
  | .above_all f => ∀ i, Acc R (f i)
  | .at_depth .. => Acc R .no_calls

private theorem finite_of_children {S : Measure → Measure → Prop} {m : Measure}
    (kids : Children (Below S) m)
    (extra : ∀ n, S n m → Acc (Below S) n)
    : Acc (Below S) m := by
  constructor
  intro x h
  induction h with
  | first_below => exact kids.1
  | second_below => exact kids.2
  | one_below i => exact kids i
  | none_below => exact kids
  | by_step s => exact extra _ s
  | trans left _ _ ih => exact (ih kids extra).inv left

private theorem structural_wf : WellFounded (Below (fun _ _ => False)) := by
  have base : Acc (Below (fun _ _ => False)) .no_calls :=
    finite_of_children trivial (fun _ => False.elim)
  constructor
  intro m
  induction m with
  | no_calls => exact base
  | above_both _ _ a b => exact finite_of_children ⟨a,b⟩ (fun _ => False.elim)
  | above_all _ ih => exact finite_of_children ih (fun _ => False.elim)
  | at_depth _ _ _ => exact finite_of_children base (fun _ => False.elim)

theorem measure_wf : WellFounded (Below ByDepth) := by
  have base : Acc (Below ByDepth) .no_calls := finite_of_children trivial (by intros; contradiction)
  constructor
  intro m
  induction m with
  | no_calls => exact base
  | above_both _ _ a b => exact finite_of_children ⟨a,b⟩ (by intros; contradiction)
  | above_all _ ih => exact finite_of_children ih (by intros; contradiction)
  | at_depth d m unused =>
      clear unused
      induction d using shallower_wf.induction generalizing m with
      | h d depth =>
          induction m using structural_wf.induction with
          | h m size =>
              refine finite_of_children base ?_
              intro n edge
              cases edge with
              | same_depth h => exact size _ h
              | shallower h => exact depth _ h _

theorem total_iff {a : Fold} : IsTotal a ↔ may_deadlock a = false := by
  unfold may_deadlock IsTotal
  cases a.measure <;> simp

theorem CanCall.total {a b : Fold} (call : CanCall a b) (strict : IsTotal a)
    : IsTotal b := by
  obtain ⟨ma,off⟩ := strict
  rcases call.2 with h | ⟨on,_⟩
  · unfold Falls at h
    cases e : a.measure <;> simp [e] at ma h
    cases d : b.measure <;> simp [IsTotal,d,off] at h ⊢
    exact h.2
  · simp [off] at on

theorem CanCall.smaller {a b : Fold} {m n : Measure} (call : CanCall a b)
    (parent : a.measure = some m) (child : b.measure = some n)
    : Below ByDepth n m := by
  rcases call.2 with h | ⟨_,e⟩
  · simp [Falls,parent,child] at h
    exact h.1
  · rw [child] at e; contradiction

end Rattle.Triples
