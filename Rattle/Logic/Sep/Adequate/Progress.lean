-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Finite-run specialization of sep/src/Adequate/{Thread,Books}.antt.
module

public import Rattle.Logic.Assertions.Separation
public import Rattle.Logic.Triples.Proofs

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Trees
  Rattle.Triples
variable {R : Resources.{0}} {L : Logic R} {w : World} {n me : Nat} {v : View}
  {P Q F G : Assertion R} {c : Claim}

structure ObjectiveState (L : Logic R) : Prop where
  mint : Objective L.mint
  state : ∀ w n, Objective (L.machine_state w n)

theorem ObjectiveState.all (o : ObjectiveState L) (w : World) (n : Nat)
    : Objective (everything L w n) := by
  rintro v u _ ⟨a,b,j,ha,hb⟩
  exact ⟨a,b,j,L.objective v u a ha,o.state w n v u b hb⟩

abbrev Live (L : Logic R) (w : World) (n : Nat) (v : View) (P F : Assertion R) :=
  Valid (at_view P v ∗ everything L w n ∗ L.mint ∗ F)

theorem shift_live (o : ObjectiveState L) (h : Live L w n v (shift L P) F)
    : Live L w n v P F := by
  have g := (h.specialize w).specialize n
  rw [← (o.all w n).at_eq v] at g
  have a := g.applyAt.updateAt (entails_refl _)
  rw [at_sep,(o.all w n).at_eq,(o.all w n).at_eq] at a
  exact Valid.permute (by ac_rfl) a

theorem ghost_live (o : ObjectiveState L) (h : Live L w n v (ghostly L P) F)
    : Live L w n v P F := by
  have g : Valid (at_view (wand L.mint (shift L (L.mint ∗ P))) v ∗ at_view L.mint v ∗
      everything L w n ∗ F) := by
    rw [o.mint.at_eq]
    unfold ghostly at h
    exact Valid.permute (by ac_rfl) h
  have a := (g.applyAt.specialize w).specialize n
  rw [← (o.all w n).at_eq v] at a
  have b := a.applyAt.updateAt (entails_refl _)
  rw [at_sep,at_sep,(o.all w n).at_eq,(o.all w n).at_eq,o.mint.at_eq] at b
  exact Valid.permute (by ac_rfl) b

abbrev Line (R : Resources) := Computation → Assertion R
variable {I O K : Line R} {t : Computation}

theorem branch (b : Leads L c K O) : Leads L c (fun s => either (O s) (K s)) O := by
  apply Leads.by_cases Bool (fun i => if i then O else K)
  · intro s v r h
    obtain ⟨i,x⟩ := h
    exact ⟨i,by cases i <;> exact x⟩
  · intro i
    cases i
    · exact b
    · exact skip (fun _ => entails_refl _)

-- Stop at the first real operation. The residual derivation is retained
-- for every answer, including when the proof passed through a loop.
theorem progress (o : ObjectiveState L) (d : Leads L c I O) (h : Live L w n v (I t) F)
    : Live L w n v (O t) F ∨ ∃ K, Leads L c K O ∧ Live L w n v (tree_rule L c K t) F := by
  induction d with
  | by_ghost g => exact .inl (ghost_live o (h.mapAt (g t)))
  | by_step g => exact .inr ⟨_,skip (fun _ => entails_refl _),h.mapAt (g t)⟩
  | by_way_of _ k ih jk =>
      rcases ih h with done | ⟨_,tail,step⟩
      · exact jk done
      · exact .inr ⟨_,.by_way_of tail k,step⟩
  | by_cases _ _ g _ ih =>
      obtain ⟨i,hi⟩ := (h.mapAt (g t)).extractAt
      exact ih i hi
  | @by_waiting I O own top news g body _ =>
      have again : Leads L c (retry L c own top []) O :=
        .by_waiting own top [] (fun _ => entails_refl _) body
      refine .inr ⟨top [],.by_way_of (body []) (branch again),h.mapAt ?_⟩
      intro v x hp
      obtain ⟨_,_,z,j,_,a,b,k,ha,hb⟩ := g t v x hp
      have step := hb v (fun _ => id) a z (R.comm k) ha [] v (fun _ => id)
        R.unit z (R.right_unit _) trivial
      exact (tree_rule L c (top []) t).mono (fun _ => id) (R.comm j) step
  | @by_repeating I O partial' top g body _ =>
      have again : Leads L c (fun s => free L c.thread (tree_rule L c top s)) O :=
        .by_repeating partial' top (fun _ => entails_refl _) body
      refine .inr ⟨top,.by_way_of body (branch again),h.mapAt ?_⟩
      intro v x hp
      obtain ⟨a,b,j,ha,hb⟩ := g t v x hp
      exact hb v (fun _ => id) a x (R.comm j) ha

end Rattle.Sep.Adequate
