-- Reference: rattle/logic/sep/src/State/Model.antt
-- Reference: rattle/logic/sep/src/Proofs/Adequacy.antt
-- Machine-side premises of finite adequacy for Stored.setting.
module

public import Rattle.Logic.Sep.Adequate.Runs
public import Rattle.Logic.Ownership.Agreement

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Triples
open Rattle.Triples.State Rattle.Ownership

variable {C : Type} {m : RunClaims} {w : World} {n : Nat}

theorem machine_objective : Objective (machine_state C m w n) := by
  apply Objective.pair
  · apply Objective.pair _ (fun _ _ _ => id)
    apply Objective.some
    intro _
    apply Objective.pair (fun _ _ _ => id)
    apply Objective.pair
    · apply Objective.each
      intro k
      unfold recorded
      split <;> exact fun _ _ _ => id
    · apply Objective.some
      apply Objective.slots
      exact fun _ _ _ _ _ => id
  · apply Objective.pair _ (fun _ _ _ => id)
    apply Objective.some
    intro r
    apply Objective.pair _ (fun _ _ _ => id)
    apply Objective.some
    intro t
    apply Objective.some
    intro _
    apply Objective.pair _ (fun _ _ _ => id)
    apply Objective.each
    intro i
    cases r.lying i with
    | none => exact Objective.eitherA (fun _ _ _ => id) (fun _ _ _ => id)
    | some z => cases z; exact fun _ _ _ => id

private theorem fewer (ss : List Sleeper) (t a i : Nat)
    : times_listed (without (fun s => eqb s.thread i) ss) t a ≤ times_listed ss t a := by
  unfold times_listed
  induction ss with
  | nil => exact Nat.le_refl _
  | cons s ss ih =>
      simp only [without,List.filter_cons]
      cases eqb s.thread i <;> simp only [Bool.cond_true,Bool.cond_false,List.filter_cons]
        <;> split <;> simp -failIfUnchanged only [List.length_cons] <;> omega

theorem awake_state (i : Nat)
    : Entails (machine_state C m w n) (machine_state C m (awaken i w) n) := by
  apply frame (entails_refl _)
  apply frame _ (entails_refl _)
  rintro _ _ ⟨r,h⟩
  exact ⟨⟨r.lying,r.known,r.less,fun t a =>
    Nat.le_trans (fewer w.sleepers t a i) (r.complete t a)⟩,h⟩

theorem refusal_state (size : Nat)
    : Entails (machine_state C m w n) (machine_state C m (refused w size) n) := by
  simp only [machine_state,refused,trace_state,logged_part,List.filter_append]
  simp
  exact entails_refl _

theorem learn_state (parent child : Nat)
    : Entails (machine_state C m w n)
        (machine_state C m (new_world w parent child) n) := by
  apply frame _ (entails_refl _)
  apply frame _ (entails_refl _)
  rintro _ _ ⟨coherent,h⟩
  have ext (old : History) : Extends old (new_world w parent child).history =
      Extends old w.history := by
    apply propext
    constructor <;> intro e <;> exact ⟨e.longer,e.accesses,e.messages,e.fenced,e.woken⟩
  have same : snapshots_state C (new_world w parent child).history =
      snapshots_state C w.history := by
    exact congrArg (fun K : History → Prop =>
      someA (slots C .snapshots (fun _ old => given (K old) emp) emp))
      (funext ext)
  refine ⟨⟨?_,coherent.fenced,coherent.released,coherent.latest⟩,?_⟩
  case refine_2 => simp only [same]; exact h
  intro t k e
  change (learn child (w.history.views parent) w.history).views t k = true at e
  simp only [learn] at e
  by_cases he : eqb t child = true
  · simp [he,Machine.join] at e
    exact e.elim (coherent.views parent k) (coherent.views t k)
  · simp [he] at e
    exact coherent.views t k e

def reserve (C : Type) (i : Nat) :=
  supply C .horizons false 0
  ∗ halves_from C .owed [] i
  ∗ halves_from C .locals [] i
  ∗ halves_from C .stakes .vacant i

theorem next_half {i : Nat} {t : Table} {x : payload C t}
    : Entails (halves_from C t x i)
        (var C t i (.half .whole) x ∗ halves_from C t x (i + 1)) := by
  apply Ghost.split
  intro j _ _
  by_cases a : j = i
  · subst j; simp [show ¬ i+1 ≤ i by omega]; exact .to_first _
  · by_cases e : i ≤ j
    · simp [a,e,show i+1 ≤ j by omega]; exact .to_second _
    · simp [a,e,show ¬ i+1 ≤ j by omega]; exact .to_second _

def support (interpret : C → Pred C) (D : Declarations) (m : RunClaims)
    (contracts : Contracts C)
    : Support (Stored.setting interpret D m contracts).logic where
  mint := fun _ _ _ => id
  state _ _ := machine_objective
  joins_all := m.joins_all
  allowed trace := m.Allowed (logged_part m trace)
  trace := by
    rintro _ _ _ _ ⟨_,_,_,_,_,_,_,_,_,_,_,⟨ok,_⟩,_⟩
    exact ⟨ok,trivial⟩
  awaken _ _ := awake_state
  refusal _ _ := refusal_state
  learn _ _ := learn_state
  reserve := reserve C
  cold := by
    rintro _ i _ _ ⟨_,_,_,j,⟨q,h⟩,_,_,k,⟨_,_,l,s,_⟩,_⟩
    obtain ⟨_,bad,_⟩ := (j Table.horizons i 0 0).sub (h i 0 0)
      (((s i 0 0).extend (l Table.horizons i 0 0)).extend (k Table.horizons i 0 0))
    simp only [ite_eq_left,Nat.zero_le,Ghost.fragment] at bad
    cases bad
  fresh := by
    intro i v
    have e : Entails (reserve C i)
        (supply C .horizons false 0 ∗ (obligations C i [] ∗ halves_from C .owed [] (i+1)) ∗
          (var C .locals i (.half .whole) [] ∗ halves_from C .locals [] (i+1)) ∗
          (var C .stakes i (.half .whole) .vacant ∗ halves_from C .stakes .vacant (i+1))) :=
      frame (entails_refl _) (frame next_half (frame next_half next_half))
    change Entails _ (((obligations C i [] ∗ var C .locals i (.half .whole) []) ∗
      var C .stakes i (.half .whole) .vacant) ∗ reserve C (i+1))
    apply e.then'
    unfold reserve
    have equal : ∀ P Q : Pred C, P = Q → Entails P Q := by
      intro P Q h; rw [h]; exact entails_refl _
    apply equal
    ac_rfl

end Rattle.Sep.Adequate
