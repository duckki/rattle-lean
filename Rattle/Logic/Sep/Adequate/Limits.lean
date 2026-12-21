-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Adequate/Limits.antt
-- Propagation of a call's operation limit through arbitrary finite schedules.
module

public import Rattle.Logic.Sep.Adequate.Observe

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Trees
  Rattle.Triples

variable {R : Resources.{0}} {L : Logic R} {p : Program} {me : Nat} {f : Fold}

open Rattle.Triples.State Rattle.Ownership
variable {C : Type} {m : RunClaims} {w : World} {n : Nat} {v : View} {F : Pred C}
  {interpret : C → Pred C} {D : Declarations} {contracts : Contracts C}
local notation "M" => Typing.Setting.logic (Stored.setting interpret D m contracts)

open Machine.Thread
variable {ts us : List Thread} {t s : Thread} {a : Plan} {b : Books} {u : World}
  {A : Logic (space C)} {i : Invocation}

variable {k : Caller} {cs : List Caller} {limit : Fold} {these : Nat → Prop}
  {goal : Nat → Thread → Prop} {before' after : Machine.State}

def AreWithin (limit : Fold) (these : Nat → Prop) (ts : List Thread) (w : World) :=
  ∀ j t, these j → ts[j]? = some t → is_asleep w j = false → IsWithin limit t

-- On any scheduled step the only possible new index is the old length.
-- Membership there matters only if a child actually appears.
def heirs_after : Step p before' after → (Nat → Prop) → Nat → Prop
  | .schedules ts _ me _ _ _ _, group, j => if j = ts.length then group me else group j
  | _, group, j => group j

def heirs_along {before' after : Machine.State}
    : Steps p before' after → (Nat → Prop) → Nat → Prop
  | .no_steps _, group => group
  | .first_step step rest, group => heirs_along rest (heirs_after step group)

def Throughout (P : Machine.State → Prop) {before' after : Machine.State}
    : Steps p before' after → Prop
  | .no_steps a => P a
  | .first_step (a := a) _ rest => P a ∧ Throughout P rest

def IsInside (me : Nat) (k : Caller) (cs : List Caller) (s : Machine.State) :=
  ∀ v, thread_in s me ≠ some (at_node (root (k v)) cs)

def CallIsWithin (p : Program) (limit : Fold) (main i : Invocation)
    (source : Machine.State → Prop := Starts p main) :=
  ∀ first,
    source first
    → ∀ ts us w u me k cs,
        Steps p first (.running ts w)
        → ts[me]? = some (at_node (.op (.inr i) k) cs)
        → is_asleep w me = false
        → ∀ steps : Steps p (.running ts w) (.running us u),
            Throughout (IsInside me k cs) steps
            → AreWithin limit (heirs_along steps (· = me)) us u

def Avoids (goal : Nat → Thread → Prop) (s : Machine.State) :=
  ∀ j t, thread_in s j = some t → ¬ goal j t

-- A zero visibility frontier suffices for finite prefixes. Every
-- missed write is fresh at zero, so no scheduler fairness is needed.
def Limited (A : Logic (space C)) (p : Program) (goal : Nat → Thread → Prop)
    (limit : Fold) (these : Nat → Prop) (n : Nat)
    : Machine.State → Prop
  | .halted .. => True
  | .running ts w =>
      ∃ b,
        Good A p ts w n b
        ∧ b.horizon = 0
        ∧ ∀ j,
            j < ts.length
            → (∀ t, Arrived (b.desk j).scope t → goal j t)
              ∧ (these j → (b.desk j).scope.limit = some limit)

private theorem expose_now (good : Good M p ts w n b) (found : ts[me]? = some t)
    (awake : is_asleep w me = false) (out : ¬ Arrived (b.desk me).scope t)
    : ∃ a P,
        Exposed M p me (b.desk me).scope t a P
        ∧ AtSeat M w n me P (aside M p ts w b me) := by
  obtain ⟨P,⟨paced,_⟩,live⟩ := take_seat good found
  have d := prepare bulletin listen (awake_eq awake) out ⟨P,paced,live⟩
  generalize (b.desk me).plan = a at d
  induction d with
  | now e h => exact ⟨_,_,e,h⟩
  | later _ _ _ ih => exact ih

private theorem pool_bound (step : StepBy p ts w me t (.running us u))
    : us.length ≤ ts.length + 1 := by
  generalize e : Machine.State.running us u = x at step
  cases step <;> try contradiction
  all_goals first | cases e; simp | skip
  rename_i call _ _
  cases g : call.row.exits <;> rw [g] at e <;> cases e
  simp

private theorem scheduled (bodies : Bodies M p) (found : ts[me]? = some t)
    (awake : is_asleep w me = false) (step : StepBy p ts w me t (.running us u))
    (away : Avoids goal (.running ts w))
    (h : Limited M p goal limit these (before (setback M step) n) (.running ts w))
    : Limited M p goal limit (fun j => if j = ts.length then these me else these j) n
        (.running us u) := by
  obtain ⟨b,good,zero,ok⟩ := h
  have lt := (List.getElem?_eq_some_iff.mp found).choose
  obtain ⟨a,P,act,live⟩ := expose_now good found awake (fun arr =>
    away _ _ found ((ok me lt).1 t arr))
  let stamp : Stamp := ⟨a,none,(b.desk me).scope⟩
  let c := b.put me stamp
  have same : (c.desk me) = stamp := by simp [c,Books.put]
  have g := at_same (s := stamp) found (unblocked awake) act.paced live
  have z : Fresh c.horizon (Skipped step) := by
    change Fresh b.horizon _
    rw [zero]; exact fun _ _ => Nat.zero_le _
  have e : Exposed M p me (c.desk me).scope t (c.desk me).plan P := by rw [same]; exact act
  obtain ⟨d,valid,hor,fol,_,new⟩ := physical bodies found (unblocked awake) step rfl z g e
    (by rw [put_same]; exact live)
  refine ⟨d,valid,hor.trans zero,?_⟩
  intro j l
  have old (i) : (c.desk i).scope = (b.desk i).scope := by
    by_cases h : i = me <;> simp [c,Books.put,h,stamp]
  have bound := pool_bound step
  by_cases h : j < ts.length
  · have eq := (fol.scopes j).resolve_right (fun e => Nat.not_le_of_gt h e.1)
    simp only [eq,old,ite_eq_right (Nat.ne_of_lt h)]
    exact ok j h
  have hj : j = ts.length := by omega
  have born := new j (by omega) l
  rw [old] at born
  refine ⟨?_,fun he => born.2.trans ((ok me lt).2 (by simpa [hj] using he))⟩
  simp [Arrived,born.1]

private theorem limited_step (bodies : Bodies M p) (step : Step p before' after)
    (away : Avoids goal before')
    (h : Limited M p goal limit these (needed M step n) before')
    : Limited M p goal limit (heirs_after step these) n after := by
  cases step with
  | pauses => exact h
  | wakes_up ts w i =>
      obtain ⟨b,x,z,l⟩ := h
      exact ⟨b,Moment.awaken_good x i,z,l⟩
  | schedules ts w i t found awake move =>
      cases after with
      | halted => trivial
      | running => exact scheduled bodies found awake move away h

private theorem limited_steps (bodies : Bodies M p) (steps : Steps p before' after)
    (away : Throughout (Avoids goal) steps) (these : Nat → Prop) (limit : Fold)
    (left : Nat)
    : ∃ n,
        Limited M p goal limit these n before'
        → Limited M p goal limit (heirs_along steps these) left after := by
  induction steps generalizing these with
  | no_steps => exact ⟨left,id⟩
  | first_step move rest ih =>
      obtain ⟨n,tail⟩ := ih away.2 (heirs_after move these)
      exact ⟨needed M move n,fun h => tail (limited_step bodies move away.1 h)⟩

private theorem respects (h : Limited M p goal limit these n (.running ts w))
    (away : Avoids goal (.running ts w))
    : AreWithin limit these ts w := by
  intro j t member found awake
  obtain ⟨b,g,_,bound⟩ := h
  obtain ⟨end',cap⟩ := bound j (List.getElem?_eq_some_iff.mp found).choose
  obtain ⟨_,_,act,_⟩ := expose_now g found awake (fun a => away _ _ found (end' _ a))
  cases act with
  | @action _ _ op _ _ _ _ _ _ lim act _ =>
      cases act with
      | usual _ may =>
          cases op with
          | inl => exact lim.limited _ (cap member) _ may
          | inr => trivial
      | request _ allowed => exact lim.limited _ (cap member) _ allowed
      | first => trivial
  | _ => trivial

private theorem unobserved (bodies : Bodies M p)
    (start : Launched (support interpret D m contracts) i before')
    (steps : Steps p before' (.running ts w)) (n : Nat)
    : ∃ b,
        Good M p ts w n b
        ∧ b.horizon = 0
        ∧ ∀ j, j < ts.length → ∀ t, ¬ Arrived (b.desk j).scope t := by
  have clear {a b} (r : Steps p a b) : Throughout (Avoids (fun _ _ => False)) r := by
    induction r with
    | no_steps => exact fun _ _ _ => id
    | first_step _ _ ih => exact ⟨fun _ _ _ => id,ih⟩
  obtain ⟨l,follow⟩ := limited_steps bodies steps (clear steps) (fun _ => False) partial_fold n
  have seed : Limited M p (fun _ _ => False) partial_fold (fun _ => False) l before' := by
    cases before' with
    | halted => trivial
    | running =>
        obtain ⟨b,g,z,s,_⟩ := Moment.first_books (n := l) bodies rfl start
        exact ⟨b,g,z,by simp [s,Arrived]⟩
  obtain ⟨b,g,z,bounds⟩ := follow seed
  exact ⟨b,g,z,fun j l => (bounds j l).1⟩

theorem limited_from {main : Invocation} {source : Machine.State → Prop}
    (bodies : Bodies M p)
    (init : ∀ s, source s → Launched (support interpret D m contracts) main s)
    (select : AlwaysWithin M limit i)
    : CallIsWithin p limit main i source := by
  intro first start ts us w u me k cs prefixSteps found awake steps inside
  let goal := fun (j : Nat) (t : Thread) => j = me ∧ ∃ v, t = at_node (root (k v)) cs
  have avoids {s} (h : IsInside me k cs s) : Avoids goal s := by
    rintro j t f ⟨rfl,v,rfl⟩
    exact h v f
  have all {s v} (r : Steps p s v) (h : Throughout (IsInside me k cs) r)
      : Throughout (Avoids goal) r ∧ Avoids goal v := by
    induction r with
    | no_steps => exact ⟨avoids h,avoids h⟩
    | first_step _ _ ih =>
        obtain ⟨g,e⟩ := ih h.2
        exact ⟨⟨avoids h.1,g⟩,e⟩
  obtain ⟨out,last⟩ := all steps inside
  obtain ⟨n,follow⟩ := limited_steps bodies steps out (· = me) limit 0
  obtain ⟨b,g,hz,normal⟩ := unobserved bodies (init _ start) prefixSteps n
  have lt := (List.getElem?_eq_some_iff.mp found).choose
  obtain ⟨_,_,act,live⟩ := expose_now g found awake (normal me lt _)
  let sc : Scope := ⟨some (k,cs),some limit⟩
  have use (f) (inc : Includes limit f) (l : Within (M).program_fold f) : Allowed M me sc f := by
    refine ⟨l,fun s => False.elim (by have := s.1; contradiction),?_⟩
    intro l e
    cases e
    exact includes inc
  obtain ⟨a,P,action,res⟩ := observe (scope' := sc) bodies bulletin.toObjectiveState
    select rfl use act live
  refine respects (follow ?_) last
  let stamp : Stamp := ⟨a,none,sc⟩
  refine ⟨_,at_same (s := stamp) found (unblocked awake) action.paced res,hz,?_⟩
  intro j l
  by_cases e : j = me
  · subst j
    simp only [Books.put,ite_eq_left,stamp,sc]
    refine ⟨?_,fun _ => trivial⟩
    rintro t ⟨_,_,v,eq,rfl⟩
    cases eq
    exact ⟨rfl,v,rfl⟩
  simp only [Books.put,ite_eq_right e]
  exact ⟨fun t a => False.elim (normal j l t a),fun a => False.elim (e a)⟩

theorem limited_call_is_within {main : Invocation} (bodies : Bodies M p)
    (init : Started (support interpret D m contracts) p main)
    (select : AlwaysWithin M limit i)
    : CallIsWithin p limit main i :=
  limited_from bodies (fun _ => init.launch) select

end Rattle.Sep.Adequate
