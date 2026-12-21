-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The fair-run conclusions of sep/src/Proofs/Adequacy.antt.
module

public import Rattle.Logic.Sep.Adequate.Scheduler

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

namespace Moment
variable {r : Journey (Stored.setting interpret D m contracts).logic p} {x y : Moment r}
  {T : Region r}

abbrev Returned (r : Journey A p) (k : Nat) :=
  MainHasReturned (.running (r.pool k) (r.world k))

def everyone (x : Moment r) : Region r where
  has _ := True
  some := ⟨x,trivial⟩
  closed _ _ := trivial

theorem main_returns (bodies : Bodies M p) (total : IsTotal (M).program_fold)
    (born : x.born 0)
    : ∃ k, x.time ≤ k ∧ r.lingers = true ∧ Returned r k := by
  apply Classical.byContradiction
  intro no
  let U := (everyone x).narrow (fun y => y.born 0 ∧ x.time ≤ y.time)
    ⟨x,trivial,born,Nat.le_refl _⟩ (fun e _ h => ⟨later e h.1,Nat.le_trans h.2 e.1⟩)
  apply cannot_stay bodies (T := U) (me := 0)
  intro y hy
  refine ⟨hy.2.1,by simp,fun _ => .inl ⟨(y.clear 0).1,.inl ⟨rfl,total⟩⟩,?_⟩
  intro _ _ t found awake ended
  refine ⟨rfl,?_⟩
  cases e : r.lingers with
  | false => rfl
  | true => exact False.elim (no ⟨y.time,hy.2.2,e,t,found,ended,awake⟩)

theorem none_left (bodies : Bodies M p) (join : m.joins_all = true) (start : x.time = 0)
    {k} (done : Returned r k) (pos : 0 < me) {since : Nat}
    (never : ∀ j, since ≤ j → Unfinished (.running (r.pool j) (r.world j)) me)
    : False := by
  obtain ⟨t,found,ended,awake⟩ := done
  obtain ⟨z,hz,e,_⟩ := until_time (T := everyone x) bodies (x := x) trivial (k := k) (by omega)
  rw [← e] at found awake
  obtain ⟨y,_,same,_,P,act,h⟩ := ready hz found awake
  rw [← same] at found awake
  rw [has_returned.eq_def] at ended
  split at ended <;> try contradiction
  obtain ⟨_,acc,end'⟩ := ending_account (x := y) found awake act h
  obtain ⟨a,_,heard⟩ := joined rfl acc end'
  let U := (newsline r bodies).knowing (T := everyone x) (x := a)
    (m := .are_joined) trivial heard
  obtain ⟨b,hb,late,_⟩ := until_time (T := U) bodies
    (x := a) ⟨trivial,heard⟩ (Nat.le_add_right _ since)
  obtain ⟨_,f,_⟩ := never b.time (by omega)
  obtain ⟨c,step,known⟩ := leaves (x := b) join pos (List.getElem?_eq_some_iff.mp f).choose hb.2
  have lc : since ≤ c.time := Nat.le_trans (by omega : since ≤ b.time) step.1
  let V := (everyone x).narrow (fun z => since ≤ z.time ∧ .is_leaving me ∈ z.news)
    ⟨c,trivial,lc,known⟩ (fun e _ g => ⟨Nat.le_trans g.1 e.1,e.2.grows g.2⟩)
  apply cannot_stay (T := V) bodies (me := me)
  intro d hd
  obtain ⟨t,f,unfinished⟩ := never d.time hd.2.1
  refine ⟨(List.getElem?_eq_some_iff.mp f).choose,by simp,fun _ => .inr hd.2.2,?_⟩
  intro _ _ u g _ yes
  rw [f] at g
  cases g
  rw [unfinished] at yes
  contradiction

end Moment

variable {run : Run p}

private theorem view_step {a b : Machine.State} (s : Step p a b)
    (h : a = .running ts w) (e : b = .running us u) (n : Nat)
    : ∃ t : Step p (.running ts w) (.running us u),
        needed L s n = needed L t n
        ∧ missed_writes s = missed_writes t
        ∧ mover s = mover t := by
  subst a b
  exact ⟨s,rfl,rfl,rfl⟩

theorem journey (bodies : Bodies M p)
    (start : Launched (support interpret D m contracts) i (run.state 0))
    (endless : NeverHalts run) (linger : Bool)
    (fair : IsFair (if linger then excused M else may_hang M) run)
    (quiet : GoesQuiet M run)
    : ∃ r : Journey M p,
        (∀ k, run.state k = .running (r.pool k) (r.world k))
        ∧ (∀ k, r.turn k = mover (run.step k))
        ∧ r.lingers = linger
        ∧ ∃ x : Moment r, x.time = 0 ∧ x.born 0 := by
  obtain ⟨left,q⟩ := quiet
  obtain ⟨pool,h⟩ := Classical.axiomOfChoice endless
  obtain ⟨world,e⟩ := Classical.axiomOfChoice h
  have safe := along_from bodies start.safe q
  let r : Journey M p := {
    pool := pool
    world := world
    left := left
    skipped := fun k => missed_writes (run.step k)
    turn := fun k => mover (run.step k)
    step := by
      intro k
      rw [q k]
      exact view_step _ (e k) (e (k+1)) _
    lingers := linger
    fair := by
      intro me k
      obtain ⟨j,late,turn⟩ := fair.to_threads me k
      refine ⟨j,late,?_⟩
      rw [← e]
      exact turn
    settles := eventually_fresh safe fair
  }
  rw [e] at start
  exact ⟨r,e,(fun _ => rfl),rfl,Moment.initial bodies rfl start⟩

/-- Whole-program safety and progress for the concrete ledger. The
loader supplies the main call contract. No fairness certificate is
required of any function body beyond its ordinary triple. -/
theorem keeps_from {source : Machine.State → Prop} (bodies : Bodies M p)
    (init : ∀ s, source s → Launched (support interpret D m contracts) i s)
    : Keeps (support interpret D m contracts) p i source where
  toGuarantees := guarantees_from bodies (fun s h _ => (init s h).safe)
  ends_fairly := by
    rintro total run start ⟨fair,quiet⟩ endless
    obtain ⟨r,_,_,l,x,_,born⟩ := journey bodies (init _ start) endless false fair quiet
    obtain ⟨_,_,g,_⟩ := Moment.main_returns bodies (total_iff.mpr total) born
    rw [l] at g
    contradiction
  others_return := by
    rintro join run start endless fair quiet k returned me pos ⟨since,h⟩
    obtain ⟨r,e,_,_,x,z,_⟩ := journey bodies (init _ start) endless true fair quiet
    rw [e] at returned
    exact Moment.none_left bodies join z (k := k) returned pos (since := since)
      (fun j l => by rw [← e]; exact h j l)
  threads_return := by
    rintro total join run start endless fair quiet me ⟨since,h⟩
    obtain ⟨r,e,_,_,x,z,born⟩ := journey bodies (init _ start) endless true fair quiet
    by_cases eq : me = 0
    · subst me
      obtain ⟨y,_,late,_⟩ := Moment.until_time (T := Moment.everyone x) bodies (x := x)
        trivial (k := since) (by omega)
      have atY := h y.time (by omega)
      rw [e] at atY
      obtain ⟨_,found,_⟩ := atY
      have active : y.born 0 := (List.getElem?_eq_some_iff.mp found).choose
      obtain ⟨k,le,_,t,f,yes,_⟩ := Moment.main_returns bodies (total_iff.mpr total) active
      have atK := h k (by omega)
      rw [e] at atK
      obtain ⟨_,g,no⟩ := atK
      rw [f] at g
      cases g
      rw [yes] at no
      contradiction
    obtain ⟨k,_,_,done⟩ := Moment.main_returns bodies (total_iff.mpr total) born
    exact Moment.none_left bodies join z done (Nat.pos_of_ne_zero eq) (since := since)
      (fun j l => by rw [← e]; exact h j l)

theorem stored_keeps (bodies : Bodies M p)
    (init : Started (support interpret D m contracts) p i)
    : Keeps (support interpret D m contracts) p i :=
  keeps_from bodies (fun _ => init.launch)

end Rattle.Sep.Adequate
