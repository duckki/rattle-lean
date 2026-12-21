-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Adequate/Fair.antt
-- Reference: rattle/logic/sep/src/Adequate/Excuses.antt
-- Fair scheduling and the induction on the level and place of debts.
module

public import Rattle.Logic.Sep.Adequate.Retirement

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

variable {mine : Option Obligation}

theorem cannot_hang {P : Pred C} (d : Demand x me mine)
    (found : (r.pool x.time)[me]? = some t)
    (awake : is_asleep (r.world x.time) me = false)
    (g : Exposed M p me (x.scope me) t (x.cost me) P)
    (h
      : AtSeat M (r.world x.time) (r.left x.time) me P
          (aside M p (r.pool x.time) (r.world x.time) x.books me))
    : may_hang M t = false := by
  have acc := atDesk (x := x) found ⟨g.paced,fun e =>
    False.elim (Bool.noConfusion ((unblocked awake).symm.trans e))⟩ h
  cases e : may_hang M t with
  | false => rfl
  | true =>
      rw [may_hang.eq_def] at e
      split at e <;> try contradiction
      rename_i call k cs
      generalize eq : x.cost me = a at g
      cases g with
      | @action f job _ K Q _ rest J _ lim act next =>
          have before
              : Entails Q (given (may_deadlock f = true) ((M).obligations me [])) := by
            cases act <;> exact fun _ _ h => h (some ⟨e⟩)
          have dead := ((separate h).mapAt before).factAt.1
          refine False.elim (d.cannot_reset acc ?_ ?_)
          · intro s
            rw [total_iff.mp (lim.2 s)] at dead
            contradiction
          · apply discard.then'
            intro _ _ u
            exact (before _ _ (discard _ _ u)).choose_spec

theorem runnable (inside : T.has x) (demand : ∀ y, T.has y → Demand y me mine)
    (found : (r.pool x.time)[me]? = some t) (off : is_blocked (r.world x.time) me = false)
    : is_runnable (if r.lingers then excused M else may_hang M)
        (.running (r.pool x.time) (r.world x.time)) me
      = true := by
  rw [is_runnable,found]
  cases awake : is_asleep (r.world x.time) me with
  | true => simp [off]
  | false =>
      obtain ⟨y,hy,same,_,P,g,h⟩ := ready inside found awake
      have d := demand _ hy
      rw [← same] at found awake
      have no := cannot_hang d found awake g h
      cases e : has_returned t with
      | false => cases r.lingers <;> simp [excused,has_ended,no,e]
      | true =>
          rw [has_returned.eq_def] at e
          split at e <;> try contradiction
          obtain ⟨_,acc,done⟩ := ending_account (x := y) found awake g h
          cases mine with
          | some o =>
              obtain ⟨owner,unpaid⟩ := d.unpaid o rfl
              exact False.elim (unpaid (retired owner acc done))
          | none =>
              have whole : (y.scope me).exit = none := by
                generalize y.cost me = a at g
                cases g; assumption
              obtain ⟨main,noLinger⟩ := d.ongoing rfl whole _ found awake rfl
              simp [noLinger,has_ended,main,eqb,no]

theorem pressed (bodies : Bodies M p) (demand : ∀ x, T.has x → Demand x me mine)
    (reaches : ∀ z, Lower mine z → (newsline r bodies).Reaches z)
    : Nonempty ((newsline r bodies).Driven T mine) := by
  refine ⟨fun x => x.cost me,?_,?_⟩
  · intro x y e hx
    have d := demand _ hx
    rcases e.2.plans me d.born with same|moved
    · exact .inl (congrArg Stamp.plan same)
    · exact .inr (taking (y := y) d moved)
  intro U sub
  apply Classical.byContradiction
  intro no
  have idle {x y : Moment r} (h : U.has x) (e : evolves x y) :
      ¬ Took M p (r.pool x.time) (r.world x.time) (r.left x.time) x.books me (y.cost me) :=
    fun g => no ⟨x,y,h,e,taking (y := y) (demand x (sub h)) g⟩
  obtain ⟨x,hx⟩ := U.some
  let V := U.narrow (fun y => y.pin me = x.pin me) ⟨x,hx,rfl⟩ (by
    intro y z e hy eq
    have a := (e.2.plans me (demand y (sub hy)).born).resolve_right (idle hy e)
    exact (congrArg Stamp.pin a).trans eq)
  obtain ⟨W,inner,settled⟩ := (newsline r bodies).runs_out reaches (waitFor (x.pin me)) V
  have inU : Inner U W := fun _ h => (inner h).1
  have awake {y} (hy : W.has y) : is_blocked (r.world y.time) me = false := by
    cases e : is_blocked (r.world y.time) me with
    | false => rfl
    | true =>
        obtain ⟨z,g,f⟩ := blocked (demand y (sub (inU hy))) e
        rw [show y.pin me = x.pin me from (inner hy).2] at f
        exact False.elim (settled hy (W.closed g hy) f)
  obtain ⟨y,hy⟩ := W.some
  obtain ⟨j,l,turn⟩ := r.fair me y.time
  obtain ⟨z,hz,late,_⟩ := until_time bodies hy l
  have d := demand z (sub (inU hz))
  have found : (r.pool z.time)[me]? = some ((r.pool z.time)[me]'d.born) :=
    List.getElem?_eq_some_iff.mpr ⟨d.born,rfl⟩
  have on := runnable (sub (inU hz)) demand found (awake hz)
  rw [← late] at turn
  obtain ⟨t,g⟩ := turn on
  obtain ⟨a,b,ha,_,e,_,_,takes⟩ := advance_in bodies hz
  exact idle (inU ha) e (takes me t g)

theorem debts_kept (bodies : Bodies M p) (o : Obligation)
    : (newsline r bodies).Reaches (.is_kept o) := by
  apply Bulletin.always_kept
  intro z T no lower
  apply pressed bodies (me := owner_of z.name) _ lower
  intro x hx
  apply demanded
  rintro ⟨y,e,h⟩
  exact no y (T.closed e hx) h

theorem cannot_stay (bodies : Bodies M p) (demand : ∀ x, T.has x → Demand x me none)
    : False := by
  have reach (z) (l : Lower none z) : (newsline r bodies).Reaches z := by
    cases z with
    | is_visible n => exact (newsline r bodies).visible n
    | is_kept o => exact debts_kept bodies o
    | _ => contradiction
  obtain ⟨d⟩ := pressed bodies demand reach
  exact (newsline r bodies).cannot_go_on reach d

end Moment
end Rattle.Sep.Adequate
