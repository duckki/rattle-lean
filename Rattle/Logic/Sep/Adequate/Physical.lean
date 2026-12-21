-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Adequate/Endless.antt
-- Reference: rattle/logic/sep/src/Adequate/Mirror.antt
-- Physical steps of a never-halting execution.
module

public import Rattle.Logic.Sep.Adequate.Births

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

variable {x : Value} {scope : Scope} {G : Assertion R}

theorem close_at (o : ObjectiveState L) {k : Nat}
    (h : AtSeat L w n me (finishes_in L ⟨me,f⟩ x (k + 1)) G)
    (which : Option (Cleanup me w))
    : Valid
        (at_view (stops_or_cleans L ⟨me,f⟩ x (finishes_in L ⟨me,f⟩ x k) w n which)
            (w.history.views me)
          ∗ (L.world ∗ L.outer)
          ∗ L.mint
          ∗ G) := by
  rw [finishes_in] at h
  have y := (((shift_live o h).specialize w).specialize n).specialize which
  unfold everything at y
  rw [sep_comm (L.world ∗ L.outer),sep_assoc] at y
  conv at y => rhs; rhs; lhs; rw [← (o.state w n).at_eq (w.history.views me)]
  exact y.applyAt

theorem cleaning (o : ObjectiveState L) (whole : scope.exit = none) {k : Nat}
    (lim : Allowed L me scope f) (h : AtSeat L w n me (finishes_in L ⟨me,f⟩ x (k + 1)) G)
    (z : Cleanup me w)
    : Sitting L p me scope w n G
        (at_node (.op (.inl (on_memory z.operation)) fun _ => Trees.pure x) [])
        (tick :: closePlan k) := by
  have ok := close_at o h (some z)
  rw [stops_or_cleans] at ok
  have y := ok.updateAt (entails_refl _)
  rw [at_sep,(o.state w n).at_eq] at y
  let c : Claim := ⟨me,f⟩
  let K := fun _ : MemoryAnswer z.operation => finishes_in L c x k
  have live : Live L w n (w.history.views me)
      (shift L (given (Allows f (on_memory z.operation))
        (unless_spawn L c (.inl (on_memory z.operation)) K))) G := by
    unfold Live everything
    exact Valid.permute (by ac_rfl) y
  obtain ⟨may,g⟩ := (shift_live o live).factAt
  refine ⟨
    unless_spawn L c (.inl (on_memory z.operation)) K ∗ emp,?_,
    by rw [sep_emp]; exact g
  ⟩
  apply Paced.action (op := .inl (on_memory z.operation)) (K := K) (J := emp) lim
    (.request rfl may)
  intro _
  rw [sep_emp]
  exact .closing whole lim

def Skipped {s : Machine.State} : StepBy p ts w me t s → List Message
  | .performs r _ _ choice _ _ _ => passed_over w r choice
  | _ => []

set_option maxHeartbeats 1600000 in
theorem physical (bodies : Bodies M p) (found : ts[me]? = some t)
    (awake : is_blocked w me = false) {result : Machine.State}
    (step : StepBy p ts w me t result) (ends : result = .running us u)
    (fresh : Fresh b.horizon (Skipped step))
    (good : Good M p ts w (before (setback M step) n) b) {P : Pred C}
    (g : Exposed M p me (b.desk me).scope t (b.desk me).plan P)
    (h : AtSeat M w (before (setback M step) n) me P (aside M p ts w b me))
    : Advanced M p ts w (before (setback M step) n) b me us u n := by
  have lt := (List.getElem?_eq_some_iff.mp found).choose
  have fixed : Preserves w w me := ⟨.refl _,fun _ _ => id⟩
  let S := support interpret D m contracts
  cases step with
  | moves m =>
      cases ends
      obtain ⟨a,k,x⟩ := move_local (news := b.news) bodies m g h
      exact changed lt fixed ⟨_,found,awake,k⟩ awake x
  | performs r k cs choice a u ok =>
      cases ends
      rw [bodies.target] at ok
      exact physical_request found awake ok fresh g h
  | cleans_up value id op chosen =>
      cases ends
      generalize eq : (b.desk me).plan = a at g
      cases g with
      | @closing f _ k whole lim =>
          have e : w.memory[id]?.bind (Memory.cleanup me id) = some op := by
            cases eq : w.memory[id]? <;> rw [eq] at chosen <;> exact chosen
          exact changed lt fixed ⟨_,found,awake,by rw [eq]; exact pop_tick⟩ awake
            (cleaning S.toObjectiveState whole lim h ⟨id,op,e⟩)
  | spawns i k cs =>
      cases ends
      generalize eq : (b.desk me).plan = a at g
      cases g with
      | action lim act next =>
          cases act with
          | usual money =>
              exact birth bodies good lt awake lim (next true)
                ⟨_,found,awake,by rw [eq]; exact pop money.done⟩ h
  | @spawn_fails size i k cs =>
      cases ends
      generalize eq : (b.desk me).plan = a at g
      cases g with
      | @action f _ _ K _ _ _ J _ _ act next =>
          cases act with
          | usual money =>
              have y : AtSeat M w n me (K false ∗ J) (aside M p ts w b me) :=
                h.mapAt (frame (fun _ _ p => p none) (entails_refl _))
              exact changed lt ⟨.refl _,fun _ _ => id⟩
                ⟨_,found,awake,by rw [eq]; exact pop money.done⟩ awake
                ⟨_,next false,change_world (S.refusal w n size) y⟩
  | calls_platform name args k cs junk call v ok =>
      dsimp only [setback,before] at h ⊢
      rw [bodies.target,bodies.platform] at ok
      cases e : call.row.exits <;> rw [e] at ends <;> cases ends
      generalize eq : (b.desk me).plan = a at g
      cases g with
      | @action f _ _ K _ _ rest J _ lim act next =>
          cases act with
          | usual money may =>
              have report
                  : is_report name = true → (M).program_fold.may_abort = true := by
                intro z
                change Allows f (counts_as (.system_call name args)) at may
                simp [counts_as,z] at may
                exact lim.1 (.abort .user_abort) may
              let H := aside M p ts w b me
              have ask : AtSeat M w n me (asks M ⟨me,f⟩ name args K)
                  (at_view J (w.history.views me) ∗ H) :=
                (separate h).mapAt (fun _ _ a => a report)
              have grow := platform_growth ok
              let r : CallStart M me name args w := ⟨junk,call,u,ok,grow me⟩
              have z := (view_update ask).fact.2.map (fun _ _ h => h r)
              have a := z.update (entails_refl _)
              have y : AtSeat M u n me (after_request M ⟨me,f⟩ u K call ∗ J) H := by
                apply grow_frame (grow me)
                dsimp only [r] at a
                exact Valid.permute (by ac_rfl) a
              simp only [after_request,e] at y
              have same (i) : is_blocked u i = is_blocked w i := by
                simp only [is_blocked,platform_sleep ok]
              refine changed lt ⟨grow,fun i _ h => (same i).symm.trans h⟩
                ⟨_,found,awake,?_⟩ ((same me).trans awake)
                ⟨_,.action (op := .inl (.on_world (.await_reply call))) (K := K) (J := J)
                  lim (.request rfl trivial) next,y⟩
              rw [eq]
              exact Move.pick (b := [tick]) money.reply
  | _ => contradiction

end Rattle.Sep.Adequate
