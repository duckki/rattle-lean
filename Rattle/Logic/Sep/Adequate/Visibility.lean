-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Adequate/Endless.antt
-- Reference: rattle/logic/sep/src/Adequate/Watching.antt
-- A fair run eventually admits every finite visibility frontier.
module

public import Rattle.Logic.Sep.Adequate.Calls
public import Rattle.Logic.Sep.Adequate.Fair

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Trees
  Rattle.Triples

variable {R : Resources.{0}} {L : Logic R} {p : Program} {me : Nat} {f : Fold}

open Rattle.Triples.State Rattle.Ownership
variable {C : Type} {m : RunClaims} {w : World} {n : Nat} {v : View} {F : Pred C}
  {interpret : C → Pred C} {D : Declarations} {contracts : Contracts C}
local notation "M" => Typing.Setting.logic (Stored.setting interpret D m contracts)

def Fresh (i : Nat) (writes : List Message) := ∀ z ∈ writes, i ≤ z.access

theorem fresh_all {i : Nat} {writes : List Message}
    (h : Language.all (fun write => Nat.ble i write.access) writes = true)
    : Fresh i writes := by
  induction writes with
  | nil => simp [Fresh]
  | cons a xs ih =>
      simp only [Language.all,Bool.and_eq_true,Nat.ble_eq] at h
      intro z mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact h.1
      · exact ih h.2 _ m

theorem oldest {i : Nat} {r : Request} {c : RequestChoice r}
    (h : Coherent (contents_of w.memory) w.history)
    (limit : w.history.accesses.length ≤ i) (fresh : Fresh i (passed_over w r c))
    : passed_over w r c = [] := by
  have small (ptr : Pointer) (size age : Nat) (g : Fresh i (latest_writes w ptr size age))
      : latest_writes w ptr size age = [] := by
    simp only [latest_writes] at g ⊢
    cases e : access_at ptr size false true with
    | some a =>
        simp only [e] at g
        change List.take age (w.history.messages a.location) = []
        have ok := h.latest a.location
        cases m : w.history.messages a.location with
        | nil => simp
        | cons x xs =>
            rw [m] at ok g
            obtain ⟨_,y,found,_⟩ := ok
            have lt := (List.getElem?_eq_some_iff.mp found).choose
            cases age with
            | zero => rfl
            | succ => have l := g x (by simp); omega
    | none => rfl
  cases r <;> first | rfl | exact small _ _ _ fresh

theorem missed_bound {s t : Machine.State} (step : Step p s t)
    (safe : Safe (support interpret D m contracts) n s)
    {i : Nat} (limit : access_count s ≤ i) (fresh : Fresh i (missed_writes step))
    : missed_writes step = [] := by
  cases step with
  | schedules _ _ _ _ _ _ move =>
      cases move with
      | performs =>
          obtain ⟨_,_,_,_,_,_,_,_,⟨_,_,_,_,⟨_,_,_,⟨_,_,_,⟨coh,_⟩,_⟩,_⟩⟩,_⟩ := safe
          exact oldest coh limit fresh
      | _ => rfl
  | _ => rfl

private theorem maximum (f : Nat → Nat) (i : Nat) (h : ∀ k, f k ≤ i)
    : ∃ k, ∀ j, f j ≤ f k := by
  induction i with
  | zero => exact ⟨0,fun j => Nat.le_trans (h j) (Nat.zero_le _)⟩
  | succ i ih =>
      by_cases e : ∃ k, f k = i+1
      · obtain ⟨k,hk⟩ := e
        exact ⟨k,fun j => hk.symm ▸ h j⟩
      apply ih
      intro k
      have g := h k
      have : f k ≠ i+1 := fun x => e ⟨k,x⟩
      omega

theorem eventually_fresh {run : Run p} {hang : MayHang} {left : Nat → Nat}
    (safe : ∀ k, Safe (support interpret D m contracts) (left k) (run.state k))
    (fair : IsFair hang run) (i : Nat)
    : ∃ k, ∀ j, k ≤ j → Fresh i (missed_writes (run.step j)) := by
  by_cases g : ∃ k, i ≤ access_count (run.state k)
  · obtain ⟨k,hk⟩ := g
    obtain ⟨l,hl⟩ := fair.to_writes k
    exact ⟨l,fun j h z mem => Nat.le_trans hk (fresh_all (hl j h) z mem)⟩
  obtain ⟨k,hk⟩ := maximum (fun k => access_count (run.state k)) i
    (fun j => Nat.le_of_not_ge fun h => g ⟨j,h⟩)
  obtain ⟨l,hl⟩ := fair.to_writes k
  refine ⟨l,?_⟩
  intro j hj
  rw [missed_bound _ (safe j) (hk j) (fresh_all (hl j hj))]
  simp [Fresh]

-- Unspent horizons are held at false. Exposing visibility n+1
-- consumes name n only once all future steps are fresh enough.
def Frontier (L : Logic R) (i : Nat) (F : Assertion R) :=
  ∀ k, i ≤ k → ∀ v G, ¬ Valid (at_view (L.horizon k) v ∗ F ∗ G)

theorem Frontier.more {i : Nat} {F P : Assertion R} (cold : Frontier L i F)
    : Frontier L i (P ∗ F) :=
  fun k h v G x => cold k h v (P ∗ G) (Valid.permute (by ac_rfl) x)

theorem future_request {F Q : Assertion R} {i : Nat} (cold : Frontier L i F)
    {r : Request} {K : RequestAnswer r → Assertion R} {f : Fold}
    {a : RequestAnswer r} {u : World} {choice : RequestChoice r}
    (reply : perform L.target me r choice w = .done (a,u))
    (fresh : Fresh i (passed_over w r choice))
    (h
      : Live L w (before (is_setback L r choice) n) (w.history.views me)
          (performs L ⟨me,f⟩ r K ∗ Q) F)
    : AtSeat L u n me (afterwards L ⟨me,f⟩ r (K a) ∗ Q) F := by
  have g := request_growth reply me
  have e : Entails (performs L ⟨me,f⟩ r K)
      (acts L ⟨me,f⟩ r fun a => afterwards L ⟨me,f⟩ r (K a)) := by
    cases r <;> first | exact entails_refl _ | exact fun _ _ g => g none
  obtain ⟨j,live⟩ := ((separate h).mapAt e).extractAt
  rw [at_sep,sep_assoc] at live
  have le : j ≤ i := by
    cases j with
    | zero => exact Nat.zero_le _
    | succ j =>
        obtain ⟨k,hk⟩ := live.extractAt
        obtain ⟨low,bad⟩ := hk.factAt
        apply Nat.lt_of_le_of_lt low
        apply Nat.lt_of_not_ge
        intro l
        let H := at_view (from_view L me fun w n => fresh_replies L (j+1) me r w n
          (fun a => afterwards L ⟨me,f⟩ r (K a))) (w.history.views me)
        exact cold k l (w.history.views me)
          (H
            ∗ everything L w (before (is_setback L r choice) n)
            ∗ L.mint
            ∗ at_view Q (w.history.views me))
          (by unfold H; exact Valid.permute (by ac_rfl) bad)
  have res := view_update live.drop
  obtain ⟨_,all⟩ := res.fact
  let z : Reply L me r w := ⟨choice,a,u,reply,g⟩
  have enough : is_setback L r choice = true → 0 < before (is_setback L r choice) n := by
    intro b; simp [before,b]
  have upd := all.map (fun _ _ x => x z (fun y m => Nat.le_trans le (fresh y m)) enough)
  have ok := upd.update (entails_refl _)
  have count : (if is_setback L r choice then before (is_setback L r choice) n - 1
      else before (is_setback L r choice) n) = n := by
    cases is_setback L r choice <;> simp [before]
  dsimp only [z] at ok
  rw [count] at ok
  exact grow_frame g (Valid.permute (by ac_rfl) ok)

end Rattle.Sep.Adequate
