-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Adequate/Books.antt
-- Reference: rattle/logic/sep/src/Adequate/Endless.antt
-- Advancing the visibility frontier and recording milestones.
module

public import Rattle.Logic.Sep.Adequate.Advance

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

def Possible (x : Moment r) (z : Milestone) :=
  ∃ y : Moment r, evolves x y ∧ z ∈ y.news

def baggage (A : Logic (space C)) (p : Program) (ts : List Thread) (w : World)
    (b : Books) :=
  rooms A p ts w b ∗ A.mint ∗ funds C A ts.length b

theorem pack (h : Good A p ts w n b) : Valid (everything A w n ∗ baggage A p ts w b) := by
  unfold Good at h; unfold baggage
  exact Valid.permute (by ac_rfl) h

theorem announce {z : Milestone}
    (h
      : Valid
          (reached M z
            ∗ everything M (r.world x.time) (r.left x.time)
            ∗ baggage M p (r.pool x.time) (r.world x.time) x.books))
    : x.Possible z := by
  let b := x.books
  let c := { b with news := z :: b.news }
  have good : Good M p (r.pool x.time) (r.world x.time) (r.left x.time) c := by
    change Valid (rooms M p (r.pool x.time) (r.world x.time) b ∗ everything M (r.world x.time)
        (r.left x.time) ∗ (M).mint ∗ enrolled_pool M (r.pool x.time).length ∗
        unborn C (r.pool x.time).length ∗ (reached M z ∗ heard M b.news) ∗
        supply C .horizons false b.horizon)
    unfold baggage funds at h
    unfold b
    exact Valid.permute (by ac_rfl) h
  obtain ⟨y,e,eq⟩ := broaden (x := x) good rfl rfl (fun h => List.mem_cons_of_mem _ h)
  exact ⟨y,e,by rw [news,eq]; exact List.mem_cons_self⟩

theorem supplies (h : Good M p ts w n b) {k : Nat} (l : b.horizon ≤ k) {j : Nat}
    (le : j ≤ k + 1)
    : Good M p ts w n { b with news := .is_visible j :: b.news, horizon := k + 1 } := by
  let H := rooms M p ts w b ∗ everything M w n ∗ (M).mint ∗ enrolled_pool M ts.length ∗
    unborn C ts.length ∗ heard M b.news
  have init : Valid (supply C .horizons false b.horizon ∗ H) := by
    unfold H
    unfold Good funds at h
    exact Valid.permute (by ac_rfl) h
  have cut : Entails (supply C .horizons false b.horizon)
      (var C .horizons k .whole false ∗ supply C .horizons false (k+1)) := by
    have weak : Entails (supply C .horizons false b.horizon) (supply C .horizons false k) := by
      intro v r h i a u
      by_cases g : k ≤ i
      · have z := h i a u
        simpa [g,Nat.le_trans l g] using z
      · simp only [ite_eq_right g,Ghost.fragment]
        exact ⟨_,.right _⟩
    apply weak.then'
    apply Ghost.split
    intro i _ _
    by_cases e : i = k
    · subst i; simp [show ¬ k+1 ≤ k by omega]; exact .to_first _
    · by_cases a : k ≤ i
      · simp [a,e,show k+1 ≤ i by omega]; exact .to_second _
      · simp [a,e,show ¬ k+1 ≤ i by omega]; exact .to_second _
  have set : Entails (var C .horizons k .whole false) (upd (var C .horizons k .whole true)) := by
    apply Ghost.change
    intro i _ _
    by_cases e : i = k
    · simp [e]; exact .becomes _ _
    · simp [e]; exact .stays _
  have tell : Entails (var C .horizons k .whole true) (reached M (.is_visible j)) := by
    cases j with
    | zero => exact fun _ _ _ => trivial
    | succ j => exact fun _ _ g => ⟨k,by omega,.whole,g⟩
  have u := (init.map cut).update (upd_frame set)
  have y := u.map (frame tell (entails_refl _))
  unfold H at y
  change Valid (rooms M p ts w b ∗ everything M w n ∗ (M).mint ∗ enrolled_pool M ts.length ∗
    unborn C ts.length ∗ (reached M (.is_visible j) ∗ heard M b.news) ∗ supply C .horizons false (k+1))
  exact Valid.permute (by ac_rfl) y

def newsline (r : Journey (Stored.setting interpret D m contracts).logic p)
    (bodies : Bodies M p)
    : Bulletin (evolves (r := r)) where
  news x := x.news
  grows e := e.2.grows
  unique := by
    intro x i m n h g
    have z : Valid (heard M x.news ∗ rooms M p (r.pool x.time) (r.world x.time) x.books ∗
        everything M (r.world x.time) (r.left x.time) ∗ (M).mint ∗
        enrolled_pool M (r.pool x.time).length ∗ unborn C (r.pool x.time).length ∗
        supply C .horizons false x.books.horizon) := by
      have t := x.good
      unfold Good funds at t
      unfold news
      exact Valid.permute (by ac_rfl) t
    exact Ledger.spent_once z h g
  visible := by
    intro j T
    obtain ⟨x,hx⟩ := T.some
    let k := max j x.books.horizon
    obtain ⟨start,settled⟩ := r.settles (k+1)
    obtain ⟨y,hy,late,eq⟩ := until_time bodies hx (Nat.le_add_right _ start)
    have g := supplies y.good (k := k) (j := j) (by rw [eq];unfold k;omega) (by unfold k;omega)
    let z : Moment r := ⟨y.time,_,g,(fun i h => settled i (by omega)),y.clear⟩
    have e : evolves y z := ⟨Nat.le_refl _,(fun _ => .inl rfl),Nat.le_refl _,fun h => List.mem_cons_of_mem _ h,
      fun _ _ => .inl rfl⟩
    exact ⟨z,T.closed e hy,List.mem_cons_self⟩

-- The same frame can be inspected at a seat or in the entire pool.
structure Accounted (x : Moment r) (F : Pred C) : Prop where
  valid : Valid (everything M (r.world x.time) (r.left x.time) ∗ F)
  hears : Entails F (heard M x.news)
  emit
    : ∀ z,
        Valid (reached M z ∗ everything M (r.world x.time) (r.left x.time) ∗ F)
        → x.Possible z

theorem packed (x : Moment r)
    : Accounted x (baggage M p (r.pool x.time) (r.world x.time) x.books) :=
  ⟨
    pack x.good,
    Ledger.right.then'
      (Ledger.right.then' (Ledger.right.then' (Ledger.right.then' discard))),
    fun _ => announce
  ⟩

def frameAt (A : Logic (space C)) (p : Program) (ts : List Thread) (w : World)
    (b : Books) (me : Nat) (P : Pred C) :=
  at_view P (w.history.views me) ∗ A.mint ∗ aside A p ts w b me

theorem atDesk {P : Pred C} (found : (r.pool x.time)[me]? = some t)
    (seat : Seats M p me (r.world x.time) (x.books.desk me) t P)
    (live
      : AtSeat M (r.world x.time) (r.left x.time) me P
          (aside M p (r.pool x.time) (r.world x.time) x.books me))
    : Accounted x (frameAt M p (r.pool x.time) (r.world x.time) x.books me P) := by
  have e : Entails (frameAt M p (r.pool x.time) (r.world x.time) x.books me P)
      (baggage M p (r.pool x.time) (r.world x.time) x.books) := by
    let ts := r.pool x.time
    let w := r.world x.time
    have g : Entails (at_view P (w.history.views me)) (chair M p ts w x.books me) :=
      fun _ _ h => ⟨t,P,⟨found,seat⟩,h⟩
    apply (frame g (entails_refl _)).then'
    unfold baggage rooms
    rw [hole (List.getElem?_eq_some_iff.mp found).choose]
    apply (show ∀ P Q : Pred C, P = Q → Entails P Q from by rintro _ _ rfl; exact entails_refl _)
    unfold aside others w ts
    ac_rfl
  refine ⟨?_,e.then' (packed x).hears,?_⟩
  · unfold frameAt
    unfold AtSeat Live at live
    exact Valid.permute (by ac_rfl) live
  intro z h
  apply announce
  obtain ⟨r,a,b,j,ha,c,d,k,hc,hd⟩ := h
  exact ⟨r,a,b,j,ha,c,d,k,hc,e _ _ hd⟩

end Moment
end Rattle.Sep.Adequate
