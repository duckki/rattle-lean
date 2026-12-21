-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From sep/src/Adequate/{Endless,Books,Fair}.antt. Every moment on
-- the timeline has a real machine state and a compatible proof state.
module

public import Rattle.Logic.Sep.Adequate.Physical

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

structure Journey (A : Logic (space C)) (p : Program) where
  pool : Nat → List Thread
  world : Nat → World
  left : Nat → Nat
  skipped : Nat → List Message
  turn : Nat → Option (Nat × Thread)
  step
    : ∀ k,
        ∃ s
            : Step p (.running (pool k) (world k))
                (.running (pool (k + 1)) (world (k + 1))),
          left k = needed A s (left (k + 1))
          ∧ skipped k = missed_writes s
          ∧ turn k = mover s
  lingers : Bool
  fair
    : ∀ me k,
        ∃ j,
          k ≤ j
          ∧ (is_runnable (if lingers then excused A else may_hang A)
                  (.running (pool j) (world j)) me
                = true
              → ∃ t, turn j = some (me,t))
  settles : ∀ i, ∃ k, ∀ j, k ≤ j → Fresh i (skipped j)

-- For progress we argue by contradiction. No later state can have
-- reached the observed return point, and no finite limit is in use.
def Clear (r : Journey A p) (since : Nat) (desk : Nat → Stamp) :=
  ∀ i,
    (desk i).scope.limit = none
    ∧ ∀ j, since ≤ j → ∀ t, (r.pool j)[i]? = some t → ¬ Arrived (desk i).scope t

theorem Clear.later {r : Journey A p} {k j : Nat} {c : Books}
    (h : Clear r k b.desk) (l : k ≤ j) (e : Follows A p ts w n b us c)
    : Clear r j c.desk := by
  intro i
  rcases e.scopes i with same|⟨_,empty,parent,eq⟩
  · rw [same]; exact ⟨(h i).1,fun m a => (h i).2 m (Nat.le_trans l a)⟩
  · exact ⟨eq.trans (h parent).1,by simp [empty,Arrived]⟩

structure Moment (r : Journey A p) where
  time : Nat
  books : Books
  good : Good A p (r.pool time) (r.world time) (r.left time) books
  fresh : ∀ j, time ≤ j → Fresh books.horizon (r.skipped j)
  clear : Clear r time books.desk

namespace Moment
variable {r : Journey A p}

abbrev cost (x : Moment r) (me : Nat) := (x.books.desk me).plan
abbrev scope (x : Moment r) (me : Nat) := (x.books.desk me).scope
abbrev pin (x : Moment r) (me : Nat) := (x.books.desk me).pin
abbrev news (x : Moment r) := x.books.news
abbrev born (x : Moment r) (me : Nat) := me < (r.pool x.time).length

def evolves (x y : Moment r) :=
  x.time ≤ y.time
  ∧ Follows A p (r.pool x.time) (r.world x.time) (r.left x.time) x.books
      (r.pool y.time) y.books

abbrev Region (r : Journey A p) := Trap (evolves (r := r))

theorem first_books {S : Support A} (bodies : Bodies A p)
    (res : S.reserve 1 = reserve C 1)
    (start : Launched S i (.running ts w))
    : ∃ b,
        Good A p ts w n b
        ∧ b.horizon = 0
        ∧ (∀ j, (b.desk j).scope = {})
        ∧ 0 < ts.length := by
  obtain ⟨mem,h,resume⟩ := start
  obtain ⟨ht,hw⟩ := Machine.State.running.inj h.symm
  obtain ⟨op,first⟩ := first_budget bodies 0 {} i
  let b : Books := ⟨fun _ => ⟨[op,endingJob],none,{}⟩,[],0⟩
  have good : Good A p ts w n b := by
    rw [← ht,← hw]
    have x := resume n
    rw [res] at x
    have lim : Allowed A 0 {} A.program_fold := ⟨fun _ => id,(fun e => (e.2.resolve_right (by simp)).2),by simp⟩
    let P := opening A A.program_fold 0 {} i (finishes A ⟨0,A.program_fold⟩)
    have lead : Seats A p 0 (Adequate.initial mem) (b.desk 0) (new_thread i) P :=
      ⟨launch lim rfl first,fun h => by contradiction⟩
    apply fill_seat (me := 0) (by rfl) lead
    have y := x.mapAt (main_open (scope := {}) (fun s => (s.2.resolve_right (by simp)).2))
    simp only [AtSeat,Live,aside,others,funds,b,enrolled_pool,
      List.length_singleton,Ghost.each_below,heard,ite_eq_left,sep_emp,emp_sep,unborn,
      Adequate.initial, reserve] at y ⊢
    exact Valid.permute (by ac_rfl) y
  exact ⟨b,good,rfl,fun _ => rfl,by simp [← ht]⟩

theorem initial {S : Support A} (bodies : Bodies A p)
    (res : S.reserve 1 = reserve C 1)
    (start : Launched S i (.running (r.pool 0) (r.world 0)))
    : ∃ x : Moment r, x.time = 0 ∧ x.born 0 := by
  obtain ⟨b,good,hz,normal,pos⟩ := first_books (n := r.left 0) bodies res start
  exact ⟨
    ⟨
      0,
      b,
      good,
      by rw [hz]; exact fun _ _ _ _ => Nat.zero_le _,
      by simp [Clear,Arrived,normal]
    ⟩,
    rfl,
    pos
  ⟩

theorem later {x y : Moment r} (e : evolves x y) (h : x.born me) : y.born me :=
  Nat.lt_of_lt_of_le h e.2.count

theorem broaden {x : Moment r} {c : Books}
    (h : Good A p (r.pool x.time) (r.world x.time) (r.left x.time) c)
    (e : c.horizon = x.books.horizon) (same : c.desk = x.books.desk)
    (more : ∀ {z}, z ∈ x.news → z ∈ c.news)
    : ∃ y : Moment r, evolves x y ∧ y.books = c :=
  ⟨
    ⟨x.time,c,h,e.symm ▸ x.fresh,same.symm ▸ x.clear⟩,
    ⟨
      Nat.le_refl _,(fun i => .inl (by rw [same])),
      Nat.le_refl _,
      more,
      fun i _ => .inl (congrFun same i)
    ⟩,
    rfl
  ⟩

theorem stop_at {x : Moment r} {T : Region r} (inside : T.has x)
    (found : (r.pool x.time)[me]? = some t)
    (awake : is_asleep (r.world x.time) me = false)
    (d
      : Unfolds A p me (x.scope me) (r.world x.time) (r.left x.time)
          (aside A p (r.pool x.time) (r.world x.time) x.books me) x.news t a)
    (eq : x.cost me = a)
    : ∃ y,
        T.has y
        ∧ y.time = x.time
        ∧ y.books.horizon = x.books.horizon
        ∧ ∃ P,
            Exposed A p me (y.scope me) t (y.cost me) P
            ∧ AtSeat A (r.world y.time) (r.left y.time) me P
                (aside A p (r.pool y.time) (r.world y.time) y.books me) := by
  suffices aux : ∀ {q}, Unfolds A p me (x.scope me) (r.world x.time) (r.left x.time)
      (aside A p (r.pool x.time) (r.world x.time) x.books me) x.news t q →
      ∀ (c : Books), c.news = x.news → ∀ height : c.horizon = x.books.horizon,
        aside A p (r.pool x.time) (r.world x.time) c me =
          aside A p (r.pool x.time) (r.world x.time) x.books me →
        (c.desk me).plan = q → (c.desk me).scope = x.scope me →
        ∀ clear : Clear r x.time c.desk,
        ∀ g : Good A p (r.pool x.time) (r.world x.time) (r.left x.time) c,
          T.has ⟨x.time,c,g,by rw [height]; exact x.fresh,clear⟩ →
          ∃ y, T.has y ∧ y.time = x.time ∧ y.books.horizon = x.books.horizon ∧
            ∃ P, Exposed A p me (y.scope me) t (y.cost me) P ∧
              AtSeat A (r.world y.time) (r.left y.time) me P
                (aside A p (r.pool y.time) (r.world y.time) y.books me) by
    exact aux d _ rfl rfl rfl eq rfl x.clear x.good inside
  intro q steps
  induction steps with
  | @now _ P g h =>
      intro c _ e same cost mode clear good yes
      refine ⟨⟨x.time,c,good,by rw [e];exact x.fresh,clear⟩,yes,rfl,e,P,?_,?_⟩
      · change Exposed _ _ _ (c.desk me).scope _ (c.desk me).plan _; rwa [cost,mode]
      · dsimp only; rwa [same]
  | @later a b here move next ih =>
      intro c n e same cost mode clear good yes
      let z : Stamp := ⟨b,none,x.scope me⟩
      obtain ⟨P,pac,h⟩ := next.here
      rw [← same] at h
      have valid := at_same (s := z) found (unblocked awake) pac h
      have took
          : Took A p (r.pool x.time) (r.world x.time) (r.left x.time) c me z.plan := by
        refine ⟨_,found,unblocked awake,?_⟩
        rw [same,n,cost,mode]
        exact move
      have fol := follows_put (s := z) (Nat.le_refl _) mode.symm took
      have clear' := clear.later (Nat.le_refl _) fol
      apply ih (c.put me z) n e ((put_same z).trans same) (by simp [Books.put,z])
        (by simp [Books.put,z]) clear' valid
      exact T.closed
        (y :=
          ⟨
            x.time,
            c.put me z,
            valid,
            by change ∀ j, _ → Fresh c.horizon _; rw [e]; exact x.fresh,
            clear'
          ⟩)
        (x := ⟨x.time,c,good,by rw [e];exact x.fresh,clear⟩)
        ⟨Nat.le_refl _,fol⟩ yes

end Moment
end Rattle.Sep.Adequate
