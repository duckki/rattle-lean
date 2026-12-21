-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Adequate/Traps.antt
-- Reference: rattle/logic/sep/src/Adequate/Endless.antt
-- A trap contains arbitrarily late moments of the underlying run.
module

public import Rattle.Logic.Sep.Adequate.Timeline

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

theorem ready (inside : T.has x) (found : (r.pool x.time)[me]? = some t)
    (awake : is_asleep (r.world x.time) me = false)
    : ∃ y : Moment r,
        T.has y
        ∧ y.time = x.time
        ∧ y.books.horizon = x.books.horizon
        ∧ ∃ P,
            Exposed M p me (y.scope me) t (y.cost me) P
            ∧ AtSeat M (r.world y.time) (r.left y.time) me P
                (aside M p (r.pool y.time) (r.world y.time) y.books me) := by
  obtain ⟨P,⟨g,_⟩,l⟩ := take_seat x.good found
  exact stop_at inside found awake (prepare bulletin listen (awake_eq awake) ((x.clear me).2 _ (Nat.le_refl _) _ found) ⟨P,g,l⟩) rfl

theorem awaken_good (h : Good M p ts w n b) (i : Nat) : Good M p ts (awaken i w) n b := by
  have e : Entails (rooms M p ts w b) (rooms M p ts (awaken i w) b) := by
    apply each_mono
    intro j _
    rintro _ _ ⟨t,P,⟨eq,g,account⟩,l⟩
    refine ⟨t,P,⟨eq,g,fun blocked => account ?_⟩,l⟩
    obtain ⟨s,mem,a,b⟩ := blocked_iff.mp blocked
    exact blocked_iff.mpr ⟨s,kept mem,a,b⟩
  obtain ⟨z,a,c,j,p,_,m,k,⟨u,x,l,q,t⟩,hm⟩ := h
  exact ⟨z,a,c,j,e _ _ p,_,m,k,⟨u,x,l,q,awake_state i _ _ t⟩,hm⟩

theorem skipped_eq {s : Machine.State} (f : ts[me]? = some t) (a : is_asleep w me = false)
    (m : StepBy p ts w me t s)
    : missed_writes (.schedules ts w me t f a m) = Skipped m := by cases m <;> rfl

theorem decompose (g : Step p (.running ts w) (.running us u)) (k : Nat)
    : (mover g = none
        ∧ ts = us
        ∧ ∀ b,
            Good A p ts w (needed A g k) b
            → (∀ i, Good A p ts (awaken i w) (needed A g k) b)
            → Good A p us u k b)
      ∨ ∃ i t,
        ∃ move : StepBy p ts w i t (.running us u),
          mover g = some (i,t)
          ∧ ts[i]? = some t
          ∧ is_asleep w i = false
          ∧ needed A g k = before (setback A move) k
          ∧ missed_writes g = Skipped move := by
  cases g with
  | pauses => exact .inl ⟨rfl,rfl,fun _ h _ => h⟩
  | wakes_up _ _ i _ => exact .inl ⟨rfl,rfl,fun _ _ h => h i⟩
  | schedules _ _ i t f a m =>
      exact .inr ⟨i,t,m,rfl,f,a,rfl,skipped_eq f a m⟩

theorem advance_in (bodies : Bodies M p) (h : T.has x)
    : ∃ y z : Moment r,
        T.has y
        ∧ y.time = x.time
        ∧ evolves y z
        ∧ z.time = x.time + 1
        ∧ z.books.horizon = x.books.horizon
        ∧ ∀ i t,
            r.turn x.time = some (i,t)
            → Took M p (r.pool y.time) (r.world y.time)
                (r.left y.time) y.books i (z.cost i) := by
  obtain ⟨g,count,miss,moved⟩ := r.step x.time
  rcases decompose (A := M) g (r.left (x.time+1)) with ⟨no,eq,ok⟩ |
      ⟨i,t,move,yes,found,awake,k,f⟩
  · have now := x.good
    rw [count] at now
    let z : Moment r := ⟨x.time+1,x.books,ok _ now (awaken_good now),
      (fun j l => x.fresh j (by omega)),fun i => ⟨(x.clear i).1,fun j l => (x.clear i).2 j (by omega)⟩⟩
    exact ⟨x,z,h,rfl,⟨Nat.le_succ _,⟨(fun _ => .inl rfl),by rw [eq];exact Nat.le_refl _,id,fun _ _ => .inl rfl⟩⟩,
      rfl,rfl,by intro i t e; rw [moved,no] at e; contradiction⟩
  obtain ⟨y,hy,same,horizon,P,exp,live⟩ := ready h found awake
  have good := y.good
  have fresh := y.fresh x.time (Nat.le_of_eq same)
  rw [miss,f] at fresh
  rw [same,count,k] at live good
  obtain ⟨b2,valid,hor,fol,take,_⟩ := physical bodies found (unblocked awake) move rfl fresh good exp live
  let z : Moment r := ⟨x.time+1,b2,valid,(fun j l => by
    rw [hor];exact y.fresh j (by omega)),y.clear.later (by omega) fol⟩
  refine ⟨y,z,hy,same,⟨by change y.time ≤ x.time+1;omega,?_⟩,rfl,hor.trans horizon,?_⟩
  · rw [same,count,k]
    exact fol
  · intro a u e
    rw [moved,yes] at e
    cases e
    rw [same,count,k]
    exact take

theorem until_time (bodies : Bodies M p) (h : T.has x) {k} (l : x.time ≤ k)
    : ∃ y : Moment r, T.has y ∧ y.time = k ∧ y.books.horizon = x.books.horizon := by
  induction l with
  | refl => exact ⟨x,h,rfl,rfl⟩
  | step _ ih =>
      obtain ⟨y,hy,rfl,height⟩ := ih
      obtain ⟨_,z,inT,_,e,late,hor,_⟩ := advance_in bodies hy
      exact ⟨z,T.closed e inT,late,hor.trans height⟩

end Moment
end Rattle.Sep.Adequate
