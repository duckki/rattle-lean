-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Adequate/Findings.antt
-- Reference: rattle/logic/sep/src/Adequate/Watching.antt
-- Discharging the scheduler's exception for untimed waits.
module

public import Rattle.Logic.Sep.Adequate.Demand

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

def waitFor : Option Berth → Patience
  | some (s,_) =>
      (
        match s.futex.sole with
        | some i => .is_kept ⟨i,s.futex⟩
        | none => .no_milestone,
        s.futex.credits
      )
  | none => (.no_milestone,0)

open Ledger

theorem blocked (d : Demand x me mine) (sleep : is_blocked (r.world x.time) me = true)
    : ∃ y : Moment r,
        evolves x y ∧ Finding mine (waitFor (x.pin me)) x.news (· ∈ y.news) := by
  have found : (r.pool x.time)[me]? = some ((r.pool x.time)[me]'d.born) := List.getElem?_eq_some_iff.mpr ⟨d.born,rfl⟩
  obtain ⟨P,seat,h⟩ := take_seat x.good found
  have acc := atDesk found seat h
  let H := frameAt M p (r.pool x.time) (r.world x.time) x.books me P
  have see : Entails H (Account M me (Strict M me (x.scope me)) (x.pin me)) := by
    apply discard.then'
    intro v u z
    have a := seat.2 sleep _ _ z
    unfold pin
    generalize (x.books.desk me).pin = pin at a ⊢
    cases pin with
    | none => exact a
    | some arg => cases arg; exact a
  obtain ⟨b,G,hb,emit⟩ := inspect acc.valid
  have pay (o) (eq : mine = some o) : o ∈ b.debts me := by
    obtain ⟨own,no⟩ := d.unpaid o eq
    apply Classical.byContradiction
    intro absent
    apply no
    apply acc.emit
    apply emit
    apply record _ hb
    unfold Owed
    rwa [own]
  have hw : Valid (pages C b ∗
      sleep_state C (r.world x.time).sleepers (r.world x.time).history.woken ∗
      roll C m ∗ G ∗ H) := by unfold H; exact Valid.permute (by ac_rfl) hb
  rcases blocked_debt (pin := x.pin me) (strict := Strict M me (x.scope me)) (interpret := interpret)
      (D := D) (m := m) (contracts := contracts) hw sleep
      (Ledger.right.then' (Ledger.right.then' see)) with ⟨lax,none⟩|⟨s,eq,c,order⟩
  · cases mine with
    | some o =>
        have e := pay _ rfl
        rw [none] at e
        contradiction
    | none =>
        have leave := acc.hears.then' (tells ((d.busy rfl).resolve_left lax))
        obtain ⟨_,mem,_⟩ := departing (me := me) hb
          (Ledger.right.then' (Ledger.right.then' (Ledger.right.then' leave)))
        rw [none] at mem
        contradiction
  obtain ⟨o,stage,owes,promise,firm,less,credits,sole⟩ := due c
  have low : Lower mine (.is_kept o) := fun z k => less _ (order z (pay z k))
  have unknown : .is_kept o ∉ x.news := fun seen =>
    outstanding owes promise firm hb (Ledger.right.then' (Ledger.right.then'
      (Ledger.right.then' (acc.hears.then' (tells seen)))))
  have ticket := b.pays o.name
  rw [promise] at ticket
  rw [eq]
  rcases paid (o := o) (ticket firm) hb with only | ⟨i,lt,g⟩
  · have same : (waitFor (some (s,true))).1 = .is_kept o := by
      simp [waitFor,sole only,only]
    refine ⟨x,⟨Nat.le_refl _,(fun _ => .inl rfl),Nat.le_refl _,id,fun _ _ => .inl rfl⟩,.inl ?_⟩
    rw [same]
    exact ⟨low,unknown⟩
  · have add : x.Possible (.is_noticed i (.is_kept o)) := by
      apply acc.emit
      apply emit
      obtain ⟨r,a,u,j,p,w,y,k,pages,h⟩ := g
      exact ⟨r,a,u,j,p,w,y,k,⟨b,pages⟩,h⟩
    obtain ⟨y,g,seen⟩ := add
    rw [credits] at lt
    exact ⟨y,g,.inr ⟨i,.is_kept o,lt,seen,.inr ⟨low,unknown⟩⟩⟩

end Moment
end Rattle.Sep.Adequate
