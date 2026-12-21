-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Adequate/Fair.antt
-- Reference: rattle/logic/sep/src/Adequate/Watching.antt
-- A thread is under pressure while responsible for a particular
-- obligation, while running strictly, or while departing after a join.
module

public import Rattle.Logic.Sep.Adequate.News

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

structure Demand (x : Moment r) (me : Nat) (mine : Option Obligation) : Prop where
  born : x.born me
  unpaid : ∀ o, mine = some o → owner_of o.name = me ∧ ¬ x.Possible (.is_kept o)
  busy : mine = none → Strict M me (x.scope me) ∨ .is_leaving me ∈ x.news
  ongoing
    : mine = none → (x.scope me).exit = none
      → ∀ t,
          (r.pool x.time)[me]? = some t
          → is_asleep (r.world x.time) me = false
          → has_returned t = true
          → me = 0 ∧ r.lingers = false

theorem demanded {o : Obligation} (unpaid : ¬ x.Possible (.is_kept o))
    : Demand x (owner_of o.name) (some o) := by
  refine ⟨?_,by rintro _ e;cases e;exact ⟨rfl,unpaid⟩,by simp,by simp⟩
  apply Nat.lt_of_not_ge
  intro e
  have z := packed x
  apply unpaid
  apply z.emit
  exact Ledger.discharged (o := o) z.valid
    (Ledger.right.then'
      (Ledger.right.then' (Ledger.right.then' (discard.then' (unborn_at e)))))
    (by simp)

theorem Demand.owes (d : Demand x me mine) (g : Accounted x F) {os : List Obligation}
    (e : Entails F (obligations C me os)) (o : Obligation) (eq : mine = some o)
    : o ∈ os := by
  obtain ⟨owner,unpaid⟩ := d.unpaid o eq
  subst me
  apply Classical.byContradiction
  exact fun h => unpaid (g.emit _ (Ledger.discharged g.valid e h))

theorem Demand.cannot_reset (d : Demand x me mine) (g : Accounted x F)
    (lax : ¬ Strict M me (x.scope me)) (e : Entails F (obligations C me []))
    : False := by
  cases mine with
  | some o => exact List.not_mem_nil (d.owes g e o rfl)
  | none =>
      exact Ledger.not_empty g.valid e (g.hears.then' (Ledger.tells ((d.busy rfl).resolve_left lax)))

theorem shows_account {os : List Obligation} {paid : Pred C}
    (found : (r.pool x.time)[me]? = some t) (off : is_blocked (r.world x.time) me = false)
    (h
      : Shows M p me (x.scope me) (r.world x.time) (r.left x.time)
          (aside M p (r.pool x.time) (r.world x.time) x.books me) t (x.cost me) os paid)
    : ∃ F,
        Accounted x F
        ∧ Entails F (obligations C me os)
        ∧ Valid
            (at_view paid ((r.world x.time).history.views me)
              ∗ everything M (r.world x.time) (r.left x.time)
              ∗ F) := by
  obtain ⟨P,paced,e,h⟩ := h
  have s : Seats M p me (r.world x.time) (x.books.desk me) t P :=
    ⟨paced,fun k => by rw [off] at k; contradiction⟩
  refine ⟨_,atDesk found s (h.mapAt Ledger.right),discard.then' (fun _ _ => e _ _),?_⟩
  rw [AtSeat,Live,at_sep] at h
  unfold frameAt
  exact Valid.permute (by ac_rfl) h

theorem find {own : Patience} {old : News} (d : Demand x me mine)
    (found : (r.pool x.time)[me]? = some t) (off : is_blocked (r.world x.time) me = false)
    (h
      : CanRetry M p me (x.scope me) (r.world x.time) (r.left x.time)
          (aside M p (r.pool x.time) (r.world x.time) x.books me) t (x.cost me) own old)
    : ∃ y : Moment r, evolves x y ∧ Finding mine own old (· ∈ y.news) := by
  obtain ⟨e,l⟩ := h
  obtain ⟨F,acc,debt,paid⟩ := shows_account found off l
  obtain ⟨z,source,unheard,os,allowed⟩ := e
  have lower (a : IsAwaitable z) : Lower mine z := by
    cases z with
    | is_kept o => exact fun other eq => allowed other (d.owes acc debt other eq)
    | is_visible => trivial
    | _ => contradiction
  cases source with
  | its_own allowed eq =>
      exact ⟨x,⟨Nat.le_refl _,(fun _ => .inl rfl),Nat.le_refl _,id,fun _ _ => .inl rfl⟩,
        .inl (eq.symm ▸ show Lower mine z ∧ z ∉ old from ⟨lower allowed,unheard⟩)⟩
  | paid_for i a lt =>
      obtain ⟨y,g,m⟩ := acc.emit (.is_noticed i z) paid
      exact ⟨y,g,.inr ⟨i,z,lt,m,.inr ⟨lower a,unheard⟩⟩⟩
  | first_sight i m lt eq =>
      obtain ⟨y,g,ok⟩ := acc.emit (.is_noticed i m) paid
      exact ⟨y,g,.inr ⟨i,m,lt,ok,.inl (eq.symm ▸ unheard)⟩⟩

def Moving (x y : Moment r) (me : Nat) (mine : Option Obligation) :=
  Move x.news
    (fun own old => ∃ z : Moment r, evolves x z ∧ Finding mine own old (· ∈ z.news)) False
    (x.cost me) (y.cost me)

theorem taking (d : Demand x me mine)
    (h : Took M p (r.pool x.time) (r.world x.time) (r.left x.time) x.books me (y.cost me))
    : Moving x y me mine := by
  obtain ⟨t,found,off,h⟩ := h
  have lift {a b : Plan}
      (h
        : Move x.news
            (CanRetry M p me (x.scope me) (r.world x.time) (r.left x.time)
              (aside M p (r.pool x.time) (r.world x.time) x.books me) t (x.cost me))
            (CanReset M p me (x.scope me) (r.world x.time) (r.left x.time)
              (aside M p (r.pool x.time) (r.world x.time) x.books me) t (x.cost me))
            a b)
      : Move x.news
          (fun own old => ∃ z : Moment r, evolves x z ∧ Finding mine own old (· ∈ z.news))
          False a b := by
    cases h with
    | pick e => exact .pick e
    | leave => exact .leave
    | again can => exact .again (find d found off can)
    | finish => exact .finish
    | jump free =>
        obtain ⟨_,acc,debt,_⟩ := shows_account found off free.2
        exact False.elim (d.cannot_reset acc free.1 debt)
  exact lift h

end Moment
end Rattle.Sep.Adequate
