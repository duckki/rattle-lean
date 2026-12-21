-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Proofs/Adequacy.antt
-- Reference: rattle/logic/sep/src/Conclusion.antt
-- Whole-program and call-level adequacy at a fixed placement.
module

public import Rattle.Logic.Sep.Adequate.Endowment
public import Rattle.Logic.Sep.Adequate.Returns
public import Rattle.Logic.Sep.Adequate.Limits

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Memory
  Rattle.Triples Rattle.Triples.State Rattle.Ownership

variable {C : Type} {m : RunClaims} {p : Program} {z : Placement p.declarations.target}
  {mem : Memory}

variable {interpret : C → Pred C} {D : Declarations} {contracts : Contracts C}
  {main i : Invocation} {limit : Fold}
local notation "L" => Typing.Setting.logic (Stored.setting interpret D m contracts)

def first_state (main : Invocation) (mem : Memory) :=
  Machine.State.running [new_thread main] (initial mem)

namespace Proved

/-- Default ownership world, with the ledger provided by the machine.
The program may keep its statics and spend the requested retry credits. -/
def standard (credits : Nat)
    (pointers : ∀ id q, m.static_pointer id = some q → static_from p z id = some q)
    (allows : m.Allowed [])
    (begin : Entails (endowment C m p z credits) (ledger C m ∗ main_call L main))
    : Proved interpret D m contracts p z main where
  pointers := pointers
  allows_nothing := allows
  ghosts := Fresh.client interpret m
  possible := by
    apply machine_possible (Fresh.client_ready interpret (P := .truth) trivial)
    intro t e j k l
    cases t <;> first | rfl | contradiction
  credits := credits
  starts := by
    apply preserve
    apply (frame (entails_refl _) begin).then'
    rw [← sep_assoc,Fresh.with_ledger]
    exact frame (entails_refl _) shift_intro

-- In this case the ledger itself holds the full running share. Extract
-- a copy of the closed-gate observation before handing the ledger back.
theorem retiring {credits : Nat} (closed : m.retires_main = true)
    : Entails (endowment C m p z credits)
        (ledger C m
          ∗ main_rights L
          ∗ statics_bytes C p z p.statics
          ∗ first_credits C credits
          ∗ first_log C
          ∗ setback_bound C) := by
  have gate : Entails (ledger C m) (ledger C m ∗ all_joined C) := by
    rintro v r ⟨a,b,j,book,s,t,g,slots,side,h⟩
    cases side with
    | true =>
        obtain ⟨open',_⟩ := h
        rw [closed] at open'
        contradiction
    | false =>
        obtain ⟨x,y,u,share,run⟩ := h
        obtain ⟨x₁,x₂,div,keep,copy⟩ := Ledger.duplicate (t := .closing) (i := 0) (x := true)
          (C := C) v x share
        obtain ⟨q,jq,k⟩ := (space C).assoc ((space C).comm div) u
        obtain ⟨d,jd,l⟩ := (space C).assoc k ((space C).comm g)
        obtain ⟨f,jf,w⟩ := (space C).assoc l ((space C).comm j)
        exact ⟨f,x₂,(space C).comm w,⟨a,d,(space C).comm jf,book,s,q,(space C).comm jd,slots,false,x₁,y,jq,keep,run⟩,copy⟩
  unfold endowment first_share
  rw [ite_eq_left closed]
  apply (frame gate (entails_refl _)).then'
  apply (show ∀ P Q : Pred C, P = Q → Entails P Q
          from by rintro _ _ rfl; exact entails_refl _)
  change (ledger C m ∗ (L).all_joined) ∗ _ ∗ first_log C ∗ (L).thread_start 0 ∗
    _ ∗ _ ∗ (L).vacant_stake 0 = _
  unfold main_rights
  ac_rfl

variable (h : Proved interpret D m contracts p z main)
  (ok : initial_memory p z = .done mem)
include h ok

theorem launch (s : Machine.State) (e : s = first_state main mem)
    : Launched (support interpret D m contracts) main s :=
  ⟨mem,e,h.resources ok⟩

theorem adequacy (bodies : Bodies L p)
    : Keeps (support interpret D m contracts) p main (· = first_state main mem) :=
  keeps_from bodies (h.launch ok)

theorem total_call_returns (bodies : Bodies L p) (total : AlwaysTotal L i)
    : CallReturns L p main i (· = first_state main mem) :=
  total_from bodies (h.launch ok) total

theorem limited_call_is_within (bodies : Bodies L p) (select : AlwaysWithin L limit i)
    : CallIsWithin p limit main i (· = first_state main mem) :=
  limited_from bodies (h.launch ok) select

end Proved
end Rattle.Sep.Adequate
