-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Adequate/Findings.antt
-- Reference: rattle/logic/sep/src/State/Sleep.antt
-- Reference: rattle/logic/sep/src/Adequate/Settled.antt
-- Relating a pinned wait ticket to the two halves of the roster.
module

public import Rattle.Logic.Sep.Adequate.Debts

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Trees
  Rattle.Triples

variable {R : Resources.{0}} {L : Logic R} {p : Program} {me : Nat} {f : Fold}

open Rattle.Triples.State Rattle.Ownership
variable {C : Type} {m : RunClaims} {w : World} {n : Nat} {v : View} {F : Pred C}
  {interpret : C → Pred C} {D : Declarations} {contracts : Contracts C}
local notation "M" => Typing.Setting.logic (Stored.setting interpret D m contracts)

def Account (L : Logic R) (me : Nat) (strict : Prop) (pin : Option Berth) : Assertion R :=
  match pin with
  | none => someA (L.obligations me)
  | some (s,b) => given (b = false → ¬ strict ∧ s.owes = []) (L.ticket me s b)

namespace Ledger

theorem listed (h : is_blocked w me = true) (r : Roster w.sleepers w.history.woken)
    : ∃ z, r.lying me = some z := by
  obtain ⟨s,g,e,_⟩ := blocked_iff.mp h
  have mem : s ∈ w.sleepers.filter (fun a => a.thread == me && a.address == s.address) :=
    List.mem_filter.mpr ⟨g,by simp [e]⟩
  have a : 0 < times_listed w.sleepers me s.address := List.length_pos_of_mem mem
  have t := r.complete me s.address
  cases u : r.lying me with
  | some z => exact ⟨z,rfl⟩
  | none =>
      simp [room,u] at t
      omega

theorem occupied_bed {r : Lying} {s : Sleep} {b : Bool} (h : r me = some (s,b))
    : Entails (beds C r)
        (given (b = true → ∀ o ∈ s.owes, Precedes s.futex o.futex)
          (ticket C me s b ∗ obligations C me s.owes)) := by
  rintro v u ⟨k,hi,x,y,j,hx,_⟩
  have lt : me < k := Nat.lt_of_not_ge fun l => by
    have := hi _ l; rw [h] at this; contradiction
  obtain ⟨G,e⟩ := among (fun i => bed C i (r i)) lt
  rw [h] at e
  rw [e] at hx
  exact (bed C me (some (s,b))).mono (fun _ => id) j (discard _ _ hx)

theorem no_third {os ps : List Obligation} {b : Book}
    (h : Valid (pages C b ∗ obligations C me os ∗ obligations C me ps))
    : False := by
  have a := owing (os := os) h discard
  have u := owing (os := ps) h right
  rw [a] at u
  subst ps
  have merge : Entails (obligations C me os ∗ obligations C me os) (var C .owed me .whole os) := by
    apply Ghost.combine
    intro j _ _
    by_cases e : j = me
    · simp [e]; exact .in_halves _ _
    · simp [e]; exact .to_first _
  obtain ⟨r,x,y,j,p,g⟩ := h
  exact (half_agree (C := C) (t := .owed) (i := me) (f := b.debts) (a := .whole)
    (x := os) _ r ⟨y,x,(space C).comm j,merge _ _ g,discard _ _ p⟩).choose.2 rfl

theorem reported_agree {b : Book} {a : Reliance} {v : Nat → View}
    (h : Valid (pages C b ∗ F)) (e : Entails F (reported C a v))
    : b.relies = a := by
  obtain ⟨r,x,y,j,hx,hy⟩ := h
  have g : Entails (pages C b) (reported C b.relies b.woken) := right.then' (right.then' discard)
  have eq := (var_agree (C := C) (t := .waits) (i := 0) (x := some (b.relies,b.woken))
    (y := some (a,v)) (a := .half .whole) (b := .half .whole)
    _ r ⟨x,y,j,g _ _ hx,e _ _ hy⟩).choose.1
  exact congrArg Prod.fst (Option.some.inj eq)

theorem blocked_debt {book : Book} {strict : Prop} {pin : Option Berth}
    (h : Valid (pages C book ∗ sleep_state C w.sleepers w.history.woken ∗ F))
    (sleep : is_blocked w me = true)
    (e : Entails F (Account M me strict pin))
    : (¬ strict ∧ book.debts me = [])
      ∨ ∃ s,
          pin = some (s,true)
          ∧ Covered book.debts book.promises s.futex
          ∧ ∀ o ∈ book.debts me, Precedes s.futex o.futex := by
  obtain ⟨u,x,y,j,hx,r,t,k,⟨z,hz⟩,ht⟩ := h
  obtain ⟨⟨s,b⟩,lie⟩ := listed sleep z
  have beds' : Entails (beds C z.lying ∗ reported C (relied z.lying) z.known)
      (given (b = true → ∀ o ∈ s.owes, Precedes s.futex o.futex)
        (ticket C me s b ∗ obligations C me s.owes)) := discard.then' (occupied_bed lie)
  obtain ⟨order,bed'⟩ := beds' _ _ hz
  have g : Valid (pages C book ∗ (ticket C me s b ∗ obligations C me s.owes) ∗ F) :=
    ⟨u,x,y,j,hx,r,t,k,bed',ht⟩
  have debt : book.debts me = s.owes := owing g (discard.then' right)
  have rep := reported_agree (b := book) (C := C) (F := reported C (relied z.lying) z.known)
    ⟨u,x,y,j,hx,(reported C (relied z.lying) z.known).mono (fun _ => id) k (right _ _ hz)⟩
    (entails_refl _)
  have proof := e _ _ ht
  cases pin with
  | none =>
      obtain ⟨os,hos⟩ := proof
      exact False.elim (no_third (C := C) (b := book) (me := me) (os := s.owes) (ps := os)
        ⟨u,x,y,j,hx,r,t,k,right _ _ bed',hos⟩)
  | some arg =>
      obtain ⟨s',b'⟩ := arg
      obtain ⟨part,ticket'⟩ := proof
      have agree := (var_agree (C := C) (t := .sleeps) (i := me) (x := some (s,b))
        (y := some (s',b')) (a := .half .whole) (b := .half .whole)
        _ y ⟨r,t,k,discard _ _ bed',ticket'⟩).choose.1
      cases agree
      cases b with
      | false => exact .inl ⟨(part rfl).1,debt.trans (part rfl).2⟩
      | true =>
          refine .inr ⟨s,rfl,book.covered me _ ?_,?_⟩
          · simp [rep,relied,lie]
          · rw [debt]; exact order rfl

end Ledger
end Rattle.Sep.Adequate
