-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Operations/Ledger.antt
-- Reference: rattle/logic/sep/src/Adequate/Watching.antt
-- Reads of the obligation ledger used by the fair-run proof.
module

public import Rattle.Logic.Sep.Adequate.Sleepers

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Trees
  Rattle.Triples

variable {R : Resources.{0}} {L : Logic R} {p : Program} {me : Nat} {f : Fold}

open Rattle.Triples.State Rattle.Ownership
variable {C : Type} {m : RunClaims} {w : World} {n : Nat} {v : View} {F : Pred C}
  {interpret : C → Pred C} {D : Declarations} {contracts : Contracts C}
local notation "M" => Typing.Setting.logic (Stored.setting interpret D m contracts)

namespace Ledger

theorem split_left {P Q H : Assertion R} (h : ∃ X, P = H ∗ X) : ∃ X, P ∗ Q = H ∗ X := by
  obtain ⟨X,rfl⟩ := h
  exact ⟨X ∗ Q,sep_assoc _ _ _⟩

theorem split_right {P Q H : Assertion R} (h : ∃ X, Q = H ∗ X) : ∃ X, P ∗ Q = H ∗ X := by
  rw [sep_comm]; exact split_left h

theorem split_ledger : ∃ X, ((M).world ∗ (M).outer) = ledger C m ∗ X := by
  change ∃ X, Stored.world interpret m emp ∗ _ = _
  unfold Stored.world Stored.borrow_world Stored.loan_world Stored.unused_names
  apply split_left
  apply split_left
  apply split_left
  apply split_left
  apply split_right
  apply split_right
  apply split_right
  exact ⟨_,sep_comm _ _⟩

theorem split_world
    : ∃ H,
        everything M w n
        = someA (pages C) ∗ roll C m ∗ sleep_state C w.sleepers w.history.woken ∗ H := by
  obtain ⟨X,h⟩ := split_ledger (interpret := interpret) (D := D) (m := m) (contracts := contracts)
  have y : ∃ Y, (M).machine_state w n = sleep_state C w.sleepers w.history.woken ∗ Y := by
    apply split_right
    exact ⟨_,rfl⟩
  obtain ⟨Y,g⟩ := y
  refine ⟨X ∗ Y,?_⟩
  rw [everything,h,g,ledger]
  ac_rfl

theorem inspect (h : Valid (everything M w n ∗ F))
    : ∃ b : Book,
      ∃ G,
        Valid (pages C b ∗ roll C m ∗ sleep_state C w.sleepers w.history.woken ∗ G ∗ F)
        ∧ (∀ P,
            Valid
              (P
                ∗ someA (pages C)
                ∗ roll C m
                ∗ sleep_state C w.sleepers w.history.woken
                ∗ G
                ∗ F)
            → Valid (P ∗ everything M w n ∗ F)) := by
  obtain ⟨G,eq⟩ := split_world (interpret := interpret) (D := D) (m := m)
    (contracts := contracts) (w := w) (n := n)
  rw [eq,sep_assoc,sep_assoc,sep_assoc] at h
  obtain ⟨b,h⟩ := h.extract
  refine ⟨b,G,h,?_⟩
  intro P k
  rwa [eq,sep_assoc (someA _),sep_assoc (roll _ _),sep_assoc (sleep_state _ _ _)]

theorem owing {b : Book} {os : List Obligation}
    (h : Valid (pages C b ∗ F)) (e : Entails F (obligations C me os))
    : b.debts me = os := by
  have a : Valid (obligations C me os ∗ halves C .owed b.debts) := by
    obtain ⟨r,s,t,j,x,y⟩ := h
    exact ⟨r,t,s,(space C).comm j,e _ _ y,discard _ _ x⟩
  obtain ⟨r,g⟩ := a
  exact (half_agree (C := C) (t := .owed) (i := me) (x := os) (f := b.debts)
    (a := .half .whole) _ r g).choose.1.symm

theorem promised {b : Book} {o : Obligation}
    (h : Valid (pages C b ∗ F)) (e : Entails F (farewell C o))
    : b.promises o.name = some (o.futex,.parting) := by
  obtain ⟨r,s,t,j,x,y⟩ := h
  obtain ⟨q,qh⟩ := e _ _ y
  have g : Entails (pages C b) (halves C .promises b.promises) := right.then' discard
  exact (half_agree (C := C) (t := .promises) (i := o.name) (x := some (o.futex,.parting))
    (f := b.promises) (a := q) _ _ ⟨t,s,(space C).comm j,qh,g _ _ x⟩).choose.1.symm

theorem departing {b : Book} (h : Valid (pages C b ∗ F)) (e : Entails F (leaving C me))
    : ∃ o ∈ b.debts me,
        owner_of o.name = me ∧ b.promises o.name = some (o.futex,.parting) := by
  obtain ⟨r,s,t,j,x,y⟩ := h
  obtain ⟨o,owner,hq⟩ := e _ _ y
  have eq := promised (o := o) (C := C) (b := b) (F := farewell C o)
    ⟨r,s,t,j,x,hq⟩ (entails_refl _)
  have k := b.stands o.name
  rw [eq] at k
  refine ⟨o,?_,owner,eq⟩
  rw [← owner]
  exact k

theorem discharged {o : Obligation} {os : List Obligation}
    (h : Valid (everything M w n ∗ F))
    (e : Entails F (obligations C (owner_of o.name) os)) (absent : o ∉ os)
    : Valid (gone C o ∗ everything M w n ∗ F) := by
  obtain ⟨b,G,h,k⟩ := inspect h
  have same := owing h (right.then' (right.then' (right.then' e)))
  apply k
  apply record _ h
  unfold Owed
  rw [same]
  exact absent

theorem not_empty (h : Valid (everything M w n ∗ F)) (e : Entails F (obligations C me []))
    (g : Entails F (leaving C me))
    : False := by
  obtain ⟨b,G,h,_⟩ := inspect h
  have same := owing h (right.then' (right.then' (right.then' e)))
  obtain ⟨_,bad,_⟩ := departing h (right.then' (right.then' (right.then' g)))
  rw [same] at bad
  contradiction

theorem among {i j : Nat} (A : Nat → Assertion R) (h : i < j)
    : ∃ G, Ghost.each_below j A = A i ∗ G := by
  induction j with
  | zero => omega
  | succ j ih =>
      rw [Ghost.each_below]
      by_cases e : i = j
      · subst i; exact ⟨_,rfl⟩
      exact split_right (ih (by omega))

theorem full_supply {t : Table} {i k : Nat} {x y : payload C t}
    (h : Valid (supply C t x k ∗ var C t i .whole y))
    : i < k := by
  apply Nat.lt_of_not_ge
  intro l
  obtain ⟨r,hr⟩ := h
  have e : Entails (supply C t x k ∗ var C t i .whole y) (given (x = y ∧ Share.whole ≠ .whole) emp) := by
    apply Ghost.agree (j := i) (k := 0) (l := 0) (q := .whole) <;> simp [l]
  exact (e _ r hr).choose.2 rfl

theorem released (h : Valid (roll C m ∗ F))
    (done
      : Entails F (share C .stakes me .released)
        ∨ (m.joins_all = true ∧ Entails F (enrolled C me) ∧ Entails F (all_joined C)))
    : Valid (leaving C me ∗ roll C m ∗ F) := by
  unfold roll at *
  rw [sep_assoc] at h
  obtain ⟨stakes,s⟩ := h.extract
  rw [sep_assoc] at s
  have yes : stakes me = .released := by
    rcases done with done|⟨joins,enrolled',joined⟩
    · obtain ⟨r,a,b,j,ha,hb⟩ := s
      obtain ⟨q,hq⟩ := (right.then' (right.then' done)) _ _ hb
      exact (half_agree (t := .stakes) (C := C) (f := stakes) (a := q) (i := me)
        (x := .released) _ _ ⟨b,a,(space C).comm j,hq,ha⟩).choose.1.symm
    · obtain ⟨r,a,b,j,ha,hb⟩ := s.drop
      obtain ⟨k,high,x,y,jk,hx,hy⟩ := ha
      have lt := full_supply (C := C) (t := .receipts) (i := me) (k := k)
        (x := ()) (y := ()) ⟨r,a,b,j,right _ _ ⟨x,y,jk,hx,hy⟩,(right.then' enrolled') _ _ hb⟩
      obtain ⟨G,eq⟩ := among (fun t => slot C m t (stakes t)) lt
      rw [eq] at hx
      have slot' := discard _ _ hx
      cases e : stakes me with
      | vacant =>
          rw [e] at slot'
          have hh := (enrolled C me).mono (fun _ => id) jk slot'
          exact False.elim
            ((var_agree (C := C) (t := .receipts) (i := me) (x := ()) (y := ())
                (a := .whole) (b := .whole) _ _
                ⟨a,b,j,hh,(right.then' enrolled') _ _ hb⟩).choose.2
              rfl)
      | held q =>
          rw [e,slot,Triples.State.running,joins] at slot'
          obtain ⟨d,u,l,⟨choice,g⟩,hu⟩ := hb
          cases choice with
          | true =>
              obtain ⟨z,hz⟩ := joined _ _ hu
              exact False.elim
                ((var_agree (C := C) (t := .closing) (i := 0) (x := false) (y := true)
                    (a := .whole) (b := z) _ _ ⟨d,u,l,g.choose_spec,hz⟩).choose.2
                  rfl)
          | false =>
              have whole : Entails (all_joined C ∗ Triples.State.running C m .whole)
                  (var C .running 0 .whole ()) := by
                rw [Triples.State.running,joins]; exact right
              have hg := (var C .running 0 .whole ()).mono (fun _ => id) l (whole _ d g)
              have hq := (var C .running 0 q ()).mono (fun _ => id) jk slot'
              exact False.elim
                ((var_agree (C := C) (t := .running) (i := 0) (x := ()) (y := ())
                    (a := .whole) (b := q) _ _ ⟨b,a,(space C).comm j,hg,hq⟩).choose.2
                  rfl)
      | released => rfl
  have dup : Entails (all_slots C m stakes) (leaving C me ∗ all_slots C m stakes) := by
    rintro v r ⟨k,high,x,y,j,hx,hy⟩
    have lt : me < k := Nat.lt_of_not_ge fun l => by
      have := high _ l; rw [yes] at this; contradiction
    obtain ⟨G,eq⟩ := among (fun t => slot C m t (stakes t)) lt
    rw [yes] at eq
    change _ = leaving C me ∗ G at eq
    rw [eq] at hx
    have cp : Entails (leaving C me) (leaving C me ∗ leaving C me) := by
      rintro v r ⟨o,g,p⟩
      obtain ⟨a,b,j,u,w⟩ := duplicate (C := C) (t := .promises) (i := o.name)
        (x := some (o.futex,.parting)) v r p
      exact ⟨a,b,j,⟨o,g,u⟩,⟨o,g,w⟩⟩
    have l := frame cp (entails_refl (G ∗ supply C .receipts () k))
    rw [sep_assoc] at l
    have init : ((leaving C me ∗ G) ∗ supply C .receipts () k).holds v r := ⟨x,y,j,hx,hy⟩
    rw [sep_assoc] at init
    obtain ⟨a,b,j,ha,hb⟩ := l v r init
    refine ⟨a,b,j,ha,k,high,?_⟩
    rwa [eq,sep_assoc]
  rw [← sep_assoc] at s
  have e : Entails (halves C .stakes stakes ∗ all_slots C m stakes)
      (leaving C me ∗ someA fun st => halves C .stakes st ∗ all_slots C m st) := by
    apply (frame (entails_refl _) dup).then'
    rw [← sep_assoc,sep_comm _ (leaving _ _),sep_assoc]
    exact frame (entails_refl _) (fun _ _ g => ⟨stakes,g⟩)
  dsimp only
  exact Valid.permute (by ac_rfl) (s.map e)

end Ledger
end Rattle.Sep.Adequate
