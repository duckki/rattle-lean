-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Recording debt retirement, as in sep/src/Operations/Ledger.antt.
module

public import Rattle.Logic.Sep.Adequate.State
public import Rattle.Logic.Sep.Adequate.Excuses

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

theorem right {P Q : Assertion R} : Entails (P ∗ Q) Q := by
  rw [sep_comm]; exact discard

theorem var_agree {t : Table} {i : Nat} {a b : Share} {x y : payload C t}
    : Entails (var C t i a x ∗ var C t i b y) (given (x = y ∧ a ≠ .whole) emp) := by
  apply Ghost.agree (j := i) (k := 0) (l := 0) (q := b) <;> simp

theorem half_agree {t : Table} {i : Nat} {a : Share} {x : payload C t}
    {f : Nat → payload C t}
    : Entails (var C t i a x ∗ halves C t f) (given (x = f i ∧ a ≠ .whole) emp) := by
  unfold var Ghost.var Ghost.named
  apply Ghost.agree (j := i) (k := 0) (l := 0) <;> first | rfl | simp

def share (C : Type) (t : Table) (i : Nat) (x : payload C t) :=
  someA fun q => var C t i q x

theorem duplicate {t : Table} {i} {x : payload C t}
    : Entails (share C t i x) (share C t i x ∗ share C t i x) := by
  rintro v r ⟨q,h⟩
  have cut : Entails (var C t i q x)
      (var C t i (.half q) x ∗ var C t i (.half q) x) := by
    apply Ghost.split
    intro j _ _
    by_cases e : j = i
    · simp [e]; exact .in_halves _ _
    · simp [e]; exact .to_first _
  obtain ⟨a,b,j,p,s⟩ := cut v r h
  exact ⟨a,b,j,⟨_,p⟩,⟨_,s⟩⟩

theorem twice_gone {o} : Entails (gone C o) (gone C o ∗ gone C o) := by
  rintro v r ⟨b,h⟩
  cases b with
  | false =>
      obtain ⟨a,b,j,p,s⟩ := duplicate (C := C) (t := .promises) (i := o.name)
        (x := some (o.futex,.parting)) v r h
      exact ⟨a,b,j,⟨false,p⟩,⟨false,s⟩⟩
  | true =>
      obtain ⟨i,h⟩ := h
      obtain ⟨a,b,j,p,s⟩ := Ghost.twice (F := schema C) (i := .retired) i o v r h
      exact ⟨a,b,j,⟨true,i,p⟩,⟨true,i,s⟩⟩

theorem twice_reached (z : Milestone)
    : Entails (reached M z) (reached M z ∗ reached M z) := by
  cases z with
  | is_kept => exact twice_gone
  | is_visible k =>
      cases k with
      | zero => rw [reached,visible,sep_emp]; exact entails_refl _
      | succ =>
          rintro v r ⟨i,g,h⟩
          obtain ⟨a,b,j,p,s⟩ :=
            duplicate (C := C) (t := .horizons) (i := i) (x := true) v r h
          exact ⟨a,b,j,⟨i,g,p⟩,⟨i,g,s⟩⟩
  | is_noticed i m => exact duplicate (t := .credits) (i := i) (x := some m)
  | are_joined => exact duplicate (t := .closing) (i := 0) (x := true)
  | is_leaving t =>
      rintro v r ⟨o,e,h⟩
      obtain ⟨a,b,j,p,s⟩ := duplicate (C := C) (t := .promises) (i := o.name)
        (x := some (o.futex,.parting)) v r h
      exact ⟨a,b,j,⟨o,e,p⟩,⟨o,e,s⟩⟩
  | no_milestone => exact fun _ _ h => False.elim h

theorem twice_heard (news : News)
    : Entails (heard M news) (heard M news ∗ heard M news) := by
  induction news with
  | nil => rw [heard,sep_emp]; exact entails_refl _
  | cons z rest ih =>
      rw [heard]
      apply (frame (twice_reached z) ih).then'
      have e : (reached M z ∗ reached M z) ∗ heard M rest ∗ heard M rest =
          (reached M z ∗ heard M rest) ∗ reached M z ∗ heard M rest := by ac_rfl
      rw [e]
      exact entails_refl _

theorem tells {news : News} {z} (h : z ∈ news)
    : Entails (heard L news) (reached L z) := by
  induction news with
  | nil => contradiction
  | cons z rest ih =>
      cases h with
      | head => exact discard
      | tail _ h => exact right.then' (ih h)

theorem spent_once {news : News} {i : Nat} {a b}
    (h : Valid (heard M news ∗ F))
    (ha : .is_noticed i a ∈ news) (hb : .is_noticed i b ∈ news)
    : a = b := by
  have x : Valid ((posted C i a ∗ posted C i b) ∗ F) :=
    (h.map (twice_heard news)).map (frame (tells (L := M) ha) (tells (L := M) hb))
  obtain ⟨_,_,_,_,⟨r,s,j,⟨q,hq⟩,⟨u,hu⟩⟩,_⟩ := x
  exact Option.some.inj (var_agree (C := C) (t := .credits) (i := i) (a := q) (b := u)
    (x := some a) (y := some b) _ _ ⟨r,s,j,hq,hu⟩).choose.1

def retire (b : Book) (o : Obligation) (h : ¬ Owed b.debts o) : Book :=
  {
    b with
      retired := o :: b.retired
      absent := by
        intro p mem
        rcases List.mem_cons.mp mem with rfl|g
        · exact h
        · exact b.absent p g
  }

theorem record {o : Obligation} {b : Book} (absent : ¬ Owed b.debts o)
    (h : Valid (pages C b ∗ F))
    : Valid (gone C o ∗ someA (pages C) ∗ F) := by
  let b' := retire b o absent
  let H := halves C .owed b.debts ∗ halves C .promises b.promises ∗
    reported C b.relies b.woken ∗ someA (halves_from C .promises none) ∗ receipts C b.paid
  have z : Valid (unused C .retired b.retired.length ∗ entries C b.retired ∗ H ∗ F) := by
    unfold pages archive at h
    unfold H
    exact Valid.permute (by ac_rfl) h
  have a := z.update (Ghost.add _ o)
  rw [sep_assoc] at a
  have u := a.map (Ghost.twice _ _)
  have k : Valid ((State.entry C .retired b.retired.length o ∗ pages C b') ∗ F) := by
    unfold pages archive
    simp only [b',retire,entries,List.length_cons,H,State.entry,unused] at *
    exact Valid.permute (by ac_rfl) u
  rw [← sep_assoc]
  exact k.map (frame (fun _ _ g => ⟨true,_,g⟩) (fun _ _ g => ⟨b',g⟩))

end Ledger
end Rattle.Sep.Adequate
