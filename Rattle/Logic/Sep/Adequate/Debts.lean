-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Operations/Ledger.antt
-- Reference: rattle/logic/sep/src/Adequate/Findings.antt
-- The finite receipts behind a blocked wait.
module

public import Rattle.Logic.Sep.Adequate.Accounts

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

theorem archived {os : List Obligation} {o : Obligation} {i : Nat}
    (h : Valid (archive C os ∗ State.entry C .retired i o))
    : o ∈ os := by
  obtain ⟨r,a,b,j,ha,hb⟩ := h
  have ht : (unused C .retired os.length ∗ State.entry C .retired i o).holds _ r :=
    ⟨a,b,j,discard _ _ ha,hb⟩
  have lt := (Ghost.used _ _ ht).choose
  have e : Valid (entries C os ∗ State.entry C .retired i o) := ⟨r,a,b,j,right _ _ ha,hb⟩
  clear ht ha hb
  induction os with
  | nil => contradiction
  | cons x xs ih =>
      obtain ⟨r,a,b,j,ha,hb⟩ := e
      by_cases eq : i = xs.length
      · subst i
        have u
            : (State.entry C .retired xs.length x
                ∗ State.entry C .retired xs.length o).holds
                _ r :=
          ⟨a,b,j,discard _ _ ha,hb⟩
        exact List.mem_cons.mpr (.inl (Ghost.entry_agree _ _ u).choose.symm)
      simp only [List.length_cons] at lt
      exact List.mem_cons_of_mem _ (ih (by omega) ⟨r,a,b,j,right _ _ ha,hb⟩)

theorem outstanding {b : Book} {o : Obligation} {s : Stage}
    (owed : Owed b.debts o) (pay : b.promises o.name = some (o.futex,s)) (firm : IsFirm s)
    (h : Valid (pages C b ∗ F)) (e : Entails F (gone C o))
    : False := by
  obtain ⟨r,a,c,j,u,g⟩ := h
  obtain ⟨choice,q⟩ := e _ _ g
  cases choice with
  | true =>
      obtain ⟨i,x⟩ := q
      have e : Entails (pages C b) (archive C b.retired) :=
        right.then' (right.then' (right.then' (right.then' discard)))
      exact b.absent o (archived (C := C) (i := i) ⟨r,a,c,j,e _ _ u,x⟩) owed
  | false =>
      have eq := promised (o := o) (b := b) (C := C) (F := farewell C o)
        ⟨r,a,c,j,u,q⟩ (entails_refl _)
      rw [pay] at eq
      cases eq
      exact firm

theorem due {b : Book} {f : Futex} (c : Covered b.debts b.promises f)
    : ∃ o : Obligation,
      ∃ s,
        Owed b.debts o
        ∧ b.promises o.name = some (o.futex,s)
        ∧ IsFirm s
        ∧ (∀ other, Precedes f other → Precedes o.futex other)
        ∧ o.futex.credits = f.credits
        ∧ (o.futex.sole = some o.name → f = o.futex) := by
  rcases c with ⟨i,s,h,firm,owed⟩|⟨i,g,h,l,p,q,_⟩
  · exact ⟨⟨i,f⟩,s,owed,h,firm,fun _ => id,rfl,fun _ => rfl⟩
  have owes := b.stands i
  rw [h] at owes
  refine ⟨⟨i,g⟩,.forsaken,owes,h,trivial,?_,p,?_⟩
  · intro other
    change Precedes f other → Precedes g other
    unfold Precedes
    omega
  · intro h'
    change g.sole = some i at h'
    grind

-- Retain the original receipt when adding a credit to the news.
theorem notice {o : Obligation} {os : List Obligation} (mem : o ∈ os)
    (h : Valid (receipts C os ∗ F))
    : o.futex.sole = some o.name
      ∨ ∃ i,
          i < o.futex.credits ∧ Valid (posted C i (.is_kept o) ∗ receipts C os ∗ F) := by
  induction os generalizing F with
  | nil => contradiction
  | cons x xs ih =>
      rw [receipts,sep_assoc] at h
      rw [receipts,sep_assoc (receipt _ _)]
      cases mem with
      | tail _ g =>
          have a : Valid (receipts C xs ∗ receipt C x ∗ F) := Valid.permute (by ac_rfl) h
          rcases ih g a with e|⟨i,l,k⟩
          · exact .inl e
          · exact .inr ⟨i,l,Valid.permute (by ac_rfl) k⟩
      | head =>
          obtain ⟨b,h⟩ := h.extract
          cases b with
          | false => exact .inl h.fact.1
          | true =>
              obtain ⟨i,h⟩ := h.extract
              obtain ⟨l,h⟩ := h.fact
              have dup : Entails (posted C i (.is_kept o))
                  (posted C i (.is_kept o) ∗ receipt C o) :=
                (duplicate (t := .credits) (i := i) (x := some (.is_kept o))).then'
                  (frame (entails_refl _) (fun _ _ g => ⟨true,i,l,g⟩))
              right
              refine ⟨i,l,?_⟩
              rw [← sep_assoc]
              exact h.map dup

theorem paid {b : Book} {o : Obligation} (mem : o ∈ b.paid) (h : Valid (pages C b ∗ F))
    : o.futex.sole = some o.name
      ∨ ∃ i, i < o.futex.credits ∧ Valid (posted C i (.is_kept o) ∗ pages C b ∗ F) := by
  let H := halves C .owed b.debts ∗ halves C .promises b.promises ∗ reported C b.relies b.woken ∗
      someA (halves_from C .promises none) ∗ archive C b.retired
  have e : pages C b = receipts C b.paid ∗ H := by unfold pages H; ac_rfl
  rw [e,sep_assoc] at h
  rw [e,sep_assoc (receipts _ _)]
  exact notice mem h

end Ledger
end Rattle.Sep.Adequate
