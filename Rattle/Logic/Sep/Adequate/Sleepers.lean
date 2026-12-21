-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Adequate/Sleepers.antt
-- Reference: rattle/logic/sep/src/Proofs/Sleepers.antt
-- A new permanently blocked thread must have executed an untimed wait.
module

public import Rattle.Logic.Sep.Adequate.Visibility

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Trees
  Rattle.Triples

variable {R : Resources.{0}} {L : Logic R} {p : Program} {me : Nat} {f : Fold}

open Machine.Thread
variable {strict : Prop} {w : World} {n : Nat} {F P Q J : Assertion R} {t : Thread}
  {news : News} {a b rest : Plan} {cs : List Caller}

open Rattle.Memory

def Waits : Request → Bool → Prop
  | .wait _ _ b, c => b = c
  | _,_ => False

theorem any_mem {α : Type} {test : α → Bool} {xs : List α}
    : Language.any test xs = true ↔ ∃ x ∈ xs, test x = true := by
  induction xs with
  | nil => simp [Language.any]
  | cons a xs ih => simp [Language.any,ih]

theorem blocked_iff
    : is_blocked w me = true
      ↔ ∃ s ∈ w.sleepers, s.thread = me ∧ s.has_timeout = false := by
  simp [is_blocked,any_mem,eqb]

theorem asleep_iff : is_asleep w me = true ↔ ∃ s ∈ w.sleepers, s.thread = me := by
  simp [is_asleep,any_mem,eqb]

theorem unblocked (h : is_asleep w me = false) : is_blocked w me = false := by
  cases e : is_blocked w me with
  | false => rfl
  | true =>
      obtain ⟨s,m,g,_⟩ := blocked_iff.mp e
      rw [asleep_iff.mpr ⟨s,m,g⟩] at h
      contradiction

theorem subset_eq {a b : List Sleeper} (h : a = b) : ∀ s ∈ b, s ∈ a := by
  subst a; exact fun _ => id

theorem kept {s : Sleeper} {l : List Sleeper} {g : Sleeper → Bool} (h : s ∈ without g l)
    : s ∈ l := by
  induction l with
  | nil => contradiction
  | cons t l ih =>
      rw [without] at h
      cases e : g t <;> rw [e] at h
      · exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right ih)
      · exact List.mem_cons_of_mem t (ih h)

theorem still_asleep {s : Sleeper} {l : List Sleeper} {n : Nat} {pick : Nat → Nat}
    (h : s ∈ left_asleep n pick l)
    : s ∈ l := by
  induction n generalizing l with
  | zero => exact h
  | succ n ih =>
      cases l with
      | nil => exact h
      | cons x xs =>
          rw [left_asleep] at h
          rcases List.mem_append.mp (ih h) with a|a
          · exact List.mem_of_mem_take a
          · exact List.mem_cons_of_mem x (List.mem_of_mem_drop a)

private theorem bound {A B : Type} {a : Result A} {k : A → Result B} {b : B}
    (h : Memory.bind a k = .done b)
    : ∃ x, a = .done x ∧ k x = .done b := by
  cases a with
  | done x => exact ⟨x,rfl,h⟩
  | _ => contradiction

variable {T : Target} {w' : World}

private theorem plain {op : MemoryOp} {c : MemoryChoice op} {x : MemoryAnswer op}
    (ok : perform_plain T me op c w = .done (x,w'))
    : w.sleepers = w'.sleepers := by
  unfold perform_plain at ok
  obtain ⟨r,_,ok⟩ := bound ok
  obtain ⟨a,g,ok⟩ := bound ok
  cases ok
  rfl

private theorem atomic {op : AtomicOp} {p : Pointer} {size age : Nat} {x : Bytes}
    (ok : perform_atomic T me op p size age w = .done (x,w'))
    : w.sleepers = w'.sleepers := by
  unfold perform_atomic at ok
  obtain ⟨_,_,ok⟩ := bound ok
  obtain ⟨_,_,ok⟩ := bound ok
  obtain ⟨f,_,ok⟩ := bound ok
  obtain ⟨_,_,ok⟩ := bound ok
  obtain ⟨_,_,ok⟩ := bound ok
  split at ok
  · obtain ⟨_,g,ok⟩ := bound ok
    cases ok
    rfl
  · obtain ⟨_,_,ok⟩ := bound ok
    obtain ⟨_,g,ok⟩ := bound ok
    obtain ⟨_,_,ok⟩ := bound ok
    obtain ⟨_,_,ok⟩ := bound ok
    cases ok
    rfl

private theorem send {bs : List Buffer} {junk : Nat → Nat} {x : List (List Nat)}
    (ok : send_buffers T me junk bs w = .done (x,w'))
    : w.sleepers = w'.sleepers := by
  induction bs generalizing w x with
  | nil => rw [send_buffers] at ok; cases ok; exact rfl
  | cons b bs ih =>
      rw [send_buffers] at ok
      obtain ⟨⟨_,_⟩,g,ok⟩ := bound ok
      obtain ⟨⟨_,_⟩,h,ok⟩ := bound ok
      cases ok
      exact (plain g).trans (ih h)

private theorem fill {bs : List Buffer} {x : List (List Nat)}
    (ok : fill_buffers T me bs x w = .done w')
    : w.sleepers = w'.sleepers := by
  induction bs generalizing w x with
  | nil =>
      rw [fill_buffers] at ok
      obtain ⟨_,_,ok⟩ := bound ok
      cases ok
      exact rfl
  | cons b bs ih =>
      rw [fill_buffers] at ok
      obtain ⟨_,_,ok⟩ := bound ok
      obtain ⟨_,_,ok⟩ := bound ok
      obtain ⟨⟨_,_⟩,g,ok⟩ := bound ok
      exact (plain g).trans (ih ok)

theorem platform_sleep {f : Option SystemCall} {name : String} {args : List Value}
    {junk : Nat → Nat} {x : OpenCall}
    (ok : start_call T me f name args junk w = .done (x,w'))
    : w.sleepers = w'.sleepers := by
  unfold start_call at ok
  obtain ⟨_,_,ok⟩ := bound ok
  obtain ⟨⟨_,_⟩,g,ok⟩ := bound ok
  obtain ⟨⟨_,_⟩,h,ok⟩ := bound ok
  obtain ⟨_,_,ok⟩ := bound ok
  obtain ⟨⟨_,_⟩,i,ok⟩ := bound ok
  obtain ⟨_,_,ok⟩ := bound ok
  cases ok
  have s := send i
  exact (plain g).trans ((plain h).trans s)

theorem request_sleep {r : Request} {c : RequestChoice r} {x : RequestAnswer r}
    (ok : perform T me r c w = .done (x,w'))
    : ∀ s ∈ w'.sleepers, s ∈ w.sleepers ∨ (s.thread = me ∧ Waits r s.has_timeout) := by
  suffices same : (∀ s ∈ w'.sleepers, s ∈ w.sleepers) ∨ (∀ s ∈ w'.sleepers, s ∈ w.sleepers ∨ (s.thread = me ∧ Waits r s.has_timeout)) by
    exact same.elim (fun h s hs => Or.inl (h s hs)) id
  cases r with
  | plain => exact .inl (subset_eq (plain ok))
  | remap_pages =>
      cases c with
      | none => rw [perform] at ok; cases ok; exact .inl (subset_eq rfl)
      | some =>
          rw [perform] at ok
          obtain ⟨⟨_,_⟩,g,ok⟩ := bound ok
          obtain ⟨⟨_,_⟩,h,ok⟩ := bound ok
          obtain ⟨⟨_,_⟩,i,ok⟩ := bound ok
          obtain ⟨_,_,ok⟩ := bound ok
          obtain ⟨⟨_,_⟩,j,ok⟩ := bound ok
          cases ok
          exact .inl (subset_eq ((plain g).trans ((plain h).trans ((plain i).trans (plain j)))))
  | atomic order op p s =>
      cases order with
      | acquire_release =>
          rw [perform] at ok
          obtain ⟨⟨_,_⟩,g,ok⟩ := bound ok
          cases ok
          exact .inl (subset_eq (atomic g))
      | seq_cst =>
          rw [perform] at ok
          obtain ⟨_,_,ok⟩ := bound ok
          obtain ⟨⟨_,_⟩,g,ok⟩ := bound ok
          cases ok
          have h := atomic g
          simp only [after_seq_cst,before_seq_cst] at h ⊢
          exact .inl (subset_eq h)
  | find_thread_local =>
      rw [perform] at ok
      obtain ⟨_,_,ok⟩ := bound ok
      cases ok
      exact .inl (subset_eq rfl)
  | fence => rw [perform] at ok; cases ok; exact .inl (subset_eq rfl)
  | wait =>
      rw [perform] at ok
      obtain ⟨_,_,ok⟩ := bound ok
      obtain ⟨_,_,ok⟩ := bound ok
      obtain ⟨_,_,ok⟩ := bound ok
      obtain ⟨_,_,ok⟩ := bound ok
      obtain ⟨_,_,ok⟩ := bound ok
      obtain ⟨_,_,ok⟩ := bound ok
      cases ok
      right
      intro s hs
      simp only at hs
      simp only [Bool.cond_eq_ite] at hs
      split at hs
      · rcases List.mem_cons.mp hs with rfl|h
        · exact .inr ⟨rfl,rfl⟩
        · exact .inl h
      · exact .inl hs
  | wake addr count =>
      simp only [perform.eq_def] at ok
      cases ok
      left
      intro s hs
      cases count with
      | none => exact kept hs
      | some =>
          rcases List.mem_append.mp hs with a|a
          · exact kept (still_asleep a)
          · exact kept a
  | await_reply =>
      obtain ⟨_,_⟩ := c
      rw [perform] at ok
      obtain ⟨_,g,ok⟩ := bound ok
      obtain ⟨_,_,ok⟩ := bound ok
      cases ok
      have eq := fill g
      exact .inl (subset_eq eq)

theorem blocked_after {r : Request} {c : RequestChoice r} {x : RequestAnswer r}
    (ok : perform T me r c w = .done (x,w')) (j : Nat) (h : is_blocked w' j = true)
    : is_blocked w j = true ∨ (j = me ∧ Waits r false) := by
  obtain ⟨s,a,rfl,b⟩ := blocked_iff.mp h
  rcases request_sleep ok s a with g | ⟨e,g⟩
  · exact .inl (blocked_iff.mpr ⟨_,g,rfl,b⟩)
  · exact .inr ⟨e,b ▸ g⟩

end Rattle.Sep.Adequate
