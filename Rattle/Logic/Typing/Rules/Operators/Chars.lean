-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From typing/src/Rules/Operators/Chars.antt, types/src/Builtin/Chars.antt
-- and ownership/src/{Builtin,Model}.antt. Like Scalar, Character below
-- gives the interpretation of the built-in ownership assertion.
module

public import Rattle.Logic.Typing.Rules.Control

@[expose] public section
namespace Rattle.Ownership

def IsChar (n : Nat) := n < 0x110000 ∧ (0xd800 ≤ n → 0xe000 ≤ n)

end Rattle.Ownership

namespace Rattle.Typing.Rules
open Rattle.Assertions Rattle.Language Rattle.Ownership Rattle.Sep.Statements
variable {D : Declarations} {R : Resources.{0}} {S : Setting R}
  {X : Typing D R} {g : Assigned × Position R}

def IsCharModel (m : Model) (r : Value) := scalar_model r = m ∧ IsChar (number_of m)
def Character (m : Model) (r : Value) : Assertion R := given (IsCharModel m r) emp

theorem char_in (m : Model) (r : Value) (h : IsCharModel m r)
    : Entails (emp (R := R)) (Character m r) :=
  fun _ _ p => ⟨h,p⟩

theorem char_out (m : Model) (r : Value)
    : Entails (Character (R := R) m r) (given (IsCharModel m r) emp) :=
  entails_refl _

variable (Γ : Context S) (r : Value)

theorem char_as_number (ty : Ty) (v : Later)
    (next : Derivation X (with_operand (Scalar ty) r v Γ) g)
    : Derivation X (with_operand Character r v Γ) g := by
  refine by_coerce (Γ := with_operand Character r v Γ) (T := Character) (U := Scalar ty) (rest := Γ.operands) (v := v) (r := r) rfl ?_ next
  exact fun _ _ _ _ ⟨h,p⟩ => ⟨h.1.symm,p⟩

-- Retain the model equality on the operand while using a copy in the facts.
private theorem refine_top (laws : Holders.Rules S) (ty : Ty) (v : Later)
    (U : Model → Value → Assertion R) (Kept : Ends → Prop)
    (refineValue
      : ∀ m,
          m = scalar_model r
          → Entails (S.observed (fun π => Γ.Facts π ∧ v π = m)) (U m r ∗ S.observed Kept))
    (next : Derivation X (with_operand U r v {Γ with Facts := Kept}) g)
    : Derivation X (with_operand (Scalar ty) r v Γ) g := by
  have convert : Entails
      (valued S (fun m => Scalar ty m r) v ∗ S.observed Γ.Facts)
      (valued S (fun m => U m r) v ∗ S.observed Kept) := by
    rintro u z ⟨a,b,j,⟨m,x,y,k,⟨eq,_⟩,same⟩,facts⟩
    let E := ends_as S v fun _ => m
    have pair := laws.both (p := Γ.Facts) (q := fun π => v π = m)
      (r := fun π => Γ.Facts π ∧ v π = m) (fun _ a d => ⟨a,d⟩)
    have build : Entails (E ∗ S.observed Γ.Facts)
        ((U m r ∗ E) ∗ S.observed Kept) := by
      apply (frame (laws.copy _) (entails_refl _)).then'
      rw [sep_assoc]
      apply (frame (entails_refl E)
        ((Holders.same (sep_comm _ _)).then' (pair.then' (refineValue m eq)))).then'
      exact Holders.same (by ac_rfl)
    obtain ⟨i,d,h,w,q⟩ := build u z ⟨a,b,j,E.mono (fun _ => id) (R.comm k) same,facts⟩
    exact ⟨i,d,h,⟨m,w⟩,q⟩
  apply going_on next
  intro ended
  apply frame (entails_refl _)
  apply frame (entails_refl _)
  simp only [besides_variables,held,with_operand,with_operands,operands]
  exact (Holders.interchange.then'
          ((frame convert (entails_refl _)).then' Holders.interchange))

theorem number_as_char (laws : Holders.Rules S)
    (possible : ∀ P, Entails (S.observed P) (given (∃ π, P π) emp))
    (ty : Ty) (v : Later) (Kept : Ends → Prop)
    (shows : ∀ π, Γ.Facts π → IsChar (number_of (v π)) ∧ Kept π)
    (next : Derivation X (with_operand Character r v {Γ with Facts := Kept}) g)
    : Derivation X (with_operand (Scalar ty) r v Γ) g := by
  apply refine_top Γ r laws ty v Character Kept _ next
  intro m eq
  let both := fun π => Γ.Facts π ∧ v π = m
  have keep : Entails (S.observed both) (S.observed Kept) :=
    Holders.observation laws (fun π h => (shows π h.1).2)
  rintro u z h
  obtain ⟨⟨π,facts,same⟩,_⟩ := possible both u z h
  have valid : IsChar (number_of m) := same ▸ (shows π facts).1
  exact ⟨_,z,R.comm (R.right_unit _),char_in m r ⟨eq.symm,valid⟩ _ _ trivial,keep _ _ h⟩

private theorem byte_range (typed : HasType D (.scalar (.int .u8)) r)
    : number_of (scalar_model r) < 256 := by
  obtain ⟨_,bytes,enc⟩ := typed
  change (int_layout D.target .u8).encode 0 r = some bytes at enc
  cases r <;> try contradiction
  case int ty n =>
    simp [int_layout,only_if] at enc
    have valid : fits .u8 n = true := enc.1.2
    cases n with
    | pos k =>
        change (Nat.ble 0 k && Nat.ble k 255) = true at valid
        exact Nat.lt_succ_of_le (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp valid).2)
    | negsuc => exact Nat.zero_lt_succ _

theorem knowing_a_byte (laws : Holders.Rules S) {A : Assigned} {position : Position R}
    (v : Later) (source : Operand)
    (code : operand_in X.frame A source = some (.scalar (.int .u8),r))
    (next
      : Derivation X
          (with_fact (fun π => number_of (v π) < 256)
            (with_operand (Scalar (.int .u8)) r v Γ))
          (A,position))
    : Derivation X (with_operand (Scalar (.int .u8)) r v Γ) (A,position) := by
  constructor
  intro ended
  apply typing_operand (Y := activation S X) source code
  intro typed
  let kept := fun π => Γ.Facts π ∧ number_of (v π) < 256
  apply (refine_top Γ r laws (.int .u8) v (Scalar (.int .u8)) kept _ next).it ended
  intro m eq
  rw [← emp_sep (S.observed _)]
  apply frame _ (Holders.observation laws _)
  · exact fun _ _ p => ⟨eq,p⟩
  · exact fun π h => ⟨h.1,by rw [h.2,eq]; exact byte_range r typed⟩

end Rattle.Typing.Rules
