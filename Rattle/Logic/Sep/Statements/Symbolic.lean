-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From sep/src/Statements/{Symbolic,Rules,Steps}.antt.
module

public import Rattle.Logic.Sep.Statements.Control

@[expose] public section
namespace Rattle.Sep.Statements
open Rattle.Denotation Rattle.Language
variable {D : Declarations} {F : Frame D} {A : Assigned} {l : Locals}
  {x : Nat} {v : Value} {c : Concrete}

def with_types (F : Frame D) (entries : List (Nat × Value)) : Assigned :=
  entries.map fun (x,v) => (x,(local_type F x).getD (.scalar .unit),v)

-- As in Symbolic.antt, read_constant falls through to false. The cut
-- still requires Knows for the actual locals on every arriving edge.
mutual
  def assigns (x : Nat) : Statement → Bool
    | .assign y _ | .vector y _ | .bulk y _ _ | .call y _ _ => x == y
    | .with_storage y _ b => x == y || body_assigns x b
    | .with_witness _ _ _ _ b | .block b | .loop b => body_assigns x b
    | .cond _ t f => body_assigns x t || body_assigns x f
    | .switch _ arms => arms_assign x arms
    | _ => false

  def body_assigns (x : Nat) : Body → Bool
    | .skip => false
    | .seq s rest => assigns x s || body_assigns x rest

  def arms_assign (x : Nat) : Arms → Bool
    | .arm _ b more => body_assigns x b || arms_assign x more
    | .otherwise b => body_assigns x b
end

def untouched_by (stmt : Statement) (A : Assigned) : Assigned :=
  A.filter fun e => !assigns e.1 stmt

def values_in (A wanted : Assigned) := wanted.map fun e => local_value A e.1

def HasValues (A wanted : Assigned) := values_in A wanted = values_in wanted wanted

private theorem agrees_on {B : Assigned} (xs : Assigned)
    (eq : values_in A xs = values_in B xs) (mem : x ∈ xs.map Prod.fst)
    : local_value A x = local_value B x := by
  induction xs with
  | nil => simp at mem
  | cons entry xs ih =>
      simp only [values_in,List.map_cons,List.cons.injEq] at eq
      rcases List.mem_cons.mp mem with rfl | mem
      · exact eq.1
      · exact ih eq.2 mem

theorem Knows.has_values {B : Assigned} (knows : Knows D A l) (eq : HasValues A B)
    : Knows D B l := by
  constructor
  intro x a found
  have mem : x ∈ B.map Prod.fst := by
    clear eq
    induction B with
    | nil => simp [local_value] at found
    | cons entry rest ih =>
        rcases entry with ⟨y,b⟩
        by_cases same : x = y
        · simp [same]
        · apply List.mem_cons.mpr ∘ Or.inr
          exact ih
            (by simpa [local_value,List.lookup,beq_eq_false_iff_ne.mpr same] using found)
  exact knows.each x a ((agrees_on B eq mem).trans found)

-- Use the actual frame to resolve word widths and validate the encoding.
-- Symbolic constants are limited to the scalar types of constant_in.
def constant_in (F : Frame D) (ty : Ty) (bits : Nat) : Option Typed :=
  match ty with
  | .unit
  | .bool
  | .int _
  | .float _
  | .maybe_nan _
  | .usize
  | .isize
  | .raw_pointer => do
      let c ← concrete (context_for F) ty
      let v ← scalar_value (context_for F) ty bits
      pure (c,v)
  | _ => none

def operand_in (F : Frame D) (A : Assigned) : Operand → Option Typed
  | .copy x => local_value A x
  | .constant ty bits => constant_in F ty bits

theorem has_type_iff {ty : Ty} (eq : concrete (context_for F) ty = some c)
    : has_type (context_for F) v ty = true ↔ HasType D c v := by
  simp only [has_type,type_layout,HasType,HasLayout,layout_for,eq]
  change is_some (Language.bind (layout_of D c) _) = true ↔ _
  cases h : layout_of D c with
  | none => simp [Language.bind,is_some]
  | some a =>
      cases e : a.encode 0 v <;> simp [Language.bind,is_some,e]

private theorem constant_reads (ty : Ty) (bits : Nat)
    (h : constant_in F ty bits = some (c,v))
    : scalar_value (context_for F) ty bits = some v ∧ HasType D c v := by
  have both : (do
      let t ← concrete (context_for F) ty
      let r ← scalar_value (context_for F) ty bits
      pure (t,r)) = some (c,v) := by
    cases ty <;> first | exact h | contradiction
  clear h
  cases hc : concrete (context_for F) ty <;>
    cases hv : scalar_value (context_for F) ty bits <;> simp [hc,hv] at both
  obtain ⟨rfl,rfl⟩ := both
  refine ⟨rfl,(has_type_iff hc).mp ?_⟩
  simp only [scalar_value] at hv
  obtain ⟨w,_,hw⟩ := Option.bind_eq_some_iff.mp hv
  cases g : has_type (context_for F) w ty <;> simp [only_if,g] at hw
  exact hw ▸ g

theorem operand_reads (knows : Knows D A l) (src : Operand)
    (code : operand_in F A src = some (c,v))
    : Denotation.read (context_for F) l src = some v ∧ HasType D c v := by
  cases src with
  | copy x => exact knows.each x (c,v) code
  | constant ty bits => exact constant_reads ty bits code

theorem bool_of_type (h : HasType D (.scalar .bool) v) : ∃ b, v = .bool b := by
  obtain ⟨_,bytes,enc⟩ := h
  change (bool_layout D.target).encode 0 v = some bytes at enc
  cases v <;> first | exact ⟨_,rfl⟩ | contradiction

theorem Knows.assign (knows : Knows D A l) (h : HasType D c v)
    : Knows D ((x,(c,v)) :: A) (update l x v) := by
  constructor
  intro y t ht
  by_cases e : y = x
  · subst y
    simp [local_value] at ht
    subst t
    exact ⟨by simp [update,eqb],h⟩
  · have old := knows.each y t (by simpa [local_value,List.lookup,show (y == x) = false from by simp [e]] using ht)
    simpa [update,eqb,Nat.beq_eq,e] using old

theorem write_value (localTy : local_type F x = some c) (h : HasType D c v)
    : write (context_for F) F.locals l x v = some (update l x v) := by
  unfold local_type at localTy
  unfold write
  cases e : F.locals[x]? with
  | none => simp [e] at localTy
  | some ty =>
      simp [e] at localTy
      simp [e,Language.bind,only_if,(has_type_iff (F := F) (ty := ty) localTy).mpr h]

end Rattle.Sep.Statements
