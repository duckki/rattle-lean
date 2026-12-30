-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rust.Proofs.Compatibility.References.Spec
public import Rattle.Logic.Assertions.Separation

@[expose] public section
namespace Rust.References
open Rattle Rattle.Language Rattle.Denotation Rattle.Assertions Rattle.Triples.State
open Rattle.Sep.Statements

variable {C : Type} {D : Declarations} {F : Frame D} {i : Local} {c : Concrete}
  {p : Pointer} {l : Locals} {place : Place} {path : Borrow.Places.Path} {off : Nat}

/-- Partition contiguous storage without changing either byte values or
    shares. The suffix retains the original allocation's provenance. -/
theorem bytes_append (C : Type) (q : Ownership.Share) (p : Pointer) (m n : Nat)
    (xs : Bytes)
    : bytes_at C q p (m + n) xs
      = bytes_at C q p m xs ∗ bytes_at C q (offset_by p m) n (from_offset m xs) := by
  induction n with
  | zero => exact (sep_emp _).symm
  | succ n ih =>
      change byte_at C q (offset_by p (m+n)) (xs (m+n)) ∗ bytes_at C q p (m+n) xs =
        bytes_at C q p m xs ∗ byte_at C q (offset_by (offset_by p m) n) (xs (m+n)) ∗
          bytes_at C q (offset_by p m) n (from_offset m xs)
      rw [ih,show offset_by (offset_by p m) n = offset_by p (m+n) by
        simp [offset_by,Nat.add_assoc]]
      ac_rfl

theorem Part.whole {exclusive : Bool}
    : Part D (Referent C D c exclusive) c 0 exclusive := by
  intro p
  exact ⟨emp,(sep_emp _).symm⟩

/-- Run the denotation's place continuation at the computed address. -/
structure Located (F : Frame D) (l : Locals) (place : Place) (p : Pointer) (c : Concrete)
    : Prop where
  resolve : ∀ k, with_place (context_for F) l place k = k p c
  align : ∀ a, needed_align place a = a

theorem Projection.locate (h : Projection F i place path c off)
    (ptr : l i = some (.ptr p))
    : Located F l place (offset_by p off) c := by
  induction h with
  | base target =>
      refine ⟨?_,fun _ => rfl⟩
      intro k
      simp [with_place,Denotation.read,ptr,as_pointer,target, Language.bind,offset_by]
  | @member place path parent start tag n shape fields part variants types c _ layout shapeEq fieldsEq partEq typesEq variant ty ih
    =>
      refine ⟨?_,ih.align⟩
      intro k
      rw [with_place,ih.resolve]
      simp only [with_field,with_layout]
      change (match layout_of D parent with | some l => _ | none => _) = _
      unfold HasLayout at layout
      rw [layout]
      simp [context_for,shapeEq,fieldsEq,partEq,typesEq,variant,ty,Language.bind,offset_by,
        Nat.add_assoc]

theorem Projection.relative {start : Nat} (h : Projection F i place path c off)
    (ptr : l i = some (.ptr (offset_by p start)))
    : Located F l place (offset_by p (start + off)) c := by
  have loc := h.locate ptr
  rw [show offset_by (offset_by p start) off = offset_by p (start + off) by
    simp [offset_by,Nat.add_assoc]] at loc
  exact loc

theorem FitsOffset.base {P : Value → Pred C} : FitsOffset D P 0 :=
  fun _ typed _ _ _ => ⟨typed,trivial⟩

end Rust.References
