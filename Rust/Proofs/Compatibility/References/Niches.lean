-- Local: Infer a variant from the initialized tag bytes of a nested field.
module

public import Rust.Proofs.Compatibility.References.Layout

@[expose] public section
namespace Rust.References.Write
open Rattle Rattle.Language

/-- Decoding the fields of an untagged variant determines its discriminant.
    This is an implication about bytes, independent of the values stored. -/
def ImpliedTag (t : Target) (s : Shape) (k : Nat) (fs : List Field) :=
  ∀ (ys : Bytes) vs, decode_fields fs ys = some vs →
    read_variant s t (from_offset s.tag.start ys) = some k

private theorem member_decodes {fs : List Field} {f : Field} {ys : Bytes} {vs : Values}
    (mem : f ∈ fs) (decoded : decode_fields fs ys = some vs) :
    ∃ v, f.layout.decode (from_offset f.offset ys) = some v := by
  induction fs generalizing vs with
  | nil => contradiction
  | cons a fs ih =>
    rw [decode_fields] at decoded
    obtain ⟨v,h,tail⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨_,more,_⟩ := Option.bind_eq_some_iff.mp tail
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨v,h⟩
    exact ih mem more

private theorem outside_tags {i n : Nat} {tags : List (Option Nat)} {otherwise : Option Nat}
    (miss : some n ∉ tags) : index_of_tag n i tags otherwise = otherwise := by
  induction tags generalizing i with
  | nil => rfl
  | cons t tags ih =>
    simp only [List.mem_cons,not_or] at miss
    have neq : is_number n t = false := by
      cases t with
      | none => rfl
      | some m =>
        have different : m ≠ n := by rintro rfl; exact miss.1 rfl
        simp [is_number,eqb,Bool.eq_false_iff,Nat.beq_eq,different]
    simp [index_of_tag,neq,ih miss.2]

variable {t : Target} {s : Shape} {k off : Nat} {fs : List Field}

/-- Whenever this layout decodes, the same bytes at the given offset
    select the indicated variant of the enclosing type. -/
def Selects (t : Target) (s : Shape) (k off : Nat) (layout : Layout) :=
  ∀ bytes v, layout.decode bytes = some v →
    read_variant s t (from_offset off bytes) = some k

def FieldsSelect (t : Target) (s : Shape) (k off : Nat) (fs : List Field) :=
  ∀ bytes vs, decode_fields fs bytes = some vs →
    read_variant s t (from_offset off bytes) = some k

theorem Selects.boolean (size : s.tag.size = 1)
    (zero : variant_of_tag s 0 = some k) (one : variant_of_tag s 1 = some k) :
    Selects t s k 0 (bool_layout t) := by
  intro bytes v decoded
  have shift : from_offset 0 bytes = bytes := by funext i; simp [from_offset]
  rw [read_variant,shift,size]
  cases h : read_number t.endianness 1 bytes with
  | none => simp [bool_layout,h,Language.bind] at decoded
  | some n =>
    have small : n < 2 := by
      apply Classical.byContradiction; intro invalid
      simp [bool_layout,h,Language.bind,only_if,ltb,Nat.blt_eq,invalid] at decoded
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact zero
    · exact one

theorem Selects.pointer (word : s.tag.size = word_bytes t)
    (defaultTag : s.untagged = some k) (tags : ∀ x ∈ s.tags, x = none ∨ x = some 0) :
    Selects t s k 0 (pointer_layout t 1) := by
  intro bytes v decoded
  have shift : from_offset 0 bytes = bytes := by funext i; simp [from_offset]
  rw [read_variant,shift,word]
  cases h : read_number t.endianness (word_bytes t) bytes with
  | none => simp [pointer_layout,h,Language.bind] at decoded
  | some n =>
    have miss : some n ∉ s.tags := by
      intro mem
      rcases tags _ mem with wrong | eq
      · contradiction
      cases Option.some.inj eq
      simp [pointer_layout,h,Language.bind,only_if,leb] at decoded
    simp [Language.bind,variant_of_tag,outside_tags miss,defaultTag]

theorem Selects.field {f : Field}
    (member : f ∈ fs) (fits : f.offset ≤ off)
    (sel : Selects t s k (off - f.offset) f.layout) : FieldsSelect t s k off fs := by
  intro bytes values decoded
  obtain ⟨v,h⟩ := member_decodes member decoded
  have same : from_offset (off - f.offset) (from_offset f.offset bytes) =
      from_offset off bytes := by
    funext j
    simp [from_offset,← Nat.add_assoc,Nat.add_sub_of_le fits]
  simpa only [same] using sel _ v h

/-- At each inner variant, either its explicit tag selects the outer
    variant, or a field of the decoded payload does. The default branch
    always needs a payload witness. -/
theorem Selects.aggregate {inner : Shape} {c : Concrete}
    (each : ∀ i fs, inner.variants[i]? = some fs →
      (inner.untagged ≠ some i ∧ inner.tag.start = off ∧ inner.tag.size = s.tag.size ∧
        ∀ n, some n ∈ inner.tags → variant_of_tag s n = some k) ∨
      FieldsSelect t s k off fs) :
    Selects t s k off (aggregate_layout t c inner) := by
  intro bytes v read
  simp only [aggregate_layout,decode_aggregate] at read
  obtain ⟨i,tag,tail⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨fs,atIndex,rest⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨values,decoded,_⟩ := Option.bind_eq_some_iff.mp rest
  rcases each i fs atIndex with ⟨explicit,rfl,size,select⟩ | field
  · rw [read_variant,size] at tag
    rw [read_variant]
    cases h : read_number t.endianness s.tag.size (from_offset inner.tag.start bytes) with
    | none => simp [h,Language.bind] at tag
    | some n =>
      apply select n
      apply Classical.byContradiction; intro miss
      simp [h,Language.bind,variant_of_tag,outside_tags miss,explicit] at tag
  · exact field bytes values decoded

end Rust.References.Write
