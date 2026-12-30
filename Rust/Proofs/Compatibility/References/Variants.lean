-- Local: Preserve payloads and discriminants when spilling a Rattle variant.
module

public import Rust.Proofs.Compatibility.References.Niches

@[expose] public section
namespace Rust.References.Write
open Rattle Rattle.Language

def apart (a b : Range) : Bool :=
  decide (a.size = 0 ∨ b.size = 0 ∨ end_of a ≤ b.start ∨ end_of b ≤ a.start)

theorem apart_outside {a b : Range} (sep : apart a b) (i : Nat) (lt : i < b.size) :
    in_range a (b.start + i) = false := by
  unfold apart at sep
  have disjoint := of_decide_eq_true sep
  simp only [end_of] at disjoint
  rw [Bool.eq_false_iff]
  simp [in_range,leb,ltb,Nat.ble_eq,Nat.blt_eq,end_of]
  omega

def fitsFields (s : Shape) (fs : List Field) : Bool :=
  decide ((∀ f ∈ fs, f.offset + f.layout.size ≤ s.size) ∧
    fs.Pairwise (fun a b => apart (field_range a) (field_range b) = true))

/-- A stored tag can occupy padding, including internal padding between
    fields. It must decode to this variant and leave the payload intact. -/
def fitsTag (s : Shape) (k : Nat) (fs : List Field) : Bool :=
  match tag_of_variant s k with
  | some n =>
    decide (end_of s.tag ≤ s.size ∧ n < 256 ^ s.tag.size ∧
      variant_of_tag s n = some k ∧ ∀ f ∈ fs, apart s.tag (field_range f) = true)
  | none => decide (s.untagged = some k → s.tag.size = 0 ∧ variant_of_tag s 0 = some k)

private theorem taggedBytes {r : Range} {i : Nat} {xs rest : Bytes} (lt : i < r.size) :
    overwrite r xs rest (r.start + i) = xs i := by
  have inside : in_range r (r.start + i) = true := by
    simp [in_range,end_of,leb,ltb,Nat.ble_eq,Nat.blt_eq,lt]
  simp [overwrite,inside]

variable {t : Target} {c : Concrete} {s : Shape} {k : Nat} {fs : List Field}

def TagValid (t : Target) (s : Shape) (k : Nat) (fs : List Field) : Prop :=
  fitsTag s k fs = true ∨ (tag_of_variant s k = none ∧ ImpliedTag t s k fs)

theorem payload_roundtrip {vs : Values} {bytes : Bytes}
    (layout : fitsFields s fs) (tag : TagValid t s k fs)
    (fields : ∀ f ∈ fs, RoundTrip f.layout)
    (variant : s.variants[k]? = some fs)
    (enc : encode_variant t c s 0 k vs = some bytes) (nans : Nat) :
    ∃ xs, encode_variant t c s nans k vs = some xs ∧
      ∀ ys : Bytes, (∀ i, i < s.size → ys i = xs i) →
        read_variant s t (from_offset s.tag.start ys) = some k ∧
        decode_fields fs ys = some vs := by
  simp only [fitsFields,decide_eq_true_eq] at layout
  have disjoint : fs.Pairwise Disjoint := layout.2.imp (fun h => apart_outside h)
  simp only [encode_variant,variant,Option.bind_eq_bind,Option.bind_some] at enc ⊢
  obtain ⟨_,encoded,finish⟩ := Option.bind_eq_some_iff.mp enc
  obtain ⟨xs,used,back⟩ := fields_roundtrip fields disjoint encoded nans
  rw [used,Option.bind_some]
  cases h : tag_of_variant s k with
  | some n =>
    have direct : fitsTag s k fs := tag.resolve_right (by simp [h])
    simp only [fitsTag,h,decide_eq_true_eq] at direct
    obtain ⟨fits,bound,select,sep⟩ := direct
    refine ⟨overwrite s.tag (number_bytes t.endianness s.tag.size n .no_provenance) xs,
      rfl,?_⟩
    intro ys agree
    constructor
    · have read := read_number_at t.endianness s.tag.size n .no_provenance bound
        (from_offset s.tag.start ys) (by
          intro i hi
          change s.tag.start + s.tag.size ≤ s.size at fits
          rw [from_offset,agree _ (by omega),taggedBytes hi])
      rw [read_variant,read]; exact select
    · apply back
      intro f mem i hi
      have bound := layout.1 f mem
      rw [agree _ (by omega),overwrite]
      have out : in_range s.tag (f.offset + i) = false := apart_outside (sep f mem) i hi
      rw [out]
  | none =>
    have selected : s.untagged = some k := by
      cases eq : s.untagged <;> simp [h,with_tag,only_if,eq,is_number,eqb] at finish ⊢
      exact finish.1
    refine ⟨xs,by simp [with_tag,only_if,is_number,selected,eqb],?_⟩
    intro ys agree
    have payload : decode_fields fs ys = some vs := by
      apply back
      intro f mem i hi
      have bound := layout.1 f mem
      exact agree _ (by omega)
    refine ⟨?_,payload⟩
    rcases tag with direct | ⟨_,implied⟩
    · simp only [fitsTag,h,decide_eq_true_eq] at direct
      obtain ⟨empty,select⟩ := direct selected
      rw [read_variant,empty]
      exact select
    · exact implied ys vs payload

/-- The aggregate encoding names the stored variant. A tag can be
    separate or implied by the payload for every choice of NaN bits. -/
theorem aggregate_roundtrip
    (check : ∀ i fs, s.variants[i]? = some fs →
      fitsFields s fs ∧ TagValid t s i fs ∧ ∀ f ∈ fs, RoundTrip f.layout) :
    RoundTrip (aggregate_layout t c s) := by
  intro v bytes enc nans
  cases v <;> try contradiction
  case aggregate own i vs =>
    change (cond (same_type own c) (encode_variant t c s 0 i vs) none) = some bytes at enc
    have eq : own = c := by
      by_cases h : own = c
      · exact h
      simp [same_type,h] at enc
    subst own
    simp only [same_type,decide_true,Bool.cond_true] at enc
    cases h : s.variants[i]? with
    | none => simp [encode_variant,h] at enc
    | some fs =>
      obtain ⟨fits,tag,fields⟩ := check i fs h
      obtain ⟨xs,stored,decode⟩ := payload_roundtrip fits tag fields h enc nans
      refine ⟨xs,by simp [aggregate_layout,same_type,stored],?_⟩
      intro ys agree
      obtain ⟨first,more⟩ := decode ys agree
      simp [aggregate_layout,decode_aggregate,first,h,more]

end Rust.References.Write
