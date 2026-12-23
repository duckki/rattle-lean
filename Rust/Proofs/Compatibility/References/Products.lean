-- Local: derive the byte representation of products from the layouts of their fields.
module

public import Rust.Typing.References.Contracts
public import Rust.Proofs.Compatibility.References.Scalars

@[expose] public section
namespace Rust.References.Write
open Rattle Rattle.Language Rattle.Sep.Statements

private theorem fields_typed {D : Declarations} {types : List Concrete}
    {values : List Value} {fs : List Field}
    (typed : ArgumentTypes D types values)
    (layouts : fs.map Field.layout = types.map (layout_for D))
    : ∃ bytes, encode_fields 0 fs (to_values values) = some bytes := by
  induction typed generalizing fs with
  | nil =>
      cases fs <;> simp [encode_fields,to_values] at *
  | cons head _ ih =>
      cases fs with
      | nil => contradiction
      | cons f fs =>
          obtain ⟨first,later⟩ := List.cons.inj layouts
          obtain ⟨_,bytes,enc⟩ := head
          obtain ⟨rest,built⟩ := ih later
          exact ⟨
            overwrite (field_range f) bytes rest,
            by
              simp [encode_fields,to_values,first,enc,built]
          ⟩

/-- Typed arguments encode as a declared variant when its fields have
    the argument layouts and it has a tag or is the untagged variant.
    Reading the stored value back is a separate layout obligation. -/
theorem variant_typed {D : Declarations} {c : Concrete} {shape : Shape} {k : Nat}
    {fs : List Field} {types : List Concrete} {values : List Value}
    (layout : HasLayout D c)
    (representation : layout_for D c = aggregate_layout D.target c shape)
    (variant : shape.variants[k]? = some fs)
    (layouts : fs.map Field.layout = types.map (layout_for D))
    (tag : tag_of_variant shape k ≠ none ∨ shape.untagged = some k)
    (typed : ArgumentTypes D types values)
    : HasType D c (.aggregate c k (to_values values)) := by
  obtain ⟨bytes,enc⟩ := fields_typed typed layouts
  refine ⟨layout,?_⟩
  rw [representation]
  simp only [aggregate_layout,same_type,decide_true,Bool.cond_true,encode_variant,variant,
    enc,Option.bind_eq_bind,Option.bind_some]
  cases h : tag_of_variant shape k with
  | some n => exact ⟨_,rfl⟩
  | none =>
      have untagged := tag.resolve_left (fun ne => ne h)
      exact ⟨bytes,by simp [with_tag,only_if,is_number,untagged,eqb]⟩

/-- This permits padding, reordered fields and zero-sized fields. -/
def Disjoint (a b : Field) : Prop :=
  ∀ i, i < b.layout.size → in_range (field_range a) (b.offset + i) = false

private theorem field_bytes (f : Field) (xs rest : Bytes) (i : Nat)
    (hi : i < f.layout.size)
    : overwrite (field_range f) xs rest (f.offset + i) = xs i := by
  have inside : in_range (field_range f) (f.offset + i) = true := by
    simp [field_range,in_range,range,end_of,leb,ltb,Nat.ble_eq,Nat.blt_eq,hi]
  rw [overwrite,inside]
  simp [field_range,range]

private theorem fields_roundtrip {fs : List Field} {vs : Values} {bytes : Bytes}
    (fields : ∀ f ∈ fs, RoundTrip f.layout) (separate : fs.Pairwise Disjoint)
    (enc : encode_fields 0 fs vs = some bytes) (nans : Nat)
    : ∃ xs,
        encode_fields nans fs vs = some xs
        ∧ ∀ ys : Bytes,
            (∀ f ∈ fs, ∀ i, i < f.layout.size → ys (f.offset + i) = xs (f.offset + i))
            → decode_fields fs ys = some vs := by
  induction fs generalizing vs bytes with
  | nil =>
      cases vs <;> try contradiction
      exact ⟨_,rfl,fun _ _ => rfl⟩
  | cons a fs ih =>
      cases vs with
      | no_values => contradiction
      | next_value v vs =>
          rw [encode_fields,Nat.zero_div] at enc
          obtain ⟨_,head,enc⟩ := Option.bind_eq_some_iff.mp enc
          obtain ⟨_,tail,_⟩ := Option.bind_eq_some_iff.mp enc
          obtain ⟨hx,sep⟩ := List.pairwise_cons.mp separate
          obtain ⟨xs,hxs,decode⟩ := fields a (.head _) v _ head (nans / 256 ^ a.offset)
          obtain ⟨rest,hrest,remaining⟩ :=
            ih (fun f h => fields f (.tail _ h)) sep tail
          refine ⟨overwrite (field_range a) xs rest,?_,?_⟩
          · simp [encode_fields,hxs,hrest]
          intro ys agree
          have first : a.layout.decode (from_offset a.offset ys) = some v := by
            apply decode
            intro i hi
            rw [from_offset,agree a (.head _) i hi,field_bytes _ _ _ _ hi]
          have more : decode_fields fs ys = some vs := by
            apply remaining
            intro b mem i hi
            rw [agree b (.tail _ mem) i hi,overwrite,hx b mem i hi]
          simp [decode_fields,first,more]

/-- An untagged product inherits the round trip of all its components.
    The decoder may see arbitrary bytes before and after the product. -/
theorem product_roundtrip {target : Target} {c : Concrete} {shape : Shape}
    {fs : List Field}
    (variants : shape.variants = [fs]) (tags : shape.tags = [none])
    (untagged : shape.untagged = some 0) (empty : shape.tag.size = 0)
    (fit : ∀ f ∈ fs, f.offset + f.layout.size ≤ shape.size)
    (separate : fs.Pairwise Disjoint) (fields : ∀ f ∈ fs, RoundTrip f.layout)
    : RoundTrip (aggregate_layout target c shape) := by
  intro v bytes enc nans
  cases v <;> try contradiction
  case aggregate ty k vs =>
    change (cond (same_type ty c) (encode_variant target c shape 0 k vs) none) = some bytes at enc
    obtain rfl : ty = c := by
      by_cases ne : ty = c
      · exact ne
      simp [same_type,ne] at enc
    simp only [same_type,decide_true,Bool.cond_true,encode_variant,variants] at enc
    cases k with
    | succ k => simp at enc
    | zero =>
        have atZero : tag_of_variant shape 0 = none := by rw [tag_of_variant,tags]; rfl
        simp [with_tag,atZero,only_if,is_number,untagged] at enc
        obtain ⟨raw,built,same⟩ := fields_roundtrip fields separate enc nans
        refine ⟨raw,?_,?_⟩
        · simp [aggregate_layout,same_type,encode_variant,variants,atZero,built,with_tag,
            only_if,is_number,untagged]
        intro ys agree
        change ∀ i, i < shape.size → ys i = raw i at agree
        have tag : read_variant shape target (from_offset shape.tag.start ys) = some 0 := by
          rw [read_variant,empty]
          change variant_of_tag shape 0 = some 0
          rw [variant_of_tag,tags,untagged]
          rfl
        have values := same ys (by
          intro f mem i hi
          have := fit f mem
          exact agree _ (by omega))
        simp [aggregate_layout,decode_aggregate,tag,variants,values]

end Rust.References.Write
