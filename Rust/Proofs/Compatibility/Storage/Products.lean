-- Local: Recover field origins by relating Rattle product decoding to a standalone load.
module

public import Rust.Proofs.Compatibility.Storage.Components
public import Rust.Proofs.Compatibility.Transfers.Safety
public import Rust.Proofs.Compatibility.References.Products

@[expose] public section
namespace Rust.Storage

open Rattle Rattle.Language Rattle.Sep.Statements Rust.References

/-- A field decoder cannot see padding or neighbouring fields after
    the standalone load replaces the surrounding bytes with uninit. -/
def ReadsWithin (layout : Layout) :=
  ∀ xs ys : Bytes,
    (∀ i, i < layout.size → xs i = ys i) → layout.decode xs = layout.decode ys

private theorem digits_eq {n : Nat} (xs ys : Bytes) (agree : ∀ i, i < n → xs i = ys i)
    : read_digits n xs = read_digits n ys := by
  induction n generalizing xs ys with
  | zero => rfl
  | succ n ih =>
      rw [read_digits,read_digits,agree 0 (by omega),
        ih (fun i => xs (Nat.succ i)) (fun i => ys (Nat.succ i))
          (fun i h => agree _ (Nat.succ_lt_succ h))]

theorem read_number_eq {n : Nat} (order : Endianness)
    (xs ys : Bytes) (agree : ∀ i, i < n → xs i = ys i)
    : read_number order n xs = read_number order n ys := by
  apply digits_eq
  intro i h
  cases order
  · exact agree _ h
  · exact agree (n - 1 - i) (by omega)

theorem ReadsWithin.pointer (t : Target) (low : Nat)
    : ReadsWithin (pointer_layout t low) := by
  let n := word_bytes t
  intro xs ys agree
  change ∀ i, i < n → xs i = ys i at agree
  have positive : 0 < n := by unfold n word_bytes; split <;> decide
  have prov : read_provenance n xs = read_provenance n ys := by
    let first := byte_provenance (ys 0)
    let same := fun (z : Bytes) i => same_provenance (byte_provenance (z i)) first
    have all (m : Nat) (le : m ≤ n) : all_below m (same xs) = all_below m (same ys) := by
      induction m with
      | zero => rfl
      | succ m ih =>
          rw [all_below,all_below,ih (by omega),
            show same xs m = same ys m by simp [same,agree m le]]
    rw [read_provenance,read_provenance,agree 0 positive]
    exact congrArg (fun b => cond b first Provenance.no_provenance)
      (all n (Nat.le_refl n))
  unfold n at agree prov
  simp only [pointer_layout,read_number_eq t.endianness xs ys agree,prov]

theorem ReadsWithin.float (t : Target) (fmt : Ieee.Format) :
    ReadsWithin (float_layout t fmt) := by
  intro xs ys agree
  change ∀ i, i < float_size fmt → xs i = ys i at agree
  simp only [float_layout,read_pattern,read_number_eq t.endianness xs ys agree]

theorem ReadsWithin.integer (t : Target) (ty : IntTy)
    : ReadsWithin (int_layout t ty) := by
  intro xs ys agree
  change ∀ i, i < width ty / 8 → xs i = ys i at agree
  simp only [int_layout,read_number_eq t.endianness xs ys agree]

theorem ReadsWithin.boolean (t : Target) : ReadsWithin (bool_layout t) := by
  intro xs ys agree
  change ∀ i, i < 1 → xs i = ys i at agree
  simp only [bool_layout,read_number_eq t.endianness xs ys agree]

/-- A decoder observes the tag and only the fields in the selected variant. -/
theorem ReadsWithin.aggregate {t : Target} {ty : Concrete} {s : Shape}
    (tag : s.tag.start + s.tag.size ≤ s.size)
    (parts : ∀ (i : Nat) (fs : List Field), s.variants[i]? = some fs →
      ∀ f ∈ fs, f.offset + f.layout.size ≤ s.size ∧ ReadsWithin f.layout) :
    ReadsWithin (aggregate_layout t ty s) := by
  intro xs ys agree
  change ∀ i, i < s.size → xs i = ys i at agree
  have tagEq : read_variant s t (from_offset s.tag.start xs) =
      read_variant s t (from_offset s.tag.start ys) := by
    simp only [read_variant]
    rw [read_number_eq t.endianness (from_offset s.tag.start xs) (from_offset s.tag.start ys)
      (n := s.tag.size) (fun i h => agree (s.tag.start + i) (by omega))]
  change decode_aggregate t ty s xs = decode_aggregate t ty s ys
  simp only [decode_aggregate,tagEq]
  cases read_variant s t (from_offset s.tag.start ys) with
  | none => rfl
  | some i =>
    cases h : s.variants[i]? with
    | none => simp [h]
    | some fs =>
      have fields : decode_fields fs xs = decode_fields fs ys := by
        have all := parts i fs h
        clear h
        induction fs with
        | nil => rfl
        | cons f fs ih =>
          obtain ⟨fits,locality⟩ := all f (by simp)
          rw [decode_fields,decode_fields,locality (from_offset f.offset xs) (from_offset f.offset ys)
            (fun j hj => agree (f.offset + j) (by omega)),ih (fun a ha => all a (by simp [ha]))]
      simp [h,fields]

variable {D : Declarations} {c parent : Concrete} {n : Nat} {types : List Concrete}
  {vs : List Value} {v : Value} {fields : List Field} {part : Field}

private theorem typed_field (typed : ArgumentTypes D types vs)
    (get : types[n]? = some c) (value : vs[n]? = some v)
    : HasType D c v := by
  induction typed generalizing n with
  | nil => simp at get
  | cons hv _ ih =>
      cases n with
      | zero =>
          cases Option.some.inj get
          cases Option.some.inj value
          exact hv
      | succ n => exact ih get value

private theorem read_field {xs : Bytes}
    (decoded : decode_fields fields xs = some (to_values vs))
    (atField : fields[n]? = some part) (get : vs[n]? = some v)
    : part.layout.decode (from_offset part.offset xs) = some v := by
  induction fields generalizing n vs with
  | nil => simp at atField
  | cons f fs ih =>
      rw [decode_fields] at decoded
      obtain ⟨head,first,rest⟩ := Option.bind_eq_some_iff.mp decoded
      obtain ⟨tail,more,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases vs with
      | nil => contradiction
      | cons x vs =>
          change some (Values.next_value head tail) = some (Values.next_value x (to_values vs)) at eq
          cases eq
          cases n with
          | zero =>
              cases Option.some.inj atField
              cases Option.some.inj get
              exact first
          | succ n => exact ih more atField get

private theorem component {tag : Nat} {shape : Shape} {xs : Bytes}
    (representation : layout_for D parent = aggregate_layout D.target parent shape)
    (variant : shape.variants[tag]? = some fields) (atField : fields[n]? = some part)
    (layout : part.layout = layout_for D c)
    (fits : part.offset + (layout_for D c).size ≤ shape.size)
    (locality : ReadsWithin (layout_for D c))
    (get : vs[n]? = some v)
    (decoded : (layout_for D parent).decode
      (overwrite (range 0 (layout_for D parent).size) xs (fun _ => .uninit)) =
      some (.aggregate parent tag (to_values vs))) :
    (layout_for D c).decode (overwrite (range 0 (layout_for D c).size)
      (from_offset part.offset xs) (fun _ => .uninit)) = some v := by
  rw [representation] at decoded
  let bytes := overwrite (range 0 shape.size) xs (fun _ => .uninit)
  change decode_aggregate D.target parent shape bytes =
    some (.aggregate parent tag (to_values vs)) at decoded
  rw [decode_aggregate] at decoded
  obtain ⟨k,_,rest⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨fs,atIndex,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨values,read,eq⟩ := Option.bind_eq_some_iff.mp rest
  change some (Value.aggregate parent k values) = some (.aggregate parent tag (to_values vs)) at eq
  cases eq
  cases Option.some.inj (atIndex.symm.trans variant)
  have head := read_field read atField get
  rw [layout] at head
  rw [← head]
  apply locality
  intro i hi
  rw [Write.overwritten hi,from_offset,from_offset]
  exact (Write.overwritten (xs := xs) (size := shape.size) (by omega)).symm

/-- Decoding a product identifies the precise component values. The
    subrange load sees the same bytes, regardless of padding or field order. -/
theorem PartOf.product {shape : Shape} {os : List Origin} {o : Origin}
    (representation : layout_for D parent = aggregate_layout D.target parent shape)
    (variant : shape.variants[0]? = some fields) (atField : fields[n]? = some part)
    (ty : types[n]? = some c) (source : os[n]? = some o)
    (layout : part.layout = layout_for D c)
    (fits : part.offset + (layout_for D c).size ≤ shape.size)
    (align : ∀ a, a % shape.align = 0 → (a + part.offset) % (layout_for D c).align = 0)
    (locality : ReadsWithin (layout_for D c))
    : PartOf D parent (.product D parent types os) part.offset c o := by
  constructor
  · rw [representation]; exact fits
  · rw [representation]; exact align
  rintro base xs ⟨v,decoded,_,vs,rfl,typed,actual⟩
  obtain ⟨w,get,h⟩ := actual n o source
  refine ⟨w,?_,typed_field typed ty get,h⟩
  exact component representation variant atField layout fits locality get decoded

private theorem values_id (vs : Values) : to_values (from_values vs) = vs := by
  cases vs with
  | no_values => rfl
  | next_value _ tail => simp only [from_values,to_values,values_id tail]

/-- Reading a field of a sum requires evidence that the stored bytes
    decoded to the very variant used to compute the field offset. -/
theorem PartOf.selected {shape : Shape} {k}
    (representation : layout_of D parent = some (aggregate_layout D.target parent shape))
    (variant : shape.variants[k]? = some fields) (atField : fields[n]? = some part)
    (child : layout_of D c = some part.layout)
    (fits : part.offset + (layout_for D c).size ≤ shape.size)
    (align : ∀ a, a % shape.align = 0 → (a + part.offset) % (layout_for D c).align = 0)
    (locality : ReadsWithin (layout_for D c)) :
    PartOf D parent (.selected k) part.offset c .value ∧
      ExactPartFrom D parent (.selected k) part.offset c [(k,n)] := by
  have rep : layout_for D parent = aggregate_layout D.target parent shape := by
    simp [layout_for,representation]
  have precise : ExactPartFrom D parent (.selected k) part.offset c [(k,n)] := by
    rintro _ v ⟨_,bytes,enc⟩ seen
    obtain ⟨owner,vs,rfl⟩ := Origin.tagged_iff.mp seen
    simp only [rep,aggregate_layout] at enc
    by_cases same : owner = parent
    · subst owner
      simp only [same_type,decide_true,Bool.cond_true,encode_variant,variant] at enc
      obtain ⟨_,eq,more⟩ := Option.bind_eq_some_iff.mp enc
      cases Option.some.inj eq
      obtain ⟨data,good,_⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨w,idx,encoded⟩ := Transfers.encoded_field atField good
      have hw : HasType D c w := by simpa [HasType,HasLayout,layout_for,child] using encoded
      refine ⟨w,hw,fun path => by simp [Linear.follow,idx],?_,?_,?_⟩
      · rw [rep]; exact fits
      · rw [rep]; exact align
      rintro base xs ⟨v,decoded,_,value⟩
      change v = .aggregate parent k vs at value
      subst v
      refine ⟨w,component rep variant atField (by simp [layout_for,child]) fits locality idx ?_,hw,rfl⟩
      rwa [values_id]
    · simp [same_type,same] at enc
  refine ⟨⟨?_,?_,?_⟩,precise⟩
  · rw [rep]; exact fits
  · rw [rep]; exact align
  rintro base xs ⟨v,read,typed,seen⟩
  obtain ⟨w,_,_,bytes⟩ := precise base v typed seen
  obtain ⟨u,dec,ty,_⟩ := bytes.decode base xs ⟨v,read,typed,rfl⟩
  exact ⟨u,dec,ty,trivial⟩

/-- The decoding of a field agrees with the corresponding extraction
    from the entire product when the stored value is known. -/
theorem ExactPart.field {shape : Shape}
    (representation : layout_of D parent = some (aggregate_layout D.target parent shape))
    (variant : shape.variants = [fields]) (atField : fields[n]? = some part)
    (child : layout_of D c = some part.layout)
    (fits : part.offset + (layout_for D c).size ≤ shape.size)
    (align : ∀ a, a % shape.align = 0 → (a + part.offset) % (layout_for D c).align = 0)
    (locality : ReadsWithin (layout_for D c)) :
    ExactPart D parent part.offset c [(0,n)] := by
  have rep : layout_for D parent = aggregate_layout D.target parent shape := by
    simp [layout_for,representation]
  intro v typed
  obtain ⟨vs,w,rfl,get,hw⟩ := Transfers.field_value
    (c := c) ⟨shape,fields,part,representation,variant,atField,child⟩ typed
  refine ⟨w,hw,fun path => by simp [Linear.follow,get],?_,?_,?_⟩
  · rw [rep]; exact fits
  · rw [rep]; exact align
  rintro base xs ⟨v,decoded,_,same⟩
  change v = .aggregate parent 0 vs at same
  subst v
  refine ⟨w,component (tag := 0) rep (by rw [variant];rfl) atField (by simp [layout_for,child])
    fits locality get ?_,hw,rfl⟩
  rwa [values_id]

/-- A plain initialized product already supplies the types of its components.
    No independent assumption about the bytes of a field is needed. -/
theorem PartOf.byValue {shape : Shape}
    (representation : layout_of D parent = some (aggregate_layout D.target parent shape))
    (variant : shape.variants = [fields]) (atField : fields[n]? = some part)
    (child : layout_of D c = some part.layout)
    (fits : part.offset + (layout_for D c).size ≤ shape.size)
    (align : ∀ a, a % shape.align = 0 → (a + part.offset) % (layout_for D c).align = 0)
    (locality : ReadsWithin (layout_for D c)) :
    PartOf D parent .value part.offset c .value := by
  have rep : layout_for D parent = aggregate_layout D.target parent shape := by
    simp [layout_for,representation]
  constructor
  · rw [rep]; exact fits
  · rw [rep]; exact align
  rintro base xs ⟨v,decoded,typed,_⟩
  obtain ⟨vs,w,rfl,get,hw⟩ := Transfers.field_value
    (c := c) ⟨shape,fields,part,representation,variant,atField,child⟩ typed
  refine ⟨w,component (tag := 0) rep (by rw [variant];rfl) atField (by simp [layout_for,child])
    fits locality get ?_,hw,trivial⟩
  rwa [values_id]

end Rust.Storage

namespace Rust.References.Write
open Rattle Rattle.Language

theorem bool_roundtrip (target : Target) : RoundTrip (bool_layout target) := by
  intro v bytes enc nans
  cases v <;> try contradiction
  case bool b =>
    refine ⟨_,rfl,?_⟩
    intro ys agree
    rw [Rust.Storage.ReadsWithin.boolean target ys _ agree]
    simp only [bool_layout]
    cases target.endianness <;> cases b <;> rfl

end Rust.References.Write
