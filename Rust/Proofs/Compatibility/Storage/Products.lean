-- Local: Recover field origins by relating Rattle product decoding to a standalone load.
module

public import Rust.Proofs.Compatibility.Storage.Components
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

private theorem number_eq {n : Nat} (order : Endianness)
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
  simp only [pointer_layout,number_eq t.endianness xs ys agree,prov]

theorem ReadsWithin.integer (t : Target) (ty : IntTy)
    : ReadsWithin (int_layout t ty) := by
  intro xs ys agree
  change ∀ i, i < width ty / 8 → xs i = ys i at agree
  simp only [int_layout,number_eq t.endianness xs ys agree]

theorem ReadsWithin.boolean (t : Target) : ReadsWithin (bool_layout t) := by
  intro xs ys agree
  change ∀ i, i < 1 → xs i = ys i at agree
  simp only [bool_layout,number_eq t.endianness xs ys agree]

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
  rw [representation] at decoded
  let bytes := overwrite (range 0 shape.size) xs (fun _ => .uninit)
  change decode_aggregate D.target parent shape bytes =
    some (.aggregate parent 0 (to_values vs)) at decoded
  rw [decode_aggregate] at decoded
  obtain ⟨k,_,rest⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨fs,atIndex,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨values,read,eq⟩ := Option.bind_eq_some_iff.mp rest
  change some (Value.aggregate parent k values) = some (.aggregate parent 0 (to_values vs)) at eq
  cases eq
  cases Option.some.inj (atIndex.symm.trans variant)
  have head := read_field read atField get
  rw [layout] at head
  rw [← head]
  apply locality
  intro i hi
  rw [Write.overwritten hi,from_offset,from_offset]
  exact (Write.overwritten (xs := xs) (size := shape.size) (by omega)).symm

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
