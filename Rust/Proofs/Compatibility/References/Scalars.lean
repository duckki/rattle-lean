-- Local: scalar stack spills preserve integer and floating-point bits and pointer provenance in both byte orders.
module

public import Rust.Logic.Typing.References.Types

@[expose] public section
namespace Rust.References.Write
open Rattle Rattle.Language Rattle.Sep.Statements

private theorem read_prefix (size n : Nat) (prov : Provenance) (xs : Bytes)
    (bound : n < 256 ^ size) (same : ∀ i, i < size → xs i = digits n prov i)
    : read_digits size xs = some n := by
  induction size generalizing xs n with
  | zero =>
      have : n = 0 := by simpa using bound
      subst n
      rfl
  | succ size ih =>
      rw [Nat.pow_succ] at bound
      have smaller : n / 256 < 256 ^ size := (Nat.div_lt_iff_lt_mul (by decide)).mpr bound
      have more := ih (n / 256) (fun i => xs (i+1)) smaller
        (fun i h => same (i+1) (Nat.succ_lt_succ h))
      rw [read_digits,same 0 (by omega),digits,byte_number,more]
      simp [Nat.mod_add_div]

theorem overwritten {xs ys : Bytes} {size i : Nat} (hi : i < size)
    : overwrite (range 0 size) xs ys i = xs i := by
  have inside : in_range (range 0 size) i = true := by
    simp [in_range,range,end_of,leb,ltb,Nat.ble_eq,Nat.blt_eq,hi]
  simp [overwrite,inside,show (range 0 size).start = 0 by rfl]

theorem RoundTrip.storable {D : Declarations} {c : Concrete}
    (ok : RoundTrip (layout_for D c))
    : Storable D c := by
  intro v h nans
  obtain ⟨bytes,enc⟩ := h.2
  obtain ⟨xs,encoded,decode⟩ := ok v bytes enc nans
  exact ⟨xs,encoded,v,decode _ (fun _ => overwritten),h⟩

theorem read_number_at (order : Endianness) (size n : Nat) (prov : Provenance)
    (bound : n < 256 ^ size) (xs : Bytes)
    (agree : ∀ i, i < size → xs i = number_bytes order size n prov i)
    : read_number order size xs = some n := by
  apply read_prefix size n prov _ bound
  intro i hi
  cases order with
  | little_endian => exact agree _ hi
  | big_endian =>
      have eq : size - 1 - (size - 1 - i) = i := by omega
      simp [in_order,agree (size - 1 - i) (by omega),number_bytes,eq]

theorem stored_number (order : Endianness) (size n : Nat) (prov : Provenance)
    (bound : n < 256 ^ size)
    : read_number order size
        (overwrite (range 0 size) (number_bytes order size n prov) (fun _ => .uninit))
      = some n :=
  read_number_at order size n prov bound _ (fun _ => overwritten)

private theorem bits_fit (ty : IntTy) (z : Integers.ℤ) (fit : fits ty z)
    : to_bits ty z < 2 ^ width ty ∧ from_bits ty (to_bits ty z) = z := by
  cases z with
  | pos n =>
      have bound : n < 2 ^ width ty := by
        cases ty <;> simp [fits,max_value,is_signed,width,Integers.leb_ℤ,
          Integers.positive_part,Integers.negative_part,leb] at fit ⊢ <;> omega
      have bits : to_bits ty (.pos n) = n := Nat.mod_eq_of_lt bound
      rw [bits,from_bits,fit]
      exact ⟨bound,rfl⟩
  | negsuc n =>
      have small : n < 2 ^ width ty := by
        cases ty <;> simp [fits,min_value,is_signed,width,Integers.negative,Integers.leb_ℤ,
          Integers.positive_part,Integers.negative_part,leb] at fit ⊢ <;> omega
      have bits : to_bits ty (.negsuc n) = 2 ^ width ty - (n+1) := by
        simp [to_bits,Integers.modulo,Nat.mod_eq_of_lt small]
      have high : fits ty (.pos (2 ^ width ty - (n+1))) = false := by
        cases ty <;> simp [fits,min_value,max_value,is_signed,width,Integers.negative,
          Integers.leb_ℤ,Integers.positive_part,Integers.negative_part,leb] at fit ⊢ <;> rw [← Bool.not_eq_true, Nat.ble_eq] <;> omega
      rw [bits,from_bits,high]
      have lt : 2 ^ width ty - (n+1) < 2 ^ width ty := by omega
      refine ⟨lt,?_⟩
      simp [Integers.difference,leb,Nat.not_le.mpr lt]
      omega

theorem integer_roundtrip (target : Target) (ty : IntTy)
    : RoundTrip (int_layout target ty) := by
  intro v bytes enc nans
  cases v <;> try contradiction
  case int own z =>
    change only_if (eqb_IntTy own ty && fits ty z) _ = some bytes at enc
    have ok : (eqb_IntTy own ty && fits ty z) = true := by
      cases h : eqb_IntTy own ty && fits ty z <;> simp [h,only_if] at enc ⊢
    obtain ⟨eq,fit⟩ := Bool.and_eq_true_iff.mp ok
    obtain rfl : own = ty := by cases ty <;> cases own <;> first | rfl | contradiction
    obtain ⟨bound,back⟩ := bits_fit own z fit
    have size : 2 ^ width own = 256 ^ (width own / 8) := by cases own <;> rfl
    let xs := number_bytes target.endianness (width own / 8) (to_bits own z) .no_provenance
    refine ⟨xs,?_,?_⟩
    · change only_if (eqb_IntTy own own && fits own z) _ = _
      rw [ok]; rfl
    · intro actual agree
      change Language.bind (read_number target.endianness (width own / 8) actual)
        (fun b => some (Value.int own (from_bits own b))) = _
      rw [read_number_at _ (width own / 8) (to_bits own z) .no_provenance
        (size ▸ bound) actual agree]
      simp [Language.bind,back]

/-- A Rattle float stores its exact bit pattern, including a NaN payload.
    Reading the same bytes recovers that pattern in either byte order. -/
theorem float_roundtrip (target : Target) (fmt : Ieee.Format) :
    RoundTrip (float_layout target fmt) := by
  intro v bytes enc nans
  cases v <;> try contradiction
  case float own bits =>
    have same : own = fmt := by
      cases own <;> cases fmt <;> first | rfl | contradiction
    subst own
    have ok : is_pattern fmt bits = true := by
      cases h : is_pattern fmt bits
      · simp [float_layout,pattern_bytes,only_if,h] at enc
      · rfl
    have bound : bits < 256 ^ float_size fmt := by
      exact Nat.ble_eq.mp ok
    let xs := number_bytes target.endianness (float_size fmt) bits .no_provenance
    refine ⟨bytes,enc,?_⟩
    have eq : bytes = xs := by
      have sameFormat : eqb_Format fmt fmt = true := by cases fmt <;> rfl
      simpa [float_layout,sameFormat,pattern_bytes,only_if,ok,xs] using enc.symm
    subst bytes
    intro actual agree
    change Language.bind (read_number target.endianness (float_size fmt) actual)
      (fun b => some (Value.float fmt b)) = _
    rw [read_number_at _ (float_size fmt) bits .no_provenance bound actual agree]
    rfl

theorem unsigned_roundtrip (target : Target) (ty : IntTy)
    (_unsigned : is_signed ty = false)
    : RoundTrip (int_layout target ty) :=
  integer_roundtrip target ty

theorem u32_storable {D : Declarations} : Storable D (.scalar (.int .u32)) :=
  RoundTrip.storable (unsigned_roundtrip D.target .u32 rfl)

theorem usize_roundtrip (target : Target)
    : RoundTrip (int_layout target (unsigned_word target)) :=
  unsigned_roundtrip target _ (by unfold unsigned_word; split <;> rfl)

private theorem provenance_digits (prov : Provenance) (n i : Nat)
    : byte_provenance (digits n prov i) = prov := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih => exact ih (n / 256)

private theorem same (prov : Provenance) : same_provenance prov prov = true := by
  cases prov <;> simp [same_provenance,eqb,same_type,same_callee]

private theorem read_provenance_at (order : Endianness) (size n : Nat) (prov : Provenance)
    (positive : 0 < size) (xs : Bytes)
    (agree : ∀ i, i < size → xs i = number_bytes order size n prov i)
    : read_provenance size xs = prov := by
  have each (i : Nat) (hi : i < size) : byte_provenance (xs i) = prov := by
    rw [agree i hi]
    cases order <;> simp only [number_bytes,in_order,provenance_digits]
  have check (m) (le : m ≤ size)
      : all_below m (fun i => same_provenance (byte_provenance (xs i)) prov) = true := by
    induction m with
    | zero => rfl
    | succ m ih => rw [all_below,each m le,same,ih (by omega)]; rfl
  change read_provenance size xs = prov
  simp only [read_provenance,each 0 positive,check size (Nat.le_refl _),Bool.cond_true]

theorem pointer_roundtrip (target : Target) (lowest : Nat)
    : RoundTrip (pointer_layout target lowest) := by
  intro v bytes enc nans
  cases v <;> try contradiction
  case ptr p =>
    let size := word_bytes target
    let xs := number_bytes target.endianness size p.address p.provenance
    let ok := leb lowest p.address && ltb p.address (256 ^ size)
    change only_if ok xs = some bytes at enc
    have allowed : ok = true := by cases h : ok <;> simp [h,only_if] at enc ⊢
    obtain ⟨low,high⟩ := Bool.and_eq_true_iff.mp allowed
    have bound : p.address < 256 ^ size := by simpa [ltb,Nat.blt_eq] using high
    have positive : 0 < size := by unfold size word_bytes; split <;> decide
    refine ⟨xs,?_,?_⟩
    · change only_if ok xs = some xs
      rw [allowed]; rfl
    · intro actual agree
      change Language.bind (read_number target.endianness size actual)
        (fun n => only_if (leb lowest n) (Value.ptr ⟨n,read_provenance size actual⟩)) = some (Value.ptr p)
      have read : read_number target.endianness size actual = some p.address :=
        read_number_at _ _ _ _ bound _ agree
      have source : read_provenance size actual = p.provenance :=
        read_provenance_at _ _ _ _ positive _ agree
      rw [read,source]
      simp only [Language.bind,low,only_if,Bool.cond_true]

/-- Re-reading a non-null pointer stored in a fresh home recovers both
    its address and provenance for every Rattle target. -/
theorem non_null_roundtrip {D : Declarations} {v : Value}
    (typed : HasType D (.scalar .non_null) v) (nans : Nat)
    : let layout := layout_for D (.scalar .non_null)
      ∃ xs,
        layout.encode nans v = some xs
        ∧ layout.decode (overwrite (range 0 layout.size) xs (fun _ => .uninit))
          = some v := by
  obtain ⟨bytes,enc⟩ := typed.2
  obtain ⟨xs,encoded,decode⟩ := pointer_roundtrip D.target 1 v bytes enc nans
  exact ⟨xs,encoded,decode _ (fun _ => overwritten)⟩

theorem non_null_storable {D : Declarations} : Storable D (.scalar .non_null) :=
  RoundTrip.storable (pointer_roundtrip D.target 1)

end Rust.References.Write
