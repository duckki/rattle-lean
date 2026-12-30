-- Local: Reinterpret complete initialized Rattle object representations.
module

public import Rust.Proofs.Coverage.Transmutation
public import Rust.Proofs.Compatibility.References.Scalars

@[expose] public section
namespace Rust.Coverage.ByteViews

open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements Rust.References

variable {D : Declarations}

/-- A numeric decoder needs an initialized octet at every offset.
    Decoding a larger cell alone would not establish this property. -/
def Octet (x : Byte) := ∃ n p, x = .byte n p ∧ n < 256
def Initialized (n : Nat) (xs : Bytes) := ∀ i, i < n → Octet (xs i)

/-- Both directions are needed for byte views of a product. The encoder
    must fill all bytes. The decoder must accept every initialized input.
    This excludes padding, pointers, niches, tags and unspecified NaNs. -/
structure Plain (l : Layout) : Prop where
  encode : ∀ v xs, l.encode 0 v = some xs → has_nan v = false ∧ Initialized l.size xs
  decode : ∀ xs, Initialized l.size xs →
    ∃ v, l.decode xs = some v ∧ ∃ ys, l.encode 0 v = some ys

  reads : ∀ xs v, l.decode xs = some v → ∀ i, i < l.size → xs i ≠ .uninit

private theorem readsDigits {n bits xs} (get : read_digits n xs = some bits) :
    ∀ i, i < n → xs i ≠ .uninit := by
  induction n generalizing xs bits with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    rw [read_digits] at get
    obtain ⟨_,first,next⟩ := Option.bind_eq_some_iff.mp get
    obtain ⟨_,rest,_⟩ := Option.bind_eq_some_iff.mp next
    intro i hi
    cases i with
    | zero => intro eq; rw [eq] at first; contradiction
    | succ i => exact ih rest i (by omega)

private theorem readsNumber {order n xs f} {v : Value}
    (get : Language.bind (read_number order n xs) f = some v) :
    ∀ i, i < n → xs i ≠ .uninit := by
  cases h : read_number order n xs with
  | none => rw [h] at get; contradiction
  | some bits =>
    rw [read_number] at h
    intro i hi
    cases order with
    | little_endian => exact readsDigits h i hi
    | big_endian =>
      have ok := readsDigits h (n-1-i) (by omega)
      simpa only [in_order,show n-1-(n-1-i) = i by omega] using ok

theorem digits_ok (n : Nat) (p : Provenance) (i : Nat) : Octet (digits n p i) := by
  induction i generalizing n with
  | zero => exact ⟨_,p,rfl,Nat.mod_lt _ (by decide)⟩
  | succ i ih => exact ih (n / 256)

theorem number_ok (order : Endianness) (n bits : Nat) (p : Provenance) :
    Initialized n (number_bytes order n bits p) := by
  intro i _
  cases order <;> exact digits_ok _ _ _

theorem read_ok (order : Endianness) {n : Nat} {xs : Bytes} (ok : Initialized n xs) :
    ∃ k, read_number order n xs = some k ∧ k < 256 ^ n := by
  have ready : Initialized n (in_order order n xs) := by
    intro i hi
    cases order
    · exact ok i hi
    · exact ok (n-1-i) (by omega)
  rw [read_number]
  generalize in_order order n xs = ys at ready ⊢
  clear ok
  induction n generalizing ys with
  | zero => exact ⟨0,rfl,by decide⟩
  | succ n ih =>
    obtain ⟨lo,p,head,bound⟩ := ready 0 (by omega)
    obtain ⟨hi,rest,smaller⟩ := ih (ys := fun i => ys (i+1))
      (fun i h => ready (i+1) (by omega))
    refine ⟨lo + 256 * hi,?_,?_⟩
    · change read_digits (n+1) ys = some (lo + 256 * hi)
      rw [read_digits,head,byte_number,rest]
      rfl
    · rw [Nat.pow_succ]
      omega

theorem integer (D : Declarations) (k : IntTy) :
    Plain (layout_for D (.scalar (.int k))) := by
  constructor
  · intro v xs enc
    cases v <;> try contradiction
    case int own z =>
      change only_if (eqb_IntTy own k && fits k z) _ = some xs at enc
      cases h : eqb_IntTy own k && fits k z <;> simp [h,only_if] at enc
      subst xs
      exact ⟨rfl,number_ok _ _ _ _⟩
  · intro xs ok
    change Initialized (width k / 8) xs at ok
    obtain ⟨bits,read,bound⟩ := read_ok D.target.endianness ok
    have size : 256 ^ (width k / 8) = 2 ^ width k := by cases k <;> decide
    rw [size] at bound
    refine ⟨.int k (from_bits k bits),?_,(bits_typed (D := D) k bits bound).2⟩
    change Language.bind (read_number D.target.endianness (width k / 8) xs) _ = _
    rw [read]
    rfl

  · intro xs v ok
    change Language.bind (read_number D.target.endianness (width k / 8) xs) _ = some v at ok
    exact readsNumber ok

theorem floating (D : Declarations) (f : Ieee.Format) :
    Plain (layout_for D (.scalar (.float f))) := by
  constructor
  · intro v xs enc
    cases v <;> try contradiction
    case float g bits =>
      have same : g = f := by cases g <;> cases f <;> first | rfl | contradiction
      subst g
      have eq : eqb_Format f f = true := by cases f <;> rfl
      change cond (eqb_Format f f) (pattern_bytes D.target f bits) none = some xs at enc
      cases h : is_pattern f bits <;> simp [eq,pattern_bytes,only_if,h] at enc
      subst xs
      exact ⟨rfl,number_ok _ _ _ _⟩
  · intro xs ok
    have size : width (bits_type f) / 8 = float_size f := by cases f <;> rfl
    change Initialized (width (bits_type f) / 8) xs at ok
    rw [size] at ok
    obtain ⟨bits,read,bound⟩ := read_ok D.target.endianness ok
    refine ⟨.float f bits,?_,number_bytes D.target.endianness (float_size f) bits .no_provenance,?_⟩
    · change Language.bind (read_number D.target.endianness (float_size f) xs) _ = _
      rw [read]
      rfl
    · have valid : is_pattern f bits = true := Nat.ble_eq.mpr bound
      have eq : eqb_Format f f = true := by cases f <;> rfl
      change cond (eqb_Format f f) (pattern_bytes D.target f bits) none = _
      simp [eq,pattern_bytes,only_if,valid]

  · intro xs v ok
    change Language.bind (read_number D.target.endianness (float_size f) xs) _ = some v at ok
    change ∀ i, i < width (bits_type f) / 8 → xs i ≠ .uninit
    rw [show width (bits_type f) / 8 = float_size f by cases f <;> rfl]
    exact readsNumber ok

def Covered (fs : List Field) (i : Nat) : Bool :=
  fs.any fun f => in_range (field_range f) i

theorem writeFields {fs : List Field} (ok : ∀ f ∈ fs, Plain f.layout)
    {vs xs} (enc : encode_fields 0 fs vs = some xs) :
    have_nan vs = false ∧ ∀ i, Covered fs i → Octet (xs i) := by
  induction fs generalizing vs xs with
  | nil =>
    cases vs <;> try contradiction
    exact ⟨rfl,by simp [Covered]⟩
  | cons f fs ih =>
    cases vs with
    | no_values => contradiction
    | next_value v vs =>
      simp only [encode_fields,Nat.zero_div] at enc
      obtain ⟨head,hit,tail⟩ := Option.bind_eq_some_iff.mp enc
      obtain ⟨rest,more,done⟩ := Option.bind_eq_some_iff.mp tail
      cases Option.some.inj done
      obtain ⟨clean,first⟩ := (ok f (by simp)).encode _ _ hit
      obtain ⟨cleanTail,covered⟩ := ih (fun g mem => ok g (by simp [mem])) more
      refine ⟨by simp [have_nan,clean,cleanTail],?_⟩
      intro i h
      cases inside : in_range (field_range f) i with
      | false =>
        simpa only [overwrite,inside] using covered i (by simpa [Covered,inside] using h)
      | true =>
        simp only [overwrite,inside]
        apply first
        simp [in_range,field_range,range,end_of,leb,ltb,Nat.ble_eq,Nat.blt_eq] at inside ⊢
        omega

theorem readFields {fs : List Field} (ok : ∀ f ∈ fs, Plain f.layout)
    {n xs} (fits : ∀ f ∈ fs, f.offset + f.layout.size ≤ n) (ready : Initialized n xs) :
    ∃ vs, decode_fields fs xs = some vs ∧ ∃ ys, encode_fields 0 fs vs = some ys := by
  induction fs with
  | nil => exact ⟨.no_values,rfl,_,rfl⟩
  | cons f fs ih =>
    have sub : Initialized f.layout.size (from_offset f.offset xs) := by
      have bounds := fits f (by simp)
      intro i hi
      exact ready (f.offset+i) (by omega)
    obtain ⟨v,get,ys,hit⟩ := (ok f (by simp)).decode _ sub
    obtain ⟨vs,more,zs,tail⟩ := ih (fun g mem => ok g (by simp [mem])) (fun g mem => fits g (by simp [mem]))
    refine ⟨.next_value v vs,?_,overwrite (field_range f) ys zs,?_⟩
    · simp [decode_fields,get,more]
    · simp [encode_fields,hit,tail]

theorem readsFields {fs : List Field} (ok : ∀ f ∈ fs, Plain f.layout)
    {xs vs} (get : decode_fields fs xs = some vs) : ∀ i, Covered fs i → xs i ≠ .uninit := by
  induction fs generalizing vs with
  | nil => simp [Covered]
  | cons f fs ih =>
    rw [decode_fields] at get
    obtain ⟨_,first,next⟩ := Option.bind_eq_some_iff.mp get
    obtain ⟨_,rest,_⟩ := Option.bind_eq_some_iff.mp next
    intro i h
    cases inside : in_range (field_range f) i with
    | false => exact ih (fun g mem => ok g (by simp [mem])) rest i (by simpa [Covered,inside] using h)
    | true =>
      simp [in_range,field_range,range,end_of,leb,ltb,Nat.ble_eq,Nat.blt_eq] at inside
      have yes := (ok f (by simp)).reads _ _ first (i-f.offset) (by omega)
      simpa only [from_offset,Nat.add_sub_of_le inside.1] using yes

theorem product {c} (p : Transmutation.Product D c)
    (zero : p.shape.tag.size = 0)
    (complete : ∀ i, i < p.shape.size → Covered p.fs i)
    (bounds : ∀ f ∈ p.fs, f.offset + f.layout.size ≤ p.shape.size)
    (fields : ∀ f ∈ p.fs, Plain f.layout) : Plain (layout_for D c) := by
  have tag : tag_of_variant p.shape 0 = none := p.untagged_zero
  rw [layout_for,p.layout,Option.getD_some]
  have read (xs : Bytes) : read_variant p.shape D.target (from_offset p.shape.tag.start xs) = some 0 := by
    rw [read_variant,zero,read_number,read_digits]
    rcases p.tags with h | h <;>
      simp [Language.bind,variant_of_tag,h,index_of_tag,is_number,p.untagged]
  constructor
  · intro v xs enc
    cases v <;> try contradiction
    case aggregate ty k values =>
      change cond (same_type ty c) (encode_variant D.target c p.shape 0 k values) none = some xs at enc
      cases h : same_type ty c <;> simp [h,encode_variant,p.variants] at enc
      cases k with
      | succ k => simp at enc
      | zero =>
        simp [with_tag,tag,only_if,is_number,p.untagged] at enc
        obtain ⟨clean,init⟩ := writeFields fields enc
        exact ⟨clean,fun i hi => init i (complete i hi)⟩
  · intro xs ready
    obtain ⟨vs,get,ys,back⟩ := readFields fields bounds ready
    refine ⟨.aggregate c 0 vs,?_,ys,?_⟩
    · simp [aggregate_layout,decode_aggregate,read,p.variants,get]
    · simp [aggregate_layout,same_type,encode_variant,p.variants,tag,back,with_tag,
        only_if,is_number,p.untagged]

  · intro xs v get
    simp [aggregate_layout,decode_aggregate,read,p.variants] at get
    cases hit : decode_fields p.fs xs with
    | none => rw [hit] at get; contradiction
    | some vs => exact fun i hi => readsFields fields hit i (complete i hi)

/-- Compare the actual field intervals. Working in order of offset
    avoids materializing a list as long as a large object. -/
def adjacent (stop : Nat) : Nat → List Field → Bool
  | start,[] => start == stop
  | start,f :: fs => start == f.offset && adjacent stop (f.offset + f.layout.size) fs

theorem adjacent_sound {stop start fs} (h : adjacent stop start fs)
    {i} (lo : start ≤ i) (hi : i < stop) : Covered fs i := by
  induction fs generalizing start with
  | nil => simp [adjacent] at h; omega
  | cons f fs ih =>
    simp only [adjacent,Bool.and_eq_true,beq_iff_eq] at h
    rw [h.1] at lo
    by_cases inside : i < f.offset + f.layout.size
    · apply List.any_eq_true.mpr
      refine ⟨f,by simp,?_⟩
      simp [field_range,range,in_range,end_of,leb,ltb,Nat.ble_eq,Nat.blt_eq,lo,inside]
    · change (_ || Covered fs i) = true
      rw [ih h.2 (by omega), Bool.or_true]

def order (a b : Field) := a.offset < b.offset || (a.offset == b.offset && a.layout.size ≤ b.layout.size)

-- Use structural recursion so the kernel can replay the computation.
def insertField (a : Field) : List Field → List Field
  | [] => [a]
  | b :: fs => if order a b then a :: b :: fs else b :: insertField a fs

def byOffset : List Field → List Field
  | [] => []
  | f :: fs => insertField f (byOffset fs)

theorem origin {f : Field} {fs : List Field} (mem : f ∈ byOffset fs) : f ∈ fs := by
  have ins (a : Field) (xs : List Field) : f ∈ insertField a xs → f = a ∨ f ∈ xs := by
    induction xs with
    | nil => simp [insertField]
    | cons b xs ih =>
      rw [insertField]
      split
      · simp
      · rintro h
        rcases List.mem_cons.mp h with e | e
        · exact .inr (List.mem_cons.mpr (.inl e))
        · exact (ih e).imp_right (fun h => List.mem_cons.mpr (.inr h))
  induction fs with
  | nil => exact mem
  | cons a fs ih => exact List.mem_cons.mpr ((ins a _ mem).imp_right ih)

def contiguous (stop : Nat) (fs : List Field) :=
  adjacent stop 0 fs || adjacent stop 0 (byOffset fs)

theorem adjacent_complete {stop} {fs : List Field} (h : contiguous stop fs) :
    ∀ i, i < stop → Covered fs i := by
  rcases Bool.or_eq_true_iff.mp h with yes | yes
  · exact fun i hi => adjacent_sound yes (Nat.zero_le i) hi
  intro i hi
  obtain ⟨f,mem,within⟩ := List.any_eq_true.mp (adjacent_sound yes (Nat.zero_le i) hi)
  exact List.any_eq_true.mpr ⟨f,origin mem,within⟩

def checkLayout (D : Declarations) : Nat → (c : Concrete) → Option (PLift (Plain (layout_for D c)))
  | 0,_ => none
  | _,.scalar (.int k) => some ⟨integer D k⟩
  | _,.scalar (.float f) => some ⟨floating D f⟩
  | _,.scalar .unit =>
      some ⟨by
        constructor
        · intro v xs enc
          cases v <;> try contradiction
          exact ⟨rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
        · exact fun _ _ => ⟨.unit,rfl,_,rfl⟩
        · exact fun _ _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | _,.scalar _ => none
  | fuel+1,t => do
      let p ← Transmutation.product D t
      if valid : p.shape.tag.size = 0 ∧
          (p.fs.all fun f => decide (f.offset + f.layout.size ≤ p.shape.size)) = true ∧
          (p.ts.all fun u => (checkLayout D fuel u).isSome) = true ∧
          contiguous p.shape.size p.fs = true then
        return ⟨by
          obtain ⟨tag,bounds,parts,cover⟩ := valid
          refine product p tag (adjacent_complete cover)
            (fun f h => of_decide_eq_true (List.all_eq_true.mp bounds f h)) ?_
          intro f mem
          have member : f.layout ∈ p.ts.map (layout_for D) := by
            rw [← p.layouts]
            exact List.mem_map_of_mem mem
          obtain ⟨u,atSlot,eq⟩ := List.mem_map.mp member
          rw [← eq]
          exact ((checkLayout D fuel u).get (List.all_eq_true.mp parts u atSlot)).down⟩
      else none

theorem Plain.initialized {t : Concrete} (plain : Plain (layout_for D t))
    {xs : Bytes} {valid} (wf : Octets.Valid xs) (get : DecodesAs D t valid xs) :
    Initialized (layout_for D t).size xs := by
  obtain ⟨v,decode,_⟩ := get
  intro i hi
  have used := plain.reads _ _ decode i hi
  rw [Write.overwritten hi] at used
  have ok := wf i
  cases e : xs i with
  | uninit => exact False.elim (used e)
  | byte n p => rw [e] at ok; exact ⟨n,p,rfl,Nat.blt_eq.mp ok⟩

theorem Plain.decodes {t : Concrete} (plain : Plain (layout_for D t))
    (layout : HasLayout D t) {xs} (filled : Initialized (layout_for D t).size xs) :
    Decodes D t xs := by
  obtain ⟨w,read,enc⟩ := plain.decode (overwrite (range 0 (layout_for D t).size) xs
    (fun _ => .uninit)) (fun i hi => by rw [Write.overwritten hi]; exact filled i hi)
  exact ⟨w,read,layout,enc⟩

/-- Every in-bounds, aligned numeric subrange is readable and admits
    replacement. Both directions use the actual layout decoders. The
    read exposes no pointer or equality with a logical field. -/
theorem subrange {parent child off src}
    (outer : HasLayout D parent) (inner : HasLayout D child)
    (whole : Plain (layout_for D parent)) (part : Plain (layout_for D child))
    (fits : off + (layout_for D child).size ≤ (layout_for D parent).size)
    (base : (layout_for D parent).align % (layout_for D child).align = 0)
    (offset : off % (layout_for D child).align = 0) :
    Storage.StackWritable D parent off child src := by
  refine ⟨⟨fits,?_,?_⟩,?_⟩
  · intro a ha
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add
      (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero base) (Nat.dvd_of_mod_eq_zero ha))
      (Nat.dvd_of_mod_eq_zero offset))
  · intro b xs wf decoded
    have ready := whole.initialized wf decoded
    obtain ⟨w,get,typed⟩ := part.decodes inner (xs := from_offset off xs)
      (fun i hi => ready (off + i) (by omega))
    exact ⟨w,get,typed,trivial⟩
  · intro b xs ys old new previous written
    have left := whole.initialized old previous
    have right := part.initialized new written
    apply whole.decodes outer
    intro i hi
    rw [overwrite]
    split
    · rename_i within
      apply right
      simp [in_range,range,end_of,leb,ltb,Nat.ble_eq,Nat.blt_eq] at within ⊢
      omega
    · exact left i hi

def writable (D : Declarations) (parent : Concrete) (off : Nat) (child : Concrete)
    (src : Storage.Origin) : Option (PLift (Storage.StackWritable D parent off child src)) := do
  if ok : (layout_of D parent).isSome = true ∧ (layout_of D child).isSome = true ∧
      off + (layout_for D child).size ≤ (layout_for D parent).size ∧
      (layout_for D parent).align % (layout_for D child).align = 0 ∧
      off % (layout_for D child).align = 0 then
    let outer ← checkLayout D (D.limits.max_type_depth+1) parent
    let inner ← checkLayout D (D.limits.max_type_depth+1) child
    return ⟨by
      obtain ⟨parentOk,childOk,fits,align,offset⟩ := ok
      apply subrange _ _ outer.down inner.down fits align offset
      · obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp parentOk
        simp [HasLayout,layout_for,eq]
      · obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp childOk
        simp [HasLayout,layout_for,eq]⟩
  else none

/-- A full-width transmute may change field boundaries and signedness.
    The result is obtained with the destination decoder, in the target's
    byte order. The proof makes no equality claim about the two values. -/
theorem total {F : Frame D} {a b src dst op} (before : concrete (context_for F) a = some src)
    (after : concrete (context_for F) b = some dst)
    (old : HasLayout D src) (valid : HasLayout D dst)
    (input : Plain (layout_for D src)) (output : Plain (layout_for D dst))
    (size : (layout_for D src).size = (layout_for D dst).size) :
    ∀ l vs, Language.traverse (Denotation.read (context_for F) l) [op] = some vs →
      ArgumentTypes D [src] vs → ∃ w, HasType D dst w ∧
        evaluate (context_for F) l (.intrinsic (.transmute a b) [op]) = gives w := by
  intro l vs reads types
  cases types with
  | @cons _ v _ _ typed rest =>
    cases rest
    obtain ⟨_,xs,enc⟩ := typed
    obtain ⟨clean,ready⟩ := input.encode v xs enc
    obtain ⟨w,get,back⟩ := output.decode xs (size ▸ ready)
    have left : type_layout (context_for F) a = some (layout_for D src) := by
      simp only [type_layout,before]
      exact old
    have right : type_layout (context_for F) b = some (layout_for D dst) := by
      simp only [type_layout,after]
      exact valid
    refine ⟨w,⟨valid,back⟩,?_⟩
    rw [evaluate,reads]
    simp [has_intrinsic,intrinsic_action,left,right,clean,size,eqb,enc,Language.bind,get]

def check (frame : Frame D) (a b : Ty) (op : Operand) :
    Option (Expression frame (.intrinsic (.transmute a b) [op])) := do
  match h : concrete (context_for frame) a, e : concrete (context_for frame) b with
  | some src,some dst =>
    if ok : (layout_of D src).isSome = true ∧ (layout_of D dst).isSome = true ∧
        (layout_for D src).size = (layout_for D dst).size then
      let input ← checkLayout D (D.limits.max_type_depth+1) src
      let output ← checkLayout D (D.limits.max_type_depth+1) dst
      return ⟨[op],[src],dst,rfl,by
        apply total h e _ _ input.down output.down ok.2.2
        · obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp ok.1
          simp [HasLayout,layout_for,eq]
        · obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp ok.2.1
          simp [HasLayout,layout_for,eq]⟩
    else none
  | _,_ => none

end Rust.Coverage.ByteViews
