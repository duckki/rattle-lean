-- Local: Reassemble initialized product values after field stores.
module

public import Rust.Logic.Typing.Storage.Updates
public import Rust.Proofs.Compatibility.Storage.Products
public import Rust.Proofs.Compatibility.References.Variants

@[expose] public section
namespace Rust.Storage
open Rattle Rattle.Language Rattle.Sep.Statements Rust.References
variable {D : Declarations} {parent c child : Concrete} {off d : Nat}

private theorem outside {a n i : Nat} :
    in_range (range a n) i = false ↔ i < a ∨ a + n ≤ i := by
  rw [Bool.eq_false_iff]
  simp [in_range,range,end_of,leb,ltb,Nat.ble_eq,Nat.blt_eq]
  omega

private theorem loaded {xs : Bytes} {n i : Nat} (hi : i < n) :
    overwrite (range 0 n) xs (fun _ => .uninit) i = xs i := by
  have inside : in_range (range 0 n) i = true := by
    simp [in_range,range,end_of,leb,ltb,Nat.ble_eq,Nat.blt_eq,hi]
  rw [overwrite,inside]; rfl


/-- An exact projection reads the same value when none of its bytes change. -/
theorem ExactPartFrom.unchanged {trail : Linear.Trail} {base v w old new}
    (project : ExactPartFrom D parent .value d child trail)
    (before : DecodesAs D parent (HoldsValue D base (.known v) parent) old)
    (after : DecodesAs D parent (HoldsValue D base (.known w) parent) new)
    (keep : ∀ i, i < (layout_for D child).size → new (d + i) = old (d + i))
    : Linear.follow (some w) trail = Linear.follow (some v) trail := by
  obtain ⟨_,readV,vt,rfl⟩ := before
  obtain ⟨_,readW,wt,rfl⟩ := after
  obtain ⟨x,_,pathX,readX⟩ := project base _ vt trivial
  obtain ⟨y,_,pathY,readY⟩ := project base _ wt trivial
  obtain ⟨x',oldX,_,sameX⟩ := readX.decode base old ⟨_,readV,vt,rfl⟩
  obtain ⟨y',newY,_,sameY⟩ := readY.decode base new ⟨_,readW,wt,rfl⟩
  have eq : y' = x' := by
    apply Option.some.inj
    rw [← newY,← oldX]
    congr 1
    funext i
    by_cases hi : i < (layout_for D child).size
    · rw [loaded hi,loaded hi]
      exact keep i hi
    · have out : in_range (range 0 (layout_for D child).size) i = false := outside.mpr (by omega)
      simp [overwrite,out]
  have same : y = x := (show y' = y from sameY).symm.trans (eq.trans sameX)
  simpa only [List.append_nil]
    using (pathY []).trans
      ((congrArg (fun v => Linear.follow (some v) []) same).trans (pathX []).symm)
theorem WritablePart.refl : WritablePart D c 0 c := by
  refine ⟨PartOf.refl,?_⟩
  rintro _ old new after _ ⟨v,dec,ty⟩ put _
  refine ⟨v,?_,ty⟩
  rw [← dec]
  congr 1
  funext i
  by_cases hi : i < (layout_for D c).size
  · rw [loaded hi,loaded hi]
    simpa using put i hi
  · have out : in_range (range 0 (layout_for D c).size) i = false := outside.mpr (by omega)
    simp [overwrite,out]

theorem WritablePart.forget {o : Origin} (part : WritablePart D parent off c) :
    WritablePart D parent off c o := by
  refine ⟨part.read.forget,?_⟩
  rintro base old new after ⟨v,dec,ty,_⟩
  exact part.replace base old new after ⟨v,dec,ty,trivial⟩

/-- Every observed component survives a disjoint byte update. Exact
    projections are needed both before and after the store, under
    the tags restored by the ordinary enclosing update. -/
theorem WritablePart.frameFields {cell : CellView}
    (part : WritablePart D cell.ty off c (.tags cell.tags) ({cell with fields := []}.accept D))
    (separate : ∀ f ∈ cell.fields, ∃ start t,
      ExactPartFrom D cell.ty (.tags cell.tags) start t f.1 ∧
      (start + (layout_for D t).size ≤ off ∨ off + (layout_for D c).size ≤ start)) :
    WritablePart D cell.ty off c (.refined fun _ => cell.accept D) (cell.accept D) := by
  have tags {v} (hs : ∀ t ∈ cell.tags, ∃ ty vs,
      Linear.follow (some v) t.1 = some (.aggregate ty t.2 vs)) (base) :
      (Origin.tags cell.tags).Holds base v := fun t mem => hasTag_iff.mpr (hs t mem)
  refine ⟨part.read.weaken (fun b v (h : cell.accept D v) => tags h.2.2.1 b),?_⟩
  rintro base old new after ⟨v,dec,typed,held⟩ valid put keep
  change cell.accept D v at held
  have before := tags held.2.2.1 base
  obtain ⟨w,output,good⟩ := part.replace base old new after
    ⟨v,dec,typed,before⟩ valid put keep
  refine ⟨w,output,good.1,good.2.1,good.2.2.1,?_⟩
  intro f mem
  obtain ⟨a,t,project,apart⟩ := separate f mem
  obtain ⟨x,_,pathX,readX⟩ := project base v typed before
  obtain ⟨y,_,pathY,readY⟩ := project base w good.1 (tags good.2.2.1 base)
  obtain ⟨x',oldX,_,sameX⟩ := readX.decode base old ⟨v,dec,typed,rfl⟩
  obtain ⟨y',newY,_,sameY⟩ := readY.decode base after ⟨w,output,good.1,rfl⟩
  have eq : y' = x' := by
    apply Option.some.inj
    rw [← newY,← oldX]
    congr 1
    funext i
    by_cases hi : i < (layout_for D t).size
    · rw [loaded hi,loaded hi]
      have fit := readX.fits
      exact keep (a + i) (by omega) (outside.mpr (by omega))
    · have out : in_range (range 0 (layout_for D t).size) i = false := outside.mpr (by omega)
      simp [overwrite,out]
  have same : y = x := (show y' = y from sameY).symm.trans (eq.trans sameX)
  have hit := pathY []
  rw [List.append_nil,same,← pathX [],List.append_nil] at hit
  rw [hit]
  exact held.2.2.2 _ mem

theorem WritablePart.dropPost {o : Origin} {post : Value → Prop}
    (part : WritablePart D parent off c o post) (ok : ∀ v, post v → HasType D parent v) :
    WritablePart D parent off c o := by
  refine ⟨part.read,?_⟩
  intro b old new after dec valid put keep
  obtain ⟨w,read,fact⟩ := part.replace b old new after dec valid put keep
  exact ⟨w,read,ok w fact⟩

/-- A write to a child decodes the updated containing field and
    leaves the bytes outside the field untouched. -/
private theorem replaceWithin {o src : Origin} {post : Value → Prop}
    (part : PartOf D parent o off c src) (inner : WritablePart D c d child src post)
    {base} {old new after : Bytes}
    (decoded : DecodesAs D parent (HoldsValue D base o parent) old)
    (valid : Decodes D child new)
    (put : ∀ i, i < (layout_for D child).size → after (off + d + i) = new i)
    (keep : ∀ i, i < (layout_for D parent).size →
      in_range (range (off + d) (layout_for D child).size) i = false → after i = old i) :
    DecodesAs D c post (from_offset off after) ∧
    ∀ i, i < (layout_for D parent).size →
      in_range (range off (layout_for D c).size) i = false → after i = old i := by
  constructor
  · apply inner.replace base _ new _ (part.decode base old decoded) valid
    · intro i hi
      simpa [from_offset,Nat.add_assoc] using put i hi
    · intro i hi ne
      have fit := part.fits
      apply keep (off + i) (by omega)
      rw [outside] at ne ⊢
      omega
  · intro i hi ne
    have fit := inner.read.fits
    apply keep i hi
    rw [outside] at ne ⊢
    omega

/-- Retain a replacement's postcondition inside an enclosing product.
    The exact component and the updated child must decode from the
    same bytes. This permits a store into a selected payload without
    losing the constructor required by a published invariant. -/
theorem WritablePart.liftPost {path : Linear.Trail} {o src : Origin} {post next : Value → Prop}
    (outer : WritablePart D parent off c) (exactField : ExactPart D parent off c path)
    (view : PartOf D parent o off c src) (inner : WritablePart D c d child src post)
    (typed : ∀ w, post w → HasType D c w)
    (retain : ∀ v w, HasType D parent v → Linear.follow (some v) path = some w → post w → next v) :
    WritablePart D parent (off + d) child o next := by
  refine ⟨view.trans inner.read,?_⟩
  intro base old new after before valid put keep
  obtain ⟨⟨w,read,ok⟩,rest⟩ := replaceWithin view inner before valid put keep
  obtain ⟨v,decoded,good⟩ := (outer.forget (o := o)).replace base old (from_offset off after) after
    before ⟨w,read,typed w ok⟩ (fun _ _ => rfl) rest
  obtain ⟨u,_,atPath,component⟩ := exactField v good
  obtain ⟨x,seen,_,same⟩ := component.decode base after ⟨v,decoded,good,rfl⟩
  change x = u at same
  have hit := atPath []
  rw [List.append_nil,← same,Option.some.inj (seen.symm.trans read)] at hit
  exact ⟨v,decoded,retain v w good hit ok⟩

theorem WritablePart.transWith {o src : Origin} {post : Value → Prop}
    (outer : WritablePart D parent off c o post)
    (part : PartOf D parent o off c src) (inner : WritablePart D c d child src) :
    WritablePart D parent (off + d) child o post := by
  refine ⟨part.trans inner.read,?_⟩
  intro base old new after decoded valid put keep
  obtain ⟨value,rest⟩ := replaceWithin part inner decoded valid put keep
  exact outer.replace base old _ after decoded value (fun _ _ => rfl) rest

theorem WritablePart.trans {o : Origin} {post : Value → Prop} (outer : WritablePart D parent off c o post)
    (inner : WritablePart D c d child) : WritablePart D parent (off + d) child o post :=
  outer.transWith outer.read inner

private def FieldValid (f : Field) (xs : Bytes) :=
  ∃ v, f.layout.decode (from_offset f.offset xs) = some v ∧
    ∃ bs, f.layout.encode 0 v = some bs

private theorem fieldValid_iff {fs : List Field} {xs : Bytes} :
    (∀ f ∈ fs, FieldValid f xs) ↔
    ∃ vs, decode_fields fs xs = some vs ∧ ∃ bs, encode_fields 0 fs vs = some bs := by
  induction fs with
  | nil => exact ⟨fun _ => ⟨_,rfl,_,rfl⟩,by simp⟩
  | cons f fs ih =>
    rw [List.forall_mem_cons,ih]
    constructor
    · rintro ⟨⟨v,h,x,enc⟩,vs,ok,y,more⟩
      exact ⟨.next_value v vs,by simp [decode_fields,h,ok],overwrite (field_range f) x y,by
        simp [encode_fields,enc,more]⟩
    · rintro ⟨vs,read,bytes,enc⟩
      rw [decode_fields] at read
      obtain ⟨v,h,next⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨tail,t,eq⟩ := Option.bind_eq_some_iff.mp next
      cases Option.some.inj eq
      rw [encode_fields,Nat.zero_div] at enc
      obtain ⟨x,a,rest⟩ := Option.bind_eq_some_iff.mp enc
      obtain ⟨y,b,_⟩ := Option.bind_eq_some_iff.mp rest
      exact ⟨⟨v,h,x,a⟩,tail,t,y,b⟩

private theorem product_valid {s : Shape} {fs : List Field}
    (rep : layout_of D parent = some (aggregate_layout D.target parent s))
    (one : s.variants = [fs]) (zero : variant_of_tag s 0 = some 0) (no : tag_of_variant s 0 = none)
    (untagged : s.untagged = some 0) (empty : s.tag.size = 0) (xs : Bytes) :
    Decodes D parent xs ↔
    ∀ f ∈ fs, FieldValid f (overwrite (range 0 s.size) xs (fun _ => .uninit)) := by
  let bytes := overwrite (range 0 s.size) xs (fun _ => .uninit)
  have tag : read_variant s D.target (from_offset s.tag.start bytes) = some 0 := by
    rw [read_variant,empty]
    exact zero
  rw [fieldValid_iff]
  change _ ↔ ∃ vs, decode_fields fs bytes = some vs ∧ _
  have layout : layout_for D parent = aggregate_layout D.target parent s := by
    simp [layout_for,rep]
  change (∃ v, (layout_for D parent).decode _ = some v ∧ HasType D parent v) ↔ _
  rw [layout]
  change (∃ v, decode_aggregate D.target parent s bytes = some v ∧ _) ↔ _
  cases fields : decode_fields fs bytes with
  | none => simp [decode_aggregate,tag,one,fields]
  | some vs =>
    simp [decode_aggregate,tag,one,fields,HasType,HasLayout,layout,rep,aggregate_layout,
      same_type,encode_variant,no,with_tag,only_if,is_number,untagged]

/-- A field of a reassembled value has the same layout and absolute
    offset as a readable part of its source. -/
def SuppliedField (D : Declarations) (parent : Concrete) (off : Nat) (f : Field) : Prop :=
  ∃ c, f.layout = layout_for D c ∧ ReadsWithin f.layout ∧
    PartOf D parent .value (off + f.offset) c .value

/-- A load may group several adjacent fields into a smaller product.
    Check each field against the source bytes, including the padding
    Rattle introduces when reading a subobject. -/
theorem PartOf.regroup {s : Shape} {fs : List Field}
    (rep : layout_of D child = some (aggregate_layout D.target child s))
    (one : s.variants = [fs]) (zero : variant_of_tag s 0 = some 0) (no : tag_of_variant s 0 = none)
    (untagged : s.untagged = some 0) (empty : s.tag.size = 0)
    (fits : off + s.size ≤ (layout_for D parent).size)
    (aligned : ∀ a, a % (layout_for D parent).align = 0 → (a + off) % s.align = 0)
    (inside : ∀ f ∈ fs, f.offset + f.layout.size ≤ s.size)
    (fields : ∀ f ∈ fs, SuppliedField D parent off f) :
    PartOf D parent .value off child .value := by
  have layout : layout_for D child = aggregate_layout D.target child s := by simp [layout_for,rep]
  refine ⟨by rw [layout]; exact fits,by rw [layout]; exact aligned,?_⟩
  intro base xs source
  have valid : Decodes D child (from_offset off xs) := by
    rw [product_valid rep one zero no untagged empty]
    intro f mem
    have limit := inside f mem
    obtain ⟨c,same,locality,portion⟩ := fields f mem
    obtain ⟨v,decoded,⟨_,bs,enc⟩,_⟩ := portion.decode base xs source
    refine ⟨v,?_,bs,by rw [same]; exact enc⟩
    rw [same] at limit locality ⊢
    refine (locality _ _ ?_).trans decoded
    intro i hi
    rw [from_offset,loaded (by omega),loaded hi,from_offset,from_offset,Nat.add_assoc]
  obtain ⟨v,decoded,typed⟩ := valid
  exact ⟨v,decoded,typed,trivial⟩

private theorem replace_fields {s : Shape} {fs : List Field} {part : Field}
    {old new after : Bytes}
    (same : part.layout = layout_for D c)
    (locality : ∀ f ∈ fs, ReadsWithin f.layout)
    (fit : ∀ f ∈ fs, f.offset + f.layout.size ≤ s.size)
    (sep : ∀ f ∈ fs, f = part ∨ Write.apart (field_range part) (field_range f))
    (size : (layout_for D parent).size = s.size)
    (decoded : ∀ f ∈ fs, FieldValid f (overwrite (range 0 s.size) old (fun _ => .uninit)))
    (valid : Decodes D c new)
    (put : ∀ i, i < (layout_for D c).size → after (part.offset + i) = new i)
    (keep : ∀ i, i < (layout_for D parent).size →
      in_range (range part.offset (layout_for D c).size) i = false → after i = old i) :
    ∀ f ∈ fs, FieldValid f (overwrite (range 0 s.size) after (fun _ => .uninit)) := by
  intro f mem
  have limit := fit f mem
  have localRead := locality f mem
  rcases sep f mem with eq | apart
  · subst f
    obtain ⟨v,decode,_,bytes,enc⟩ := valid
    refine ⟨v,?_,bytes,by rw [same]; exact enc⟩
    rw [same] at localRead limit ⊢
    refine (localRead _ _ ?_).trans decode
    intro i hi
    exact (loaded (i := part.offset + i) (n := s.size) (by omega)).trans
      ((put i hi).trans (loaded hi).symm)
  · obtain ⟨v,decode,enc⟩ := decoded f mem
    refine ⟨v,?_,enc⟩
    refine (localRead _ _ ?_).trans decode
    intro i hi
    have inside : f.offset + i < s.size := by omega
    rw [from_offset,from_offset,loaded inside,loaded inside]
    apply keep _ (by omega)
    rw [← same]
    exact Write.apart_outside apart i hi


theorem WritablePart.product {s : Shape} {fs : List Field} {part : Field}
    (read : PartOf D parent .value part.offset c .value)
    (rep : layout_of D parent = some (aggregate_layout D.target parent s))
    (one : s.variants = [fs]) (zero : variant_of_tag s 0 = some 0) (no : tag_of_variant s 0 = none)
    (untagged : s.untagged = some 0) (empty : s.tag.size = 0)
    (same : part.layout = layout_for D c)
    (locality : ∀ f ∈ fs, ReadsWithin f.layout)
    (fit : ∀ f ∈ fs, f.offset + f.layout.size ≤ s.size)
    (sep : ∀ f ∈ fs, f = part ∨ Write.apart (field_range part) (field_range f)) :
    WritablePart D parent part.offset c := by
  refine ⟨read,?_⟩
  rintro base old new after ⟨v,dec,hv,_⟩ valid put keep
  have decoded : Decodes D parent old := ⟨v,dec,hv⟩
  change Decodes D parent after
  rw [product_valid rep one zero no untagged empty] at decoded ⊢
  have size : (layout_for D parent).size = s.size := by simp [layout_for,rep,aggregate_layout]
  exact replace_fields same locality fit sep size decoded valid put keep

private theorem retag {s : Shape} {k} {old bytes : Bytes}
    (ok : with_tag D.target parent s k old (tag_of_variant s k) = some bytes) (new : Bytes) :
    ∃ bs, with_tag D.target parent s k new (tag_of_variant s k) = some bs := by
  cases h : tag_of_variant s k with
  | some n => exact ⟨_,rfl⟩
  | none =>
    rw [h,with_tag,only_if] at ok
    rw [with_tag,only_if]
    cases b : is_number k s.untagged <;> simp [b] at ok ⊢

/-- Updating a payload can leave the enclosing sum well typed. The
    original tag must select these fields, and neither their other
    bytes nor their validity may be clobbered by the replacement.
    A write touching the tag must independently reestablish its value. -/
theorem WritablePart.selected {s : Shape} {fs : List Field} {part : Field} {k : Nat}
    (read : PartOf D parent (.selected k) part.offset c .value)
    (rep : layout_of D parent = some (aggregate_layout D.target parent s))
    (branch : s.variants[k]? = some fs)
    (tagFits : s.tag.start + s.tag.size ≤ s.size)
    (inner : WritablePart D c d child)
    (preserve : Write.apart (range (part.offset + d) (layout_for D child).size) s.tag ∨
      Write.ImpliedTag D.target s k fs)
    (same : part.layout = layout_for D c)
    (locality : ∀ f ∈ fs, ReadsWithin f.layout)
    (fit : ∀ f ∈ fs, f.offset + f.layout.size ≤ s.size)
    (sep : ∀ f ∈ fs, f = part ∨ Write.apart (field_range part) (field_range f)) :
    WritablePart D parent (part.offset + d) child (.selected k) (StillSelected D parent k) := by
  refine ⟨read.trans inner.read,?_⟩
  intro base old new after before valid put keep
  obtain ⟨value,rest⟩ := replaceWithin read inner before valid put keep
  obtain ⟨v,decoded,⟨layout,bytes,enc⟩,seen⟩ := before
  obtain ⟨owner,vs,rfl⟩ := Origin.tagged_iff.mp seen
  let full := fun xs => overwrite (range 0 s.size) xs (fun _ => .uninit)
  have eq : layout_for D parent = aggregate_layout D.target parent s := by simp [layout_for,rep]
  have size : (layout_for D parent).size = s.size := by rw [eq]; rfl
  rw [eq] at decoded
  change decode_aggregate D.target parent s (full old) = some (.aggregate owner k vs) at decoded
  rw [decode_aggregate] at decoded
  obtain ⟨t,tag,more⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨fields,get,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨values,oldFields,e⟩ := Option.bind_eq_some_iff.mp more
  cases Option.some.inj e
  cases Option.some.inj (get.symm.trans branch)
  simp only [eq,aggregate_layout,same_type,decide_true,Bool.cond_true,encode_variant] at enc
  obtain ⟨fs',get',more⟩ := Option.bind_eq_some_iff.mp enc
  cases Option.some.inj (get'.symm.trans get)
  obtain ⟨data,write,success⟩ := Option.bind_eq_some_iff.mp more
  have previous := fieldValid_iff.mpr ⟨_,oldFields,_,write⟩
  obtain ⟨result,newFields,raw,encoded⟩ :=
    fieldValid_iff.mp (replace_fields same locality fit sep size previous value (fun _ _ => rfl) rest)
  have unchanged : read_variant s D.target (from_offset s.tag.start (full after)) = some k := by
    rcases preserve with apart | implies
    case inr => exact implies _ _ newFields
    rw [← tag]
    simp only [read_variant]
    congr 1
    apply read_number_eq
    intro i hi
    rw [from_offset,from_offset]
    have inside : s.tag.start + i < s.size := by omega
    simp only [full,loaded inside]
    apply keep _ (by omega)
    exact Write.apart_outside apart i hi
  refine ⟨.aggregate parent k result,?_,⟨layout,?_⟩,result,rfl⟩
  · rw [eq]
    change decode_aggregate D.target parent s (full after) = _
    simp only [decode_aggregate,unchanged]
    simp [get,full,newFields]
  · obtain ⟨bs,ok⟩ := retag success raw
    exact ⟨bs,by simp [eq,aggregate_layout,same_type,encode_variant,get,encoded,ok]⟩

open Rattle.Assertions Rattle.Denotation Rattle.Triples Rattle.Triples.State
open Rust.Transfers Rust.Proofs

private theorem agree_bytes {C : Type} {p : Pointer} {n : Nat} {xs ys : Bytes}
    (agree : ∀ i, i < n → xs i = ys i) :
    bytes_at C .whole p n xs = bytes_at C .whole p n ys := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change byte_at C .whole (offset_by p n) (xs n) ∗ bytes_at C .whole p n xs =
      byte_at C .whole (offset_by p n) (ys n) ∗ bytes_at C .whole p n ys
    rw [agree n (by omega),ih (fun i h => agree i (by omega))]

private theorem written_at {xs ys : Bytes} {i n : Nat} (hi : i < n) :
    overwrite (range off n) ys xs (off+i) = ys i := by
  have inside : in_range (range off n) (off+i) = true := by
    simp [in_range,range,end_of,leb,ltb,Nat.ble_eq,Nat.blt_eq,hi]
  rw [overwrite,inside]
  simp [range]

/-- The frame covers exactly the other bytes and therefore survives
    replacement, including an unaligned prefix and trailing padding. -/
theorem bytes_replacement (C : Type) (p : Pointer) (xs : Bytes) {size n : Nat}
    (fit : off + n ≤ size) :
    ∃ rest, bytes_at C .whole p size xs =
        bytes_at C .whole (offset_by p off) n (from_offset off xs) ∗ rest ∧
      ∀ ys, bytes_at C .whole p size (overwrite (range off n) ys xs) =
        bytes_at C .whole (offset_by p off) n ys ∗ rest := by
  let k := size - (off + n)
  have total : size = off + (n + k) := by unfold k; omega
  let suffix := offset_by (offset_by p off) n
  refine ⟨bytes_at C .whole p off xs ∗
    bytes_at C .whole suffix k (from_offset n (from_offset off xs)),?_,?_⟩
  · rw [total,bytes_append C _ _ off (n + k),bytes_append C _ _ n k]
    rw [← sep_assoc,sep_comm (bytes_at C .whole p off xs),sep_assoc]
  · intro ys
    let after := overwrite (range off n) ys xs
    have pre : bytes_at C .whole p off after = bytes_at C .whole p off xs := by
      apply agree_bytes
      intro i hi
      have out : in_range (range off n) i = false := outside.mpr (by omega)
      simp [after,overwrite,out]
    have tail : bytes_at C .whole suffix k (from_offset n (from_offset off after)) =
        bytes_at C .whole suffix k (from_offset n (from_offset off xs)) := by
      apply agree_bytes
      intro i _
      have out : in_range (range off n) (off + (n+i)) = false := outside.mpr (by omega)
      simp [after,from_offset,overwrite,out]
    have mid : bytes_at C .whole (offset_by p off) n (from_offset off after) =
        bytes_at C .whole (offset_by p off) n ys := agree_bytes fun _ h => written_at h
    rw [total,bytes_append C _ _ off (n + k),bytes_append C _ _ n k,pre,mid,tail]
    rw [← sep_assoc,sep_comm (bytes_at C .whole p off xs),sep_assoc]

/-- Replacement needs a full share of the enclosing value. The old
    refinement may be forgotten, since only the parent type is stable
    under every well-typed update. -/
theorem WritablePart.storeCell {C : Type} {F : Frame D} {L : Logic (space C)}
    {claim : Claim} {m : RunClaims} {p : Pointer} {l : Locals} {place : Place}
    {src : Operand} {v : Value} {rest : Pred C} {prior next : Value → Prop}
    {o : Origin} {post : Value → Prop} (part : WritablePart D parent off c o post) (base : Local → Pointer)
    (machine : L.machine_state = machine_state C m)
    (loc : Located F l place (offset_by p off) c) (layout : HasLayout D c)
    (can : Storable D c) (read : Denotation.read (context_for F) l src = some v)
    (typed : HasType D c v)
    (oldType : ∀ w, prior w → HoldsValue D base o parent w) (newType : ∀ w, post w → next w) :
    Triple L claim (ReferentAs C D parent prior true (.ptr p) ∗ rest)
      (run_statement (context_for F) F.locals (.store place src) l)
      (fun r => given (r = .normally l) (ReferentAs C D parent next true (.ptr p) ∗ rest)) := by
  apply (Write.store_into machine loc layout (can v typed) read ?_).sound
  rintro view bank ⟨left,right,join,⟨p',q,old,⟨same,aligned,value,dec,ty⟩,owns⟩,carried⟩
  cases same
  obtain ⟨other,split,restore⟩ := bytes_replacement C p old part.read.fits
  have raw : (bytes_at C .whole p (layout_for D parent).size old ∗ rest).holds view bank :=
    ⟨left,right,join,owns,carried⟩
  rw [split,sep_assoc] at raw
  refine ⟨from_offset off old,other ∗ rest,part.read.aligned _ aligned,raw,?_⟩
  intro new _ valid
  rw [← sep_assoc,← restore]
  rintro u r ⟨x,y,j,updated,carry⟩
  let after := overwrite (range off (layout_for D c).size) new old
  have good : DecodesAs D parent post after := part.replace base old new after ⟨value,dec,oldType value ty⟩ valid
    (fun _ h => written_at h) (fun _ _ out => by simp [after,overwrite,out])
  obtain ⟨w,decode,type⟩ := good
  exact ⟨x,y,j,⟨p,q,after,⟨rfl,aligned,w,decode,newType w type⟩,updated⟩,carry⟩

theorem WritablePart.stack {o} (part : WritablePart D parent off c o) :
    StackWritable D parent off c o := by
  refine ⟨part.read.stack,?_⟩
  intro base old new _ _ before written
  exact part.replace base old new _ before written (fun _ h => written_at h)
    (fun _ _ out => by simp [overwrite,out])

theorem StackWritable.store {C : Type} {F : Frame D} {L : Logic (space C)}
    {claim : Claim} {m : RunClaims} {base : Local → Pointer} {i : Local} {p : Pointer}
    {slots : Slots C} {l : Locals} {place : Place} {init : Local → Bool}
    {src : Operand} {v : Value} {sources : Sources}
    (part : StackWritable D parent off c (sources i))
    (machine : L.machine_state = machine_state C m)
    (home : Home D base slots i parent p) (ready : init i = true)
    (loc : Located F l place (offset_by p off) c) (layout : HasLayout D c)
    {input output : Origin} (can : Stores D c input)
    (sameValue : input.Holds base v) (read : Denotation.read (context_for F) l src = some v)
    (typed : HasType D c v)
    (post
      : ∀ w,
          HasType D parent w
          → ∀ old new bytes,
              DecodesAs D parent (HoldsValue D base (sources i) parent) old
              → bytes = overwrite (range off (layout_for D c).size) new old
              → DecodesAs D parent (HoldsValue D base (.known w) parent) bytes
              → DecodesAs D c (HoldsValue D base input c) (from_offset off bytes)
              → output.Holds base w)
    : Triple L claim (slots sources init)
      (run_statement (context_for F) F.locals (.store place src) l)
      (fun r => given (r = .normally l) (slots (Rust.Storage.replace sources i output) init)) := by
  obtain ⟨rest,eq,after⟩ := home sources init
  have same : Transfers.set init i = init := by
    funext j
    by_cases e : j = i <;> simp [Transfers.set,e,ready]
  rw [same] at after
  rw [eq,ready,after]
  apply (Write.store_into machine loc layout (encode_home can typed sameValue) read ?_).sound
  rintro view bank ⟨left,right,join,⟨old,⟨aligned,wf,valid⟩,owns⟩,carried⟩
  obtain ⟨other,split,restore⟩ := bytes_replacement C p old part.read.fits
  have raw : (bytes_at C .whole p (layout_for D parent).size old ∗ rest).holds view bank :=
    ⟨left,right,join,owns,carried⟩
  rw [split,sep_assoc] at raw
  refine ⟨from_offset off old,other ∗ rest,part.read.aligned _ aligned,raw,?_⟩
  intro new ok written
  rw [← sep_assoc,← restore]
  rintro u r ⟨x,y,j,updated,carry⟩
  obtain ⟨v',dec,typed',origin⟩ := written
  obtain ⟨w,decode,ty⟩ := part.replace base old new wf ok valid ⟨v',dec,typed'⟩
  refine ⟨x,y,j,⟨_,⟨aligned,Octets.patch _ ok wf,w,decode,ty,
    post w ty old new _ valid rfl ⟨w,decode,ty,rfl⟩ ⟨v',?_,typed',origin⟩⟩,updated⟩,carry⟩
  rw [← dec]
  congr 1
  funext i
  by_cases hi : i < (layout_for D c).size
  · rw [loaded hi,loaded hi]
    exact written_at hi
  · have out : in_range (range 0 (layout_for D c).size) i = false := outside.mpr (by omega)
    simp only [overwrite,out]

/-- The last store leaves its exact byte interval available for a read.
    Returning those bytes restores the enclosing allocation and frame. -/
def Written (D : Declarations) (base : Local → Pointer) (c : Concrete) (p : Pointer)
    (v : Value) {C : Type} (restored : Pred C) : Pred C :=
  someA fun xs : Bytes => someA fun rest : Pred C =>
    let owned := bytes_at C .whole p (layout_for D c).size xs ∗ rest
    given (p.address % (layout_for D c).align = 0 ∧
      DecodesAs D c (HoldsValue D base (.known v) c) xs ∧ Entails owned restored) owned

variable {C : Type} {F : Frame D} {L : Logic (space C)} {claim : Claim} {m : RunClaims}
  {base : Local → Pointer} {l : Locals} {place : Place} {p : Pointer} {v : Value} {Q : Pred C}

theorem Written.restore : Entails (Written D base c p v Q) Q := by
  rintro view r ⟨_,_,⟨_,_,put⟩,holds⟩
  exact put view r holds

theorem Written.read {x : Local} {w : Value}
    (part : PartOf D c (.known v) d child (.known w))
    (machine : L.machine_state = machine_state C m)
    (atPlace : Located F l place (offset_by p d) child)
    (layout : HasLayout D child) (dest : local_type F x = some child) :
    Triple L claim (Written D base c p v Q)
      (run_statement (context_for F) F.locals (.assign x (.load place)) l)
      (fun r => given (∃ z, HoldsValue D base (.known w) child z ∧
        r = .normally (Denotation.update l x z)) (Written D base c p v Q)) := by
  apply (Read.load_from (accept := HoldsValue D base (.known w) child) (fun _ h => h.1)
    machine atPlace layout dest ?_).sound
  rintro view bank ⟨bytes,rest,⟨aligned,decoded,put⟩,raw⟩
  change (bytes_at C .whole p (layout_for D c).size bytes ∗ rest).holds view bank at raw
  obtain ⟨other,split⟩ := bytes_part C .whole p bytes part.fits
  rw [split,sep_assoc] at raw
  refine ⟨.whole,from_offset d bytes,other ∗ rest,part.aligned _ aligned,
    part.decode _ _ decoded,raw,?_⟩
  rw [← sep_assoc,← split]
  exact fun _ _ h => ⟨bytes,rest,⟨aligned,decoded,put⟩,h⟩

theorem WriteTarget.store {i : Local} {slots : Slots C} {init : Local → Bool}
    {src : Operand} {sources : Sources}
    (target : WriteTarget D parent (init i) off c)
    (machine : L.machine_state = machine_state C m)
    (home : Home D base slots i parent p)
    (loc : Located F l place (offset_by p off) c) (layout : HasLayout D c)
    (can : Write.RoundTrip (layout_for D c)) (read : Denotation.read (context_for F) l src = some v)
    (typed : HasType D c v) :
    Triple L claim (slots sources init)
      (run_statement (context_for F) F.locals (.store place src) l)
      (fun r => given (r = .normally l) (Written D base c (offset_by p off) v
        (slots (Rust.Storage.replace sources i .value) (Transfers.set init i)))) := by
  obtain ⟨rest,eq,after⟩ := home sources init
  rw [eq,after]
  apply (Write.store_into machine loc layout (encode_home (base := base) (o := .known v) can typed rfl)
    read ?_).sound
  intro view bank before
  cases target with
  | whole =>
    obtain ⟨left,right,join,slot,held⟩ := before
    obtain ⟨aligned,old,bytes⟩ := release_contents _ _ slot
    have zero : offset_by p 0 = p := by simp [offset_by]
    rw [zero]
    refine ⟨old,rest,aligned,⟨left,right,join,bytes,held⟩,?_⟩
    intro new ok valid u r owns
    refine ⟨new,rest,⟨aligned,valid,?_⟩,owns⟩
    rintro _ _ ⟨x,y,j,now,carry⟩
    obtain ⟨w,decoded,hw,_⟩ := valid
    exact ⟨x,y,j,⟨new,⟨aligned,ok,w,decoded,hw,trivial⟩,now⟩,carry⟩
  | field ready part =>
    rw [ready] at before
    obtain ⟨left,right,join,⟨old,⟨aligned,wf,value,dec,ty⟩,owns⟩,carried⟩ := before
    obtain ⟨other,split,restore⟩ := bytes_replacement C p old part.read.fits
    have raw : (bytes_at C .whole p (layout_for D parent).size old ∗ rest).holds view bank :=
      ⟨left,right,join,owns,carried⟩
    rw [split,sep_assoc] at raw
    refine ⟨from_offset off old,other ∗ rest,part.read.aligned _ aligned,raw,?_⟩
    intro new ok valid u r written
    refine ⟨new,other ∗ rest,⟨part.read.aligned _ aligned,valid,?_⟩,written⟩
    rw [← sep_assoc,← restore]
    rintro _ _ ⟨x,y,j,updated,carry⟩
    obtain ⟨w,decoded,hw,_⟩ := valid
    let changed := overwrite (range off (layout_for D c).size) new old
    obtain ⟨v',decode,type⟩ := part.replace base old new changed
      ⟨value,dec,ty.1,trivial⟩ ⟨w,decoded,hw⟩ (fun _ h => written_at h)
      (fun _ _ out => by simp [changed,overwrite,out])
    exact ⟨x,y,j,⟨changed,⟨aligned,Octets.patch _ ok wf,v',decode,type,trivial⟩,updated⟩,carry⟩

end Rust.Storage
