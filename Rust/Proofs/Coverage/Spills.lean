-- Local: Reflect the layout obligations for storing typed Rattle locals.
module

public import Rust.Proofs.Compatibility.References.Variants
public import Rust.Proofs.Compatibility.Storage.Products

@[expose] public section
namespace Rust.Coverage
open Rattle Rattle.Language Rattle.Sep.Statements Rust.References

def scalarSpill : Ty → Bool
  | .unit | .bool | .int _ | .float _ | .raw_pointer | .non_null => true
  | _ => false

theorem scalarSpill_sound {t : Ty} (D : Declarations) (supported : scalarSpill t) :
    Write.RoundTrip (layout_for D (.scalar t)) := by
  cases t <;> try contradiction
  case unit =>
    intro v bytes enc nans
    cases v <;> first | contradiction | exact ⟨_,rfl,fun _ _ => rfl⟩
  case bool => exact Write.bool_roundtrip D.target
  case int k => exact Write.integer_roundtrip D.target k
  case float fmt => exact Write.float_roundtrip D.target fmt
  case raw_pointer => exact Write.pointer_roundtrip D.target 0
  case non_null => exact Write.pointer_roundtrip D.target 1

def covers (fs : List Field) (ts : List Concrete) (off : Nat)
    (can : Concrete → Nat → Bool) : Bool :=
  (List.range fs.length).any fun j => (fs[j]?).any fun f => (ts[j]?).any fun c =>
    decide (f.offset ≤ off) && can c (off - f.offset)

theorem covers_sound {D : Declarations} {s k} {fs ts off can} (ok : covers fs ts off can)
    (ls : fs.map Field.layout = ts.map (layout_for D))
    (hyp : ∀ c offset, can c offset → Write.Selects D.target s k offset (layout_for D c)) :
    Write.FieldsSelect D.target s k off fs := by
  simp only [covers,List.any_eq_true,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨j,_,f,field,c,ty,fit,test⟩ := ok
  have eq := congrArg (fun xs : List Layout => xs[j]?) ls
  simp only [List.getElem?_map,field,ty,Option.map_some,Option.some.injEq] at eq
  exact Write.Selects.field (List.mem_of_getElem? field) fit (by rw [eq]; exact hyp _ _ test)

/-- Prove a discriminant from any field at the required offset, including
    valid Boolean bytes, non-null pointers and nested tagged products. -/
def selects (D : Declarations) (s : Shape) (k : Nat) : Nat → Concrete → Nat → Bool
  | 0,_,_ => false
  | n + 1,c,off =>
    match c with
    | .scalar .bool => decide (off = 0 ∧ s.tag.size = 1 ∧
        variant_of_tag s 0 = some k ∧ variant_of_tag s 1 = some k)
    | .scalar .non_null => decide (off = 0 ∧ s.tag.size = word_bytes D.target ∧ s.untagged = some k ∧
        ∀ x ∈ s.tags, x = none ∨ x = some 0)
    | _ =>
      Layouts.plain D c &&
      (variants_of D c).any fun vs => (shape_of D c).any fun inner =>
        leb inner.size (max_type_size D.target) &&
        (List.range inner.variants.length).all fun i =>
          (decide (inner.untagged ≠ some i ∧ inner.tag.start = off ∧ inner.tag.size = s.tag.size) &&
            inner.tags.all fun z => z.isNone || z.any fun x => decide (variant_of_tag s x = some k)) ||
          (vs[i]?).any fun ts => (inner.variants[i]?).any fun fs =>
            decide (fs.length = ts.length) && covers fs ts off (selects D s k n)

theorem selects_sound {D s k n c off} (ok : selects D s k n c off) :
    Write.Selects D.target s k off (layout_for D c) := by
  induction n generalizing c off with
  | zero => contradiction
  | succ n ih =>
    unfold selects at ok
    split at ok
    · obtain ⟨rfl,size,zero,one⟩ := of_decide_eq_true ok
      exact Write.Selects.boolean size zero one
    · obtain ⟨rfl,word,defaultTag,tags⟩ := of_decide_eq_true ok
      exact Write.Selects.pointer word defaultTag tags
    · simp only [Bool.and_eq_true,Option.any_eq_true,List.all_eq_true,decide_eq_true_eq,
        Bool.or_eq_true] at ok
      obtain ⟨plain,vs,types,inner,layout,small,test⟩ := ok
      have rep := Layouts.representation plain layout (by simp [if_small,only_if,small])
      rw [layout_for,rep,Option.getD_some]
      apply Write.Selects.aggregate
      intro i fs parts
      have within : i < inner.variants.length := (List.getElem?_eq_some_iff.mp parts).choose
      rcases test i (List.mem_range.mpr within) with ⟨⟨absent,start,size⟩,tags⟩ | ⟨ts,ty,actual,h,size,field⟩
      · exact .inl ⟨absent,start,size,fun j mem => by simpa using tags (some j) mem⟩
      cases Option.some.inj (h.symm.trans parts)
      exact .inr (covers_sound field (Layouts.fields plain types layout ty h size) (fun _ _ => ih))

def checkNiche (D : Declarations) (s : Shape) (i : Nat) (fs : List Field)
    (ts : List Concrete) : Bool :=
  (tag_of_variant s i).isNone && covers fs ts s.tag.start (selects D s i (D.limits.max_type_depth + 1))

theorem checkNiche_sound {D s i fs ts} (ok : checkNiche D s i fs ts)
    (ls : fs.map Field.layout = ts.map (layout_for D)) : Write.TagValid D.target s i fs := by
  obtain ⟨absent,field⟩ := Bool.and_eq_true_iff.mp ok
  exact .inr ⟨Option.isNone_iff_eq_none.mp absent,
    covers_sound field ls (fun _ _ => selects_sound)⟩

/-- For fields in layout order, the end of the preceding field is a
    lower bound on every remaining offset. This avoids comparing every
    pair of elements when spilling a long array. -/
def orderedFields (size : Nat) : Nat → List Field → Bool
  | start,[] => decide (start ≤ size)
  | start,f :: fs =>
    decide (start ≤ f.offset) && orderedFields size (f.offset + f.layout.size) fs

private theorem orderedFields_sound {s : Shape} {start fs}
    (ok : orderedFields s.size start fs) :
    start ≤ s.size ∧ (∀ f ∈ fs, start ≤ f.offset) ∧ Write.fitsFields s fs := by
  simp only [Write.fitsFields,decide_eq_true_eq]
  induction fs generalizing start with
  | nil => simpa [orderedFields] using ok
  | cons f fs ih =>
    simp only [orderedFields,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨bound,lower,fits,apart⟩ := ih ok.2
    have prior := Nat.le_trans ok.1 (Nat.le_add_right f.offset f.layout.size)
    rw [List.pairwise_cons]
    refine ⟨Nat.le_trans prior bound,?_,?_,?_,apart⟩
    · intro g mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ok.1
      exact Nat.le_trans prior (lower g mem)
    · intro g mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact bound
      exact fits g mem
    · intro g mem
      exact decide_eq_true (Or.inr (Or.inr (Or.inl (lower g mem))))

def fieldBounds (s : Shape) (fs : List Field) :=
  orderedFields s.size 0 fs || Write.fitsFields s fs

theorem fieldBounds_eq (s : Shape) (fs : List Field) :
    fieldBounds s fs = Write.fitsFields s fs := by
  unfold fieldBounds
  cases h : orderedFields s.size 0 fs with
  | false => rfl
  | true => rw [(orderedFields_sound (s := s) h).2.2]; rfl

def checkFields (D : Declarations) (s : Shape) (vs : List (List Concrete)) (can : Concrete → Bool)
    (i : Nat) : Bool :=
  match vs[i]?,s.variants[i]? with
  | some ts,some fs =>
    decide (fs.length = ts.length) && fieldBounds s fs &&
      (Write.fitsTag s i fs || checkNiche D s i fs ts) && ts.all can
  | _,_ => false

private theorem orderedArray (l : Layout) (n start limit : Nat)
    (fits : start + n * l.size ≤ limit) :
    orderedFields limit start (elements l start n) = true := by
  induction n generalizing start with
  | zero => simpa [orderedFields,elements] using fits
  | succ n ih =>
    rw [Nat.succ_mul] at fits
    simp only [elements,orderedFields,decide_eq_true (Nat.le_refl _),Bool.true_and]
    exact ih _ (by omega)

private theorem arrayRoundTrip {D : Declarations} {c count}
    (ok : Layouts.arrayFits D c count)
    (child : count ≠ 0 → Write.RoundTrip (layout_for D c)) :
    Write.RoundTrip (layout_for D (.array_of c count)) := by
  obtain ⟨l,shape,small,same⟩ := Layouts.arrayShape ok
  have rep := Layouts.representation (by rfl) shape (by simp [if_small,only_if,small])
  rw [layout_for,rep,Option.getD_some]
  apply Write.aggregate_roundtrip
  intro k fs parts
  cases k with
  | succ => simp [array_shape] at parts
  | zero =>
    cases Option.some.inj parts
    have order := orderedArray l count 0 (count * l.size) (by simp)
    refine ⟨(orderedFields_sound (s := array_shape l count) order).2.2,Or.inl rfl,?_⟩
    intro field mem
    have all := Layouts.fields (c := .array_of c count) (k := 0)
      (vs := [Language.«repeat» count c]) rfl rfl shape rfl rfl (Layouts.arrayLengths l count 0 c)
    have found : field.layout ∈ (Language.«repeat» count c).map (layout_for D) :=
      all ▸ List.mem_map_of_mem mem
    obtain ⟨t,member,eq⟩ := List.mem_map.mp found
    have repeated : ∀ n, t ∈ Language.«repeat» n c → t = c := by
      intro n
      induction n with
      | zero => simp [Language.«repeat»]
      | succ n ih =>
        intro h
        exact (List.mem_cons.mp h).elim id ih
    rw [← eq,repeated count member]
    exact child (by intro h; simp [h,Language.«repeat»] at member)

private theorem readBytes (n : Nat) (xs ys : Bytes)
    (agree : ∀ i, i < n → xs i = ys i) : to_list n xs = to_list n ys := by
  induction n generalizing xs ys with
  | zero => rfl
  | succ n ih =>
    rw [to_list,to_list,agree 0 (by omega)]
    exact congrArg (List.cons _) (ih _ _ fun i h => agree (i+1) (by omega))

private theorem exactBytes (xs : List Byte) (ys : Bytes)
    (same : ∀ i, i < xs.length → ys i = from_list xs i) :
    to_list xs.length ys = xs := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,to_list,same 0 (by simp)]
    exact congrArg (List.cons x) (ih (fun i => ys (i+1)) fun i h =>
      same (i+1) (by simpa using h))

/-- A MaybeUninit value records the bytes themselves, including any
    uninitialized bytes and pointer provenance. Its inner type must
    have a layout. No decoding of those bytes as the inner type is needed. -/
theorem maybeStorage {D : Declarations} {t : Concrete}
    (valid : (layout_within D D.limits.max_type_depth t).isSome) :
    Storage.ReadsWithin (layout_for D (.maybe_uninit_of t)) ∧
    Write.RoundTrip (layout_for D (.maybe_uninit_of t)) := by
  obtain ⟨inner,get⟩ := Option.isSome_iff_exists.mp valid
  have layout : layout_for D (.maybe_uninit_of t) = maybe_uninit_layout t inner := by
    simp [layout_for,layout_of,layout_within,get,Language.bind]
  rw [layout]
  constructor
  · intro xs ys agree
    simp only [maybe_uninit_layout] at agree ⊢
    rw [readBytes inner.size xs ys agree]
  intro v bytes enc nans
  cases v <;> try contradiction
  case any_bytes own xs =>
    simp [maybe_uninit_layout,same_type,only_if,eqb] at enc
    obtain ⟨rfl,⟨size,allowed⟩,_⟩ := enc
    refine ⟨from_list xs,?_,?_⟩
    · simp [maybe_uninit_layout,same_type,only_if,eqb,size,allowed]
    · intro ys same
      simp only [maybe_uninit_layout,← size] at same ⊢
      rw [exactBytes xs ys same]

/-- The recursion budget limits certificate search only. Each accepted
    variant is checked independently, including variants with no fields. -/
def checkSpill (D : Declarations) : Nat → Concrete → Bool
  | 0,_ => false
  | n + 1,c =>
    match c with
    | .scalar t => scalarSpill t
    | .maybe_uninit_of t => (layout_within D D.limits.max_type_depth t).isSome
    | .array_of t count => Layouts.arrayFits D t count && (count == 0 || checkSpill D n t)
    | _ =>
      Layouts.plain D c &&
      (variants_of D c).any fun vs => (shape_of D c).any fun shape =>
        leb shape.size (max_type_size D.target) &&
        (List.range shape.variants.length).all (checkFields D shape vs (checkSpill D n))

theorem checkSpill_sound {D : Declarations} {n c} (ok : checkSpill D n c) :
    Write.RoundTrip (layout_for D c) := by
  induction n generalizing c with
  | zero => contradiction
  | succ n ih =>
    unfold checkSpill at ok
    split at ok
    · exact scalarSpill_sound D ok
    · exact (maybeStorage ok).2
    · obtain ⟨fits,child⟩ := Bool.and_eq_true_iff.mp ok
      refine arrayRoundTrip fits fun ne => ih ?_
      simpa [ne] using child
    · simp only [Bool.and_eq_true,Option.any_eq_true,List.all_eq_true] at ok
      obtain ⟨plain,vs,types,shape,layout,small,test⟩ := ok
      have rep := Layouts.representation plain layout (by simp [if_small,only_if,small])
      rw [layout_for,rep,Option.getD_some]
      apply Write.aggregate_roundtrip
      intro i fs parts
      have within : i < shape.variants.length := (List.getElem?_eq_some_iff.mp parts).choose
      specialize test i (List.mem_range.mpr within)
      cases h : vs[i]? with
      | none => simp [checkFields,h] at test
      | some ts =>
        simp only [checkFields,h,parts,fieldBounds_eq,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at test
        obtain ⟨⟨⟨size,fit⟩,tag⟩,each⟩ := test
        have all := Layouts.fields plain types layout h parts size
        refine ⟨fit,(Bool.or_eq_true_iff.mp tag).elim Or.inl (fun x => checkNiche_sound x all),?_⟩
        intro f mem
        have found : f.layout ∈ ts.map (layout_for D) := all ▸ List.mem_map_of_mem mem
        obtain ⟨t,member,equal⟩ := List.mem_map.mp found
        rw [← equal]
        exact ih (each t member)

end Rust.Coverage
