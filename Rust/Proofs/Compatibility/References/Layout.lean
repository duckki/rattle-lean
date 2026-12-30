-- Local: Link Rattle's recursive layout computation to the field types of a variant.
module

public import Rust.Proofs.Compatibility.References.Products
public import Rust.Proofs.Typing.References.Types

@[expose] public section
namespace Rust.References.Layouts
open Rattle Rattle.Language Rattle.Sep.Statements

private theorem extends_traverse {α β : Type} {f g : α → Option β}
    (step : ∀ i x, f i = some x → g i = some x)
    (xs : List α) (ys : List β) (h : Language.traverse f xs = some ys) :
    Language.traverse g xs = some ys := by
  induction xs generalizing ys with
  | nil => exact h
  | cons a xs ih =>
    cases head : f a with
    | none => simp [Language.traverse,head,Language.bind] at h
    | some b =>
      cases tail : Language.traverse f xs with
      | none => simp [Language.traverse,head,tail,Language.bind] at h
      | some bs =>
        simpa only [Language.traverse,step _ _ head,ih _ tail,Language.bind] using
          (show some (b :: bs) = some ys from by
            simpa only [Language.traverse,head,tail,Language.bind] using h)

variable {D : Declarations} {c : Concrete} {k : Nat}

private theorem extends_shape {f g : Concrete → Option Layout}
    (step : ∀ i x, f i = some x → g i = some x) {s : Shape}
    (h : shape_by D f c = some s) : shape_by D g c = some s := by
  cases c <;> simp only [shape_by] at h ⊢ <;> try contradiction
  case array_of t n =>
    cases x : f t with
    | none => simp [x,Language.bind] at h
    | some l => rw [step _ _ x]; rwa [x] at h
  case simd_of t n =>
    cases x : only_if (is_vector t n) t with
    | none => simp [x,Language.bind] at h
    | some u =>
      cases y : f u with
      | none => simp [x,y,Language.bind] at h
      | some l => simpa [x,step _ _ y,Language.bind] using
          (show some {array_shape l n with align := n * l.size} = some s by
            simpa [x,y,Language.bind] using h)
  case instance_of id args =>
    obtain ⟨defn,defEq,more⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs,varEq,more⟩ := Option.bind_eq_some_iff.mp more
    refine Option.bind_eq_some_iff.mpr ⟨defn,defEq,Option.bind_eq_some_iff.mpr ⟨vs,varEq,?_⟩⟩
    cases eq : Language.traverse (Language.traverse f) vs with
    | none => simp [eq,Language.bind] at more
    | some ls =>
      rw [extends_traverse (extends_traverse step) vs ls eq]
      rwa [eq] at more

private theorem extends_composite {f g : Concrete → Option Layout}
    (step : ∀ i x, f i = some x → g i = some x) {l : Layout}
    (h : composite_layout D f c = some l) : composite_layout D g c = some l := by
  simp only [composite_layout] at *
  cases eq : shape_by D f c with
  | none => simp [eq,Language.bind] at h
  | some s =>
    rw [extends_shape step eq]
    rwa [eq] at h

/-- Increasing the recursion limit preserves every successful layout, including
    the encoders and decoders. A field seen one level down thus uses the same
    representation as a stand-alone operand. -/
theorem deeper (n : Nat) (t : Concrete) (l : Layout)
    (h : layout_within D n t = some l) : layout_within D (n+1) t = some l := by
  induction n generalizing t l with
  | zero => contradiction
  | succ n ih =>
    cases t <;> rw [layout_within] at h ⊢
    case scalar => exact h
    case maybe_uninit_of t =>
      cases x : layout_within D n t with
      | none => simp [x,Language.bind] at h
      | some v => rw [ih _ _ x]; rwa [x] at h
    case instance_of id args =>
      obtain ⟨defn,eq,more⟩ := Option.bind_eq_some_iff.mp h
      refine Option.bind_eq_some_iff.mpr ⟨defn,eq,?_⟩
      cases x : composite_layout D (layout_within D n) (.instance_of id args) with
      | none => simp [x,Language.bind] at more
      | some v =>
        rw [extends_composite ih x]
        rwa [x] at more
    all_goals first | exact extends_composite ih h | simp

private theorem child_types {ts : List Concrete} {ls : List Layout}
    (children : Language.traverse (layout_within D D.limits.max_type_depth) ts = some ls) :
    ls = ts.map (layout_for D) := by
  induction ts generalizing ls with
  | nil => exact (Option.some.inj children).symm
  | cons c ts ih =>
    cases h : layout_within D D.limits.max_type_depth c with
    | none => simp [Language.traverse,h,Language.bind] at children
    | some l =>
      cases more : Language.traverse (layout_within D D.limits.max_type_depth) ts with
      | none => simp [Language.traverse,h,more,Language.bind] at children
      | some rest =>
        have head : layout_of D c = some l := deeper _ _ _ h
        simp only [Language.traverse,h,more,Language.bind,Option.some.injEq] at children
        rw [← children,ih more]
        simp [layout_for,head]

theorem traverse_at {α β : Type} {f : α → Option β} {xs ys x} {i : Nat}
    (computed : Language.traverse f xs = some ys) (member : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ f x = some y := by
  induction xs generalizing i ys with
  | nil => simp at member
  | cons a xs ih =>
    cases h : f a with
    | none => simp [Language.traverse,h,Language.bind] at computed
    | some b =>
      cases rest : Language.traverse f xs with
      | none => simp [Language.traverse,h,rest,Language.bind] at computed
      | some bs =>
        simp only [Language.traverse,h,rest,Language.bind,Option.some.injEq] at computed
        subst ys
        cases i with
        | zero =>
          cases Option.some.inj member
          exact ⟨_,rfl,h⟩
        | succ n => exact ih (ys := bs) (i := n) rest member

private theorem paired_at {α β γ : Type} {f : α → β → γ} {xs ys z y} {i : Nat}
    (part : (pair_up f xs ys)[i]? = some z) (idx : ys[i]? = some y) :
    ∃ x, z = f x y := by
  induction xs generalizing i ys with
  | nil => simp [pair_up] at part
  | cons a xs ih =>
    cases ys with
    | nil => simp at idx
    | cons b ys =>
      cases i with
      | zero =>
        cases Option.some.inj idx
        exact ⟨a,(Option.some.inj part).symm⟩
      | succ => exact ih part idx

private theorem paired_layouts (offsets : List Nat) (ls : List Layout)
    (size : (pair_up Field.mk offsets ls).length = ls.length) :
    (pair_up Field.mk offsets ls).map Field.layout = ls := by
  induction ls generalizing offsets with
  | nil => cases offsets <;> rfl
  | cons l ls ih =>
    cases offsets with
    | nil => simp [pair_up] at size
    | cons a offsets =>
      simp only [pair_up,List.length_cons,Nat.succ.injEq] at size
      exact congrArg (List.cons l) (ih offsets size)

private theorem arranged {vs defn shape args id types fs}
    (lookup : D.types id = some defn)
    (variants : variants_of D (.instance_of id args) = some vs)
    (computed : shape_of D (.instance_of id args) = some shape)
    (atType : vs[k]? = some types)
    (atField : shape.variants[k]? = some fs)
    (size : fs.length = types.length) :
    fs.map Field.layout = types.map (layout_for D) := by
  simp only [shape_of,shape_by,lookup,variants,Option.bind_eq_bind,Option.bind_some] at computed
  cases h : Language.traverse
      (Language.traverse (layout_within D D.limits.max_type_depth)) vs with
  | none => simp [h,Language.bind] at computed
  | some ls =>
    obtain ⟨raw,part,fields⟩ := traverse_at h atType
    have eq := child_types fields
    simp only [h,Language.bind,arrange,only_if] at computed
    have only {b : Bool} {t : Shape} (ok : cond b (some t) none = some shape) : t = shape := by
      cases b <;> simp_all only [Bool.cond_false, Bool.cond_true,Option.some.injEq, reduceCtorEq]
    have same := only computed
    cases same
    obtain ⟨offsets,paired⟩ := paired_at (f := pair_up Field.mk) atField part
    rw [paired] at size ⊢
    rw [paired_layouts offsets raw (by rw [size,eq,List.length_map]),eq]

/-- Plain instances inherit the encoding of their declared variants. Range
    restrictions and hidden niches require their own representation argument. -/
def plain (D : Declarations) : Concrete → Bool
  | .instance_of id _ => (D.types id).any fun defn =>
      defn.repr.valid.isNone && !defn.hides_niche
  | .array_of .. => true
  | _ => false

/-- The shape of an array depends on one element layout and a count.
    Checking the representation need not traverse the field list. -/
def arrayFits (D : Declarations) (t : Concrete) (n : Nat) : Bool :=
  (layout_within D D.limits.max_type_depth t).any fun l =>
    leb (n * l.size) (max_type_size D.target)

/-- A valid array layout already checks the element at the required
    depth and the total size. This also covers length zero. -/
theorem arrayFits_of_layout {t n} (h : HasLayout D (.array_of t n)) : arrayFits D t n := by
  unfold HasLayout at h
  cases l : layout_within D D.limits.max_type_depth t with
  | none => simp [layout_of,layout_within,composite_layout,shape_by,l,Language.bind] at h
  | some inner =>
    by_cases small : leb (n * inner.size) (max_type_size D.target) = true
    · simp [arrayFits,l,small]
    · simp [layout_of,layout_within,composite_layout,shape_by,l,Language.bind,
        if_small,array_shape,only_if,small] at h

theorem arrayShape {t n} (ok : arrayFits D t n) :
    ∃ l, shape_of D (.array_of t n) = some (array_shape l n) ∧
      leb (array_shape l n).size (max_type_size D.target) = true ∧ layout_for D t = l := by
  simp only [arrayFits,Option.any_eq_true] at ok
  obtain ⟨l,h,small⟩ := ok
  have lay : layout_of D t = some l := deeper _ _ _ h
  exact ⟨l,by simp [shape_of,shape_by,h,Language.bind],small,by simp [layout_for,lay]⟩

theorem arrayLengths (l : Layout) (n start : Nat) (t : Concrete) :
    (elements l start n).length = (Language.«repeat» n t).length := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp only [elements,Language.«repeat»,List.length_cons,ih]

private theorem array_layouts (n start : Nat) (l : Layout) (t : Concrete)
    (eq : layout_for D t = l) :
    (elements l start n).map Field.layout = (Language.«repeat» n t).map (layout_for D) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp only [elements,Language.«repeat»,List.map_cons,ih,eq]

theorem fields {vs shape types fs}
    (valid : plain D c)
    (variants : variants_of D c = some vs)
    (computed : shape_of D c = some shape)
    (atType : vs[k]? = some types)
    (atField : shape.variants[k]? = some fs)
    (size : fs.length = types.length) :
    fs.map Field.layout = types.map (layout_for D) := by
  cases c <;> try contradiction
  case instance_of id args =>
    simp only [plain,Option.any_eq_true] at valid
    obtain ⟨_,lookup,_⟩ := valid
    exact arranged lookup variants computed atType atField size
  case array_of t n =>
    simp only [variants_of,Option.some.injEq] at variants
    subst vs
    simp only [shape_of,shape_by] at computed
    cases h : layout_within D D.limits.max_type_depth t with
    | none => simp [h,Language.bind] at computed
    | some l =>
      simp only [h,Language.bind,Option.some.injEq] at computed
      subst shape
      cases k with
      | succ => simp at atType
      | zero =>
        cases Option.some.inj atField
        cases Option.some.inj atType
        have lay : layout_of D t = some l := deeper _ _ _ h
        exact array_layouts _ _ _ _ (by simp [layout_for,lay])

theorem representation {shape} (valid : plain D c)
    (computed : shape_of D c = some shape)
    (small : if_small D shape = some shape) :
    layout_of D c = some (aggregate_layout D.target c shape) := by
  have comp : composite_layout D (layout_within D D.limits.max_type_depth) c =
      some (aggregate_layout D.target c shape) := by
    unfold shape_of at computed
    simp only [composite_layout,computed,Language.bind,small]
  cases c <;> try contradiction
  case array_of => exact comp
  case instance_of id args =>
    simp only [plain,Option.any_eq_true,Bool.and_eq_true,Option.isNone_iff_eq_none,
      Bool.not_eq_true'] at valid
    obtain ⟨defn,lookup,none,visible⟩ := valid
    simp only [layout_of,layout_within,lookup,comp,Option.bind_eq_bind,Option.bind_some,
      Language.bind,none,restricted,visible,Bool.cond_false]

private theorem element_at (l : Layout) (start : Nat) {n j : Nat} (h : j < n) :
    (elements l start n)[j]? = some {offset := start + j * l.size, layout := l} := by
  induction n generalizing start j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [elements]
    | succ j =>
      simp only [elements,List.getElem?_cons_succ,ih _ (Nat.lt_of_succ_lt_succ h),Nat.succ_mul]
      rw [Nat.add_assoc, Nat.add_comm l.size]

private theorem repeated_at (t : Concrete) {n j : Nat} (h : j < n) :
    (Language.«repeat» n t)[j]? = some t := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih (Nat.lt_of_succ_lt_succ h)

/-- A fixed array index determines the field and its extent without
    materializing a separate shape proof for each substitution. -/
theorem arrayField {F : Frame D} {i p path start elem n j}
    (base : Projection F i p path (.array_of elem n) start)
    (layout : HasLayout D (.array_of elem n)) (h : j < n) :
    ∃ off, Projection F i (.field_of p 0 j) (path ++ Borrow.Places.field j) elem (start + off) ∧
      off + (layout_for D elem).size ≤ (layout_for D (.array_of elem n)).size := by
  obtain ⟨l,sh,small,eq⟩ := arrayShape (arrayFits_of_layout layout)
  have repr := representation (by rfl) sh (by simp [if_small,only_if,small])
  refine ⟨0 + j * l.size,base.fieldOf layout sh rfl (element_at l 0 h) rfl (repeated_at elem h),?_⟩
  rw [eq,Nat.zero_add,← Nat.succ_mul]
  simpa only [layout_for,repr,Option.getD_some,aggregate_layout,array_shape] using
    Nat.mul_le_mul_right l.size h

end Rust.References.Layouts
