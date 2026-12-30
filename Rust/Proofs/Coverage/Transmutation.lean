-- Local: Check Rattle transmutes by equality of successful byte encodings.
module

public import Rust.Proofs.Coverage.Spills
public import Rust.Logic.Typing.Storage.Linear
public import Rust.Proofs.Coverage.Expressions

@[expose] public section
namespace Rust.Coverage.Transmutation
open Rust.Storage.Linear
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements Rust.References

variable {D : Declarations} {F : Frame D}

/-- Scalar changes which preserve both the value and the entire byte string,
    including pointer provenance. No unspecified NaN bits are involved. -/
def scalar : Concrete → Concrete → Bool
  | .scalar .non_null,.scalar .raw_pointer => true
  | .scalar .non_null,t => decide (t = .scalar .non_null)
  | .scalar .raw_pointer,t => decide (t = .scalar .raw_pointer)
  | .scalar (.int k),t => decide (t = .scalar (.int k))
  | .scalar .bool,t => decide (t = .scalar .bool)
  | .scalar .unit,t => decide (t = .scalar .unit)
  | _,_ => false

def Same (a b : Layout) : Prop :=
  a.size = b.size ∧ ∀ v bytes, a.encode 0 v = some bytes →
    has_nan v = false ∧ b.encode 0 v = some bytes

theorem scalar_sound {a b} (ok : scalar a b) :
    Same (layout_for D a) (layout_for D b) := by
  unfold scalar at ok
  split at ok
  · refine ⟨rfl,?_⟩
    intro v bytes enc
    cases v <;> try contradiction
    case ptr p =>
      refine ⟨rfl,?_⟩
      change only_if (leb 1 p.address && ltb p.address (address_space D.target)) _ = some _ at enc
      change only_if (leb 0 p.address && ltb p.address (address_space D.target)) _ = some _
      cases h : leb 1 p.address <;> simp [h,only_if,leb] at enc ⊢
      exact enc
  all_goals try contradiction
  all_goals
    obtain rfl := of_decide_eq_true ok
    refine ⟨rfl,?_⟩
    intro v bytes enc
    exact ⟨by cases v <;> first | rfl | contradiction,enc⟩

def components : List Concrete → List Concrete → Bool
  | [],[] => true
  | a :: as,b :: bs => scalar a b && components as bs
  | _,_ => false

private theorem fieldsCons {f g : Field} {fs gs : List Field} {v : Value} {vs bytes}
    (sameRange : field_range f = field_range g)
    (head : ∀ first, f.layout.encode 0 v = some first →
      has_nan v = false ∧ g.layout.encode 0 v = some first)
    (rest : ∀ suffix, encode_fields 0 fs vs = some suffix →
      have_nan vs = false ∧ encode_fields 0 gs vs = some suffix)
    (enc : encode_fields 0 (f :: fs) (.next_value v vs) = some bytes) :
    have_nan (.next_value v vs) = false ∧ encode_fields 0 (g :: gs) (.next_value v vs) = some bytes := by
  simp only [encode_fields,Nat.zero_div] at enc ⊢
  obtain ⟨first,hit,more⟩ := Option.bind_eq_some_iff.mp enc
  obtain ⟨suffix,tail,done⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨noNaN,firstOk⟩ := head first hit
  obtain ⟨clean,tailOk⟩ := rest suffix tail
  refine ⟨by simp [have_nan,noNaN,clean],?_⟩
  rw [firstOk,tailOk,← sameRange]
  exact done

theorem fields {ts us : List Concrete} {fs gs : List Field} {vs bytes}
    (a : fs.map Field.layout = ts.map (layout_for D))
    (b : gs.map Field.layout = us.map (layout_for D))
    (offsets : fs.map Field.offset = gs.map Field.offset)
    (ok : components ts us) (enc : encode_fields 0 fs vs = some bytes) :
    have_nan vs = false ∧ encode_fields 0 gs vs = some bytes := by
  induction ts generalizing us fs gs vs bytes with
  | nil =>
    cases us <;> try contradiction
    cases fs <;> cases gs <;> cases vs <;> try contradiction
    exact ⟨rfl,enc⟩
  | cons t ts ih =>
    cases us with
    | nil => contradiction
    | cons u us =>
      cases fs <;> cases gs <;> cases vs <;> try contradiction
      case cons.cons.next_value f fs g gs v vs =>
        simp only [List.map_cons,List.cons.injEq] at a b offsets
        simp only [components,Bool.and_eq_true] at ok
        have same : Same f.layout g.layout := by rw [a.1,b.1]; exact scalar_sound ok.1
        exact fieldsCons (by simp [field_range,offsets.1,same.1]) (same.2 v)
          (fun _ => ih a.2 b.2 offsets.2 ok.2) enc

/-- Untagged products are compared in field-number order with the actual
    offsets chosen by Rattle, even when declaration order differs. -/
structure Product (D : Declarations) (c : Concrete) where
  shape : Shape
  ts : List Concrete
  fs : List Field
  variants : shape.variants = [fs]
  tags : shape.tags = [none] ∨ shape.tags = []
  untagged : shape.untagged = some 0
  layouts : fs.map Field.layout = ts.map (layout_for D)
  layout : layout_of D c = some (aggregate_layout D.target c shape)

theorem Product.untagged_zero {c} (p : Product D c) : tag_of_variant p.shape 0 = none := by
  rcases p.tags with h | h <;> rw [tag_of_variant,h] <;> rfl

def product (D : Declarations) (c : Concrete) : Option (Product D c) := do
  match h : variants_of D c, e : shape_of D c with
  | some [ts],some s =>
    match f : s.variants with
    | [fs] =>
      if ok : Layouts.plain D c = true ∧ leb s.size (max_type_size D.target) = true ∧
          (s.tags = [none] ∨ s.tags = []) ∧ s.untagged = some 0 ∧ fs.length = ts.length then
        let ⟨plain,small,tags,untagged,size⟩ := ok
        return ⟨s,ts,fs,f,tags,untagged,
          Layouts.fields (k := 0) plain h e rfl (by rw [f]; rfl) size,
          Layouts.representation plain e (by simp [if_small,only_if,small])⟩
      else none
    | _ => none
  | _,_ => none

/-- A transmute reads only the bytes of the object. Encoders may supply
    different defaults outside that range. Agreement inside includes each
    byte's provenance and initialization status. -/
def Relates (a b : Layout) (post : Value → Value → Prop)
    (allowed : Value → Prop := fun _ => True) : Prop :=
  a.size = b.size ∧ ∀ v bytes, allowed v → a.encode 0 v = some bytes →
    has_nan v = false ∧ ∃ w ys, b.encode 0 w = some ys ∧
      (∀ i, i < b.size → bytes i = ys i) ∧ post v w

theorem productsWith {a b} (p : Product D a) (q : Product D b)
    (size : p.shape.size = q.shape.size)
    {post : Value → Value → Prop} {allowed : Value → Prop}
    (encode : ∀ vs bytes, allowed (.aggregate a 0 vs) → encode_fields 0 p.fs vs = some bytes →
      have_nan vs = false ∧ encode_fields 0 q.fs vs = some bytes)
    (establish : ∀ vs bytes, encode_fields 0 p.fs vs = some bytes → post (.aggregate a 0 vs) (.aggregate b 0 vs)) :
    Relates (layout_for D a) (layout_for D b) post allowed := by
  rw [layout_for,layout_for,p.layout,q.layout,Option.getD_some,Option.getD_some]
  refine ⟨size,?_⟩
  intro v bytes allowed enc
  cases v <;> try contradiction
  case aggregate ty k vs =>
    change (cond (same_type ty a) (encode_variant D.target a p.shape 0 k vs) none) = some bytes at enc
    obtain rfl : ty = a := by
      by_cases ne : ty = a
      · exact ne
      simp [same_type,ne] at enc
    simp only [same_type,decide_true,Bool.cond_true,encode_variant,p.variants] at enc
    cases k with
    | succ k => simp at enc
    | zero =>
      have old : tag_of_variant p.shape 0 = none := p.untagged_zero
      have new : tag_of_variant q.shape 0 = none := q.untagged_zero
      simp [with_tag,old,only_if,is_number,p.untagged] at enc
      obtain ⟨clean,result⟩ := encode vs bytes allowed enc
      refine ⟨clean,.aggregate b 0 vs,bytes,?_,fun _ _ => rfl,establish vs bytes enc⟩
      simp [aggregate_layout,same_type,encode_variant,q.variants,new,result,with_tag,
        only_if,is_number,q.untagged]

theorem products {a b} (p : Product D a) (q : Product D b)
    (size : p.shape.size = q.shape.size)
    (offsets : p.fs.map Field.offset = q.fs.map Field.offset)
    (ok : components p.ts q.ts) {post : Value → Value → Prop}
    (establish : ∀ vs bytes, encode_fields 0 p.fs vs = some bytes → post (.aggregate a 0 vs) (.aggregate b 0 vs)) :
    Relates (layout_for D a) (layout_for D b) post :=
  productsWith p q size (fun _ _ _ => fields p.layouts q.layouts offsets ok) establish

/-- A stricter operand type can restrict the domain of a partial
    reinterpretation. The instruction still encodes at its declared
    source type, with exactly the bytes of the supplied operand. -/
def Subencoding (arg src : Layout) : Prop :=
  arg.size = src.size ∧ ∀ v bytes, arg.encode 0 v = some bytes → src.encode 0 v = some bytes

theorem Subencoding.refl (a : Layout) : Subencoding a a :=
  ⟨rfl, fun _ _ h => h⟩

private theorem totalWith {a b src dst arg op} {post : List Value → Value → Prop}
    {allowed : List Value → Prop} (before : concrete (context_for F) a = some src)
    (after : concrete (context_for F) b = some dst)
    (old : HasLayout D src) (valid : HasLayout D dst)
    (subset : Subencoding (layout_for D arg) (layout_for D src))
    (preserve : Relates (layout_for D arg) (layout_for D dst) (fun v => post [v]) (fun v => allowed [v]))
    (round : Write.RoundTrip (layout_for D dst)) :
    ∀ l vs, Language.traverse (Denotation.read (context_for F) l) [op] = some vs →
      ArgumentTypes D [arg] vs → allowed vs → ∃ w, HasType D dst w ∧
        evaluate (context_for F) l (.intrinsic (.transmute a b) [op]) = gives w ∧ post vs w := by
  intro l vs reads types allowed
  cases types with
  | @cons _ v _ _ input rest =>
    cases rest
    obtain ⟨_,bytes,enc⟩ := input
    obtain ⟨clean,w,ys,new,agree,property⟩ := preserve.2 v bytes allowed enc
    obtain ⟨xs,encoded,back⟩ := round w ys new 0
    rw [new] at encoded
    cases Option.some.inj encoded
    have dec := back bytes agree
    have left : type_layout (context_for F) a = some (layout_for D src) := by
      simp only [type_layout,before]
      exact old
    have right : type_layout (context_for F) b = some (layout_for D dst) := by
      simp only [type_layout,after]
      exact valid
    refine ⟨w,⟨valid,ys,new⟩,?_,property⟩
    rw [evaluate,reads]
    have size := subset.1.symm.trans preserve.1
    have actual := subset.2 _ _ enc
    simp [has_intrinsic,intrinsic_action,left,right,clean,size,eqb,actual,Language.bind,dec]

theorem total {a b src dst arg op} {post : List Value → Value → Prop}
    (before : concrete (context_for F) a = some src) (after : concrete (context_for F) b = some dst)
    (old : HasLayout D src) (valid : HasLayout D dst)
    (subset : Subencoding (layout_for D arg) (layout_for D src))
    (preserve : Relates (layout_for D arg) (layout_for D dst) (fun v => post [v]))
    (round : Write.RoundTrip (layout_for D dst)) :
    ∀ l vs, Language.traverse (Denotation.read (context_for F) l) [op] = some vs →
      ArgumentTypes D [arg] vs → ∃ w, HasType D dst w ∧
        evaluate (context_for F) l (.intrinsic (.transmute a b) [op]) = gives w ∧ post vs w :=
  fun l vs reads types => totalWith (allowed := fun _ => True) before after old valid subset
    preserve round l vs reads types trivial

/-- A retained link has a source path with exactly the same value.
    A change of aggregate type can preserve the fields but not the root. -/
def Transfers (before after : Aliases) (v w : Value) : Prop :=
  ∀ path ref, after path = some ref → ∃ old, before old = some ref ∧
    Storage.Linear.follow (some v) old = Storage.Linear.follow (some w) path

def fieldsOnly (links : Aliases) : Aliases
  | [] => none
  | path => links path

def direct (D : Declarations) (a b : Concrete) (links : Aliases) :
    Option (Σ refs, PLift (Relates (layout_for D a) (layout_for D b) (Transfers links refs))) := do
  if ok : scalar a b then
    have same := scalar_sound (D := D) ok
    return ⟨links,⟨same.1,fun v bytes _ enc =>
      let ⟨clean,out⟩ := same.2 v bytes enc
      ⟨clean,v,bytes,out,fun _ _ => rfl,fun path _ hit => ⟨path,hit,rfl⟩⟩⟩⟩
  let p ← product D a
  let q ← product D b
  if h : p.shape.size = q.shape.size ∧ p.fs.map Field.offset = q.fs.map Field.offset ∧
      components p.ts q.ts = true then
    return ⟨fieldsOnly links,⟨products p q h.1 h.2.1 h.2.2 (by
      intro vs bytes enc path ref hit
      cases path with
      | nil => contradiction
      | cons head tail =>
        refine ⟨head :: tail,hit,?_⟩
        cases head
        rfl)⟩⟩
  else none

/-- A suffix of unit fields is inhabited and contributes neither data
    bytes nor hidden NaN choices. The offsets need not be equal. -/
structure Markers (fs : List Field) : Prop where
  exists_encoding : ∃ vs xs, encode_fields 0 fs vs = some xs
  clean : ∀ vs xs, encode_fields 0 fs vs = some xs → have_nan vs = false

theorem markers {ts : List Concrete} {fs : List Field}
    (eq : fs.map Field.layout = ts.map (layout_for D))
    (all : ∀ t ∈ ts, t = .scalar .unit) : Markers fs := by
  induction ts generalizing fs with
  | nil =>
    cases fs <;> try contradiction
    exact ⟨⟨.no_values,_,rfl⟩,by intro vs xs enc; cases vs <;> first | rfl | contradiction⟩
  | cons t ts ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      simp only [List.map_cons,List.cons.injEq] at eq
      have tail := ih eq.2 (fun u h => all u (.tail _ h))
      have unit : f.layout = unit_layout := by rw [eq.1,all t (.head _)]; rfl
      constructor
      · obtain ⟨vs,xs,enc⟩ := tail.exists_encoding
        refine ⟨.next_value .unit vs,overwrite (field_range f) (fun _ => .uninit) xs,?_⟩
        simp [encode_fields,unit,unit_layout,enc]
      · intro vs xs enc
        cases vs with
        | no_values => contradiction
        | next_value v vs =>
          rw [encode_fields,unit] at enc
          cases v <;> try contradiction
          obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp enc
          obtain ⟨ys,h,_⟩ := Option.bind_eq_some_iff.mp rest
          simp [have_nan,has_nan,tail.clean vs ys h]

/-- A transparent product has no discriminant and its leading field
    covers its entire byte range. The remaining fields are markers. -/
structure Wrapper (D : Declarations) (a u : Concrete) where
  p : Product D a
  tail : List Field
  full : p.fs = ⟨0,layout_for D u⟩ :: tail
  rest : Markers tail
  size : p.shape.size = (layout_for D u).size

def wrapper (D : Declarations) (a : Concrete) : Option (Σ u, Wrapper D a u) := do
  let p ← product D a
  match ts : p.ts, fs : p.fs with
  | u :: us,⟨0,l⟩ :: rest =>
    if ok : p.shape.size = (layout_for D u).size ∧ ∀ t ∈ us, t = .scalar .unit then
      have eq : l = layout_for D u ∧ rest.map Field.layout = us.map (layout_for D) := by
        simpa [ts,fs] using p.layouts
      return ⟨u,p,rest,by rw [fs,eq.1],markers eq.2 ok.2,ok.1⟩
    else none
  | _,_ => none

namespace Wrapper
variable {a u : Concrete}

theorem sameSize (w : Wrapper D a u) : (layout_for D a).size = (layout_for D u).size := by
  rw [layout_for,w.p.layout,Option.getD_some]
  exact w.size

private def fill (l : Layout) (xs ys : Bytes) :=
  overwrite (field_range ⟨0,l⟩) xs ys

private theorem inside {l : Layout} {i : Nat} (xs ys : Bytes) (lt : i < l.size) :
    fill l xs ys i = xs i := by
  have hit : ltb i l.size = true := Nat.ble_eq.mpr lt
  have zero : leb 0 i = true := Nat.ble_eq.mpr (Nat.zero_le i)
  simp [fill,overwrite,field_range,in_range,end_of,range,hit,zero]

def unpack (links : Aliases) : Aliases := fun path => links ((0,0) :: path)
def wrap (links : Aliases) : Aliases
  | (0,0) :: path => links path
  | _ => none

theorem peelWith {b post result} (w : Wrapper D a u)
    (inner : Relates (layout_for D u) b post)
    (lift : ∀ x xs y, post x y → result (.aggregate a 0 (.next_value x xs)) y) :
    Relates (layout_for D a) b result := by
  refine ⟨w.sameSize.trans inner.1,?_⟩
  intro v bytes _ enc
  rw [layout_for,w.p.layout,Option.getD_some] at enc
  cases v <;> try contradiction
  case aggregate ty k vs =>
    change (cond (same_type ty a) (encode_variant D.target a w.p.shape 0 k vs) none) = some bytes at enc
    obtain rfl : ty = a := by
      by_cases ne : ty = a
      · exact ne
      simp [same_type,ne] at enc
    simp only [same_type,decide_true,Bool.cond_true,encode_variant,w.p.variants] at enc
    cases k with
    | succ k => simp at enc
    | zero =>
      simp [with_tag,w.p.untagged_zero,only_if,is_number,w.p.untagged,w.full] at enc
      cases vs with
      | no_values => contradiction
      | next_value x vs =>
        simp only [encode_fields,Nat.zero_div] at enc
        obtain ⟨xs,h,rest⟩ := Option.bind_eq_some_iff.mp enc
        obtain ⟨suffix,encSuffix,eq⟩ := Option.bind_eq_some_iff.mp rest
        change some (fill (layout_for D u) xs suffix) = some bytes at eq
        cases Option.some.inj eq
        obtain ⟨clean,y,ys,out,agree,ok⟩ := inner.2 x xs trivial h
        refine ⟨by simp [has_nan,have_nan,clean,w.rest.clean vs suffix encSuffix],y,ys,out,?_,
          lift x vs y ok⟩
        intro i lt
        exact (inside xs suffix (inner.1.symm ▸ lt)).trans (agree i lt)

theorem peel {b links refs} (w : Wrapper D a u)
    (inner : Relates (layout_for D u) b (Transfers (unpack links) refs)) :
    Relates (layout_for D a) b (Transfers links refs) := by
  apply w.peelWith inner
  intro x xs y ok path ref hit
  obtain ⟨old,known,eq⟩ := ok path ref hit
  exact ⟨(0,0) :: old,known,eq⟩

theorem pack {b links refs allowed} (w : Wrapper D a u)
    (inner : Relates b (layout_for D u) (Transfers links refs) allowed) :
    Relates b (layout_for D a) (Transfers links (wrap refs)) allowed := by
  refine ⟨inner.1.trans w.sameSize.symm,?_⟩
  intro v bytes allowed enc
  obtain ⟨clean,x,xs,h,agree,ok⟩ := inner.2 v bytes allowed enc
  obtain ⟨vs,suffix,encSuffix⟩ := w.rest.exists_encoding
  refine ⟨clean,.aggregate a 0 (.next_value x vs),fill (layout_for D u) xs suffix,?_,?_,?_⟩
  · rw [layout_for,w.p.layout,Option.getD_some]
    simp [aggregate_layout,same_type,encode_variant,w.p.variants,w.p.untagged_zero,
      with_tag,only_if,is_number,w.p.untagged,w.full,encode_fields,h,encSuffix,fill]
  · intro i lt
    rw [w.sameSize] at lt
    exact (agree i lt).trans (inside xs suffix lt).symm
  · intro path ref hit
    unfold wrap at hit
    split at hit
    · exact ok _ ref hit
    · contradiction

end Wrapper

def throughProducts (D : Declarations) : Nat → (a b : Concrete) → (links : Aliases) →
    Option (Σ refs, PLift (Relates (layout_for D a) (layout_for D b) (Transfers links refs)))
  | 0,a,b,links => direct D a b links
  | fuel+1,a,b,links => do
    if let some p := direct D a b links then return p
    if let some ⟨u,w⟩ := wrapper D a then
      let ⟨refs,p⟩ ← throughProducts D fuel u b (Wrapper.unpack links)
      return ⟨refs,⟨w.peel p.down⟩⟩
    let ⟨v,w⟩ ← wrapper D b
    let ⟨refs,p⟩ ← throughProducts D fuel a v links
    return ⟨Wrapper.wrap refs,⟨w.pack p.down⟩⟩

/-- Prefer an unrestricted conversion. If the result type itself
    needs a non-null address, request that stronger operand type.
    The operand checker must prove it before wrapping or retyping it. -/
def domain (D : Declarations) (src dst : Concrete) (links : Aliases) :
    Option (Σ arg refs, PLift (Subencoding (layout_for D arg) (layout_for D src) ∧
      Relates (layout_for D arg) (layout_for D dst) (Transfers links refs))) := do
  let fuel := 2 * D.limits.max_type_depth + 1
  if let some ⟨refs,h⟩ := throughProducts D fuel src dst links then
    return ⟨src,refs,⟨.refl _,h.down⟩⟩
  let arg := Concrete.scalar .non_null
  if ok : scalar arg src then
    let same := scalar_sound (D := D) ok
    let ⟨refs,h⟩ ← throughProducts D fuel arg dst links
    return ⟨arg,refs,⟨⟨same.1,fun v bytes enc => (same.2 v bytes enc).2⟩,h.down⟩⟩
  else none

def transported (links refs : Aliases) : List Value → Value → Prop
  | [v],w => Transfers links refs v w
  | _,_ => False

/-- The untracked expression checker and the storage checker use the
    same byte proof. Only the latter keeps the resulting path relation. -/
def conversion (frame : Frame D) (a b : Ty) (op : Operand) (links : Aliases) :
    Option (Σ arg dst refs, PLift (∀ l vs,
      Language.traverse (Denotation.read (context_for frame) l) [op] = some vs →
      ArgumentTypes D [arg] vs → ∃ w, HasType D dst w ∧
        evaluate (context_for frame) l (.intrinsic (.transmute a b) [op]) = gives w ∧
        transported links refs vs w)) := do
  match h : concrete (context_for frame) a, e : concrete (context_for frame) b with
  | some src,some dst =>
    let ⟨arg,refs,change⟩ ← domain D src dst links
    if ok : (layout_of D src).isSome = true ∧ (layout_of D dst).isSome = true ∧
        checkSpill D (D.limits.max_type_depth+1) dst = true then
      return ⟨arg,dst,refs,⟨by
        have old : HasLayout D src := by
          obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp ok.1
          simp [HasLayout,layout_for,eq]
        have valid : HasLayout D dst := by
          obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp ok.2.1
          simp [HasLayout,layout_for,eq]
        exact total (post := transported links refs) h e old valid change.down.1 change.down.2
          (checkSpill_sound ok.2.2)⟩⟩
    else none
  | _,_ => none

def check (frame : Frame D) (a b : Ty) (op : Operand) :
    Option (Expression frame (.intrinsic (.transmute a b) [op])) := do
  let ⟨arg,dst,_,cert⟩ ← conversion frame a b op untracked
  return ⟨[op],[arg],dst,rfl,by
    intro l vs read typed
    obtain ⟨w,hv,out,_⟩ := cert.down l vs read typed
    exact ⟨w,hv,out⟩⟩

theorem nonNullFields {a : Concrete} {fs gs ts us vs bytes}
    (src : fs.map Field.layout = (.scalar .raw_pointer :: ts).map (layout_for D))
    (dst : gs.map Field.layout = (.scalar .non_null :: us).map (layout_for D))
    (offsets : fs.map Field.offset = gs.map Field.offset) (same : components ts us)
    (address : AddressFacts (some [(0,0)]) (.aggregate a 0 vs)) (enc : encode_fields 0 fs vs = some bytes) :
    have_nan vs = false ∧ encode_fields 0 gs vs = some bytes := by
  cases fs <;> cases gs <;> cases vs <;> try contradiction
  case cons.cons.next_value f fs g gs v vs =>
    simp only [List.map_cons,List.cons.injEq] at src dst offsets
    have size : f.layout.size = g.layout.size := by rw [src.1,dst.1]; rfl
    apply fieldsCons (by simp [field_range,offsets.1,size]) _
      (fun _ => fields src.2 dst.2 offsets.2 same) enc
    intro first hit
    rw [src.1] at hit
    rw [dst.1]
    cases v <;> try contradiction
    case ptr p =>
      have ne := address [(0,0)] (by simp) p rfl
      refine ⟨rfl,?_⟩
      change only_if (leb 0 p.address && ltb p.address (address_space D.target)) _ = some first at hit
      change only_if (leb 1 p.address && ltb p.address (address_space D.target)) _ = some first
      have positive : leb 1 p.address = true := Nat.ble_eq.mpr (by omega)
      have zero : leb 0 p.address = true := Nat.ble_eq.mpr (Nat.zero_le _)
      simpa only [positive,zero,Bool.true_and] using hit

/-- A raw wide pointer can be packed into a non-null wrapper when the
    input already certifies the leading address. Its metadata and every
    tracked component are transported at their checked byte offsets. -/
def requireWideAddress (D : Declarations) (src : Concrete) (links : Aliases) :
    Nat → (dst : Concrete) → Option (Σ refs,
      PLift (Relates (layout_for D src) (layout_for D dst) (Transfers links refs)
        (AddressFacts (some [(0,0)]))))
  | 0,_ => none
  | fuel+1,dst => do
    if let some ⟨inner,w⟩ := wrapper D dst then
      let ⟨refs,cert⟩ ← requireWideAddress D src links fuel inner
      return ⟨Wrapper.wrap refs,⟨w.pack cert.down⟩⟩
    let p ← product D src
    let q ← product D dst
    match a : p.ts, b : q.ts with
    | .scalar .raw_pointer :: ts,.scalar .non_null :: us =>
      if h : p.shape.size = q.shape.size ∧ p.fs.map Field.offset = q.fs.map Field.offset ∧
          components ts us = true then
        return ⟨fieldsOnly links,⟨productsWith p q h.1 (fun _ _ =>
            nonNullFields (D := D) (a := src)
              (by simpa only [a] using p.layouts) (by simpa only [b] using q.layouts) h.2.1 h.2.2) (by
          intro vs bytes enc path ref hit
          cases path with
          | nil => contradiction
          | cons head tail =>
            refine ⟨head :: tail,hit,?_⟩
            cases head
            rfl)⟩⟩
      else none
    | _,_ => none

def recode (frame : Frame D) (q : State) (a b : Ty) (i : Local) :
    Option (Σ arg dst refs fact,
      PLift (Recode frame q i arg (.intrinsic (.transmute a b) [.copy i]) dst refs fact)) := do
  if let some ⟨arg,dst,refs,cert⟩ := conversion frame a b (.copy i) (q.links i) then
    return ⟨arg,dst,refs,none,⟨by
      intro l v read input _
      exact cert.down l [v] (by simp [Language.traverse,Denotation.read,read,Language.bind])
        (.cons input .nil)⟩⟩
  if (q.links i [(0,0)]).isSome then
    match source : concrete (context_for frame) a, target : concrete (context_for frame) b with
    | some src,some dst =>
      let ⟨refs,cert⟩ ← requireWideAddress D src (q.links i) (D.limits.max_type_depth + 1) dst
      if ok : (layout_of D src).isSome = true ∧ (layout_of D dst).isSome = true ∧
          checkSpill D (D.limits.max_type_depth + 1) dst = true then
        return ⟨src,dst,refs,some [(0,0)],⟨by
          intro l v read input facts
          obtain ⟨_,before⟩ := Option.isSome_iff_exists.mp ok.1
          obtain ⟨_,after⟩ := Option.isSome_iff_exists.mp ok.2.1
          let allowed : List Value → Prop := fun vs => ∀ v, vs = [v] → AddressFacts (some [(0,0)]) v
          exact totalWith (allowed := allowed) (post := transported (q.links i) refs) source target
            (by simp [HasLayout,layout_for,before]) (by simp [HasLayout,layout_for,after])
            (.refl _) ⟨cert.down.1,fun v bytes pre enc => cert.down.2 v bytes (pre v rfl) enc⟩
            (checkSpill_sound ok.2.2) l [v] (by simp [Language.traverse,Denotation.read,read,Language.bind])
            (.cons input .nil) (by intro w equal; cases equal; exact facts)⟩⟩
      else none
    | _,_ => none
  else none

/-- The first field carries a nonzero pointer whenever its input type
    requires one. This follows from the encoder even if the new field
    type admits null pointers. -/
theorem leading {ts : List Concrete} {fs : List Field} {b : Concrete}
    (a : fs.map Field.layout = ts.map (layout_for D))
    (first : ts.head? = some (.scalar .non_null)) (vs : Values) (bytes : Bytes)
    (enc : encode_fields 0 fs vs = some bytes) : NonzeroAt [(0,0)] (.aggregate b 0 vs) := by
  cases ts with
  | nil => contradiction
  | cons t ts =>
    simp only [List.head?_cons,Option.some.injEq] at first
    subst t
    cases fs <;> cases vs <;> try contradiction
    case cons.next_value f fs v vs =>
      simp only [List.map_cons,List.cons.injEq] at a
      simp only [encode_fields,Nat.zero_div,a.1] at enc
      obtain ⟨raw,h,_⟩ := Option.bind_eq_some_iff.mp enc
      cases v <;> try contradiction
      case ptr p =>
        refine ⟨p,rfl,?_⟩
        change only_if (leb 1 p.address && ltb p.address (address_space D.target)) _ = some _ at h
        intro zero
        simp [zero,leb,only_if] at h

def leadingAddress (D : Declarations) (src dst : Concrete) :
    Option (PLift (HasLayout D src ∧ HasLayout D dst ∧
      Relates (layout_for D src) (layout_for D dst) (fun _ v => NonzeroAt [(0,0)] v))) := do
  let p ← product D src
  let q ← product D dst
  if h : p.ts.head? = some (.scalar .non_null) ∧ p.shape.size = q.shape.size ∧
      p.fs.map Field.offset = q.fs.map Field.offset ∧ components p.ts q.ts = true then
    return ⟨by simp [HasLayout,layout_for,p.layout], by simp [HasLayout,layout_for,q.layout],
      products p q h.2.1 h.2.2.1 h.2.2.2 (leading p.layouts h.1)⟩
  else none

/-- Preserve the address of a scalar pointer or the leading data word
    of a wide pointer, including when the source has transparent wrappers. -/
def rawAddress (D : Declarations) (dst : Concrete) : Nat → (src : Concrete) →
    Option (Σ path, PLift (Relates (layout_for D src) (layout_for D dst)
      (fun _ v => NonzeroAt path v)))
  | 0,_ => none
  | fuel+1,src => do
    if eq : src = .scalar .non_null ∧ dst = .scalar .raw_pointer then
      return ⟨[],⟨by
        rcases eq with ⟨rfl,rfl⟩
        have same := scalar_sound (D := D) (a := .scalar .non_null)
          (b := .scalar .raw_pointer) (by decide)
        refine ⟨same.1,?_⟩
        intro v bytes _ enc
        obtain ⟨clean,encoded⟩ := same.2 v bytes enc
        cases v <;> try contradiction
        case ptr p =>
          refine ⟨clean,.ptr p,bytes,encoded,fun _ _ => rfl,⟨p,rfl,?_⟩⟩
          intro zero
          change only_if (leb 1 p.address && ltb p.address (address_space D.target)) _ = some bytes at enc
          simp [zero,leb,only_if] at enc⟩⟩
    if (variants_of D dst).any (fun vs => vs.any (fun fields =>
        decide (fields.head? = some (.scalar .raw_pointer)))) then
      if let some cert := leadingAddress D src dst then return ⟨[(0,0)],⟨cert.down.2.2⟩⟩
    let ⟨inner,w⟩ ← wrapper D src
    let ⟨path,cert⟩ ← rawAddress D dst fuel inner
    return ⟨path,⟨w.peelWith cert.down fun _ _ _ ok => ok⟩⟩

def retainsRawAddress (frame : Frame D) (a b : Ty) (op : Operand) :
    Option (Σ src dst path, PLift (∀ l vs,
      Language.traverse (Denotation.read (context_for frame) l) [op] = some vs →
      ArgumentTypes D [src] vs → AllValues (ValuePost D dst (some path))
        (evaluate (context_for frame) l (.intrinsic (.transmute a b) [op])))) := do
  match source : concrete (context_for frame) a, target : concrete (context_for frame) b with
  | some src,some dst =>
    if ok : (layout_of D src).isSome = true ∧ (layout_of D dst).isSome = true ∧
        checkSpill D (D.limits.max_type_depth + 1) dst = true then
      let ⟨path,cert⟩ ← rawAddress D dst (D.limits.max_type_depth + 1) src
      return ⟨src,dst,path,⟨by
        intro l vs read typed
        obtain ⟨layout,hit⟩ := Option.isSome_iff_exists.mp ok.1
        have valid : HasLayout D src := by simp [HasLayout,layout_for,hit]
        obtain ⟨layout,hit⟩ := Option.isSome_iff_exists.mp ok.2.1
        have dstValid : HasLayout D dst := by simp [HasLayout,layout_for,hit]
        obtain ⟨v,typed,eval,nz⟩ := total (post := fun _ => NonzeroAt path) source target valid
          dstValid (.refl _) cert.down (checkSpill_sound ok.2.2) l vs read typed
        rw [eval]
        exact .single ⟨typed,by simpa using nz⟩⟩⟩
    else none
  | _,_ => none

/-- A certificate for a representation change, reusable in any frame
    whose operand types resolve to the checked pair. -/
def addressChange (D : Declarations) (src dst : Concrete) :
    Option (PLift (∀ (frame : Frame D) (a b : Ty) (op : Operand),
      concrete (context_for frame) a = some src → concrete (context_for frame) b = some dst →
      ∀ l vs, Language.traverse (Denotation.read (context_for frame) l) [op] = some vs →
      ArgumentTypes D [src] vs → ∃ w, HasType D dst w ∧
        evaluate (context_for frame) l (.intrinsic (.transmute a b) [op]) = gives w ∧
        NonzeroAt [(0,0)] w)) := do
  let cert ← leadingAddress D src dst
  if round : checkSpill D (D.limits.max_type_depth+1) dst = true then
    return ⟨fun _ _ _ _ left right =>
      total (post := fun _ => NonzeroAt [(0,0)]) left right cert.down.1 cert.down.2.1
        (.refl _) cert.down.2.2 (checkSpill_sound round)⟩
  else none

def retainsAddress (frame : Frame D) (a b : Ty) (src dst : Concrete) (op : Operand) :
    Option (PLift (∀ l vs, Language.traverse (Denotation.read (context_for frame) l) [op] = some vs →
      ArgumentTypes D [src] vs → ∃ w, HasType D dst w ∧
        evaluate (context_for frame) l (.intrinsic (.transmute a b) [op]) = gives w ∧
        NonzeroAt [(0,0)] w)) := do
  if h : concrete (context_for frame) a = some src ∧ concrete (context_for frame) b = some dst then
    let change ← addressChange D src dst
    return ⟨change.down frame a b op h.1 h.2⟩
  else none

end Rust.Coverage.Transmutation
