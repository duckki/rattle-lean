-- Local: Derive constructor argument types and encodability from linked declarations.
module

public import Rust.Proofs.Compatibility.References.Layout
public import Rust.Logic.Typing.References.Operations

@[expose] public section
namespace Rust.Coverage
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements Rust.References

variable {D : Declarations} {c : Concrete} {k : Nat} {F : Frame D}

structure Constructor (D : Declarations) (c : Concrete) (k : Nat) where
  params : List Concrete
  build : ∀ vs, ArgumentTypes D params vs →
    HasType D c (.aggregate c k (to_values vs))

/-- A type with neither an explicit tag nor an untagged variant has
    no encodable values. Check this against the actual encoding. -/
def noConstructor (D : Declarations) (c : Concrete) : Bool :=
  Layouts.plain D c && (shape_of D c).any fun shape =>
    leb shape.size (max_type_size D.target) && shape.untagged.isNone &&
      shape.tags.all Option.isNone

theorem noConstructor_sound {v} (empty : noConstructor D c) (typed : HasType D c v) : False := by
  simp only [noConstructor,Bool.and_eq_true,Option.any_eq_true,Option.isNone_iff_eq_none,
    List.all_eq_true] at empty
  obtain ⟨plain,s,shape,⟨small,defaultTag⟩,tags⟩ := empty
  have rep := Layouts.representation plain shape (by simp [if_small,only_if,small])
  obtain ⟨_,bytes,encoded⟩ := typed
  rw [layout_for,rep,Option.getD_some] at encoded
  cases v <;> try contradiction
  case aggregate own i vs =>
    have tag : tag_of_variant s i = none := by
      change Language.bind s.tags[i]? id = none
      cases h : s.tags[i]? with
      | none => rfl
      | some a => exact tags a (List.mem_of_getElem? h)
    simp [aggregate_layout,encode_variant,with_tag,tag,defaultTag,only_if,is_number] at encoded

theorem arguments_inhabited {cs vs} (typed : ArgumentTypes D cs vs) :
    ∀ c ∈ cs, noConstructor D c ≠ true := by
  induction typed with
  | nil => simp
  | cons head _ ih =>
    intro c mem empty
    rcases List.mem_cons.mp mem with rfl | mem
    · exact noConstructor_sound empty head
    exact ih _ mem empty

/-- Conditions on the encoding of one variant, shared by the concrete
    and symbolic checkers. An empty field type makes the input tuple empty. -/
def representable (D : Declarations) (c : Concrete) (k : Nat) (ts : List Concrete) : Bool :=
  (shape_of D c).any fun shape =>
    (shape.variants[k]?).any fun fs => decide (Layouts.plain D c = true ∧
      leb shape.size (max_type_size D.target) = true ∧ fs.length = ts.length ∧
      ((tag_of_variant shape k ≠ none ∨ shape.untagged = some k) ∨
        ts.any (noConstructor D) = true))

theorem representable_sound {vs ts}
    (hv : variants_of D c = some vs) (ht : vs[k]? = some ts)
    (ok : representable D c k ts) (values : List Value) (typed : ArgumentTypes D ts values) :
    HasType D c (.aggregate c k (to_values values)) := by
  simp only [representable,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨shape,hs,fs,hf,plain,small,size,tag⟩ := ok
  have rep := Layouts.representation plain hs (by simp [if_small,only_if,small])
  have layout : layout_for D c = aggregate_layout D.target c shape := by
    simp [layout_for,rep]
  have fields := Layouts.fields plain hv hs ht hf size
  rcases tag with inhab | empty
  · exact Write.variant_typed (by rw [HasLayout,layout,rep]) layout hf fields inhab typed
  obtain ⟨t,mem,none⟩ := List.any_eq_true.mp empty
  exact False.elim (arguments_inhabited typed t mem none)

def constructorFor (D : Declarations) (c : Concrete) (k : Nat) :
    Option (Constructor D c k) := do
  match hv : variants_of D c with
  | some vs =>
    match ht : vs[k]? with
    | some ts =>
      if h : representable D c k ts then return ⟨ts,representable_sound hv ht h⟩
      else none
    | none => none
  | none => none

theorem Constructor.total {ty : Ty} (ctor : Constructor D c k)
    (resolved : concrete (context_for F) ty = some c) (ops : List Operand) :
    TotalExpression F (.construct ty k ops) ops ctor.params c := by
  intro l vs read typed
  exact ⟨_,ctor.build _ typed,by simp [evaluate,resolved,read]⟩

private theorem repeated {v} (n : Nat) (typed : HasType D c v) :
    ArgumentTypes D (Language.«repeat» n c) (Language.«repeat» n v) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons typed ih

theorem Constructor.repeat_total {ty : Ty} {n} (ctor : Constructor D (.array_of c n) 0)
    (resolved : concrete (context_for F) ty = some (.array_of c n))
    (elements : ctor.params = Language.«repeat» n c) (op : Operand) :
    TotalExpression F (.intrinsic (.repeat ty) [op]) [op] [c] (.array_of c n) := by
  intro l vs read types
  cases types with
  | @cons _ v _ _ typed rest =>
    cases rest
    refine ⟨_,ctor.build (Language.«repeat» n v) (elements.symm ▸ repeated n typed),?_⟩
    obtain ⟨layout,_,enc⟩ := typed
    simp [evaluate,read,has_intrinsic,intrinsic_action,resolved,context_for,HasLayout] at *
    simp [layout,enc,Language.bind]

/-- The array constructor has one declared component type repeated
    exactly as often as its fields. Prove this once for every length. -/
theorem array_repeat {ty : Ty} {n} (ok : Layouts.arrayFits D c n)
    (resolved : concrete (context_for F) ty = some (.array_of c n)) (op : Operand) :
    TotalExpression F (.intrinsic (.repeat ty) [op]) [op] [c] (.array_of c n) := by
  obtain ⟨l,shape,small,_⟩ := Layouts.arrayShape ok
  have rep : representable D (.array_of c n) 0 (Language.«repeat» n c) := by
    simp only [representable,Option.any_eq_true,decide_eq_true_eq]
    exact ⟨_,shape,elements l 0 n,rfl,rfl,small,Layouts.arrayLengths l n 0 c,.inl (.inr rfl)⟩
  let ctor : Constructor D (.array_of c n) 0 :=
    ⟨_,representable_sound (vs := [Language.«repeat» n c]) rfl rfl rep⟩
  exact ctor.repeat_total resolved rfl op

end Rust.Coverage
