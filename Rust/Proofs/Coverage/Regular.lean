-- Local: Derive properties of empty and reporting sums from regular Rattle layouts.
module

public import Rust.Proofs.Coverage.Reports
public import Rust.Proofs.Coverage.Encoding
public import Rust.Proofs.Coverage.Observations
public import Rust.Proofs.Coverage.Variants

@[expose] public section
namespace Rust.Coverage.Symbolic
open Rattle Rattle.Language Rattle.Sep.Statements
open Rust.References Rust.Transfers

/-- Substitution preserves the number of variants, the number of fields
    and the ability to encode each inhabited variant. Empty sums have
    neither a default variant nor an explicit tag. -/
structure Regular (D : Declarations) (c : Concrete) : Prop where
  variant : ∀ vs, variants_of D c = some vs → ∀ (k : Nat) ts, vs[k]? = some ts →
    representable D c k ts = true
  count : ∀ vs, variants_of D c = some vs → ∀ s, shape_of D c = some s →
    s.variants.length = vs.length
  empty : variants_of D c = some [] → noConstructor D c = true

variable {D : Declarations} {c payload : Concrete}

def regularCheck (D : Declarations) (c : Concrete) : Bool :=
  (variants_of D c).toList.all fun vs =>
    (List.range vs.length).all (fun k => (vs[k]?).any (representable D c k)) &&
    (shape_of D c).toList.all (fun s => decide (s.variants.length = vs.length)) &&
    (!vs.isEmpty || noConstructor D c)

theorem regular_sound (ok : regularCheck D c) : Regular D c := by
  constructor
  · intro vs hv k ts ht
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp ht
    simp only [regularCheck,hv,Option.toList_some,List.all_cons,List.all_nil,
      Bool.and_true,List.all_eq_true,Bool.and_eq_true] at ok
    simpa [ht] using ok.1.1 k (List.mem_range.mpr lt)
  · intro vs hv s hs
    simp only [regularCheck,hv,hs,Option.toList_some,List.all_cons,List.all_nil,
      Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.2
  · intro hv
    simp [regularCheck,hv] at ok
    exact ok.2

theorem Regular.compatible {vs} (reg : Regular D c) (types : variants_of D c = some vs)
    (nonempty : vs ≠ []) : Encoding.compatible D c vs := by
  obtain ⟨head,tail,rfl⟩ := List.exists_cons_of_ne_nil nonempty
  have first := reg.variant _ types 0 head rfl
  simp only [representable,Option.any_eq_true,decide_eq_true_eq] at first
  obtain ⟨s,shape,_,_,plain,small,_⟩ := first
  have size := reg.count _ types _ shape
  simp only [Encoding.compatible,plain,shape,Option.any_some,small,Bool.true_and,decide_eq_true_eq]
  apply List.ext_getElem
  · simpa only [List.length_map] using size
  intro i h g
  rw [List.getElem_map,List.getElem_map]
  have valid := reg.variant _ types i _ (List.getElem?_eq_getElem (by simpa using g))
  simp only [representable,shape,Option.any_some,List.getElem?_eq_getElem (by simpa using h :
    i < s.variants.length),decide_eq_true_eq] at valid
  exact valid.2.2.1

theorem Regular.observe {vs} {F : Frame D} {i}
    (reg : Regular D c) (types : variants_of D c = some vs)
    (nonempty : vs ≠ []) (bound : vs.length ≤ 2^32) :
    TotalExpression F (.variant_of (.copy i)) [.copy i] [c] (.scalar (.int .u32)) := by
  have ok := reg.compatible types nonempty
  simp only [Encoding.compatible,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨plain,s,shape,small,_⟩ := ok
  have rep := Layouts.representation plain shape (by simp [if_small,only_if,small])
  apply Observations.discriminant rep
  rwa [reg.count _ types _ shape]

/-- Recover the exact tag and field table from the two declared variants.
    The result payload can be an arbitrary substituted type. -/
theorem Regular.report (reg : Regular D c) (types : variants_of D c = some [[],[payload]])
    (placed : HasLayout D payload) :
    ∀ v, HasType D c v → ResultRule.Holds D c [] v (.report payload) := by
  have a := reg.variant _ types 0 [] rfl
  have b := reg.variant _ types 1 [payload] rfl
  simp only [representable,Option.any_eq_true,decide_eq_true_eq] at a b
  obtain ⟨s,shape,fs,first,plain,small,len,_⟩ := a
  obtain ⟨s',shape',gs,second,_,_,len',_⟩ := b
  cases Option.some.inj (shape.symm.trans shape')
  have size := reg.count _ types s shape
  have form : ∃ f, s.variants = [[],[f]] := by
    cases h : s.variants with
    | nil => simp [h] at first
    | cons x xs =>
      cases xs with
      | nil => simp [h] at second
      | cons y ys =>
        simp [h] at first second size
        subst x y ys
        simp at len len'
        obtain ⟨f,rfl⟩ := List.length_eq_one_iff.mp len'
        simp [len]
  obtain ⟨f,fields⟩ := form
  have rep := Layouts.representation plain shape (by simp [if_small,only_if,small])
  have layouts := Layouts.fields (k := 1) plain types shape (types := [payload]) (fs := [f])
    rfl (by rw [fields]; rfl) rfl
  have child : layout_of D payload = some f.layout := by
    rw [show layout_of D payload = some (layout_for D payload) from placed]
    exact congrArg some (by simpa using layouts.symm)
  exact Reports.decode rep fields child

end Rust.Coverage.Symbolic
