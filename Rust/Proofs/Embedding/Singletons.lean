-- Local: Only an impossible by-value field can eliminate a constructor.
module

public import Rust.Translation.Emit.Singletons

@[expose] public section
namespace Rust.Translation
open Miri.MIR

/-- The two requirements on a family of types supporting values.
    No assumption of completeness or a closed type table is needed.
    Missing type information cannot justify excluding a constructor. -/
structure SupportsValues (f : MIR.Function) (has : TyId → Prop) : Prop where
  array : ∀ {t e n}, f.types[t]? = some (.array e n) → n ≠ 0 → has t → has e
  aggregate : ∀ {t k ts vs}, f.types[t]? = some (.aggregate k ts) →
    (k matches .frame ..) = false → variantFields k ts = some vs →
    has t → ∃ xs ∈ vs, ∀ x ∈ xs, has x

variable {f : MIR.Function} {has : TyId → Prop}

theorem emptyType_sound (support : SupportsValues f has) {fuel t}
    (empty : emptyType f fuel t = true) : ¬has t := by
  intro live
  induction fuel generalizing t with
  | zero => contradiction
  | succ fuel ih =>
    rw [emptyType] at empty
    split at empty
    · next e n found =>
        simp only [Bool.and_eq_true,bne_iff_ne] at empty
        obtain ⟨pos,blocked⟩ := empty
        exact ih blocked (support.array found pos live)
    · next k ts found =>
        simp only [Bool.and_eq_true,Bool.not_eq_true',Option.any_eq_true] at empty
        obtain ⟨regular,vs,fields,all⟩ := empty
        obtain ⟨xs,mem,values⟩ := support.aggregate found regular fields live
        obtain ⟨x,atField,blocked⟩ := List.any_eq_true.mp (List.all_eq_true.mp all xs mem)
        exact ih blocked (values x atField)
    · contradiction

/-- Every constructor whose fields can actually be supplied has the
    original tag and exact field list returned by the singleton search. -/
theorem uniqueVariant_only (support : SupportsValues f has) {k ts tag args vs i xs}
    (selected : uniqueVariant f k ts = some (tag,args)) (fields : variantFields k ts = some vs)
    (variant : vs[i]? = some xs) (live : ∀ x ∈ xs, has x) : (i,xs) = (tag,args) := by
  have keep : xs.any (emptyType f (f.types.size + 1)) = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨x,mem,blocked⟩ := List.any_eq_true.mp found
    exact emptyType_sound support blocked (live x mem)
  have hit : (xs,i) ∈ vs.zipIdx.filter
      (fun (ys,_) => !ys.any (emptyType f (f.types.size + 1))) :=
    List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr variant,by simp [keep]⟩
  simp only [uniqueVariant,fields,bind,Option.bind] at selected
  split at selected
  · next ys j eq =>
      rw [eq] at hit
      cases List.mem_singleton.mp hit
      exact Option.some.inj selected
  · contradiction

end Rust.Translation
