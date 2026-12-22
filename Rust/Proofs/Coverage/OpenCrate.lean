-- Local: Relate open embedding, logical slots and borrow coverage for arbitrary external interfaces.
module

public import Rust.Proofs.Coverage.LinkedCrate
public import Rust.Proofs.Embedding.Structural

@[expose] public section
namespace Rust.Coverage
open Rust.Borrow.Flow Rattle
open Rust.Borrow.Places Rust.Correctness Rust.Translation

/-- The logical Rust slots (arguments, result, then remaining locals)
    fit even when the external symbol choices change the temporary count. -/
theorem embedded_frame
    : ∀ (crate : MIR.Crate) (env : Nat → Structural.Interface) i src,
        crate[i]? = some src
        → Structural.runtime src.body = true
        → ∃ f,
            embeddedFunction crate env i = some f
            ∧ f.parameters.length = src.body.argumentCount
            ∧ src.body.locals.size ≤ (Language.local_types f).length := by
  intro crate env i src atIndex good
  let b := src.body
  let e := {env i with first := crate.size}
  let s := Structural.frame e b
  let bs := b.basicBlocks.toList
  obtain ⟨f,h⟩ := s.lowers bs
  refine ⟨f,?_,?_⟩
  · simp only [embeddedFunction,atIndex,Option.bind_eq_bind,Option.bind_some,
       Structural.embed,good,↓reduceIte]
    exact h
  · let locals := (s.ctx bs).local_types
    have size : locals.length ≥ s.arity + s.localTypes.size := by
      simp [locals,Structural.Frame.ctx,Rattle.Typed.Lowering.local_types,
        Structural.Frame.function,Structural.Frame.vars,Structural.Frame.params,
        Structural.Frame.temps,Structural.Frame.homes,Structural.Frame.locals]
      omega
    unfold Rattle.Typed.lower_function at h
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    change (locals.take s.arity).length = s.arity ∧
      s.localTypes.size ≤ (locals.take s.arity ++ locals.drop s.arity).length
    rw [List.take_append_drop,List.length_take]
    omega

/-- In the structural domain the lowering premise is discharged. Every
    function, including unused ones, needs precisely the static evidence
    for the corresponding item of the lowered Rattle module. -/
theorem open_characterization
    : ∀ (crate : MIR.Crate) (env : Nat → Structural.Interface)
        (facts : Nat → BorrowEvidence),
        (∀ src ∈ crate, Structural.runtime src.body = true)
        → ∃ m : TypedBody.Module,
            Structural.embedCrate crate env = some m
            ∧ (∀ i, m.lower[i]?.join = embeddedFunction crate env i)
            ∧ (OpenCrateCoverage crate env facts
                ↔ ∀ i f,
                    m.lower[i]? = some (some f)
                    → Certified ((facts i).openSource crate env i) f) := by
  intro crate env facts valid
  obtain ⟨m,ms,ok,_,len,_,lower,_⟩ := Structural.crate_embedding crate env valid
  have point (i : Nat) : m.lower[i]?.join = embeddedFunction crate env i := by
    have yes : crate.all (fun f => Structural.runtime f.body) = true :=
      Array.all_eq_true.mpr fun i hi => valid _ (Array.getElem_mem hi)
    rw [Structural.embedCrate,ite_eq_left yes] at ok
    cases ok
    cases h : crate[i]? with
    | none => simp [TypedBody.Module.lower,TypedBody.Module.functions,Structural.moduleOf,
          List.getElem?_zipIdx,h,embeddedFunction]
    | some src =>
        have good := valid src (Array.mem_of_getElem? h)
        simp [TypedBody.Module.lower,TypedBody.Module.functions,Structural.moduleOf,
          List.getElem?_zipIdx,h,embeddedFunction,Structural.embed,good,Structural.item]
  have size : m.lower.length = crate.size := by
    simp [TypedBody.Module.lower,TypedBody.Module.functions,len]
  refine ⟨m,ok,point,?_⟩
  constructor
  · intro covered i f atIndex
    have hi : i < crate.size := size ▸ (List.getElem?_eq_some_iff.mp atIndex).choose
    obtain ⟨f',eq,safe⟩ := covered i hi
    rw [← point,atIndex] at eq
    cases eq
    exact borrow_safe_iff_certified.mp safe
  · intro certified i hi
    have hi' : i < ms.length := by rw [lower,List.length_map] at size; omega
    let f := ms[i]
    have found : m.lower[i]? = some (some f) := by
      rw [lower,List.getElem?_map,List.getElem?_eq_getElem hi']; rfl
    exact ⟨f,by rw [← point,found]; rfl,borrow_safe_iff_certified.mpr (certified i f found)⟩

end Rust.Coverage
