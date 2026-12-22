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
  obtain ⟨f,_,h,_,arity,locals⟩ := s.lowers_frame bs
  refine ⟨f,?_,arity,?_⟩
  · simp only [embeddedFunction,atIndex,Option.bind_eq_bind,Option.bind_some,
       Structural.embed,good,↓reduceIte]
    exact h
  · rw [locals]
    change s.localTypes.size ≤ (s.ctx bs).local_types.length
    simp [Structural.Frame.ctx,Rattle.Typed.Lowering.local_types,
      Structural.Frame.function,Structural.Frame.vars,Structural.Frame.params,
      Structural.Frame.temps,Structural.Frame.homes,Structural.Frame.locals]
    omega

/-- In the structural domain the lowering premise is discharged. Every
    function, including unused ones, needs precisely the static evidence
    for the corresponding item of the lowered Rattle module. -/
theorem open_characterization
    : ∀ (crate : MIR.Crate) (env : Nat → Structural.Interface)
        (facts : Nat → BorrowEvidence),
        (∀ src ∈ crate, Structural.runtime src.body = true)
        → ∃ m : TypedBody.Module,
            Structural.embedCrate (crate.map MIR.Function.body) env = some m
            ∧ (∀ i, m.lower[i]?.join = embeddedFunction crate env i)
            ∧ (OpenCrateCoverage crate env facts
                ↔ ∀ i f,
                    m.lower[i]? = some (some f)
                    → Certified ((facts i).openSource crate env i) f) := by
  intro crate env facts valid
  have runtime : ∀ b ∈ crate.map MIR.Function.body, Structural.runtime b = true := by
    intro b hb
    obtain ⟨src,h,rfl⟩ := Array.mem_map.mp hb
    exact valid src h
  obtain ⟨m,ms,ok,first,len,_,lower,items⟩ :=
    Structural.crate_embedding (crate.map MIR.Function.body) env runtime
  simp only [Array.size_map] at first len items
  have size : m.lower.length = crate.size := by
    simp [TypedBody.Module.lower,TypedBody.Module.functions,len]
  have point (i : Nat) : m.lower[i]?.join = embeddedFunction crate env i := by
    cases h : crate[i]? with
    | none =>
        have beyond : m.lower.length ≤ i := by rw [size]; exact Array.getElem?_eq_none_iff.mp h
        simp [List.getElem?_eq_none beyond,embeddedFunction,h]
    | some src =>
        obtain ⟨item,found,_,embedded,_⟩ := items i src.body (by simp [h])
        simp [TypedBody.Module.lower,TypedBody.Module.functions,found,first,
          embeddedFunction,h,embedded]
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
