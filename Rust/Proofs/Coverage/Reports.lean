-- Local: Recover a reported return value from its declared Rattle layout.
module

public import Rust.Proofs.Coverage.Products

@[expose] public section
namespace Rust.Coverage.Reports
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.Storage Rust.References Rust.Transfers

variable {D : Declarations} {status payload : Concrete}

/-- The shape alone suffices. In particular, an external caller need not
    assume a second result relation to interpret the two variants. -/
theorem decode {s f}
    (rep : layout_of D status = some (aggregate_layout D.target status s))
    (variants : s.variants = [[],[f]])
    (child : layout_of D payload = some f.layout) :
    ∀ v, HasType D status v → ResultRule.Holds D status [] v (.report payload) := by
  rintro v ⟨_,bytes,enc⟩
  simp only [layout_for,rep,Option.getD_some,aggregate_layout] at enc
  cases v <;> try contradiction
  case aggregate own k vs =>
    by_cases eq : own = status
    · subst own
      simp only [same_type,decide_true,Bool.cond_true,encode_variant,variants] at enc
      obtain ⟨fields,hit,more⟩ := Option.bind_eq_some_iff.mp enc
      obtain ⟨data,good,_⟩ := Option.bind_eq_some_iff.mp more
      cases k with
      | zero =>
        cases Option.some.inj hit
        cases vs with
        | no_values => exact ⟨none,rfl,by simp⟩
        | next_value => contradiction
      | succ k =>
        cases k with
        | succ => simp at hit
        | zero =>
          cases Option.some.inj hit
          cases vs with
          | no_values => contradiction
          | next_value v vs =>
            rw [encode_fields] at good
            obtain ⟨bs,head,tail⟩ := Option.bind_eq_some_iff.mp good
            obtain ⟨_,endFields,_⟩ := Option.bind_eq_some_iff.mp tail
            cases vs with
            | next_value => contradiction
            | no_values =>
              refine ⟨some v,rfl,?_⟩
              intro a same
              cases same
              refine ⟨by simp [HasLayout,layout_for,child],bs,?_⟩
              simpa [layout_for,child] using head
    · simp [same_type,eq] at enc

def check (D : Declarations) (status payload : Concrete) :
    Option (PLift (∀ v, HasType D status v → ResultRule.Holds D status [] v (.report payload))) := do
  if plain : Layouts.plain D status then
    match shape : shape_of D status,types : variants_of D status with
    | some s,some [[],[c]] =>
      match parts : s.variants with
      | [[],[f]] =>
        if h : leb s.size (max_type_size D.target) = true ∧ c = payload ∧
            (layout_of D payload).isSome = true then
          have rep := Layouts.representation plain shape (by simp [if_small,only_if,h.1])
          have child : layout_of D payload = some f.layout := by
            have ls := Layouts.fields (k := 1) plain types shape (types := [c]) (fs := [f])
              rfl (by rw [parts]; rfl) rfl
            obtain ⟨_,layout⟩ := Option.isSome_iff_exists.mp h.2.2
            simpa [h.2.1,layout_for,layout] using ls.symm
          return ⟨decode rep parts child⟩
        else none
      | _ => none
    | _,_ => none
  else none

end Rust.Coverage.Reports
