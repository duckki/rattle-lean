-- Local: Pure observations of a product field or an enum discriminant.
module

public import Rust.Proofs.Coverage.Products
public import Rust.Proofs.Coverage.Expressions
public import Rust.Proofs.Compatibility.Control.Loops

@[expose] public section
namespace Rust.Coverage.Observations
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements Rust.References Rust.Transfers

variable {D : Declarations} {F : Frame D}

theorem extract {c parent i j} (field : FieldType D parent j c) :
    TotalExpression F (.extract (.copy i) 0 j) [.copy i] [parent] c := by
  intro l vs reads types
  cases types with
  | cons source rest =>
    cases rest
    obtain ⟨fields,w,rfl,get,typed⟩ := field_value field source
    cases val : l i <;> simp [Language.traverse,Denotation.read,val,Language.bind] at reads
    subst_vars
    exact ⟨_,typed,by simp [evaluate,Denotation.read,val,Language.bind,eqb,get]⟩

theorem tagResult {parent s i}
    (rep : layout_of D parent = some (aggregate_layout D.target parent s))
    {l vs} (reads : Language.traverse (Denotation.read (context_for F) l) [.copy i] = some vs)
    (types : ArgumentTypes D [parent] vs) :
    ∃ k < s.variants.length, evaluate (context_for F) l (.variant_of (.copy i)) =
      gives (.int .u32 (.pos k)) := by
  cases types with
  | @cons _ v _ _ source rest =>
    cases rest
    cases val : l i <;> simp [Language.traverse,Denotation.read,val,Language.bind] at reads
    rw [reads] at val
    obtain ⟨_,bytes,enc⟩ := source
    simp only [layout_for,rep,Option.getD_some,aggregate_layout] at enc
    cases v <;> try contradiction
    case aggregate own k vals =>
      by_cases eq : own = parent
      · subst own
        simp only [same_type,decide_true,Bool.cond_true,encode_variant] at enc
        obtain ⟨_,found,_⟩ := Option.bind_eq_some_iff.mp enc
        have bound : k < s.variants.length := (List.getElem?_eq_some_iff.mp found).choose
        exact ⟨_,bound,by simp [evaluate,Denotation.read,val,Language.bind]⟩
      · simp [same_type,eq] at enc

theorem discriminant {parent s i}
    (rep : layout_of D parent = some (aggregate_layout D.target parent s))
    (fits : s.variants.length ≤ 2^32) :
    TotalExpression F (.variant_of (.copy i)) [.copy i] [parent] (.scalar (.int .u32)) := by
  intro l vs reads types
  obtain ⟨k,bound,eq⟩ := tagResult rep reads types
  exact ⟨_,(Proofs.block_number (F := F) (Nat.lt_of_lt_of_le bound fits)).2,eq⟩

def check (frame : Frame D) : (rv : Rvalue) → Option (Expression frame rv)
  | .extract (.copy i) 0 j => do
    let parent ← local_type frame i
    let f ← Products.lookup D parent j
    return ⟨_,_,_,rfl,extract f.typed⟩
  | .variant_of (.copy i) => do
    let parent ← local_type frame i
    if plain : Layouts.plain D parent then
      match shape : shape_of D parent with
      | some s =>
        if h : leb s.size (max_type_size D.target) = true ∧ s.variants.length ≤ 2^32 then
          have rep := Layouts.representation plain shape (by simp [if_small,only_if,h.1])
          return ⟨_,_,_,rfl,discriminant rep h.2⟩
        else none
      | none => none
    else none
  | _ => none

end Rust.Coverage.Observations
