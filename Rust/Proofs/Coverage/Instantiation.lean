-- Local: Construct concrete witnesses for the symbolic checker's layout premises.
module

public import Rust.Proofs.Coverage.Symbolic

@[expose] public section
namespace Rust.Coverage.Symbolic
open Rattle Rattle.Language Rattle.Sep.Statements Rust.References

variable {D : Declarations} {f : Language.Function}

def placed (D : Declarations) (env : Environment) (t : Ty) : Bool :=
  (concrete_type D.target env t).any fun c => (layout_of D c).isSome

theorem placed_sound {env t} (ok : placed D env t) :
    ∃ c, concrete_type D.target env t = some c ∧ HasLayout D c := by
  simp only [placed,Option.any_eq_true,Option.isSome_iff_exists] at ok
  obtain ⟨c,h,_,layout⟩ := ok
  exact ⟨c,h,by simp [HasLayout,layout_for,layout]⟩

def instantiateWith (image : MIR) (f : Language.Function) (args : List Concrete) :
    Option (Instance (Linked.declarations image) f) := do
  let D := Linked.declarations image
  match env : instantiate D f.generics args with
  | none => none
  | some e =>
    match result : concrete_type D.target e f.result with
    | none => none
    | some c =>
      let frame := Linked.frame image f e c
      if h : ((local_types f).all (placed D e) = true) ∧
          ((stackTypes f.body).all (fun t => placed D e t &&
            checkSpill D (D.limits.max_type_depth + 1) (resolve frame t)) = true) ∧
          ((local_types f).all (fun t => !(variants D f.generics t).isSome ||
            regularCheck D (resolve frame t)) = true) ∧
          ((methodUses f).all fun m => (m.resolve frame).isSome) = true ∧
          (tableUses f).all (tableAt frame) = true ∧
          (Positions.uses f).all (Positions.checkWith false frame f) = true ∧
          ((tagUses D f).all fun p => (p.certify frame).isSome) = true ∧
          ((Positions.stackWrites D f).all fun r => (r.certify frame true).isSome) = true ∧
          ((plainCasts f).all fun p => (castLayout frame p.1 p.2).isSome) = true then
        return ⟨frame,args,env,⟨rfl,result,fun t m => placed_sound (List.all_eq_true.mp h.1 t m)⟩,by
          intro t memb
          obtain ⟨valid,spill⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.2.1 t memb)
          obtain ⟨ty,res,layout⟩ := placed_sound valid
          rw [resolve_eq (F := frame) res] at spill
          exact ⟨ty,res,layout,checkSpill_sound spill⟩,by
          intro t memb declared
          have ok := List.all_eq_true.mp h.2.2.1 t memb
          change (variants D f.generics t).isSome = true at declared
          rw [declared] at ok
          exact regular_sound ok,List.all_eq_true.mp h.2.2.2.1,
          List.all_eq_true.mp h.2.2.2.2.1,List.all_eq_true.mp h.2.2.2.2.2.1,by
          intro p mem
          have found := List.all_eq_true.mp h.2.2.2.2.2.2.1 p mem
          exact (Option.isSome_iff_exists.mp found).choose.down,by
          intro r mem
          have found := List.all_eq_true.mp h.2.2.2.2.2.2.2.1 r mem
          exact (Option.isSome_iff_exists.mp found).choose.down,by
          intro p mem
          have found := List.all_eq_true.mp h.2.2.2.2.2.2.2.2 p mem
          exact (Option.isSome_iff_exists.mp found).choose.down⟩
      else none

/-- One reproducible inhabitant of the symbolic interface. It provides no
    evidence about the choice of substitution made by an original caller. -/
def witnessWith (image : MIR) (f : Language.Function) (actuals : List Concrete) : Bool :=
  decide ((Linked.entries image).map Prod.fst).Nodup &&
    (instantiateWith image f actuals).any fun z => Positions.direct z.frame f

theorem witnessWith_sound {image actuals} (ok : witnessWith image f actuals) :
    Nonempty (DirectInstance image.program.declarations f) := by
  simp only [witnessWith,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨unique,z,_,flat⟩ := ok
  rw [← Linked.declarations_eq unique]
  exact ⟨⟨z,flat⟩⟩

/-- A parameter used as an array length must be a constant, even when
    the function has no explicit constant operand. The witness only
    establishes that a valid substitution exists. -/
def sampleArgument (g : Generics) (i : Nat) : Concrete :=
  if g.terms.any fun term => match term with
    | .array_term _ n | .simd_term _ n => n == i
    | _ => false
  then .a_const 1
  else .scalar (.int .u8)

def witness (image : MIR) (f : Language.Function) :=
  witnessWith image f ((List.range f.generics.parameter_count).map (sampleArgument f.generics))

theorem witness_sound {image} (ok : witness image f) :
    Nonempty (DirectInstance image.program.declarations f) :=
  witnessWith_sound ok

end Rust.Coverage.Symbolic
