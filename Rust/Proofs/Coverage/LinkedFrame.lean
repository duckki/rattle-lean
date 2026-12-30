-- Local: Use the linked Rattle definitions when checking local types and layouts.
module

public import Rust.Proofs.Coverage.Generic
public import Rust.Proofs.Typing.StaticDomain
public import Rattle.Tools.MIR.Link
import Std.Data.HashMap.Lemmas

@[expose] public section
namespace Rust.Coverage.Linked
open Rattle Rattle.Language Rattle.Sep.Statements

def entries (m : Rattle.MIR) := m.declarations.map fun d => (d.id,d.item)

/-- Kernel evaluation uses a list. The executable program uses a hash map. -/
def table (m : Rattle.MIR) (get : Nat → Option Codec.Declaration) : Declarations where
  target := x86_64
  limits := m.limits
  any_trait := Rattle.MIR.core_any_trait
  types i := match get i with
    | some (.type_definition t) => some t
    | _ => none
  impls i := match get i with
    | some (.impl t) => some t
    | _ => none
  thread_locals i := match get i with
    | some (.thread_local t) => some t
    | _ => none

def declarations (m : Rattle.MIR) := table m (fun i => (entries m).lookup i)

theorem declarations_eq {m : Rattle.MIR} (unique : ((entries m).map Prod.fst).Nodup) :
    declarations m = m.program.declarations := by
  have same (i : Nat) : (Std.HashMap.ofList (entries m))[i]? = (entries m).lookup i := by
    cases h : (entries m).lookup i with
    | none =>
      apply Std.HashMap.getElem?_ofList_of_contains_eq_false
      apply Bool.eq_false_iff.mpr
      intro has
      have witness := List.mem_map.mp (List.contains_iff_mem.mp has)
      obtain ⟨p,mem,rfl⟩ := witness
      simpa using List.lookup_eq_none_iff.mp h p mem
    | some v =>
      apply Std.HashMap.getElem?_ofList_of_mem (k := i) (by simp)
      · simpa only [List.nodup_iff_pairwise_ne,List.pairwise_map,beq_eq_false_iff_ne] using unique
      obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp h
      rw [eq]; simp
  change table m _ = table m (fun i => (Std.HashMap.ofList (entries m))[i]?)
  simp only [same]

theorem valid : IsValidTarget x86_64 :=
  ⟨⟨3,rfl⟩,⟨4,rfl⟩,⟨3,rfl⟩,⟨12,rfl⟩,by decide,by decide⟩

def frame (m : Rattle.MIR) (f : Language.Function) (env : Environment) (c : Concrete) :
    Frame (declarations m) where
  valid := valid
  known := ⟨(declarations m).types,(declarations m).impls,fun _ _ => id,fun _ _ => id,
    m.limits.max_type_depth,Nat.le_refl _⟩
  environment := env
  locals := local_types f
  result := c

def checkFrameAt (m : Rattle.MIR) (f : Language.Function) (actuals : List Concrete)
    (check : Frame (declarations m) → Bool) : Bool :=
  decide ((entries m).map Prod.fst).Nodup &&
  (instantiate (declarations m) f.generics actuals).any fun env =>
    (concrete_type x86_64 env f.result).any fun c => check (frame m f env c)

abbrev checkFrame (m : Rattle.MIR) (f : Language.Function) := checkFrameAt m f []

def frameTests (m : Rattle.MIR) (f : Language.Function)
    (tests : Frame (declarations m) → List Bool) : List Bool :=
  decide ((entries m).map Prod.fst).Nodup ::
    ((instantiate (declarations m) f.generics []).bind fun env =>
      (concrete_type x86_64 env f.result).map fun c => tests (frame m f env c)).getD [false]

theorem frameTests_sound {m : Rattle.MIR} {f : Language.Function}
    {tests : Frame (declarations m) → List Bool} (ok : (frameTests m f tests).all id = true) :
    checkFrame m f (fun F => (tests F).all id) := by
  simp only [frameTests,checkFrame,checkFrameAt] at *
  cases h : instantiate (declarations m) f.generics [] with
  | none => simp_all
  | some env =>
    cases he : concrete_type x86_64 env f.result <;> simp_all

def TypedAt (m : Rattle.MIR) (f : Language.Function) (s : Borrow.Flow.Source) (actuals : List Concrete) : Prop :=
  ∃ F : Frame m.program.declarations,
    instantiate m.program.declarations f.generics actuals = some F.environment ∧
    F.locals = local_types f ∧
    concrete_type x86_64 F.environment f.result = some F.result ∧
    ∃ inputs, WellTyped F s f inputs

abbrev Typed (m : Rattle.MIR) (f : Language.Function) (s : Borrow.Flow.Source) := TypedAt m f s []

theorem checkFrameAt_sound {m : Rattle.MIR} {f : Language.Function} {s : Borrow.Flow.Source}
    {actuals} {check : Frame (declarations m) → Bool} (ok : checkFrameAt m f actuals check)
    (sound : ∀ F, check F → ∃ inputs, WellTyped F s f inputs) :
    TypedAt m f s actuals := by
  simp only [checkFrameAt,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨unique,env,inst,c,result,test⟩ := ok
  unfold TypedAt
  rw [← declarations_eq unique]
  exact ⟨frame m f env c,inst,rfl,result,sound _ test⟩

theorem checkFrame_sound {m : Rattle.MIR} {f : Language.Function} {s : Borrow.Flow.Source}
    {check : Frame (declarations m) → Bool} (ok : checkFrame m f check)
    (sound : ∀ F, check F → ∃ inputs, WellTyped F s f inputs) :
    Typed m f s := checkFrameAt_sound ok sound

/-- An empty domain rules out every call. Still instantiate the Rattle
    frame and check the boundary on the original function. -/
def qualifiedCheck (m : Rattle.MIR) (f : Language.Function) (s : Borrow.Flow.Source) :=
  s.staticDomain.blocked && checkFrame m f (fun _ => true)

theorem qualified_sound {m f s} (ok : qualifiedCheck m f s) : Typed m f s := by
  obtain ⟨empty,frame⟩ := Bool.and_eq_true_iff.mp ok
  apply checkFrame_sound frame
  intro F _
  exact ⟨.qualified s.staticDomain .values,⟨rfl,trivial⟩,
    .qualified (fun facts h => False.elim (StaticDomain.blocked_sound empty facts h))⟩

/-- Check the original Rattle function for every substitution, with
    the frame and input contracts specialized to those arguments. -/
def Uniform (m : Rattle.MIR) (f : Language.Function) (s : Borrow.Flow.Source) : Prop :=
  ∀ actuals, actuals.length = f.generics.parameter_count → TypedAt m f s actuals

theorem uniform {m : Rattle.MIR} {f : Language.Function} {s : Borrow.Flow.Source}
    {check : Frame (declarations m) → Bool}
    (ok : ∀ g : Nat → Concrete, checkFrameAt m f ((List.range f.generics.parameter_count).map g) check)
    (sound : ∀ F, check F → ∃ inputs, WellTyped F s f inputs) :
    Uniform m f s := by
  intro actuals len
  let g := fun i : Nat => actuals[i]?.getD (.scalar .unit)
  have eq : (List.range f.generics.parameter_count).map g = actuals := by
    apply List.ext_getElem
    · simp [len]
    · intro i _ hi
      simp [g,List.getElem?_eq_getElem hi]
  rw [← eq]
  exact checkFrameAt_sound (ok g) sound

end Rust.Coverage.Linked
