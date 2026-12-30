-- Local: Rattle floating arithmetic with explicit internal NaN choices.
module

public import Rust.Proofs.Coverage.FloatBounds
public import Rust.Logic.Typing.Storage.Linear

@[expose] public section
namespace Rust.Coverage.Floating
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.References Rust.Storage.Linear

variable {D : Declarations} {F : Frame D}

theorem typed {f : Ieee.Format} {bits : Nat} (ok : bits < 256 ^ float_size f) :
    HasType D (.scalar (.float f)) (.float f bits) := by
  have same : eqb_Format f f = true := by cases f <;> rfl
  refine ⟨rfl,?_⟩
  change ∃ bytes, (float_layout D.target f).encode 0 _ = some bytes
  simp only [float_layout,same,Bool.cond_true,pattern_bytes,is_pattern,only_if,
    show ltb bits (256 ^ float_size f) = true from Nat.blt_eq.mpr ok]
  exact ⟨_,rfl⟩

theorem integer_total {ty to x k f}
    (t : concrete (context_for F) ty = some (.scalar (.int k)))
    (dest : concrete (context_for F) to = some (.scalar (.float f))) :
    TotalExpression F (.rounding_cast .strict ty to x) [x] [.scalar (.int k)]
      (.scalar (.float f)) := by
  apply cast_values (rounded_value .strict) (fun _ => rfl) t dest
  intro v hx
  obtain ⟨a,rfl⟩ := integer_input hx
  obtain ⟨bound,number⟩ := integer_fit f a
  refine ⟨_,typed bound,?_⟩
  simp [rounded_value,as_float_type,Language.bind,float_result,float_value,number,only_if]

theorem output {f : Ieee.Format} {v : Ieee.Float} (bounded : Fits f v) :
    AllValues (ValuePost D (.scalar (.float f)) none)
      (with_bits (float_value ⟨f,true⟩ v)) := by
  simp only [float_value,Bool.cond_true,only_if]
  cases Ieee.is_nan v with
  | true =>
    apply AllValues.choice (arity := .ω) (fun j => .float f (some_nan f j))
    intro j
    exact ⟨typed (choice_fit f j),by simp⟩
  | false => exact .single ⟨typed bounded,by simp⟩

def arithmetic : BinaryOp → Bool
  | .add .any_nan | .sub .any_nan | .mul .any_nan | .div .any_nan => true
  | _ => false

theorem operation {f : Ieee.Format} {op : BinaryOp} (legal : arithmetic op)
    (p q : Nat) :
    AllValues (ValuePost D (.scalar (.float f)) none)
      (binary_value op (.float f p) (.float f q) >>= gives_in (binary_mode op)) := by
  have eq : eqb_Format f f = true := by cases f <;> rfl
  cases op <;> try contradiction
  all_goals rename_i m; cases m <;> try contradiction
  all_goals
    simp only [binary_value,as_float,Language.bind,common_type,eq,only_if,
      float_binary,float_result,binary_mode,gives_in]
    apply output
    first | apply add_fit | apply sub_fit | apply mul_fit | apply div_fit

theorem binary {op ty x y f} (legal : arithmetic op)
    (t : concrete (context_for F) ty = some (.scalar (.float f))) :
    ∀ l vs, Language.traverse (Denotation.read (context_for F) l) [x,y] = some vs →
      ArgumentTypes D [.scalar (.float f),.scalar (.float f)] vs →
      AllValues (ValuePost D (.scalar (.float f)) none)
        (evaluate (context_for F) l (.binary op ty x y)) := by
  intro l vs reads types
  cases types with
  | cons hx rest =>
    cases rest with
    | cons hy done =>
      cases done
      cases ex : Denotation.read (context_for F) l x <;>
        cases ey : Denotation.read (context_for F) l y <;>
        simp [Language.traverse,ex,ey,Language.bind] at reads
      obtain ⟨rfl,rfl⟩ := reads
      simp only [evaluate,read_as,ex,ey,Language.bind,(has_type_iff t).mpr hx,only_if]
      obtain ⟨p,rfl⟩ := float_input hx
      obtain ⟨q,rfl⟩ := float_input hy
      exact operation legal p q

structure Expression (F : Frame D) (rv : Rvalue) where
  ops : List Operand
  params : List Concrete
  ty : Concrete
  shape : pureOperands rv = some ops
  typed : ∀ l vs, Language.traverse (Denotation.read (context_for F) l) ops = some vs →
    ArgumentTypes D params vs → AllValues (ValuePost D ty none) (evaluate (context_for F) l rv)

def expression (frame : Frame D) : (rv : Rvalue) → Option (Expression frame rv)
  | .binary op ty x y => do
    if legal : arithmetic op then
      match t : concrete (context_for frame) ty with
      | some (.scalar (.float f)) =>
        return ⟨[x,y],[.scalar (.float f),.scalar (.float f)],.scalar (.float f),rfl,binary legal t⟩
      | _ => none
    else none
  | _ => none

end Rust.Coverage.Floating
