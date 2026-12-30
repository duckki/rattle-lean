-- Local: Derived typing rules for register operations and returns.
module

public import Rust.Logic.Typing.References.Operations

@[expose] public section
namespace Rust.References
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.Borrow.Places Rust.Borrow.Flow Rust.Transfers
variable {D : Declarations}

theorem run_pure {rv ops} (shape : pureOperands rv = some ops) (v : Value) :
    ∀ t, (run_rvalue t rv (gives v)).raw.out.1 = .ret v := by
  cases rv <;> first | exact fun _ => rfl | contradiction | skip
  case intrinsic name xs => cases name <;> first | exact fun _ => rfl | contradiction

/-- Widening the address range preserves both pointer bits and provenance. -/
theorem eraseNonNull {D : Declarations} {v : Value} (typed : HasType D (.scalar .non_null) v) :
    HasType D (.scalar .raw_pointer) v := by
  obtain ⟨_,bytes,enc⟩ := typed
  refine ⟨rfl,bytes,?_⟩
  cases v <;> try contradiction
  case ptr p =>
    change only_if (leb 1 p.address && ltb p.address (address_space D.target)) _ = some _ at enc
    change only_if (leb 0 p.address && ltb p.address (address_space D.target)) _ = some _
    cases h : leb 1 p.address <;> simp [h,only_if,leb] at enc ⊢
    exact enc

theorem Operations.assign {F : Frame D} {f : Language.Function} {src args edge starts j c arg reads xs tail}
    (input : TypedOperand F f c arg reads) (dest : local_type F j = some c)
    (plain : src.reference j = none) (more : Operations F f src args edge starts xs tail) :
    Operations F f src args edge starts (reads.map Sum.inl ++ .inl (j,⟨[],.write⟩) :: xs)
      (.assign j (.operand arg) ⨾ tail) := by
  have inputs : Arguments F f [c] [arg] reads := by
    simpa using (Arguments.cons input .nil)
  refine .compute rfl inputs ?_ dest plain more
  intro l vs h types
  cases types with
  | cons hv rest =>
    cases rest
    cases eq : Denotation.read (context_for F) l arg <;>
      simp [Language.traverse,Language.bind,eq] at h
    subst_vars
    exact ⟨_,hv,by simp [evaluate,eq]⟩

theorem Operations.ret {F : Frame D} {f : Language.Function} {src args edge starts j move}
    (bound : j < (local_types f).length) (ty : local_type F j = some F.result)
    : Operations F f src args edge starts [.inl (j,⟨[],readMode move⟩)]
        (.return (.copy j) ⨾ .skip) :=
  .returnOperand (.register bound ty)

end Rust.References
