-- Local: Check transfer programs uniformly over Rattle type environments.
module

public import Rust.Proofs.Coverage.Transfers

@[expose] public section
namespace Rust.Coverage
open Rattle.Language Rattle.Sep.Statements
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow Rust.Transfers

variable {D : Declarations} {F : Frame D} {f : Function} {s : Source}

/-- Substitution interprets the original local and result types. Layouts
    are supplied by the instantiation, never guessed by the checker. -/
structure ValidFrame (frame : Frame D) (fn : Function) : Prop where
  locals : frame.locals = local_types fn
  result : concrete_type D.target frame.environment fn.result = some frame.result
  layout
    : ∀ t ∈ local_types fn,
        ∃ c, concrete_type D.target frame.environment t = some c ∧ HasLayout D c

def UniformTyping (src : Source) (fn : Function) :=
  ∀ {D : Declarations} (frame : Frame D),
    ValidFrame frame fn → WellTyped frame src fn .values

def sameTypes (fn : Function) : Body → List Event → Bool
  | .seq (.return (.constant .unit 0)) .skip, [] => decide (fn.result = .unit)
  | .seq (.return (.copy i)) .skip, [(j,⟨[],a⟩)] =>
      decide (i = j ∧ (a = .copy ∨ a = .move) ∧ (local_types fn)[i]? = some fn.result)
  | .seq (.assign dst (.operand (.copy i))) tail,
    (j,⟨[],a⟩) :: (k,⟨[],.write⟩) :: rest =>
      decide
        (i = j
          ∧ dst = k
          ∧ (a = .copy ∨ a = .move)
          ∧ (local_types fn)[i]?.isSome
          ∧ (local_types fn)[i]? = (local_types fn)[dst]?)
      && sameTypes fn tail rest
  | _,_ => false

theorem distribute (e : Event) (xs : List Event)
    : (fun i => onLocal i (e :: xs)) = before (some e) (fun i => onLocal i xs) := by
  funext i
  obtain ⟨j,u⟩ := e
  simp [onLocal,before,List.filter_cons]
  split <;> simp_all [eq_comm]

theorem sameTypes_sound (valid : ValidFrame F f) {b raw} (ok : sameTypes f b raw)
    : TypedTransfers F b (fun i => onLocal i raw) := by
  unfold sameTypes at ok
  split at ok
  · have result := valid.result
    rw [of_decide_eq_true ok] at result
    have ty : F.result = .scalar .unit := (Option.some.inj result.symm)
    exact .ret (.constant (v := .unit) rfl (by rw [ty]; exact ⟨rfl,_,rfl⟩))
  · simp only [decide_eq_true_eq] at ok
    obtain ⟨rfl,mode,ty⟩ := ok
    rw [distribute]
    exact .ret (.read (by simp [local_type,valid.locals,ty,valid.result]) mode)
  · rename_i dst i tail j a k rest
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,rfl,mode,someTy,eq⟩,more⟩ := ok
    obtain ⟨t,ty⟩ := Option.isSome_iff_exists.mp someTy
    obtain ⟨c,ct,_⟩ := valid.layout t (List.mem_of_getElem? ty)
    rw [distribute,distribute]
    exact .assign (c := c) (by simp [local_type,valid.locals,← eq,ty,ct])
      (.read (by simp [local_type,valid.locals,ty,ct]) mode) (sameTypes_sound valid more)
  · contradiction

def uniformCheck (src : Source) (fn : Function) :=
  (follow (src.accesses fn) 0 []).any (sameTypes fn fn.body)

theorem uniform_sound (ok : uniformCheck s f) : UniformTyping s f := by
  intro D frame valid
  unfold uniformCheck at ok
  cases h : follow (s.accesses f) 0 [] with
  | none => simp [h] at ok
  | some raw =>
      rw [h] at ok
      exact .transfers (sameTypes_sound valid (raw := raw) ok)
        ⟨raw,follow_walk h,fun _ _ => rfl⟩

end Rust.Coverage

macro "rust_uniform" : tactic =>
  `(tactic| exact Rust.Coverage.uniform_sound (by decide +kernel))
