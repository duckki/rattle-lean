-- Local: Reflect operand types and source correspondence into WellTyped.
module

public import Rust.Proofs.Coverage.Automation

@[expose] public section
namespace Rust.Coverage
open Rattle.Language Rattle.Sep.Statements
open Rattle.Denotation (scalar_value)
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow Rust.Transfers

variable {D : Declarations} {F : Frame D}

/-- An extraction needs a layout equality, which clients can supply
    independently of the graph. The default deliberately declines it. -/
structure Fields (D : Declarations) where
  check : Concrete → Nat → Concrete → Bool
  sound : ∀ t n c, check t n c → FieldType D t n c

def noFields (D : Declarations) : Fields D :=
  ⟨fun _ _ _ => false,by simp⟩

def checkInput (fields : Fields D) (frame : Frame D) (c : Concrete)
    : Rvalue → Option Event → Bool
  | .operand (.constant t bits),none =>
      (scalar_value (context_for frame) t bits).any
        fun v =>
          (layout_of D c).any fun layout => (layout.encode 0 v).isSome
  | .operand (.copy i),some (j,⟨[],a⟩) =>
      decide (i = j ∧ local_type frame i = some c ∧ (a = .copy ∨ a = .move))
  | .extract (.copy i) 0 n,some (j,⟨q,a⟩) =>
      (local_type frame i).any
        fun parent =>
          decide (i = j ∧ q = field n ∧ (a = .copy ∨ a = .move))
          && fields.check parent n c
  | _,_ => false

theorem checkInput_sound {fields : Fields D} {c rv event}
    (ok : checkInput fields F c rv event)
    : Transfers.Input F c rv event := by
  unfold checkInput at ok
  split at ok
  · rename_i t bits
    cases h : scalar_value (context_for F) t bits with
    | none => simp [h] at ok
    | some v =>
        apply Transfers.Input.constant h
        cases eq : layout_of D c with
        | none => simp [eq,h] at ok
        | some layout =>
            refine ⟨by simp [HasLayout,layout_for,eq],?_⟩
            simpa [h,eq,layout_for,Option.isSome_iff_exists] using ok
  · simp at ok
    obtain ⟨rfl,ty,mode⟩ := ok
    exact .read ty mode
  · rename_i i n j q a
    cases h : local_type F i with
    | none => simp [h] at ok
    | some parent =>
        simp [h] at ok
        obtain ⟨⟨rfl,rfl,mode⟩,fieldOk⟩ := ok
        exact .field h (fields.sound _ _ _ fieldOk) mode
  · contradiction

/-- A constant consumes no event. Every other input has to match the
    actual next source event, including its copy or move mode. -/
def takeInput (rv : Rvalue) (raw : List Event) : Option Event × List Event :=
  match rv with
  | .operand (.constant ..) => (none,raw)
  | _ => (raw.head?,raw.tail)

theorem takeInput_trace (rv : Rvalue) (raw : List Event)
    : before (takeInput rv raw).1 (fun i => onLocal i (takeInput rv raw).2)
      = fun i => onLocal i raw := by
  funext i
  unfold takeInput
  split
  · rfl
  · cases raw with
    | nil => rfl
    | cons e xs =>
        simp [before,onLocal,List.filter_cons]
        split <;> simp_all [eq_comm]

def checkTransfers (fields : Fields D) (frame : Frame D) : Body → List Event → Bool
  | .seq (.return op) .skip,raw =>
      let input := takeInput (.operand op) raw
      checkInput fields frame frame.result (.operand op) input.1 && input.2.isEmpty
  | .seq (.assign i rv) tail,raw =>
      let input := takeInput rv raw
      (local_type frame i).any
        fun c =>
          checkInput fields frame c rv input.1
          && input.2.head? == some (i,⟨[],.write⟩)
          && checkTransfers fields frame tail input.2.tail
  | _,_ => false

theorem checkTransfers_sound {fields : Fields D} {b raw}
    (ok : checkTransfers fields F b raw)
    : TypedTransfers F b (fun i => onLocal i raw) := by
  cases b with
  | skip => contradiction
  | seq st tail =>
      unfold checkTransfers at ok
      split at ok
      · rename_i raw _ _ op eq
        cases eq
        rw [← takeInput_trace (.operand op) raw]
        simp only [Bool.and_eq_true,List.isEmpty_iff] at ok
        rw [ok.2]
        exact .ret (checkInput_sound ok.1)
      · rename_i raw _ _ i rv _ eq
        cases eq
        rw [← takeInput_trace rv raw]
        cases h : local_type F i with
        | none => simp [h] at ok
        | some c =>
            cases hr : (takeInput rv raw).2 with
            | nil => simp [h,hr] at ok
            | cons event rest =>
                simp [h,hr] at ok
                obtain ⟨⟨input,rfl⟩,more⟩ := ok
                have eq : (fun j => onLocal j ((i,⟨[],.write⟩) :: rest)) =
                    before (some (i,⟨[],.write⟩)) (fun j => onLocal j rest) := by
                  funext j
                  by_cases hij : i = j <;> simp [onLocal,before,hij,Ne.symm]
                rw [eq]
                exact .assign h (checkInput_sound input)
                  (checkTransfers_sound (fields := fields) (raw := rest) more)
      · contradiction

theorem typedFromMIR {s : Source} {f : Rattle.Language.Function} (ks : List Nat)
    (fields : Fields D)
    (ok : (follow (s.accesses f) 0 ks).any (checkTransfers fields F f.body))
    : WellTyped F s f .values := by
  cases h : follow (s.accesses f) 0 ks with
  | none => simp [h] at ok
  | some raw =>
      rw [h] at ok
      exact .transfers (checkTransfers_sound (fields := fields) (raw := raw) ok)
        ⟨raw,follow_walk h,fun _ _ => rfl⟩

end Rust.Coverage

/-- Choose the supplied successor indices and check the actual lowered body. -/
macro "rust_typed" choices:term : tactic =>
  `(tactic| exact Rust.Coverage.typedFromMIR $choices (Rust.Coverage.noFields _) (by decide +kernel))

/-- Verify the supplied live rows, then check all reachable value-transfer paths. -/
macro "rust_borrow" live:term:arg fuel:term:arg modes:term:arg : tactic =>
  `(tactic| exact Rust.Coverage.checkedPaths $live $fuel $modes rfl
     (by decide +kernel) (by decide +kernel))
