-- Local: Rust borrow safety and Rattle entry safety for the same lowered bodies.
module

public import Rust.Logic.Typing.Function

@[expose] public section
namespace Rust.Correctness
open Rust.Borrow.Flow (Checks)
open Rattle Rattle.Assertions Rattle.Triples.State Rattle.Checker Rattle.Ownership

variable {C : Type} {D : Language.Declarations} {interpret : C → Pred C}
  {claims : RunClaims} {contracts : Contracts C}
  {Z : Scene D (Stored.setting interpret D claims contracts)}
  (laws : HolderLaws Z) (s : Checker.State) (around : Around)
  (goal : Ends → Models → Prop)

/-- For a well-typed function with valid inputs and sound call contracts,
    `BorrowSafe` implies Rattle entry safety. For the single-threaded partial
    claim, the empty obligation ledger suffices for `DispatchProgress`.
    Proved by `Rust.Compatibility.safety_compatibility` in `Rust.Proofs.Compatibility.Typing`. -/
def SafetyCompatibility : Prop :=
  let rules : HolderLaws (partialScene Z) := {laws with}
  ∀ src f inputs,
    WellTyped Z.typing.frame src f inputs
    → ValidInputs rules s around goal f inputs
    → SoundCalls (partialScene Z) inputs
    → Rust.BorrowSafe src f
    → Safe rules s around goal (.about .to_go_on (.before_body f.body .in_function))

/-- For arbitrary Rattle claims, typing and borrow safety
    imply Rattle entry safety given valid inputs, contracts for declared
    calls and dispatch progress.
    Proved by `Rust.Compatibility.type_soundness` in `Rust.Proofs.Compatibility.Typing`. -/
def TypeSoundness : Prop :=
  ∀ src f inputs,
    WellTyped Z.typing.frame src f inputs
    → ValidInputs laws s around goal f inputs
    → SoundCalls Z inputs
    → Rust.BorrowSafe src f
    → DispatchProgress Z src f
    → Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function))

/-- Every runtime body lowers to its canonical frame and dispatch. Entry safety
    follows from `FrameTyping` and the other premises of `TypeSoundness`,
    or from a checked borrow graph and instruction conditions for that graph.
    Proved by `Rust.Compatibility.runtime_entry_soundness` in `Rust.Proofs.Compatibility.RuntimeEntry`. -/
def RuntimeEntrySoundness : Prop :=
  ∀ (c : Array Miri.MIR.Body) (env : Nat → Structural.Interface),
    (∀ b ∈ c, Structural.runtime b = true)
    → ∃ m : TypedBody.Module,
        Structural.embedCrate c env = some m
        ∧ ∀ (i : Nat) (b : Miri.MIR.Body),
            c[i]? = some b
            → let frame := Structural.frame {env i with first := c.size} b
              let blocks := b.basicBlocks.toList
              ∃ (item : TypedBody.Item) (f : Language.Function) (arms : Language.Arms),
                m.items[i]? = some item
                ∧ m.lower[i]? = some (some f)
                ∧ Typed.lower_function (TypedBody.languageItems m.first) item.body
                  = some f
                ∧ f.body = (frame.plan blocks arms).body
                ∧ (∀ src inputs,
                    FrameTyping Z.typing.frame frame blocks arms src f inputs
                    → Rust.BorrowSafe src f
                    → ValidInputs laws s around goal f inputs
                    → SoundCalls Z inputs
                    → DispatchProgress Z src f
                    → Safe laws s around goal
                        (.about .to_go_on (.before_body f.body .in_function)))
                ∧ ∀ src g,
                    Checks src f g
                    → Instructions.Conditions laws s around goal src f g
                        b.basicBlocks.size (frame.plan blocks arms)
                    → Safe laws s around goal
                        (.about .to_go_on (.before_body f.body .in_function))

end Rust.Correctness
