-- Local: Rust specification over Rattle MIR.
module

public import Rust.Logic.References

@[expose] public section
namespace Rust.Storage
open Rattle Rattle.Language Rattle.Sep.Statements
open Rust.References Rust.Transfers

/-- Lowering an addressable local reserves a pointer register, writes
    the initial value, then uses the slot through that register or aliases.
    The allocation token stays outside the reference operations. -/
inductive Scoped {D : Declarations} (C : Type) (F : Frame D) : Body → Traces → Prop where
  | spill {i ty c src event tail xs}
    : local_type F i = some (.scalar .non_null)
      → Denotation.concrete (context_for F) ty = some c → HasLayout D c → Storable D c
      → Input F c (.operand src) event
      → Chain F (Writable C D c) (fun _ _ => True) [(i,0)] tail xs
      → Scoped C F
          (.with_storage i ty (.store (.deref (.copy i) ty) src ⨾ tail) ⨾ .skip)
          (before (some (i,⟨[],.write⟩))
            (before event (before (some (i,⟨[.behind],.write⟩)) xs)))

end Rust.Storage
