-- Local: static layout requirements of an open Rust frame, indexed by MIR local.
module

public import Rust.Translation.Frame
public import Rust.Logic.Typing.Storage.Homes

@[expose] public section
namespace Rust.Storage
open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Denotation
open Rust.References

variable (s : Structural.Frame) (bbs : List Miri.MIR.BasicBlock)

/-- The result follows the parameters in the borrow projection. -/
def logical (i : Nat) :=
  MIR.logicalLocal s.arity i

def binding (types : Nat → Concrete) (i : Nat) : Local × Local × Concrete :=
  (logical s i,s.home i,types i)

/-- The innermost allocation appears first in the separation proof. -/
def bindings (types : Nat → Concrete) : Homes :=
  ((List.range s.locals).map (binding s types)).reverse

/-- Layout assumptions are per MIR type. No address, allocation token,
    local register number or program counter is supplied by the caller. -/
structure Layouts {D : Declarations} (F : Frame D) (types : Nat → Concrete) : Prop where
  resolve : ∀ i, i < s.locals → concrete (context_for F) (s.slotTy bbs i) = some (types i)
  layout : ∀ i, i < s.locals → HasLayout D (types i)
  spill : ∀ i, i < s.arity → Storable D (types (i + 1))

end Rust.Storage
