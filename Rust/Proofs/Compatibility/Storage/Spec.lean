-- Local: Thread history for stack storage proofs.
module

public import Rust.Proofs.Compatibility.References.Spec
public import Rattle.Logic.Semantics.Machine.World

@[expose] public section
namespace Rust.Storage
open Rattle
open Rattle.Machine Rattle.Memory

/-- The executing thread has seen all earlier accesses, as in a
    single-threaded execution starting with the empty history. -/
def Seen (me : ThreadId) (w : World) :=
  ∀ k, k < w.history.accesses.length → w.history.views me k = true

end Rust.Storage
