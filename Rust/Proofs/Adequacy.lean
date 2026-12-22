-- Local: No machine fault for an invocation satisfying Rattle adequacy.
module

public import Rattle.Logic.Sep.Adequate.Runs
public import Rattle.Logic.Semantics.Machine.Machine

@[expose] public section
namespace Rust

/-- Independent execution property for a particular program invocation. -/
def NoFault (p : Rattle.Denotation.Program) (call : Rattle.Denotation.Invocation)
    : Prop :=
  ∀ trace, ¬ Rattle.Machine.MayEnd p call .faulted trace

end Rust

namespace Rust.Proofs
open Rattle.Assertions Rattle.Triples Rattle.Denotation Rattle.Sep.Adequate

/-- A proof about the translated program. Source correspondence is separate. -/
theorem no_fault {R : Resources} {L : Logic R} {S : Support L} {p : Program}
    {i : Invocation}
    : Bodies L p → Initialized S p i → NoFault p i :=
  fun bodies init => (adequate bodies init).no_fault

end Rust.Proofs
