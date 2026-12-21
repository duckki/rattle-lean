-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rust.Correctness.Adequacy

@[expose] public section
namespace Rust.Proofs
open Rattle.Assertions Rattle.Triples Rattle.Denotation Rattle.Sep.Adequate

theorem noFault {R : Resources} {L : Logic R} {S : Support L} {p : Program}
    {i : Invocation}
    : Correctness.Adequacy S p i :=
  fun bodies init => (adequate bodies init).no_fault

end Rust.Proofs
