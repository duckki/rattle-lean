-- Local: Correctness statements for the Rust adaptation of Rattle.
module

public import Rattle.Logic.Sep.Adequate.Runs
public import Rust.Logic.Safety

@[expose] public section
namespace Rust.Correctness
open Rattle.Assertions Rattle.Triples Rattle.Denotation Rattle.Sep.Adequate

/-- A proof about the translated program. Source correspondence is separate. -/
def Adequacy {R : Resources} {L : Logic R} (S : Support L) (p : Program)
    (i : Invocation) :=
  Bodies L p → Initialized S p i → NoFault p i

end Rust.Correctness
