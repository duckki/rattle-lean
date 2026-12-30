-- Local: An inhabited Rattle entry for the converse implications.
module

public import Rust.Correctness.Compatibility.Loans
public import Rust.Proofs.Coverage.Traces
public import Rust.Logic.Typing.Transfers

@[expose] public section
namespace Rust.Transfers

open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rattle.Assertions Rattle.Checker Rattle.Typing Rattle.Ownership Rattle.Triples

universe u
variable {D : Declarations} {R : Resources.{u}} {S : Setting R} {Z : Scene D S}

/-- One possible start suffices to observe any read before initialization.
    Knows by itself allows additional values in unbound locals. -/
def Realized (laws : HolderLaws Z) (s : Checker.State) (around : Around)
    (goal : Ends → Models → Prop) (f : Language.Function) :=
  ∃ W l ended,
    Nonempty (Holds laws s around W)
    ∧ Always W goal
    ∧ Started Z.typing.frame
    ∧ Knows D W.assigned l
    ∧ (∀ i, f.parameters.length ≤ i → l i = none)
    ∧ Possible S.logic
        (held (hypotheses Z.typing (Checker.context_of Z s around W []) ended))

end Rust.Transfers
