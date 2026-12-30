-- Local: Separate Rust MIR entry obligations from behavioral assumptions about foreign code.
module

public import Rust.Logic.Typing.Boundary
public import Rattle.Logic.Checker.Function

@[expose] public section
namespace Rust.Boundary
open Rattle Rattle.Checker Rattle.Language Rattle.Denotation Rattle.Ownership
open Rattle.Triples Rattle.Triples.State

variable {C : Type} (interpret : C → Pred C) (claims : RunClaims)
  (api : Interface) (p : Program)

abbrev setting :=
  Stored.setting interpret p.declarations claims (contracts C p.declarations api)

/-- A local implementation has a matching entry world for each invocation
    and a well-typed, borrow-safe body. The entry must recover all resources
    promised to the caller, including lent cells and the reporting ABI. -/
def InternalEntries :=
  ∀ callee vs result me (row : Row p.declarations api callee vs result) f,
    p.functions callee.id = some f
    → ∃ (base : Scene p.declarations (setting interpret claims api p))
        (laws : HolderLaws (partialScene base)) (s : Checker.State) (around : Around)
        (goal : Ends → Models → Prop) (src : Borrow.Flow.Source) (inputs : Inputs),
        Nonempty (CallEntry laws s around goal f callee vs result me row)
        ∧ WellTyped base.typing.frame src f inputs
        ∧ BorrowSafe src f
        ∧ ValidInputs laws s around goal f inputs
        ∧ Uses api inputs

/-- The external contract concerns the actual foreign tree. Rattle handles
    the reservation of the call frame in the surrounding semantics. -/
def ExternalContractsSound :=
  ∀ callee vs result me (row : Row p.declarations api callee vs result),
    p.functions callee.id = none
    → let L := (setting interpret claims api p).logic
      let i := Invocation.call callee vs result
      Triple L ⟨me,partial_fold⟩ (L.pre me i row) (p.foreign callee.id vs result)
        (L.post me i row)

end Rust.Boundary
