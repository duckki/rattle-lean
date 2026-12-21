-- Reference: rattle/logic/typing/src/Proofs/Holder.antt
-- Reference: rattle/logic/types/src/Rules/Loans.antt
-- Reference: rattle/logic/types/src/Stored/Returns.antt
module

public import Rattle.Logic.Typing.Holders.Stored.Parking
public import Rattle.Logic.Typing.Holders.Stored.Names
public import Rattle.Logic.Typing.Holders.Stored.Unseen

@[expose] public section
namespace Rattle.Typing.Holders.Stored
open Rattle.Triples.State Rattle.Ownership.Stored

/-- All structural and loan rules used by the holder constructors. -/
theorem loan_rules {C : Type} (interpret : C → Pred C) (D : Language.Declarations)
    (m : RunClaims) (contracts : Contracts C)
    : LoanRules (setting interpret D m contracts) :=
  loan_rules_of_recovery (recovery interpret m)

end Rattle.Typing.Holders.Stored
