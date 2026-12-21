-- Local: Rust specification over Rattle MIR.
module

public import Rust.Logic.Access
public import Rattle.Logic.Semantics.Machine.Machine

@[expose] public section
namespace Rust.Borrow

open Rattle.Typing

/-- Application of the Rattle access judgments to a whole local. Only the
    guards and loan operations are upstream definitions. -/
inductive Admits : Loans → List Access → Prop where
  | done {L} : Admits L []
  | copy {L rest} : IsReadable L → Admits L rest → Admits L (.copy :: rest)
  | move {L rest} : IsFree L → Admits moved_out rest → Admits L (.move :: rest)
  | destroy {L rest} : IsFree L → Admits moved_out rest → Admits L (.destroy :: rest)
  | share {L k rest}
    : IsReadable L → Admits (shared_with k L) rest → Admits L (.share k :: rest)
  | lend {L k rest} : IsFree L → Admits (lent_to k) rest → Admits L (.lend k :: rest)
  | write {L rest} : IsWritable L → Admits clean rest → Admits L (.write :: rest)
  | endLoan {L k rest} : Admits (after_end k L) rest → Admits L (.endLoan k :: rest)

/-- Rattle loan conditions for the accesses to one local. This is the
    whole-local fragment of the typing rules. -/
def LoanSafe (describes : Accesses) (body : Rattle.Language.Body)
    (i : Rattle.Language.Local) (L : Loans)
    : Prop :=
  OnLocal describes body i (Admits L)

end Rust.Borrow

namespace Rust

/-- Independent execution property for a particular program invocation. -/
def NoFault (p : Rattle.Denotation.Program) (call : Rattle.Denotation.Invocation)
    : Prop :=
  ∀ trace, ¬ Rattle.Machine.MayEnd p call .faulted trace

end Rust
