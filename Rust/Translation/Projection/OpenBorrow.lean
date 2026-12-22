-- Local: Bind Rust access evidence to the result of Rattle typed-body lowering
-- at the original source index. No linked library implementations are needed.
module

public import Rust.Translation.Structural
public import Rust.Translation.Projection.Borrow

@[expose] public section
namespace Rust.Translation

def embeddedFunction (crate : MIR.Crate) (env : Nat → Structural.Interface) (i : Nat)
    : Option Rattle.Language.Function := do
  let src ← crate[i]?
  let f ← Structural.embed {env i with first := crate.size} src.body
  Rattle.Typed.lower_function (TypedBody.languageItems crate.size) f

def BorrowEvidence.openSource (e : BorrowEvidence) (crate : MIR.Crate)
    (env : Nat → Structural.Interface) (i : Nat) :=
  e.source crate i (embeddedFunction crate env i)

end Rust.Translation
