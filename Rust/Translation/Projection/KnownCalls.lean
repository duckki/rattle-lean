-- Local: Call effects that the borrow projection can recover from compiler identity or MIR.
module

public import Lean.Data.Json.FromToJson.Basic

@[expose] public section
namespace Rust.Translation

inductive KnownCallEffect where
  | noReferenceFlow
  | replace
  | swap
  | pin
  | boxNew
  | derefView
  | forward (argument : Nat)
deriving Lean.FromJson, Lean.ToJson

end Rust.Translation
