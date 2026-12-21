-- Local: Driver for executing packed Rattle MIR in Lean.
module

public import Rattle.Tools.MIR.Link
public import Rattle.Tools.Run

@[expose] public section
namespace Rattle.MIR

open Denotation Language Machine

/-- File item IDs are 64-bit hashes. Place statics consecutively at their
    layout alignment instead of treating each hash as a page number. -/
def filePlacement (p : Program) : Placement p.declarations.target :=
  Id.run do
    let mut next := p.declarations.target.page_size
    let mut addresses : Std.HashMap StaticId Nat := {}
    for item in p.statics do
      let layout := do
        let env ← instantiate p.declarations ⟨0, item.terms⟩ []
        type_layout ⟨p.declarations, env⟩ item.type
      if let some l := layout then
        let address := round_up next l.align
        addresses := addresses.insert item.id address
        next := address + max 1 l.size
    return { placement p with of_static := fun id => addresses.getD id 0 }

/-- Build an invocation for a MIR function. Arguments are values in the model. -/
def invocation (p : Program) (entry : FunctionId) (args : List Value)
    (generics : List Concrete)
    : Except String Invocation := do
  let some f := p.functions entry | throw s!"unknown function id {entry}"
  let some context := context_of p.declarations f generics
  | throw s!"expected {f.generics.parameter_count} generic arguments"
  let some result := concrete context f.result | throw "unresolved entry result type"
  return .call ⟨entry, generics⟩ args result

def interpret (mir : MIR) (entry : String) (fuel := 2000) (args : List Value := [])
    (generics : List Concrete := []) (schedule : Schedule := [])
    : Except String Ending := do
  let p := mir.program
  let call ← invocation p (← mir.entryId entry) args generics
  let some initial := start call (initial_memory p (filePlacement p))
  | throw "impossible static placement"
  let some ending := run p fuel schedule initial
  | throw "out of fuel or impossible schedule or choice"
  return ending

end Rattle.MIR
