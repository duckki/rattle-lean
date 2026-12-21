-- Local: Differential test paired with Grammar.antt.
import Rattle

open Rattle.Codec

def projection : Parser Rattle.Language.Place := do
  return (← getProjection) (.deref (.copy 13) .unit)

def entry : Parser Rattle.Language.Function := do
  return (← getEntry) ⟨⟨0, []⟩, [], .unit, [], .skip⟩

def observe {α : Type} [Repr α] (action : Parser α) (data : Array UInt8) : IO Unit := do
  match parse ⟨data⟩ (bounded data.size action) with
  | .ok value => IO.println ((reprStr value).replace "\n" " ")
  | .error _ => IO.println "rejected"
