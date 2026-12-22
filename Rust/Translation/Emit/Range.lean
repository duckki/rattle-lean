-- Local: Translation from lean-miri syntax to Rattle typed bodies.
module

public import Rattle.Logic.Semantics.Language.Syntax

@[expose] public section
namespace Rust.Translation
open Rattle.Language

-- An ordinary Rattle library function for Iterator::next on half-open
-- integer ranges. The successful comparison makes the increment exact.
def rangeNext (rangeId optionId : TypeId) : Rattle.Language.Function :=
  let elem := Ty.generic 0
  let bounds := Place.deref (.copy 0) (.generic 1)
  let start := Place.field_of bounds 0 0
  ⟨
    ⟨1, [.named_term rangeId [0], .named_term optionId [0]]⟩,
    [.non_null],
    .generic 2,
    [elem, elem, .bool, elem, .generic 2],
    .assign 1 (.load start)
    ⨾ .assign 2 (.load (.field_of bounds 0 1))
    ⨾ .assign 3 (.binary .lt elem (.copy 1) (.copy 2))
    ⨾ .cond (.copy 3)
        (.assign 4 (.binary (.add .strict) elem (.copy 1) (.constant elem 1))
          ⨾ .store start (.copy 4)
          ⨾ .assign 5 (.construct (.generic 2) 1 [.copy 1])
          ⨾ .skip)
        (.assign 5 (.construct (.generic 2) 0 []) ⨾ .skip)
    ⨾ .return (.copy 5)
    ⨾ .skip
  ⟩
end Rust.Translation
