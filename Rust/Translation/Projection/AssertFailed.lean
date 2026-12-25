-- Local: Optional external contract for rustc assertion failures.
module

public import Rust.Translation.Projection.Import

@[expose] public section
namespace Rust.Translation.Import
open Miri.MIR

/-- Supply the caller's unwind contract for direct, diverging core assertions.
    Existing site contracts take precedence. No normal result is produced. -/
def OpenItem.withAssertFailed (item : OpenItem) (f : Rust.MIR.Function)
    (info : BorrowInfo) (effects : CallEffects)
    : BorrowInfo :=
  {
    info with
      call :=
        fun b id =>
          info.call b id
          <|> do
            let block ← f.body.basicBlocks[b]?
            let .Call (.Constant ⟨_,_,.Val .ZeroSized t⟩) args dst none .. :=
              block.terminator.kind | none
            let ref ← (← item.types[t]?).function
            guard
              (ref.definition == id
                && id >= 2 ^ 32
                && !ref.hasLocalBody?.getD false
                && ref.path == "core::panicking::assert_failed"
                && args.size == 4
                && dst.projection.isEmpty)
            let .aggregate .never [] ← f.types[← f.body.locals[dst.localId]?]? | none
            return {returns := [], unwind := some effects}
  }

end Rust.Translation.Import
