-- Local: Regression proofs for the Rust adaptation of Rattle.
import Checks.RustCoverage
import Rust.Tools

namespace Tests.Rust.AnTT
open Tests.Rust.Translation (source arg)

private def emit (f : Rust.MIR.Function) :=
  (Rust.TypedBody.ofCrate #[f]).bind Rust.Tools.AnTT.emitModule

#guard (emit (source arg)).toOption.any (·.contains "(B.move 0)")
#guard (emit (source (.Copy ⟨1,#[]⟩))).toOption.any (·.contains "(B.copy 0)")
#guard (emit Coverage.discard).toOption.any (·.contains "B.drop")

-- Array drop glue needs an exit from a loop inside a block.
#guard
  let array := {Coverage.discardPair with types := #[.unit,.param 0,.array 1 3]}
  (emit array).toOption.any
    fun s =>
      s.contains "B.block"
      && s.contains "B.loop"
      && s.contains "B.exit 1"
      && s.contains "B.method"

-- The printer can only represent the fixed fields in the AnTT prelude.
#guard
  match Rust.TypedBody.ofCrate #[source arg] with
  | .ok ⟨first, [item]⟩ =>
      let body := {item.body with must_move := [.variable 0]}
      !(Rust.Tools.AnTT.emitModule ⟨first, [{item with body}]⟩).isOk
  | _ => false

end Tests.Rust.AnTT
