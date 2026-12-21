-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rattle.Logic.Triples.Bind

@[expose] public section
namespace Rust.Proofs

export Rattle.Triples.Bind (
  generated rebuild bind_return bind_operation bind_triple bind_when consequence with_fact
)

end Rust.Proofs
