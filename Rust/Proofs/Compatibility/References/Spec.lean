-- Local: Reference contracts and typing premises for load and store proofs.
module

public import Rust.Logic.Typing.Storage.Stack
public import Rust.Logic.Typing.Instructions.Entry
public import Rust.Proofs.Compatibility.Transfers.Spec

@[expose] public section
namespace Rust.References
open Rust.Coverage (Traces)

open Rattle Rattle.Language Rattle.Assertions Rattle.Triples.State Rattle.Ownership
open Rattle.Typing Rattle.Checker Rattle.Sep.Statements Rust.Transfers

variable {C : Type} {D : Declarations} {S : Setting (space C)}

abbrev Reference (Z : Scene D S) (s : Checker.State) (i : Local) (c : Concrete)
    (exclusive : Bool := false) :=
  ReferenceTo Z s i (Referent C D c exclusive)

/-- A plain load through a reference, followed by local transfers.
    The returned byte share is available to the postcondition. -/
inductive Load (Z : Scene D S) (s : Checker.State) : Body → Traces → Prop where
  | deref {i j ty c b xs}
    : local_type Z.typing.frame i = some (.scalar .non_null)
      → Denotation.concrete (context_for Z.typing.frame) ty = some c → HasLayout D c
      → local_type Z.typing.frame j = some c → Reference Z s i c
      → TypedTransfers Z.typing.frame b xs
      → (∀ r result,
          HasType D Z.typing.frame.result result
          → Entails (sep (Readable C D c r) Z.typing.carried)
              ((activation S Z.typing).post result))
      → Load Z s (.assign j (.load (.deref (.copy i) ty)) ⨾ b)
          (before (some (i, ⟨[.behind], .copy⟩)) (before (some (j, ⟨[], .write⟩)) xs))

/-- The selected field and its siblings form a separating conjunction.
    Replacing the field's bytes while preserving its type restores the
    original resource, including the untouched siblings. -/
def Part (D : Declarations) (P : Value → Pred C) (c : Concrete) (off : Nat)
    (exclusive : Bool) :=
  ∀ p,
    ∃ rest : Pred C,
      P (.ptr p) = sep (Referent C D c exclusive (.ptr (Denotation.offset_by p off))) rest

abbrev Chain (F : Frame D) (P : Value → Pred C) :=
  AliasChain F (FitsOffset D P) (Part D P)

/-- At a function boundary the retained ownership must satisfy the
    caller's contract. Inside a storage scope it goes back to the allocator. -/
abbrev Using (Z : Scene D S) (P : Value → Pred C) (aliases : List Local) :=
  Chain Z.typing.frame P
    (fun r result =>
      Entails (sep (P r) Z.typing.carried) ((activation S Z.typing).post result))
    (aliases.map fun i => (i,0))

abbrev Through (Z : Scene D S) (c : Concrete) (exclusive : Bool) :=
  Using Z (Referent C D c exclusive)

end Rust.References
