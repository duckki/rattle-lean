-- Local: Static requirements on a function's instantiations.
module

@[expose] public section
namespace Rust

/-- Atoms are local to a declaration. A provider attests the groups of
    facts that cannot hold together. The caller has to supply all the
    required facts with one consistent interpretation of those atoms. -/
structure StaticDomain where
  required : List Nat := []
  conflicts : List (List Nat) := []
deriving DecidableEq

namespace StaticDomain

def Admits (d : StaticDomain) (facts : Nat → Prop) : Prop :=
  (∀ i ∈ d.required, facts i)
  ∧ ∀ group ∈ d.conflicts, (!group.isEmpty) → ¬ (∀ i ∈ group, facts i)

end StaticDomain
end Rust
