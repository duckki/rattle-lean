-- Local: Track the values and reference origins stored in Rust locals and products.
module

public import Rust.Logic.Typing.References.Contracts

@[expose] public section
namespace Rust.Storage
open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Denotation
open Rust.References Rust.Transfers Rust.Borrow.Places Rust.Borrow.Flow

/-- A root identifies a pointer including its provenance. Ordinary values
    have no extra constraint. No reference ownership is copied. -/
inductive Origin where
  | value
  | root (i : Local)
  | tags (observed : List (Linear.Trail × Nat))
  | refined (valid : (Local → Pointer) → Value → Prop)

@[match_pattern] abbrev Origin.tagged (trail : Linear.Trail) (k : Nat) : Origin := .tags [(trail,k)]
@[match_pattern] abbrev Origin.selected (k : Nat) : Origin := .tagged [] k

/-- The tag belongs to the value reached by this exact sequence of
    product projections. A different field may have a different tag. -/
def HasTag (v : Value) (k : Nat) : Linear.Trail → Prop
  | [] => ∃ c fs, v = .aggregate c k fs
  | path => ∃ c fs, Linear.follow (some v) path = some (.aggregate c k fs)

/-- Keep an exact value across a spill when the layout round-trips. -/
def Origin.known (v : Value) : Origin := .refined fun _ w => w = v

def Origin.Holds (base : Local → Pointer) (v : Value) : Origin → Prop
  | .value => True
  | .root i => v = .ptr (base i)
  | .tags seen => ∀ t ∈ seen, HasTag v t.2 t.1
  | .refined valid => valid base v

/-- An incoming home may require fewer observations of its decoded
    value. Forgetting one field gives no evidence about another. -/
def Origin.Implies (old new : Origin) : Prop :=
  ∀ base v, old.Holds base v → new.Holds base v

def Origin.observations : Origin → List (Linear.Trail × Nat)
  | .tags seen => seen
  | _ => []

def Origin.observe (o : Origin) (trail : Linear.Trail) (k : Nat) : Origin :=
  .tags ((trail,k) :: o.observations)

abbrev Sources := Local → Origin

def entrySources (args : RegisterTypes) : Sources :=
  fun i => if i ∈ args.roots then .root i else .value

def replace (sources : Sources) (j : Local) (o : Origin) : Sources :=
  fun i => if i = j then o else sources i

/-- Reading the bytes back must retain any claimed origin. -/
def Stores (D : Declarations) (c : Concrete) : Origin → Prop
  | .value => Storable D c
  | .root _ => c = .scalar .non_null
  | .tags _ | .refined _ => Write.RoundTrip (layout_for D c)

/-- Each gathered operand satisfies the recorded origin, even when
    later operands reuse a cursor. -/
def Origins (base : Local → Pointer) (sources : List Origin) (vs : List Value) :=
  ∀ (n : Nat) o, sources[n]? = some o → ∃ v, vs[n]? = some v ∧ o.Holds base v

def HoldsValue (D : Declarations) (base : Local → Pointer)
    (o : Origin) (c : Concrete) (v : Value) :=
  HasType D c v ∧ o.Holds base v

/-- Record a variant and the origins of the fields it actually contains. -/
def Origin.variant (D : Declarations) (parent : Concrete) (tag : Nat)
    (types : List Concrete) (os : List Origin)
    : Origin :=
  .refined
    fun base v =>
      ∃ vs,
        v = .aggregate parent tag (to_values vs)
        ∧ ArgumentTypes D types vs
        ∧ Origins base os vs

/-- A product uses the sole variant of its aggregate. -/
def Origin.product (D : Declarations) (parent : Concrete) (types : List Concrete)
    (os : List Origin)
    : Origin :=
  .variant D parent 0 types os

end Rust.Storage
