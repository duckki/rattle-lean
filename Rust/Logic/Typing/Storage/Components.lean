-- Local: Connect the component holders of an argument to Rattle register projections.
module

public import Rust.Logic.Typing.Storage.Parameters
public import Rust.Logic.Typing.Storage.Linear

@[expose] public section
namespace Rust.Storage.Linear
open Rattle Rattle.Language Rattle.Sep.Statements Rust.References Rust.Borrow.Places

/-- A component is indexed by its parameter and its physical sequence
    of variant and field indices. The value is a root in the holder
    bundle, independent of the parameter's register number. -/
abbrev Components := List ((Local × Trail) × Local)

def indexedInputs (args : RegisterTypes) (taken : List Local) :=
  if args.regions.isEmpty then [] else taken.filter fun i =>
    (args.regions.lookup i).isSome && (args.fixedCells.lookup i).isNone

/-- Observations concern one particular component of an argument.
    They convey no storage permission. The entry must supply an actual
    value at that path, including the enclosing variant choices. -/
abbrev Observations := List ((Local × Trail) × ValueFact)

def componentStart (n : Nat) (bindings : Components) (indexed : List Local := [])
    (observed : Observations := []) (excluded : FieldExclusions := [])
    (captures : FieldCaptures := []) : State :=
  {start n with memory := inputOrigins excluded captures, links := fun i path =>
    if path = [] ∧ i ∈ indexed then some (.parameter i true)
    else if (observed.lookup (i,path)).isSome then (observed.lookup (i,path)).map observedLink
    else (bindings.lookup (i,path)).map fun d => .captured i d}

/-- The input supplies the actual pointers at each component of the
    selected variants. A missing projection gives no pointer fact.
    An extent alone gives no read or write permission. -/
def ComponentOrigin (D : Declarations) (args : RegisterTypes) (bindings : Components)
    (i : Local) (base : Local → Pointer) (v : Value) : Prop :=
  ∀ trail r, ((i,trail),r) ∈ bindings → follow (some v) trail ≠ none →
    follow (some v) trail = some (.ptr (base r)) ∧
    (∀ cap t, args.nested i r = some (cap,t) → Extent D t (base r)) ∧
    (∀ cell ∈ args.views r, cell.extent D (base r))

/-- A component holder is distinct from a register holding a direct
    reference. Its resources describe a whole cell or its selected fields.
    The argument type must expose the same pointer and source slot. -/
structure ComponentEntry {D : Declarations} (F : Frame D) (p : Parameters) (n : Nat)
    (bindings : Components) (observed : Observations := []) : Prop where
  fresh : ∀ r ∈ p.args.roots, n ≤ r
  slots : ∀ item ∈ bindings, item.1.1 ∈ p.taken ∧ item.2 ∈ p.args.roots ∧
    bindingSlot F item.1 = some (p.component item.2) ∧
    ∀ cap t, p.args.nested item.1.1 item.2 = some (cap,t) →
      p.args.cap item.2 = cap ∧ (0,t) ∈ p.args.fields item.2
  origin : ∀ i ∈ p.taken, ∀ base v, (p.sources i).Holds base v →
    ComponentOrigin D p.args bindings i base v
  accepts : ∀ i path fact, observed.lookup (i,path) = some fact → i ∈ p.taken ∧
    ∀ base v, (p.sources i).Holds base v →
      ∃ w, follow (some v) path = some w ∧ fact.accept w

end Rust.Storage.Linear
