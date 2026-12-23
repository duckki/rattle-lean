-- Local: Rust typing and the Rattle interpretation of the function boundary.
module

public import Rust.Typing.References.Dispatch
public import Rust.Typing.References.Nested
public import Rust.Typing.References.Exchange
public import Rust.Typing.Storage.Stack
public import Rust.Typing.Storage.Dispatch
public import Rust.Typing.Storage.Frame
public import Rust.Typing.Storage.Parameters
public import Rust.Typing.Instructions.Entry

@[expose] public section
namespace Rust
open Borrow.Flow Borrow.Places Coverage References Transfers
open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Checker Rattle.Assertions
open Rattle.Typing (Setting)
open Rattle.Triples (IsTotal)
open Rattle.Ownership (Ends)
open Rattle.Triples.State (space)

variable {D : Declarations} {C : Type} {S : Setting (space C)} {Z : Scene D S}

inductive Inputs where
  | values
  | registers (args : RegisterTypes)
  | structured (params : Storage.Parameters)
  | cell (source : Local) (offset : Nat)
  | exchange (effect : Exchange)

abbrev Inputs.reference (i : Local) (cap : Bool) (fields : List (Nat × Concrete)) :=
  Inputs.registers (.one i cap fields)

/-- Account for each reference parameter exactly once. -/
structure ReferenceParameters (F : Frame D) (src : Source) (f : Language.Function)
    (args : RegisterTypes)
    : Prop where
  distinct : args.roots.Nodup
  parameter
    : ∀ i ∈ args.roots,
        i < f.parameters.length
        ∧ local_type F i = some (.scalar .non_null)
        ∧ src.reference i = some (args.cap i)
  complete : ∀ i, i < f.parameters.length → (src.reference i).isSome → i ∈ args.roots

namespace Inputs

def args : Inputs → RegisterTypes
  | .values => .empty
  | .registers a => a
  | .structured p => p.args
  | .cell .. | .exchange .. => .empty

def sources : Inputs → Storage.Sources
  | .structured p => p.sources
  | inputs => Storage.entrySources inputs.args

/-- Only inputs that supply reference holders need a correspondence to
    source roots. Value-only operations have no reference capabilities. -/
def Matches (inputs : Inputs) (F : Frame D) (src : Source) (f : Language.Function) :=
  match inputs with
  | .values => True
  | .registers a => ReferenceParameters F src f a
  | .structured p => p.Matches F src f
  | .cell .. | .exchange .. => False

end Inputs

/-- Relate typed instructions and layouts to the source. Rows contain
    the original accesses. No loan schedule or execution is an input. -/
inductive WellTyped (F : Frame D) (src : Source) (f : Language.Function)
    : Inputs → Prop where
  | transfers {xs}
    : TypedTransfers F f.body xs → SourcePath src f xs → WellTyped F src f .values
  | spill {xs}
    : Storage.Scoped F f.body xs → Storage.StackPath src f xs → WellTyped F src f .values
  | stack {inputs : Inputs} {count}
    : inputs.Matches F src f
      → Storage.StackProgram F inputs.args f src count inputs.sources [] (fun _ => false)
          f.body
      → WellTyped F src f inputs
  | direct {args events table}
    : ReferenceParameters F src f args → src.accesses f 0 = some (events,[])
      → src.routes 0 = some table
      → Operations F f src args (fun _ _ _ => False) initialLocations
          (actions 0 events table) f.body
      → WellTyped F src f (.registers args)
  | loadCell {i off events}
    : i < f.parameters.length → local_type F i = some (.scalar .non_null)
      → F.result = .scalar .non_null
      → src.accesses f 0 = some (events,[])
      → LoadCell F i off events f.body
      → WellTyped F src f (.cell i off)
  | exchange {effect}
    : f.parameters.length = 2
      → local_type F 0 = some pointerType → local_type F 1 = some pointerType
      → F.result = effect.resultType → ExchangeBody F src f effect
      → WellTyped F src f (.exchange effect)
  | dispatch {args pc arms count} {offsets : Nat → Locations → Prop}
    : ReferenceParameters F src f args
      → f.body = (toBlock pc 0 ⨾ .loop (Transfers.dispatch pc arms) ⨾ .skip) → 0 < count
      → src.arm 0 = 0 → offsets 0 initialLocations
      → local_type F pc = some (.scalar (.int .u32)) → src.reference pc = none
      → (∀ j prior events next starts,
          src.arm j < count
          → Reaches (src.accesses f) j prior
          → src.accesses f j = some (events,next)
          → offsets j starts
          → ∃ table,
              src.routes j = some table
              ∧ Arm F f src args count pc offsets next
                  starts (actions 0 events table) (blockAt (src.arm j) arms))
      → WellTyped F src f (.registers args)

/-- Interpret the input types and return contract at the Rattle boundary.
    Ownership belongs to the caller's interpretation of each argument. -/
inductive ValidInputs (laws : HolderLaws Z) (s : Checker.State) (around : Around)
    (goal : Ends → Models → Prop) (f : Language.Function)
    : Inputs → Prop where
  | values : Entry laws s around goal f → ValidInputs laws s around goal f .values
  | registers {args P}
    : RegisterInput Z s around f args P
      → ValidInputs laws s around goal f (.registers args)
  | structured {p Q P}
    : Storage.ParameterInput Z s around f p Q P
      → ValidInputs laws s around goal f (.structured p)
  | cell {i off P}
    : CellInput Z s around f i off P → ValidInputs laws s around goal f (.cell i off)
  | exchange {effect}
    : ExchangeInput Z s around f effect
      → ValidInputs laws s around goal f (.exchange effect)

/-- A plain call has the carried resources. A declared cell call may also
    use the indicated arguments' cells, which it must restore. -/
def SoundCalls (Z : Scene D S) : Inputs → Prop
  | .values | .cell .. => True
  | .exchange effect =>
      effect.contract (D := D) S.logic (Rattle.Typing.activation S Z.typing).claim
        Z.typing.carried
  | inputs =>
      let claim := (Rattle.Typing.activation S Z.typing).claim
      CallContracts D S.logic claim inputs.args Z.typing.carried
      ∧ CellContracts D S.logic claim inputs.args Z.typing.carried

/-- The ordinary Rust entry claim permits divergence. Its only carried
    resource is the current thread's empty progress ledger. Keep the
    frame, holders, loan state and return contract chosen by the client. -/
def partialScene (Z : Scene D S) : Scene D S :=
  {
    Z with
      typing :=
        {
          Z.typing with
            fold := Rattle.Triples.partial_fold
            thread := { Z.typing.thread with owes := [] }
            carried := S.logic.obligations Z.typing.thread.id []
        }
  }

/-- Dispatch needs a decreasing rank on source edges or the empty obligation
    ledger for a partial claim. Straight-line bodies have no loop obligation. -/
def DispatchProgress (Z : Scene D S) (src : Source) (f : Language.Function) :=
  ∀ pc arms,
    Storage.dispatchBody f.body = (toBlock pc 0 ⨾ .loop (dispatch pc arms) ⨾ .skip)
    → (∃ rank : Nat → Nat,
        ∀ j prior events next,
          Reaches (src.accesses f) j prior
          → src.accesses f j = some (events,next)
          → ∀ k ∈ next, rank (src.arm k) < rank (src.arm j))
      ∨ (¬ IsTotal Z.typing.fold
          ∧ ∃ rest, Z.typing.carried = S.logic.obligations Z.typing.thread.id [] ∗ rest)

open Storage

/-- Type the source locals and reachable rows of an open runtime body.
    The embedding determines allocation order, argument copies and dispatch.
    Rows specify origins at arm entry. The proof constructs the loop assertion. -/
def FrameTyping {D : Declarations} (F : Frame D) (frame : Structural.Frame)
    (blocks : List Miri.MIR.BasicBlock) (arms : Arms) (src : Source)
    (f : Language.Function) (inputs : Inputs) :=
  src.arm 0 = 0
  ∧ ∃ types,
      Layouts frame blocks F types
      ∧ inputs.Matches F src f
      ∧ Rows F inputs.args f src blocks.length (bindings frame types) frame.pc arms
          inputs.sources

end Rust
