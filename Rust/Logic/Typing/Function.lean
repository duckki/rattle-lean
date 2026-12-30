-- Local: Rust typing and the Rattle interpretation of the function boundary.
module

public import Rust.Logic.Typing.References.Dispatch
public import Rust.Logic.Typing.References.Nested
public import Rust.Logic.Typing.References.Exchange
public import Rust.Logic.Typing.Storage.Stack
public import Rust.Logic.Typing.Storage.Control
public import Rust.Logic.Typing.Storage.Dispatch
public import Rust.Logic.Typing.Storage.Frame
public import Rust.Logic.Typing.Storage.Components
public import Rust.Logic.Typing.Instructions.Entry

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
  /-- On entry the argument holders select one of a nonempty set of
      layouts. Every layout must support this same function. -/
  | family (first : Storage.Parameters) (rest : List Storage.Parameters)
  | indirect (source : Local)
  | cell (source : Local) (offset : Nat)
  | exchange (effect : Exchange)
  /-- Wrap an existing entry with its declaration's static obligations. -/
  | qualified (domain : StaticDomain) (entry : Inputs)

abbrev InputCase (first : Storage.Parameters) (rest : List Storage.Parameters) :=
  {p // p ∈ first :: rest}

abbrev Inputs.reference (i : Local) (cap : Bool) (fields : List (Nat × Concrete)) :=
  Inputs.registers (.one i cap fields)

def carriesPointer (F : Frame D) (i : Local) : Bool :=
  (local_type F i).any fun c => match variants_of D c with
    | some [[.scalar .non_null,_]] => true
    | _ => false

/-- Each directly addressable reference has a holder. An aggregate with
    pointer metadata can be transported as a value, without permission
    to access memory through its data pointer. -/
structure HolderParameters (F : Frame D) (src : Source) (f : Language.Function)
    (args : RegisterTypes)
    : Prop where
  direct : args.owners = []
  distinct : args.roots.Nodup
  parameter
    : ∀ i ∈ args.roots,
        i < f.parameters.length
        ∧ local_type F i = some (.scalar .non_null)
        ∧ (src.reference i = some (args.cap i) ∨
            (src.reference i = none ∧ args.cap i = true ∧ (src.ownedPath i).isSome = true ∧
             args.contents i 0 = src.ownedPath i))
  represented : ∀ i, i < f.parameters.length → (src.reference i).isSome →
    i ∈ args.roots ∨ carriesPointer F i

/-- A register proof that follows all source origins additionally needs a
    view of every reference at entry. -/
structure ReferenceParameters (F : Frame D) (src : Source) (f : Language.Function)
    (args : RegisterTypes) : Prop where
  direct : args.owners = []
  distinct : args.roots.Nodup
  parameter
    : ∀ i ∈ args.roots,
        i < f.parameters.length
        ∧ local_type F i = some (.scalar .non_null)
        ∧ src.reference i = some (args.cap i)
  complete : ∀ i, i < f.parameters.length → (src.reference i).isSome → i ∈ args.roots
  /-- This derivation uses only the reference environment. Additional
      storage providers require the register or component derivation. -/
  referencesOnly : src.addressBindings = []

namespace Inputs

def args : Inputs → RegisterTypes
  | .values => .empty
  | .registers a => a
  | .structured p => p.args
  | .qualified _ entry => entry.args
  | .family .. | .indirect .. | .cell .. | .exchange .. => .empty

def sources : Inputs → Storage.Sources
  | .structured p => p.sources
  | inputs => Storage.entrySources inputs.args

/-- Only inputs that supply reference holders need a correspondence to
    source roots. Value-only operations have no reference capabilities. -/
def Matches (inputs : Inputs) (F : Frame D) (src : Source) (f : Language.Function) :=
  match inputs with
  | .values => True
  | .registers a => HolderParameters F src f a
  | .structured p => p.Matches F src f
  | .family .. | .indirect .. | .cell .. | .exchange .. | .qualified .. => False

end Inputs

inductive RegisterLayout where
  | straight
  | loop (pc : Local) (arms : Arms) (count : Nat)

namespace RegisterLayout

def emitted (src : Source) : RegisterLayout → Nat → Prop
  | .straight => fun j => j = 0
  | .loop _ _ count => fun j => src.arm j < count

def entry (F : Frame D) (src : Source) (f : Language.Function) : RegisterLayout → Prop
  | .straight => (src.accesses f 0).isSome
  | .loop pc arms count =>
      f.body = (toBlock pc 0 ⨾ .loop (Transfers.dispatch pc arms) ⨾ .skip)
      ∧ 0 < count
      ∧ src.arm 0 = 0
      ∧ local_type F pc = some (.scalar (.int .u32))
      ∧ src.reference pc = none

def block (F : Frame D) (src : Source) (f : Language.Function) (args : RegisterTypes)
    (layout : RegisterLayout) (inv : Nat → Locations → Prop) (j : Nat)
    (events : List Event) (next : List Nat) (starts : Locations) :=
  ∃ table,
    src.routes j = some table
    ∧ match layout with
      | .straight =>
          next = []
          ∧ Operations F f src args (fun _ _ _ => False)
              starts (actions 0 events table) f.body
      | .loop pc arms count =>
          Arm F f src args count pc inv next starts
            (actions 0 events table) (blockAt (src.arm j) arms)

end RegisterLayout

/-- Check the boundary once, independently of the lowering strategy. -/
def Inputs.EntryMatches (inputs : Inputs) (F : Frame D) (src : Source)
    (f : Language.Function) :=
  match inputs with
  | .family first rest =>
      ∀ p ∈ first :: rest, p.taken = first.taken ∧ p.Matches F src f
  | .indirect i => i < f.parameters.length ∧ local_type F i = some (Concrete.scalar .non_null)
  | .cell i _ =>
      i < f.parameters.length
      ∧ local_type F i = some (Concrete.scalar .non_null)
      ∧ F.result = Concrete.scalar .non_null
  | .exchange e =>
      f.parameters.length = 2
      ∧ local_type F 0 = some pointerType
      ∧ local_type F 1 = some pointerType
      ∧ F.result = e.resultType
  | .qualified domain entry => domain = src.staticDomain ∧ entry.EntryMatches F src f
  | _ => inputs.Matches F src f

def Inputs.stackCompatible : Inputs → Prop
  | .family .. | .indirect .. | .cell .. | .exchange .. | .qualified .. => False
  | _ => True

/-- A straight-line computation can use the plain value entry or a
    declared boundary that carries the contracts of its imported calls. -/
inductive DirectEntry : Inputs → Prop where
  | values : DirectEntry .values
  | registers (args : RegisterTypes) : DirectEntry (.registers args)

/-- Direct parameter registers and fields of product parameters can
    supply the same control-flow derivation with different initial facts. -/
inductive DispatchEntry (F : Frame D) (n : Nat) : Inputs → Storage.Linear.State → Prop where
  | registers {args} : DispatchEntry F n (.registers args) (Storage.Linear.start n)
  | components {p bindings observed} : Storage.Linear.ComponentEntry F p n bindings observed →
      DispatchEntry F n (.structured p) (Storage.Linear.componentStart n bindings
        (Storage.Linear.indexedInputs p.args p.taken) observed p.excluded p.captures)

/-- Terminal instruction sequences consume a projected trace. Control-flow
    programs use TypedBlocks, after the storage prologue when present. -/
inductive TypedProgram (F : Frame D) (src : Source) (f : Language.Function)
    : Inputs → Prop where
  /-- The same program must type-check under every admissible static
      interpretation. Entry matching independently fixes the domain. -/
  | qualified {domain : StaticDomain} {entry}
    : (∀ facts, domain.Admits facts → TypedProgram F src f entry) →
      TypedProgram F src f (.qualified domain entry)
  | linear {xs inputs cursor cycles}
    : DirectEntry inputs → InitialTrace src f cursor xs cycles →
      Storage.Linear.Program F inputs.args f.parameters.length [] (Storage.Linear.startWith f.parameters.length cursor) xs f.body cycles →
      TypedProgram F src f inputs
  | dispatcher {inputs count q}
    : DispatchEntry F f.parameters.length inputs q →
      Storage.Linear.Dispatcher F inputs.args f src count [] q f.body →
      TypedProgram F src f inputs
  /-- The index can depend on the supplied arguments and resources.
      No index can change a source event or an instruction. -/
  | family {first rest}
    : (∀ p ∈ first :: rest, TypedProgram F src f (.structured p)) →
      TypedProgram F src f (.family first rest)
  | transfers {xs}
    : TypedTransfers F f.body xs → SourcePath src f xs → TypedProgram F src f .values
  | spill {xs}
    : Storage.Scoped F f.body xs → Storage.StackPath src f xs
      → TypedProgram F src f .values
  | stack {inputs : Inputs} {count}
    : inputs.stackCompatible
      → Storage.StackProgram F inputs.args f src count inputs.sources [] (fun _ => false)
          f.body
      → TypedProgram F src f inputs
  | blocks {args layout}
    : ReferenceParameters F src f args
      → RegisterLayout.entry F src f layout
      → TypedBlocks src f (RegisterLayout.emitted src layout) id initialLocations
          (RegisterLayout.block F src f args layout)
      → TypedProgram F src f (.registers args)
  | indirect {i events}
    : src.accesses f 0 = some (events,[]) → Indirect F i events f.body
      → TypedProgram F src f (.indirect i)
  | loadCell {i off events}
    : src.accesses f 0 = some (events,[]) → LoadCell F i off events f.body
      → TypedProgram F src f (.cell i off)
  | exchange {effect}
    : ExchangeBody F src f effect → TypedProgram F src f (.exchange effect)

structure WellTyped (F : Frame D) (src : Source) (f : Language.Function) (inputs : Inputs)
    : Prop where
  entry : inputs.EntryMatches F src f
  program : TypedProgram F src f inputs

/-- Interpret the input types and return contract at the Rattle boundary.
    Ownership belongs to the caller's interpretation of each argument. -/
inductive ValidInputs (laws : HolderLaws Z) (s : Checker.State) (around : Around)
    (goal : Ends → Models → Prop) (f : Language.Function)
    : Inputs → Prop where
  | qualified {domain : StaticDomain} {entry facts}
    : domain.Admits facts → ValidInputs laws s around goal f entry →
      ValidInputs laws s around goal f (.qualified domain entry)
  | values : Entry laws s around goal f → ValidInputs laws s around goal f .values
  | registers {args P}
    : RegisterInput Z s around f args P
      → ValidInputs laws s around goal f (.registers args)
  | structured {p Q P}
    : Storage.ParameterInput Z s around f p Q P
      → ValidInputs laws s around goal f (.structured p)
  | family {first rest Q P}
    : Storage.ParameterFamily Z s around f first.taken
        (fun i : InputCase first rest => i.val) Q P
      → ValidInputs laws s around goal f (.family first rest)
  | indirect {i}
    : IndirectInput Z s around f i → ValidInputs laws s around goal f (.indirect i)
  | cell {i off P}
    : CellInput Z s around f i off P → ValidInputs laws s around goal f (.cell i off)
  | exchange {effect}
    : ExchangeInput Z s around f effect
      → ValidInputs laws s around goal f (.exchange effect)

/-- A plain call has the carried resources. A declared cell call may also
    use the indicated arguments' cells, which it must restore. -/
def CallRequirements (Z : Scene D S) (args : RegisterTypes) :=
  let claim := (Rattle.Typing.activation S Z.typing).claim
  CallContracts D S.logic claim args Z.typing.carried
  ∧ CellContracts D S.logic claim args Z.typing.carried
  ∧ OperationContracts S.logic claim args Z.typing.carried

def SoundCalls (Z : Scene D S) : Inputs → Prop
  | .qualified _ entry => SoundCalls Z entry
  | .values | .indirect .. | .cell .. => True
  | .exchange effect =>
      effect.contract (D := D) S.logic (Rattle.Typing.activation S Z.typing).claim
        Z.typing.carried
  | .family first rest => ∀ p ∈ first :: rest, CallRequirements Z p.args
  | inputs => CallRequirements Z inputs.args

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
    → Ranked src f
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
