-- Local: Typing, frame and trace premises for proofs about straight-line transfers.
module

public import Rust.Correctness.Compatibility.Loans
public import Rust.Proofs.Coverage.Traces
public import Rattle.Logic.Checker.Proofs

@[expose] public section
namespace Rust.Transfers
open Rust.Coverage (Traces)

open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rattle.Assertions Rattle.Checker Rattle.Typing Rattle.Ownership Rattle.Triples
open Rust.Borrow Rust.Borrow.Places

universe u
variable {D : Declarations} {R : Resources.{u}} {S : Setting R} {Z : Scene D S}

def before (event : Option (Local × Use)) (rest : Traces) : Traces :=
  match event with
  | none => rest
  | some (i, u) => fun j => if j = i then u :: rest j else rest j

/-- Both Rust operand modes become the same Rattle read. -/
def ReadMode (a : Access) := a = .copy ∨ a = .move

/-- Static product type information needed for an infallible projection. -/
def FieldType (D : Declarations) (parent : Concrete) (index : Nat) (child : Concrete) :=
  ∃ shape fields part,
    layout_of D parent = some (aggregate_layout D.target parent shape)
    ∧ shape.variants = [fields]
    ∧ fields[index]? = some part
    ∧ layout_of D child = some part.layout

/-- Type and source access of a pure input. This says nothing about whether
    the source local has been initialized or whether the access is allowed. -/
inductive Input (F : Frame D) (c : Concrete) : Rvalue → Option (Local × Use) → Prop where
  | constant {ty bits v}
    : scalar_value (context_for F) ty bits = some v → HasType D c v
      → Input F c (.operand (.constant ty bits)) none
  | read {i a}
    : local_type F i = some c → ReadMode a
      → Input F c (.operand (.copy i)) (some (i, ⟨[], a⟩))
  | field {i a parent n}
    : local_type F i = some parent → FieldType D parent n c → ReadMode a
      → Input F c (.extract (.copy i) 0 n) (some (i, ⟨Places.field n, a⟩))

/-- Relate an already lowered Rattle MIR body to its per-local traces.
    Project the input before the write, including when the two locals coincide. -/
inductive TypedTransfers (F : Frame D) : Body → Traces → Prop where
  | ret {src event}
    : Input F F.result (.operand src) event
      → TypedTransfers F (.return src ⨾ .skip) (before event (fun _ => []))
  | assign {i c rv event b rest}
    : local_type F i = some c → Input F c rv event → TypedTransfers F b rest
      → TypedTransfers F (.assign i rv ⨾ b)
          (before event (before (some (i, ⟨[], .write⟩)) rest))

/-- The checker binds each parameter at the declared type. -/
structure FrameMatches (Z : Scene D S) (s : Checker.State) (around : Around)
    (f : Language.Function)
    : Prop where
  locals : Z.typing.frame.locals = local_types f
  result : concrete (context_for Z.typing.frame) f.result = some Z.typing.frame.result
  parameters
    : ∀ i,
        i < f.parameters.length
        → let b := binding_of s.variables i
          is_bound s.variables i = true
          ∧ has_a_local Z.tables b.is_in_memory b.kind.type = true
          ∧ ∀ v,
              local_type Z.typing.frame i
              = some (local_for Z b.is_in_memory (around.slots i) b.kind.type v).1

/-- The caller's resources cover the return contract for any well-typed result. -/
structure Entry (laws : HolderLaws Z) (s : Checker.State) (around : Around)
    (goal : Ends → Models → Prop) (f : Language.Function)
    : Prop
    extends FrameMatches Z s around f where
  post
    : ∀ W,
        Holds laws s around W
        → Always W goal
        → ∀ ended v,
            HasType D Z.typing.frame.result v
            → Entails
                (held (hypotheses Z.typing (Checker.context_of Z s around W []) ended))
                ((activation S Z.typing).post v)

/-- One possible start suffices to observe any read before initialization.
    Knows by itself allows additional values in unbound locals. -/
def Realized (laws : HolderLaws Z) (s : Checker.State) (around : Around)
    (goal : Ends → Models → Prop) (f : Language.Function) :=
  ∃ W l ended,
    Nonempty (Holds laws s around W)
    ∧ Always W goal
    ∧ Started Z.typing.frame
    ∧ Knows D W.assigned l
    ∧ (∀ i, f.parameters.length ≤ i → l i = none)
    ∧ Possible S.logic
        (held (hypotheses Z.typing (Checker.context_of Z s around W []) ended))

end Rust.Transfers
