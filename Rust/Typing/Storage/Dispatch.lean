-- Local: Type reachable dispatch rows and the stack allocation and spill prologue.
module

public import Rust.Typing.Storage.Operations

@[expose] public section
namespace Rust.Storage
open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Denotation
open Rust.References Rust.Transfers Rust.Borrow.Places Rust.Borrow.Flow

variable {D : Declarations}

/-- The progress obligation applies to the loop inside the allocation
    and spill prologue. -/
def dispatchBody : Body → Body
  | .with_storage _ _ body ⨾ .skip => dispatchBody body
  | .store _ _ ⨾ rest => dispatchBody rest
  | body => body

/-- Each incoming map describes a possible set of reference origins at
    this arm. A join can admit several maps. Every outgoing edge must
    establish an admitted map at the actual target. -/
def Rows (F : Frame D) (args : RegisterTypes) (f : Language.Function) (src : Source)
    (count : Nat) (homes : Homes) (pc : Local) (arms : Arms)
    (start : Sources := entrySources args) :=
  ∃ incoming : Nat → Sources → Prop,
    incoming 0 start
    ∧ ∀ j prior events next,
        src.arm j < count
        → Reaches (src.accesses f) j prior
        → src.accesses f j = some (events,next)
        → ∀ sources,
            incoming (src.arm j) sources
            → StackOps F args homes pc
                (fun via n out => successor src f count next via n ∧ incoming n out)
                f.parameters.length sources events (blockAt (src.arm j) arms)

/-- Only parameters can be initialized in the prologue. The first arm
    starts with all allocated parameter homes filled. -/
inductive StackProgram (F : Frame D) (args : RegisterTypes) (f : Language.Function)
    (src : Source) (count : Nat) (start : Sources)
    : Homes → (Local → Bool) → Body → Prop where
  | stack {homes init i a ty c body}
    : (∀ j b d, (j,b,d) ∈ homes → i ≠ j) → Preserves homes a
      → f.parameters.length ≤ a → local_type F a = some (.scalar .non_null)
      → concrete (context_for F) ty = some c → HasLayout D c → init i = false
      → StackProgram F args f src count start ((i,a,c) :: homes) init body
      → StackProgram F args f src count start homes init (.with_storage a ty body ⨾ .skip)
  | spill {homes init i a ty c body}
    : (i,a,c) ∈ homes → i < f.parameters.length → local_type F i = some c
      → concrete (context_for F) ty = some c → HasLayout D c → Storable D c
      → StackProgram F args f src count start homes
          (fun j => if j = i then true else init j) body
      → StackProgram F args f src count start homes init
          (.store (.deref (.copy a) ty) (.copy i) ⨾ body)
  | dispatch {homes init pc arms}
    : 0 < count → src.arm 0 = 0 → local_type F pc = some (.scalar (.int .u32))
      → Preserves homes pc
      → (∀ i a c, (i,a,c) ∈ homes → init i = decide (i < f.parameters.length))
      → Rows F args f src count homes pc arms start
      → StackProgram F args f src count start homes init
          (toBlock pc 0 ⨾ .loop (Transfers.dispatch pc arms) ⨾ .skip)

end Rust.Storage
