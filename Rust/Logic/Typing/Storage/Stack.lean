-- Local: Typing a spilled local and its aliases within a Rattle storage scope.
module

public import Rust.Logic.Typing.References.Types

@[expose] public section
namespace Rust.References
open Rust.Coverage (Traces)
open Rattle Rattle.Language
open Rattle.Sep.Statements Rust.Transfers
variable {D : Declarations}

open Rust.Borrow (Access)
open Rust.Borrow.Places (release)

/-- Registers and byte offsets from the original address. Overwriting a register
    removes every earlier occurrence, including after a self-reborrow. -/
def forget (aliases : List (Local × Nat)) (j : Local) := aliases.filter (·.1 != j)

open Rust.Borrow.Places (Path field)

/-- Straight-line code using one referent. The offset and field checks
    describe the layout visible to aliases. The stack rule instantiates
    both checks with equalities for a single typed cell. -/
inductive AliasChain (F : Frame D) (fits : Nat → Prop)
    (part : Concrete → Nat → Bool → Prop) (done : Value → Value → Prop)
    : List (Local × Nat) → Body → Traces → Prop where
  | finish {refs b xs}
    : TypedTransfers F b xs
      → (∀ r result, HasType D F.result result → done r result)
      → AliasChain F fits part done refs b xs
  | returnRef {refs i off a}
    : (i,off) ∈ refs → ReadMode a → local_type F i = some F.result
      → (∀ p,
          HasType D (.scalar .non_null) (.ptr p)
          → done (.ptr p) (.ptr (Denotation.offset_by p off)))
      → AliasChain F fits part done refs (.return (.copy i) ⨾ .skip)
          (before (some (i, ⟨[], a⟩)) (fun _ => []))
  | assign {refs j d rv event b xs}
    : local_type F j = some d → Input F d rv event
      → AliasChain F fits part done (forget refs j) b xs
      → AliasChain F fits part done refs (.assign j rv ⨾ b)
          (before event (before (some (j, ⟨[], .write⟩)) xs))
  | project {refs i start j place path c off k a b xs}
    : (i,start) ∈ refs → (a = Access.share k ∨ a = .lend k)
      → Projection F i place path c off → fits (start + off)
      → local_type F j = some (.scalar .non_null)
      → AliasChain F fits part done ((j,start + off) :: forget refs j) b xs
      → AliasChain F fits part done refs (.assign j (.address_of place) ⨾ b)
          (before (some (i, ⟨path, a⟩)) (before (some (j, ⟨[], .write⟩)) xs))
  | read {refs i start j place path c off exclusive b xs}
    : (i,start) ∈ refs → Projection F i place path c off → part c (start + off) exclusive
      → HasLayout D c → local_type F j = some c
      → AliasChain F fits part done (forget refs j) b xs
      → AliasChain F fits part done refs (.assign j (.load place) ⨾ b)
          (before (some (i, ⟨path, .copy⟩)) (before (some (j, ⟨[], .write⟩)) xs))
  | store {refs i start place path c off src event b xs}
    : (i,start) ∈ refs → Projection F i place path c off → part c (start + off) true
      → HasLayout D c → Storable D c → Input F c (.operand src) event
      → AliasChain F fits part done refs b xs
      → AliasChain F fits part done refs (.store place src ⨾ b)
          (before event (before (some (i, ⟨path, .write⟩)) xs))
  | endLoan {refs i k b xs}
    : AliasChain F fits part done refs b xs
      → AliasChain F fits part done refs b (before (some (i, release k)) xs)

end Rust.References

namespace Rust.Storage
open Rust.Coverage (Traces)
open Rattle Rattle.Language Rattle.Sep.Statements
open Rust.References Rust.Transfers

/-- Lowering an addressable local reserves a pointer register, writes
    the initial value, then uses the slot through that register or aliases.
    All accesses must select the spilled type at offset zero. -/
abbrev SlotUses {D : Declarations} (F : Frame D) (c : Concrete) :=
  AliasChain F (fun off => off = 0)
    (fun ty off exclusive => ty = c ∧ off = 0 ∧ exclusive = true) (fun _ _ => True)

inductive Scoped {D : Declarations} (F : Frame D) : Body → Traces → Prop where
  | spill {i ty c src event tail xs}
    : local_type F i = some (.scalar .non_null)
      → Denotation.concrete (context_for F) ty = some c → HasLayout D c → Storable D c
      → Input F c (.operand src) event → SlotUses F c [(i,0)] tail xs
      → Scoped F
          (.with_storage i ty (.store (.deref (.copy i) ty) src ⨾ tail) ⨾ .skip)
          (before (some (i,⟨[],.write⟩))
            (before event (before (some (i,⟨[.behind],.write⟩)) xs)))

open Rust.Borrow.Flow Rust.Borrow.Places

/-- A spill can read an initialized parameter at entry. The other locals
    follow one source walk. A temporary absent from that walk must start
    with a whole-register write before its first read. -/
def StackPath (src : Source) (f : Language.Function) (xs : Traces) :=
  ∃ raw,
    Walk (src.accesses f) 0 raw
    ∧ ∀ i,
        f.parameters.length ≤ i
        → i < (local_types f).length
        → onLocal i raw = xs i ∨ (onLocal i raw = [] ∧ ∃ rest, xs i = ⟨[],.write⟩ :: rest)

end Rust.Storage
