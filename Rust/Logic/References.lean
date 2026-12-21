-- Local: Rust specification over Rattle MIR.
module

public import Rust.Logic.Transfers
public import Rattle.Logic.Ownership.Setting

@[expose] public section
namespace Rust.References

open Rattle Rattle.Language Rattle.Assertions Rattle.Triples.State Rattle.Ownership
open Rattle.Typing Rattle.Checker Rattle.Sep.Statements Rust.Transfers

/-- The bytes decode at the declared type. Rattle pads the result of
    a load with uninitialized bytes outside the requested range. -/
def Decodes (D : Declarations) (c : Concrete) (xs : Bytes) :=
  let layout := layout_for D c
  ∃ value,
    layout.decode (overwrite (range 0 layout.size) xs (fun _ => .uninit)) = some value
    ∧ HasType D c value

/-- Any read share suffices for a load. A store needs the whole share. -/
def Referent (C : Type) (D : Declarations) (c : Concrete) (exclusive : Bool) (v : Value)
    : Pred C :=
  let layout := layout_for D c
  someA
    fun p : Pointer =>
      someA
        fun q =>
          someA
            fun xs : Bytes =>
              given
                (v = .ptr p ∧ p.address % layout.align = 0 ∧ Decodes D c xs)
                (bytes_at C (if exclusive then .whole else q) p layout.size xs)

abbrev Readable (C : Type) (D : Declarations) (c : Concrete) := Referent C D c false
abbrev Writable (C : Type) (D : Declarations) (c : Concrete) := Referent C D c true

/-- A fresh slot is writable before the old bytes decode. -/
def StorageFor (C : Type) (D : Declarations) (c : Concrete) (p : Pointer) :=
  let layout := layout_for D c
  given (p.address % layout.align = 0) (someA (bytes_at C .whole p layout.size))

/-- The store encoder succeeds for every possible choice of NaN bits
    and leaves a representation suitable for subsequent typed loads. -/
def Storable (D : Declarations) (c : Concrete) :=
  ∀ v,
    HasType D c v
    → ∀ nans, ∃ xs, (layout_for D c).encode nans v = some xs ∧ Decodes D c xs

variable {C : Type} {D : Declarations} {S : Setting (space C)}

/-- What the source binding's type promises. A bare non-null machine
    pointer does not establish this. The holder must be available to the
    current token and have no outstanding moves or loans at entry. -/
structure ReferenceTo (Z : Scene D S) (s : Checker.State) (i : Local) (P : Value → Pred C)
    : Prop where
  addressable
    : let b := binding_of s.variables i
      has_places Z.tables b.is_in_memory b.kind.type = true
  free : ∀ branch ∈ (binding_of s.variables i).cases, IsFree branch.loans
  lifetime
    : ∀ atoms,
        let it := (binding_of s.variables i).kind
        (with_atoms (s.alive.map fun k => (k, atom_for Z atoms k)) Z.token).lifetime
        ⊑ lifetime_in Z it (lifetimes_of Z atoms it.regions)
  valid
    : let b := binding_of s.variables i
      let T := Z.types b.kind.type
      if b.is_in_memory then
        ∀ κ m p, Entails (T.place κ m p) (P (.ptr p))
      else
        ∀ κ m v, Entails (T.own κ m v) (P v)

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
      → TypedBody Z.typing.frame b xs
      → (∀ r result,
          HasType D Z.typing.frame.result result
          → Entails (sep (Readable C D c r) Z.typing.carried)
              ((activation S Z.typing).post result))
      → Load Z s (.assign j (.load (.deref (.copy i) ty)) ⨾ b)
          (before (some (i, ⟨[.behind], .copy⟩)) (before (some (j, ⟨[], .write⟩)) xs))

open Rust.Borrow (Access)
open Rust.Borrow.Places (release)

/-- Registers and byte offsets from the original address. Overwriting a register
    removes every earlier occurrence, including after a self-reborrow. -/
def forget (aliases : List (Local × Nat)) (j : Local) := aliases.filter (·.1 != j)

open Rust.Borrow.Places (Path field)

/-- The path, type and byte offset of a projected place are determined
    by the declarations and the field numbers in the MIR. -/
inductive Projection (F : Frame D) (i : Local)
    : Place → Path → Concrete → Nat → Prop where
  | base {ty c}
    : Denotation.concrete (context_for F) ty = some c
      → Projection F i (.deref (.copy i) ty) [.behind] c 0
  | fieldOf {place path parent start n shape fields part types c}
    : Projection F i place path parent start → HasLayout D parent
      → shape_of D parent = some shape → shape.variants = [fields]
      → fields[n]? = some part → variants_of D parent = some [types] → types[n]? = some c
      → Projection F i (.field_of place 0 n) (path ++ field n) c (start + part.offset)

/-- The selected field and its siblings form a separating conjunction.
    Replacing the field's bytes while preserving its type restores the
    original resource, including the untouched siblings. -/
def Part (D : Declarations) (P : Value → Pred C) (c : Concrete) (off : Nat)
    (exclusive : Bool) :=
  ∀ p,
    ∃ rest : Pred C,
      P (.ptr p) = sep (Referent C D c exclusive (.ptr (Denotation.offset_by p off))) rest

/-- An address written into a non-null register must be representable.
    A field's type alone does not imply that its address fits. -/
def FitsOffset (D : Declarations) (P : Value → Pred C) (off : Nat) :=
  ∀ p,
    HasType D (.scalar .non_null) (.ptr p)
    → Entails (P (.ptr p))
        (given (HasType D (.scalar .non_null) (.ptr (Denotation.offset_by p off))) emp)

/-- Straight-line code using one referent. The list tracks pointer offsets
    for the proof. Loan permissions are checked separately by BorrowSafe.
    Taking an address creates no extra machine operation. -/
inductive Chain (F : Frame D) (P : Value → Pred C) (done : Value → Value → Prop)
    : List (Local × Nat) → Body → Traces → Prop where
  | finish {refs b xs}
    : TypedBody F b xs
      → (∀ r result, HasType D F.result result → done r result)
      → Chain F P done refs b xs
  | returnRef {refs i off a}
    : (i,off) ∈ refs → ReadMode a → local_type F i = some F.result
      → (∀ p,
          HasType D (.scalar .non_null) (.ptr p)
          → done (.ptr p) (.ptr (Denotation.offset_by p off)))
      → Chain F P done refs (.return (.copy i) ⨾ .skip)
          (before (some (i, ⟨[], a⟩)) (fun _ => []))
  | assign {refs j d rv event b xs}
    : local_type F j = some d → Input F d rv event → Chain F P done (forget refs j) b xs
      → Chain F P done refs (.assign j rv ⨾ b)
          (before event (before (some (j, ⟨[], .write⟩)) xs))
  | project {refs i start j place path c off k a b xs}
    : (i,start) ∈ refs → (a = Access.share k ∨ a = .lend k)
      → Projection F i place path c off → FitsOffset D P (start + off)
      → local_type F j = some (.scalar .non_null)
      → Chain F P done ((j,start + off) :: forget refs j) b xs
      → Chain F P done refs (.assign j (.address_of place) ⨾ b)
          (before (some (i, ⟨path, a⟩)) (before (some (j, ⟨[], .write⟩)) xs))
  | read {refs i start j place path c off exclusive b xs}
    : (i,start) ∈ refs → Projection F i place path c off
      → Part D P c (start + off) exclusive → HasLayout D c → local_type F j = some c
      → Chain F P done (forget refs j) b xs
      → Chain F P done refs (.assign j (.load place) ⨾ b)
          (before (some (i, ⟨path, .copy⟩)) (before (some (j, ⟨[], .write⟩)) xs))
  | store {refs i start place path c off src event b xs}
    : (i,start) ∈ refs → Projection F i place path c off → Part D P c (start + off) true
      → HasLayout D c → Storable D c → Input F c (.operand src) event
      → Chain F P done refs b xs
      → Chain F P done refs (.store place src ⨾ b)
          (before event (before (some (i, ⟨path, .write⟩)) xs))
  | endLoan {refs i k b xs}
    : Chain F P done refs b xs → Chain F P done refs b (before (some (i, release k)) xs)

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
