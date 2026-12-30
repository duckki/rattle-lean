-- Local: Interpret structured Rust argument types as products of Rattle reference holders.
module

public import Rust.Logic.Typing.Storage.Linear

@[expose] public section
namespace Rust.Storage

open Rattle Rattle.Language Rattle.Assertions Rattle.Triples.State Rattle.Checker
open Rattle.Typing Rattle.Sep.Statements Rust.References Rust.Borrow.Flow Rust.Transfers

/-- A negative fact about one component of a guarded input. This
    neither supplies a missing field nor proves its enclosing tag. -/
abbrev FieldExclusions := List ((Local × Linear.Trail) × List Value)

/-- Each entry identifies a pointer component inside a guarded field
    and the target contract it carries on entry. -/
abbrev FieldCaptures := List ((Local × Linear.Trail) × Local × Nat)

def inputOrigins (excluded : FieldExclusions) (captures : FieldCaptures := []) : Linear.HomeOrigins :=
  .ofEntries fun key =>
    let fields := excluded.filterMap fun ((a,path),vs) =>
      if a == key then some (path,Linear.Link.excludes vs) else none
    let captured := captures.filterMap fun ((a,path),i,d) =>
      if a == key then some (path,Linear.Link.captured i d) else none
    let all := captured ++ fields
    if all.isEmpty then .plain .value else .saved all

/-- A parameter can supply multiple roots. Each root names a reference
    component of a parameter, independently of its index in the bundle. -/
structure Parameters where
  args : RegisterTypes
  taken : List Local
  component : Local → Rust.Borrow.Flow.Slot
  sources : Sources
  excluded : FieldExclusions := []
  captures : FieldCaptures := []

variable {C : Type} {D : Declarations} {S : Setting (space C)}

/-- Direct ownership is declared at the parameter. A nested owner
    needs its full field path and a distinct allocation. -/
def ownerSlots (src : Source) (i : Local) : List (Borrow.Places.Path × Borrow.Places.Path) :=
  (src.ownedPath i).toList.map ([],·) ++ (src.ownedFields i).filter fun f => !f.1.isEmpty

/-- A parameter component can be a borrowed pointer, or a by-value
    owner identified by the source. Ownership of the latter is an
    entry obligation, independent of any reference lifetime. -/
abbrev HolderKind (src : Source) (slot : Borrow.Flow.Slot) (cap : Bool)
    (owned : Option (Local × Borrow.Places.Path × Borrow.Places.Path)) :=
  (src.accessKind slot = some cap ∧ owned = none) ∨
  (src.kind slot = none ∧ cap = true ∧ ∃ f ∈ ownerSlots src slot.1,
    f.1 = slot.2 ∧ .behind ∉ f.1 ∧ f.2 ≠ [] ∧ .behind ∉ f.2 ∧
      owned = some (slot.1,f))

/-- Match the borrowed components to the source signature and check
    that spilling an argument preserves the facts used at dispatch. -/
structure Parameters.Matches (p : Parameters) (F : Frame D) (src : Source)
    (f : Language.Function)
    : Prop where
  distinct : p.taken.Nodup
  bound : ∀ i ∈ p.taken, i < f.parameters.length
  roots : p.args.roots.Nodup
  unique : (p.args.roots.map p.component).Nodup
  keys : (p.args.variants.flatMap VariantCell.keys).Nodup
  guards : ∀ g ∈ p.args.variants, (∀ i ∈ g.keys, F.locals.length ≤ i) ∧ g.holder ∈ p.args.roots ∧
    p.args.cap g.holder = true ∧ g.values ≠ [] ∧ g.payloads ≠ [] ∧ ∀ x ∈ g.payloads, ∀ k ∈ x.requires, k ∈ g.values
  kind
    : ∀ r ∈ p.args.roots,
        (p.component r).1 ∈ p.taken ∧
        HolderKind src (p.component r) (p.args.cap r) (p.args.owners.lookup r)
  complete
    : ∀ i,
        i < f.parameters.length
        → ∀ path cap,
            src.kind (i,path) = some cap → (i,path) ∈ p.args.roots.map p.component
  spill : ∀ i ∈ p.taken, ∀ c, local_type F i = some c → Stores D c (p.sources i)
  plain : ∀ i, i ∉ p.taken → p.sources i = .value

/-- Rattle represents array values with a single constructor.
    Source paths distinguish an element from a field of a product
    by a leading left step. Recover the encoding at every depth. -/
def componentStep (c : Concrete) (k j : Nat) : Borrow.Places.Path :=
  Linear.projectionStep (Linear.isArrayValue c) k j

def componentName (D : Declarations) : Concrete → Linear.Trail → Option Borrow.Places.Path
  | _,[] => some []
  | c,(k,j) :: rest => do
    let part ← match c with
      | .array_of child count => if k == 0 && j < count then some child else none
      | _ => do
        let fields ← (← variants_of D c)[k]?
        fields[j]?
    return componentStep c k j ++ (← componentName D part rest)

def bindingSlot (F : Frame D) (key : Local × Linear.Trail) : Option Borrow.Flow.Slot := do
  let path ← componentName D (← local_type F key.1) key.2
  return (key.1,path)

/-- A view is needed only when its argument exposes the component.
    A different enum variant has no such pointer to protect. -/
def Parameters.present (p : Parameters) (F : Frame D) (values : Local → Value) (r : Local) : Prop :=
  ∃ i ∈ p.taken, ∃ trail, bindingSlot F (i,trail) = some (p.component r) ∧
    Linear.follow (some (values i)) trail ≠ none

/-- Facts and permissions of one concrete opening of the holders.
    A region is promised only for the values actually supplied by
    this opening, including their runtime lengths. -/
structure Parameters.Supplies (p : Parameters) (F : Frame D) (values : Local → Value)
    (base : Local → Pointer) (P : Local → Value → Pred C) (carry : Pred C) : Prop where
  own : ∀ i ∈ p.args.roots, Footprint D (P i) (p.args.cap i) (p.args.fields i)
  nested : NestedCells D p.args base (bundle P base p.args.roots ∗ carry)
  views : ∀ i ∈ p.args.roots, p.present F values i → ∀ cell ∈ p.args.views i,
    ∃ rest, bundle P base p.args.roots =
      ReferentAs C D cell.ty (cell.accept D) (p.args.cap i)
        (.ptr (Rattle.Denotation.offset_by (base i) cell.offset)) ∗ rest
  indexed : ∀ i ∈ p.taken, ∀ r, (i,r) ∈ p.args.regions →
    PublishedRegion D (bundle P base p.args.roots ∗ carry) r (some (values i))

/-- An absent alternative carries no pointer. Whenever a projection
    exists, its referent belongs to the same pool that backs later
    reads. This does not reserve the guarded field a second time. -/
def Parameters.inputFact (p : Parameters) (D : Declarations) (base : Local → Pointer)
    (pool : Pred C) : Linear.LinkMeaning
  | .captured a d _, v => v ≠ none → CapturedCell D p.args base pool a d v
  | ref, v => Linear.Link.describes v ref

/-- Entry observations belong to the guarded storage. The published
    pool stays independent of these facts. Returning the fields does
    not require restoring the previous contents of writable slots. -/
def Parameters.inputFields (C : Type) (D : Declarations) (base : Local → Pointer)
    (pool : Pred C) (p : Parameters) : Pred C :=
  variantSlots C D base ((inputOrigins p.excluded p.captures).realize (p.inputFact D base pool))
    (fun _ => false) p.args.variants

/-- Split off storage with changing tags before publishing fixed views.
    The ordinary holder bundle describes the fields on return. -/
structure Parameters.Opened (p : Parameters) (F : Frame D) (values : Local → Value)
    (base : Local → Pointer) (P R : Local → Value → Pred C) (carry : Pred C) : Prop where
  origins : ∀ i ∈ p.taken, (p.sources i).Holds base (values i)
  own : ∀ i ∈ p.args.roots, Footprint D (P i) (p.args.cap i) (p.args.fields i)
  bounds : ∀ g ∈ p.args.variants, ∀ x ∈ g.payloads, (x.view false).extent D (base g.holder)
  supplies : p.Supplies F values base R carry
  split : bundle P base p.args.roots =
      variantFields C D base (fun _ => false) p.args.variants ∗ bundle R base p.args.roots

/-- Open the same holders for every call. The values and ownership they
    supply select a case, such as the length and index of an input slice.
    Each case accounts for the entire bundle.
    The split has no access to the body or to its execution. -/
structure ParameterOwnership {I : Type} (Z : Scene D S) (s : Checker.State)
    (around : Around) (f : Language.Function) (taken : List Local)
    (params : I → Parameters) (Q : Local → Value → Pred C)
    (P : I → (Local → Value) → Local → Value → Pred C)
    : Prop where
  frame : FrameMatches Z s around f
  fixed : ∀ a, (params a).taken = taken
  holder : ∀ i ∈ taken, ReferenceTo Z s i (Q i)
  split
    : ∀ values,
        Entails (supplied Q values taken)
          (someA
            fun a =>
              someA
                fun base =>
                  someA fun R =>
                    given ((params a).Opened Z.typing.frame values base (P a values) R Z.typing.carried)
                      ((params a).inputFields C D base (bundle R base (params a).args.roots ∗ Z.typing.carried) ∗ bundle R base (params a).args.roots))

structure ParameterFamily {I : Type} (Z : Scene D S) (s : Checker.State) (around : Around)
    (f : Language.Function) (taken : List Local) (params : I → Parameters)
    (Q : Local → Value → Pred C) (P : I → (Local → Value) → Local → Value → Pred C)
    : Prop
    extends ParameterOwnership Z s around f taken params Q P where
  result
    : ∀ a values base w,
        HasType D Z.typing.frame.result w
        → Entails (bundle (P a values) base (params a).args.roots ∗ Z.typing.carried)
            ((activation S Z.typing).post w)

/-- An input type with a single fixed interpretation. -/
abbrev ParameterInput (Z : Scene D S) (s : Checker.State) (around : Around)
    (f : Language.Function) (p : Parameters) (Q : Local → Value → Pred C) (P : (Local → Value) → Local → Value → Pred C) :=
  ParameterFamily Z s around f p.taken (fun _ : Unit => p) Q (fun _ => P)

end Rust.Storage
