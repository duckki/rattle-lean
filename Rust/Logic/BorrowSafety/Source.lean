-- Local: Source evidence, reference components and address contracts.
module

public import Rust.Logic.BorrowSafety.Regions
public import Rust.Logic.StaticDomain

@[expose] public section
namespace Rust.Borrow.Flow
open Rattle.Language (Function Local local_types)
open Rattle.Typing (Side Key)
open Places

/-- Which input locals may supply a reference that outlives the result.
    The caller supplies this lifetime relation with the source permissions. -/
abbrev OutlivesResult := Local → Prop

/-- A storage provider pins an address to a single cell unless the
    source explicitly declares a range. Every initialized use of a
    fixed binding must address that cell. Its
    permission is independent of the copyability of the address bits.
    An optional input path supplies the exact lifetime of the cell.
    Without it, loans cannot escape the frame. -/
abbrev AddressBindings := List (Slot × Bool × Option Slot)

/-- A recursive family covers all its suffixes. Each entry gives a
    payload prefix and the relative component paths exposed by one
    unfolding. The family slot itself is always field one of this
    prefix. Suffixes carry the family's universal lifetime obligation.
    These are declarations of the source layout, independent of the
    loan schedule and of any reachability or replay certificate. -/
abbrev Family.Unfoldings := Local → List (Path × List Path)

/-- A reborrow can observe a suffix only if the family and the
    requested member both lie in the borrowed subobject. The returned
    pairs name a child-relative suffix and its owner-relative family.
    A loan cannot transfer or reassign a family by this operation. -/
def Family.exposures (layout : Unfoldings) (a : Loan) : List (Path × Path) :=
  (layout a.owner).flatMap fun (pre,members) =>
    let root := pre ++ field 1
    if a.path.isPrefixOf root then
      members.filterMap fun p =>
        let full := pre ++ p
        if a.path.isPrefixOf full then some (full.drop a.path.length,root) else none
    else []

/-- The input graph records source order. Reference types, place permissions
    and the result's permitted input lifetimes come from the typed source.
    The graph is fixed independently of any proposed loan ends. -/
structure Source where
  accesses : Function → Graph Event
  -- Multiple static rows can correspond to the same runtime arm.
  arm : Nat → Nat := id
  permissions : Local → Path → Permissions
  reference : Local → Option Bool
  outlivesResult : OutlivesResult
  -- Only a normal return transfers the result to the caller.
  returnsAt : Nat → Bool := fun _ => true
  fields : Local → List (Path × Bool) := fun _ => []
  unfoldings : Family.Unfoldings := fun _ => []
  -- Typed projection of the interior-mutable storage of shared receivers.
  interior : Slot → Bool := fun _ => false
  -- Paths to enclosing sums, indexed by reference component.
  variants : Slot → List Path := fun _ => []
  regions : Regions := {}
  routes : Nat → Option (List (Nat × Route)) := fun _ => some []
  /-- A by-value pointer can own a subobject. The entry contract
      supplies the storage. This path introduces no reference origin. -/
  ownedPath : Local → Option Path := fun _ => none
  /-- Product fields that own storage by value, paired with the
      relative path of the payload. These are not loan origins. -/
  ownedFields : Local → List (Path × Path) := fun _ => []
  /-- A payload can have several register names. Each group lists
      potentially overlapping bindings of external storage. -/
  storageGroups : List (List Slot) := []
  addressBindings : AddressBindings := []
  /-- A provider can keep a whole region live for this frame. Each
      loan through the cursor must select a valid element with the
      declared permission. All elements overlap for conflict checking.
      The region grants neither an input lifetime nor a result loan. -/
  addressRanges : List Local := []
  /-- These external bindings must remain valid and compatible with
      every allowed use of the result, including its nested fields. -/
  resultAddresses : List Slot := []
  /-- Instantiation requirements are independent of runtime loan permissions. -/
  staticDomain : StaticDomain := {}

-- A whole-value transfer can skip an absent payload. A downcast
-- directly to that payload must still find a live reference there.
def Source.conditional (src : Source) (base s : Slot) : Bool :=
  (src.variants s).any fun p => base.2.isPrefixOf p && p.length < s.2.length

def Source.kind (src : Source) (slot : Slot) :=
  if slot.2.isEmpty then src.reference slot.1 else (src.fields slot.1).lookup slot.2

def Source.contains (src : Source) (i : Local) (p : Path) : Bool :=
  (p.isEmpty && (src.reference i).isSome) || (src.fields i).any fun f => p.isPrefixOf f.1

def Source.components (src : Source) (s : Slot) : List (Slot × Bool) :=
  let root := (src.reference s.1).toList.map fun m => ((s.1,[]),m)
  let fields := (src.fields s.1).map fun (p,m) => ((s.1,p),m)
  (root ++ fields).filter fun item => decide (Under s item.1)

/-- An address contract can only supply an otherwise untracked register.
    A reference or an aggregate with reference components must always
    use the ordinary origin transfer and invalidation rules. -/
def Source.address (src : Source) (s : Slot) : Option (Bool × Option Slot) :=
  if src.kind s |>.isSome then none
  else if src.addressBindings.isEmpty || src.contains s.1 [] then none
  else if s.2.isEmpty || s.2.head? == some .behind then
    -- An ambiguous declaration never selects the first lifetime.
    match src.addressBindings.filter (·.1 == s) with
    | [(_,binding)] =>
      if src.addressRanges.contains s.1 then
        if s.2.isEmpty && binding.2.isNone && !src.resultAddresses.contains s then some binding
        else none
      else some binding
    | _ => none
  else none

def Source.accessKind (src : Source) (s : Slot) :=
  src.kind s <|> (src.address s).map Prod.fst

def Source.addressOrigin (src : Source) (arity : Nat) (s : Slot) : Option (Option Slot) := do
  let (_,bound) ← src.address s
  guard (s.1 != arity && bound.all (·.1 < arity) &&
    (!src.addressRanges.contains s.1 || arity < s.1))
  return bound

/-- An independently supplied address can have a longer guarantee.
    An input path always retains its own lifetime. A missing address
    or ordinary reference can never use this declaration. -/
def Source.bindingRoot (src : Source) (slot : Slot) : Option Slot → Option Root
  | some i => some (.input i)
  | none => if src.resultAddresses.contains slot then some (.provider slot) else none

def Source.coversAddress (src : Source) (arity : Nat) (key : Slot) :=
  key ∈ src.resultAddresses ∧ src.addressOrigin arity key = some none

-- An unread component is a strict subobject. The reference used to
-- reach the operand and the operand itself always have to be live.
def Source.observed (src : Source) (base : Slot) : List Slot → List (Slot × Bool)
  | [] => src.components base
  | x :: xs => (src.components base).filter fun item =>
      item.1 == base || !(x :: xs).contains item.1

end Rust.Borrow.Flow
