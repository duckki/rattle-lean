-- Local: Interpret register inputs, call arguments, loans and returned reference origins.
module

public import Rust.Logic.Typing.References.Types
public import Rust.Logic.BorrowSafety.Indices

@[expose] public section
namespace Rust.Storage.Linear
open Rattle.Language

/-- A sequence of variant and field indices in a Rattle value. -/
abbrev Trail := List (Nat × Nat)

def follow : Option Value → Trail → Option Value
  | v,[] => v
  | some (.aggregate _ tag fields),(k,j) :: path =>
      if tag = k then follow (from_values fields)[j]? path else none
  | _,_ => none

/-- A comparison can bound a distance even if neither operand is
    constant. Exact distances also permit cancellation. -/
inductive Distance where
  | exact (n : Nat)
  | atLeast (n : Nat)
deriving DecidableEq

def Distance.contains : Distance → Nat → Prop
  | .exact n,d => d = n
  | .atLeast n,d => n ≤ d

def Distance.minimum : Distance → Nat
  | .exact n | .atLeast n => n

/-- Each register retains its finite result set until its next write.
    Unknown results impose no restriction. -/
abbrev Results := Option (List Value)

def admits (options : Results) (v : Value) : Prop :=
  match options with
  | none => True
  | some vs => v ∈ vs

end Rust.Storage.Linear

namespace Rust.References

open Rattle Rattle.Language Rattle.Assertions Rattle.Triples.State Rattle.Ownership
open Rattle.Typing Rattle.Checker Rattle.Sep.Statements Rust.Transfers
open Rattle.Denotation (offset_by)

variable {C : Type} {D : Declarations} {S : Setting (space C)}

def outcome (status : Concrete) : Option Value → Value
  | none => .aggregate status 0 (to_values [])
  | some v => .aggregate status 1 (to_values [v])

/-- All element accesses through a region use the same convention.
    A grouped path makes no claim that positions are disjoint. -/
inductive ElementIndexing where
  | grouped
  | fromStart (count : Option Nat := none)
  | fromEnd (count : Option Nat := none)
  | ends (front back : Nat)
deriving DecidableEq

/-- With a finite set of distinguished positions, everything beyond
    those positions shares one path for the remaining interval. -/
def ElementIndexing.slot (count : Option Nat) (j : Nat) : Borrow.Places.Path :=
  if count.any (· ≤ j) then [.behind,.right] else [.behind,.left] ++ Borrow.Places.field j

def ElementIndexing.path (order : ElementIndexing) (length index : Nat) : Borrow.Places.Path :=
  match order with
    | .grouped => [.behind,.left]
    | .fromStart count => slot count index
    | .fromEnd count => slot count (length - index - 1)
    | .ends front back => slot none (Borrow.Slice.slot front back length index)

def ElementIndexing.direction : ElementIndexing → Option Bool
  | .grouped | .ends .. => none
  | .fromStart _ => some false
  | .fromEnd _ => some true

def ElementIndexing.covers (order : ElementIndexing) (lo hi : Nat) : Bool :=
  match order with
  | .fromStart (some count) => decide (count ≤ lo)
  | .fromEnd (some count) => decide (count ≤ hi)
  | _ => false

/-- An index measured from the start, or a positive distance from the
    end. The position is relative to one particular region header. -/
inductive ElementPosition where
  | front (index : Nat)
  | back (distance : Nat)
  deriving DecidableEq

def ElementPosition.matchesIndex (length index : Nat) : ElementPosition → Bool
  | .front j => index == j
  | .back d => index + d == length

abbrev ElementTags := List (ElementPosition × Storage.Linear.Trail × Nat)

/-- The components of one Rattle value that describe a contiguous
    initialized region. The length is measured in elements. -/
structure RegionView where
  data : Storage.Linear.Trail
  length : Storage.Linear.Trail
  element : Concrete
  /-- `none` offers read-only prefixes. `some exclusive` offers a
      read share or a full share at each in-bounds address. -/
  elementAccess : Option Bool := none
  indexing : ElementIndexing := .grouped
  /-- A shared element may itself publish a reference. The key identifies
      the referent type in the caller's table of protected loads. -/
  referent : Option (Nat × Concrete) := none
  /-- A read-only case may prescribe variants at particular positions.
      Positions outside the region impose no condition. -/
  tags : ElementTags := []
  deriving DecidableEq

/-- A read-only header at a byte offset from a returned pointer.
    Both components of the region refer to the same decoded value.
    The bound is an explicit promise on every permitted read. -/
structure RegionCell where
  path : Storage.Linear.Trail
  offset : Nat
  ty : Concrete
  view : RegionView
  bound : Storage.Linear.Distance
  deriving DecidableEq

/-- An observation constrains the value alone. A set of possible
    callees grants no call permission, and a nonzero address supplies
    no storage or lifetime evidence. -/
inductive ValueFact where
  | exactValue (v : Value)
  | atMost (kind : IntTy) (limit : Nat)
  | functions (entries : List Nat)
  | nonzero
  deriving DecidableEq

def ValueFact.accept (v : Value) : ValueFact → Prop
  | .exactValue w => v = w
  | .atMost k limit => ∃ n, n ≤ limit ∧ v = .int k (.pos n)
  | .functions ids => ∃ i ∈ ids, Denotation.as_callee v = some ⟨i,[]⟩
  | .nonzero => ∃ p, v = .ptr p ∧ p.address ≠ 0

/-- A holder or call result can expose individual cells with a finite integer
    domain or a known variant. Reading requires a share of the whole
    selected cell. A writer must restore the domain, the tags and
    every observation on the cell or one of its components. -/
structure CellView where
  offset : Nat
  ty : Concrete
  domain : Option (IntTy × List Nat)
  /-- Each tag describes one exact projection of this decoded cell. -/
  tags : List (Storage.Linear.Trail × Nat) := []
  fields : List (Storage.Linear.Trail × ValueFact) := []
  deriving DecidableEq

def CellView.fact (cell : CellView) : Option ValueFact := cell.fields.lookup []

def CellView.variant (cell : CellView) := cell.tags.lookup []

def CellView.options (cell : CellView) : Storage.Linear.Results :=
  cell.domain.map fun (k,xs) => xs.map fun x => .int k (.pos x)

def CellView.accept (cell : CellView) (D : Declarations) (v : Value) :=
  HasType D cell.ty v ∧ Storage.Linear.admits cell.options v ∧
    (∀ t ∈ cell.tags, ∃ c fs, Storage.Linear.follow (some v) t.1 = some (.aggregate c t.2 fs)) ∧
    ∀ f ∈ cell.fields, ∃ w, Storage.Linear.follow (some v) f.1 = some w ∧ f.2.accept w

def RegionView.cell (r : RegionView) (atIndex : ElementPosition → Bool) : CellView :=
  ⟨0,r.element,none,r.tags.filterMap fun (pos,t) => if atIndex pos then some t else none,[]⟩

/-- A read-only cell may contain pointers to other cells. Each edge
    names the exact value projection, including its variant selectors.
    A node can offer several alternatives with different active tags. -/
structure ReadCell where
  ty : Concrete
  tags : List (Storage.Linear.Trail × Nat) := []
  edges : List (Storage.Linear.Trail × Nat) := []
  deriving DecidableEq

def ReadCell.view (c : ReadCell) : CellView := ⟨0,c.ty,none,c.tags,[]⟩

/-- Keys describe required views, not allocation identities. In
    particular a recursive edge can land at a different address. -/
abbrev ReadGraph := List (Nat × List ReadCell)

/-- A returned object can expose mutable pointer-sized fields without
    making the surrounding bytes readable. Each field has its own
    offset, target type, and target permission. -/
abbrev PointerFields := List (Nat × Concrete × Bool)

/-- Observations on argument components. Tags are compared at the
    width of the Rattle discriminant instruction. -/
abbrev ArgumentTags := List (Nat × Storage.Linear.Trail × Nat)

def MatchesTags (tests : ArgumentTags) (vs : List Value) : Prop :=
  ∀ test ∈ tests, ∃ c k fs,
    Storage.Linear.follow vs[test.1]? test.2.1 = some (.aggregate c k fs) ∧
    to_bits .u32 (.pos k) = test.2.2

/-- The extra information in the result contract, beyond its Rattle type. -/
inductive ResultRule where
  | value
  /-- The provider preserves an initialized cell across calls. A full
      share permits updates that restore the cell type. -/
  | readable (cell : Concrete) (exclusive : Bool := false)
  /-- A provider can publish a more precise invariant when the
      argument satisfies the indicated tests. Calls at other values
      are still allowed and acquire no such guarantee. -/
  | guarded (tests : ArgumentTags) (cell : CellView) (exclusive : Bool)
  /-- A provider can return a whole header, or its data pointer with
      an explicit element count. In either case it protects the same
      elements on every normal return. -/
  | indexed (region : RegionView) (fixedCount : Option Nat := none)
  /-- Each listed component has a protected cell when its enclosing
      variants are active. The Boolean requests a full share for that
      field only. No share is promised on another outcome. -/
  | views (fields : List (Storage.Linear.Trail × Concrete × Bool))
  /-- The callee transfers writable storage. The path identifies this
      storage under the source binding that owns the returned pointer.
      The transfer is conditional on the selected result component
      being present, e.g. a payload on the successful arm. A raw result
      may require a nonzero base and a valid allocation extent. -/
  | storage (cell : Concrete) (path : Borrow.Places.Path)
      (atResult : Storage.Linear.Trail := [])
      (nonzero : Bool := false) (bounded : Bool := false)
  /-- A pure value observation constrains just this component when
      present. In particular it need not force a successful return. -/
  | observed (fact : ValueFact) (trail : Storage.Linear.Trail := [])
  | related (relation : List Value → Value → Prop)
  /-- Every normal return witnesses a particular variant of an argument.
      This constrains the result of the call, never its admissible inputs. -/
  | requiresTag (argument tag : Nat)
  | alias (index : Nat)
  | component (argument field : Nat)
  | reporting (payload : Concrete) (success : ResultRule)
  | report (payload : Concrete)
  | reportAlias (payload : Concrete) (index : Nat)
  | indirect (cell : RegionCell)
  /-- A result component supplies an invariant closed under all
      pointer projections in the specified read graph. -/
  | graph (cells : ReadGraph) (root : Nat) (trail : Storage.Linear.Trail := [])
  /-- The provider grants a full share of each listed pointer slot.
      The base supplies the extent for computing field addresses. A
      replacement must independently meet the target contract. -/
  | slots (parent : Concrete) (fields : PointerFields) (trail : Storage.Linear.Trail := [])
  /-- An immutable pointer slot. The provider separately grants a
      read share or a full share for the target of the stored pointer.
      An optional enclosing cell requires its own read share starting
      at the same address, independently of the target permission.
      The slot must be protected whenever the selected result exists,
      including when it is one component of a reporting call. -/
  | pointer (target : Concrete) (exclusive : Bool := false) (parent : Option Concrete := none)
      (trail : Storage.Linear.Trail := [])
  /-- On reaching this result component, the provider supplies one
      of the declared cell invariants. The choice is local to this
      pointer. A full share must restore the selected invariant after
      each update. Interior addresses also need an explicit extent. -/
  | alternatives (cells : List CellView) (exclusive : Bool)
      (trail : Storage.Linear.Trail) (extent : Bool)

/-- A fixed invariant needs no case split or interior addresses. -/
@[match_pattern] def ResultRule.refined (cell : CellView) (exclusive : Bool)
    (trail : Storage.Linear.Trail := []) : ResultRule :=
  .alternatives [cell] exclusive trail false

/-- A whole cell can be exposed by itself or alongside a protected
    pointer slot. Only the standalone cell can be writable. -/
def ResultRule.readableCell : ResultRule → Option (Concrete × Bool)
  | .readable c cap => some (c,cap)
  | .pointer _ _ (some c) [] => some (c,false)
  | _ => none

def ResultRule.known (v : Value) : ResultRule := .observed (.exactValue v)

/-- The address of a subobject within the represented allocation,
    including a zero-sized final field, must be a valid non-null pointer. -/
def Extent (D : Declarations) (cell : Concrete) (p : Pointer) :=
  ∀ off, off ≤ (layout_for D cell).size →
    HasType D (.scalar .non_null) (.ptr (offset_by p off))
/-- The right to write, a nonzero base address and the validity
    of displaced pointers are separate guarantees of a provider. -/
def StorageAddresses (D : Declarations) (cell : Concrete) (p : Pointer) (nonzero bounded : Bool) :=
  (nonzero → p.address ≠ 0) ∧ (bounded → Extent D cell p)

def ResultRule.Holds (D : Declarations) (result : Concrete) (vs : List Value) (w : Value)
    : ResultRule → Prop
  | .value | .indexed .. => True
  | .readable .. => ∃ p, w = .ptr p
  | .guarded tests .. => MatchesTags tests vs → ∃ p, w = .ptr p
  | .graph _ _ trail | .slots _ _ trail | .pointer _ _ _ trail =>
    ∀ v, Storage.Linear.follow (some w) trail = some v → ∃ p, v = .ptr p
  | .alternatives _ _ trail _ => ∀ v, Storage.Linear.follow (some w) trail = some v → ∃ p, v = .ptr p
  | .indirect cell => ∀ v, Storage.Linear.follow (some w) cell.path = some v → ∃ p, v = .ptr p
  | .storage cell _ trail nonzero bounded => ∀ v, Storage.Linear.follow (some w) trail = some v →
      ∃ p, v = .ptr p ∧ StorageAddresses D cell p nonzero bounded
  | .views fields => ∀ path c cap, (path,c,cap) ∈ fields → ∀ v,
      Storage.Linear.follow (some w) path = some v → ∃ p, v = .ptr p
  | .observed fact trail =>
    ∀ v, Storage.Linear.follow (some w) trail = some v → fact.accept v
  | .related relation => relation vs w
  | .requiresTag i k => ∃ c fields, vs[i]? = some (.aggregate c k fields)
  | .alias n => vs[n]? = some w
  | .component n i =>
      ∃ c fields,
        vs[n]? = some (.aggregate c 0 fields) ∧ (from_values fields)[i]? = some w
  | .reporting payload success =>
      ∃ r,
        w = outcome result r
        ∧ ∀ a, r = some a → HasType D payload a ∧ ResultRule.Holds D payload vs a success
  | .report payload =>
      ∃ r, w = outcome result r ∧ ∀ a, r = some a → HasType D payload a
  | .reportAlias payload n =>
      ∃ r, w = outcome result r ∧ ∀ a, r = some a → HasType D payload a ∧ vs[n]? = some a

/-- The callee has no normal result under this contract. -/
def ResultRule.never : ResultRule := .related fun _ _ => False

/-- Each pair identifies an argument position in the callee and the
    caller parameter whose reference supplies that argument. -/
structure CellCall where
  callee : Callee
  params : List Concrete
  result : Concrete
  loans : List (Nat × Local)

/-- A sum stored in a distinct, exclusively owned part of the holder. -/
structure VariantPayload where
  offset : Nat
  ty : Concrete
  tag : Nat
  key : Local
  requires : List Nat
  deriving DecidableEq

def VariantPayload.view (p : VariantPayload) (active : Bool) : CellView :=
  ⟨p.offset,p.ty,none,(if active then [([],p.tag)] else []),[]⟩

/-- The selector is owned once. Each payload has an independent
    initialization key and the selector values that guarantee its tag. -/
structure VariantCell where
  holder : Local
  selector : Nat
  kind : IntTy
  values : List Nat
  payloads : List VariantPayload
  deriving DecidableEq

abbrev VariantKeys := List (Local × List Nat)

def VariantCell.guards (g : VariantCell) : VariantKeys :=
  g.payloads.map fun x => (x.key,x.requires)

def VariantCell.keys (g : VariantCell) := g.payloads.map VariantPayload.key

/-- A selector read provides exactly the promised initialized fields
    in addition to the fields previously known to be initialized. -/
def withGuards (guards : VariantKeys) (u : Local → Bool) (k : Nat) (i : Local) : Bool :=
  u i || guards.any fun (key,states) => key == i && states.contains k

def guardedValues (guards : VariantKeys) (values : List Nat) (u : Local → Bool) :=
  values.filter fun k => guards.all fun (key,states) => !states.contains k || u key

def VariantCell.control (g : VariantCell) (allowed : List Nat) : CellView :=
  ⟨g.selector,.scalar (.int g.kind),some (g.kind,allowed),[],[]⟩

def VariantCell.writable (g : VariantCell) (u : Local → Bool) :=
  g.control (guardedValues g.guards g.values u)

/-- Information supplied on each load of an immutable header. The
    publication names the regions of this value in the same holder pool.
    Its length case is fixed for this opening of the input holders. -/
structure HeaderView where
  publication : Local
  length : Storage.Linear.Trail
  bound : Storage.Linear.Distance
  deriving DecidableEq

def RegionCell.header (cell : RegionCell) (key : Local) : HeaderView :=
  ⟨key,cell.view.length,cell.bound⟩

/-- A primitive names a family of Rattle operations. Its arguments
    are values at the instruction, never chosen by the certificate. -/
inductive Primitive where
  | expose
  deriving DecidableEq

inductive Primitive.Request (permitted : List Primitive) : Denotation.Builtin → Prop where
  | expose {p} : .expose ∈ permitted → Request permitted (Denotation.on_memory (.expose p))

/-- An immutable field at a byte offset from an input holder. Its
    publication key is distinct from keys used for direct arguments. -/
structure FixedCell where
  holder : Local
  offset : Nat
  ty : Concrete
  deriving DecidableEq

/-- Each root is a distinct parameter. Mutability and fields are indexed
    by the source local so a reborrow can retain its original layout. -/
structure RegisterTypes where
  roots : List Local
  cap : Local → Bool
  fields : Local → List (Nat × Concrete)
  /-- For a field storing a reference, the requested access and type
      of its referent. The field offset is in the original argument. -/
  nested : Local → Nat → Option (Bool × Concrete) := fun _ _ => none
  /-- A pointer field can lead to another holder in the input bundle.
      Its key comprises the parameter and the holder of the component. -/
  children : Local → Nat → Option (Local × Local) := fun _ _ => none
  regions : List (Local × RegionView) := []
  views : Local → List CellView := fun _ => []
  /-- A pointer in a protected input slot can name a logical subobject
      anchored at that input. The key is the byte offset of the slot. -/
  contents : Local → Nat → Option Borrow.Places.Path := fun _ _ => none
  /-- A holder keyed by its bundle index can own a payload. Record
      the original parameter, the field path and the payload suffix. -/
  owners : List (Local × Local × Borrow.Places.Path × Borrow.Places.Path) := []
  calls : Callee → List Concrete → Concrete → Prop := fun _ _ _ => False
  returns : Callee → ResultRule := fun _ => .value
  cellCalls : List CellCall := []
  /-- Builtins permitted by the enclosing claim, checked by SoundCalls. -/
  effects : Denotation.Builtin → Bool := fun _ => false
  /-- A read-only cell behind a protected pointer may supply a tag.
      The key is the holder and offset of the pointer slot. -/
  nestedTags : List ((Local × Nat) × Nat) := []
  headers : List ((Local × Nat) × HeaderView) := []
  variants : List VariantCell := []
  primitives : List Primitive := []
  /-- All by-value views of one listed place have the same storage
      name in the source trace. This supplies no access permission. -/
  overlapping : List (Local × Borrow.Places.Path) := []
  /-- Homes represented directly by their common member. -/
  memberHomes : List Local := []
  fixedCells : List (Local × FixedCell) := []
  /-- At a root in this table the input supplies the whole reachable
      read invariant in place of a fixed list of addresses. -/
  readGraph : ReadGraph := []
  /-- Holder and byte offset of slots whose invariant is closed under
      writing any pointer satisfying their target contract. -/
  replacements : List (Local × Nat) := []

/-- Direct arguments use their declared views. A tag for a nested
    cell must belong to an actual holder and cannot constrain a write. -/
def RegisterTypes.nestedView (args : RegisterTypes) (a : Local) (d : Nat) (cap : Bool)
    (t : Concrete) : CellView :=
  ⟨0,t,none,if !cap && a ∈ args.roots then
    (args.nestedTags.lookup (a,d)).toList.map ([],·) else [],[]⟩

/-- A plain stack frame has no reference parameters or declared calls. -/
def RegisterTypes.empty : RegisterTypes where
  roots := []
  cap _ := false
  fields _ := []

def RegisterTypes.one (i : Local) (cap : Bool) (fields : List (Nat × Concrete))
    : RegisterTypes :=
  {roots := [i], cap := fun _ => cap, fields := fun _ => fields}

def RegisterTypes.cellsAt (args : RegisterTypes) (i : Local) :=
  if i ∈ args.roots then args.fields i else []

/-- Rejoin one holder per argument, regardless of how many references
    it contains. Values may be ordinary pointers or aggregate parameters. -/
def supplied (Q : Local → Value → Pred C) (values : Local → Value) : List Local → Pred C
  | [] => emp
  | i :: rest => Q i (values i) ∗ supplied Q values rest

/-- The product is indexed by arguments, never by the number of aliases. -/
def bundle (P : Local → Value → Pred C) (base : Local → Pointer) : List Local → Pred C
  | [] => emp
  | i :: rest => P i (.ptr (base i)) ∗ bundle P base rest

open Rattle.Triples

/-- A primitive may run with the carried resources and any disjoint
    frame. The rule must admit every answer with that same assertion.
    The instruction must separately prove the type of each result. -/
def PreservesResources (L : Logic (space C)) (claim : Claim) (args : RegisterTypes) (P : Pred C) :=
  ∀ op, Primitive.Request args.primitives op →
    Entails P (operation_rule L claim (.inl op) fun _ => P)

structure OperationContracts (L : Logic (space C)) (claim : Claim) (args : RegisterTypes)
    (carry : Pred C) : Prop where
  allows : ∀ op, args.effects op → Allows claim.fold op
  frame : ∀ rest, PreservesResources L claim args (rest ∗ carry)

inductive ArgumentTypes (D : Declarations) : List Concrete → List Value → Prop where
  | nil : ArgumentTypes D [] []
  | cons {c v cs vs}
    : HasType D c v → ArgumentTypes D cs vs → ArgumentTypes D (c :: cs) (v :: vs)

/-- The result preserves the argument's provenance and adds a byte offset.
    The caller still needs the selected field's footprint to access it. -/
def ResultRule.project (n off : Nat) : ResultRule :=
  .related fun vs w => ∃ p, vs[n]? = some (.ptr p) ∧ w = .ptr (offset_by p off)

/-- The result contract fixes the variant, arity, type and origin of each component. -/
def ResultRule.variant (D : Declarations) (parent : Concrete) (tag : Nat)
    (fields : List (Concrete × ResultRule))
    : ResultRule :=
  .related
    fun vs w =>
      ∃ ws,
        w = .aggregate parent tag (to_values ws)
        ∧ ArgumentTypes D (fields.map Prod.fst) ws
        ∧ ∀ (i : Nat) (f : Concrete × ResultRule),
            fields[i]? = some f → ∃ v, ws[i]? = some v ∧ f.2.Holds D f.1 vs v

/-- A product uses the sole variant of its aggregate. -/
def ResultRule.product (D : Declarations) (parent : Concrete)
    (fields : List (Concrete × ResultRule))
    : ResultRule :=
  .variant D parent 0 fields

/-- Select one complete outcome, including all fields of a product. -/
def ResultRule.choice (D : Declarations) (result : Concrete) (rules : List ResultRule)
    : ResultRule :=
  .related fun vs w => ∃ rule ∈ rules, rule.Holds D result vs w

/-- The callee supplies ownership indexed by its actual result. The caller
    may receive fresh storage or give up resources consumed by a destructor. -/
def TransferAt (D : Declarations) (L : Logic (space C)) (claim : Claim)
    (rule : ResultRule) (A : Pred C) (callee : Callee) (vs : List Value)
    (result : Concrete) (after : Value → Pred C) :=
  ∃ (z : L.Ghost (.call callee vs result)) (rest : Pred C),
    CanCall claim.fold (L.fold _ z)
    ∧ Entails A (L.pre claim.thread _ z ∗ rest)
    ∧ ((L.fold _ z).measure = none → Entails A (free L claim.thread A))
    ∧ ∀ w,
        Entails (L.post claim.thread _ z w ∗ rest)
          (given (HasType D result w ∧ rule.Holds D result vs w) (after w))

/-- Separate normal ownership of the returned payload from the panic resources.
    The report rule restricts the result to these two encodings. -/
def onReport (success : Value → Pred C) (panic : Pred C) : Value → Pred C
  | .aggregate _ 0 .no_values => panic
  | .aggregate _ 1 (.next_value v .no_values) => success v
  | _ => never

/-- A call whose result restores the input resources. -/
def CallAt (D : Declarations) (L : Logic (space C)) (claim : Claim) (rule : ResultRule)
    (A : Pred C) (callee : Callee) (vs : List Value) (result : Concrete) :=
  TransferAt D L claim rule A callee vs result (fun _ => A)

/-- A field view certifies the address range from its base through the
    end of that field. It supplies no access to intervening bytes. -/
def CellView.extent (cell : CellView) (D : Declarations) (p : Pointer) :=
  ∀ off, off ≤ cell.offset + (layout_for D cell.ty).size →
    HasType D (.scalar .non_null) (.ptr (offset_by p off))

/-- Materialize a returned reference against the invariant that the
    callee restores. This must be independent of the caller's stack. -/
def Published (D : Declarations) (reserve : Pred C) (cell : Concrete) (v : Value)
    (exclusive := false) :=
  ∃ p rest, v = .ptr p ∧ reserve = Referent C D cell exclusive (.ptr p) ∗ rest ∧
    Extent D cell p

/-- A write restores the exact same slot predicate as a load exposes.
    The target resource must already be protected by the fixed pool.
    A non-null pointer alone does not supply a replacement. -/
def PublishedSlots (D : Declarations) (reserve : Pred C) (parent : Concrete)
    (fields : PointerFields) (v : Value) :=
  ∃ p, v = .ptr p ∧ Extent D parent p ∧
    ∀ off t cap, (off,t,cap) ∈ fields → ∃ rest,
      reserve = ReferentAs C D (.scalar .non_null)
        (fun w => HasType D (.scalar .non_null) w ∧ Published D reserve t w cap)
        true (.ptr (offset_by p off)) ∗ rest

/-- Every pointer decoded from the immutable slot names a target with
    the stated permission. The two resources belong to the same pool.
    Copying the pointer cannot strengthen the target permission. -/
def PublishedPointer (D : Declarations) (reserve : Pred C) (target : Concrete) (v : Value)
    (exclusive := false) :=
  ∃ p rest, v = .ptr p ∧ Extent D (.scalar .non_null) p ∧ ∃ valid,
    reserve = ReferentAs C D (.scalar .non_null) valid false (.ptr p) ∗ rest ∧
    ∀ w, valid w → HasType D (.scalar .non_null) w ∧ Published D reserve target w exclusive

def PublishedElement (D : Declarations) (reserve : Pred C) (r : RegionView)
    (v : Value) (cap : Bool) :=
  match r.referent with
  | none => Published D reserve r.element v cap
  | some (_,target) => cap = false ∧ r.element = Concrete.scalar .non_null ∧ PublishedPointer D reserve target v

/-- An individual element may have a protected decode at this precise
    index. If a position from each end denotes the same element, the
    same decoded value must satisfy both sets of observations. -/
def IndexedElement (D : Declarations) (reserve : Pred C) (r : RegionView)
    (v : Value) (cap : Bool) (n j : Nat) :=
  if r.tags = [] then PublishedElement D reserve r v cap else
    cap = false ∧ r.referent = none ∧ ∃ p rest, v = .ptr p ∧
      reserve = ReferentAs C D r.element ((r.cell (ElementPosition.matchesIndex n j)).accept D)
        false (.ptr p) ∗ rest ∧ Extent D r.element p

/-- A provider may cover every single element or every fixed-size prefix.
    The individual contract is useful when no constant upper bound on
    the accessed index is known. An empty region grants nothing in
    either case. -/
def PublishedElements (D : Declarations) (reserve : Pred C) (r : RegionView) (v : Value) (n : Nat) : Prop :=
    match r.elementAccess with
    | some exclusive =>
      ∀ j, j < n → ∃ p, v = Value.ptr p ∧
        IndexedElement D reserve r (.ptr (offset_by p (j * (layout_for D r.element).size))) exclusive n j
    | none =>
      ∀ m, 0 < m → m ≤ n → HasLayout D (.array_of r.element m) →
        Published D reserve (.array_of r.element m) v

def PublishedRegion (D : Declarations) (reserve : Pred C) (r : RegionView) (value : Option Value) :=
  ∀ v n, Storage.Linear.follow value r.data = some v →
    Storage.Linear.follow value r.length = some (.int (unsigned_word D.target) (.pos n)) →
    PublishedElements D reserve r v n

/-- A fixed count is a contract on the returned pointer. A caller
    building a header from it must still establish the length field. -/
def PublishedIndex (D : Declarations) (reserve : Pred C) (r : RegionView) (value : Option Value) :
    Option Nat → Prop
  | none => PublishedRegion D reserve r value
  | some n => ∀ v, value = some v → PublishedElements D reserve r v n

/-- A header and its pointed-to elements come from one holder pool.
    The same length restriction must hold on every load. -/
def HeaderView.accept (h : HeaderView) (D : Declarations) (args : RegisterTypes)
    (pool : Pred C) (t : Concrete) (v : Value) :=
  HasType D t v ∧
  (∀ r, (h.publication,r) ∈ args.regions → PublishedRegion D pool r (some v)) ∧
  ∃ n, h.bound.contains n ∧
    Storage.Linear.follow (some v) h.length = some (.int (unsigned_word D.target) (.pos n))

/-- The provider must protect the header and, for every value it can
    decode, the associated elements. Its pointer alone grants no read. -/
def PublishedCell (D : Declarations) (reserve : Pred C) (cell : RegionCell) (w : Value) :=
  ∃ p rest, w = .ptr p ∧ ∃ valid,
    reserve = ReferentAs C D cell.ty valid false (.ptr (offset_by p cell.offset)) ∗ rest ∧
    ∀ v, valid v → HasType D cell.ty v ∧ PublishedRegion D reserve cell.view (some v) ∧
      ∃ n, cell.bound.contains n ∧
        Storage.Linear.follow (some v) cell.view.length =
          some (.int (unsigned_word D.target) (.pos n))

def ProtectedResult (D : Declarations) (reserve : Pred C) (views : List CellView)
    (cap extent : Bool) (v : Value) : Prop :=
  ∃ p, v = .ptr p ∧ ∃ cell ∈ views, (extent = true → cell.extent D p) ∧
    ∃ rest, reserve = ReferentAs C D cell.ty (cell.accept D) cap
      (.ptr (offset_by p cell.offset)) ∗ rest

/-- In a single resource pool, every value that can be decoded from
    this cell has the promised tags and satisfies all outgoing edges.
    This grants no updates to the cell. -/
def ReadCell.protects (cell : ReadCell) (D : Declarations) (pool : Pred C)
    (reachable : Nat → Value → Prop) (value : Value) :=
  ∃ p rest valid, value = .ptr p ∧ Extent D cell.ty p ∧
    pool = ReferentAs C D cell.ty valid false (.ptr p) ∗ rest ∧
    ∀ w, valid w → cell.view.accept D w ∧ ∀ edge ∈ cell.edges, ∃ v,
      Storage.Linear.follow (some w) edge.1 = some v ∧ reachable edge.2 v

/-- A post-fixed relation certifies arbitrary finite traversals,
    including cycles. The provider chooses an actual read share at
    every reachable address, independently of the current register. -/
def ReadGraph.Closed (g : ReadGraph) (D : Declarations) (pool : Pred C)
    (reachable : Nat → Value → Prop) :=
  ∀ key value, reachable key value → ∃ cell ∈ (g.lookup key).getD [],
    cell.protects D pool reachable value

def ReadGraph.Holds (g : ReadGraph) (D : Declarations) (pool : Pred C)
    (key : Nat) (selected : Option ReadCell) (value : Value) :=
  ∃ reachable, ReadGraph.Closed g D pool reachable ∧ reachable key value ∧
    ∀ cell, selected = some cell → cell ∈ (g.lookup key).getD [] ∧
      cell.protects D pool reachable value

def ResultRule.backed (D : Declarations) (reserve : Pred C) : ResultRule → ResultRule
  | .indexed region count => .related fun _ w => PublishedIndex D reserve region (some w) count
  | .graph cells root trail => .related fun _ w => ∀ v,
      Storage.Linear.follow (some w) trail = some v → ReadGraph.Holds cells D reserve root none v
  | .slots parent fields trail => .related fun _ w => ∀ v,
      Storage.Linear.follow (some w) trail = some v → PublishedSlots D reserve parent fields v
  | .pointer target cap parent trail => .related fun _ w => ∀ v,
      Storage.Linear.follow (some w) trail = some v → PublishedPointer D reserve target v cap ∧
        ∀ c, parent = some c → Published D reserve c v false
  | .indirect cell => .related fun _ w => ∀ v,
      Storage.Linear.follow (some w) cell.path = some v → PublishedCell D reserve cell v
  | .alternatives choices cap trail extent => .related fun _ w => ∀ v,
      Storage.Linear.follow (some w) trail = some v → ProtectedResult D reserve choices cap extent v
  | .guarded tests cell cap => .related fun vs w =>
      MatchesTags tests vs → ProtectedResult D reserve [cell] cap true w
  | .readable cell cap => .related fun _ w => Published D reserve cell w cap
  | .views fields => .related fun _ w => ∀ path c cap, (path,c,cap) ∈ fields → ∀ v,
      Storage.Linear.follow (some w) path = some v → Published D reserve c v cap
  | rule => rule

/-- New resources on a successful return. An allocation does not yet
    promise that any value can be read from the returned bytes. -/
def ResultRule.resources (C : Type) (D : Declarations) (value : Value) : ResultRule → Pred C
  | .storage cell _ trail _ _ =>
    match Storage.Linear.follow (some value) trail with
    | some (.ptr p) => StorageFor C D cell p
    | some _ => Rattle.Assertions.never
    | none => emp
  | _ => emp

/-- A declared call has a Rattle contract for every typed argument tuple.
    The call may use the available resources and must restore the caller's
    invariant on return. The caller also respects Rattle's call measure. -/
def CallContracts (D : Declarations) (L : Logic (space C)) (claim : Claim)
    (args : RegisterTypes) (A : Pred C) (reserve : Pred C := A) :=
  ∀ callee params result,
    args.calls callee params result
    → ∀ vs,
        ArgumentTypes D params vs
        → TransferAt D L claim ((args.returns callee).backed D reserve) A callee vs result
            (fun w => (args.returns callee).resources C D w ∗ A)

/-- The callee receives the declared fields of the selected parameters.
    Private resources of their holders stay with the caller. -/
def lent (C : Type) (D : Declarations) (args : RegisterTypes) (base : Local → Pointer)
    : List Local → Pred C
  | [] => emp
  | i :: rest => cells C D (args.cap i) (base i) (args.fields i) ∗ lent C D args base rest

/-- Either outcome restores the same shares at the same addresses.
    The contents of exclusive cells may change. -/
def CellContracts (D : Declarations) (L : Logic (space C)) (claim : Claim)
    (args : RegisterTypes) (A : Pred C) :=
  ∀ site ∈ args.cellCalls,
    ∀ (base : Local → Pointer) (vs : List Value),
      ArgumentTypes D site.params vs
      → (∀ n i, (n,i) ∈ site.loans → vs[n]? = some (Value.ptr (base i)))
      → CallAt D L claim (args.returns site.callee)
          (lent C D args base (site.loans.map Prod.snd) ∗ A) site.callee vs site.result

/-- The key of the value read from a protected slot. A slot can
    directly name a referent, or hold a pointer to another holder. -/
@[simp] def RegisterTypes.captureAt (args : RegisterTypes) (r : Local) (off : Nat) :
    Option (Local × Nat) :=
  match args.children r off with
  | some child => some child
  | none => (args.nested r off).map fun _ => (r,off)

/-- The bytes of a shared cell may satisfy a stronger invariant.
    Every accepted value must support the selected view and any
    advertised region. A writer may rely only on the type it restores. -/
structure CellInvariant (D : Declarations) (args : RegisterTypes) (pool : Pred C)
    (a : Local) (d : Nat) (cap : Bool) (t : Concrete) (valid : Value → Prop) : Prop where
  read : ∀ v, valid v → (args.nestedView a d cap t).accept D v
  write : cap = true → valid = (args.nestedView a d cap t).accept D
  region : a ∈ args.roots → cap = false → ∀ h, args.headers.lookup (a,d) = some h →
    ∀ v, valid v → h.accept D args pool t v

/-- The same assertion backs a component at entry and a component
    loaded from another holder. Its pointer, extent and available
    resources survive copies and control-flow edges together. -/
def CapturedCell (D : Declarations) (imports : RegisterTypes) (base : Local → Pointer)
    (pool : Pred C) (a : Local) (d : Nat) (value : Option Value) : Prop :=
    (∀ cap t, imports.nested a d = some (cap,t) →
      ∃ p rest valid, value = some (.ptr p) ∧ pool =
        ReferentAs C D t valid cap (.ptr p) ∗ rest ∧ Extent D t p ∧
        CellInvariant D imports pool a d cap t valid) ∧
    (imports.nested a d = none → value = some (.ptr (base d)) ∧ ∀ cell ∈ imports.views d,
      ∃ p rest, value = some (.ptr p) ∧ pool =
        ReferentAs C D cell.ty (cell.accept D) (imports.cap d) (.ptr (offset_by p cell.offset)) ∗ rest ∧
        cell.extent D p)

/-- A shared read can recover the same value at each use. This
    proposition is required of the provider for this opening of the
    input pool. The chosen value is independent of the reading local. -/
def FixedCell.protects (cell : FixedCell) (D : Declarations) (args : RegisterTypes)
    (base : Local → Pointer) (pool : Pred C) (key : Local) (w : Value) : Prop :=
  HasType D cell.ty w ∧
    (∀ r, (key,r) ∈ args.regions → PublishedRegion D pool r (some w)) ∧
    ∃ rest, pool = ReferentAs C D cell.ty (fun v => v = w) false
      (.ptr (offset_by (base cell.holder) cell.offset)) ∗ rest

/-- The slot and its target are decompositions of the same resources.
    Reading an intermediate pointer must recover the exact base of the
    next holder before any access relative to that base. -/
def NestedCells (D : Declarations) (args : RegisterTypes) (base : Local → Pointer)
    (pool : Pred C) :=
  (∀ r ∈ args.roots, ∀ off a d, args.captureAt r off = some (a,d) →
    ∃ (accept : Value → Prop) (rest : Pred C),
      pool = ReferentAs C D (.scalar .non_null)
        (fun v => HasType D (.scalar .non_null) v ∧ accept v)
        (args.cap r) (.ptr (offset_by (base r) off)) ∗ rest ∧
      (∀ v, HasType D (.scalar .non_null) v → accept v → CapturedCell D args base pool a d (some v)) ∧
      ((r,off) ∈ args.replacements →
        ∀ v, HasType D (.scalar .non_null) v → CapturedCell D args base pool a d (some v) → accept v)) ∧
  (∀ k cell, args.fixedCells.lookup k = some cell → ∃ w, cell.protects D args base pool k w) ∧
  ∀ r ∈ args.roots, (args.readGraph.lookup r).isSome = true →
    ReadGraph.Holds args.readGraph D pool r none (.ptr (base r))

structure RegisterOwnership (Z : Scene D S) (s : Checker.State) (around : Around)
    (f : Language.Function) (args : RegisterTypes) (P : Local → Value → Pred C)
    : Prop where
  frame : FrameMatches Z s around f
  holder : ∀ i ∈ args.roots, ReferenceTo Z s i (P i)
  own : ∀ i ∈ args.roots, Footprint D (P i) (args.cap i) (args.fields i)
  fixedFields : args.variants = []
  nested : ∀ base, NestedCells D args base (bundle P base args.roots ∗ Z.typing.carried)

structure RegisterInput (Z : Scene D S) (s : Checker.State) (around : Around)
    (f : Language.Function) (args : RegisterTypes) (P : Local → Value → Pred C)
    : Prop
    extends RegisterOwnership Z s around f args P where
  result
    : ∀ base w,
        HasType D Z.typing.frame.result w
        → Entails (bundle P base args.roots ∗ Z.typing.carried)
            ((activation S Z.typing).post w)

end Rust.References
