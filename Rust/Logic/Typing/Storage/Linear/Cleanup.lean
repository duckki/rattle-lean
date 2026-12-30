-- Local: Component shape and obligations for erased drops and deinitialization.
module

public import Rust.Logic.Typing.Storage.Linear.Cells

@[expose] public section
namespace Rust.Storage.Linear
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.References Rust.Transfers Rust.Borrow.Places

variable {D : Declarations}

/-- Projection from a product is unconditional. For a sum the selected
    variant must be known, and the switch representation must be injective
    on the declared range of tags. -/
inductive Payload (D : Declarations) (q : State) (i : Local) (parent : Concrete)
    (j : Nat) (child : Concrete) : Nat → Prop where
  | product : FieldType D parent j child → Payload D q i parent j child 0
  | raw : FieldType D parent j (.scalar .non_null) → child = .scalar .raw_pointer →
      Payload D q i parent j child 0
  | nonzero : FieldType D parent j (.scalar .raw_pointer) → (q.links i [(0,j)]).any Link.nonNull = true →
      child = .scalar .non_null → Payload D q i parent j child 0
  | selected {k shape fields part} :
      q.links i [] = some (.variant k) →
      layout_of D parent = some (aggregate_layout D.target parent shape) →
      shape.variants.length ≤ 2 ^ 32 → shape.variants[k]? = some fields →
      fields[j]? = some part → layout_of D child = some part.layout →
      Payload D q i parent j child k

/-- A logical move can disappear when the destructor has no instructions.
    It must still name an initialized location or a field of that location.
    Each field index is checked against the parent's value type. -/
inductive Component (D : Declarations) : Concrete → Path → Prop where
  | whole {c} : Component D c []
  | part {c t j path} : FieldType D c j t → Component D t path →
      Component D c (field j ++ path)
  | element {t n j path} : j < n → Component D t path →
      Component D (.array_of t n) (.left :: field j ++ path)

/-- An unconditional component or an exact component identified by
    the resident value. The latter includes fields that only exist in
    the active variant. The trail must encode the same source path. -/
def ComponentAt (D : Declarations) (c : Concrete) (src : Origin) (path : Path) :=
  Component D c path ∨ ∃ trail off child, componentPath trail = path ∧
    ExactPartFrom D c src off child trail

/-- An aggregate can be consumed by moving disjoint subobjects in
    sequence. Unused fields need no physical read. The parent and every
    selected path must exist in the resident value, with no indirection.
    A nested path and its ancestor can never count as two moves. -/
structure MoveParts (D : Declarations) (c : Concrete) (pre : Path) (parts : List Path)
    (src : Origin := .value) : Prop where
  parent : ComponentAt D c src pre
  nonempty : parts ≠ []
  typed : ∀ p ∈ parts, pre <+: p ∧ p ≠ pre ∧ ComponentAt D c src p
  disjoint : parts.Pairwise (fun p r => ¬ (p <+: r) ∧ ¬ (r <+: p))

def partMoves (i : Local) (parts : List Path) : List Borrow.Places.Event :=
  parts.map fun p => (i,⟨p,.move⟩)

inductive Resident (F : Frame D) (homes : Homes) (q : State) : Local → Concrete → Origin → Prop where
  | home {a c} : (a,a,c) ∈ homes → q.filled a = true → Resident F homes q (q.owner a) c .value
  | observed {a c} : (a,a,c) ∈ homes → q.filled a = true →
      Resident F homes q (q.owner a) c (q.sources a)
  | register {i c} : q.live i = true → q.hidden i = false → local_type F i = some c →
      Preserves homes i → Resident F homes q i c .value

/-- An exclusive component may supply ordinary views, guarded fields,
    or both. Either kind gives it a storage footprint. -/
def exclusiveFields (args : RegisterTypes) (d : Local) : Bool :=
  args.roots.contains d && args.cap d &&
    (!(args.views d).isEmpty || args.variants.any fun g => g.holder == d && !g.payloads.isEmpty)

/-- Besides direct subobjects of exclusive parameters, cleanup can
    consume a cell reached through a checked exclusive inner pointer.
    The latter needs a writable footprint, either a complete cell
    or a component root exposing individual views. A view permits
    erased cleanup of a subobject, never a physical store by itself. -/
def State.exclusiveCell (q : State) (args : RegisterTypes) (i : Local) (path : Path) : Bool :=
  (args.roots.contains i && args.cap i && !path.isEmpty) ||
    match q.links i [] with
    | some (.captured a d) =>
      match args.nested a d with
      | some (cap,_) => cap
      | none => !path.isEmpty && exclusiveFields args d
    | some (.address ref) =>
      q.live ref.root && match q.links ref.root [] with
      | some (.captured a d _) => (args.nested a d).any Prod.fst
      | _ => false
    | _ => false

/-- Recover the type of a field stored in an initialized stack home.
    For a transparent allocation, resolve its declared payload against
    the publication still held in the slot. A bare pointer or a stale
    name cannot supply a component type. -/
def State.homeComponent (q : State) (args : RegisterTypes) (homes : Homes)
    (holder i : Local) (path : Path) : Option (Concrete × Path) := do
  let (a,key,c) ← homes.find? fun h => q.owner h.1 == i
  guard (a == key && q.filled a)
  let .scalar .non_null := c | return (c,path)
  let pre ← args.contents i 0
  guard (!pre.isEmpty && !pre.contains .behind && pre.isPrefixOf path)
  let .saved fields _ := q.memory.entry a | none
  let .projected id [] ← fields.lookup [] | none
  let sub := path.drop pre.length
  let rule := args.returns ⟨id,[]⟩
  if let .graph graph key [] := rule then
    let [cell] ← graph.lookup key | none
    if sub.isEmpty then return (cell.ty,[])
    -- Only a declared payload at the exact pointer edge can carry
    -- a nested retirement. This never grants a write or a drop.
    if cell.ty = .scalar .non_null then
      let suffix ← args.contents holder id
      guard (!suffix.isEmpty && !suffix.contains .behind && suffix.isPrefixOf sub)
      let [([],child)] := cell.edges | none
      let [target] ← graph.lookup child | none
      return (target.ty,sub.drop suffix.length)
    return (cell.ty,sub)
  let (cell,_) ← rule.readableCell
  return (cell,sub)

/-- An erased in-place drop needs an exclusive cell. A borrowed
    subobject of an initialized home and a writable publication have
    the same obligation. Resolve the pointer back to the allocation,
    then check its exact writable part and the path within that part.
    An alias's suggested place alone gives no authority. -/
def CleanupCell (F : Frame D) (imports : RegisterTypes) (homes : Homes) (q : State)
    (i : Local) (path : Path) :=
  q.exclusiveCell imports i path = true ∨
    ∃ root off parent c,
      ((root = i ∧ off = 0) ∨ ∃ ref, q.alias i = some ref ∧ ref.root = root ∧ ref.offset = off) ∧
      (((root,root,parent) ∈ homes ∧ q.filled root = true) ∨ SharedResult F imports q root parent true) ∧
      WritablePart D parent off c ∧ Component D c path

/-- Operations erased by lowering do not read or change Rattle storage.
    Ending a whole slot only requires its declaration. A partial end
    must select a component of the register or of its stack home.
    A trivial drop needs its resident value or an exclusive pointer
    to the subobject.
    The source trace still records the full path for borrow checking. -/
inductive Cleanup (F : Frame D) (imports : RegisterTypes) (homes : Homes) (q : State) :
    Borrow.Places.Event → Prop where
  | expire {i c path} : local_type F i = some c →
      (Component D c path ∨ ∃ parent sub, q.homeComponent imports homes F.locals.length i path = some (parent,sub) ∧
        Component D parent sub) →
      Cleanup F imports homes q (i,⟨path,.deinit⟩)
  | owned {i c src path} : Resident F homes q i c src → ComponentAt D c src path →
      Cleanup F imports homes q (i,⟨path,.move⟩)
  /-- The source can read an address to name the object being dropped.
      Even if the destructor emits no instructions, the address must
      still be a live pointer into an initialized home. -/
  | address {i ref c} : q.live i = true → q.hidden i = false →
      (local_type F i = some (.scalar .raw_pointer) ∨ local_type F i = some (.scalar .non_null)) →
      q.alias i = some ref → (ref.root,ref.root,c) ∈ homes → q.filled ref.root = true →
      Cleanup F imports homes q (i,⟨[],.copy⟩)
  /-- An erased payload move still needs the tag of this initialized
      home and a valid field path within that particular variant. -/
  | selected {a c vs k fields j child path} :
      (a,a,c) ∈ homes → q.filled a = true → ([],k) ∈ (q.sources a).observations →
      variants_of D c = some vs → vs[k]? = some fields → fields[j]? = some child →
      Component D child path →
      Cleanup F imports homes q (q.owner a,⟨List.replicate k .right ++ field j ++ path,.move⟩)
  /-- A named payload under an owner has its own type and exclusive
      footprint. The name must still resolve to the live owner, and
      the erased move must select a component of that exact payload. -/
  | payload {i a d origin c path owner pre} :
      q.live i = true → q.links i [] = some (.captured a d origin) →
      imports.nested a d = some (true,c) →
      q.contents imports i a d [.behind] = (owner,pre) → .behind ∉ pre →
      Component D c path → Cleanup F imports homes q (owner,⟨pre ++ path,.move⟩)
  | through {i path} : q.live i = true → q.hidden i = false →
      local_type F i = some (.scalar .non_null) → CleanupCell F imports homes q i path →
      Rattle.Typing.Side.behind ∉ path →
      Cleanup F imports homes q (i,⟨.behind :: path,.destroy⟩)

end Rust.Storage.Linear
