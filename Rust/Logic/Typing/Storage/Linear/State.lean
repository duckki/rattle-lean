-- Local: Register and stack state, alias links and state updates.
module

public import Rattle.Logic.Semantics.Denotation.Coroutine
public import Rust.Logic.Typing.Storage.Updates
public import Rust.Logic.Typing.Storage.Variants
public import Rust.Logic.Typing.References.Operations

@[expose] public section
namespace Rust.Storage.Linear
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.References Rust.Transfers Rust.Borrow.Places

abbrev Pending := List (Local × Local × Path)

def readName (pending : Pending) (x : Local) :=
  (pending.lookup x).getD (x,[])

def accessEvent (name : Local × Path) (mode : Borrow.Access) : Borrow.Places.Event :=
  (name.1,⟨name.2,mode⟩)

structure Alias where
  root : Local
  offset : Nat
  place : Place
deriving DecidableEq

/-- An address can point below an already selected field. Retain
    the entire projection for subsequent layout checks. The place is
    a hint only. Its root, offset and type still need independent proofs. -/
def Alias.project (ref : Alias) (p : Place) : Place :=
  let rec extend : Place → Place
    | .field_of q k i => .field_of (extend q) k i
    | .deref (.copy _) _ => ref.place
    | q => q
  match ref.place with
  | .field_of .. => extend p
  | _ => p

inductive Link where
  | address (ref : Alias)
  | returned (entry : Nat) (owner : Local) (trail : Trail := [])
  | projected (entry : Nat) (path : Trail)
  /-- This value has one particular invariant from a published choice.
      The permission does not follow the register through reassignment. -/
  | protectedResult (cell : CellView) (exclusive : Bool)
      (source : Option (Local × Local × Path) := none)
  /-- A published component reached via the header of an owner
      in a particular stack home. The path names its payload. -/
  | stored (entry : Nat) (path : Trail) (home : Local) (payload : Local × Path)
  | literal (value : Value)
  | lower (kind : IntTy) (min : Nat)
  | upper (kind : IntTy) (limit : Nat)
  /-- A finite set ruled out for this particular register value. -/
  | excludes (values : List Value)
  | same (source : Local) (path : Trail)
  /-- The pointer is displaced from a component of a live source.
      This equality alone does not grant access to the target. -/
  | advanced (source : Local) (path : Trail) (bytes : Nat)
  | nonzero
  | functions (entries : List Nat)
  /-- An exact link identifies an entry argument or an immutable field.
      Derived headers can share a region contract without that identity. -/
  | parameter (index : Local) (exact : Bool := false)
  /-- A protected target can be named by its holder in a stack home.
      The optional label carries no permission. -/
  | captured (root : Local) (offset : Nat) (source : Option (Local × Local × Path) := none)
  /-- A protected pointer into a possibly cyclic read graph. The
      current cell, if known, is justified by an exhaustive split.
      A source name records where the pointer was read, never an
      equality between two addresses with the same graph key. -/
  | graph (key : Nat) (cell : Option ReadCell)
      (source : Option (Local × Local × Path) := none)
  | discriminant (source : Local)
  | variant (bits : Nat)
  /-- The held unsigned value plus the recorded distance equals a live
      component. Replacing the component invalidates the equality. -/
  | distance (source : Local) (path : Trail) (kind : IntTy) (delta : Distance)
  /-- The pointer selects one element from a particular live header. -/
  | element (source : Local) (region : RegionView) (kind : IntTy) (stride : Nat)
      (pos : Option ElementPosition := none)
  /-- A nonzero pointer read from a nested owner. The access still names
      the outer base and owner. This fact confers no permission to load. -/
  | inspected (base owner : Local) (payload : Path)
  /-- Byte displacement from a published pointer, independent of any
      register. Only an independently checked offset carries evidence
      of a nonzero address. Reads still require the parent contract. -/
  | interior (entry : Nat) (offset : Nat) (nonzero : Bool := false)
  /-- A saved pointer relative to a captured input. The register in
      the alias is only a candidate base for a later reload. -/
  | inputAddress (input holder : Local) (ref : Alias)
deriving DecidableEq

@[match_pattern] def Link.number (kind : IntTy) (n : Nat) : Link :=
  .literal (.int kind (.pos n))

def Link.preserves (x : Local) : Link → Bool
  | .address ref => ref.root != x
  | .inspected base owner _ => base != x && owner != x
  | .stored _ _ a owner => a != x && owner.1 != x
  | .protectedResult _ _ (some (a,name,_))
  | .captured _ _ (some (a,name,_)) | .graph _ _ (some (a,name,_)) => a != x && name != x
  | .discriminant i | .same i _ | .advanced i .. | .distance i .. | .element i .. => i != x
  | .graph .. | .protectedResult .. | .returned .. | .projected .. | .interior .. | .inputAddress .. | .parameter .. | .captured .. | .variant _ | .literal .. | .lower .. | .upper .. | .excludes .. | .nonzero | .functions _ => true

abbrev Aliases := Trail → Option Link

def untracked : Aliases := fun _ => none

def elementLink (i : Local) (r : RegionView) (k : IntTy) (stride : Nat)
    (pos : Option ElementPosition := none) : Aliases
  | [] => some (.element i r k stride pos)
  | _ => none

def addressLink (ref : Alias) : Aliases
  | [] => some (.address ref)
  | _ => none

def protectedLink (cell : CellView) (cap : Bool) : Aliases
  | [] => some (.protectedResult cell cap)
  | _ => none

def nonzeroLink : Aliases
  | [] => some .nonzero
  | _ => none

def advancedLink (i : Local) (path : Trail) (off : Nat) : Aliases
  | [] => some (.advanced i path off)
  | _ => none

def Distance.link (k : IntTy) : Distance → Link
  | .exact n => .number k n
  | .atLeast n => .lower k n

def Distance.shorten (cut : Nat) : Distance → Distance
  | .exact n => .exact (n - cut)
  | .atLeast n => .atLeast (n - cut)

/-- A published header retains both its region and one scalar bound.
    The facts name paths in the same loaded value. -/
def headerLinks (D : Declarations) (h : HeaderView) : Aliases := fun path =>
  if path = [] then some (.parameter h.publication)
  else if path = h.length then some (h.bound.link (unsigned_word D.target))
  else none

/-- A protected load can inherit a logical name only when the
    published slot was reached through the original, reloaded owner. -/
def capturedHome (args : RegisterTypes) (a key i name : Local) (path : Path)
    (origin : Option Link) : Option (Local × Local × Path) := do
  if let some link := origin then
    if let some (id,trail) := (match link with
        | .returned id _ p | .projected id p => some (id,p)
        | _ => none) then
      guard (i != name)
      let .slots _ _ pathAtResult := args.returns ⟨id,[]⟩ | none
      guard (trail == pathAtResult)
      let suffix ← args.contents name 0
      guard (path.head? == some .behind && path.isPrefixOf suffix &&
        path.length < suffix.length && !suffix.tail.contains .behind)
      return (name,name,suffix)
  let .stored _ _ home (owner,pre) ← origin | none
  let .behind :: tail := path | none
  let suffix ← args.contents a key
  guard (i == name && home == owner && !suffix.isEmpty && !suffix.contains .behind)
  return (home,owner,pre ++ tail ++ suffix)

def fixedLink (key : Local) : Aliases
  | [] => some (.parameter key true)
  | _ => none

def captureLink (a : Local) (off : Nat) (source : Option (Local × Local × Path) := none) : Aliases
  | [] => some (.captured a off source)
  | _ => none

def successLinks (id : Nat) (owner : Option Local := none) : Aliases :=
  fun path => match owner,path with
    | some x,[] => some (.returned id x [(1,0)])
    | _,_ => some (.projected id ((1,0) :: path))

/-- A saved component names a fact about the value decoded from the
    slot. Its meaning is supplied by the compatibility proof, independently
    of the registers that happened to contain it before the write. -/
abbrev LinkMeaning := Link → Option Value → Prop
abbrev SavedLinks := List (Trail × Link)

inductive SlotOrigin where
  | plain (origin : Origin)
  | saved (fields : SavedLinks) (marks : List (Trail × Nat) := [])

def SlotOrigin.view : SlotOrigin → Origin
  | .plain o => o
  | .saved _ marks => .tags marks

def SlotOrigin.fields : SlotOrigin → SavedLinks
  | .saved xs _ => xs
  | .plain _ => []
def SlotOrigin.render (ctx : LinkMeaning) : SlotOrigin → Origin
  | .plain o => o
  | .saved fields marks => .refined fun base v =>
      (∀ item ∈ fields, ctx item.2 (follow (some v) item.1)) ∧ (Origin.tags marks).Holds base v

/-- A tag read adds an observation about the same decoded bytes without
    replacing the evidence for any component of that value. -/
def SlotOrigin.observe (o : SlotOrigin) (trail : Trail) (k : Nat) : SlotOrigin :=
  match o with
  | .plain orig => .plain (orig.observe trail k)
  | .saved fields marks => .saved fields ((trail,k) :: marks)

/-- Keep an explicit description for search and a pointwise interpretation
    for the resource assertion. Updating a slot changes both together. -/
structure HomeOrigins where
  entry : Local → SlotOrigin
  realize : LinkMeaning → Sources
  valid : ∀ ctx i, realize ctx i = (entry i).render ctx

def HomeOrigins.ofEntries (slots : Local → SlotOrigin) : HomeOrigins :=
  ⟨slots,fun ctx i => (slots i).render ctx,fun _ _ => rfl⟩

def HomeOrigins.update (m : HomeOrigins) (a : Local) (entry : SlotOrigin) : HomeOrigins where
  entry j := if j = a then entry else m.entry j
  realize ctx := replace (m.realize ctx) a (entry.render ctx)
  valid ctx j := by
    by_cases eq : j = a <;> simp [replace,eq,m.valid]

/-- A finite derivation may cross several source rows. The original
    graph and arm map stay fixed. A checked jump selects an arm.
    A reported call consumes both synthetic outcome rows. -/
structure Cursor where
  pc : Local
  rows : Rust.Borrow.Places.Graph Borrow.Places.Event
  arm : Nat → Nat
  next : List Nat

/-- Two cursors can share a continuation if they agree on a closed
    set of source rows containing every possible successor. This lets
    the checker compare reachable portions of function-valued graphs. -/
def Cursor.Agrees (a b : Cursor) :=
  a.pc = b.pc ∧ a.next = b.next ∧ ∃ nodes : List Nat,
    (∀ j ∈ a.next, j ∈ nodes) ∧
    ∀ i ∈ nodes, a.arm i = b.arm i ∧ a.rows i = b.rows i ∧
      ∀ xs js, a.rows i = some (xs,js) → ∀ j ∈ js, j ∈ nodes

/-- Track allocations published by direct calls across scoped control
    flow, including pointers inside returned variants. Repeated calls remain separate entries. An empty
    observation list still certifies initialization. -/
abbrev RecordedValues := List (Trail × Value)
abbrev Deposits := List (Nat × Option RecordedValues)

def directEntry : Statement → Option Nat
  | .call _ (.function id []) _ => some id
  | _ => none

def allocationOf (args : RegisterTypes) (s : Statement) : Option Nat := do
  let id ← directEntry s
  let .storage .. := args.returns ⟨id,[]⟩ | none
  return id

/-- Physical initialization and source names are separate. A parameter spill
    gives a home its parameter's name. Loads carry that name until the operand
    list consumes them, in source order. -/
structure State where
  -- Only the initial program can start a fresh journal.
  deposits : Option Deposits := none
  live : Local → Bool
  filled : Local → Bool := fun _ => false
  memory : HomeOrigins := .ofEntries fun _ => .plain .value
  owner : Local → Local := id
  hidden : Local → Bool := fun _ => false
  -- Index reads consumed by the pure arithmetic that computes an
  -- offset. A visible write or memory operation ends the calculation.
  copied : List Local := []
  original : Local → Bool := fun _ => false
  -- The current register still has its value at the recorded load.
  -- Overwriting it clears this bit even if its type stays the same.
  remembered : Local → Bool := fun _ => false
  pending : Pending := []
  -- A computed address names an already selected place. Loading a
  -- pointer value can preserve its physical alias without doing so.
  computed : Local → Bool := fun _ => false
  -- Reservation identity needs its base register, independently of a
  -- concrete byte offset. Replacing either register cancels the witness.
  reservations : Local → Option (Local × Borrow.Places.Event) := fun _ => none
  links : Local → Aliases := fun _ => untracked
  possible : Local → Option (List Value) := fun _ => none
  -- A deferred read can occupy a free scratch register. Keep it
  -- visible until its source access has been consumed.
  temporary : Local → Bool := fun _ => false
  tracing : Option Cursor := none

/-- Log the direct call independently of a particular instantiation of
    its result contract. Only storage results contribute cells. -/
def State.afterCall (q : State) (s : Statement) : State :=
  {q with deposits := match directEntry s with
    | some id => q.deposits.map fun ds => (id,none) :: ds
    | none => q.deposits}

def State.begin (q : State) (cycles : Bool) :=
  {q with deposits := if cycles then some [] else none}

def State.flush (q : State) := {q with pending := [], copied := []}

def State.discard (q : State) : State := {q with deposits := none}

def State.sources (q : State) : Sources := fun a => (q.memory.entry a).view

def start (n : Nat) : State :=
  {live := fun i => decide (i < n), original := fun i => decide (i < n)}

def startWith (n : Nat) (cursor : Option Cursor) : State :=
  {start n with tracing := cursor}

def State.finished (q : State) : Bool :=
  q.tracing.all fun c => c.next.isEmpty

def enable (bits : Local → Bool) (i : Local) : Local → Bool :=
  fun j => if j = i then true else bits j

def Link.outside (a : Local) : Link → Bool
  | .stored _ _ b _ => a != b
  | .protectedResult _ _ (some (b,name,_))
  | .captured _ _ (some (b,name,_)) | .graph _ _ (some (b,name,_)) => a != b && a != name
  | .inspected base owner _ => a != owner && a != base
  | _ => true

/-- A store invalidates any earlier observation of the overwritten home. -/
def State.forgetHome (q : State) (a : Local) :=
  {q with memory := q.memory.update a (.plain .value)
          links := fun i path => (q.links i path).filter (Link.outside a)}

def State.spillAs (q : State) (a i : Local) (o : SlotOrigin) :=
  {q.forgetHome a with filled := enable q.filled a, owner := fun b => if b = a then i else q.owner b
                       memory := q.memory.update a o}

def State.spill (q : State) (a i : Local) (o : Origin := .value) :=
  q.spillAs a i (.plain o)

def State.alias (q : State) (i : Local) : Option Alias := do
  let .address ref ← q.links i [] | none
  return ref

/-- Carry the complete projection from the allocation base. Consumers
    still establish the selected type and displacement independently. -/
def State.projectionFrom (q : State) (a : Local) (p : Place) : Place :=
  ((q.alias a).map (·.project p)).getD p

/-- Keep the allocation anchor across repeated use of a scratch
    pointer. The source name and the physical displacement are distinct. -/
def State.displaced (q : State) (a : Local) (off : Nat) (p : Place) : Alias :=
  match q.alias a with
  | some ref => ⟨ref.root,ref.offset + off,p⟩
  | none => ⟨a,off,p⟩

/-- Only the pending address of a place can cancel a dereference.
    An alias alone identifies the allocation, independently of how
    the pointer value reached this register. -/
def State.placeAlias (q : State) (i : Local) : Option Alias :=
  if q.computed i then q.alias i else none

/-- Associate a projected result with a declared payload only when
    the header is reloaded from that precise stack field. -/
def Link.inSlot (args : RegisterTypes) (a off name : Nat) (path : Path) : Link → Link
  | .projected id trail =>
    match args.contents name (if a == name then off else 0) with
    | some payload =>
      if payload == path ++ field 1 then .stored id trail a (name,payload) else .projected id trail
    | none => .projected id trail
  | link@(.protectedResult cell cap none) =>
    match args.contents name (if a == name then off else 0) with
    | some payload =>
      if payload == path ++ field 1 then .protectedResult cell cap (some (a,name,payload)) else link
    | none => link
  | ref => ref

def State.atSlot (q : State) (a off name : Nat) (sub : Path) :=
  if name == a then q.owner a == a else
    sub == [.behind] && (q.alias name).any fun ref => ref.root == a && ref.offset == off

/-- Reattach a saved displacement only when a live register names
    the same holder base. A pointer loaded from inside the holder can
    change independently of that base. -/
def State.reconnect (q : State) (args : RegisterTypes) : Link → Link
  | link@(.inputAddress i r ref) =>
    if args.nested i r = none ∧ q.links ref.root [] = some (.captured i r)
    then .address ref else link
  | link => link

/-- A moved owner keeps its holder identity. A reload can also name
    the new path when it reads from the current home or a projection
    through a live alias of that home. This label is invalidated by a
    write to the slot or replacement of the alias. The read still
    needs a proof of the exact field at this displacement. -/
def State.relocated (q : State) (args : RegisterTypes) (a name : Local) (path : Path) : Link → Link
  | .captured i r => .captured i r (do
    let (owner,pre,inner) ← args.owners.lookup r
    guard (owner == i && name != i && !pre.isEmpty && !inner.isEmpty &&
        args.roots.contains r && !inner.contains .behind)
    if name == a then
      guard (q.owner a == a && !path.contains .behind)
    else
      guard (path.head? == some .behind && !path.tail.contains .behind &&
          (q.alias name).any (·.root == a))
      -- A temporary place address cancels one physical dereference.
      -- Keep the live base and full selected path, never the scratch
      -- register that happens to hold the element address.
      if let some (base,.behind :: tail) := q.pending.lookup name then
        if q.computed name && base != name && base != i && !tail.contains .behind &&
            (q.alias base).any (·.root == a) then
          return (a,base,.behind :: tail ++ path.tail ++ inner)
    return (a,name,path ++ inner))
  | link => link

/-- Both immediate and delayed reads can recover a logical payload
    name. Require the same physical slot and declared source path. -/
def State.fromSlot (q : State) (args : RegisterTypes) (a off name : Nat) (sub : Path)
    (refs : Aliases) : Aliases := fun path =>
  if path.isEmpty then
    (refs path).map fun link =>
      if q.atSlot a off name sub then
        q.reconnect args ((q.relocated args a name sub link).inSlot args a off name sub)
      else q.relocated args a name sub link
  else refs path

def State.reloaded (q : State) (args : RegisterTypes) (a off name : Nat) (sub : Path)
    (y : Local) (trail : Trail) : Aliases :=
  q.fromSlot args a off name sub fun path => q.links y (trail ++ path)

/-- A copy preserves all nested pointer equalities. Constants have no
    register provenance. -/
def State.operandLinks (q : State) : Operand → Aliases
  | .copy i => q.links i
  | .constant .. => untracked

/-- The bit pattern of an explicit integer or boolean operand has
    a target-independent interpretation. In particular a constant
    embedded in an aggregate need not pass through a register. -/
def immediate : Ty → Nat → Option Value
  | .int k,n => some (.int k (from_bits k n))
  | .bool,n => some (.bool (eqb n 1))
  | _,_ => none

def State.productField (q : State) : Operand → Aliases
  | .copy i => q.links i
  | .constant t n => fun path => if path.isEmpty then (immediate t n).map Link.literal else none

def State.productLinks (q : State) (k : Nat) (ops : List Operand) : Aliases
  | [] => some (.variant (to_bits .u32 (.pos k)))
  | (tag,j) :: path => if k = tag then ops[j]?.bind (fun op => q.productField op path) else none

def tagLink (i : Local) : Aliases :=
  fun path => if path.isEmpty then some (.discriminant i) else none

def sameBits (k : IntTy) (v : Value) : Bool :=
  (truncated_value (.int k) v).bind as_bits == as_bits v

/-- A switch may use a cast of the observed tag. Keep its identity
    only if the cast preserves the bits for every possible input. -/
def preservesBits (v : Value) : Ty → Bool
  | .int k => sameBits k v
  | .usize => sameBits .u32 v && sameBits .u64 v
  | .isize => sameBits .i32 v && sameBits .i64 v
  | _ => false

def State.convertLinks (q : State) (x : Local) (to : Ty) : Aliases :=
  match q.links x [] with
  | some (.discriminant i) =>
    if (q.possible x).any (fun vs => vs.all fun v => preservesBits v to) then tagLink i else untracked
  | _ => untracked

def State.resultLinks (q : State) : Statement → Aliases
  | .call owner (.function id []) _ => fun path =>
    if path.isEmpty then some (.returned id owner) else some (.projected id path)
  | .assign _ (.operand op) | .assign _ (.address_of (.deref op _)) => q.operandLinks op
  | .assign _ (.function_pointer (.function id [])) => fun
    | [] => some (.functions [id])
    | _ => none
  | .assign _ (.variant_of (.copy i)) => tagLink i
  | .assign _ (.truncating_cast _ to (.copy x)) => q.convertLinks x to
  | .assign _ (.construct _ k ops) => q.productLinks k ops
  | .assign _ (.extract op k j) => fun path => q.operandLinks op ((k,j) :: path)
  | _ => untracked

/-- A return overwrites its original owner. Only the new value at the
    root can introduce a link back to that same register. -/
def Link.retained (x i : Local) (path : Trail) : Link → Bool
  | .returned _ owner _ => owner != x || (i == x && path.isEmpty)
  | ref => ref.preserves x

/-- Replacing the original result register forgets equality with that
    register. A copy still denotes the same published component.
    The weaker link cannot supply the owner's storage token. -/
def Link.afterWrite (x i : Local) (path : Trail) (link : Link) : Option Link :=
  if link.retained x i path then some link else
    match link with
    | .returned id _ trail => some (.projected id trail)
    | _ => none

/-- Invalidate every equality whose base register is overwritten,
    including equalities carried in other fields of the new value. -/
def State.install (q : State) (x : Local) (refs : Aliases) (i : Local) : Aliases :=
  fun path => (if i = x then refs path else q.links i path).bind (Link.afterWrite x i path)

def State.clearReservation (q : State) (x y : Local) :=
  if y = x then none else (q.reservations y).filter (fun r => r.1 != x)

/-- Reuse a scratch register once its previous access has been
    accounted for. A visible source assignment ends this permission. -/
def State.reusable (q : State) (x : Local) : Bool :=
  !q.live x || q.hidden x ||
    (q.temporary x && (q.reservations x).isNone &&
      q.pending.all fun p => p.1 != x && p.2.1 != x)

def State.readAt (q : State) (root : Local) (path : Path) (x : Local) :=
  {q with
    temporary := fun i => i != x && q.temporary i
    computed := fun i => i != x && q.computed i
    live := enable q.live x
    remembered := fun i => decide (i ≠ x) && q.remembered i
    copied := []
    reservations := q.clearReservation x
    links := q.install x untracked
    possible := fun i => if i = x then none else q.possible i
    original := fun i => decide (i ≠ x) && q.original i
    hidden := fun i => decide (i ≠ x) && q.hidden i
    pending := (x,root,path) :: q.pending}

def State.load (q : State) (a x : Local) := q.readAt (q.owner a) [] x

/-- The bound on a header length may come from a register, or
    from the current contents of its own initialized stack slot. -/
def State.headerFact (q : State) (i : Local) (path : Trail) : Option Link :=
  match q.memory.entry i with
  | .saved fields _ => if q.filled i then fields.lookup path <|> q.links i path else q.links i path
  | _ => q.links i path

/-- A known numeric component can supply an internal address
    calculation. The actual source access is still pending. -/
def numericUse (fact : Option Link) (i x : Local) (xs : List Borrow.Places.Event) : Bool :=
  match fact,xs with
  | some (.number ..),(_,⟨[],.copy⟩) :: (a,⟨.behind :: _,_⟩) :: _
  | some (.lower ..),(_,⟨[],.copy⟩) :: (a,⟨.behind :: _,_⟩) :: _
  | some (.lower ..),(a,⟨.behind :: _,_⟩) :: _
  | some (.number ..),(a,⟨.behind :: _,_⟩) :: _ =>
    a == i && xs.all (fun e => e.1 != x)
  | _,_ => false

def State.metadata (q : State) (i j x : Local) (k : Nat) (xs : List Borrow.Places.Event) : Bool :=
  numericUse (q.links i [(k,j)]) i x xs &&
    (q.pending.lookup i).isNone && (!q.live x || q.hidden x)

/-- A stack reload can reuse a register after a previous calculation.
    Require the exact saved component and exclude every outstanding
    use of the register or its source slot. -/
def State.savedMetadata (q : State) (i x : Local) (p : Trail) (fact : Option Link)
    (xs : List Borrow.Places.Event) : Bool :=
  numericUse fact i x xs && q.filled i && (q.reservations x).isNone &&
    q.pending.all (fun a => a.1 != i && a.1 != x && a.2.1 != x) &&
    match q.memory.entry i with
    | .saved fields _ => decide (fields.lookup p = fact)
    | _ => false

def State.record (q : State) (i : Local) (path : Trail) (link : Link) :=
  {q with links := fun j p => if j = i ∧ p = path then some link else q.links j p}

/-- An array element has an extra left step before the numbered field.
    Keep the choice uniform for entry slots and intermediate reads. -/
def isArrayValue : Concrete → Bool
  | .array_of .. => true
  | _ => false

def projectionStep (array : Bool) (k j : Nat) : Path :=
  if array then .left :: field j else List.replicate k Rattle.Typing.Side.right ++ field j

def State.rawExtract (q : State) (i j x : Local) (k : Nat := 0)
    (xs : List Borrow.Places.Event := []) (array := false) : State :=
  let name := readName q.pending i
  let next := {q with pending := q.pending.filter fun p => p.1 != i}
  let out := next.readAt name.1 (name.2 ++ projectionStep array k j) x
  {out with
    temporary := fun a => if a = x then name.1 != x && q.reusable x else q.temporary a
    hidden := if q.metadata i j x k xs then enable q.hidden x else out.hidden
    pending := if q.metadata i j x k xs then q.pending else out.pending
    links := q.install x (fun path => q.links i ((k,j) :: path))}

def values : Sources := fun _ => .value

def State.put (q : State) (x : Local) (refs := untracked) :=
  {q with
    temporary := fun i => i != x && q.temporary i
    copied := []
    computed := fun i => i != x && q.computed i
    live := enable q.live x
    remembered := fun i => decide (i ≠ x) && q.remembered i
    reservations := q.clearReservation x
    links := q.install x refs
    possible := fun i => if i = x then none else q.possible i
    original := fun i => decide (i ≠ x) && q.original i
    hidden := fun i => decide (i ≠ x) && q.hidden i
    pending := []}

/-- A temporary copy can carry a pending read to another register.
    Its source path and all pointer equalities stay with the value. -/
def State.relay (q : State) (x y : Local) (name : Local × Path) :=
  {q.put x (q.links y) with
    computed := fun i => if i = x then q.computed y else q.computed i
    pending := (x,name) :: q.pending.filter (fun e => e.1 != y)}

/-- Resolve a protected target through its original live parameter or
    the still-initialized stack home that supplied its pointer. -/
def State.contents (q : State) (args : RegisterTypes) (i root : Local) (d : Nat) (path : Path) :=
  match q.links i [],path with
  | some (.captured _ _ (some (home,owner,pre))),.behind :: tail =>
    if home == owner && pre.head? == some Rattle.Typing.Side.behind && q.live owner && !q.hidden owner &&
        args.contents owner 0 == some pre && (q.alias owner).isSome then (owner,pre ++ tail)
    else if (args.contents root d).isSome && home == owner && q.filled home && q.owner home == owner then
      (owner,pre ++ tail)
    else (i,path)
  | _,.behind :: tail =>
    match args.contents root d with
    | some pre => if pre.contains .behind && q.live root && q.original root then (root,pre ++ tail) else (i,path)
    | none => (i,path)
  | _,_ => (i,path)

/-- Only a direct use of the protected pointer can take the logical
    name of its owner. An alias has its own binding in the trace. -/
def State.protectedName (q : State) (args : RegisterTypes)
    (i name root : Local) (d : Nat) (path : Path) :=
  if i = name then q.contents args i root d path else (name,path)

/-- Split outstanding source reads by the operand list that will consume them.
    A later argument can be loaded before constructing an earlier temporary. -/
def usesRegister (ops : List Operand) (i : Local) : Bool :=
  ops.any fun
    | .copy j => i == j
    | _ => false

def State.consumed (q : State) (ops : List Operand) : Pending :=
  q.pending.filter fun p => usesRegister ops p.1

def State.waiting (q : State) (ops : List Operand) : Pending :=
  q.pending.filter fun p => !usesRegister ops p.1

def State.prepare (q : State) (x : Local) (waiting : Pending := []) (refs := untracked)
    (copied : List Local := []) :=
  {q with
    temporary := fun i => i != x && q.temporary i
    copied := copied.filter (· != x)
    computed := fun i => i != x && q.computed i
    live := enable q.live x
    remembered := fun i => decide (i ≠ x) && q.remembered i
    reservations := q.clearReservation x
    links := q.install x refs
    possible := fun i => if i = x then none else q.possible i
    hidden := enable q.hidden x
    pending := waiting
    original := fun i => decide (i ≠ x) && q.original i}

/-- Keep the reads used to compute a pure temporary until the address
    consumes them. Calls cannot carry observations to later expressions. -/
def State.copies (q : State) (stmt : Statement) (reads : List Borrow.Places.Event) :=
  match stmt with
  | .assign _ (.binary ..) =>
    (reads.filterMap fun (e : Borrow.Places.Event) => match e with
      | (i,⟨[],.copy⟩) => if (q.pending.lookup i).isNone then some i else none
      | _ => none) ++ q.copied
  | _ => []

def State.point (q : State) (x : Local) (ref : Alias) : State :=
  q.put x (addressLink ref)

/-- Only an earlier shared issue of the same key and path can account
    for an activation at a call. The separate origin derivation checks
    the reservation and all intervening accesses. -/
def State.issue (q : State) (x : Local) (ref : Alias)
    (i : Local) (path : Path) (a : Borrow.Access) : State :=
  {q.point x ref with
    reservations := fun y =>
      if y = x then match a with
        | .share k => if ref.root = x then none else some (ref.root,i,⟨path,.lend k⟩)
        | _ => none
      else q.clearReservation x y}

def State.activation (q : State) (stmt : Statement) (e : Borrow.Places.Event) : Option Local := do
  let .call _ _ ops := stmt | none
  let .lend _ := e.2.action | none
  ops.findSome? fun op => do
    let .copy x := op | none
    guard ((q.reservations x).map Prod.snd == some e && q.live x && !q.hidden x)
    return x

def State.activate (q : State) (x : Local) : State :=
  {q with reservations := fun i => if i = x then none else q.reservations i}

/-- A temporary computed address carries the source name of the
    eventual access. An operand, load or reborrow must consume it. -/
def State.hold (q : State) (i : Local) (path : Path) (x : Local) (ref : Alias)
    (p : Place) : State :=
  let next := match p with
    | .further (.deref (.copy cursor) _) _ =>
      {q with pending := q.pending.filter fun item => item.1 != cursor}
    | .deref (.copy y) _ =>
      -- Re-forming a computed address carries the same outstanding
      -- access to x. A pending load still owes a separate read.
      if q.computed y && q.pending == [(y,i,path)] then {q with pending := []} else q
    | _ => q
  {q.readAt i path x with
    computed := enable q.computed x
    pending := (x,i,path) :: next.pending
    links := q.install x (addressLink ref)}

/-- Only an exact index or an exact difference from this header's
    length can identify an element across two separate selections. -/
def State.regionPosition (q : State) (i idx : Local) (r : RegionView) : Option ElementPosition :=
  if r.tags.isEmpty then none else
  match q.links idx [] with
  | some (.number _ j) => some (.front j)
  | some (.distance a trail _ (.exact d)) =>
    if a = i ∧ trail = r.length then some (.back d) else none
  | _ => none

/-- The address of an element can be tracked without a fixed byte offset.
    A later dereference still has to consume the original source event. -/
def State.cursor (q : State) (x i : Local) (r : RegionView) (k : IntTy) (stride : Nat)
    (path : Path := [.behind,.left]) (pos : Option ElementPosition := none) :=
  {q.readAt i path x with
    computed := enable q.computed x
    pending := [(x,i,path)]
    links := q.install x (elementLink i r k stride pos)}

/-- A pending computed address still names its place after forgetting
    the byte offset. Accesses that need that offset require a separate
    alias or element proof. -/
def State.pointsIntoPlace (q : State) (x : Local) : Bool := q.computed x

end Rust.Storage.Linear
