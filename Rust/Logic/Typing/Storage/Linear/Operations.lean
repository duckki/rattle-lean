-- Local: Supporting premises for the linear instruction rules.
module

public import Rust.Logic.Typing.Storage.Linear.Cleanup
public import Rust.Logic.Typing.Storage.Linear.Edges

@[expose] public section
namespace Rust.Storage.Linear
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.References Rust.Transfers Rust.Borrow.Places

variable {D : Declarations}

/-- The metadata in a wide pointer is a length or a vtable address.
    Exposing the data address does not change this metadata. -/
def headerTypes (F : Frame D) (x y : Local) (borrow : Bool) : Bool :=
  match (local_type F y).bind (variants_of D), (local_type F x).bind (variants_of D) with
  | some [[.scalar .non_null,t]],some [[p,u]] =>
    decide (p = (if borrow then .scalar .non_null else .scalar .raw_pointer) ∧
      t = u ∧ (t = .scalar .non_null ∨ t = .scalar (.int (unsigned_word D.target))))
  | _,_ => false

def exposesAddress (F : Frame D) (x y : Local) := headerTypes F x y false

/-- Check a reservation immediately activated by the first call after
    writing the reference. Longer-lived reservations use the state. -/
def activationTail (ref i : Local) (path : Path) (action : Borrow.Access) (code : Body)
    (xs : List Borrow.Places.Event) : List Borrow.Places.Event :=
  match action,code,xs with
  | .share k,.seq (.call _ _ ops) _,w :: (j,⟨p,.lend key⟩) :: tail =>
    if w == (ref,⟨[],.write⟩) && i == j && path == p && k == key && ops.contains (.copy ref)
    then w :: tail else xs
  | _,_,_ => xs

/-- Expanding a reborrow through a materialized wide pointer consumes
    its two register components. The loan itself belongs to the original
    payload, even when the temporary's read was folded into the loan. -/
def unpackSteps (src : Local × Path) (x : Local) (code : Body)
    (xs : List Borrow.Places.Event) : Option (Local × List Borrow.Places.Event) := do
  let .seq (.assign metadata (.extract (.copy fromMeta) 0 1))
      (.seq (.assign data (.extract (.copy fromData) 0 0))
      (.seq (.assign ref (.construct _ 0 [.copy addr,.copy info])) after)) := code | none
  guard (fromMeta == x && fromData == x && metadata != x && metadata != data && data != x &&
    addr == data && info == metadata)
  let (d,⟨[],.write⟩) :: rest := xs | none
  guard (d == x && src.1 != x)
  let more := match rest with
    | (j,⟨[],.copy⟩) :: tail => if j == x then tail else rest
    | _ => rest
  let (i,⟨path,action⟩) :: tail := more | none
  guard (loan action && i == src.1 && path == src.2 ++ field 1)
  return (ref,(x,⟨[],.write⟩) :: (x,⟨field 0,.copy⟩) :: (x,⟨field 1,.copy⟩) ::
    activationTail ref i path action after tail)

def unpackLoan (F : Frame D) (src : Local × Path) (x : Local) (code : Body)
    (xs : List Borrow.Places.Event) : Option (List Borrow.Places.Event) := do
  let (ref,events) ← unpackSteps src x code xs
  guard (exposesAddress F x ref)
  return events

def nonzeroAt (path : Trail) : Aliases :=
  fun p => if p = path then some .nonzero else none

def NonzeroAt (path : Trail) (v : Value) :=
  ∃ p : Pointer, follow (some v) path = some (.ptr p) ∧ p.address ≠ 0

/-- A value action returns immediately or offers an internal choice.
    Every alternative must be defined and satisfy the same postcondition.
    Calls and effects require their separate contracts. -/
inductive AllValues (valid : Value → Prop) : Option Denotation.Action → Prop where
  | single {v} : valid v → AllValues valid (gives v)
  | choice {arity : Trees.Arity} (values : Trees.Choice arity → Value) :
      (∀ i, valid (values i)) →
      AllValues valid (some (.choose arity fun i => some (values i)))

def valueLinks : Option Trail → Aliases
  | none => untracked
  | some path => nonzeroAt path

def ValuePost (D : Declarations) (c : Concrete) (fact : Option Trail) (v : Value) :=
  HasType D c v ∧ ∀ p ∈ fact, NonzeroAt p v

/-- Operands are checked for a visible write and a compiler temporary
    alike. A temporary preserves unrelated pending reads. -/
inductive ValueWrite (q : State) (x : Local) (ops : List Operand) (fact : Option Trail) :
    Pending → List Borrow.Places.Event → State → List Borrow.Places.Event → Prop where
  | register {xs} : ValueWrite q x ops fact q.pending ((x,⟨[],.write⟩) :: xs)
      (q.put x (valueLinks fact)) xs
  | scratch {xs} : q.reusable x = true → (∀ e ∈ xs, e.1 ≠ x) →
      ValueWrite q x ops fact (q.consumed ops) xs (q.prepare x (q.waiting ops) (valueLinks fact)) xs

/-- Both extraction orders must reconstruct the data and metadata
    of the same header in declaration order. Neither scratch register
    may overwrite the source, the result or the other component. -/
def headerCopy (first src dst : Local) (code : Body) (j := 0) : Bool :=
  match code with
  | .seq (.assign second (.extract (.copy i) 0 k))
      (.seq (.assign out (.construct _ 0 [.copy addr,.copy info])) _) =>
    src == i && dst == out && first != second && first != src && second != src &&
      first != dst && second != dst &&
      ((j == 0 && k == 1 && first == addr && second == info) ||
       (j == 1 && k == 0 && first == info && second == addr))
  | _ => false

def headerEvent (src : Local × Path) (a : Borrow.Access) : Borrow.Places.Event :=
  (src.1,⟨if loan a then src.2 ++ [.behind] else src.2,a⟩)

/-- A reborrow of a transparent tail reads the same header and
    protects the entire referent. The more precise first path is
    retained for the origins of references in the selected field. -/
def headerAccess (src : Local × Path) (a : Borrow.Access)
    (event : Borrow.Places.Event) (extra : List Borrow.Places.Event) : Bool :=
  if extra.isEmpty then event == headerEvent src a else
    let whole := headerEvent src a
    let suffix := event.2.path.drop whole.2.path.length
    (a matches .share _) && extra == [whole] &&
      event.1 == src.1 && event.2.action == a && whole.2.path.isPrefixOf event.2.path &&
      !suffix.isEmpty && suffix == (List.replicate (suffix.length / 2) (field 0)).flatten

def headerReads (src : Local × Path) (xs : List Borrow.Places.Event) :=
  (src.1,⟨src.2 ++ field 0,.copy⟩) :: (src.1,⟨src.2 ++ field 1,.copy⟩) :: xs

/-- Observing a tag or data address does not transfer ownership of the
    payload. The representation change must separately type check. -/
inductive Inspection (F : Frame D) (x y : Local) (src : Local × Path) (code : Body) :
    Rvalue → Borrow.Places.Event → List Borrow.Places.Event → List Borrow.Places.Event → Prop where
  | tag {xs} : Inspection F x y src code (.variant_of (.copy y)) (accessEvent src .inspect)
      xs (accessEvent src .copy :: xs)
  | pointer {path xs a} : (a = .inspect ∨ a = .header) →
      local_type F x = some (.scalar .raw_pointer) →
      (local_type F y = some (.scalar .raw_pointer) ∨ local_type F y = some (.scalar .non_null)) →
      (path = src.2 ∨ path = src.2 ++ field 0) →
      Inspection F x y src code (.operand (.copy y)) (src.1,⟨path,a⟩)
        xs (accessEvent src .copy :: xs)
  | address {a b xs ys} : exposesAddress F x y = true → unpackLoan F src x code xs = some ys →
      Inspection F x y src code (.intrinsic (.transmute a b) [.copy y])
        (src.1,⟨src.2 ++ field 0,.inspect⟩) xs (accessEvent src .copy :: ys)
  | header {dst xs a j event extra} : (a = .inspect ∨ a = .header ∨ loan a = true) →
      headerTypes F dst y (loan a) = true → headerCopy x y dst code j = true →
      headerAccess src a event extra = true →
      Inspection F x y src code (.extract (.copy y) 0 j) event
        (extra ++ (dst,⟨[],.write⟩) :: xs) (headerReads src ((dst,⟨[],.write⟩) :: xs))

/-- Forming a reference issues a loan at the selected path. A raw address
    observes the pointer crossed on the way to that path, or just uses the
    physical address of a stack home. Neither raw form reads the pointee. -/
inductive AddressUse (homes : List Local) (q : State) (base i : Local) (path : Path) :
    Concrete → Borrow.Access → List Borrow.Places.Event → Prop where
  | reference {a} : loan a →
      AddressUse homes q base i path (.scalar .non_null) a [(i,⟨path,a⟩)]
  | pointer {pre a} : (a = .inspect ∨ a = .copy) →
      (pre ++ [.behind]).isPrefixOf path = true →
      AddressUse homes q base i path (.scalar .raw_pointer) a [(i,⟨pre,a⟩)]
  | stack : base ∈ homes → q.owner base = i →
      AddressUse homes q base i path (.scalar .raw_pointer) .inspect []

/-- One address assignment can borrow a sequence of array elements.
    The byte displacement and the result type determine its exact
    extent. The trace must protect every element under the same key. -/
inductive LoanUse (F : Frame D) (homes : List Local) (q : State) (ref : Alias)
    (place : Place) (i : Local) (path : Path) :
    Concrete → Borrow.Access → List Borrow.Places.Event → Prop where
  | single {c action reads} : AddressUse homes q ref.root i path c action reads →
      LoanUse F homes q ref place i path c action reads
  | interval {ptr t elem count first len base action origin} :
      place = .deref (.copy ptr) t → q.placeAlias ptr = some ⟨ref.root,ref.offset,origin⟩ →
      q.pending = [(ptr,i,path)] →
      Location F q (homes.contains ref.root) origin ref.root base i path (.array_of elem count) →
      concrete (context_for F) t = some (.array_of elem len) →
      ref.offset = base + first * (layout_for D elem).size →
      0 < len → first + len ≤ count → loan action →
      LoanUse F homes q ref place i path (.scalar .non_null) action
        (elementAccesses i path first len action)

/-- A permitted abort cannot read the updated storage or return it to
    a caller. The operation still has to be part of the effect contract. -/
def abortsImmediately (imports : RegisterTypes) : Body → Bool
  | .seq (.abort kind) _ => imports.effects (.abort kind)
  | _ => false

/-- A single data-bearing variant can implement a logical slot.
    No write to that slot can overwrite a sibling field. -/
def singlePayload (D : Declarations) (c : Concrete) (tag : Nat) : Bool :=
  (variants_of D c).any fun vs =>
    vs[tag]?.any (fun fields => fields.length == 1) && (vs.eraseIdx tag).all List.isEmpty

/-- A reload can use a direct projection or materialize a pointer to
    that projection. Computing the address may not overwrite the stored
    register or refer to bytes outside the same allocation. -/
inductive ReloadPath (F : Frame D) (homes : Homes) (q : State) (a y off : Nat) (child : Concrete) :
    Place → Local → Path → State → List Borrow.Places.Event → (Body → Body) → Prop where
  | direct {p i path} :
      Location F q true p a off i path child →
      ReloadPath F homes q a y off child p i path q [] id
  | borrow {p path j ty mode parent} :
      (a,a,parent) ∈ homes → Projection F a p (.behind :: path) child off →
      off + (layout_for D child).size ≤ (layout_for D parent).size →
      q.filled a → q.pending = [] → loan mode → j ≠ y → Preserves homes j →
      local_type F j = some (.scalar .non_null) → concrete (context_for F) ty = some child →
      ReloadPath F homes q a y off child (.deref (.copy j) ty) j [.behind]
        (q.issue j ⟨a,off,p⟩ (q.owner a) path mode)
        [(q.owner a,⟨path,mode⟩),(j,⟨[],.write⟩)]
        (fun tail => .assign j (.address_of p) ⨾ tail)

/-- A projected read recovers the facts at the corresponding suffixes
    of the stored value. No other component can borrow their evidence. -/
def SavedLinks.atPart (xs : SavedLinks) (trail : Trail) : Aliases :=
  fun path => xs.lookup (trail ++ path)

/-- A location with a separate entry in the saved origins map. Guarded
    fields use their own keys and require evidence of initialization. -/
inductive SavedSite (F : Frame D) (args : RegisterTypes) (hs : Homes) (q : State) :
    Bool → Local → Concrete → Place → Nat → Local → Path → Concrete → Origin → Prop where
  | home {named a parent place off i path c} :
      (a,a,parent) ∈ hs → q.filled a = true → Location F q true place a off i path c →
      SavedSite F args hs q named a parent place off i path c (q.sources a)
  | guarded {i a p name path off c} {g : VariantCell} {x : VariantPayload} :
      q.links i [] = some (.captured a g.holder) → args.nested a g.holder = none →
      g ∈ args.variants → x ∈ g.payloads → args.cap g.holder = true → q.filled x.key = true →
      Location F q false p i (x.offset + off) name path c →
      SavedSite F args hs q false x.key x.ty p off name path c (.tags (q.payloadView x).tags)

/-- Both an initialization and an interior update rebuild the same
    tagged field. Only a whole store can supply new saved components.
    A partial write requires a prior tag and a replacement proof that
    the enclosing representation still has that tag afterwards. -/
inductive PayloadStore (F : Frame D) (hs : Homes) (q : State) (x : VariantPayload)
    (src : Operand) : Nat → Concrete → SavedLinks → Prop where
  | whole {fields} :
      (fields = [] ∨ ∃ j, src = .copy j ∧ q.records j fields hs) →
      (∀ l v, q.Facts l → Denotation.read (context_for F) l src = some v →
        HasType D x.ty v → ∃ fields, v = .aggregate x.ty x.tag fields) →
      Write.RoundTrip (layout_for D x.ty) →
      PayloadStore F hs q x src 0 x.ty fields
  | component {off c} :
      q.filled x.key = true →
      WritablePart D x.ty off c (.selected x.tag) (StillSelected D x.ty x.tag) →
      Storable D c → PayloadStore F hs q x src off c []

/-- An empty snapshot discards earlier information for this payload. -/
def savedPayload (tag : Nat) (fields : SavedLinks) : SlotOrigin :=
  if fields.isEmpty then .plain .value else .saved fields [([],tag)]

def State.setPayload (q : State) (key : Local) (tag : Nat) (fields : SavedLinks) : State :=
  {q.flush with filled := enable q.filled key
                memory := q.memory.update key (savedPayload tag fields)}

/-- Every descendant of a saved argument is equal to the corresponding
    descendant of the live argument. A write to either location must
    invalidate the evidence for a future reload. -/
def argumentLinks (i : Local) (trail : Trail) : Aliases :=
  fun path => some (.same i (trail ++ path))

def repeatedLink (i : Local) : Aliases
  | [] => some (.same i [])
  | _ => none

/-- Keep the value of a whole stack read in the register that received
    it. Subsequent reads can use this equality only while the slot has
    this exact observation and the register has not been overwritten. -/
def State.rememberRead (q : State) (a x : Local) (pending : Pending) :=
  { (q.put x).record x [] (.same x []) with
    memory := q.memory.update a (.saved [([],.same x [])])
    pending
    remembered := enable q.remembered x }

inductive Recovery (D : Declarations) (args : RegisterTypes) (hs : Homes) (q : State)
    (a : Local) (parent : Concrete) (off : Nat) (src : Origin) : Concrete → Aliases → Prop where
  | repeated {r} : q.memory.entry a = .saved [([],.same r [])] →
      q.remembered r = true → q.live r = true → off = 0 →
      Recovery D args hs q a parent off src parent (repeatedLink r)
  | original {r} : PartOf D parent (q.sources a) off (.scalar .non_null) (.root r) →
      r ∈ args.roots → q.live r = true → q.original r = true →
      Recovery D args hs q a parent off src (.scalar .non_null) (addressLink (identityAddress r))
  | component {fields marks trail c} : q.memory.entry a = .saved fields marks →
      (∀ item ∈ fields, item.2.fixed hs = true) →
      PartOf D parent src off c .value → ExactPartFrom D parent src off c trail →
      Recovery D args hs q a parent off src c (fields.atPart trail)
  | argument {fields marks trail c i} : q.memory.entry a = .saved fields marks →
      ([],.parameter i true) ∈ fields → q.links i [] = some (.parameter i true) →
      PartOf D parent src off c .value → ExactPartFrom D parent src off c trail →
      Recovery D args hs q a parent off src c (argumentLinks i trail)

/-- The decoded type determines the memory operation. The receiving
    register may require a different pointer representation. Restoring
    a non-null type needs evidence about this exact saved value. -/
inductive RestoreType (args : RegisterTypes) (refs : Aliases) : Concrete → Concrete → Prop where
  | same {t} : RestoreType args refs t t
  | erase : RestoreType args refs (.scalar .non_null) (.scalar .raw_pointer)
  | nonzero : refs [] = some .nonzero →
      RestoreType args refs (.scalar .raw_pointer) (.scalar .non_null)
  | captured {a d source cap t} :
      refs [] = some (.captured a d source) → args.nested a d = some (cap,t) →
      RestoreType args refs (.scalar .raw_pointer) (.scalar .non_null)
  | allocation {id trail c path bounded} : refs [] = some (.projected id trail) →
      args.returns ⟨id,[]⟩ = .storage c path trail true bounded →
      RestoreType args refs (.scalar .raw_pointer) (.scalar .non_null)
  | published {cell cap source} :
      refs [] = some (.protectedResult cell cap source) →
      RestoreType args refs (.scalar .raw_pointer) (.scalar .non_null)

/-- Pure observations of a decoded value. A case split cannot supply an
    address, publication or permission from an external holder. -/
def Link.describes (value : Option Value) : Link → Prop
  | .literal v => value = some v
  | .lower k m => ∃ n, m ≤ n ∧ value = some (.int k (.pos n))
  | .upper k m => ∃ n, n ≤ m ∧ value = some (.int k (.pos n))
  | .excludes vs => ∀ v ∈ vs, value ≠ some v
  | .nonzero => ∃ p, value = some (.ptr p) ∧ p.address ≠ 0
  | .functions ids => ∃ id ∈ ids, value.bind as_callee = some ⟨id,[]⟩
  | .variant bits => ∃ c k fs, value = some (.aggregate c k fs) ∧ to_bits .u32 (.pos k) = bits
  | _ => False

def SavedLinks.Cover (D : Declarations) (c : Concrete) (groups : List SavedLinks) :=
  ∀ v, HasType D c v → ∃ fields ∈ groups,
    ∀ item ∈ fields, Link.describes (follow (some v) item.1) item.2

/-- A reference in a register or stack slot can name an owner's
    payload. Check both the reference and the protected header. The
    caller of this check also proves the exact projection at the
    saved displacement, including every active variant. -/
def State.borrowedHeader (q : State) (args : RegisterTypes) (homes : List Local)
    (i : Local) (path : Path) (label : Local × Path) : Option (Alias × Trail) := do
  let .behind :: tail := path | none
  let (j,access) := label
  -- A displacement recorded by a prior reload is immaterial here. The
  -- original holder and the saved address are checked independently.
  let .captured a r _ ← q.links i [] | none
  let (root,pre,inner) ← args.owners.lookup r
  guard (a == root && args.roots.contains r && q.holdsOwner homes a r pre)
  guard (q.live i && !q.hidden i && q.pending.isEmpty)
  let ref ← if homes.contains j then do
    guard (q.owner j == j && q.filled j)
    let .address ref ← (q.memory.entry j).fields.lookup [] | none
    pure ref
  else do
    guard (q.live j && !q.hidden j)
    q.alias j
  guard (homes.contains ref.root && q.filled ref.root && q.owner ref.root == a)
  guard (args.contents j 0 == some (.behind :: inner) && access == .behind :: (inner ++ tail))
  let (trail,_) ← (q.memory.entry ref.root).fields.find? fun (p,v) =>
    componentPath p == pre && decide (v = .captured a r)
  return (ref,trail)

/-- Resolve a loan under its physical pointer, published payload, or
    a saved reference to that same header. -/
def LoanName (D : Declarations) (args : RegisterTypes) (homes : Homes) (q : State)
    (i : Local) (path : Path) (label : Local × Path) : Prop :=
  (label = (i,path) ∨ label = q.publishedName args i i path) ∨
    ∃ ref trail parent,
      q.borrowedHeader args (homes.map Prod.fst) i path label = some (ref,trail) ∧
      (ref.root,ref.root,parent) ∈ homes ∧
      ExactPartFrom D parent (q.sources ref.root) ref.offset (.scalar .non_null) trail

/-- A saved variant constrains a fresh observation only at the
    very same component. Compare the stored bits so a narrower
    representation never implies an unproved bound on the index. -/
def SlotOrigin.admits (o : SlotOrigin) (k : Nat) (trail : Trail) : Bool :=
  admitsTag k o.view trail && o.fields.all fun (path,link) =>
    match link with
    | .variant bits => path != trail || to_bits .u32 (.pos k) == bits
    | _ => true

/-- Observing a tag and retaining a component through a separate
    control-flow analysis can make a proposed entry state impossible.
    Compare only facts about the same trail of the same live value. -/
def SlotOrigin.consistent (o : SlotOrigin) : Bool :=
  o.view.observations.all fun (trail,k) => o.admits k trail

/-- Keep prior observations of the same storage as long as the value
    is unchanged. The ordinary store and expiration rules reset them. -/
def State.observeFields (q : State) (a : Local) (xs : SavedLinks) : State :=
  {q with memory :=
    q.memory.update a (.saved (xs ++ (q.memory.entry a).fields) (q.sources a).observations)}

/-- Values required by the register state or by the independently
    declared footprint. A pointer alone gives no evidence of a value. -/
inductive RequiredValue (F : Frame D) (args : RegisterTypes) (q : State) : Concrete → Prop where
  | register {i c} : q.live i = true → local_type F i = some c → RequiredValue F args q c
  | cell {i off c} : (off,c) ∈ args.cellsAt i → RequiredValue F args q c

/-- A test may inspect a scalar inside a value being consumed. The
    ordinary branch rule checks the type and actual operand. -/
def decisionRegister : Statement → Option Local
  | .cond (.copy x) .. | .switch (.copy x) .. => some x
  | _ => none

/-- A decision can use a loaded scalar or a discriminant read in
    place. The instruction proof still checks the type and location. -/
inductive DecisionRead (q : State) (i : Local) (path : Path) : Body → Borrow.Access → Prop where
  | scalar {stmt x tail} : decisionRegister stmt = some x → q.pending = [(x,i,path)] →
      DecisionRead q i path (stmt ⨾ tail) .copy
  | tag {x p arms tail} : q.pending = [] →
      DecisionRead q i path (.assign x (.variant_at p) ⨾ .switch (.copy x) arms ⨾ tail) .inspect

/-- A decomposition of a wide pointer must read the address and
    metadata from one initialized header, in their actual positions.
    A loan exposes a non-null result. Its validity still needs the
    separate typing proofs for both loads and the constructor. -/
def rebuildHeader (D : Declarations) (src dst : Concrete) (mode : Borrow.Access) : Bool :=
  match variants_of D src,variants_of D dst with
  | some [[p,t]],some [[r,u]] =>
    decide ((p = .scalar .non_null ∨ p = .scalar .raw_pointer) ∧ t = u ∧
      (t = .scalar .non_null ∨ t = .scalar (.int (unsigned_word D.target))) ∧
      ((mode = .copy ∧ p = r) ∨ (loan mode = true ∧ r = .scalar .non_null) ∨
       ((mode = .inspect ∨ mode = .header) ∧ p = .scalar .non_null ∧ r = .scalar .raw_pointer)))
  | _,_ => false

/-- A whole-place copy can be waiting in a scratch register. Do not
    reorder reads through a pending address or another projection. -/
def State.copyInput (q : State) (i : Local) : Option Local :=
  match q.pending with
  | [] => some i
  | [(x,a,[])] => if i == a && !q.computed x then some x else none
  | _ => none

/-- A single transfer can account for disjoint moves or for control
    decisions made before consuming a subobject. The observation cannot
    cross a second pointer or replace the original transfer. -/
inductive Expansion (F : Frame D) (imports : RegisterTypes) (homes : Homes) (q : State) :
    Body → List Borrow.Places.Event → List Borrow.Places.Event → Prop where
  /-- Independent whole-place copies can be evaluated in either order
      when one is an operand of a pure scratch calculation. Both reads
      remain in the trace. No move, loan or field access may commute. -/
  | copies {x a b i rv ops xs tail}
    : pureOperands rv = some ops → usesRegister ops a = false → usesRegister ops i = true →
      q.copyInput b = some i → q.live a = true → q.live i = true → q.hidden a = false → q.hidden i = false →
      a ≠ b → x ≠ a → x ≠ b → x ≠ i → q.reusable x = true → (∀ e ∈ xs, e.1 ≠ x) →
      Expansion F imports homes q (.assign x rv ⨾ tail)
        ((a,⟨[],.copy⟩) :: (b,⟨[],.copy⟩) :: xs)
        ((b,⟨[],.copy⟩) :: (a,⟨[],.copy⟩) :: xs)
  | rebuild {x a b owner src dst t mode xs tail}
    : Resident F homes q owner src .value → concrete (context_for F) t = some dst →
      rebuildHeader D src dst mode = true →
      q.pending.lookup a = some (owner,field 0) → q.pending.lookup b = some (owner,field 1) →
      q.hidden a = false → q.hidden b = false →
      Expansion F imports homes q (.assign x (.construct t 0 [.copy a,.copy b]) ⨾ tail)
        (headerEvent (owner,[]) mode :: xs) (headerReads (owner,[]) xs)
  /-- A trivial drop may leave just an address read and a move. Tie
      both to the very same mutable publication, with every intervening
      variant resolved using the tags guaranteed for this cell. -/
  | published {i cell src root path sub xs code}
    : q.pending = [] → q.live i = true → q.hidden i = false →
      (local_type F i = some (.scalar .raw_pointer) ∨ local_type F i = some (.scalar .non_null)) →
      q.links i [] = some (.protectedResult cell true src) →
      q.storedName i sub = some (root,path) → .behind ∉ path →
      ComponentAt D cell.ty (.tags cell.tags) sub →
      Expansion F imports homes q code ((i,⟨[],.copy⟩) :: (root,⟨path,.move⟩) :: xs) xs
  | parts {i c src pre parts xs code}
    : Resident F homes q i c src → MoveParts D c pre parts src → q.pending = [] →
      Expansion F imports homes q code ((i,⟨pre,.move⟩) :: xs) (partMoves i parts ++ xs)
  | observe {code i read pre path a xs}
    : DecisionRead q i path code read →
      (a = .move ∨ a = .destroy) → Cleanup F imports homes q (i,⟨pre,a⟩) →
      pre <+: path → Rattle.Typing.Side.behind ∉ path.drop pre.length →
      Expansion F imports homes q code ((i,⟨pre,a⟩) :: xs)
        ((i,⟨path,read⟩) :: (i,⟨pre,a⟩) :: xs)

/-- Every required observation must be attached to the operand at
    the actual call site, including its entire projection trail. -/
def State.checkTags (q : State) (ops : List Operand) (tests : ArgumentTags) : Bool :=
  tests.all fun (index,path,bits) =>
    match ops[index]? with
    | some (.copy i) => decide (q.links i path = some (.variant bits))
    | _ => false

/-- A reported outcome can keep a provider's payload facts only for
    a statically identified call. Other calls retain the payload type. -/
def outcomeLinks (callee : FunctionRef) (owner : Option Local) : Aliases :=
  match callee with
  | .function id [] => successLinks id owner
  | _ => untracked

/-- Register predictions may use either local computation or an exact
    result promised by a direct provider. This choice is made before
    deciding whether the destination is a register or a stack home. -/
inductive Prediction (F : Frame D) (imports : RegisterTypes) (q : State) (x : Local)
    (stmt : Statement) (ops : List Operand) (params : List Concrete) : Results → Prop where
  | localResult {options} : Predicts F q x stmt ops params options →
      Prediction F imports q x stmt ops params options
  | provider {id options} : stmt = .call x (.function id []) ops →
      (∀ l vs c v, q.Facts l →
        Language.traverse (Denotation.read (context_for F) l) ops = some vs →
        (imports.returns ⟨id,[]⟩).Holds D c vs v → admits options v) →
      Prediction F imports q x stmt ops params options
  /-- Reuse a provider's exact observation in any later pure operation.
      The register must still denote the published component. -/
  | usingValue {i id path c v options} :
      Publication q i id path → local_type F i = some c →
      imports.returns ⟨id,[]⟩ = .observed (.exactValue v) path →
      Predicts F (q.note i (some [v])) x stmt ops params options →
      Prediction F imports q x stmt ops params options

  /-- The only dynamic result of a storage provider anchors both offsets. -/
  | allocationEquality {op a b id left right cell path nz bounded}
    : stmt = .assign x (.binary op .raw_pointer (.copy a) (.copy b))
      → ops = [.copy a,.copy b] → (op = .eq ∨ op = .ne) → UniqueDeposit q id
      → imports.returns ⟨id,[]⟩ = .storage cell path [] nz bounded
      → PublishedAddress F q a id [] left → PublishedAddress F q b id [] right
      → Prediction F imports q x stmt ops params
          (some
            [.bool (if op = .eq then decide (left = right) else decide (left ≠ right))])
/-- A hidden assignment either preserves the current row or consumes
    a dispatcher jump. Changing rows requires the exact label, a listed
    successor and an exhausted trace. The assignment itself must be
    checked and executed before the successor can use its events. -/
inductive TraceStep (q : State) :
    Statement → List Borrow.Places.Event → Option Cursor → List Borrow.Places.Event → Prop where
  | same {stmt xs} : TraceStep q stmt xs q.tracing xs
  | advance {current j xs js k}
    : q.tracing = some current → j ∈ current.next → current.arm j = k →
      current.rows j = some (xs,js) → q.pending = [] → k < 2 ^ 32 →
      q.live current.pc = true → q.hidden current.pc = true →
      TraceStep q (toBlock current.pc k) [] (some {current with next := js}) xs

/-- The two outcomes of a reported call consume the ordered pair of
    synthetic rows. A dispatcher with a fixed invariant transfers via
    the selected row. In a finite derivation, the original table stays
    fixed and each continuation can only follow its own successors. -/
inductive ReportRows (edge : Edge) (cursor : Option Cursor)
    (normal unwind : List Borrow.Places.Event) :
    Edge → Edge → Option Cursor → Option Cursor → Prop where
  | exits {a b} : edge.exits = [(a,normal),(b,unwind)] →
      ReportRows edge cursor normal unwind (edge.after a) (edge.after b) cursor cursor
  | traced {current a b js ks}
    : edge.exits = [] → cursor = some current → current.next = [a,b] → a ≠ b →
      current.rows a = some (normal,js) → current.rows b = some (unwind,ks) →
      ReportRows edge cursor normal unwind edge edge
        (some {current with next := js}) (some {current with next := ks})

/-- A sequence that only reads the selected referent. The origin
    describes the actual bytes for the duration of the sequence.
    A switch can continue only along a uniquely determined arm.
    No call, store or replacement of the base pointer can intervene. -/
inductive ReadPrefix (F : Frame D) (homes : Homes) (i : Local) (parent : Concrete) (o : Origin) :
    State → List Borrow.Places.Event → Body → State → List Borrow.Places.Event → Body → Prop where
  | done {q xs b} : ReadPrefix F homes i parent o q xs b q xs b
  | load {q p path c off x pending raw xs tail out ys rest}
    : Projection F i p (.behind :: path) c off → PartOf D parent o off c .value →
      x ≠ i → Preserves homes x → q.pending.lookup x = none →
      local_type F x = some c → HasLayout D c →
      LoadUse F c q i (.behind :: path) x pending raw xs →
      ReadPrefix F homes i parent o {q.put x with pending} xs tail out ys rest →
      ReadPrefix F homes i parent o q raw (.assign x (.load p) ⨾ tail) out ys rest
  | choose {q x reads xs kind k arms tail out ys rest}
    : Operands F q.live q.hidden q.pending [.scalar (.int kind)] [.copy x] reads →
      (∀ bits, q.selects x bits → bits = k) →
      ReadPrefix F homes i parent o (q.chosen x k) xs
        (Denotation.append (blockAt k arms) tail) out ys rest →
      ReadPrefix F homes i parent o q (reads ++ xs) (.switch (.copy x) arms ⨾ tail) out ys rest

/-- A protected input or a publication can supply a complete cell.
    Record the pointer used in the trace as well as the referent type. -/
inductive WholeCell (F : Frame D) (args : RegisterTypes) (q : State) (i : Local) :
    Concrete → Prop where
  | captured {a d cap c} : q.links i [] = some (.captured a d) →
      args.nested a d = some (cap,c) → args.contents a d = none → WholeCell F args q i c
  | result {cap c} : SharedResult F args q i c cap → args.contents i 0 = none →
      WholeCell F args q i c

/-- Only the register receives the discriminant as a persistent fact. -/
def State.observeValue (q : State) (x k : Nat) : State :=
  (q.prepare x).note x (some [.int .u32 (.pos k)])

/-- A lowered load can precede a different register assignment in
    the source trace. Only cross a pure computation that mentions
    neither the pending values nor their owners. Keep all the reads
    for the eventual consumer. A call or a store must still account
    for its pending operands at the point of use. -/
def State.canDelay (q : State) (x : Local) (stmt : Statement) (ops : List Operand) : Bool :=
  match stmt with
  | .assign y rv => x == y && (pureOperands rv).isSome &&
      q.pending.all fun p => p.1 != x && p.2.1 != x &&
        !usesRegister ops p.1 && !usesRegister ops p.2.1
  | _ => false

inductive OperandSchedule (q : State) (stmt : Statement) (ops : List Operand) (x i : Local) :
    Pending → Pending → Prop where
  | complete : OperandSchedule q stmt ops x i q.pending []
  | independent : q.canDelay x stmt ops = true → i = x →
      OperandSchedule q stmt ops x i (q.consumed ops) q.pending

end Rust.Storage.Linear
