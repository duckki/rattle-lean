-- Local: Operand, result and computation judgments for register and stack code.
module

public import Rust.Logic.Typing.Storage.Linear.Observations

@[expose] public section
namespace Rust.Storage.Linear
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.References Rust.Transfers Rust.Borrow.Places

variable {D : Declarations}

/-- Thin references carry a non-null address. In a wide reference the
    first word is the address and the second word is the metadata. -/
def loan : Borrow.Access → Bool
  | .share _ | .lend _ => true
  | _ => false

def loanPointer (D : Declarations) : Concrete → Bool
  | .scalar .non_null => true
  | .instance_of id _ => (D.types id).any fun d =>
      d.variants == [[.non_null,.usize]] || d.variants == [[.non_null,.non_null]]
  | _ => false

/-- Pointer operands can implement a reborrow or pass a subobject to
    its destructor. A pending receiver may be a field of the consumed
    object. Its projection must not follow another pointer. -/
inductive OperandUse (D : Declarations) (c : Concrete) (name : Local × Path) :
    Bool → Borrow.Places.Event → Prop where
  | value {a b} : ReadMode a → OperandUse D c name b (accessEvent name a)
  | reborrow {a b} : loanPointer D c → loan a →
      OperandUse D c name b (name.1,⟨name.2 ++ [.behind],a⟩)
  | destructive {path : Path} : loanPointer D c → path.head? = some .behind →
      path <+: name.2 → Rattle.Typing.Side.behind ∉ name.2.drop path.length →
      OperandUse D c name true (name.1,⟨path,.destroy⟩)
  /-- A move of the owner can pass the address of one of its fields to
      a destructor. The projection must stay inside the moved value. -/
  | component {path} : loanPointer D c → path <+: name.2 →
      Rattle.Typing.Side.behind ∉ name.2 →
      OperandUse D c name true (name.1,⟨path,.move⟩)

/-- Each loaded operand supplies one source read. A constant supplies none. -/
inductive Operands (F : Frame D) (live hidden : Local → Bool) :
    Pending → List Concrete → List Operand → List Borrow.Places.Event → Prop where
  | nil : Operands F live hidden [] [] [] []
  | constant {pending ty n c v cs ops xs}
    : scalar_value (context_for F) ty n = some v → HasType D c v →
      Operands F live hidden pending cs ops xs →
      Operands F live hidden pending (c :: cs) (.constant ty n :: ops) xs
  | temporary {pending x c cs ops xs}
    : local_type F x = some c → live x = true → hidden x = true →
      Operands F live hidden pending cs ops xs →
      Operands F live hidden pending (c :: cs) (.copy x :: ops) xs
  | read {pending x c event cs ops xs}
    : local_type F x = some c → live x = true →
      OperandUse D c (readName pending x) (pending.lookup x).isSome event →
      Operands F live hidden (pending.filter fun p => p.1 != x) cs ops xs →
      Operands F live hidden pending (c :: cs) (.copy x :: ops)
        (event :: xs)

/-- Components backed by the fixed holder pool, or facts about values
    alone, survive arbitrary register updates. The address of a stack
    allocation is stable while that allocation remains in scope. -/
def Link.stable : Link → Bool
  | .protectedResult _ _ (some _) | .graph _ _ (some _) | .captured _ _ (some _) => false
  | .graph _ _ none | .protectedResult .. | .projected .. | .interior .. | .inputAddress .. | .captured .. | .parameter .. | .literal .. | .lower .. | .upper .. | .excludes .. | .nonzero | .functions .. | .variant .. => true
  | _ => false

def Link.fixed (hs : Homes) : Link → Bool
  | .address ref => hs.any fun h => h.1 == ref.root && h.2.1 == ref.root
  | ref => ref.stable

/-- Taking a zero-displacement address preserves the value of the
    protected pointer. Crossing an edge may forget which alternative
    was opened, and any source name attached to that particular use. -/
def State.samePointerLink (q : State) (i : Local) : Option Link :=
  match q.links i [] with
  | some (.address ref) => if ref.offset = 0 then q.links ref.root [] else none
  | link => link

def State.captureKey (q : State) (i : Local) : Option (Local × Nat) :=
  match q.samePointerLink i with
  | some (.captured a d _) => some (a,d)
  | _ => none

/-- Saving a value records its published component without keeping
    equality to a mutable register or authority over a storage token. -/
def Link.detached : Link → Link
  | .returned id _ trail | .stored id trail .. => .projected id trail
  | .protectedResult cell cap _ => .protectedResult cell cap
  | link => link

/-- A pointer relative to a temporary can keep its displacement if
    the base has a stable publication. Other addresses still require
    a fixed stack home. This forgets any right to consume the owner. -/
def State.snapshot (q : State) : Link → Link
  | .address ref =>
    match (q.links ref.root []).map Link.detached with
    | some (.projected id []) => .interior id ref.offset false
    | some (.interior id start _) => .interior id (start + ref.offset) false
    | some (.captured i r _) =>
      if ref.offset = 0 then .captured i r else .inputAddress i r ref
    | _ => .address ref
  | link => link.detached

def State.records (q : State) (i : Local) (fields : SavedLinks) (hs : Homes := []) : Prop :=
  ∀ item ∈ fields, ((q.links i item.1).map Link.detached = some item.2 ∨
    (q.links i item.1).map q.snapshot = some item.2) ∧ item.2.fixed hs = true

instance (q : State) (i : Local) (fields : SavedLinks) (hs : Homes) : Decidable (q.records i fields hs) := by
  unfold State.records
  infer_instance

/-- A new allocation cannot give meaning to a previously saved pointer. -/
def SlotOrigin.avoids (a : Local) : SlotOrigin → Bool
  | .plain _ => true
  | .saved fields _ => fields.all fun item => match item.2 with
    | .address ref => ref.root != a
    | .same i _ => i != a
    | _ => true

def State.clearFor (q : State) (a : Local) (hs : Homes) :=
  hs.all fun h => (q.memory.entry h.1).avoids a

/-- A spill can retain any origin established by the register facts.
    The layout must preserve that origin on a later reload. -/
def SpillOrigin (D : Declarations) (q : State) (x : Local) (c : Concrete) (o : Origin) :=
  Stores D c o ∧ ∀ {l v}, q.Facts l → l x = some v → HasType D c v →
    ∀ base, o.Holds base v

inductive SavedValue (D : Declarations) (hs : Homes) (q : State) (i : Local)
    (c : Concrete) : SlotOrigin → Prop where
  | plain {o} : SpillOrigin D q i c o → SavedValue D hs q i c (.plain o)
  | fields {xs marks} : SpillOrigin D q i c (.tags marks) → q.records i xs hs →
      SavedValue D hs q i c (.saved xs marks)

def State.saveAs (q : State) (a : Local) (o : SlotOrigin) :=
  {q.store a with memory := q.memory.update a o}

def State.save (q : State) (a : Local) (o : Origin) :=
  q.saveAs a (.plain o)

/-- A copy can establish new facts at the exact destination of a
    round-tripping store. Earlier facts survive on disjoint byte ranges
    whose projections are valid in every enclosing value. -/
inductive PartStore (D : Declarations) (hs : Homes) (q : State) (a : Local)
    (parent : Concrete) (off : Nat) (c : Concrete)
    : Operand → SlotOrigin → Prop where
  | forget {src} : Storable D c → PartStore D hs q a parent off c src (.plain .value)
  | save {y trail fields kept}
    : Write.RoundTrip (layout_for D c) → ExactPartFrom D parent .value off c trail
      → q.records y fields hs
      → (∀ f ∈ kept,
          f ∈ (q.memory.entry a).fields
          ∧ ∃ start t,
              ExactPartFrom D parent .value start t f.1
              ∧ (start + (layout_for D t).size ≤ off
                  ∨ off + (layout_for D c).size ≤ start))
      → PartStore D hs q a parent off c (.copy y)
          (.saved ((fields.map fun (path,v) => (trail ++ path,v)) ++ kept))
def State.patchHome (q : State) (a : Local) (new : SlotOrigin) :=
  {q.forgetHome a with memory := q.memory.update a new}

/-- A computed value can be bound directly or stored through an allocated home.
    Either lowering accounts for one projected destination write. -/
inductive Destination (F : Frame D) (homes : Homes) (q : State) (x : Local) (c : Concrete) :
    Local → State → Body → Body → Prop where
  | register {tail} : Destination F homes q x c x q tail tail
  | home {a ty tail o}
    : (a,a,c) ∈ homes → concrete (context_for F) ty = some c → HasLayout D c →
      SavedValue D homes q x c o → Destination F homes q x c (q.owner a) (q.saveAs a o) tail
        (.store (.deref (.copy a) ty) (.copy x) ⨾ tail)

/-- A produced value can account for a source write immediately or
    stay in a reusable temporary until its consumer accounts for the
    write. No access in the remaining row may name the temporary. -/
inductive OutputUse (F : Frame D) (homes : Homes) (q : State) (x : Local) (c : Concrete)
    (refs : Aliases) : List Borrow.Places.Event → State → List Borrow.Places.Event →
      Body → Body → Prop where
  | visible {i q' tail rest xs} :
      Destination F homes (q.put x refs) x c i q' tail rest →
      OutputUse F homes q x c refs ((i,⟨[],.write⟩) :: xs) q' xs tail rest
  | scratch {xs tail} : q.reusable x = true → (∀ e ∈ xs, e.1 ≠ x) →
      OutputUse F homes q x c refs xs (q.prepare x [] refs) xs tail tail

/-- Materializing an address doesn't execute its target or open its table. -/
inductive Symbol (F : Frame D) : Rvalue → Prop where
  | table {i id args} : lookup F.environment i = some (.witness_of id args) → Symbol F (.table_pointer i)
  | function (id : Nat) : Symbol F (.function_pointer (.function id []))

/-- Static method selection reads an actual witness in the current frame.
    Both the implementation and its substitutions must resolve. -/
structure Method where
  witness : Nat
  trait : Nat
  index : Nat
deriving DecidableEq, _root_.Repr

def Method.ref (m : Method) : FunctionRef :=
  .method (.known m.witness) m.trait m.index []

def Method.resolve (m : Method) (F : Frame D) :=
  Language.bind (lookup F.environment m.witness) fun w => method_of D w m.trait m.index []

inductive Called (F : Frame D) : FunctionRef → Callee → Prop where
  | direct {id} : Called F (.function id []) ⟨id,[]⟩
  | method {m : Method} {callee} : m.resolve F = some callee → Called F m.ref callee

/-- A statement producing exactly one register value. The caller supplies
    a contract for each invoked signature. Its body need not be present. -/
inductive Computation (F : Frame D) (imports : RegisterTypes) (q : State) (x : Local) :
    Statement → List Operand → List Concrete → Concrete → Prop where
  | expression {rv ops params c}
    : pureOperands rv = some ops →
      (∀ l vs, q.Facts l →
        Language.traverse (Denotation.read (context_for F) l) ops = some vs →
        ArgumentTypes D params vs →
        ∃ v, HasType D c v ∧ evaluate (context_for F) l rv = gives v) →
      Computation F imports q x (.assign x rv) ops params c
  /-- A one-operation Rattle intrinsic may return a value without
      transferring any alias. Check its denotation for every typed
      input tuple and type the continuation for every response. -/
  | primitive {name ops params c}
    : pureOperands (.intrinsic name ops) = none →
      q.resultLinks (.assign x (.intrinsic name ops)) = untracked →
      (∀ l vs, Language.traverse (Denotation.read (context_for F) l) ops = some vs →
        ArgumentTypes D params vs →
        ∃ op, Primitive.Request imports.primitives op ∧
          ∃ reply : BuiltinAnswer op → Value,
            run_rvalue D.target (.intrinsic name ops) (evaluate (context_for F) l (.intrinsic name ops)) =
              run_action (performs op fun a => some (reply a)) ∧
            ∀ a, HasType D c (reply a)) →
      Computation F imports q x (.assign x (.intrinsic name ops)) ops params c
  | symbol {rv}
    : Symbol F rv → Computation F imports q x (.assign x rv) [] [] (.scalar .non_null)
  | invoke {name callee ops params c}
    : Called F name callee → imports.calls callee params c →
      Computation F imports q x (.call x name ops) ops params c
  /-- The function pointer itself is read before the arguments. Its
      provenance selects the same contract as a direct invocation. -/
  | indirect {i ids ops params c}
    : q.links i [] = some (.functions ids) →
      (∀ id ∈ ids, imports.calls ⟨id,[]⟩ params c) →
      Computation F imports q x (.call x (.indirect (.copy i)) ops)
        (.copy i :: ops) (.scalar .non_null :: params) c

/-- The refinement must hold of every result of the emitted statement,
    for every local environment satisfying the current information. -/
def Predicts (F : Frame D) (q : State) (x : Local) (stmt : Statement)
    (ops : List Operand) (params : List Concrete) (options : Results) :=
  ∀ l vs v, q.Facts l → Language.traverse (Denotation.read (context_for F) l) ops = some vs →
    ArgumentTypes D params vs →
    (∀ rv, stmt = .assign x rv → pureOperands rv = some ops →
      evaluate (context_for F) l rv = gives v) → admits options v

/-- A case can describe several registers at once. For example the
    result of a comparison can restrict one of its operands. -/
inductive Refinement where
  | literal (i : Local) (path : Trail) (v : Value)
  | number (i : Local) (path : Trail) (k : IntTy) (n : Nat)
  | values (i : Local) (vs : List Value)
  | nonzero (i : Local) (path : Trail)
  | lower (i : Local) (path : Trail) (k : IntTy) (min : Nat)
  | upper (i : Local) (path : Trail) (k : IntTy) (max : Nat)
  | excludes (i : Local) (path : Trail) (values : List Value)
  | same (i : Local) (path : Trail) (source : Local) (trail : Trail)
  | distance (i : Local) (source : Local) (trail : Trail) (kind : IntTy) (delta : Distance)

abbrev Refinements := List Refinement

def State.refined (q : State) : Refinements → State
  | [] => q
  | .literal i path v :: rest => (q.refined rest).record i path (.literal v)
  | .number i path k n :: rest => (q.refined rest).record i path (.number k n)
  | .values i vs :: rest => (q.refined rest).note i (some vs)
  | .nonzero i path :: rest => (q.refined rest).record i path .nonzero
  | .lower i path k min :: rest => (q.refined rest).record i path (.lower k min)
  | .upper i path k max :: rest => (q.refined rest).record i path (.upper k max)
  | .excludes i path vs :: rest => (q.refined rest).record i path (.excludes vs)
  | .same i path a trail :: rest => (q.refined rest).record i path (.same a trail)
  | .distance i a trail k d :: rest => (q.refined rest).record i [] (.distance a trail k d)

def Refinement.holds (live : Local → Bool) (l : Locals) : Refinement → Prop
  | .literal i path v => live i = true ∧ follow (l i) path = some v
  | .number i path k n => live i = true ∧ follow (l i) path = some (.int k (.pos n))
  | .values i vs => live i = true ∧ ∃ v ∈ vs, l i = some v
  | .nonzero i path => live i = true ∧ ∃ p, follow (l i) path = some (.ptr p) ∧ p.address ≠ 0
  | .lower i path k m => live i = true ∧ ∃ n, m ≤ n ∧ follow (l i) path = some (.int k (.pos n))
  | .upper i path k m => live i = true ∧ ∃ n, n ≤ m ∧ follow (l i) path = some (.int k (.pos n))
  | .excludes i path vs => live i = true ∧ ∀ v ∈ vs, follow (l i) path ≠ some v
  | .same i path a trail => live i = true ∧ (live a → follow (l i) path = follow (l a) trail)
  | .distance i a trail k d => live i = true ∧ (live a → AtDistance k d (l i) (follow (l a) trail))

def Observed (live : Local → Bool) (l : Locals) (r : Refinements) :=
  ∀ p ∈ r, p.holds live l

def Classifies (F : Frame D) (q : State) (x : Local) (stmt : Statement)
    (ops : List Operand) (params : List Concrete) (groups : List Refinements) :=
  ∀ l vs v, q.Facts l → Language.traverse (Denotation.read (context_for F) l) ops = some vs →
    ArgumentTypes D params vs →
    (∀ rv, stmt = .assign x rv → pureOperands rv = some ops →
      evaluate (context_for F) l rv = gives v) →
    ∃ r ∈ groups, Observed (enable q.live x) (Denotation.update l x v) r

/-- A computed position is in bounds for the actual length at this
    instruction. The arithmetic used to establish it is immaterial. -/
def InRegion (D : Declarations) (q : State) (i idx : Local) (r : RegionView) (path : Path) :=
  ∀ l, q.Facts l → q.live i → ∃ k n, k < n ∧
    l idx = some (.int (unsigned_word D.target) (.pos k)) ∧
    follow (l i) r.length = some (.int (unsigned_word D.target) (.pos n)) ∧
    r.indexing.path n k = path

/-- A holder's base pointer may be available directly in a parameter
    or through a reference component with separately protected fields. -/
inductive HolderBase (args : RegisterTypes) (q : State) : Local → Local → Prop where
  | original {a} : q.live a = true → q.original a = true → HolderBase args q a a
  | component {i j r} : q.links i [] = some (.captured j r) → args.nested j r = none →
      HolderBase args q i r

/-- Every form of a published component identifies its producing call
    and its exact path in the result. Owner equalities are needed only
    for operations which also consume a storage token. -/
inductive PublicationAt (q : State) (i : Local) (field : Trail) : Nat → Trail → Prop where
  | direct {id owner path} : q.links i field = some (.returned id owner path) →
      PublicationAt q i field id path
  | component {id path} : q.links i field = some (.projected id path) →
      PublicationAt q i field id path
  | saved {id path a pre} : q.links i field = some (.stored id path a pre) →
      PublicationAt q i field id path

abbrev Publication (q : State) (i : Local) := PublicationAt q i []

/-- Select the sole dynamic return for an allocation entry. The record
    for a repeated entry is intentionally unusable, even when one of
    the calls went through a different syntactic call site. -/
structure UniqueDeposit (q : State) (id : Nat) where
  before : Deposits
  after : Deposits
  prior : Option RecordedValues
  split : q.deposits = some (before ++ (id,prior) :: after)
  unique : ∀ e ∈ before ++ after, e.1 ≠ id

def UniqueDeposit.replace {q id} (atKey : UniqueDeposit q id) (fields : RecordedValues) : State :=
  {q.flush with deposits := some (atKey.before ++ (id,some fields) :: atKey.after)}

inductive FieldValue (args : RegisterTypes) (q : State) (i : Local) (path : Trail) (v : Value) : Prop where
  | literal : q.links i path = some (.literal v) → FieldValue args q i path v
  | observed {id result} : PublicationAt q i path id result →
      args.returns ⟨id,[]⟩ = .observed (.exactValue v) result → FieldValue args q i path v

def fromDeposit (fields : RecordedValues) (path : Trail) : Aliases
  | [] => (fields.lookup path).map Link.literal
  | _ => none

/-- A result can carry an address restriction in addition to a
    permission on storage. Keep these two obligations separate. -/
inductive OperandView (imports : RegisterTypes) (q : State) (i : Local)
    : Concrete → Concrete → Option Trail → Prop where
  | exact {c} : OperandView imports q i c c none
  | nonzero
    : (q.links i []).any Link.nonNull = true
      → OperandView imports q i (.scalar .raw_pointer) (.scalar .non_null) none
  | allocated {id trail c path bounded}
    : Publication q i id trail
      → imports.returns ⟨id,[]⟩ = .storage c path trail true bounded
      → OperandView imports q i (.scalar .raw_pointer) (.scalar .non_null) none
  | nonzeroField {c field}
    : (q.links i field).any Link.nonNull = true → OperandView imports q i c c (some field)
  | allocatedField {c field id trail cell path bounded}
    : PublicationAt q i field id trail
      → imports.returns ⟨id,[]⟩ = .storage cell path trail true bounded
      → OperandView imports q i c c (some field)

/-- A cast can require a nonzero address at a field of its operand.
    Successful source encoding separately checks that the field is present. -/
def AddressFacts (fact : Option Trail) (v : Value) : Prop :=
  ∀ field ∈ fact, ∀ p, follow (some v) field = some (.ptr p) → p.address ≠ 0
/-- A unary operation can transport selected components across
    representations. Every proposed link must denote exactly the
    same value at its new path, including pointer provenance. -/
def Recode (F : Frame D) (q : State) (i : Local) (fromTy : Concrete) (rv : Rvalue)
    (toTy : Concrete) (refs : Aliases) (fact : Option Trail) :=
  ∀ l v,
    l i = some v
    → HasType D fromTy v
    → AddressFacts fact v
    → ∃ w,
        HasType D toTy w
        ∧ evaluate (context_for F) l rv = gives w
        ∧ ∀ path ref,
            refs path = some ref
            → ∃ old, q.links i old = some ref ∧ follow (some v) old = follow (some w) path

end Rust.Storage.Linear
