-- Local: Check symbolic Rattle expressions before instantiating the function's type parameters.
module

public import Rust.Proofs.Coverage.Substitution
public import Rust.Proofs.Coverage.Positions
public import Rust.Proofs.Coverage.Regular
public import Rust.Proofs.Coverage.SymbolicOffsets

@[expose] public section
namespace Rust.Coverage.Symbolic
open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Denotation
open Rust.Storage Rust.Storage.Linear Rust.References Rust.Transfers Rust.Borrow.Flow
open Rust.Coverage.Linear (Trace)

/-- Require storage compatibility only for values given an actual stack home. -/
def stackTypes : Body → List Ty
  | .seq (.with_storage _ ty body) tail => ty :: stackTypes body ++ stackTypes tail
  | .seq _ tail => stackTypes tail
  | .skip => []

/-- A statically selected method must have a table and a resolvable
    implementation, just as each local must have a resolvable type. -/
def methodUses (f : Language.Function) : List Method :=
  Footprints.gather (fun stmt => match stmt with
    | .call _ (.method (.known w) tr k []) _ => [⟨w,tr,k⟩]
    | _ => []) f.body

/-- Table materialization needs an implementation witness at that index
    of the substituted environment, even if no method is called here. -/
def tableUses (f : Language.Function) : List Nat :=
  Footprints.gather (fun stmt => match stmt with
    | .assign _ (.table_pointer i) => [i]
    | _ => []) f.body

/-- Allocate discriminant evidence only for observations in a stack
    home. Reads through an input still need the input's footprint. -/
def tagUses (D : Declarations) (f : Language.Function) : List Positions.TagSite :=
  Footprints.gather (fun stmt => match stmt with
    | .assign _ (.variant_at p) => (Positions.tagSite D f p).toList
    | _ => []) f.body

def tableAt {D : Declarations} (frame : Frame D) (i : Nat) : Bool :=
  match Language.lookup frame.environment i with
  | some (.witness_of ..) => true
  | _ => false

/-- The representation obligation for a bitcast between distinct type
    parameters. Record the actual source and destination slots so that a
    caller can check the layout of each substitution independently. -/
def plainCasts (f : Language.Function) : List (Nat × Nat) :=
  (Footprints.gather (fun st => match st with
    | .assign _ (.intrinsic (.transmute (.generic a) (.generic b)) [_]) =>
      if a != b && a < f.generics.parameter_count && b < f.generics.parameter_count then
        [(a,b)] else []
    | _ => []) f.body).eraseDups

structure CastLayout {D : Declarations} (F : Frame D) (a b : Nat) : Prop where
  source : concrete (context_for F) (.generic a) = some (resolve F (.generic a))
  target : concrete (context_for F) (.generic b) = some (resolve F (.generic b))
  inputLayout : HasLayout D (resolve F (.generic a))
  outputLayout : HasLayout D (resolve F (.generic b))
  input : ByteViews.Plain (layout_for D (resolve F (.generic a)))
  output : ByteViews.Plain (layout_for D (resolve F (.generic b)))
  width : (layout_for D (resolve F (.generic a))).size =
    (layout_for D (resolve F (.generic b))).size

def castLayout {D : Declarations} (F : Frame D) (a b : Nat) :
    Option (PLift (CastLayout F a b)) := do
  let t := Ty.generic a
  let u := Ty.generic b
  let src := resolve F t
  let dst := resolve F u
  if ok : concrete (context_for F) t = some src ∧ concrete (context_for F) u = some dst ∧
      (layout_of D src).isSome = true ∧ (layout_of D dst).isSome = true ∧
      (layout_for D src).size = (layout_for D dst).size then
    let left ← ByteViews.checkLayout D (D.limits.max_type_depth+1) src
    let right ← ByteViews.checkLayout D (D.limits.max_type_depth+1) dst
    return ⟨⟨ok.1,ok.2.1,Linear.valid ok.2.2.1,Linear.valid ok.2.2.2.1,
      left.down,right.down,ok.2.2.2.2⟩⟩
  else none

structure Instance (D : Declarations) (f : Language.Function) where
  frame : Frame D
  actuals : List Concrete
  env : instantiate D f.generics actuals = some frame.environment
  valid : ValidFrame frame f
  stack : ∀ t ∈ stackTypes f.body, ∃ c, concrete_type D.target frame.environment t = some c ∧
    HasLayout D c ∧ Write.RoundTrip (layout_for D c)
  regular : ∀ t ∈ local_types f, (variants D f.generics t).isSome → Regular D (resolve frame t)
  methods : ∀ m ∈ methodUses f, (m.resolve frame).isSome
  tables : ∀ i ∈ tableUses f, tableAt frame i
  positions : Positions.Valid frame f false
  discriminants : ∀ p ∈ tagUses D f, p.Valid frame
  stackWrites : ∀ r ∈ Positions.stackWrites D f, r.valid frame true
  casts : ∀ p ∈ plainCasts f, CastLayout frame p.1 p.2

/-- In addition to well-formed places, the register proof uses one
    disjoint footprint for all direct accesses in this substitution. -/
abbrev DirectInstance (D : Declarations) (f : Language.Function) :=
  {z : Instance D f // Positions.direct z.frame f}

variable {D : Declarations} {f : Language.Function} {x : Local} {t : Ty}

theorem Instance.localTy (z : Instance D f) (h : (local_types f)[x]? = some t) :
    local_type z.frame x = some (resolve z.frame t) := by
  obtain ⟨_,resolved,_⟩ := z.valid.layout t (List.mem_of_getElem? h)
  simp [local_type,z.valid.locals,h,resolved,resolve_eq (F := z.frame) resolved]

theorem Instance.compatible (z : Instance D f)
    (h : (local_types f)[x]?.map (normalize f.generics) = some (normalize f.generics t)) :
    local_type z.frame x = some (resolve z.frame t) := by
  obtain ⟨u,hu,equal⟩ := Option.map_eq_some_iff.mp h
  rw [z.localTy hu,← normalize_eq z.env u,equal,normalize_eq z.env t]

theorem Instance.pointer (z : Instance D f) (h : (local_types f)[x]? = some .non_null) :
    local_type z.frame x = some (.scalar .non_null) := by
  rw [z.localTy h]
  rfl

/-- Apply the same pointer representation check as the concrete
    operand judgment. For a named header only the declaration matters.
    Substitution can change its arguments while leaving that name fixed. -/
def pointerAt (D : Declarations) (f : Language.Function) (x : Local) : Bool :=
  (local_types f)[x]?.any fun t =>
    decide (normalize f.generics t = .non_null) ||
    (namedIndex f.generics t).any fun id => loanPointer D (.instance_of id (to_args []))

theorem Instance.loan (z : Instance D f) {c : Concrete}
    (ty : local_type z.frame x = some c) (ok : pointerAt D f x) :
    loanPointer D c := by
  simp only [pointerAt,Option.any_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨u,slot,ptr⟩ := ok
  obtain ⟨_,res,_⟩ := z.valid.layout u (List.mem_of_getElem? slot)
  have eq := Option.some.inj (ty.symm.trans (z.localTy slot))
  rw [eq]
  rcases ptr with scalar | ⟨id,named,wide⟩
  · rw [← normalize_eq z.env u,scalar]
    rfl
  obtain ⟨args,repr⟩ := namedIndex_sound z.env res named
  rw [resolve_eq (F := z.frame) res,repr]
  exact wide

theorem Instance.result (z : Instance D f) : resolve z.frame f.result = z.frame.result :=
  resolve_eq z.valid.result

theorem Instance.home (z : Instance D f) (mem : t ∈ stackTypes f.body) :
    concrete (context_for z.frame) t = some (resolve z.frame t) ∧
    HasLayout D (resolve z.frame t) ∧ Storable D (resolve z.frame t) := by
  obtain ⟨_,res,ok⟩ := z.stack t mem
  rw [resolve_eq (F := z.frame) res]
  exact ⟨res,ok.1,ok.2.storable⟩

theorem Instance.round (z : Instance D f) (mem : t ∈ stackTypes f.body) :
    Write.RoundTrip (layout_for D (resolve z.frame t)) := by
  obtain ⟨_,res,_,can⟩ := z.stack t mem
  rw [resolve_eq (F := z.frame) res]
  exact can

theorem Instance.declaration (z : Instance D f) {vs} (mem : t ∈ local_types f)
    (shape : variants D f.generics t = some vs) :
    Regular D (resolve z.frame t) ∧
      variants_of D (resolve z.frame t) = some (vs.map (List.map (resolve z.frame))) := by
  obtain ⟨_,ty,_⟩ := z.valid.layout t mem
  exact ⟨z.regular t mem (Option.isSome_iff_exists.mpr ⟨_,shape⟩),
    variants_sound z.env shape (by rw [resolve_eq (F := z.frame) ty]; exact ty)⟩

theorem Instance.field (z : Instance D f) {vs ts k j field result i} {q : State}
    (mem : t ∈ local_types f) (dest : result ∈ local_types f)
    (shape : variants D f.generics t = some vs) (branch : vs[k]? = some ts)
    (index : ts[j]? = some field)
    (eq : Linear.FieldRead q i k j vs.length .raw_pointer .non_null
      (normalize f.generics field) (normalize f.generics result))
    (choice : vs.length = 1 ∨ vs.length ≤ 2^32 ∧ q.links i [] = some (.variant k)) :
    Payload D q i (resolve z.frame t) j (resolve z.frame result) k := by
  obtain ⟨reg,types⟩ := z.declaration mem shape
  have read := eq.map (resolve z.frame)
  rw [normalize_eq z.env field,normalize_eq z.env result] at read
  obtain ⟨_,ty,layout⟩ := z.valid.layout result dest
  have chosen : (vs.map (List.map (resolve z.frame)))[k]? =
      some (ts.map (resolve z.frame)) := by simp [List.getElem?_map,branch]
  have ok := reg.variant _ types k _ chosen
  simp only [representable,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨s,actual,fs,hit,plain,small,len,_⟩ := ok
  exact Linear.payload_of (stored := resolve z.frame field) types chosen (by simp [List.getElem?_map,index])
    (by rw [resolve_eq (F := z.frame) ty]; exact layout) (by rw [List.length_map]; exact read) actual hit plain small len
    (reg.count _ types _ actual) (by simpa using choice)

theorem Instance.outcome (z : Instance D f) {status field payload}
    (mem : status ∈ local_types f) (dest : payload ∈ local_types f)
    (shape : variants D f.generics status = some [[],[field]])
    (eq : normalize f.generics field = normalize f.generics payload) :
    ∀ v, HasType D (resolve z.frame status) v →
      ResultRule.Holds D (resolve z.frame status) [] v (.report (resolve z.frame payload)) := by
  obtain ⟨reg,types⟩ := z.declaration mem shape
  have same : resolve z.frame field = resolve z.frame payload := by
    rw [← normalize_eq z.env field,eq,normalize_eq z.env payload]
  obtain ⟨_,ty,layout⟩ := z.valid.layout payload dest
  exact reg.report (by simpa [same] using types) (by rw [resolve_eq (F := z.frame) ty]; exact layout)

def operandTy (f : Language.Function) : Operand → Option Ty
  | .copy i => (local_types f)[i]?.map (normalize f.generics)
  | .constant t _ => some t

/-- A non-null field can be supplied by a raw register whose current
    value is known to be nonzero. This affects the operand representation,
    leaving the field type and all permissions unchanged. -/
def registerField (f : Language.Function) (q : State) (t : Ty) (op : Operand) :=
  if normalize f.generics t = .non_null ∧
      (q.operandLinks op []).any Link.nonNull = true ∧
      operandTy f op = some .raw_pointer
  then Ty.raw_pointer else t

def fieldRegisters (f : Language.Function) (q : State) : List Ty → List Operand → List Ty
  | t :: ts, op :: ops => registerField f q t op :: fieldRegisters f q ts ops
  | ts,_ => ts

theorem Instance.fieldRegisters_sound (z : Instance D f) {q : State} {ts ops vs l}
    (facts : q.Facts l)
    (read : Language.traverse (Denotation.read (context_for z.frame) l) ops = some vs)
    (typed : ArgumentTypes D ((fieldRegisters f q ts ops).map (resolve z.frame)) vs) :
    ArgumentTypes D (ts.map (resolve z.frame)) vs := by
  induction ops generalizing vs ts with
  | nil => cases ts <;> exact typed
  | cons op ops ih =>
    cases ts with
    | nil => exact typed
    | cons t ts =>
      cases h : Denotation.read (context_for z.frame) l op <;>
        cases rest : Language.traverse (Denotation.read (context_for z.frame) l) ops <;>
        simp [Language.traverse,Language.bind,h,rest] at read
      subst vs
      simp only [fieldRegisters,List.map_cons] at typed
      cases typed with
      | cons head tail =>
        refine .cons ?_ (ih rest tail)
        unfold registerField at head
        split at head
        · next ok =>
          obtain ⟨pointer,live,_⟩ := ok
          cases op with
          | constant => contradiction
          | copy i =>
            obtain ⟨p,atPtr,ne⟩ := facts.nonzero i [] live
            cases Option.some.inj (atPtr.symm.trans h)
            rw [← normalize_eq z.env t,pointer]
            exact restoreNonNull ne head
        · exact head

theorem Instance.construct (z : Instance D f) {regs : RegisterTypes} {q : State} {table k ts} (ops : List Operand)
    (localTy : (local_types f)[x]? = some t) (vs : variants D f.generics t = some table)
    (variant : table[k]? = some ts) :
    Computation z.frame regs q x (.assign x (.construct t k ops)) ops
      ((fieldRegisters f q ts ops).map (resolve z.frame)) (resolve z.frame t) := by
  have mem := List.mem_of_getElem? localTy
  obtain ⟨c,ty,_⟩ := z.valid.layout t mem
  have resolved : concrete (context_for z.frame) t = some (resolve z.frame t) := by
    rw [resolve_eq (F := z.frame) ty]
    exact ty
  have layout := z.regular t mem (Option.isSome_iff_exists.mpr ⟨_,vs⟩)
  have actual := variants_sound z.env vs resolved
  have ht : (table.map (List.map (resolve z.frame)))[k]? = some (ts.map (resolve z.frame)) := by
    simp [List.getElem?_map,variant]
  have ctor := representable_sound actual ht (layout.variant _ actual _ _ ht)
  exact .expression rfl fun l vs facts read args =>
    Constructor.total ⟨_,ctor⟩ resolved ops l vs read (z.fieldRegisters_sound facts read args)

def literal (D : Declarations) (g : Generics) (t ty : Ty) (bits : Nat) : Bool :=
  closed ty && decide (normalize g t = ty) &&
    (concrete_type D.target [] ty).any fun c =>
      (scalar_value ⟨D,[]⟩ ty bits).any fun v =>
        (layout_of D c).any fun l => (l.encode 0 v).isSome

theorem literal_sound {ty bits} (ok : literal D f.generics t ty bits) (z : Instance D f) :
    Transfers.Input z.frame (resolve z.frame t) (.operand (.constant ty bits)) none := by
  obtain ⟨h,val⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨fixed,norm⟩ := Bool.and_eq_true_iff.mp h
  rw [Option.any_eq_true] at val
  obtain ⟨c,get,check⟩ := val
  have same := closed_eq D.target z.frame.environment [] fixed
  rw [← normalize_eq z.env t,of_decide_eq_true norm,resolve_eq (F := z.frame) (same.trans get)]
  apply checkInput_sound (fields := noFields D)
  simp only [checkInput,scalar_value,has_type,type_layout,concrete,context_for,same] at check ⊢
  exact check

/-- Read operands in source order. The field type at each position comes
    from the substituted Rattle declaration. -/
structure Parsed (D : Declarations) (f : Language.Function) (q : State)
    (pending : Pending) (types : List Ty) (ops : List Operand) (raw : Trace) where
  reads : Trace
  rest : Trace
  shape : raw = reads ++ rest
  typed : ∀ z : Instance D f, Operands z.frame q.live q.hidden pending
    (types.map (resolve z.frame)) ops reads

def parse (D : Declarations) (f : Language.Function) (q : State) :
    (pending : Pending) → (ts : List Ty) → (ops : List Operand) →
    (raw : Trace) → Option (Parsed D f q pending ts ops raw)
  | [],[],[],raw => some ⟨[],raw,rfl,fun _ => .nil⟩
  | pending,t :: ts,.constant ty bits :: ops,raw => do
    if ok : literal D f.generics t ty bits then
      let tail ← parse D f q pending ts ops raw
      return ⟨tail.reads,tail.rest,tail.shape,fun z => by
        cases literal_sound (f := f) ok z with
        | constant eq value => exact .constant eq value (tail.typed z)⟩
    else none
  | pending,t :: ts,.copy x :: ops,raw => do
    if h : q.live x = true ∧
        (local_types f)[x]?.map (normalize f.generics) = some (normalize f.generics t) then
      if tmp : q.hidden x then
        let tail ← parse D f q pending ts ops raw
        return ⟨tail.reads,tail.rest,tail.shape,fun z =>
          .temporary (z.compatible h.2) h.1 tmp (tail.typed z)⟩
      else
        match head : raw with
        | e :: xs =>
          let use ← Linear.operandUse (pointerAt D f x) (pending.lookup x).isSome (readName pending x) e
          let tail ← parse D f q (pending.filter fun p => p.1 != x) ts ops xs
          return ⟨e :: tail.reads,tail.rest,by simp [head,tail.shape],fun z =>
            .read (z.compatible h.2) h.1 (use.down _ _ (z.loan (z.compatible h.2))) (tail.typed z)⟩
        | _ => none
    else none
  | _,_,_,_ => none
termination_by _ ts _ _ => ts.length

abbrev SymbolicHomes := List (Local × Ty)

theorem member {α : Type} [DecidableEq α] {xs : List α} {x : α}
    (h : xs.any fun a => decide (a = x)) : x ∈ xs := by
  simpa [List.any_eq_true] using h

def homes (hs : SymbolicHomes) (z : Instance D f) : Homes :=
  hs.map fun (a,t) => (a,a,resolve z.frame t)

theorem clearFor {hs : SymbolicHomes} {a} {q : State} (z : Instance D f)
    (ok : (hs.all fun u => (q.memory.entry u.1).avoids a) = true) :
    q.clearFor a (homes hs z) = true := by
  apply List.all_eq_true.mpr
  intro h mem
  obtain ⟨⟨i,t⟩,seen,rfl⟩ := List.mem_map.mp mem
  exact List.all_eq_true.mp ok _ seen

theorem has {hs : SymbolicHomes} {a t} (z : Instance D f) (mem : (a,t) ∈ hs) :
    (a,a,resolve z.frame t) ∈ homes hs z :=
  List.mem_map.mpr ⟨(a,t),mem,rfl⟩

theorem keep {hs : SymbolicHomes} (z : Instance D f) {a}
    (ok : ∀ u ∈ hs, u.1 ≠ a) (i r c) (mem : (i,r,c) ∈ homes hs z) : r ≠ a ∧ a ≠ i := by
  obtain ⟨⟨v,t⟩,seen,eq⟩ := List.mem_map.mp mem
  cases eq
  exact ⟨ok _ seen,Ne.symm (ok _ seen)⟩

theorem preserve {hs : SymbolicHomes} (z : Instance D f) {a}
    (ok : ∀ u ∈ hs, u.1 ≠ a) : Preserves (homes hs z) a :=
  fun _ _ _ mem => (keep z ok _ _ _ mem).1

structure Output (D : Declarations) (f : Language.Function) (hs : SymbolicHomes) (q : State)
    (x : Local) (ty : Ty) (rest : Body) where
  name : Local
  next : State
  tail : Body
  typed : ∀ z : Instance D f, Destination z.frame (homes hs z) q x (resolve z.frame ty)
    name next tail rest

/-- Preserve a stable whole-value link across a symbolic stack store.
    Detaching an owned result drops the right to retire the original
    provider. A register-relative address cannot be retained this way. -/
def savedRoot (q : State) (x : Local) :
    Σ o, PLift (∀ {D : Declarations} {hs c}, Write.RoundTrip (layout_for D c) →
      SavedValue D hs q x c o) :=
  match link : (q.links x []).map Link.detached with
  | some ref =>
    if stable : ref.stable then
      ⟨.saved [([],ref)],⟨by
        intro D hs c round
        refine .fields ⟨round,fun _ _ _ _ => by simp [Origin.Holds]⟩ ?_
        intro u mem
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨.inl link,by cases ref <;> first | exact stable | contradiction⟩⟩⟩
    else ⟨.plain .value,⟨fun round => .plain ⟨round.storable,fun _ _ _ _ => trivial⟩⟩⟩
  | none => ⟨.plain .value,⟨fun round => .plain ⟨round.storable,fun _ _ _ _ => trivial⟩⟩⟩

def destination (D : Declarations) (f : Language.Function) (hs : SymbolicHomes) (q : State)
    (x : Local) (ty : Ty) : (rest : Body) → Output D f hs q x ty rest
  | .seq (.store (.deref (.copy a) t) (.copy i)) tail =>
    if h : x = i ∧ ty = t ∧ (hs.any fun u => decide (u = (a,t))) = true ∧
        ((stackTypes f.body).any fun y => decide (y = t)) = true then
      let saved := savedRoot q x
      ⟨q.owner a,q.saveAs a saved.1,tail,fun z => by
        obtain ⟨rfl,rfl,mem,stack⟩ := h
        obtain ⟨res,layout,_⟩ := z.home (member stack)
        exact .home (has z (member mem)) res layout (saved.2.down (z.round (member stack)))⟩
    else ⟨x,q,_,fun _ => .register⟩
  | rest => ⟨x,q,rest,fun _ => .register⟩

/-- A pointer loaded through a component must identify the same protected
    slot in each permitted layout. The address is computed from the
    projection in that layout, independently of the proposed link. -/
structure Capture where
  request : Positions.RequestAt
  target : Local × Nat

def Capture.valid (c : Capture) (frame : Frame D) (args : RegisterTypes) : Prop :=
  let r := c.request
  args.nested r.owner r.slot = none ∧ r.slot ∈ args.roots ∧
    ∃ off t, Projection frame r.base r.place (.behind :: r.path) t off ∧
      (t = .scalar .non_null ∨ t = .scalar .raw_pointer) ∧
      args.captureAt r.slot off = some c.target ∧
      match r.access with
      | .read x => local_type frame x = some t ∧ HasLayout D t
      | .write ty => t = .scalar .non_null ∧ resolve frame ty = t ∧
          args.cap r.slot = true ∧ (r.slot,off) ∈ args.replacements ∧
          HasLayout D t ∧ Write.RoundTrip (layout_for D t)
      | _ => False

def Capture.certify (c : Capture) (frame : Frame D) (args : RegisterTypes) :
    Option (PLift (c.valid frame args)) := do
  let r := c.request
  let part ← Footprints.select frame r.place
  if h : args.nested r.owner r.slot = none ∧ r.slot ∈ args.roots ∧
      part.root = r.base ∧ part.path = .behind :: r.path ∧
      (part.ty = .scalar .non_null ∨ part.ty = .scalar .raw_pointer) ∧
      args.captureAt r.slot part.offset = some c.target ∧
      (layout_of D part.ty).isSome = true then
    have pr : Projection frame r.base r.place (.behind :: r.path) part.ty part.offset := by
      rw [← h.2.2.1,← h.2.2.2.1]
      exact part.projection
    match access : c.request.access with
    | .read x =>
      if dest : local_type frame x = some part.ty then
        return ⟨by
          obtain ⟨n,mem,_,_,ty,link,layout⟩ := h
          exact ⟨n,mem,_,_,pr,ty,link,by rw [access]; exact ⟨dest,Linear.valid layout⟩⟩⟩
      else none
    | .write ty =>
      if ok : part.ty = .scalar .non_null ∧ resolve frame ty = part.ty ∧
          args.cap r.slot = true ∧ (r.slot,part.offset) ∈ args.replacements ∧
          checkSpill D (D.limits.max_type_depth + 1) part.ty = true then
        return ⟨by
          obtain ⟨n,mem,_,_,ptr,link,layout⟩ := h
          obtain ⟨t,res,full,allowed,enc⟩ := ok
          refine ⟨n,mem,_,_,pr,ptr,link,?_⟩
          rw [access]
          exact ⟨t,res,full,allowed,Linear.valid layout,checkSpill_sound enc⟩⟩
      else none
    | _ => none
  else none

/-- Each load of an immutable field is checked in the current frame.
    A key can be shared only if the physical holder, offset and concrete
    type agree at every use, including under a new substitution. -/
structure FixedRead where
  request : Positions.RequestAt
  key : Local
  deriving DecidableEq

def FixedRead.valid (c : FixedRead) (frame : Frame D) (args : RegisterTypes) : Prop :=
  let r := c.request
  args.nested r.owner r.slot = none ∧ r.slot ∈ args.roots ∧ args.cap r.slot = false ∧
    ∃ off t, Projection frame r.base r.place (.behind :: r.path) t off ∧
      args.fixedCells.lookup c.key = some ⟨r.slot,off,t⟩ ∧
      match r.access with
      | .read x => local_type frame x = some t ∧ HasLayout D t
      | _ => False

def FixedRead.certify (c : FixedRead) (frame : Frame D) (args : RegisterTypes) :
    Option (PLift (c.valid frame args)) := do
  let r := c.request
  let part ← Footprints.select frame r.place
  let .read x := r.access | none
  if h : args.nested r.owner r.slot = none ∧ r.slot ∈ args.roots ∧ args.cap r.slot = false ∧
      part.root = r.base ∧ part.path = .behind :: r.path ∧
      args.fixedCells.lookup c.key = some ⟨r.slot,part.offset,part.ty⟩ ∧ r.access = .read x ∧
      local_type frame x = some part.ty ∧ (layout_of D part.ty).isSome = true then
    return ⟨by
      obtain ⟨n,mem,cap,base,path,link,access,dest,layout⟩ := h
      refine ⟨n,mem,cap,part.offset,part.ty,?_,link,?_⟩
      · change Projection frame r.base r.place (.behind :: r.path) part.ty part.offset
        rw [← base,← path]
        exact part.projection
      · dsimp only [r] at access
        rw [access]
        exact ⟨dest,Linear.valid layout⟩⟩
  else none

/-- A read from a sum is checked under exactly the constructors
    required by its projection. Their validity at the read site is
    a separate obligation of the instruction checker. -/
structure SelectedRead where
  place : Place
  dest : Local
  base : Local
  ty : Ty
  path : Borrow.Places.Path
deriving DecidableEq

def SelectedRead.valid (D : Declarations) (f : Language.Function) (r : SelectedRead)
    (frame : Frame D) :=
  Positions.StackRead frame r.place r.dest r.base r.ty r.path
    (Positions.requiredTags D f.generics r.place)

def SelectedRead.certify (D : Declarations) (f : Language.Function) (r : SelectedRead)
    (frame : Frame D) : Option (PLift (r.valid D f frame)) :=
  Positions.stackRead frame r.place r.dest r.base r.ty r.path
    (Positions.requiredTags D f.generics r.place)

/-- An imported signature lives in the same type environment as the body.
    The interpretation must actually authorize each supplied signature for
    every valid substitution. -/
structure Calls (D : Declarations) (f : Language.Function) where
  inputs : Instance D f → RegisterTypes
  exclusive : ∀ i, Option (PLift (∀ z, (inputs z).roots.contains i = true ∧ (inputs z).cap i = true))
  direct : Bool := false
  model : Option (Frame D) := none
  regions : List RegionInput := []
  cells : ∀ i, Option (PLift (direct = true ∧ ∀ z, i ∈ (inputs z).roots ∧
    (inputs z).cellsAt i = Positions.fields z.frame f i))
  signature : Nat → Option (List Ty × Ty)
  declared : ∀ id ts t, signature id = some (ts,t) → ∀ z,
    (inputs z).calls ⟨id,[]⟩ (ts.map (resolve z.frame)) (resolve z.frame t)
  abort : ∀ kind, Option (PLift (∀ z, (inputs z).effects (.abort kind) = true))
  methods : Method → Option (List Ty × Ty)
  selected : ∀ m ts t, methods m = some (ts,t) → ∀ (z : Instance D f) callee,
    m.resolve z.frame = some callee →
    (inputs z).calls callee (ts.map (resolve z.frame)) (resolve z.frame t)
  paths : List Control.VariantPaths := []
  guards : List (Positions.RequestAt × Positions.FieldKey × Bool) := []
  captures : List Capture := []
  fixed : List FixedRead := []
  caseReads : List SelectedRead := []
  requests : List Positions.RequestAt := []
  views : List (Positions.RequestAt × Positions.Domain) := []
  cleanups : List (Local × Local) := []
  published : List Positions.Supply := []
  retained : ∀ (q : State) (i : Local) (refs : Aliases), Option (Σ out, PLift (∀ z,
    q.fromSlot (inputs z) i 0 i [] refs = out)) := fun _ _ _ => none
  inspection : ∀ (q : State) (y : Local), Option (Σ origin, PLift (∀ z,
    q.inspection (inputs z) y = some origin)) := fun _ _ => none
  viaOwner : ∀ (q : State) (st : Statement) (raw : Trace) (hs : List Local), Option (Σ events, PLift (∀ z,
    q.viaOwner (inputs z) st raw hs = some events)) := fun _ _ _ _ => none

def writable (args : RegisterTypes) (a d : Local) :=
  match args.nested a d with
  | some (cap,_) => cap
  | none => exclusiveFields args d

/-- The same obligations are checked on the witness substitution and
    assumed of every admissible frame. Each refers to caller resources,
    independently of the control-flow or initialization proof. -/
structure Calls.Supports (calls : Calls D f) (z : Instance D f) : Prop where
  requests : Positions.Supports z.frame (calls.inputs z) calls.requests
  views : ∀ a ∈ calls.views, a.1.view z.frame (calls.inputs z) a.2
  cleanups : (calls.cleanups.all fun (a,d) => writable (calls.inputs z) a d) = true
  published : ∀ r ∈ calls.published, r.valid z.frame (calls.inputs z)
  keys : (calls.inputs z).variants.flatMap VariantCell.keys = calls.paths.map Control.VariantPaths.key
  guards : ∀ r ∈ calls.guards, r.1.guarded z.frame (calls.inputs z) r.2.1 r.2.2
  captures : ∀ c ∈ calls.captures, c.valid z.frame (calls.inputs z)
  covered : calls.direct = true → Positions.direct z.frame f
  indexed : ∀ r ∈ calls.regions, r.valid z.frame (calls.inputs z)
  fixed : ∀ c ∈ calls.fixed, c.valid z.frame (calls.inputs z)
  caseReads : ∀ r ∈ calls.caseReads, r.valid D f z.frame

def certifyAll {α : Type} (xs : List α) (P : α → Prop)
    (check : ∀ x, Option (PLift (P x))) : Option (PLift (∀ x ∈ xs, P x)) :=
  if h : xs.all (fun x => (check x).isSome) then
    some ⟨fun x hx => (Option.isSome_iff_exists.mp (List.all_eq_true.mp h x hx)).choose.down⟩
  else none

def Calls.certify (calls : Calls D f) (z : Instance D f) :
    Option (PLift (calls.Supports z)) := do
  let args := calls.inputs z
  let cases ← certifyAll calls.caseReads (fun r => r.valid D f z.frame) fun r => r.certify D f z.frame
  let fixed ← certifyAll calls.fixed (fun c => c.valid z.frame args) fun c => c.certify z.frame args
  let indexed ← certifyAll calls.regions (fun r => r.valid z.frame args) fun r => r.certify z.frame args
  let requests ← certifyAll calls.requests (fun r => r.valid z.frame args) fun r => r.certify z.frame args
  let views ← certifyAll calls.views (fun r => r.1.view z.frame args r.2)
    fun r => r.1.certifyView z.frame args r.2
  let published ← certifyAll calls.published (fun r => r.valid z.frame args)
    fun r => r.certify z.frame args
  let guards ← certifyAll calls.guards (fun r => r.1.guarded z.frame args r.2.1 r.2.2)
    fun r => r.1.certifyGuard z.frame args r.2.1 r.2.2
  let captures ← certifyAll calls.captures (fun c => c.valid z.frame args) fun c => c.certify z.frame args
  if h : (calls.cleanups.all fun (a,d) => writable args a d) = true ∧
      args.variants.flatMap VariantCell.keys = calls.paths.map Control.VariantPaths.key ∧
      (calls.direct = true → Positions.direct z.frame f = true) then
    return ⟨⟨requests.down,views.down,h.1,published.down,h.2.1,guards.down,captures.down,h.2.2,indexed.down,fixed.down,cases.down⟩⟩
  else none

def Calls.tracked (calls : Calls D f) (hs : SymbolicHomes) : SymbolicHomes :=
  hs ++ calls.paths.map fun p => (p.key,.non_null)

theorem Calls.tracked_eq {calls : Calls D f} {z : Instance D f} (ok : calls.Supports z) (hs : SymbolicHomes) :
    homes (calls.tracked hs) z = homes hs z ++ variantKeys (calls.inputs z).variants := by
  unfold tracked homes
  rw [List.map_append,List.map_map]
  have eq := ok.keys
  rw [variantKeys,eq,List.map_map]
  rfl

theorem Calls.noRequests {calls : Calls D f} (h : calls.requests = []) (v : calls.views = [])
    (c : calls.cleanups = []) (p : calls.published = []) (g : calls.guards = []) (l : calls.captures = [])
    (r : calls.regions = []) (fix : calls.fixed = []) (rc : calls.caseReads = []) (z : Instance D f)
    (keys : (calls.inputs z).variants.flatMap VariantCell.keys = calls.paths.map Control.VariantPaths.key)
    (covered : calls.direct = true → Positions.direct z.frame f = true) : calls.Supports z := by
  refine ⟨?_,?_,?_,?_,keys,?_,?_,covered,?_,?_,?_⟩ <;> simp [Positions.Supports,h,v,c,p,g,l,r,fix,rc]

def Calls.empty (D : Declarations) (f : Language.Function) : Calls D f :=
  ⟨fun _ => .empty,fun _ => none,false,none,[],fun _ => none,fun _ => none,by intros; contradiction,fun _ => none,
    fun _ => none,by intros; contradiction,[],[],[],[],[],[],[],[],[],fun _ _ _ => none,fun _ _ => none,fun _ _ _ _ => none⟩

def Calls.fixedRead (calls : Calls D f) (r : Positions.RequestAt) :
    Option (Σ key, PLift (∀ z : Instance D f, calls.Supports z →
      (FixedRead.mk r key).valid z.frame (calls.inputs z))) :=
  calls.fixed.attach.findSome? fun ⟨item,mem⟩ =>
    if h : item.request = r then some ⟨item.key,⟨fun z support => by
      rw [← h]
      exact support.fixed item mem⟩⟩
    else none

def Calls.capture (calls : Calls D f) (r : Positions.RequestAt) :
    Option (Σ key, PLift (∀ z : Instance D f, calls.Supports z →
      (Capture.mk r key).valid z.frame (calls.inputs z))) :=
  calls.captures.attach.findSome? fun ⟨item,mem⟩ =>
    if h : item.request = r then some ⟨item.target,⟨fun z support => by
      rw [← h]
      exact support.captures item mem⟩⟩
    else none

def Calls.guardFor (calls : Calls D f) (r : Positions.RequestAt) (control : Bool) :
    Option (Σ ref, PLift (∀ z : Instance D f, calls.Supports z →
      r.guarded z.frame (calls.inputs z) ref control)) :=
  calls.guards.attach.findSome? fun ⟨item,mem⟩ =>
    if h : item.1 = r ∧ item.2.2 = control then
      some ⟨item.2.1,⟨fun z support => by
        rw [← h.1,← h.2]
        exact support.guards item mem⟩⟩
    else none

def Calls.view (calls : Calls D f) (r : Positions.RequestAt) :
    Option (Σ dom, PLift (∀ z : Instance D f, calls.Supports z →
      r.view z.frame (calls.inputs z) dom)) :=
  calls.views.attach.findSome? fun ⟨item,mem⟩ =>
    if h : item.1 = r then some ⟨item.2,⟨fun z support => by rw [← h]; exact support.views item mem⟩⟩
    else none

/-- A direct result with declared contents can name its payload without an
    intervening dereference. An alias still uses its own source name. -/
def Positions.PublishedAt.label (r : Positions.PublishedAt) : Borrow.Places.Path :=
  match r.part,r.contents with
  | none,some pre =>
    if !pre.isEmpty && !pre.contains .behind then pre ++ r.path else .behind :: r.path
  | _,_ => .behind :: r.path

/-- The layout certificate describes a possible use. The live link
    identifies the call that supplied the share, and the exact component. -/
def Positions.PublishedAt.linked (r : Positions.PublishedAt) (q : State) :
    Option (PLift (∀ {D : Declarations} (F : Frame D) args, r.valid F args →
      SharedResult F args q r.root (resolve F r.ty) r.cap ∧
      (∀ i path, q.publishedName args r.root i path = (i,q.publishedPath args i path)) ∧
      q.publishedPath args r.root (.behind :: r.path) = r.label)) := do
  match link : q.links r.root [], part : r.part with
  | some (.returned id _ []), none =>
    if same : id = r.entry then
      return ⟨fun F args ⟨payload,rule,_⟩ => by
        subst id
        rw [part] at rule
        refine ⟨.whole (.direct link) (by rw [rule]; rfl),fun i path => by simp [State.publishedName,link],?_⟩
        cases contents : r.contents <;>
          simp [State.publishedPath,label,part,payload,contents,link,rule]⟩
    else none
  | some (.projected id path), some trail =>
    if same : id = r.entry ∧ path = trail then
      return ⟨fun F args ⟨payload,rule,_⟩ => by
        rw [part] at rule
        obtain ⟨fields,rule,mem,_,ty⟩ := rule
        rw [same.1,same.2] at link
        refine ⟨.field (.component link) rule mem ty,fun i path => by simp [State.publishedName,link],?_⟩
        cases contents : r.contents <;> simp [State.publishedPath,label,part,payload,contents,link]⟩
    else none
  | _,_ => none

structure Receipt (D : Declarations) (f : Language.Function) (calls : Calls D f) (q : State)
    (r : Positions.AccessAt) where
  root : Local
  cap : Bool
  name : Local
  label : Borrow.Places.Path
  typed : ∀ z : Instance D f, calls.Supports z →
    SharedResult z.frame (calls.inputs z) q root (resolve z.frame r.ty) cap ∧
    (∀ {c off}, Projection z.frame r.base r.place (.behind :: r.path) c off →
      Location z.frame q false r.place root off r.base (.behind :: r.path) c) ∧
    q.publishedName (calls.inputs z) root r.base (.behind :: r.path) = (name,label) ∧
    r.valid z.frame cap

def Calls.received (calls : Calls D f) (q : State) (r : Positions.AccessAt) :
    Option (Receipt D f calls q r) :=
  calls.published.attach.findSome? fun
    | ⟨.view u,mem⟩ => do
      if use : u.toAccessAt = r then
        if let some (.stored id trail a slot) := q.links u.root [] then
          if ok : r.base = u.root ∧ u.part = some trail ∧ id = u.entry ∧
              q.links u.root [] = some (.stored id trail a slot) then
            let key := (q.storedName u.root r.path).getD (r.base,.behind :: r.path)
            return ⟨u.root,u.cap,key.1,key.2,fun z support => by
              have valid : u.valid z.frame (calls.inputs z) := support.published _ mem
              obtain ⟨base,part,rfl,link⟩ := ok
              refine ⟨?_,?_,?_,by rw [← use]; exact valid.2.2⟩
              · rw [← use]
                have rule := valid.2.1
                rw [part] at rule
                obtain ⟨fields,rule,mem,_,ty⟩ := rule
                exact .field (.saved link) rule mem ty
              · intro c off pr
                rw [← base]
                exact .direct pr
              · simp [State.publishedName,link,base,key]⟩
        let origin ← u.linked q
        if direct : r.base = u.root then
          return ⟨u.root,u.cap,r.base,u.label,fun z support => by
            have valid : u.valid z.frame (calls.inputs z) := support.published _ mem
            obtain ⟨share,name,label⟩ := origin.down _ _ valid
            refine ⟨by rw [← use]; exact share,?_,?_,by rw [← use]; exact valid.2.2⟩
            · intro c off pr
              rw [← direct]
              exact .direct pr
            · rw [name,direct,← use]
              exact congrArg (Prod.mk _) label⟩
        else
          match address : q.links r.base [] with
          | some (.address ref) =>
            if ok : ref.root = u.root ∧ ref.offset = 0 then
              return ⟨u.root,u.cap,r.base,.behind :: r.path,fun z support => by
                have valid : u.valid z.frame (calls.inputs z) := support.published _ mem
                obtain ⟨share,name,_⟩ := origin.down _ _ valid
                refine ⟨by rw [← use]; exact share,?_,?_,by rw [← use]; exact valid.2.2⟩
                · intro c off pr
                  have alias : q.alias r.base = some ref := by simp [State.alias,address]
                  simpa only [ok.1,ok.2,Nat.zero_add] using Location.derived (stack := false) alias pr
                · rw [name]
                  cases contents : (calls.inputs z).contents r.base 0 <;> simp [State.publishedPath,address,contents]⟩
            else none
          | _ => none
      else none
    | _ => none

/-- A whole-cell cleanup needs a complete writable footprint. The
    request identifies the same holder at every admissible layout.
    Individual writable fields only authorize subobject cleanup. -/
def Calls.cleanup (calls : Calls D f) (q : State) (i : Local) (path : Borrow.Places.Path) :
    Option (PLift (∀ z : Instance D f, calls.Supports z →
      q.exclusiveCell (calls.inputs z) i path = true)) := do
  if let some direct := calls.exclusive i then
    if ne : path ≠ [] then
      return ⟨fun z _ => by
        simp [State.exclusiveCell,List.contains_iff_mem.mp (direct.down z).1,(direct.down z).2,ne]⟩
  match link : q.links i [] with
  | some (.captured a d) =>
    if access : (a,d) ∈ calls.cleanups ∧ (path ≠ [] ∨
        (calls.requests.any fun r => decide (r.owner = a ∧ r.slot = d)) = true) then
      return ⟨fun z support => by
        have owns : writable (calls.inputs z) a d := List.all_eq_true.mp support.cleanups _ access.1
        unfold State.exclusiveCell
        rw [Bool.or_eq_true]
        right
        cases val : (calls.inputs z).nested a d with
        | some => simpa [link,writable,val] using owns
        | none =>
          rcases access.2 with ne | whole
          · simpa [link,writable,val,ne] using owns
          · obtain ⟨r,mem,ok⟩ := List.any_eq_true.mp whole
            obtain ⟨ea,ed⟩ := of_decide_eq_true ok
            obtain ⟨_,cap,has,_⟩ := support.requests r mem
            rw [ea,ed,val] at has
            contradiction⟩
    else none
  | _ => none

def Calls.writeProjection (calls : Calls D f) (a d i : Local) (ty : Ty)
    (trail : Borrow.Places.Path) (p : Place) (t : Ty) :
    Option (PLift (∀ z : Instance D f, calls.Supports z → ∃ off,
      Projection z.frame i p (.behind :: trail) (resolve z.frame t) off)) := do
  let r : Positions.RequestAt := ⟨⟨i,ty,trail,p,.write t⟩,a,d⟩
  if requested : calls.requests.any fun u => decide (u = r) then
    return ⟨fun z support => by
      obtain ⟨_,_,_,_,off,project,_⟩ := support.requests r (member requested)
      exact ⟨off,project⟩⟩
  if let some ⟨_,field⟩ := calls.guardFor r false then
    return ⟨fun z support => by
      obtain ⟨_,_,_,_,_,g,_,_,_,project,eq,_⟩ := field.down z support
      have ty : g.ty = resolve z.frame t := eq
      exact ⟨g.offset,by rw [← ty]; exact project⟩⟩
  let ⟨_,view⟩ ← calls.view r
  return ⟨fun z support => by
    obtain ⟨_,_,cell,_,_,_,project,_,eq,_⟩ := view.down z support
    exact ⟨cell.offset,by rw [← eq]; exact project⟩⟩

/-- A physical jump must re-establish the projected successor invariant
    after substitution. There is no such edge for a straight program. -/
structure Exit (D : Declarations) (f : Language.Function) where
  edge : Instance D f → Edge
  rows : List (Nat × Trace)
  trackBounds : Bool := false
  exactRows : ∀ z, (edge z).exits = rows
  stops : ∀ i, Option (PLift (∀ z, (edge z).Stops i)) := fun _ => none
  transfer : ∀ atRow pc k q, Option (PLift (∀ z, (edge z).accepts atRow pc k q))
  leave : ∀ depth q xs, Option (PLift (∀ z, (edge z).leaves depth q xs)) := fun _ _ _ => none

def Exit.terminal (D : Declarations) (f : Language.Function) : Exit D f where
  edge _ := Storage.Linear.terminal
  rows := []
  exactRows _ := rfl
  transfer _ _ _ _ := none

/-- A block or loop has a single continuation for every allowed
    substitution. Each exit must justify that continuation with the
    remaining source trace and the current initialization facts. -/
def Exit.enter (dst : Exit D f) {resume : State → Trace → Prop}
    (check : (q : State) → (xs : Trace) → Option (PLift (resume q xs))) : Exit D f where
  edge z := (dst.edge z).enter resume
  rows := []
  trackBounds := dst.trackBounds
  exactRows _ := rfl
  transfer _ _ _ _ := none
  leave
    | none | some 0 => fun q xs => (check q xs).map fun proof => ⟨fun _ => proof.down⟩
    | some (k+1) => dst.leave (some k)

def Exit.after (dst : Exit D f) (id : Nat) : Exit D f where
  edge z := (dst.edge z).after id
  rows := []
  trackBounds := dst.trackBounds
  exactRows _ := rfl
  transfer
    | none => dst.transfer (some id)
    | some _ => fun _ _ _ => none

structure Operation (D : Declarations) (f : Language.Function) (calls : Calls D f) (q : State)
    (stmt : Statement) where
  target : Local
  result : Ty
  types : List Ty
  ops : List Operand
  slot : ∀ z : Instance D f, local_type z.frame target = some (resolve z.frame result)
  typed : ∀ z : Instance D f, Computation z.frame (calls.inputs z) q target stmt ops
    (types.map (resolve z.frame)) (resolve z.frame result)

/-- Each excluded constructor has an empty field at every instantiation.
    Use the regularity proof for this exact field in the local type table. -/
def emptyField (D : Declarations) (f : Language.Function) (t : Ty) : Bool :=
  ((local_types f).any fun u => decide (u = t)) && decide (variants D f.generics t = some [])

def emptyPayload (D : Declarations) (f : Language.Function) (vs : List (List Ty)) (k : Nat) : Bool :=
  vs[k]?.any fun ts => ts.any (emptyField D f)

theorem emptyPayload_sound {vs k} (z : Instance D f) (fail : emptyPayload D f vs k) :
    Encoding.emptyPayload D (vs.map (List.map (resolve z.frame))) k = true := by
  simp only [emptyPayload,Option.any_eq_true,List.any_eq_true] at fail
  obtain ⟨ts,hit,u,inFields,empty⟩ := fail
  simp only [emptyField,Bool.and_eq_true,decide_eq_true_eq] at empty
  obtain ⟨field,declared⟩ := z.declaration (member empty.1) empty.2
  obtain ⟨c,res,layout⟩ := z.valid.layout u (member empty.1)
  have bad := field.empty declared
  have has : (layout_of D (resolve z.frame u)).isSome = true := by
    rw [resolve_eq (F := z.frame) res,layout]
    rfl
  have impossible : Encoding.empty D 8 (resolve z.frame u) = true := by
    rw [Encoding.empty,bad,Bool.true_or]
  simp only [Encoding.emptyPayload,List.getElem?_map,hit,Option.map_some,Option.any_some]
  exact List.any_eq_true.mpr
    ⟨_,List.mem_map.mpr ⟨u,inFields,rfl⟩,Bool.and_eq_true_iff.mpr ⟨has,impossible⟩⟩

def tags (D : Declarations) (f : Language.Function) (vs : List (List Ty)) :=
  ((List.range vs.length).filter fun k =>
    !emptyPayload D f vs k).map fun k => Value.int .u32 (.pos k)

theorem possibleTags {vs q i} (z : Instance D f) (mem : t ∈ local_types f)
    (types : variants D f.generics t = some vs) (nonempty : vs ≠ []) :
    Predicts z.frame q x (.assign x (.variant_of (.copy i))) [.copy i] [resolve z.frame t]
      (some (tags D f vs)) := by
  obtain ⟨reg,actual⟩ := z.declaration mem types
  have compat := reg.compatible actual (by simp [nonempty])
  intro l args v known read typed result
  have ok := Results.possibleTags actual compat l args v known read typed result
  obtain ⟨k,h,rfl⟩ := List.mem_map.mp ok
  obtain ⟨bound,possible⟩ := List.mem_filter.mp h
  simp only [List.mem_range,List.length_map] at bound
  apply List.mem_map.mpr
  refine ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr bound,?_⟩,rfl⟩
  cases fail : emptyPayload D f vs k
  · rfl
  rw [emptyPayload_sound z fail] at possible
  contradiction

/-- Use only declarations covered by the existing instance. Intermediate
    field types need not have the same representation in different frames. -/
def localParents (D : Declarations) (f : Language.Function) : Place → Bool
  | .field_of p _ _ =>
      (Positions.result D f.generics p).any (fun t =>
        (local_types f).any fun u => decide (u = t)) && localParents D f p
  | _ => true

theorem Instance.projected {a p path c off} (z : Instance D f)
    (pr : Projection z.frame a p path c off) (parents : localParents D f p)
    (ty : Positions.result D f.generics p = some t) : resolve z.frame t = c := by
  induction pr generalizing t with
  | base read =>
    simp only [Positions.result,Option.some.injEq] at ty
    subst t
    exact resolve_eq read
  | member _ _ _ _ _ table selected atField ih =>
    rw [Positions.result] at ty
    obtain ⟨parent,res,rest⟩ := Option.bind_eq_some_iff.mp ty
    obtain ⟨vs,types,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨ts,variant,field⟩ := Option.bind_eq_some_iff.mp rest
    simp only [localParents,res,Option.any_some,Bool.and_eq_true] at parents
    have mapped := (z.declaration (member parents.1) types).2
    rw [ih parents.2 res,table] at mapped
    cases Option.some.inj mapped
    rw [List.getElem?_map,variant,Option.map_some] at selected
    cases Option.some.inj selected
    rw [List.getElem?_map,field,Option.map_some] at atField
    exact Option.some.inj atField

def excludedAt (D : Declarations) (f : Language.Function) (p : Place) (k : Nat) : Bool :=
  (Positions.result D f.generics p).any fun t =>
    ((local_types f).any fun u => decide (u = t)) && localParents D f p &&
      (variants D f.generics t).any fun vs => decide (vs ≠ []) && emptyPayload D f vs k

theorem excludedAt_sound {a p path c off k} (z : Instance D f)
    (pr : Projection z.frame a p path c off) (h : excludedAt D f p k)
    (actual : ∃ fs, HasType D c (.aggregate c k fs)) : False := by
  simp only [excludedAt,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨ty,res,⟨mem,parents⟩,vs,shape,nonempty,bad⟩ := h
  obtain ⟨reg,types⟩ := z.declaration (member mem) shape
  have compatible := reg.compatible types (by simp [nonempty])
  apply Encoding.excluded_sound _ actual
  rw [Encoding.excluded,← z.projected pr parents res,types]
  exact Bool.and_eq_true_iff.mpr ⟨compatible,emptyPayload_sound z bad⟩

abbrev Prediction (D : Declarations) (f : Language.Function) (q : State) (x : Local)
    (stmt : Statement) (ops : List Operand) (types : List Ty) :=
  Σ out, PLift (∀ z : Instance D f,
    Predicts z.frame q x stmt ops (types.map (resolve z.frame)) out)

def closedOperand : Operand → Bool
  | .copy _ => true
  | .constant t _ => closed t

theorem readClosed {a} (h : closedOperand a) (z : Instance D f) (l : Locals) :
    Denotation.read (context_for z.frame) l a = Denotation.read ⟨D,[]⟩ l a := by
  cases a with
  | copy => rfl
  | constant t n =>
    simp only [Denotation.read,scalar_value,has_type,type_layout,concrete,context_for,
      closed_eq D.target z.frame.environment [] (show closed t from h)]

/-- Use register predictions to evaluate a closed operation once.
    Both operand reads and the Rattle type test are independent of
    the type arguments, even inside a generic function. -/
def fixedBinary (D : Declarations) (f : Language.Function) (q : State)
    (op : BinaryOp) (t : Ty) (a b : Operand) :
    Option {v : Value // ∀ z : Instance D f, ∀ l, q.Facts l →
      evaluate (context_for z.frame) l (.binary op t a b) = gives v} := do
  if ok : closed t = true ∧ closedOperand a = true ∧ closedOperand b = true then
    let ⟨v,h⟩ ← Results.exactBinary ⟨D,[]⟩ q op t a b
    return ⟨v,fun z l facts => by
      simp only [evaluate,read_as,readClosed ok.2.1 z,readClosed ok.2.2 z]
      simpa only [evaluate,read_as,has_type,type_layout,concrete,context_for,
        closed_eq D.target z.frame.environment [] ok.1]
        using h l facts⟩
  else none

def propagate (D : Declarations) (f : Language.Function) (q : State) (x : Local) :
    (stmt : Statement) → (ops : List Operand) → (types : List Ty) →
      Prediction D f q x stmt ops types
  | .assign y (.operand (.constant t n)),[op],_ => Id.run do
    if h : x = y ∧ op = .constant t n ∧ closed t = true then
      match val : scalar_value ⟨D,[]⟩ t n with
      | some v =>
        return ⟨some [v],⟨fun z => by
          obtain ⟨rfl,rfl,fixed⟩ := h
          apply Results.literal
          have same := closed_eq D.target z.frame.environment [] fixed
          have actual : scalar_value (context_for z.frame) t n = some v := by
            simpa only [scalar_value,has_type,type_layout,concrete,context_for,same] using val
          simp [Results.run,Results.runIn,evaluate,Denotation.read,actual,gives]⟩⟩
      | none => pure ()
    return ⟨none,⟨fun _ => .unknown⟩⟩
  | .assign y (.operand (.copy i)),[.copy j],_ => Id.run do
    if h : x = y ∧ i = j then
      match known : q.possible i with
      | some vs =>
        return ⟨some vs,⟨fun z => by
          obtain ⟨rfl,rfl⟩ := h
          intro l _ v state _ _ result
          obtain ⟨_,w,mem,get⟩ := state.known i vs known
          have eq := result _ rfl rfl
          simp [evaluate,Denotation.read,get,gives] at eq
          rwa [← eq]⟩⟩
      | none => pure ()
    return ⟨none,⟨fun _ => .unknown⟩⟩
  | .assign y (.binary op t (.copy i) (.constant u bits)),ops,ts => Id.run do
    if h : x = y ∧ ops = [.copy i,.constant u bits] ∧ ts = [t,t] ∧
        closed t = true ∧ closed u = true ∧ compareOp op = true then
      match left : Ranges.comparedLink q 8 i [],right : scalar_value ⟨D,[]⟩ u bits with
      | some ref,some (.int k (.pos n)) =>
        if ty : concrete_type D.target [] t = some (.scalar (.int k)) then
          match answer : Ranges.determined op k n ref with
          | some bit =>
            return ⟨some [.bool bit],⟨fun z => by
              obtain ⟨rfl,rfl,rfl,a,b,cmp⟩ := h
              have actual : concrete (context_for z.frame) t = some (.scalar (.int k)) :=
                (closed_eq D.target z.frame.environment [] a).trans ty
              have value : scalar_value (context_for z.frame) u bits = some (.int k (.pos n)) := by
                simpa only [scalar_value,has_type,type_layout,concrete,context_for,
                  closed_eq D.target z.frame.environment [] b] using right
              simp only [List.map_cons,List.map_nil,resolve_eq (F := z.frame) actual]
              exact Ranges.predictComparison cmp actual value left answer⟩⟩
          | none => pure ()
        else pure ()
      | _,_ => pure ()
    return ⟨none,⟨fun _ => .unknown⟩⟩
  | .assign y (.truncating_cast t u (.copy i)),[.copy j],_ => Id.run do
    if h : x = y ∧ i = j ∧ closed t = true ∧ closed u = true then
      match known : q.possible i with
      | some vs =>
        let rv := Rvalue.truncating_cast t u (.copy i)
        return ⟨some (vs.filterMap (Results.runIn ⟨D,[]⟩ rv)),⟨fun z => by
          obtain ⟨rfl,rfl,a,b⟩ := h
          have same : Results.runIn ⟨D,[]⟩ rv = Results.run z.frame rv := by
            funext w
            simp only [Results.run,Results.runIn,rv,evaluate,cast_by,read_as,Denotation.read,
              has_type,type_layout,concrete,context_for,closed_eq D.target z.frame.environment [] a,
              closed_eq D.target z.frame.environment [] b]
          rw [same]
          exact Results.propagated rfl rfl known⟩⟩
      | none => pure ()
    return ⟨none,⟨fun _ => .unknown⟩⟩
  | .assign y (.variant_of (.copy i)),[.copy j],[t] => Id.run do
    if h : x = y ∧ i = j ∧ ((local_types f).any fun u => decide (u = t)) = true then
      match shape : variants D f.generics t with
      | some vs =>
        if has : vs ≠ [] then
          return ⟨some (Results.restrictTags q i (tags D f vs)),⟨fun z => by
            obtain ⟨rfl,rfl,mem⟩ := h
            exact Results.restrictTags_sound (possibleTags z (member mem) shape has)⟩⟩
      | none => pure ()
    return ⟨none,⟨fun _ => .unknown⟩⟩
  | _,_,_ => ⟨none,⟨fun _ => .unknown⟩⟩

def prediction (D : Declarations) (f : Language.Function) (q : State) (x : Local)
    (stmt : Statement) (ops : List Operand) (types : List Ty) :
    Prediction D f q x stmt ops types := Id.run do
  if let .assign _ (.binary op t a b) := stmt then
    if h : stmt = .assign x (.binary op t a b) ∧ ops = [a,b] then
      if let some ⟨v,exactValue⟩ := fixedBinary D f q op t a b then
        return ⟨some [v],⟨fun z => by
          obtain ⟨rfl,rfl⟩ := h
          intro l _ w facts _ _ result
          have eq := (exactValue z l facts).symm.trans (result _ rfl rfl)
          simp [gives] at eq
          subst w
          exact List.mem_singleton_self _⟩⟩
  return propagate D f q x stmt ops types

theorem fixed (z : Instance D f) {c : Concrete} (ok : closed t)
    (ty : concrete_type D.target [] t = some c) :
    concrete (context_for z.frame) t = some c :=
  (closed_eq D.target z.frame.environment [] ok).trans ty

/-- A strict arithmetic operation needs a defined Rattle evaluation
    and an encodable result at the actual destination type. -/
def computedBinary (D : Declarations) (f : Language.Function) (calls : Calls D f) (q : State)
    (x : Local) (op : BinaryOp) (t : Ty) (a b : Operand) :
    Option (Operation D f calls q (.assign x (.binary op t a b))) := do
  let ⟨v,value⟩ ← fixedBinary D f q op t a b
  let u ← operandTy f a
  let w ← operandTy f b
  let result ← (local_types f)[x]?.map (normalize f.generics)
  match ty : concrete_type D.target [] result with
  | some c =>
    if h : closed result = true ∧ (layout_of D c).isSome = true ∧
        ((layout_for D c).encode 0 v).isSome = true ∧
        (local_types f)[x]?.map (normalize f.generics) = some (normalize f.generics result) then
      return ⟨x,result,[u,w],[a,b],fun z => z.compatible h.2.2.2,fun z => by
        have res := fixed z h.1 ty
        rw [resolve_eq (F := z.frame) res]
        exact .expression rfl fun l _ facts _ _ =>
          ⟨v,⟨Linear.valid h.2.1,Option.isSome_iff_exists.mp h.2.2.1⟩,value z l facts⟩⟩
    else none
  | none => none

def complement (D : Declarations) (f : Language.Function) (calls : Calls D f) (q : State)
    (x : Local) (t : Ty) (op : Operand) :
    Option (Operation D f calls q (.assign x (.unary .not t op))) := do
  if h : closed t = true ∧
      (local_types f)[x]?.map (normalize f.generics) = some (normalize f.generics t) then
    match a : concrete_type D.target [] t with
    | some c =>
      let ok ← integralOperand c
      return ⟨x,t,[t],[op],fun z => z.compatible h.2,fun z => by
        have ty := fixed z h.1 a
        simp only [List.map_cons,List.map_nil,resolve_eq (F := z.frame) ty]
        exact .pure rfl (complement_total ty ok.down)⟩
    | none => none
  else none

def wideMath (D : Declarations) (f : Language.Function) (calls : Calls D f) (q : State)
    (x : Local) (op : WideOp) (t : Ty) (left right : Operand) :
    Option (Operation D f calls q (.assign x (.intrinsic (.wide op t) [left,right]))) := do
  match shape : variants D f.generics t with
  | some [[value,flag]] =>
    let u := normalize f.generics value
    match a : concrete_type D.target [] u with
    | some (.scalar (.int k)) =>
      if h : (local_types f)[x]? = some t ∧ product D f.generics t = true ∧
          closed u = true ∧ normalize f.generics flag = .bool ∧ Arithmetic.overflowing op = true then
        return ⟨x,t,[u,u],[left,right],fun z => z.localTy h.1,fun z => by
          obtain ⟨slot,pair,ground,boolean,valid⟩ := h
          have mem := List.mem_of_getElem? slot
          obtain ⟨_,resolved,_⟩ := z.valid.layout t mem
          rw [← resolve_eq (F := z.frame) resolved] at resolved
          have actual : resolve z.frame u = .scalar (.int k) := resolve_eq (fixed z ground a)
          have num : resolve z.frame value = .scalar (.int k) :=
            (normalize_eq z.env value).symm.trans actual
          have bit : resolve z.frame flag = .scalar .bool := by
            rw [← normalize_eq z.env flag,boolean]
            rfl
          obtain ⟨reg,table⟩ := z.declaration mem shape
          simp only [List.map_cons,List.map_nil,num,bit] at table
          have ctor := representable_sound table (k := 0) (ts := [.scalar (.int k),.scalar .bool])
            rfl (reg.variant _ table _ _ rfl)
          simp only [List.map_cons,List.map_nil,actual]
          exact .pure rfl (Arithmetic.wide ⟨_,ctor⟩ rfl resolved (product_sound z.env resolved pair) valid)⟩
      else none
    | _ => none
  | _ => none

def inspect (D : Declarations) (f : Language.Function) (calls : Calls D f) (q : State) :
    (stmt : Statement) → Option (Operation D f calls q stmt)
  | .assign x (.address_of (.deref (.copy i) ty)) =>
    if ok : (local_types f)[x]?.map (normalize f.generics) = some .raw_pointer ∧
        (local_types f)[i]?.map (normalize f.generics) = some .raw_pointer ∧
        (Positions.uses f).any (fun u => decide (u = (.deref (.copy i) ty,none))) = true then
      some ⟨x,.raw_pointer,[.raw_pointer],[.copy i],fun z => z.compatible ok.1,fun z => by
        obtain ⟨_,_,pr,_⟩ := Positions.select z.positions (member ok.2.2)
          (show Positions.name (.deref (.copy i) ty) = some (i,ty,[]) by rfl) (.inr rfl)
        cases pr with
        | base concrete => exact .pure rfl (Linear.pointer_address z.frame i concrete (.inl rfl))⟩
    else none
  | .assign x (.table_pointer i) =>
    if h : (local_types f)[x]?.map (normalize f.generics) = some .non_null ∧
        ((tableUses f).any fun n => decide (n = i)) = true then
      some ⟨x,.non_null,[],[],fun z => z.compatible h.1,fun z => by
        have declared := z.tables i (member h.2)
        unfold tableAt at declared
        split at declared <;> try contradiction
        exact .symbol (.table (by assumption))⟩
    else none
  | .assign x (.function_pointer (.function id [])) =>
    if h : (local_types f)[x]?.map (normalize f.generics) = some .non_null then
      some ⟨x,.non_null,[],[],fun z => z.compatible h,fun _ => .symbol (.function id)⟩
    else none
  | .assign x (.intrinsic (.transmute (.generic a) (.generic b)) [op]) =>
    if h : ((plainCasts f).any fun p => decide (p = (a,b))) = true ∧
        (local_types f)[x]? = some (.generic b) then
      some ⟨x,.generic b,[.generic a],[op],fun z => z.localTy h.2,fun z => by
        have layout := z.casts (a,b) (member h.1)
        exact .pure rfl (ByteViews.total layout.source layout.target layout.inputLayout
          layout.outputLayout layout.input layout.output layout.width)⟩
    else none
  | .assign x (.rounding_cast .strict t u op) => do
    match a : concrete_type D.target [] t, b : concrete_type D.target [] u with
    | some (.scalar (.int _)),some (.scalar (.float _)) =>
      if h : closed t = true ∧ closed u = true ∧
          (local_types f)[x]?.map (normalize f.generics) = some (normalize f.generics u) then
        return ⟨x,u,[t],[op],fun z => z.compatible h.2.2,fun z => by
          have src := fixed z h.1 a
          have dst := fixed z h.2.1 b
          simp only [List.map_cons,List.map_nil,resolve_eq (F := z.frame) src,resolve_eq (F := z.frame) dst]
          exact .pure rfl (Floating.integer_total src dst)⟩
      else none
    | _,_ => none
  | .assign x (.truncating_cast t u op) => do
    match a : concrete_type D.target [] t, b : concrete_type D.target [] u with
    | some c,some (.scalar (.int j)) =>
      let ok ← integralOperand c
      if h : closed t = true ∧ closed u = true ∧
          (local_types f)[x]?.map (normalize f.generics) = some (normalize f.generics u) then
        return ⟨x,u,[t],[op],fun z => z.compatible h.2.2,fun z => by
          have src := fixed z h.1 a
          have dst := fixed z h.2.1 b
          simp only [List.map_cons,List.map_nil,resolve_eq (F := z.frame) src,resolve_eq (F := z.frame) dst]
          exact .pure rfl (truncation_total src dst ok.down)⟩
      else none
    | _,_ => none
  | .assign x (.unary .not t op) => complement D f calls q x t op
  | .assign x (.binary op t left right) => do
    if let some F := calls.model then
      if let .copy i := left then
        if h : op = .sub .strict ∧ t = .usize ∧ left = .copy i ∧
            (local_types f)[x]?.map (normalize f.generics) = some .usize then
          if let some ⟨_,bound⟩ := Numeric.difference F q x i right then
            return ⟨x,.usize,[.usize,.usize],[left,right],
              fun z => z.compatible (t := .usize) h.2.2.2,fun z => by
                obtain ⟨rfl,rfl,rfl,_⟩ := h
                exact (bound.down z.frame).typed⟩
    match a : concrete_type D.target [] t with
    | some (.scalar .bool) =>
      if h : closed t = true ∧ booleanOp op = true ∧
          (local_types f)[x]?.map (normalize f.generics) = some .bool then
        return ⟨x,.bool,[t,t],[left,right],fun z => z.compatible h.2.2,fun z => by
          have src := fixed z h.1 a
          simp only [List.map_cons,List.map_nil,resolve_eq (F := z.frame) src]
          exact .pure rfl (boolean_total h.2.1 src)⟩
      else none
    | some (.scalar (.int k)) =>
      if shift : wrappingShift op then
        let u ← operandTy f right
        match b : concrete_type D.target [] u with
        | some (.scalar (.int j)) =>
          if h : closed t = true ∧ closed u = true ∧
              (local_types f)[x]?.map (normalize f.generics) = some (normalize f.generics t) then
            return ⟨x,t,[t,u],[left,right],fun z => z.compatible h.2.2,fun z => by
              have src := fixed z h.1 a
              have amt := fixed z h.2.1 b
              simp only [List.map_cons,List.map_nil,resolve_eq (F := z.frame) src,resolve_eq (F := z.frame) amt]
              exact .pure rfl (shift_total shift src)⟩
          else none
        | _ => none
      else
        let u := if compareOp op then Ty.bool else t
        if h : closed t = true ∧ (compareOp op || integerOp op) = true ∧
            (local_types f)[x]?.map (normalize f.generics) = some (normalize f.generics u) then
          return ⟨x,u,[t,t],[left,right],fun z => z.compatible h.2.2,fun z => by
            have src := fixed z h.1 a
            have dst : resolve z.frame u = (if compareOp op then .scalar .bool else .scalar (.int k)) := by
              unfold u
              split
              · rfl
              · exact resolve_eq src
            simp only [List.map_cons,List.map_nil,resolve_eq (F := z.frame) src,dst]
            exact .pure rfl (binary_total h.2.1 src)⟩
        else computedBinary D f calls q x op t left right
    | _ => none
  | .assign x (.variant_of (.copy i)) => do
    match src : (local_types f)[i]? with
    | some t =>
      match shape : variants D f.generics t with
      | some vs =>
        if h : (local_types f)[x]? = some (.int .u32) ∧ vs ≠ [] ∧ vs.length ≤ 2^32 then
          return ⟨x,.int .u32,[t],[.copy i],fun z => z.localTy h.1,fun z => by
            obtain ⟨reg,actual⟩ := z.declaration (List.mem_of_getElem? src) shape
            exact .pure rfl (reg.observe actual (by simp [h.2.1]) (by simpa using h.2.2))⟩
        else none
      | none => none
    | none => none
  | .assign x (.construct t k ops) => do
    if slot : (local_types f)[x]? = some t then
      match h : variants D f.generics t with
      | none => none
      | some vs =>
        match hv : vs[k]? with
        | none => none
        | some ts => return ⟨x,t,fieldRegisters f q ts ops,ops,fun z => z.localTy slot,
            fun z => z.construct ops slot h hv⟩
    else none
  | .assign x (.intrinsic (.wide op t) [left,right]) => wideMath D f calls q x op t left right
  | .assign x (.const_value i) =>
    match entry : f.generics.terms[i - f.generics.parameter_count]? with
    | some (.const_term n) =>
      if h : (local_types f)[x]?.map (normalize f.generics) = some .usize ∧
          f.generics.parameter_count ≤ i ∧ fits_usize D.target n = true ∧
          fits (unsigned_word D.target) (.pos n) = true then
        some ⟨x,.usize,[],[],fun z => z.compatible h.1,fun z => by
          have found := const_lookup z.env h.2.1 entry h.2.2.1
          exact .pure rfl (Arithmetic.word h.2.2.2 (fun _ => by
            rw [evaluate]
            change Language.bind (Language.bind (lookup z.frame.environment i) as_const) _ = _
            rw [found]
            rfl))⟩
      else none
    | _ => none
  | .assign x (.intrinsic (.repeat t) [op]) =>
    match selected : arrayElement f.generics t with
    | none => none
    | some elem =>
      if h : (local_types f)[x]? = some t then
        some ⟨x,t,[elem],[op],fun z => z.localTy h,fun z => by
          obtain ⟨c,res,layout⟩ := z.valid.layout t (List.mem_of_getElem? h)
          obtain ⟨n,rfl,_⟩ := arrayElement_sound z.env res selected
          rw [resolve_eq (F := z.frame) res]
          exact .pure rfl (array_repeat (Layouts.arrayFits_of_layout layout) res op)⟩
      else none
  | .assign x (.intrinsic .addr [op]) =>
    if h : (local_types f)[x]?.map (normalize f.generics) = some .usize then
      some ⟨x,.usize,[.raw_pointer],[op],fun z => z.compatible h,
        fun _ => .pure rfl Arithmetic.addressBits⟩
    else none
  | .assign x (.operand op) => do
    if let .copy y := op then
      if restored : (local_types f)[x]?.map (normalize f.generics) = some .non_null ∧
          (local_types f)[y]?.map (normalize f.generics) = some .raw_pointer ∧
          (q.links y []).any Link.nonNull = true ∧ op = .copy y then
        return ⟨x,.non_null,[.raw_pointer],[op],fun z => z.compatible restored.1,fun z => by
          obtain ⟨_,ty,link,rfl⟩ := restored
          refine .expression rfl fun l vs facts read args =>
            Linear.operand_total z.frame (.scalar .non_null) (.copy y) l vs read
              (Linear.registerTypes_sound facts read ?_)
          have slot : local_type z.frame y = some (.scalar .raw_pointer) := z.compatible (t := .raw_pointer) ty
          change ArgumentTypes D [.scalar .raw_pointer] vs at args
          simpa only [Linear.registerTypes,Linear.registerType,Coverage.operandTy,
            State.operandLinks,slot,link,and_self,↓reduceIte] using args⟩
    match h : (local_types f)[x]? with
    | none => none
    | some ty =>
      if raw : normalize f.generics ty = .raw_pointer ∧ operandTy f op = some .non_null then
        some ⟨x,.raw_pointer,[.non_null],[op],fun z =>
          z.compatible (by rw [h,Option.map_some,raw.1]; rfl),fun z =>
          .pure rfl (Linear.raw_operand z.frame op)⟩
      else some ⟨x,ty,[ty],[op],fun z => z.localTy h,fun z =>
          .pure rfl (Linear.operand_total z.frame (resolve z.frame ty) op)⟩
  | .call x (.method (.known w) tr k []) ops => do
    let m : Method := ⟨w,tr,k⟩
    match sig : calls.methods m with
    | some (ts,t) =>
      if h : (local_types f)[x]?.map (normalize f.generics) = some (normalize f.generics t) ∧
          ((methodUses f).any fun key => decide (key = m)) = true then
        return ⟨x,t,ts,ops,fun z => z.compatible h.1,fun z => by
          obtain ⟨callee,found⟩ := Option.isSome_iff_exists.mp (z.methods m (member h.2))
          exact .invoke (.method found) (calls.selected m ts t sig z callee found)⟩
      else none
    | none => none
  | .call x (.indirect (.copy i)) ops => do
    match link : q.links i [] with
    | some (.functions ids) =>
      let (ts,t) ← ids.head?.bind calls.signature
      if eq : (local_types f)[x]?.map (normalize f.generics) = some (normalize f.generics t) ∧
          ∀ id ∈ ids, calls.signature id = some (ts,t) then
        return ⟨x,t,.non_null :: ts,.copy i :: ops,fun z => z.compatible eq.1,fun z =>
          .indirect link fun id mem => calls.declared id ts t (eq.2 id mem) z⟩
      else none
    | _ => none
  | .call x (.function id []) ops => do
    match sig : calls.signature id with
    | some (ts,t) =>
      if eq : (local_types f)[x]?.map (normalize f.generics) = some (normalize f.generics t) then
        return ⟨x,t,ts,ops,fun z => z.compatible eq,fun z =>
          .invoke .direct (calls.declared id ts t sig z)⟩
      else none
    | none => none
  | _ => none

/-- The ownership of a whole variable is independent of the type arguments.
    The slot must be initialized in every instance. -/
def resident (D : Declarations) (f : Language.Function) (hs : SymbolicHomes) (q : State)
    (i : Local) : Option (PLift (∀ z : Instance D f,
      ∃ c, Resident z.frame (homes hs z) q i c .value)) := do
  if let some (a,t) := hs.find? (fun h => q.owner h.1 == i) then
    if h : (hs.any fun u => decide (u = (a,t))) = true ∧ q.owner a = i ∧ q.filled a = true then
      return ⟨fun z => by
        obtain ⟨mem,rfl,filled⟩ := h
        exact ⟨_,.home (has z (member mem)) filled⟩⟩
    else none
  else
    match ty : (local_types f)[i]? with
    | some t =>
      if h : q.live i = true ∧ q.hidden i = false ∧ (∀ u ∈ hs, u.1 ≠ i) then
        return ⟨fun z => ⟨_,.register h.1 h.2.1 (z.localTy ty) (preserve z h.2.2)⟩⟩
      else none
    | none => none

theorem addressUse {hs : SymbolicHomes} {q base i path t a reads} (z : Instance D f)
    (checked : AddressUse (hs.map Prod.fst) q base i path (.scalar t) a reads) :
    AddressUse ((homes hs z).map Prod.fst) q base i path (resolve z.frame t) a reads := by
  rw [show (homes hs z).map Prod.fst = hs.map Prod.fst by
    simp [homes,List.map_map,Function.comp_def]]
  have scalar : resolve z.frame t = .scalar t := by cases checked <;> rfl
  rw [scalar]
  exact checked

/-- A known length can guide traversal even if the element layout
    still depends on the instantiation. -/
def arraySlot (D : Declarations) (f : Language.Function) (t : Ty) :
    Option (Σ n : Nat, PLift (∀ z : Instance D f, ∃ elem,
      resolve z.frame t = .array_of elem n ∧
      concrete (context_for z.frame) t = some (.array_of elem n) ∧ HasLayout D (.array_of elem n))) := do
  let elem ← arrayElement f.generics t
  let n ← arrayLength f.generics t
  if ok : ((stackTypes f.body).any fun y => decide (y = t)) = true ∧
      arrayElement f.generics t = some elem ∧ arrayLength f.generics t = some n then
    return ⟨n,⟨fun z => by
      obtain ⟨res,layout,_⟩ := z.home (member ok.1)
      obtain ⟨k,eq,extent⟩ := arrayElement_sound z.env res ok.2.1
      cases extent n ok.2.2
      rw [eq] at res layout
      exact ⟨_,eq,res,layout⟩⟩⟩
  else none

structure Pointed (D : Declarations) (f : Language.Function) (calls : Calls D f)
    (hs : SymbolicHomes) (q : State) (p : Place) where
  root : Local
  path : Borrow.Places.Path
  base : Local
  origin : Place
  typed : ∀ z : Instance D f, calls.Supports z → ∃ off, Address z.frame (calls.inputs z) (homes hs z)
    q p root path ⟨base,off,origin⟩

/-- A direct dereference without a recorded displacement has offset
    zero in every substitution. Keep its link, while continuing to forget
    offsets that can depend on the layout of a type parameter. -/
theorem deref_zero {F : Frame D} {q : State} {i t args hs a p ref}
    (free : q.alias i = none)
    (addr : Address F args hs q (.deref (.copy i) t) a p ref) :
    ref.offset = 0 := by
  cases addr with
  | unchanged => rfl
  | input _ _ _ loc _ _ | bounded _ loc _ _ =>
    cases loc with
    | direct pr => cases pr; rfl
    | derived link pr => cases pr; rw [free] at link; contradiction
  | home _ _ pr _ | captured _ pr _ => cases pr; rfl
  | through _ link _ _ => rw [free] at link; contradiction

def Pointed.fixed {calls : Calls D f} {hs q p} (loc : Pointed D f calls hs q p) :
    Option (PLift (∀ z : Instance D f, calls.Supports z →
      Address z.frame (calls.inputs z) (homes hs z) q p loc.root loc.path ⟨loc.base,0,loc.origin⟩)) := do
  let .deref (.copy i) t := p | none
  if ok : p = .deref (.copy i) t ∧ q.alias i = none then
    return ⟨fun z support => by
      obtain ⟨off,addr⟩ := loc.typed z support
      obtain ⟨rfl,free⟩ := ok
      have zero : off = 0 := deref_zero free addr
      exact zero ▸ addr⟩
  else none

/-- Use the logical payload for the loan only when the trace selects
    that path and the same provider justifies it in every frame. -/
def Calls.loanName (calls : Calls D f) (q : State) (i : Local) (path : Borrow.Places.Path) (raw : Trace) :
    (Σ label : Local × Borrow.Places.Path, PLift (∀ z : Instance D f, calls.Supports z →
      label = (i,path) ∨ label = q.publishedName (calls.inputs z) i i path)) := Id.run do
  match link : q.links i [], suffix : path with
  | some (.stored ..),.behind :: tail =>
    match h : q.storedName i tail with
    | some saved =>
      if raw.head?.any (fun e => (e.1,e.2.path) == saved) then
        return ⟨saved,⟨fun _ _ => .inr (by simp [State.publishedName,link,suffix,h])⟩⟩
    | none => pure ()
  | _,_ => pure ()
  return (calls.published.attach.findSome? fun
    | ⟨.view u,mem⟩ => do
      guard (raw.head?.any fun e => e.1 == i && e.2.path == u.label)
      if hit : i = u.root ∧ path = .behind :: u.path then
        let origin ← u.linked q
        return ⟨(i,u.label),⟨fun z support => by
          right
          rw [hit.1,hit.2]
          obtain ⟨_,named,eq⟩ := origin.down _ _ (support.published _ mem)
          rw [named,eq]⟩⟩
      else none
    | _ => none).getD ⟨(i,path),⟨fun _ _ => .inl rfl⟩⟩

/-- A replayed index must be an in-bounds value of the actual register.
    Its stride is computed in each frame. -/
def indexAt (D : Declarations) (f : Language.Function) (q : State) (idx : Local) (t : Ty) :
    Option (Σ j : Nat, PLift (∀ z : Instance D f, ∃ elem count v,
      resolve z.frame t = .array_of elem count ∧
      concrete (context_for z.frame) t = some (.array_of elem count) ∧
      HasLayout D (.array_of elem count) ∧
      (∀ l, q.Facts l → l idx = some v) ∧ as_usize (context_for z.frame) v = some j ∧ j < count)) := do
  let ⟨n,slot⟩ ← arraySlot D f t
  let value ← Results.fixed q idx
  let j ← as_usize ⟨D,[]⟩ value
  if ok : Results.fixed q idx = some value ∧ as_usize ⟨D,[]⟩ value = some j ∧ j < n then
    return ⟨j,⟨fun z => by
      obtain ⟨_,eq,res,layout⟩ := slot.down z
      exact ⟨_,n,value,eq,res,layout,
        fun _ h => Results.fixed_read_in (op := .copy idx) (ctx := ⟨D,[]⟩) h ok.1,
        ok.2.1,ok.2.2⟩⟩⟩
  else none

def point (D : Declarations) (f : Language.Function) (calls : Calls D f) (hs : SymbolicHomes)
    (q : State) (p : Place) : Option (Pointed D f calls hs q p) := do
  match loc : p with
  | .element_of (.deref (.copy a) t) (.copy idx) =>
    let ⟨j,atIndex⟩ ← indexAt D f q idx t
    if ok : (hs.any fun u => decide (u = (a,t))) = true ∧ q.filled a = true then
      return ⟨q.owner a,.left :: Borrow.Places.field j,a,.field_of (.deref (.copy a) t) 0 j,fun z _ => by
        subst p
        obtain ⟨elem,n,v,eq,res,layout,read,index,bound⟩ := atIndex.down z
        have base := Projection.base (i := a) (F := z.frame) res
        obtain ⟨off,part,fits⟩ := Layouts.arrayField base layout bound
        rw [Nat.zero_add] at part
        have home := has z (member ok.1)
        rw [eq] at home
        exact ⟨off,.element (path := []) base read index (.home home ok.2 part fits) (.inl ⟨rfl,.inr rfl⟩)⟩⟩
    else none
  | .deref (.copy i) t =>
    if ok : q.live i = true ∧ q.hidden i = false ∧
        ((local_types f)[i]?.map (normalize f.generics) = some .non_null ∨
          (local_types f)[i]?.map (normalize f.generics) = some .raw_pointer ∧
          (q.links i []).any Link.nonNull = true) ∧
        ((Positions.uses f).any fun u => decide (u = (p,none))) = true then
      match named : q.projectPointer i [.behind] with
      | none => none
      | some (root,path) =>
        return ⟨root,path,i,p,fun z _ => by
          obtain ⟨live,visible,ty,mem⟩ := ok
          subst p
          obtain ⟨_,_,pr,_⟩ := Positions.select z.positions (member mem)
            (show Positions.name (.deref (.copy i) t) = some (i,t,[]) by rfl) (.inr rfl)
          cases pr with
          | base concrete =>
            refine ⟨0,.unchanged live visible named ?_ (.base concrete)⟩
            exact ty.imp (z.compatible (t := .non_null)) fun h =>
              ⟨z.compatible (t := .raw_pointer) h.1,h.2⟩⟩
  | _ => pure ()
  match found : Positions.name p with
  | none => none
  | some (i,t,path) =>
    if let some (.captured a d) := q.links i [] then
      let r : Positions.RequestAt := ⟨⟨i,t,path,p,.address⟩,a,d⟩
      if let some ⟨_,v⟩ := calls.guardFor r false then
        if link : q.links i [] = some (.captured a d) then
          return ⟨i,.behind :: path,i,p,fun z support => by
            obtain ⟨nested,empty,_,g,mem,_,member,holder,_,off,c,project,bound⟩ := v.down z support
            have within := WithinAllocation.guarded (homes := homes hs z) (F := z.frame)
              (args := calls.inputs z) (q := q) (i := i) (a := a)
              (by rw [holder]; exact link) (by rw [holder]; exact nested) mem member bound
            have addr := Address.captured link project within
            simpa [State.contents,link,show (calls.inputs z).contents a d = none from empty] using
              (show ∃ off, Address z.frame (calls.inputs z) (homes hs z) q p
                  (q.contents (calls.inputs z) i a d (.behind :: path)).1
                  (q.contents (calls.inputs z) i a d (.behind :: path)).2 ⟨i,off,p⟩ from ⟨_,addr⟩)⟩
      if let some ⟨_,v⟩ := calls.view r then
        if link : q.links i [] = some (.captured a d) then
          return ⟨i,.behind :: path,i,p,fun z support => by
            obtain ⟨nested,empty,cell,mem,off,c,project,bound⟩ := v.down z support
            have within := WithinAllocation.view (homes := homes hs z) (F := z.frame) link nested mem bound
            have addr := Address.captured link project within
            simpa [State.contents,link,show (calls.inputs z).contents a d = none from empty] using
              (show ∃ off, Address z.frame (calls.inputs z) (homes hs z) q p
                  (q.contents (calls.inputs z) i a d (.behind :: path)).1
                  (q.contents (calls.inputs z) i a d (.behind :: path)).2 ⟨i,off,p⟩ from ⟨_,addr⟩)⟩
      if ok : q.links i [] = some (.captured a d) ∧ (calls.requests.any fun u => decide (u = r)) = true then
        return ⟨i,.behind :: path,i,p,fun z support => by
          obtain ⟨empty,cap,cell,off,c,project,bound⟩ := support.requests r (member ok.2)
          have within := WithinAllocation.captured (homes := homes hs z) (F := z.frame) ok.1 cell bound
          have addr := Address.captured ok.1 project within
          simpa [State.contents,ok.1,show (calls.inputs z).contents a d = none from empty] using
            (show ∃ off, Address z.frame (calls.inputs z) (homes hs z) q p
                (q.contents (calls.inputs z) i a d (.behind :: path)).1
                (q.contents (calls.inputs z) i a d (.behind :: path)).2 ⟨i,off,p⟩ from ⟨_,addr⟩)⟩
    if let some (.captured a d (some src)) := q.links i [] then
      let r : Positions.RequestAt := ⟨⟨i,t,path,p,.address⟩,a,d⟩
      if ok : q.live i = true ∧ q.links i [] = some (.captured a d (some src)) ∧
          (calls.requests.any fun u => decide (u = r)) = true then
        if let some (owner,pre) := q.projectPointer i (.behind :: path) then
          if name : q.projectPointer i (.behind :: path) = some (owner,pre) then
            return ⟨owner,pre,i,q.projectionFrom i p,fun z support => by
              obtain ⟨_,cap,cell,off,c,project,bound⟩ := support.requests r (member ok.2.2)
              exact ⟨_,.bounded ok.1 (.direct project) name (.captured ok.2.1 cell bound)⟩⟩
    if let some got := calls.received q ⟨i,t,path,p,.address⟩ then
      match name : q.projectPointer i (.behind :: path) with
      | none => none
      | some (owner,src) =>
        if live : q.live i = true then
          return ⟨owner,src,got.root,q.projectionFrom i p,fun z support => by
            obtain ⟨share,loc,_,off,c,pr,bound⟩ := got.typed z support
            exact ⟨_,.bounded live (loc pr) name
              (.published (.direct share) (by rw [Nat.zero_add]; exact bound))⟩⟩
        else none
    if req : (Positions.uses f).any fun u => decide (u = (p,none)) then
      -- A borrowed stack address can reach another block before a
      -- field is selected. Use its checked zero displacement, then
      -- compute the field offset anew for each type substitution.
      if let some ⟨a,0,origin⟩ := q.alias i then
        if let some (owner,src) := q.projectPointer i (.behind :: path) then
          if ok : q.alias i = some ⟨a,0,origin⟩ ∧
              q.projectPointer i (.behind :: path) = some (owner,src) ∧
              ¬ i < f.parameters.length ∧ q.live i = true ∧ q.filled a = true ∧
              (hs.any fun u => decide (u = (a,t))) = true then
            return ⟨owner,src,a,q.projectionFrom i p,fun z _ => by
              obtain ⟨alias,label,localPtr,live,_,slot⟩ := ok
              obtain ⟨off,c,pr,_,fits,_⟩ :=
                Positions.select z.positions (member req) found (.inr rfl)
              have atHome := Location.derived (stack := false) alias pr
              simp only [Nat.zero_add] at atHome
              exact ⟨_,.bounded live atHome label (.home (has z (member slot)) (fits localPtr))⟩⟩
      if let some root := Positions.holder f i then
        let cells ← calls.cells root
        let (owner,src) ← q.projectPointer i (.behind :: path)
        if ok : Positions.holder f i = some root ∧
            (root = i ∨ q.alias i = some (identityAddress root)) ∧
            q.live root = true ∧ q.original root = true ∧
            (local_types f)[root]?.map (normalize f.generics) = some .non_null ∧
            q.projectPointer i (.behind :: path) = some (owner,src) then
          return ⟨owner,src,root,p,fun z support => by
            obtain ⟨source,route,live,original,ty,name⟩ := ok
            obtain ⟨off,c,pr,owned,_⟩ :=
              Positions.select (Positions.backed (support.covered cells.down.1)) (member req) found (.inr rfl)
            refine ⟨off,.input (c := c) live original (z.compatible (t := .non_null) ty) ?_ name ?_⟩
            · rcases route with rfl | alias
              · exact .direct pr
              · simpa only [identityAddress,Nat.zero_add] using Location.derived (stack := false) alias pr
            · rw [(cells.down.2 z).2]
              exact owned rfl root (by simp [source])⟩
        else none
      else if input : ¬ i < f.parameters.length then
        if ok : (hs.any fun u => decide (u = (i,t))) = true ∧ q.filled i = true then
          return ⟨q.owner i,path,i,p,fun z _ => by
            obtain ⟨off,c,pr,_,fits,_⟩ :=
              Positions.select z.positions (member req) found (.inr rfl)
            exact ⟨_,.home (has z (member ok.1)) ok.2 pr (fits input)⟩⟩
        else none
      else none
    else none

/-- A destination can update the same stack slot before or after the
    continuation forgets concrete pointer offsets. -/
theorem destination_forget {F : Frame D} {hs q x c i next tail rest links}
    (out : Destination F hs (State.withLinks q links) x c i next tail rest)
    (sub : ∀ i path ref, links i path = some ref → q.links i path = some ref) :
    ∃ q', Destination F hs q x c i q' tail rest ∧
      (∀ i path ref, next.links i path = some ref → q'.links i path = some ref) ∧
      State.withLinks q' next.links = next := by
  cases out with
  | register => exact ⟨_,.register,sub,rfl⟩
  | home m r h s =>
    refine ⟨_,.home m r h ?_,?_,rfl⟩
    · have reduce : ∀ {o}, SpillOrigin D (State.withLinks q links) x c o → SpillOrigin D q x c o := by
        intro o s
        refine ⟨s.1,?_⟩
        intro l v facts
        exact s.2 ⟨facts.known,
          fun i p k n link => facts.number i p k n (sub i p _ link),
          fun i p link => facts.nonzero i p (by
            simp only [Option.any_eq_true] at link ⊢
            obtain ⟨r,hit,ok⟩ := link
            exact ⟨r,sub i p r hit,ok⟩),
          fun i ids link => facts.function i ids (sub i [] _ link),
          fun i bits link => facts.selected i bits (sub i [] _ link),
          fun i p k n link => facts.lower i p k n (sub i p _ link),
          fun i p k n link => facts.upper i p k n (sub i p _ link),
          fun i p vs link => facts.excluded i p vs (sub i p _ link),
          fun i p a t link => facts.same i p a t (sub i p _ link),
          fun i p a t k n link => facts.distance i p a t k n (sub i p _ link)⟩
      cases s with
      | plain s => exact .plain (reduce s)
      | fields valid records => exact .fields (reduce valid) (records.mono sub)
    intro i path ref link
    obtain ⟨old,keep⟩ := Option.filter_eq_some_iff.mp link
    exact Option.filter_eq_some_iff.mpr ⟨sub i path ref old,keep⟩

theorem retainOthers (q : State) (x : Local) (new : Aliases) :
    ∀ i path ref, q.install x untracked i path = some ref → q.install x new i path = some ref := by
  intro i path ref link
  by_cases same : i = x
  · simp [State.install,same,untracked] at link
  · simpa [State.install,same] using link

/-- The source path remains fixed across substitutions. Recover the
    byte offset separately for each layout from an input footprint or
    from an initialized stack home. -/
structure ReadSlot (D : Declarations) (f : Language.Function) (calls : Calls D f)
    (hs : SymbolicHomes) (q : State) (p : Place) (x : Local) where
  root : Local
  path : Borrow.Places.Path
  refs : Aliases
  checked : ∀ z : Instance D f, calls.Supports z → ∃ c, Linear.Reads z.frame (calls.inputs z)
    (homes hs z) q p root path c (fun y pending => {q.put y refs with pending}) ∧
    local_type z.frame x = some c ∧ HasLayout D c

private theorem fixed_of_stable {ref : Link} {hs : Homes} (stable : ref.stable = true) :
    ref.fixed hs = true := by
  cases ref <;> first | exact stable | contradiction

/-- Recover the protected target of a pointer slot from the checked
    return path. The slot's address remains the pending read. -/
def publishedSlot (D : Declarations) (f : Language.Function) (calls : Calls D f)
    (hs : SymbolicHomes) (q : State) (p : Place) (x : Local) :
    Option (ReadSlot D f calls hs q p x) :=
  calls.published.attach.findSome? fun
    | ⟨.slot r,mem⟩ => do
      if ok : p = .deref (.copy r.base) .non_null ∧ x = r.dest ∧
          q.links r.base [] = some (.projected r.entry r.trail) then
        return ⟨r.base,[.behind],captureLink r.owner r.key,fun z support => by
          obtain ⟨rfl,rfl,link⟩ := ok
          have valid : r.valid z.frame (calls.inputs z) := support.published _ mem
          obtain ⟨rule,_,fresh,held,base,dest,layout⟩ := valid
          refine ⟨_,?_,dest,layout⟩
          have slot := PointerSlot.direct (.component link) base rule
          have loc : Location z.frame q false (.deref (.copy r.base) .non_null)
              r.base 0 r.base [.behind] (.scalar .non_null) := .direct (.base rfl)
          have read := ProtectedRead.reference slot fresh held loc
          intro n edge x pending raw xs tail
          cases names : (calls.inputs z).contents r.base 0 <;>
            simp [State.publishedName,State.publishedPath,link,capturedHome,names] at read <;>
            exact Segment.capture read⟩
      else none
    | _ => none

def readSlot (D : Declarations) (f : Language.Function) (calls : Calls D f) (hs : SymbolicHomes)
    (q : State) (p : Place) (x : Local) : Option (ReadSlot D f calls hs q p x) := do
  if let some checked := publishedSlot D f calls hs q p x then return checked
  match found : Positions.name p with
  | none => none
  | some (i,t,path) =>
    let child ← Positions.result D f.generics p
    guard ((local_types f)[x]?.map (normalize f.generics) = some (normalize f.generics child))
    if let some (.captured a d) := q.links i [] then
      let r : Positions.RequestAt := ⟨⟨i,t,path,p,.read x⟩,a,d⟩
      if ok : q.links i [] = some (.captured a d) then
        if let some ⟨key,valid⟩ := calls.fixedRead r then
          return ⟨i,.behind :: path,fixedLink key,fun z support => by
            obtain ⟨nested,mem,cap,off,t,project,cell,ty,layout⟩ := valid.down z support
            exact ⟨_,Segment.capture (.fixed (.component ok nested) mem cap cell (.direct project)),ty,layout⟩⟩
        if let some ⟨(j,key),valid⟩ := calls.capture r then
          return ⟨i,.behind :: path,captureLink j key,fun z support => by
            obtain ⟨nested,mem,off,t,project,ptr,cell,ty,layout⟩ := valid.down z support
            exact ⟨_,Segment.capture (.pointer (.component ok nested) mem (.direct project) cell ptr),ty,layout⟩⟩
      if ok : q.links i [] = some (.captured a d) ∧ (calls.requests.any fun u => decide (u = r)) = true then
        return ⟨i,.behind :: path,untracked,fun z support => by
          obtain ⟨empty,cap,cell,off,c,project,part,ty,layout,_⟩ := support.requests r (member ok.2)
          refine ⟨c,Segment.load (chosen := none) ?_,ty,Linear.valid layout⟩
          have src := CellSource.inner (homes := homes hs z) ok.1 cell (.direct project) part
          simpa [State.protectedName,State.contents,ok.1,show (calls.inputs z).contents a d = none from empty] using src⟩
    if let some got := calls.received q ⟨i,t,path,p,.read x⟩ then
      return ⟨got.name,got.label,untracked,fun z support => by
        obtain ⟨share,loc,name,off,c,pr,part,ty,layout,_⟩ := got.typed z support
        have src := CellSource.returned (homes := homes hs z) share (loc pr) part
        rw [name] at src
        exact ⟨c,Segment.load src,ty,Linear.valid layout⟩⟩
    if req : (Positions.uses f).any fun u => decide (u = (p,some x)) then
      if input : i < f.parameters.length then
        let cells ← calls.cells i
        if ok : q.live i = true ∧ q.original i = true then
          return ⟨i,.behind :: path,untracked,fun z support => by
            obtain ⟨off,c,pr,owned,_,loads⟩ :=
              Positions.select (Positions.backed (support.covered cells.down.1)) (member req) found (.inl input)
            obtain ⟨ty,valid⟩ := loads x (.head _)
            exact ⟨c,Segment.load (.input ok.1 ok.2 (.direct pr)
              (by rw [(cells.down.2 z).2]; simpa [Positions.available,List.any_eq_true] using
                owned rfl i (by simp [Positions.holder,input]))),ty,
              Linear.valid valid⟩⟩
        else none
      else
        if let some r := Positions.reloaded f i then
          if let some cells := calls.cells r then
            if ok : Positions.allocated i t f.body = false ∧ Positions.reloaded f i = some r ∧
                q.alias i = some (identityAddress r) ∧ q.live r = true ∧ q.original r = true then
              return ⟨i,.behind :: path,untracked,fun z support => by
                obtain ⟨outside,base,alias,live,original⟩ := ok
                obtain ⟨off,c,pr,cell,ty,valid⟩ :=
                  Positions.reload (Positions.backed (support.covered cells.down.1))
                    (member req) found input outside base
                exact ⟨c,Segment.load (.input live original (.derived alias pr)
                  (by rw [(cells.down.2 z).2]; simpa only [identityAddress,Nat.zero_add] using cell)),ty,
                  Linear.valid valid⟩⟩
        if ok : (hs.any fun u => decide (u = (i,t))) = true ∧ q.filled i = true ∧
            Positions.allocated i t f.body = true ∧
            Positions.allows (Positions.requiredTags D f.generics p) (q.sources i) = true then
          match source : q.sources i with
          | .root r =>
            if let some holder := calls.cells r then
              if same : p = .deref (.copy i) .non_null ∧ t = .non_null ∧ path = [] ∧
                  q.live r = true ∧ q.original r = true ∧
                  (local_types f)[x]? = some .non_null then
                return ⟨q.owner i,path,addressLink (identityAddress r),fun z _ => by
                  obtain ⟨rfl,rfl,rfl,live,original,dest⟩ := same
                  refine ⟨.scalar .non_null,Segment.restore false (.home (has z (member ok.1)) ok.2.1
                    (.direct (.base rfl))) (.original ?_ (holder.down.2 z).1 live original),
                    z.pointer dest,?_⟩
                  · rw [source]
                    exact PartOf.refl
                  · obtain ⟨_,c,_,_,ty,valid,_⟩ := Positions.stack z.positions (member req) found input ok.2.2.1
                    rw [z.pointer dest] at ty
                    rw [Option.some.inj ty]
                    exact Linear.valid valid⟩
          | _ => pure ()
          match saved : q.memory.entry i, route : Linear.homePath p with
          | .saved fields _,some (a,trail) =>
            if direct : i = a ∧ Positions.requiredTags D f.generics p = [] ∧
                (∀ u ∈ fields, u.2.stable = true) ∧
                fields.any (fun item => trail.isPrefixOf item.1) = true then
              if same : p = .deref (.copy i) t ∧ path = [] ∧ q.owner i = i then
                if let some ⟨refs,retain⟩ := calls.retained q i (fields.atPart trail) then
                  return ⟨i,[],refs,fun z _ => by
                    obtain ⟨rfl,plain,stable,_⟩ := direct
                    have read := Positions.stack z.positions (member req) found input ok.2.2.1
                    rw [plain] at read
                    obtain ⟨off,c,pr,part,ty,valid,precise⟩ := read
                    have fixed : ∀ u ∈ fields, u.2.fixed (homes hs z) = true :=
                      fun u mem => fixed_of_stable (stable u mem)
                    obtain ⟨rfl,rfl,owner⟩ := same
                    obtain rfl : off = 0 := by cases pr; rfl
                    refine ⟨c,?_,ty,Linear.valid valid⟩
                    intro n edge y pending raw xs tail keep free dest layout use rest
                    refine Segment.restore true (.home (has z (member ok.1)) ok.2.1 (.direct pr))
                      (.component saved fixed part.forget (precise rfl _ route).under)
                      keep free dest layout (by rw [owner]; exact use) ?_
                    simpa only [ite_true,owner,retain.down z] using rest⟩
              return ⟨q.owner i,path,fields.atPart trail,fun z _ => by
                obtain ⟨rfl,plain,stable,_⟩ := direct
                have read := Positions.stack z.positions (member req) found input ok.2.2.1
                rw [plain] at read
                obtain ⟨off,c,pr,part,ty,valid,precise⟩ := read
                have fixed : ∀ u ∈ fields, u.2.fixed (homes hs z) = true := by
                  intro u mem
                  exact fixed_of_stable (stable u mem)
                exact ⟨c,Segment.restore false (.home (has z (member ok.1)) ok.2.1 (.direct pr))
                  (.component saved fixed part.forget (precise rfl _ route).under),ty,Linear.valid valid⟩⟩
          | _,_ => pure ()
          return ⟨q.owner i,path,untracked,fun z _ => by
            have read := Positions.stack z.positions (member req) found input ok.2.2.1
            obtain ⟨off,c,pr,part,ty,valid⟩ := Positions.readable read ok.2.2.2
            exact ⟨c,Segment.load (.home (has z (member ok.1)) ok.2.1 (.ordinary (.direct pr)) part.stack),ty,Linear.valid valid⟩⟩
        else none
    else none

structure PlacedLoad (D : Declarations) (f : Language.Function) (calls : Calls D f)
    (hs : SymbolicHomes) (q : State) (p : Place) (x : Local) (raw : Trace) where
  next : State
  rest : Trace
  checked : ∀ (z : Instance D f), calls.Supports z → ∀ {edge tail}, Segment z.frame (calls.inputs z)
    f.parameters.length edge (homes hs z) next rest tail → Segment z.frame (calls.inputs z)
      f.parameters.length edge (homes hs z) q raw (.assign x (.load p) ⨾ tail)

/-- A protected read can refine the destination in exactly the same
    way as an input view. The cell belongs to the indicated provider
    and the transfer must have preserved its result path. -/
def factLoad (D : Declarations) (f : Language.Function) (calls : Calls D f) (hs : SymbolicHomes)
    (q : State) (p : Place) (x : Local) (raw : Trace) : Option (PlacedLoad D f calls hs q p x raw) :=
  calls.published.attach.findSome? fun
    | ⟨.fact r,mem⟩ => do
      if ok : p = .deref (.copy r.base) r.ty ∧ x = r.dest ∧
          q.links r.base [] = some (.projected r.entry r.trail) ∧
          (∀ u ∈ hs, u.1 ≠ x) ∧ q.pending.lookup x = none then
        have supply : ∀ (z : Instance D f), calls.Supports z →
            ViewSource z.frame (calls.inputs z) q p r.base [.behind] (r.cell z.frame) false ∧
            local_type z.frame x = some (r.cell z.frame).ty ∧ HasLayout D (r.cell z.frame).ty := by
          intro z support
          obtain ⟨rfl,rfl,link,_⟩ := ok
          have checked : r.valid z.frame (calls.inputs z) := support.published _ mem
          obtain ⟨rule,base,res,dest,layout⟩ := checked
          refine ⟨?_,dest,layout⟩
          have read := ViewSource.result (F := z.frame) (q := q) (.component link) base rule
            (Location.direct (Projection.base (ty := r.ty) res))
          cases names : (calls.inputs z).contents r.base 0 <;>
            simpa [State.publishedName,State.publishedPath,link,names] using read
        let fresh := ok.2.2.2.1
        let free := ok.2.2.2.2
        match stream : raw with
        | e :: (y,⟨[],.write⟩) :: xs =>
          if direct : y = x ∧ q.pending = [] then
            let ptr := pointerAt D f x
            if let some use := Linear.operandUse ptr false (r.base,[.behind]) e then
              return ⟨(q.put x).learn x (some r.fact) none,xs,fun z support {_ _} rest => by
                obtain ⟨src,ty,layout⟩ := supply z support
                have pointer : ptr → loanPointer D (r.cell z.frame).ty := z.loan ty
                rw [stream,direct.1]
                exact .readView src (preserve z fresh) free ty layout
                  (.bind direct.2 (use.down _ _ pointer)) rest⟩
        | _ => pure ()
        let after : State := {q.put x with pending := (x,r.base,[.behind]) :: q.pending}
        return ⟨after.learn x (some r.fact) none,raw,fun z support {_ _} rest => by
          obtain ⟨src,ty,layout⟩ := supply z support
          exact .readView src (preserve z fresh) free ty layout .later rest⟩
      else none
    | _ => none

def viewLoad (D : Declarations) (f : Language.Function) (calls : Calls D f) (hs : SymbolicHomes)
    (q : State) (p : Place) (x : Local) (raw : Trace) : Option (PlacedLoad D f calls hs q p x raw) := do
  guard (!calls.views.isEmpty)
  let (i,t,path) ← Positions.name p
  let .captured a d ← q.links i [] | none
  let child ← Positions.result D f.generics p
  guard ((local_types f)[x]?.map (normalize f.generics) = some (normalize f.generics child))
  let ⟨dom,v⟩ ← calls.view ⟨⟨i,t,path,p,.read x⟩,a,d⟩
  if ok : q.links i [] = some (.captured a d) ∧ (∀ u ∈ hs, u.1 ≠ x) ∧ q.pending.lookup x = none then
    match stream : raw with
    | e :: (y,⟨[],.write⟩) :: xs =>
      if direct : y = x ∧ q.pending = [] then
        let ptr := pointerAt D f x
        if let some use := Linear.operandUse ptr false (i,.behind :: path) e then
          return ⟨(q.put x).note x (Positions.options dom),xs,fun z support {_ _} rest => by
            obtain ⟨nested,_,cell,mem,plain,eq,project,ty,layout⟩ := v.down z support
            have pointer : ptr → loanPointer D cell.ty := z.loan ty
            rw [stream,direct.1]
            exact .readView (.holder ok.1 nested mem (.direct project)) (preserve z ok.2.1) ok.2.2 ty layout
              (.bind direct.2 (use.down _ _ pointer)) (by rw [eq,plain]; exact rest)⟩
    | _ => pure ()
    let after : State := {q.put x with pending := (x,i,.behind :: path) :: q.pending}
    return ⟨after.note x (Positions.options dom),raw,fun z support {_ _} rest => by
      obtain ⟨nested,_,cell,mem,plain,eq,project,ty,layout⟩ := v.down z support
      exact .readView (.holder ok.1 nested mem (.direct project)) (preserve z ok.2.1) ok.2.2 ty layout
        .later (by rw [eq,plain]; exact rest)⟩
  else none

def guardedLoad (D : Declarations) (f : Language.Function) (calls : Calls D f) (hs : SymbolicHomes)
    (q : State) (p : Place) (x : Local) (raw : Trace) : Option (PlacedLoad D f calls hs q p x raw) := do
  guard (!calls.guards.isEmpty)
  let (i,t,path) ← Positions.name p
  let .captured a d ← q.links i [] | none
  let ⟨ref,v⟩ ← calls.guardFor ⟨⟨i,t,path,p,.read x⟩,a,d⟩ false
  if ok : q.links i [] = some (.captured a d) ∧ (∀ u ∈ hs, u.1 ≠ x) ∧
      q.pending.lookup x = none ∧ q.filled ref.key = true then
    let source : ∀ z, calls.Supports z → ∃ c,
        CellSource z.frame (calls.inputs z) (homes hs z) q p i (.behind :: path) c none ∧
          local_type z.frame x = some c ∧ HasLayout D c := by
      intro z h
      obtain ⟨nested,_,cap,g,mem,slot,member,holder,key,off,c,project,bytes,ty,layout⟩ := v.down z h
      have active : q.filled slot.key = true := by
        rw [show slot.key = ref.key from congrArg Positions.FieldKey.key key]
        exact ok.2.2.2
      exact ⟨c,.protectedCell (.guarded (g := g) (a := a) (i := i)
        (by rw [holder]; exact ok.1) (by rw [holder]; exact nested) mem member (by rw [holder]; exact cap)
        active (.direct project)) (bytes.weaken (q.payloadDeclared slot)),ty,layout⟩
    match stream : raw with
    | e :: (y,⟨[],.write⟩) :: xs =>
      if direct : y = x ∧ q.pending = [] then
        if let some use := Linear.operandUse (pointerAt D f x) false (i,.behind :: path) e then
          return ⟨q.put x,xs,fun z support {_ _} rest => by
            obtain ⟨c,src,ty,layout⟩ := source z support
            rw [stream,direct.1]
            exact .load src (preserve z ok.2.1) ok.2.2.1 ty layout
              (.bind direct.2 (use.down _ _ (z.loan ty))) rest⟩
    | _ => pure ()
    let after : State := {q.put x with pending := (x,i,.behind :: path) :: q.pending}
    return ⟨after,raw,fun z support {_ _} rest => by
      obtain ⟨_,src,ty,layout⟩ := source z support
      exact .load src (preserve z ok.2.1) ok.2.2.1 ty layout .later rest⟩
  else none

def placedLoad (D : Declarations) (f : Language.Function) (calls : Calls D f) (hs : SymbolicHomes)
    (q : State) (p : Place) (x : Local) (raw : Trace) : Option (PlacedLoad D f calls hs q p x raw) := do
  if let some load := guardedLoad D f calls hs q p x raw then return load
  if let some load := viewLoad D f calls hs q p x raw then return load
  if let some load := factLoad D f calls hs q p x raw then return load
  let slot ← readSlot D f calls hs q p x
  if ok : (∀ u ∈ hs, u.1 ≠ x) ∧ q.pending.lookup x = none then
    match stream : raw with
    | e :: (y,⟨[],.write⟩) :: xs =>
      if direct : y = x ∧ q.pending = [] then
        let ptr := pointerAt D f x
        if let some use := Linear.operandUse ptr false (slot.root,slot.path) e then
          return ⟨q.put x slot.refs,xs,fun z support {_ _} rest => by
            obtain ⟨c,src,ty,layout⟩ := slot.checked z support
            have pointer : ptr → loanPointer D c := z.loan ty
            rw [stream,direct.1]
            exact src (preserve z ok.1) ok.2 ty layout
              (.bind direct.2 (use.down _ _ pointer)) rest⟩
    | _ => pure ()
    match via : q.indirectRead slot.root slot.path x with
    | some remaining =>
      return ⟨{q.put x slot.refs with pending := remaining},raw,fun z support {_ _} rest => by
        obtain ⟨c,src,ty,layout⟩ := slot.checked z support
        exact src (preserve z ok.1) ok.2 ty layout (.through via) rest⟩
    | none => pure ()
    return ⟨{q.put x slot.refs with pending := (x,slot.root,slot.path) :: q.pending},raw,fun z support {_ _} rest => by
      obtain ⟨c,src,ty,layout⟩ := slot.checked z support
      exact src (preserve z ok.1) ok.2 ty layout .later rest⟩
  else none

theorem Instance.single (z : Instance D f) {vs ts k}
    (mem : t ∈ local_types f) (shape : variants D f.generics t = some vs)
    (index : vs[k]? = some ts) (one : ts.length = 1)
    (other : (vs.eraseIdx k).all List.isEmpty) :
    concrete (context_for z.frame) t = some (resolve z.frame t) ∧
      singlePayload D (resolve z.frame t) k = true := by
  obtain ⟨_,ty,_⟩ := z.valid.layout t mem
  obtain ⟨_,decl⟩ := z.declaration mem shape
  have erase (xs : List (List Ty)) (j : Nat) :
      ((xs.map (List.map (resolve z.frame))).eraseIdx j).all List.isEmpty =
        (xs.eraseIdx j).all List.isEmpty := by
    induction xs generalizing j with
    | nil => simp
    | cons x xs ih =>
      cases j with
      | zero => simp; congr 1; funext ys; cases ys <;> rfl
      | succ j => simp [ih]
  refine ⟨by rw [resolve_eq (F := z.frame) ty]; exact ty,?_⟩
  simp [singlePayload,decl,List.getElem?_map,index,one,erase,other]

/-- A store of a single-payload sum can implement a source assignment
    to that payload. The layout proof is repeated at each substitution. -/
def payloadStore (D : Declarations) (f : Language.Function) (calls : Calls D f)
    (q : State) : (raw : Trace) → (b : Body) →
    Option (Σ xs : Trace, PLift (∀ z : Instance D f, calls.Supports z → ∀ {n edge hs},
      Segment z.frame (calls.inputs z) n edge hs q xs b →
      Segment z.frame (calls.inputs z) n edge hs q raw b))
  | (i,⟨path,.write⟩) :: xs,
      .seq (.assign x (.construct t k [op])) (.seq (.store place (.copy y)) tail) => do
    let (root,ty,trail) ← Positions.name place
    let .captured a d ← q.links root [] | none
    let requested ← calls.writeProjection a d i ty trail place t
    let some vs := variants D f.generics t | none
    let some ts := vs[k]? | none
    let dest := Rattle.Typing.Side.behind :: trail
    if ok : x = y ∧ path = dest ++ (List.replicate k .right ++ Borrow.Places.field 0) ∧
        (local_types f)[x]? = some t ∧ variants D f.generics t = some vs ∧ vs[k]? = some ts ∧
        ts.length = 1 ∧ (vs.eraseIdx k).all List.isEmpty = true then
      return ⟨(i,⟨dest,.write⟩) :: xs,⟨fun z support {_ _ _} step => by
        obtain ⟨rfl,rfl,slot,shape,index,one,other⟩ := ok
        obtain ⟨_,project⟩ := requested.down z support
        obtain ⟨eq,wrap⟩ := z.single (List.mem_of_getElem? slot) shape index one other
        exact .payloadWrite project eq wrap step⟩⟩
    else none
  | _,_ => none

def acceptsStore (D : Declarations) (f : Language.Function) (calls : Calls D f)
    (q : State) (src : Operand) (dom : Positions.Domain) (tail : Body) :
    Option (PLift (∀ z : Instance D f,
      (∀ l v, q.Facts l → Denotation.read (context_for z.frame) l src = some v →
        admits (Positions.options dom) v) ∨ abortsImmediately (calls.inputs z) tail = true)) := do
  match stop : tail with
  | .seq (.abort kind) _ =>
    if let some ok := calls.abort kind then return ⟨fun z => .inr (by rw [stop]; exact ok.down z)⟩
  | _ => pure ()
  match domain : dom with
  | none => return ⟨fun _ => .inl (by intros; simp [domain,Positions.options,admits])⟩
  | some (k,ns) =>
    match op : src with
    | .copy i =>
      match known : Results.fixed q i with
      | some (.int j (.pos n)) =>
        if ok : j = k ∧ n ∈ ns then
          return ⟨fun z => .inl (by
            intro l v facts read
            rw [op] at read
            have same := Results.fixed_read (F := z.frame) (op := .copy i) facts
              (v := .int j (.pos n)) known
            cases Option.some.inj (read.symm.trans same)
            simp [domain,Positions.options,admits,ok.1,ok.2])⟩
        else none
      | _ => none
    | _ => none

/-- Check both header layouts before using an inspection at every
    instantiation. The metadata must remain the same length or table
    pointer, and only the data pointer may become nullable. -/
def headerLayout (D : Declarations) (f : Language.Function) (x i : Local) (borrow : Bool) :
    Option (PLift (∀ z : Instance D f, headerTypes z.frame x i borrow = true)) := do
  match src : (local_types f)[i]?, dst : (local_types f)[x]? with
  | some a,some b =>
    match left : variants D f.generics a, right : variants D f.generics b with
    | some [[p,m]],some [[r,n]] =>
      if h : normalize f.generics p = .non_null ∧
          normalize f.generics r = (if borrow then .non_null else .raw_pointer) ∧
          normalize f.generics m = normalize f.generics n ∧
          (normalize f.generics m = .non_null ∨ normalize f.generics m = .usize ∨
            normalize f.generics m = .int (unsigned_word D.target)) then
        return ⟨fun z => by
          obtain ⟨data,addr,same,metadata⟩ := h
          have input := (z.declaration (List.mem_of_getElem? src) left).2
          have output := (z.declaration (List.mem_of_getElem? dst) right).2
          have ptr : resolve z.frame p = .scalar .non_null := by rw [← normalize_eq z.env p,data]; rfl
          have raw : resolve z.frame r = (if borrow then .scalar .non_null else .scalar .raw_pointer) := by
            rw [← normalize_eq z.env r,addr]
            cases borrow <;> rfl
          have eq : resolve z.frame n = resolve z.frame m := by
            rw [← normalize_eq z.env n,← same,normalize_eq z.env m]
          have kind : resolve z.frame m = .scalar .non_null ∨
              resolve z.frame m = .scalar (.int (unsigned_word D.target)) := by
            rw [← normalize_eq z.env m]
            rcases metadata with h | h | h
            · rw [h]; exact .inl rfl
            · rw [h]; exact .inr rfl
            · rw [h]; exact .inr rfl
          simp only [headerTypes,z.localTy src,z.localTy dst,Option.bind_some,input,output,
            List.map_cons,List.map_nil,ptr,raw,eq]
          exact decide_eq_true ⟨trivial,trivial,kind⟩⟩
      else none
    | _,_ => none
  | _,_ => none

def tagSource (D : Declarations) (f : Language.Function) (calls : Calls D f)
    (hs : SymbolicHomes) (q : State) (i : Local) (path : Borrow.Places.Path) (p : Place) :
    Option (Σ n : Nat, PLift (∀ z : Instance D f, calls.Supports z → ∃ c shape,
      CellSource z.frame (calls.inputs z) (homes hs z) q p i path c none ∧
      TagLayout D c shape ∧ shape.variants.length = n)) := do
  let (_,t,trail) ← Positions.name p
  let vs ← variants D f.generics (← Positions.result D f.generics p)
  if let some got := calls.received q ⟨i,t,trail,p,.tag vs.length⟩ then
    if same : i = got.name ∧ path = got.label then
      return ⟨vs.length,⟨fun z support => by
        obtain ⟨share,loc,name,off,c,shape,pr,part,tag,count⟩ := got.typed z support
        have src := CellSource.returned (homes := homes hs z) share (loc pr) part
        rw [name] at src
        rw [← same.1,← same.2] at src
        exact ⟨_,shape,src,tag,count⟩⟩⟩
  match link : q.links i [] with
  | some (.captured a d) =>
    let r : Positions.RequestAt := ⟨⟨i,t,trail,p,.tag vs.length⟩,a,d⟩
    if same : path = .behind :: trail then
      if let some ⟨ref,v⟩ := calls.guardFor r false then
        if active : q.filled ref.key then
          return ⟨vs.length,⟨fun z support => by
            obtain ⟨nested,_,cap,g,mem,slot,member,holder,key,off,c,pr,part,shape,tag,count⟩ := v.down z support
            have marked : q.filled slot.key = true := by
              rw [show slot.key = ref.key from congrArg Positions.FieldKey.key key]
              exact active
            rw [same]
            exact ⟨c,shape,.protectedCell (.guarded (g := g) (a := a) (i := i)
              (by rw [holder]; exact link) (by rw [holder]; exact nested) mem member
              (by rw [holder]; exact cap) marked (.direct pr)) (part.weaken (q.payloadDeclared slot)),tag,count⟩⟩⟩
      if let some ⟨_,v⟩ := calls.view r then
        return ⟨vs.length,⟨fun z support => by
          obtain ⟨rule,_,cell,mem,pr,shape,tag,count⟩ := v.down z support
          rw [same]
          exact ⟨_,shape,.view (off := 0) link rule mem (.direct pr) PartOf.refl.forget,tag,count⟩⟩⟩
      if req : calls.requests.any fun u => decide (u = r) then
        return ⟨vs.length,⟨fun z support => by
          obtain ⟨empty,_,cell,_,c,shape,pr,part,tag,count⟩ := support.requests r (member req)
          have src := CellSource.inner (homes := homes hs z) link cell (.direct pr) part
          refine ⟨c,shape,?_,tag,count⟩
          rw [same]
          simpa [State.protectedName,State.contents,link,show (calls.inputs z).contents a d = none from empty]
            using src⟩⟩
    none
  | _ => none

/-- A covering split starts from a live home. The loaded product must
    project exactly the component whose values are being classified. -/
structure Cover (D : Declarations) (f : Language.Function) (hs : SymbolicHomes) (q : State) where
  home : Local
  ty : Ty
  groups : List SavedLinks
  placed : (home,ty) ∈ hs
  initialized : q.filled home = true
  covers : ∀ z : Instance D f, SavedLinks.Cover D (resolve z.frame ty) groups

def proposeCover (D : Declarations) (f : Language.Function) (hs : SymbolicHomes) (q : State)
    (x : Local) (p : Place) (tail : Body) : Option (Cover D f hs q) := do
  let test ← Ranges.inspectTest (.assign x (.load p) ⨾ tail)
  guard (test.source.reg == x && test.source.place == p)
  let j := test.source.field
  match found : Positions.name p, site : Linear.homePath p, src : (local_types f)[x]? with
  | some (a,t,path),some (b,trail),some parent =>
    guard (((q.memory.entry a).fields.lookup (trail ++ [(0,j)])).isNone)
    match shape : variants D f.generics parent with
    | some [ts] =>
      match atField : ts[j]? with
      | some field =>
        if h : a = b ∧ (hs.any fun u => decide (u = (a,t))) = true ∧
            q.filled a = true ∧ ((Positions.uses f).any fun r => decide (r = (p,some x))) = true ∧
            ¬a < f.parameters.length ∧ Positions.allocated a t f.body = true ∧
            Positions.requiredTags D f.generics p = [] ∧
            normalize f.generics field = .usize ∧ ((local_types f).any fun u => decide (u = .usize)) = true then
          let cut := Ranges.cutoff test.op test.bound
          return ⟨a,t,Ranges.pieces (trail ++ [(0,j)]) (Ranges.word D) cut,member h.2.1,h.2.2.1,fun z => by
            obtain ⟨rfl,_,_,used,home,alloc,plain,word,known⟩ := h
            have read := Positions.stack z.positions (member used) found home alloc
            obtain ⟨off,c,_,_,ty,_,precise⟩ := read
            have same := Option.some.inj (ty.symm.trans (z.localTy src))
            subst c
            have fieldTy : Payload D (start 0) 0 (resolve z.frame parent) j (.scalar (.int (Ranges.word D))) 0 :=
              z.field (List.mem_of_getElem? src) (member known) shape rfl atField
                (.inl word) (.inl rfl)
            exact Ranges.coversField (precise plain _ site) (Ranges.integerField fieldTy)
              (by unfold Ranges.word unsigned_word; split <;> rfl)⟩
        else none
      | none => none
    | _ => none
  | _,_,_ => none

/-- Product cleanup needs no discriminant. Recover the field's layout
    from the same declared variant and regularity used to extract it. -/
theorem Instance.productField (z : Instance D f) {ts : List Ty} {j : Nat} {child}
    (parent : t ∈ local_types f) (dest : child ∈ local_types f)
    (shape : variants D f.generics t = some [ts]) (index : ts[j]? = some child) :
    FieldType D (resolve z.frame t) j (resolve z.frame child) := by
  obtain ⟨reg,types⟩ := z.declaration parent shape
  have ok := reg.variant _ types 0 _ rfl
  simp only [representable,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨s,actual,fs,hit,plain,small,len,_⟩ := ok
  obtain ⟨_,ty,placed⟩ := z.valid.layout child dest
  obtain ⟨layout,part,field,member⟩ := Linear.fieldLayout types (k := 0) rfl
    (j := j) (stored := resolve z.frame child) (by simp [List.getElem?_map,index])
    (by rw [resolve_eq (F := z.frame) ty]; exact placed) actual hit plain small len
  obtain ⟨gs,only⟩ := List.length_eq_one_iff.mp (reg.count _ types _ actual)
  rw [only] at hit
  cases Option.some.inj hit
  exact ⟨s,_,part,layout,only,field,member⟩

open Rust.Borrow.Places in
def productComponent (D : Declarations) (f : Language.Function) :
    Nat → (t : Ty) → (p : Path) →
    Option (PLift (∀ z : Instance D f, Component D (resolve z.frame t) p))
  | _,_,[] => some ⟨fun _ => .whole⟩
  | 0,_,_ => none
  | fuel+1,t,h :: tail => do
    let p := h :: tail
    let j ← (List.range p.length).find? fun j => (field j).isPrefixOf p
    let rest := p.drop (field j).length
    match shape : variants D f.generics t with
    | some [ts] =>
      match index : ts[j]? with
      | some child =>
        if ok : h :: tail = field j ++ rest ∧
            ((local_types f).any fun u => decide (u = t)) = true ∧
            ((local_types f).any fun u => decide (u = child)) = true then
          let next ← productComponent D f fuel child rest
          return ⟨fun z => by
            rw [ok.1]
            exact .part (z.productField (member ok.2.1) (member ok.2.2) shape index) (next.down z)⟩
        else none
      | none => none
    | _ => none

open Rust.Borrow.Places (Path) in
/-- A tag site also certifies the field path on every instance of its
    enclosing type. A source path cannot cross into another stack slot. -/
def component (D : Declarations) (f : Language.Function) (a : Local) (t : Ty) (p : Path) :
    Option (PLift (∀ z : Instance D f, Component D (resolve z.frame t) p)) := do
  if let .left :: tail := p then
    if let some ⟨n,slot⟩ := arraySlot D f t then
      let j ← (List.range tail.length).find? fun j => tail == Borrow.Places.field j
      if ok : j < n ∧ p = .left :: Borrow.Places.field j ++ [] then
        return ⟨fun z => by
          obtain ⟨elem,eq,_⟩ := slot.down z
          rw [eq,ok.2]
          exact .element ok.1 .whole⟩
      else none
  if let some proof := productComponent D f p.length t p then return proof
  let uses := Positions.uses f
  match hit : uses.find? (fun req => decide (Positions.addressed D f req = some (a,t,p))) with
  | some req =>
    have found := List.find?_some hit
    return ⟨fun z => Positions.addressedComponent z.positions
      (List.mem_of_find?_eq_some hit) (of_decide_eq_true found)⟩
  | none => pure ()
  let sites := tagUses D f
  let site ← sites.find? fun r => r.home == a && r.parent == t && r.path == p && r.required.isEmpty
  if hit : (sites.any fun u => decide (u = site)) = true ∧
      site.home = a ∧ site.parent = t ∧ site.path = p ∧ site.required = [] then
    return ⟨fun z => by
      obtain ⟨_,_,_,_,_,_,_,part⟩ := z.discriminants site (member hit.1)
      rw [hit.2.2.1,hit.2.2.2.1] at part
      exact part hit.2.2.2.2⟩
  else none

open Rust.Borrow.Places (Path) in
def dropMove (D : Declarations) (f : Language.Function) (hs : SymbolicHomes)
    (q : State) (i : Local) (p : Path) :
    Option (PLift (∀ z : Instance D f, ∀ args, Cleanup z.frame args (homes hs z) q (i,⟨p,.move⟩))) := do
  if root : p = [] then
    let found ← resident D f hs q i
    return ⟨fun z _ => by
      obtain ⟨_,live⟩ := found.down z
      rw [root]
      exact .owned live (.inl .whole)⟩
  let (a,t) ← hs.find? (fun h => q.owner h.1 == i)
  if ok : (hs.any fun u => decide (u = (a,t))) = true ∧ q.owner a = i ∧ q.filled a = true then
    if let some part := component D f a t p then
      return ⟨fun z _ => by
        rw [← ok.2.1]
        exact .owned (.home (has z (member ok.1)) ok.2.2) (.inl (part.down z))⟩
    let (k,j,tail) ← Linear.payloadPath p
    match shape : variants D f.generics t with
    | some vs =>
      match branch : vs[k]? with
      | some fields =>
        match index : fields[j]? with
        | some child =>
          let part ← productComponent D f tail.length child tail
          if h : ((local_types f).any fun u => decide (u = t)) = true ∧
              ([],k) ∈ (q.sources a).observations ∧
              p = List.replicate k .right ++ Borrow.Places.field j ++ tail then
            return ⟨fun z _ => by
              obtain ⟨_,types⟩ := z.declaration (member h.1) shape
              rw [← ok.2.1,h.2.2]
              exact .selected (has z (member ok.1)) ok.2.2 h.2.1 types
                (fields := fields.map (resolve z.frame)) (by simp [List.getElem?_map,branch])
                (by simp [List.getElem?_map,index]) (part.down z)⟩
          else none
        | none => none
      | none => none
    | none => none
  else none

def splitMove (D : Declarations) (f : Language.Function) (fuel : Nat) (hs : SymbolicHomes)
    (q : State) (place : Place) (tail : Body) :
    (raw : Trace) → Option (Σ events, PLift (∀ z : Instance D f, ∀ {args edge code},
      Segment z.frame args f.parameters.length edge (homes hs z) q events code →
      Segment z.frame args f.parameters.length edge (homes hs z) q raw code))
  | (i,⟨pre,.move⟩) :: xs => do
    if let .element_of (.deref (.copy a) t) (.copy idx) := place then
      guard (pre.isEmpty && q.hidden idx && as_usize ⟨D,[]⟩ (← Results.fixed q idx) == some 0)
      let ⟨count,_⟩ ← arraySlot D f t
      guard (count ≤ fuel)
      let parts := (List.range count).map fun j => pre ++ (.left :: Borrow.Places.field j)
      let proof ← Linear.componentMoves D (fun z : Instance D f => resolve z.frame t)
        (component D f a t) pre parts
      if ok : (hs.any fun u => decide (u = (a,t))) = true ∧ q.owner a = i ∧
          q.filled a = true ∧ q.pending = [] then
        return ⟨partMoves i parts ++ xs,⟨fun z {_ _ _} rest =>
          .expand (.parts (ok.2.1 ▸ Resident.home (has z (member ok.1)) ok.2.2.1)
            (proof.down z) ok.2.2.2) rest⟩⟩
      else none
    let (a,t,path) ← Positions.name place
    if ok : (hs.any fun u => decide (u = (a,t))) = true ∧ q.owner a = i ∧
        q.filled a = true ∧ q.pending = [] then
      let ⟨events,proof⟩ ← Linear.planMove D (fun z : Instance D f => resolve z.frame t)
        (component D f a t) a i pre path tail xs
      return ⟨events,⟨fun z {_ _ _} rest =>
        proof.down z (ok.2.1 ▸ Resident.home (has z (member ok.1)) ok.2.2.1) ok.2.2.2 rest⟩⟩
    else none
  | _ => none

/-- Consume an address and its immediate load in the same layout. The
    pending source read survives, but the concrete displacement need
    not be kept in the symbolic continuation. -/
def afterRead (q : State) (i : Local) (path : Borrow.Places.Path) (x y : Local)
    (p : Place) : State :=
  let held := (q.hold i path x ⟨0,0,p⟩ p).withLinks (q.install x untracked)
  {held.put y with pending := [(y,i,path)]}

theorem readThrough {F : Frame D} {q : State} {hs : Homes} {i path p x y root origin off ty parent c}
    {args n edge raw tail}
    (address : Address F args hs q p i path ⟨root,off,origin⟩)
    (home : (root,root,parent) ∈ hs) (filled : q.filled root = true)
    (part : PartOf D parent (q.sources root) off c .value)
    (slot : local_type F x = some (.scalar .non_null))
    (target : local_type F y = some c) (read : concrete (context_for F) ty = some c)
    (layout : HasLayout D c) (fresh : Preserves hs x) (safe : Preserves hs y)
    (separate : x ≠ y) (empty : q.pending = [])
    (rest : Segment F args n edge hs (afterRead q i path x y p) raw tail) :
    Segment F args n edge hs q (q.indexReads p ++ raw)
      (.assign x (.address_of p) ⨾ .assign y (.load (.deref (.copy x) ty)) ⨾ tail) := by
  let ref : Alias := ⟨root,off,origin⟩
  let held := q.hold i path x ref p
  have alias : held.alias x = some ref := by
    have ne := fresh _ _ _ home
    simp [held,State.hold,State.alias,State.install,addressLink,Link.afterWrite,Link.retained,Link.preserves,ref,ne]
  have pending : held.pending = [(x,i,path)] := by
    simp only [held,State.hold]
    split <;> simp [empty]
  have projected : Location F held true (.deref (.copy x) ty) root off x [.behind] c := by
    simpa only [ref,Nat.add_zero] using Location.derived (stack := true) alias (.base read)
  have through : held.indirectRead x [.behind] y = some [(y,i,path)] := by
    have marked : held.pointsIntoPlace x = true := by simp [held,State.hold,State.pointsIntoPlace,enable]
    simp [State.indirectRead,pending,marked]
  refine .address address (.inl rfl) (by simp [empty]) slot (.inl rfl) fresh ?_
  have free : held.pending.lookup y = none := by simp [pending,Ne.symm separate]
  refine .load (.home home filled (.ordinary projected) part.stack) safe free
    target layout (.through through) ?_
  refine .weakenLinks (links := (afterRead q i path x y p).links) ?_ rest
  intro j trail link eq
  change ((q.withLinks (q.install x untracked)).install y untracked j trail) = some link at eq
  change ((q.withLinks (q.install x (addressLink ref))).install y untracked j trail) = some link
  by_cases same : j = x
  · subst j
    simp [State.install,State.withLinks,untracked] at eq
  · simpa [State.install,State.withLinks,same] using eq

/-- A constant index has a structural field path as well as a source
    element path. All other named stack projections keep their path. -/
structure StackAddress (D : Declarations) (f : Language.Function) (q : State) (p : Place) where
  base : Local
  ty : Ty
  view : Place
  path : Borrow.Places.Path
  label : Borrow.Places.Path
  named : Positions.name view = some (base,ty,path)
  project : ∀ (z : Instance D f) {args hs off},
    Address z.frame args hs q view (q.owner base) path ⟨base,off,view⟩ →
    Address z.frame args hs q p (q.owner base) label ⟨base,off,view⟩

def stackAddress (D : Declarations) (f : Language.Function) (q : State) (p : Place) :
    Option (StackAddress D f q p) := do
  match loc : p with
  | .element_of (.deref (.copy a) t) (.copy idx) =>
    let ⟨j,atIndex⟩ ← indexAt D f q idx t
    return ⟨a,t,.field_of (.deref (.copy a) t) 0 j,Borrow.Places.field j,.left :: Borrow.Places.field j,
      rfl,fun z {_ _ _} addr => by
        subst p
        obtain ⟨_,_,_,_,res,_,read,index,_⟩ := atIndex.down z
        exact .element (path := []) (.base res) read index addr (.inl ⟨rfl,.inr rfl⟩)⟩
  | _ =>
    match found : Positions.name p with
    | some (a,t,path) => return ⟨a,t,p,path,path,found,fun _ {_ _ _} addr => addr⟩
    | _ => none

def loadAddress (D : Declarations) (f : Language.Function) (calls : Calls D f) (dst : Exit D f)
    (hs : SymbolicHomes) (q : State) (raw : Trace) (x : Local) (place : Place) (rest : Body)
    (resume : (q : State) → (raw : Trace) → (b : Body) →
      Option (PLift (∀ z : Instance D f, calls.Supports z → Segment z.frame (calls.inputs z)
        f.parameters.length (dst.edge z) (homes hs z) q raw b))) :
    Option (PLift (∀ z : Instance D f, calls.Supports z → Segment z.frame (calls.inputs z)
      f.parameters.length (dst.edge z) (homes hs z) q raw (.assign x (.address_of place) ⨾ rest))) := do
  let .seq (.assign y (.load (.deref (.copy i) t))) tail := rest | none
  guard (i == x)
  let part ← stackAddress D f q place
  let child ← Positions.result D f.generics part.view
  guard (normalize f.generics child = normalize f.generics t)
  let a := part.base
  if h : rest = .seq (.assign y (.load (.deref (.copy x) t))) tail ∧
      (hs.any fun u => decide (u = (a,part.ty))) = true ∧ q.filled a = true ∧
      (Positions.uses f).any (fun u => decide (u = (part.view,some y))) = true ∧
      ¬ a < f.parameters.length ∧ Positions.allocated a part.ty f.body = true ∧
      Positions.allows (Positions.requiredTags D f.generics part.view) (q.sources a) = true ∧
      (local_types f)[x]? = some .non_null ∧ (local_types f)[y]? = some t ∧
      (∀ u ∈ hs, u.1 ≠ x) ∧ (∀ u ∈ hs, u.1 ≠ y) ∧ x ≠ y ∧
      q.pending = [] ∧ q.indexReads place = [] then
    let next ← resume (afterRead q (q.owner a) part.label x y place) raw tail
    return ⟨fun z support => by
      obtain ⟨eq,home,filled,site,localSlot,allocated,allowed,ptr,target,xsafe,ysafe,ne,empty,hidden⟩ := h
      obtain ⟨off,c,pr,bytes,ty,layout⟩ := Positions.readable
        (Positions.stack z.positions (member site) part.named localSlot allocated) allowed
      have ready := part.project z (args := calls.inputs z) (.home (has z (member home)) filled pr bytes.fits)
      obtain ⟨_,read,_⟩ := z.valid.layout t (List.mem_of_getElem? target)
      have same := ty.symm.trans (z.localTy target)
      rw [resolve_eq (F := z.frame) read] at same
      rw [← Option.some.inj same] at read
      rw [eq]
      have step := readThrough ready (has z (member home)) filled bytes (z.pointer ptr) ty read
        (Linear.valid layout)
        (preserve z xsafe) (preserve z ysafe) ne empty (next.down z support)
      simpa only [hidden,List.nil_append] using step⟩
  else none

def produce (D : Declarations) (f : Language.Function) (calls : Calls D f) (dst : Exit D f)
    (hs : SymbolicHomes) (q : State) (raw : Trace) (stmt : Statement) (rest : Body)
    (expr : Operation D f calls q stmt)
    (resume : (q : State) → (raw : Trace) → (b : Body) →
      Option (PLift (∀ z : Instance D f, calls.Supports z → Segment z.frame (calls.inputs z)
        f.parameters.length (dst.edge z) (homes hs z) q raw b))) :
    Option (PLift (∀ z : Instance D f, calls.Supports z → Segment z.frame (calls.inputs z)
      f.parameters.length (dst.edge z) (homes hs z) q raw (stmt ⨾ rest))) := do
    let x := expr.target
    let parsed ← parse D f q (q.consumed expr.ops) expr.types expr.ops raw
    let ⟨options,predict⟩ := prediction D f q x stmt expr.ops expr.types
    let bounds := calls.model.bind fun F => Numeric.classify F q x rest stmt expr.ops expr.types
    let out := destination D f hs ((q.put x (q.resultLinks stmt)).note x options) x expr.result rest
    let xs := parsed.rest.tail
    if h : q.consumed expr.ops = q.pending ∧
        parsed.rest = (out.name,⟨[],.write⟩) :: xs ∧ (∀ u ∈ hs, u.1 ≠ x) then
      if let some ⟨groups,split⟩ := bounds then
        let check := fun r => resume ((out.next.afterCall stmt).refined r) xs out.tail
        if all : groups.all (fun r => (check r).isSome) then
          return ⟨fun z support => by
            rw [parsed.shape,h.2.1]
            refine .classify (expr.typed z) (.localResult (predict.down z)) .complete
              ((parsed.typed z).relabel h.1) (expr.slot z) (preserve z h.2.2) (out.typed z)
              (split.down z.frame) ?_
            intro r mem
            exact (Option.isSome_iff_exists.mp (List.all_eq_true.mp all r mem)).choose.down z support⟩
        else none
      else
        let p ← resume (out.next.afterCall stmt) xs out.tail
        return ⟨fun z _support => by
          have read := (parsed.typed z).relabel h.1
          rw [parsed.shape,h.2.1]
          exact .compute (expr.typed z) (.localResult (predict.down z)) read (expr.slot z)
            (preserve z h.2.2) (out.typed z) (p.down z _support)⟩
    else if empty : q.consumed expr.ops = q.pending ∧ parsed.rest = [] ∧
        (local_types f)[x]? = some expr.result ∧
        variants D f.generics expr.result = some [] then
      return ⟨fun z _support => by
        have read := (parsed.typed z).relabel empty.1
        rw [parsed.shape,empty.2.1,List.append_nil]
        obtain ⟨reg,types⟩ := z.declaration (List.mem_of_getElem? empty.2.2.1) empty.2.2.2
        exact .eliminate (expr.typed z) read (expr.slot z)
          (fun _ => noConstructor_sound (reg.empty types))⟩
    else if tmp : q.reusable x = true ∧
        (∀ u ∈ hs, u.1 ≠ x) ∧ (∀ e ∈ parsed.rest, e.1 ≠ x) then
      let scratch := (q.prepare x (q.waiting expr.ops) (q.resultLinks stmt) (q.copies stmt parsed.reads)).note x options
      if let some ⟨groups,split⟩ := bounds then
        let check := fun r => resume ((scratch.afterCall stmt).refined r) parsed.rest rest
        if all : groups.all (fun r => (check r).isSome) then
          return ⟨fun z support => by
            obtain ⟨free,fresh,hidden⟩ := tmp
            rw [parsed.shape]
            refine .prepareCases .same (expr.typed z) (.localResult (predict.down z)) (parsed.typed z)
              (expr.slot z) (preserve z fresh) free hidden (split.down z.frame) ?_
            intro r mem
            exact (Option.isSome_iff_exists.mp (List.all_eq_true.mp all r mem)).choose.down z support⟩
        else none
      else
        let p ← resume (scratch.afterCall stmt) parsed.rest rest
        return ⟨fun z _support => by
          obtain ⟨free,fresh,hidden⟩ := tmp
          rw [parsed.shape]
          exact .prepare .same (expr.typed z) (.localResult (predict.down z)) (parsed.typed z) (expr.slot z)
            (preserve z fresh) free hidden (p.down z _support)⟩
    else none

set_option synthInstance.maxSize 512 in
/-- Specialize only the proof of scratch values to the layout of a
    substitution. After the offset, replay continues with the same
    state and source history for all substitutions. -/
def scaleOffset (D : Declarations) (f : Language.Function) (calls : Calls D f)
    (dst : Exit D f) (hs : SymbolicHomes) (q : State) (raw : Trace)
    (s : Local) (t : Ty) (tail : Body)
    (resume : (q : State) → (raw : Trace) → (b : Body) →
      Option (PLift (∀ z : Instance D f, calls.Supports z → Segment z.frame (calls.inputs z)
        f.parameters.length (dst.edge z) (homes hs z) q raw b))) :
    Option (PLift (∀ z : Instance D f, calls.Supports z → Segment z.frame (calls.inputs z)
      f.parameters.length (dst.edge z) (homes hs z) q raw (.assign s (.size_of t) ⨾ tail))) := do
  let (i,⟨path,act⟩) :: xs := raw | none
  let .seq (.assign b (.binary (.mul .wrapping) .usize (.constant .usize m) _))
      (.seq (.assign d (.truncating_cast .usize .isize _))
        (.seq (.assign x (.intrinsic .offset [.copy a,_]))
          (.seq (.assign h (.construct ty 0 [_,.copy len])) rest))) := tail | none
  let q₁ := Numeric.scratch q s
  let q₂ := Numeric.scratch q₁ b
  let q₃ := Numeric.scratch q₂ d
  let some (.parameter root id) := q₃.links i [] | none
  let some (.distance _ _ _ (.exact cut)) := q₃.links len [] | none
  let some base := (local_types f)[a]? | none
  let r ← calls.regions.find? fun r => r.root == root && r.ty == t
  let ⟨k,count,lower⟩ ← Ranges.boundAt q₃ i [(0,1)]
  let suffix := Body.seq (.assign h (.construct ty 0 [.copy x,.copy len])) rest
  if shape : raw = (i,⟨path,act⟩) :: xs ∧
      tail = (.assign b (Numeric.product m s) ⨾ .assign d (.truncating_cast .usize .isize (.copy b)) ⨾
        .assign x (.intrinsic .offset [.copy a,.copy d]) ⨾ suffix) ∧ t = r.ty ∧
      r ∈ calls.regions ∧ m ∈ r.scales ∧ k = unsigned_word D.target then
    if slots : (local_types f)[s]? = some .usize ∧ (local_types f)[b]? = some .usize ∧
        (local_types f)[d]? = some .isize ∧ (local_types f)[a]? = some base ∧
        (local_types f)[x]? = some .raw_pointer ∧ (∀ u ∈ hs, u.1 ≠ s) ∧
        (∀ u ∈ hs, u.1 ≠ b) ∧ (∀ u ∈ hs, u.1 ≠ d) ∧ (∀ u ∈ hs, u.1 ≠ x) then
      if ok : Numeric.Temp q s [] raw ∧ Numeric.Temp q₁ b [.constant .usize m,.copy s] raw ∧
          Numeric.Temp q₂ d [.copy b] raw ∧
          Numeric.Interval q₃ r i a x len m cut path id (unsigned_word D.target) ∧
          0 < count ∧ m ≤ count ∧ loan act = true ∧ q₃.pending.lookup x = none ∧
          (q₃.live x = false ∨ q₃.hidden x = true) ∧ (∀ e ∈ xs, e.1 ≠ x) then
        let p ← resume (q₃.prepare x [] nonzeroLink) xs suffix
        return ⟨fun z support => by
          obtain ⟨rfl,rfl,rfl,mem,scale,rfl⟩ := shape
          obtain ⟨st,bt,dt,atBase,xt,ss,bs,ds,xf⟩ := slots
          obtain ⟨sz,mul,cast,between,pos,fit,access,free,available,hidden⟩ := ok
          have reg := support.indexed r mem
          obtain ⟨_,size,factor,unsigned,signed⟩ := reg.2.2.2 _ scale
          refine Numeric.size reg.2.1 reg.2.2.1 size (z.localTy st) (preserve z ss) sz ?_
          refine Numeric.times factor unsigned (z.localTy st) (z.localTy bt) (preserve z bs) mul ?_
          refine Numeric.signed unsigned signed (z.localTy bt) (z.localTy dt) (preserve z ds) cast ?_
          exact Numeric.displace reg scale between lower.down pos fit access (z.localTy atBase)
            (z.localTy xt) (preserve z xf) free available hidden (p.down z support)⟩
      else none
    else none
  else none

/-- Retain the stable meaning of the copied value at its exact
    destination. Every sibling fact is discarded, including facts
    about overlapping byte ranges. -/
def savedPatch (i : Local) (p : Place) (q : State) (src : Operand) :
    Option (Σ new : SlotOrigin, PLift (∀ {D : Declarations} {hs parent off c},
              Write.RoundTrip (layout_for D c)
              → (∀ trail,
                  Linear.homePath p = some (i,trail) → ExactPart D parent off c trail)
              → PartStore D hs q i parent off c src new)) := do
  let .copy y := src | none
  let (_,trail) ← Linear.homePath p
  let link ← q.links y []
  let ref := q.snapshot link
  if h : Linear.homePath p = some (i,trail) ∧ q.links y [] = some link ∧
      ref.stable = true ∧ src = .copy y then
    return ⟨.saved [(trail,ref)],⟨by
      intro D hs parent off c round part
      have records : q.records y [([],ref)] hs := by
        intro u mem
        obtain rfl := List.mem_singleton.mp mem
        refine ⟨.inr (by simp only [h.2.1,Option.map_some,ref]),?_⟩
        exact fixed_of_stable h.2.2.1
      rw [h.2.2.2]
      simpa only [List.map_cons,List.map_nil,List.append_nil] using
        (PartStore.save (kept := []) round (part trail h.1).under records (by simp))⟩⟩
  else none

/-- The stopping point of a read-only prefix is independent of the
    concrete layout. Check each field again in every instantiation. -/
structure ReadPlan (D : Declarations) (f : Language.Function) (calls : Calls D f)
    (hs : SymbolicHomes) (i : Local) (ty : Ty) (o : Storage.Origin) (q : State) (raw : Trace) (b : Body) where
  resume : State × Trace × Body
  typed : ∀ z : Instance D f, calls.Supports z →
    ReadPrefix z.frame (homes hs z) i (resolve z.frame ty) o q raw b
      resume.1 resume.2.1 resume.2.2

def readStep (D : Declarations) (f : Language.Function) (calls : Calls D f)
    (hs : SymbolicHomes) (i : Local) (ty : Ty) (o : Storage.Origin)
    (next : ∀ q raw b, ReadPlan D f calls hs i ty o q raw b) :
    (q : State) → (raw : Trace) → (b : Body) → Option (ReadPlan D f calls hs i ty o q raw b)
  | q,raw,.seq (.switch (.copy x) arms) tail => do
    let some vs := q.switchDomain x | none
    let [k] := vs.filterMap as_bits | none
    let args ← parse D f q q.pending [.int .u32] [.copy x] raw
    if known : q.switchDomain x = some vs ∧ vs.filterMap as_bits = [k] then
      let more := next (q.chosen x k) args.rest (Denotation.append (blockAt k arms) tail)
      return ⟨more.resume,fun z support => by
        rw (occs := .pos [1]) [args.shape]
        refine .choose (kind := .u32) (k := k) ?_ ?_ (more.typed z support)
        · exact args.typed z
        · intro bits possible
          simpa [State.selects,known.1,known.2] using possible⟩
    else none
  | q,raw,.seq (.assign x (.load p)) tail => do
    let (_,_,path) ← Positions.name p
    let tags := Positions.requiredTags D f.generics p
    let r : SelectedRead := ⟨p,x,i,ty,path⟩
    if ok : (calls.caseReads.any fun e => decide (e = r)) = true ∧
        Positions.allows tags o = true ∧ x ≠ i ∧ (∀ u ∈ hs, u.1 ≠ x) ∧
        q.pending.lookup x = none then
      let more := next {q.put x with pending := (x,i,.behind :: path) :: q.pending} raw tail
      return ⟨more.resume,fun z support => by
        obtain ⟨_,_,proj,part,dest,layout⟩ :=
          Positions.readable (support.caseReads r (member ok.1)) ok.2.1
        exact .load proj part ok.2.2.1 (preserve z ok.2.2.2.1) ok.2.2.2.2 dest
          (Linear.valid layout) .later (more.typed z support)⟩
    else none
  | _,_,_ => none

def readPlan (D : Declarations) (f : Language.Function) (calls : Calls D f)
    (hs : SymbolicHomes) (i : Local) (ty : Ty) (o : Storage.Origin) :
    Nat → (q : State) → (raw : Trace) → (b : Body) → ReadPlan D f calls hs i ty o q raw b
  | 0,q,raw,b => ⟨(q,raw,b),fun _ _ => .done⟩
  | fuel+1,q,raw,b =>
    (readStep D f calls hs i ty o (readPlan D f calls hs i ty o fuel) q raw b).getD
      ⟨(q,raw,b),fun _ _ => .done⟩

/-- Look up the cell and the discriminant layout at the same
    instantiation. A projected read cannot substitute a different
    allocation or a different tag observation. -/
def selectedCell (D : Declarations) (f : Language.Function) (calls : Calls D f)
    (q : State) (i : Local) (t : Ty) (n : Nat) :
    Option (PLift (∀ z : Instance D f, calls.Supports z →
      WholeCell z.frame (calls.inputs z) q i (resolve z.frame t) ∧
      Projection z.frame i (.deref (.copy i) t) [.behind] (resolve z.frame t) 0 ∧
      ∃ shape, TagLayout D (resolve z.frame t) shape ∧ shape.variants.length = n)) := do
  match link : q.links i [] with
  | some (.captured a d) =>
    let r : Positions.RequestAt := ⟨⟨i,t,[],.deref (.copy i) t,.tag n⟩,a,d⟩
    if req : calls.requests.any fun u => decide (u = r) then
      return ⟨fun z support => by
        obtain ⟨empty,_,cell,_,c,shape,proj,_,tag,count⟩ := support.requests r (member req)
        refine ⟨.captured link cell empty,?_⟩
        cases proj with
        | base typed =>
          have same := resolve_eq (F := z.frame) typed
          rw [same]
          exact ⟨.base typed,shape,tag,count⟩⟩
    else none
  | _ => none

def observeSelected (D : Declarations) (f : Language.Function) (calls : Calls D f) (dst : Exit D f)
    (hs : SymbolicHomes) (q : State) (i x : Local) (p : Place) (tail : Body)
    {path action events xs}
    (use : TagUse i path ((i,⟨path,action⟩) :: events) xs)
    (h : (∀ u ∈ hs, u.1 ≠ x) ∧ q.pending = [] ∧ (local_types f)[x]? = some (.int .u32) ∧
      (q.live x = false ∨ q.hidden x = true) ∧ (∀ e ∈ xs, e.1 ≠ x))
    (fuel : Nat)
    (resume : (q : State) → (raw : Trace) → (b : Body) →
      Option (PLift (∀ z : Instance D f, calls.Supports z → Segment z.frame (calls.inputs z)
        f.parameters.length (dst.edge z) (homes hs z) q raw b))) :
    Option (PLift (∀ z : Instance D f, calls.Supports z → Segment z.frame (calls.inputs z)
      f.parameters.length (dst.edge z) (homes hs z) q ((i,⟨path,action⟩) :: events)
        (.assign x (.variant_at p) ⨾ tail))) := do
  guard (!calls.caseReads.isEmpty)
  let .deref (.copy _) ty := p | none
  let vs ← variants D f.generics ty
  let cell ← selectedCell D f calls q i ty vs.length
  if ok : p = .deref (.copy i) ty ∧ x ≠ i ∧ Linear.TagPath path action [.behind] vs.length [] then
    let plan := fun k => readPlan D f calls hs i ty (.tagged [] k) fuel (q.observeValue x k) xs tail
    let check := fun k =>
      let result := (plan k).resume
      resume result.1 result.2.1 result.2.2
    if all : (List.range vs.length).all fun k => (check k).isSome then
      return ⟨fun z support => by
        obtain ⟨fresh,clear,reg,free,hidden⟩ := h
        obtain ⟨whole,proj,shape,tag,count⟩ := cell.down z support
        rw [ok.1]
        refine .observeCell (resume := fun k => (plan k).resume) whole proj tag
          (preserve z fresh) ok.2.1 clear (z.localTy reg) free hidden
          (by rw [count]; exact Linear.tagAccess use ok.2.2)
          (fun k _ => (plan k).typed z support) ?_
        intro k lt
        rw [count] at lt
        exact (Option.isSome_iff_exists.mp
          (List.all_eq_true.mp all k (List.mem_range.mpr lt))).choose.down z support⟩
    else none
  else none

def segment (D : Declarations) (f : Language.Function) (calls : Calls D f) (dst : Exit D f) :
    Nat → (hs : SymbolicHomes) → (q : State) → (raw : Trace) → (b : Body) →
    Option (PLift (∀ z : Instance D f, calls.Supports z → Segment z.frame (calls.inputs z)
      f.parameters.length (dst.edge z) (homes hs z) q raw b))
  | 0,_,_,_,_ => none
  | fuel+1,hs,q,(i,⟨[],.deinit⟩) :: xs,b => do
    match ty : (local_types f)[i]? with
    | some _ =>
      if clear : q.pending = [] then
        let p ← segment D f calls dst fuel hs q xs b
        return ⟨fun z _support => .discard (.expire (z.localTy ty) (.inl .whole)) clear (p.down z _support)⟩
      else none
    | none => none
  | _+1,_,q,raw,.skip => do
    let done ← dst.leave none q raw
    return ⟨fun z _ => .finish (done.down z)⟩
  | _+1,_,q,raw,.seq (.exit k) _ => do
    let done ← dst.leave (some k) q raw
    return ⟨fun z _ => .leave (done.down z)⟩
  | fuel+1,hs,q,raw,.seq (.block b) tail => do
    let inner := dst.enter fun s ys => segment D f calls dst fuel hs s ys tail
    let body ← segment D f calls inner fuel hs q raw b
    return ⟨fun z support => .scope false _ (body.down z support) fun _ _ proof => proof z support⟩
  | fuel+1,hs,q,raw,.seq (.loop b) tail => do
    let inner := dst.enter fun s ys => segment D f calls dst fuel hs s ys (.seq (.loop b) tail)
    let body ← segment D f calls inner fuel hs q raw b
    return ⟨fun z support => .scope true _ (body.down z support) fun _ _ proof => proof z support⟩
  | _+1,_,q,[],.seq .unreachable .skip => do
    let i ← (List.range (local_types f).length).find? fun i =>
      q.live i && (local_types f)[i]?.any fun t => variants D f.generics t == some []
    match ty : (local_types f)[i]? with
    | some t =>
      if h : q.live i = true ∧ variants D f.generics t = some [] then
        return ⟨fun z _support => by
          obtain ⟨reg,types⟩ := z.declaration (List.mem_of_getElem? ty) h.2
          exact .impossible (.register h.1 (z.localTy ty)) (fun _ => noConstructor_sound (reg.empty types))⟩
      else none
    | none => none
  | fuel+1,hs,q,(i,⟨path,.move⟩) :: xs,.seq (.abort kind) tail => do
    let found ← dropMove D f hs q i path
    if clear : q.pending = [] then
      let rest ← segment D f calls dst fuel hs q xs (.abort kind ⨾ tail)
      return ⟨fun z support => .discard (found.down z _) clear (rest.down z support)⟩
    else none
  | _+1,_,q,raw,.seq (.abort kind) _ => do
    let allowed ← calls.abort kind
    if h : q.pending = [] ∧ raw.all (fun e => e.2.action == .write) = true then
      return ⟨fun z _support => .abort (allowed.down z) h.1 h.2⟩
    else none
  | fuel+1,hs,q,[],.seq (.call d callee ops)
      (.seq (.assign tag (.variant_of (.copy d1)))
        (.seq (.switch (.copy test) (.arm [1]
          (.seq (.assign x (.extract (.copy d2) 1 0)) normal) (.otherwise unwind))) .skip)) => do
    let ⟨target,status,params,inputs,_,typed⟩ ← inspect D f calls q (.call d callee ops)
    match rows : dst.rows with
    | [(a,success),(b,failure)] =>
      match slot : (local_types f)[x]?, shape : variants D f.generics status with
      | some payload,some [[],[field]] =>
        let p ← parse D f q q.pending params inputs success
        let after := (q.put d).prepare tag
        let owned := match callee with
          | .function id [] => calls.published.any fun r => match r with
            | .storage entry _ _ [(1,0)] => entry == id
            | _ => false
          | _ => false
        let links := outcomeLinks callee (if owned then some x else none)
        let out := destination D f hs (after.put x links) x payload normal
        let bound ← Linear.bindOutput after x links normal out.name out.next out.tail p.rest
        let ys := failure.drop p.reads.length
        if h : target = d ∧ d1 = d ∧ test = tag ∧ d2 = d ∧ d ≠ tag ∧
            (local_types f)[d]? = some status ∧ (local_types f)[tag]? = some (.int .u32) ∧
            normalize f.generics field = normalize f.generics payload ∧
            (∀ u ∈ hs, u.1 ≠ d ∧ u.1 ≠ tag ∧ u.1 ≠ x) ∧
            failure = p.reads ++ ys then
          let yes ← segment D f calls (dst.after a) fuel hs
            ({bound.next with tracing := q.tracing}.afterCall (.call d callee ops)) bound.remaining bound.tail
          let no ← segment D f calls (dst.after b) fuel hs (after.afterCall (.call d callee ops)) ys unwind
          return ⟨fun z _support => by
            obtain ⟨rfl,rfl,rfl,rfl,ne,reg,disc,eq,kept,common⟩ := h
            have decode := z.outcome (List.mem_of_getElem? reg) (List.mem_of_getElem? slot) shape eq
            exact .report (owned := owned) (typed z) (p.typed z) decode
              (z.localTy reg) (z.localTy disc) (z.localTy slot) ne
              (preserve z fun _ mem => (kept _ mem).1)
              (preserve z fun _ mem => (kept _ mem).2.1)
              (preserve z fun _ mem => (kept _ mem).2.2)
              (.exits (a := a) (b := b) (by rw [dst.exactRows,rows,← common,← p.shape]))
              (bound.checked (out.typed z)) (yes.down z _support) (no.down z _support)⟩
        else none
      | _,_ => none
    | _ => none
  | fuel+1,hs,q,(i,⟨.behind :: path,.destroy⟩) :: xs,.seq (.assign pc (.operand (.constant (.int .u32) k))) .skip => do
    let exclusive ← calls.cleanup q i path
    if h : q.live i = true ∧ q.hidden i = false ∧
        (local_types f)[i]?.map (normalize f.generics) = some .non_null ∧
        Rattle.Typing.Side.behind ∉ path ∧ q.pending = [] then
      let rest ← segment D f calls dst fuel hs q xs (toBlock pc k ⨾ .skip)
      return ⟨fun z _support => by
        obtain ⟨live,visible,ty,flat,clear⟩ := h
        exact .discard (.through live visible (z.compatible (t := .non_null) ty)
          (.inl (exclusive.down z _support)) flat) clear (rest.down z _support)⟩
    else none
  | fuel+1,hs,q,(i,⟨path,.move⟩) :: xs,.seq (.assign pc (.operand (.constant (.int .u32) k))) .skip => do
    let found ← dropMove D f hs q i path
    if clear : q.pending = [] then
      let rest ← segment D f calls dst fuel hs q xs (toBlock pc k ⨾ .skip)
      return ⟨fun z support => .discard (found.down z _) clear (rest.down z support)⟩
    else none
  | _+1,hs,q,[],.seq (.assign pc (.operand (.constant (.int .u32) k))) .skip => do
    if h : (local_types f)[pc]? = some (.int .u32) ∧ (∀ u ∈ hs, u.1 ≠ pc) ∧
        q.live pc = false ∧ q.pending = [] ∧ k < 2 ^ 32 then
      let next ← dst.transfer none pc k q
      return ⟨fun z _support => .jump (z.localTy h.1) (preserve z h.2.1)
        h.2.2.1 h.2.2.2.1 h.2.2.2.2 (next.down z)⟩
    else none
  | fuel+1,hs,q,raw,.seq (.switch (.copy x) arms) tail => do
    let some ty := (local_types f)[x]?.map (normalize f.generics) | none
    match actual : concrete_type D.target [] ty with
    | some (.scalar (.int kind)) =>
      let args ← parse D f q q.pending [ty] [.copy x] raw
      if h : closed ty = true then
        let p ← Linear.selected (P := fun r b => ∀ z : Instance D f, calls.Supports z → Segment z.frame (calls.inputs z)
          f.parameters.length (dst.edge z) (homes hs z) r args.rest (Denotation.append b tail))
          (fun r b => segment D f calls dst fuel hs r args.rest (Denotation.append b tail)) q x arms
        return ⟨fun z _support => by
          rw [args.shape]
          have ty := args.typed z
          simp only [List.map_cons,List.map_nil,resolve_eq (F := z.frame) (fixed z h actual)] at ty
          exact .choose (kind := kind) ty fun n possible => p.down n possible z _support⟩
      else none
    | _ => none
  | fuel+1,hs,q,(i,⟨path,action⟩) :: events,.seq (.assign x (.variant_at p)) tail => do
    if let some ⟨steps,proof⟩ := splitMove D f fuel hs q p tail ((i,⟨path,action⟩) :: events) then
      if let some work := segment D f calls dst fuel hs q steps (.assign x (.variant_at p) ⨾ tail) then
        return ⟨fun z support => proof.down z (work.down z support)⟩
    let ⟨xs,use⟩ ← Linear.tagUse i path action events
    if h : (∀ u ∈ hs, u.1 ≠ x) ∧ q.pending = [] ∧ (local_types f)[x]? = some (.int .u32) ∧
        (q.live x = false ∨ q.hidden x = true) ∧ (∀ e ∈ xs, e.1 ≠ x) then
      if let some work := observeSelected D f calls dst hs q i x p tail use.down h fuel
          (segment D f calls dst fuel hs) then return work
      if let some site := Positions.tagSite D f p then
        if home : (hs.any fun u => decide (u = (site.home,site.parent))) = true ∧
            ((tagUses D f).any fun u => decide (u = site)) = true ∧
            q.filled site.home = true ∧ i = q.owner site.home ∧ p = site.place ∧
            Positions.allows site.required (q.sources site.home) = true ∧
            Linear.TagPath path action site.path site.count site.trail then
          let possible := (List.range site.count).filter fun k => (q.memory.entry site.home).admits k site.trail
          let check := fun k => segment D f calls dst fuel hs (q.observeTag site.home x k site.trail) xs tail
          if all : possible.all fun k => (check k).isSome || excludedAt D f p k then
            return ⟨fun z support => by
              obtain ⟨fresh,clear,reg,free,hidden⟩ := h
              obtain ⟨mem,observed,filled,rfl,rfl,allowed,kind⟩ := home
              obtain ⟨_,_,_,pr,part,tag,count,_⟩ := z.discriminants _ (member observed)
              refine .observeTag (root := q.owner site.home) (label := site.path)
                (.home (has z (member mem)) filled (.direct pr))
                (fun base v ty given => part base v ty (Positions.permits allowed base v given)) tag
                (preserve z fresh) (by simp [State.observedPlace,clear]) (z.localTy reg) free hidden ?_ ?_
              · rw [count]
                exact Linear.tagAccess use.down kind
              intro k lt known actual
              rw [count] at lt
              have ok := List.all_eq_true.mp all k (List.mem_filter.mpr ⟨List.mem_range.mpr lt,known⟩)
              simp only [Bool.or_eq_true] at ok
              rcases ok with next | bad
              · exact (Option.isSome_iff_exists.mp next).choose.down z support
              · exact (excludedAt_sound z pr bad actual).elim⟩
      let vs ← variants D f.generics (← Positions.result D f.generics p)
      let sites := if action == .inspect && !vs.isEmpty then
          [path,path.take (path.length - vs.length)] else [path]
      sites.findSome? fun site => do
        let ⟨n,src⟩ ← tagSource D f calls hs q i site p
        if kind : Linear.TagPath path action site n [] then
          let next ← segment D f calls dst fuel hs ((q.prepare x).note x (some (indices n))) xs tail
          return ⟨fun z support => by
            obtain ⟨fresh,clear,reg,free,hidden⟩ := h
            obtain ⟨_,_,slot,tag,count⟩ := src.down z support
            exact .tag (root := i) (label := site) (.cell slot) tag (preserve z fresh)
              (by simp [State.observedPlace,clear])
              (z.localTy reg) free hidden (by rw [count]; exact Linear.tagAccess use.down kind)
              (by rw [count]; exact next.down z support)⟩
        else none
    else none
  | fuel+1,hs,q,(i,⟨path,.header⟩) :: xs,.seq (.assign x (.operand (.copy y))) tail => do
    let name := readName q.pending y
    if h : q.hidden y = false ∧ (i,path) = name ∧
        (local_types f)[x]?.map (normalize f.generics) = some .raw_pointer ∧
        (local_types f)[y]?.map (normalize f.generics) = some .raw_pointer then
      let p ← segment D f calls dst fuel hs q (accessEvent name .copy :: xs)
        (.assign x (.operand (.copy y)) ⨾ tail)
      return ⟨fun z support => by
        rw [(Prod.mk.inj h.2.1).1,(Prod.mk.inj h.2.1).2]
        exact .observe h.1 (.pointer (.inr rfl) (z.compatible (t := .raw_pointer) h.2.2.1)
          (.inl (z.compatible (t := .raw_pointer) h.2.2.2)) (.inl rfl)) (p.down z support)⟩
    else none
  | fuel+1,hs,q,(i,⟨path,.inspect⟩) :: xs,.seq (.assign x (.operand (.copy y))) tail => do
    let raw := (i,⟨path,.inspect⟩) :: xs
    match via : q.productRead (.assign x (.operand (.copy y))) raw with
    | some ys =>
      let step ← segment D f calls dst fuel hs q ys (.seq (.assign x (.operand (.copy y))) tail)
      return ⟨fun z support => .viaOwner (by rw [State.viaOwner,via]; rfl) (step.down z support)⟩
    | none => pure ()
    -- Carry the same pending read through an unobservable register copy.
    if let some src := q.pending.lookup y then
      if let some t := (local_types f)[y]? then
        if ok : q.pending.lookup y = some src ∧ q.pending.lookup x = none ∧
            q.hidden y = false ∧ q.live y = true ∧ (local_types f)[y]? = some t ∧
            (local_types f)[x]?.map (normalize f.generics) = some (normalize f.generics t) ∧
            (∀ u ∈ hs, u.1 ≠ x) ∧ (q.live x = false ∨ q.hidden x = true) ∧
            (∀ e ∈ raw, e.1 ≠ x) then
          if let some step := segment D f calls dst fuel hs (q.relay x y src) raw tail then
            return ⟨fun z support => by
              obtain ⟨pending,free,visible,live,ty,dest,fresh,clear,unused⟩ := ok
              exact .relay pending free visible live (z.localTy ty)
                (z.compatible dest) (preserve z fresh) clear unused (step.down z support)⟩
    let name := readName q.pending y
    if h : q.hidden y = false ∧ i = name.1 ∧
        (local_types f)[x]?.map (normalize f.generics) = some .raw_pointer ∧
        ((local_types f)[y]?.map (normalize f.generics) = some .raw_pointer ∨
          (local_types f)[y]?.map (normalize f.generics) = some .non_null) ∧
        (path = name.2 ∨ path = name.2 ++ Borrow.Places.field 0) then
      if held : path = name.2 ++ Borrow.Places.field 0 ∧ q.pending = [(y,name)] ∧ q.live y = true ∧
          (local_types f)[y]?.map (normalize f.generics) = some .non_null ∧
          (∀ u ∈ hs, u.1 ≠ x) ∧ xs = (x,⟨[],.write⟩) :: xs.tail then
        if let some ⟨origin,observed⟩ := calls.inspection q y then
          if let some step := segment D f calls dst fuel hs
              (q.put x (q.inspectedLinks y (some origin))) xs.tail tail then
            return ⟨fun z support => by
              obtain ⟨_,source,live,ty,clear,write⟩ := held
              have src := z.compatible (t := .non_null) ty
              have dest := z.compatible (t := .raw_pointer) h.2.2.1
              rw [h.2.1]
              apply Segment.observe h.1 (.pointer (.inl rfl) dest (.inr src) h.2.2.2.2)
              rw [write]
              exact .pointerCopy false (some origin) (.inr (.inl (observed.down z))) (.inl rfl) (.inr source)
                h.1 live src (.inl dest) (preserve z clear) (step.down z support)⟩
      let p ← segment D f calls dst fuel hs q (accessEvent name .copy :: xs)
        (.assign x (.operand (.copy y)) ⨾ tail)
      return ⟨fun z _support => by
        obtain ⟨visible,rfl,dest,ptr,site⟩ := h
        exact .observe visible (.pointer (.inl rfl) (z.compatible (t := .raw_pointer) dest)
          (ptr.imp (z.compatible (t := .raw_pointer)) (z.compatible (t := .non_null))) site) (p.down z _support)⟩
    else none
  | fuel+1,hs,q,(i,⟨path,.inspect⟩) :: xs,
      .seq (.assign x (.intrinsic (.transmute a b) [.copy y])) tail => do
    -- Both headers can be monomorphic even if the enclosing function
    -- is generic. Reuse the byte-level proof for the concrete pair.
    let name := readName q.pending y
    match steps : unpackSteps name x tail xs with
    | some (ref,ys) =>
      let exposed ← headerLayout D f x y false
      let wide ← headerLayout D f x ref false
      match src : fixedType D f.generics (f.generics.terms.length + 1) a,
          tgt : fixedType D f.generics (f.generics.terms.length + 1) b with
      | some u,some v =>
        let change ← Transmutation.addressChange D u v
        let args ← parse D f q q.pending [a] [.copy y] (accessEvent name .copy :: ys)
        if h : q.hidden y = false ∧ i = name.1 ∧ path = name.2 ++ Borrow.Places.field 0 ∧
            (local_types f)[y]? = some a ∧ (local_types f)[x]? = some b ∧
            (∀ t ∈ hs, t.1 ≠ x) ∧ args.rest = (x,⟨[],.write⟩) :: args.rest.tail then
          let p ← segment D f calls dst fuel hs (q.put x (nonzeroAt [(0,0)])) args.rest.tail tail
          return ⟨fun z support => by
            obtain ⟨visible,root,atField,fromTy,toTy,clear,write⟩ := h
            rw [root,atField]
            have unpack : unpackLoan z.frame name x tail xs = some ys := by
              simp [unpackLoan,steps,guard,exposesAddress,wide.down z]
            apply Segment.observe visible (.address (exposed.down z) unpack)
            rw [args.shape,write]
            refine .value (fact := some [(0,0)]) rfl ?_ (args.typed z) (z.localTy toTy)
              (preserve z clear) .register (p.down z support)
            intro l vs _ read types
            obtain ⟨left,ha,_⟩ := z.valid.layout a (List.mem_of_getElem? fromTy)
            obtain ⟨right,hb,_⟩ := z.valid.layout b (List.mem_of_getElem? toTy)
            have hu := fixedType_sound z.env ha src
            have hv := fixedType_sound z.env hb tgt
            subst left right
            rw [resolve_eq (F := z.frame) hb]
            simp only [List.map_cons,List.map_nil,resolve_eq (F := z.frame) ha] at types
            obtain ⟨w,typed,eq,ptr⟩ := change.down z.frame a b (.copy y) ha hb l vs read types
            rw [eq]
            exact .single ⟨typed,by simpa using ptr⟩⟩
        else none
      | _,_ => none
    | none => none
  | fuel+1,hs,q,(i,⟨path,.inspect⟩) :: xs,.seq (.assign x (.variant_of (.copy y))) tail => do
    if h : q.hidden y = false ∧ (i,path) = readName q.pending y then
      let p ← segment D f calls dst fuel hs q (accessEvent (readName q.pending y) .copy :: xs)
        (.assign x (.variant_of (.copy y)) ⨾ tail)
      return ⟨fun z _support => by
        rw [← show accessEvent (readName q.pending y) .inspect = (i,⟨path,.inspect⟩) by rw [← h.2]; rfl]
        exact .observe h.1 .tag (p.down z _support)⟩
    else none
  | fuel+1,hs,q,raw,.seq (.cond x yes no) tail => do
    let args ← parse D f q q.pending [.bool] [x] raw
    let left ← Linear.guarded (P := q.allowsBool x true) fun _ =>
      segment D f calls dst fuel hs (q.tested x true) args.rest (Denotation.append yes tail)
    let right ← Linear.guarded (P := q.allowsBool x false) fun _ =>
      segment D f calls dst fuel hs (q.tested x false) args.rest (Denotation.append no tail)
    return ⟨fun z _support => by
      rw [args.shape]
      exact .branch (args.typed z) (fun h => left.down h z _support) (fun h => right.down h z _support)⟩
  | fuel+1,hs,q,raw,.seq (.assign x (.extract (.copy i) k j)) tail => do
    if !calls.fixed.isEmpty then
      if let some ⟨r,derived⟩ := Numeric.transport q (List.range (local_types f).length) i [(k,j)] then
        if let some parent := (local_types f)[i]? then
          if known : q.live i = true ∧ (local_types f)[i]? = some parent then
            let rest ← segment D f calls dst fuel hs (q.refined [r]) raw
              (.assign x (.extract (.copy i) k j) ⨾ tail)
            return ⟨fun z support => by
              refine .casesLocal [[r]] known.1 (z.localTy known.2) ?_ ?_
              · intro l v _ _ facts agree
                exact ⟨[r],.head _,fun p mem => by
                  obtain rfl := List.mem_singleton.mp mem
                  exact derived.down l facts agree⟩
              · intro group mem
                obtain rfl := List.mem_singleton.mp mem
                exact rest.down z support⟩
    if let some ⟨d,borrow,events,proof⟩ := Linear.header q x i k j tail raw then
      if let some wide := headerLayout D f d i borrow then
        let p ← segment D f calls dst fuel hs q events (.assign x (.extract (.copy i) k j) ⨾ tail)
        return ⟨fun z support => proof.down (wide.down z) (p.down z support)⟩
    match src : (local_types f)[i]?, dest : (local_types f)[x]? with
    | some parent,some result =>
      match shape : variants D f.generics parent with
      | some vs =>
        match branch : vs[k]? with
        | some ts =>
          match index : ts[j]? with
          | some field =>
            if h : Linear.FieldRead q i k j vs.length .raw_pointer .non_null
                (normalize f.generics field) (normalize f.generics result) ∧
                (vs.length = 1 ∨ vs.length ≤ 2^32 ∧ q.links i [] = some (.variant k)) then
              let shapeAt := fun z : Instance D f =>
                z.field (List.mem_of_getElem? src) (List.mem_of_getElem? dest) shape branch index h.1 h.2
              -- An extraction from a consumed product may be one
              -- intermediate value in a larger computation. Its input
              -- has already accounted for the whole source operation.
              if Linear.wholeRead q i raw then
                let stmt := Statement.assign x (.extract (.copy i) k j)
                let op : Operation D f calls q stmt :=
                  ⟨x,result,[parent],[.copy i],fun z => z.localTy dest,
                    fun z => Linear.selection (shapeAt z)⟩
                return ← produce D f calls dst hs q raw stmt tail op (segment D f calls dst fuel hs)
              if ready : q.live i = true ∧ q.hidden i = false ∧
                  (∀ u ∈ hs, u.1 ≠ x) ∧ q.pending.lookup x = none then
                let remember := ((q.links i []).any fun ref => ref matches .parameter ..) &&
                  (!(q.links i [(k,j)]).any (fun ref => ref matches .number ..) || Ranges.subtracted x tail)
                let p ← segment D f calls dst fuel hs (q.extract i j x k raw remember (arrayElement f.generics parent).isSome) raw tail
                return ⟨fun z support => by
                  obtain ⟨live,visible,fresh,free⟩ := ready
                  refine .extract (remember := remember) live visible (z.localTy src) (shapeAt z) (z.localTy dest)
                    (preserve z fresh) free ?_
                  obtain ⟨actual,ty,_⟩ := z.valid.layout parent (List.mem_of_getElem? src)
                  have eq : isArrayValue (resolve z.frame parent) = (arrayElement f.generics parent).isSome := by
                    rw [resolve_eq (F := z.frame) ty]
                    have shapeEq := variants_array z.env shape ty
                    cases actual <;> exact shapeEq
                  rw [eq]
                  exact p.down z support⟩
              else none
            else none
          | none => none
        | none => none
      | none => none
    | _,_ => none
  | fuel+1,hs,q,raw,.seq (.assign s (.size_of t)) tail =>
    scaleOffset D f calls dst hs q raw s t tail (segment D f calls dst fuel hs)
  | fuel+1,hs,q,raw,.seq (.assign x (.address_of place)) tail => do
    if let .further (.deref (.copy a) ty) (.copy idx) := place then
      if let some (.same i _) := q.links a [] then
        if let some (.parameter root exact) := q.links i [] then
          if let some F := calls.model then
            for r in calls.regions do
              if r.root != root then continue
              let some ⟨path,position⟩ := Ranges.inRegion D q i idx (r.view F) | continue
              let xs := raw.drop (q.indexReads place).length
              if ok : place = .further (.deref (.copy a) ty) (.copy idx) ∧
                  r ∈ calls.regions ∧ r.ty = ty ∧
                  q.links i [] = some (.parameter r.root exact) ∧ q.links a [] = some (.same i [(0,0)]) ∧
                  q.pending = [(a,i,Borrow.Places.field 0)] ∧ q.pending.lookup x = none ∧
                  (local_types f)[a]? = some .non_null ∧
                  (local_types f)[x]? = some .non_null ∧ (∀ u ∈ hs, u.1 ≠ x) ∧
                  raw = q.indexReads place ++ xs then
                let p ← segment D f calls dst fuel hs (afterCursor q x i path) xs tail
                return ⟨fun z support => by
                  obtain ⟨rfl,mem,rfl,source,link,pending,free,ptr,dest,fresh,eq⟩ := ok
                  obtain ⟨has,concrete,layout,_⟩ := support.indexed r mem
                  rw [eq]
                  exact .cursor (.input source has) rfl link position.down pending free (z.localTy ptr)
                    concrete layout (z.localTy dest) (preserve z fresh) (afterCursor_sound (p.down z support))⟩
    if let some ⟨steps,proof⟩ := splitMove D f fuel hs q place tail raw then
      if let some work := segment D f calls dst fuel hs q steps (.assign x (.address_of place) ⨾ tail) then
        return ⟨fun z support => proof.down z (work.down z support)⟩
    if let some ⟨events,via⟩ := calls.viaOwner q (.assign x (.address_of place)) raw (hs.map Prod.fst) then
      let p ← segment D f calls dst fuel hs q events (.seq (.assign x (.address_of place)) tail)
      return ⟨fun z support => .viaOwner (by simpa [homes,Function.comp_def] using via.down z) (p.down z support)⟩
    if let .deref (.copy _) _ := place then
      let stmt := Statement.assign x (.address_of place)
      if let some op := inspect D f calls q stmt then
        if let some checked := produce D f calls dst hs q raw stmt tail op
            (segment D f calls dst fuel hs) then return checked
    if let some checked := loadAddress D f calls dst hs q raw x place tail
        (segment D f calls dst fuel hs) then return checked
    let loc ← point D f calls hs q place
    match ty : (local_types f)[x]? with
    | some t =>
      if h : (∀ u ∈ hs, u.1 ≠ x) ∧ q.pending.lookup x = none ∧ q.indexReads place = [] then
        if clear : q.canBorrow place loc.root loc.path = true then
          let ⟨label,legal⟩ := calls.loanName q loc.root loc.path raw
          if let some args := Linear.addressArgs (hs.map Prod.fst) q loc.base label.1 label.2 (.scalar t) raw then
            if let some fixed := loc.fixed then
              let issued := q.issue x ⟨loc.base,0,loc.origin⟩ label.1 label.2 args.action
              let out := destination D f hs issued x t tail
              if hit : out.name = args.dest then
                let p ← segment D f calls dst fuel hs out.next args.rest out.tail
                return ⟨fun z support => by
                  rw [args.shape,← hit]
                  simpa only [h.2.2,List.nil_append] using Segment.borrow (fixed.down z support)
                    (.inl (legal.down z support)) (.single (addressUse z args.checked)) clear (z.localTy ty)
                    (preserve z h.1) (out.typed z) (p.down z support)⟩
            -- Erasure makes the successor independent of the byte offset.
            let issued := (q.issue x ⟨loc.base,0,loc.origin⟩ label.1 label.2 args.action).withLinks
              (q.install x untracked)
            let out := destination D f hs issued x t tail
            if hit : out.name = args.dest then
              let p ← segment D f calls dst fuel hs out.next args.rest out.tail
              return ⟨fun z _support => by
                obtain ⟨off,addr⟩ := loc.typed z _support
                obtain ⟨next,write,links,eq⟩ := destination_forget
                  (q := q.issue x ⟨loc.base,off,loc.origin⟩ label.1 label.2 args.action)
                  (links := q.install x untracked) (out.typed z)
                  (retainOthers q x (addressLink ⟨loc.base,off,loc.origin⟩))
                rw [args.shape,← hit]
                simpa only [h.2.2,List.nil_append] using Segment.borrow addr (.inl (legal.down z _support)) (.single (addressUse z args.checked))
                  clear (z.localTy ty) (preserve z h.1) write
                  (.weakenLinks links (by rw [eq]; exact p.down z _support))⟩
        if ptr : t = .non_null then
          let p ← segment D f calls dst fuel hs
            ((q.hold loc.root loc.path x ⟨loc.base,0,loc.origin⟩ place).withLinks
              (q.install x untracked)) raw tail
          return ⟨fun z _support => by
            obtain ⟨off,addr⟩ := loc.typed z _support
            simpa only [h.2.2,List.nil_append] using Segment.address addr (.inl rfl) h.2.1
              (z.pointer (ty.trans (congrArg some ptr))) (.inl rfl) (preserve z h.1) (.weakenLinks
                (retainOthers q x (addressLink ⟨loc.base,off,loc.origin⟩)) (p.down z _support))⟩
        else none
      else none
    | none => none
  | fuel+1,hs,q,raw,.seq (.store place src) tail => do
    if let some ⟨events,via⟩ := calls.viaOwner q (.store place src) raw (hs.map Prod.fst) then
      let p ← segment D f calls dst fuel hs q events (.seq (.store place src) tail)
      return ⟨fun z support => .viaOwner (by simpa [homes,Function.comp_def] using via.down z) (p.down z support)⟩
    if let .deref (.copy reg) ty := place then
      if let some (.returned id owner trail) := q.links reg [] then
        if let some path := calls.published.findSome? (fun
            | .storage entry _ path _ => if entry == id then some path else none
            | _ => none) then
          let access := q.storeAccess owner path
          let parsed ← parse D f q access.1 [ty] [src] raw
          let xs := parsed.rest.tail
          match slot : (local_types f)[reg]? with
          | none => none
          | some _ =>
            if ok : q.links reg [] = some (.returned id owner trail) ∧
                q.links owner [] = some (.returned id owner trail) ∧
                calls.published.any (fun u => decide (u = .storage id ty path trail)) = true ∧
                parsed.rest = access.2 :: xs ∧ place = .deref (.copy reg) ty then
              let next ← segment D f calls dst fuel hs q.flush.discard xs tail
              return ⟨fun z support => by
                obtain ⟨link,held,mem,rest,rfl⟩ := ok
                obtain ⟨rule,res,layout,can⟩ := support.published _ (member mem)
                rw [parsed.shape,rest]
                exact .writeStorage (.published (.original link held) rule) (z.localTy slot) res layout can (parsed.typed z)
                  (next.down z support)⟩
            else none
    let (i,base,path) ← Positions.name place
    let t ← Positions.result D f.generics place
    if home : (hs.any fun h => decide (h = (i,base))) = true ∧ q.filled i = true ∧
        ((Positions.stackWrites D f).any fun r => decide (r = ⟨i,base,path,place,.write t⟩)) = true then
      let access := q.storeAccess (q.owner i) path
      let args ← parse D f q access.1 [t] [src] raw
      let xs := args.rest.tail
      if ok : args.rest = access.2 :: xs then
        if let some patch := savedPatch i place q src then
          if let some next := segment D f calls dst fuel hs (q.flush.patchHome i patch.1) xs tail then
            return ⟨fun z support => by
              obtain ⟨_,off,pr,part,layout,round,exactPart⟩ := z.stackWrites _ (member home.2.2)
              rw [args.shape,ok]
              exact .writeFields (has z (member home.1)) home.2.1 (.ordinary (.direct pr))
                part.forget.stack layout (patch.2.down round exactPart) (args.typed z) (next.down z support)⟩
        let next ← segment D f calls dst fuel hs (q.flush.forgetHome i) xs tail
        return ⟨fun z support => by
          obtain ⟨_,off,pr,part,layout,can,_⟩ := z.stackWrites _ (member home.2.2)
          rw [args.shape,ok]
          exact .writePart (has z (member home.1)) home.2.1 (.ordinary (.direct pr)) part.forget.stack
            layout can.storable (args.typed z) (next.down z support)⟩
      else none
    if let some got := calls.received q ⟨i,base,path,place,.write t⟩ then
      let access := q.storeAccess got.name got.label
      let args ← parse D f q access.1 [t] [src] raw
      let xs := args.rest.tail
      if ok : args.rest = access.2 :: xs then
        let next ← segment D f calls dst fuel hs q.flush xs tail
        return ⟨fun z support => by
          obtain ⟨share,loc,name,cap,off,pr,part,layout,can,_⟩ := got.typed z support
          rw [cap] at share
          rw [args.shape,ok]
          have operands := args.typed z
          have site := loc pr
          rw [← Nat.zero_add off] at site
          have store := Segment.writePublished (src := src) (reads := args.reads) (.plain share) site part layout can.storable
            (by rw [State.publishedStore,name]; exact operands) (next.down z support)
          rw [State.publishedStore,name] at store
          exact store⟩
      else none
    if let some (.captured a d) := q.links i [] then
      let r : Positions.RequestAt := ⟨⟨i,base,path,place,.write t⟩,a,d⟩
      if let some ⟨(owner,key),check⟩ := calls.capture r then
        let .copy y := src | none
        let access := q.storeAccess i (.behind :: path)
        let args ← parse D f q access.1 [t] [src] raw
        let xs := args.rest.tail
        if ok : q.links i [] = some (.captured a d) ∧ args.rest = access.2 :: xs ∧ src = .copy y ∧
            q.captureKey y = some (owner,key) then
          let next ← segment D f calls dst fuel hs q.flush xs tail
          return ⟨fun z support => by
            obtain ⟨nested,mem,off,ty,pr,_,rule,rfl,eq,cap,allowed,layout,can⟩ := check.down z support
            obtain ⟨link,stream,rfl,hit⟩ := ok
            rw [args.shape,stream]
            exact .writeSlot (.component link nested) mem cap (.direct pr) rule allowed hit layout can
              (by rw [← eq]; exact args.typed z) (next.down z support)⟩
        else none
      if let some ⟨ref,v⟩ := calls.guardFor r true then
        let access := q.storeAccess i (.behind :: path)
        let args ← parse D f q access.1 [t] [src] raw
        let xs := args.rest.tail
        let good ← acceptsStore D f calls q src (ref.writable q.filled) tail
        if ok : q.links i [] = some (.captured a d) ∧ args.rest = access.2 :: xs then
          let next ← segment D f calls dst fuel hs q.flush xs tail
          return ⟨fun z support => by
            obtain ⟨nested,_,cap,g,mem,_,_,holder,key,project,ty,layout,spill,_⟩ := v.down z support
            have resolved : Concrete.scalar (.int g.kind) = resolve z.frame t := ty
            rw [args.shape,ok.2]
            refine .writeSelector (a := a) (i := i) (g := g) (by rw [holder]; exact ok.1)
              (by rw [holder]; exact nested) mem (by rw [holder]; exact cap) (.direct project)
              ?_ layout spill (by rw [resolved]; exact args.typed z) (next.down z support)
            rw [Positions.writable_options key]
            exact good.down z⟩
        else none
      if let some ⟨ref,v⟩ := calls.guardFor r false then
        let access := q.storeAccess i (.behind :: path)
        let args ← parse D f q access.1 [t] [src] raw
        let xs := args.rest.tail
        let .copy y := src | none
        if ok : q.links i [] = some (.captured a d) ∧ args.rest = access.2 :: xs ∧
            src = .copy y ∧ q.links y [] = some (.variant ref.tag) then
          let next ← segment D f calls dst fuel hs (q.setPayload ref.key ref.tag []) xs tail
          return ⟨fun z support => by
            obtain ⟨nested,_,cap,g,mem,slot,member,holder,key,project,ty,layout,spill,tag⟩ := v.down z support
            have resolved : slot.ty = resolve z.frame t := ty
            obtain ⟨_,tagged⟩ := tag rfl
            rw [args.shape,ok.2.1]
            refine .writeVariant (fields := []) (a := a) (i := i) (g := g) (by rw [holder]; exact ok.1)
              (by rw [holder]; exact nested) mem member (by rw [holder]; exact cap) (.whole (.inl rfl) ?_ spill)
              (.direct project) layout (by rw [resolved]; exact args.typed z) ?_
            · intro l w facts read typed
              rw [show slot.tag = ref.tag from congrArg Positions.FieldKey.tag key]
              rw [ok.2.2.1] at read
              exact Linear.selectedValue ok.2.2.2 tagged facts read typed
            · rw [show slot.key = ref.key from congrArg Positions.FieldKey.key key]
              exact next.down z support⟩
        else none
      if let some ⟨dom,v⟩ := calls.view r then
        let access := q.storeAccess i (.behind :: path)
        let args ← parse D f q access.1 [t] [src] raw
        let xs := args.rest.tail
        let good ← acceptsStore D f calls q src dom tail
        if ok : q.links i [] = some (.captured a d) ∧ args.rest = access.2 :: xs then
          let next ← segment D f calls dst fuel hs q.flush xs tail
          return ⟨fun z support => by
            obtain ⟨nested,_,cell,mem,plain,eq,project,cap,ty,layout,spill⟩ := v.down z support
            rw [args.shape,ok.2]
            exact .writeView (.holder ok.1 nested mem (.direct project)) cap
              ((good.down z).imp_left fun dom l value facts read typed =>
                ⟨typed,by rw [eq]; exact dom l value facts read,by simp [plain.1,plain.2]⟩)
              layout spill (by rw [ty]; exact args.typed z) (next.down z support)⟩
      if ok : q.links i [] = some (.captured a d) ∧ (calls.requests.any fun u => decide (u = r)) = true then
        let access := q.storeAccess i (.behind :: path)
        let args ← parse D f q access.1 [t] [src] raw
        let xs := args.rest.tail
        if stream : args.rest = access.2 :: xs then
          let next ← segment D f calls dst fuel hs q.flush xs tail
          return ⟨fun z support => by
            obtain ⟨empty,cap,cell,full,off,pr,update,layout,spill,_⟩ := support.requests r (member ok.2)
            subst cap
            have dst : q.protectedStore (calls.inputs z) i i a d (.behind :: path) = access := by
              simp [State.protectedStore,State.protectedName,State.contents,ok.1,access,
                show (calls.inputs z).contents a d = none from empty]
            rw [args.shape,stream,← congrArg Prod.snd dst]
            exact .writeInner ok.1 cell (.direct pr) update layout spill.storable (by rw [dst]; exact args.typed z)
              (next.down z support)⟩
    let cap ← calls.exclusive i
    let cells ← calls.cells i
    let dest := .behind :: path
    if ok : (Positions.stores D f).any (fun req => decide (req = (place,i,dest,t))) = true ∧
        q.live i = true ∧ q.original i = true then
      let access := q.storeAccess i dest
      let args ← parse D f q access.1 [t] [src] raw
      let xs := args.rest.tail
      if stream : args.rest = access.2 :: xs then
        let next ← segment D f calls dst fuel hs q.flush xs tail
        return ⟨fun z _support => by
          obtain ⟨off,projection,owned,layout,spill⟩ :=
            Positions.stored (Positions.storeCovered (_support.covered cells.down.1) (member ok.1))
          rw [args.shape,stream]
          exact .write ok.2.1 ok.2.2 (cap.down z).2 (.direct projection)
            (by rw [(cells.down.2 z).2]; exact owned) layout spill (args.typed z) (next.down z _support)⟩
      else none
    else none
  | fuel+1,hs,q,raw,.seq (.assign x (.load place)) tail => do
    if let some ⟨steps,proof⟩ := splitMove D f fuel hs q place tail raw then
      if let some work := segment D f calls dst fuel hs q steps (.assign x (.load place) ⨾ tail) then
        return ⟨fun z support => proof.down z (work.down z support)⟩
    if let some ⟨events,via⟩ := calls.viaOwner q (.assign x (.load place)) raw (hs.map Prod.fst) then
      let p ← segment D f calls dst fuel hs q events (.seq (.assign x (.load place)) tail)
      return ⟨fun z support => .viaOwner (by simpa [homes,Function.comp_def] using via.down z) (p.down z support)⟩
    if dst.trackBounds then
      if let some plan := proposeCover D f hs q x place tail then
        let check := fun fields => segment D f calls dst fuel hs (q.observeFields plan.home fields)
          raw (.seq (.assign x (.load place)) tail)
        if all : plan.groups.all (fun fields => (check fields).isSome) then
          return ⟨fun z support => by
            refine .casesHome plan.groups (has z plan.placed) plan.initialized (plan.covers z) ?_
            intro fields mem
            exact (Option.isSome_iff_exists.mp (List.all_eq_true.mp all fields mem)).choose.down z support⟩
    if !calls.guards.isEmpty then
      if let some (i,t,path) := Positions.name place then
        if let some (.captured a d) := q.links i [] then
          if let some ⟨ref,v⟩ := calls.guardFor ⟨⟨i,t,path,place,.read x⟩,a,d⟩ true then
            if h : q.links i [] = some (.captured a d) ∧ (∀ u ∈ hs, u.1 ≠ x) ∧ q.pending.lookup x = none then
              let check := fun pending xs k =>
                segment D f calls dst fuel hs (q.readSelector x pending ref.guards k
                  (Positions.options (ref.domain [k]))) xs tail
              match stream : raw with
              | e :: (y,⟨[],.write⟩) :: xs =>
                if direct : y = x ∧ q.pending = [] then
                  if let some use := Linear.operandUse (pointerAt D f x) false (i,.behind :: path) e then
                    if all : ∀ k ∈ ref.values, (check [] xs k).isSome = true then
                      return ⟨fun z support => by
                        obtain ⟨nested,_,cap,g,mem,_,_,holder,key,project,ty,layout⟩ := v.down z support
                        rw [stream,direct.1]
                        refine .readSelector (a := a) (i := i) (g := g) (by rw [holder]; exact h.1)
                          (by rw [holder]; exact nested) mem (by rw [holder]; exact cap)
                          (.direct project) (preserve z h.2.1) h.2.2 ty layout
                          (.bind direct.2 (use.down _ _ (z.loan ty))) ?_
                        intro k
                        rw [Positions.control_options key,show g.values = ref.values from congrArg Positions.FieldKey.values key,
                    show g.guards = ref.guards from congrArg Positions.FieldKey.guards key]
                        exact fun known => (Option.isSome_iff_exists.mp (all k known)).choose.down z support⟩
              | _ => pure ()
              if all : ∀ k ∈ ref.values,
                  (check ((x,i,.behind :: path) :: q.pending) raw k).isSome = true then
                return ⟨fun z support => by
                  obtain ⟨nested,_,cap,g,mem,_,_,holder,key,project,ty,layout⟩ := v.down z support
                  refine .readSelector (a := a) (i := i) (g := g) (by rw [holder]; exact h.1)
                    (by rw [holder]; exact nested) mem (by rw [holder]; exact cap)
                    (.direct project) (preserve z h.2.1) h.2.2 ty layout .later ?_
                  intro k
                  rw [Positions.control_options key,show g.values = ref.values from congrArg Positions.FieldKey.values key,
                    show g.guards = ref.guards from congrArg Positions.FieldKey.guards key]
                  exact fun known => (Option.isSome_iff_exists.mp (all k known)).choose.down z support⟩
              else none
    if let some slot := placedLoad D f calls hs q place x raw then
      let p ← segment D f calls dst fuel hs slot.next slot.rest tail
      return ⟨fun z _support => slot.checked z _support (p.down z _support)⟩
    match atPlace : place with
    | .deref (.copy a) t =>
      if h : (hs.any fun u => decide (u = (a,t))) = true ∧
          ((stackTypes f.body).any fun y => decide (y = t)) = true ∧ q.filled a = true ∧
          (∀ u ∈ hs, u.1 ≠ x) ∧ q.pending.lookup x = none ∧ (local_types f)[x]? = some t then
        let p ← segment D f calls dst fuel hs (q.load a x) raw tail
        return ⟨fun z _support => by
          obtain ⟨mem,stack,init,fresh,free,dest⟩ := h
          obtain ⟨res,layout,_⟩ := z.home (member stack)
          rw [atPlace]
          exact .load (.home (has z (member mem)) init (.ordinary (.direct (.base res))) PartOf.refl.forget.stack) (preserve z fresh) free
            (z.localTy dest) layout .later (p.down z _support)⟩
      else none
    | _ => none
  | _+1,_,q,raw,.seq (.return op) .skip => do
    let args ← parse D f q q.pending [f.result] [op] raw
    if h : args.rest = [] ∧ q.finished = true then
      return ⟨fun z _support => by
        rw [args.shape,h.1,List.append_nil]
        apply Segment.ret h.2
        rw [← z.result]
        exact args.typed z⟩
    else none
  | fuel+1,hs,q,raw,.seq stmt rest => do
    match via : q.productRead stmt raw with
    | some ys =>
      let step ← segment D f calls dst fuel hs q ys (.seq stmt rest)
      return ⟨fun z support => .viaOwner (by rw [State.viaOwner,via]; rfl) (step.down z support)⟩
    | none => pure ()
    match stream : raw with
    | e :: xs =>
      match selected : q.activation stmt e with
      | some x =>
        let p ← segment D f calls dst fuel hs (q.activate x) xs (.seq stmt rest)
        return ⟨fun z _support => by rw [stream]; exact .activate selected (p.down z _support)⟩
      | none => pure ()
    | [] => pure ()
    if let some ⟨xs,wrap⟩ := payloadStore D f calls q raw (.seq stmt rest) then
      let p ← segment D f calls dst fuel hs q xs (.seq stmt rest)
      return ⟨fun z support => wrap.down z support (p.down z support)⟩
    -- A pointer erased to a raw value still has a nonzero address.
    -- This fact needs neither a fixed layout nor a live source register.
    if let .assign x (.operand (.copy y)) := stmt then
      if let (i,⟨[],a⟩) :: (j,⟨[],.write⟩) :: xs := raw then
        if h : i = y ∧ j = x ∧ (a = .copy ∨ a = .move) ∧ q.pending = [] ∧
            q.hidden y = false ∧ q.live y = true ∧
            (local_types f)[y]?.map (normalize f.generics) = some .non_null ∧
            (local_types f)[x]?.map (normalize f.generics) = some .raw_pointer ∧
            (∀ u ∈ hs, u.1 ≠ x) ∧ stmt = .assign x (.operand (.copy y)) ∧
            raw = (i,⟨[],a⟩) :: (j,⟨[],.write⟩) :: xs then
          if (q.links y []).isNone then
            if let some p := segment D f calls dst fuel hs (q.put x nonzeroLink) xs rest then
              return ⟨fun z support => by
                obtain ⟨rfl,rfl,action,clear,visible,live,ty,dest,fresh,rfl,rfl⟩ := h
                exact .pointerCopy false none (.inl rfl) action (.inl ⟨clear,rfl,rfl⟩) visible live
                  (z.compatible (t := .non_null) ty) (.inl (z.compatible (t := .raw_pointer) dest))
                  (preserve z fresh) (p.down z support)⟩
    let op ← inspect D f calls q stmt
    produce D f calls dst hs q raw stmt rest op (segment D f calls dst fuel hs)

def program (D : Declarations) (f : Language.Function) (calls : Calls D f) :
    Nat → (hs : SymbolicHomes) → (q : State) → (raw : Trace) → (b : Body) →
    Option (PLift (∀ z : Instance D f, calls.Supports z → Storage.Linear.Program z.frame (calls.inputs z)
      f.parameters.length (homes hs z) q raw b))
  | 0,_,_,_,_ => none
  | fuel+1,hs,q,raw,.seq (.with_storage a t b) .skip => do
    if h : (∀ u ∈ calls.tracked hs, u.1 ≠ a) ∧ ((calls.tracked hs).all fun u => (q.memory.entry u.1).avoids a) = true ∧
        f.parameters.length ≤ a ∧ q.live a = false ∧
        q.filled a = false ∧ q.pending = [] ∧ (local_types f)[a]? = some .non_null ∧
        ((stackTypes f.body).any fun y => decide (y = t)) = true then
      let p ← program D f calls fuel ((a,t) :: hs) q raw b
      return ⟨fun z _support => by
        obtain ⟨fresh,unused,bound,free,empty,clear,dest,stack⟩ := h
        obtain ⟨res,layout,_⟩ := z.home (member stack)
        have sub : hs ⊆ calls.tracked hs := fun _ h => List.mem_append_left _ h
        exact .stack (preserve z fun _ h => fresh _ (sub h))
          (by rw [← Calls.tracked_eq _support]; exact fun _ _ _ mem => (keep z fresh _ _ _ mem).2)
          (by rw [← Calls.tracked_eq _support]; exact clearFor z unused) bound free empty clear (z.pointer dest) res layout (p.down z _support)⟩
    else none
  | fuel+1,hs,q,raw,.seq (.store (.deref (.copy a) t) (.copy i)) tail => do
    if h : (hs.any fun u => decide (u = (a,t))) = true ∧
        ((stackTypes f.body).any fun y => decide (y = t)) = true ∧ i < f.parameters.length ∧ q.live i = true ∧
        q.filled a = false ∧ q.pending = [] ∧ (local_types f)[i]? = some t then
      let p ← program D f calls fuel hs (q.spill a i) raw tail
      return ⟨fun z _support => by
        obtain ⟨mem,stack,bound,alive,empty,clear,dest⟩ := h
        obtain ⟨res,layout,spill⟩ := z.home (member stack)
        exact .spill (has z (member mem)) bound alive empty clear (z.localTy dest)
          res layout spill (p.down z _support)⟩
    else none
  | fuel+1,hs,q,raw,b => segment D f calls (.terminal D f) (fuel+1) hs (q.begin false) raw b

def check (image : MIR) (s : Source) (f : Language.Function) :=
  decide ((Linked.entries image).map Prod.fst).Nodup &&
    (Linear.trace (s.accesses f)).any fun raw =>
      (program (Linked.declarations image) f (.empty _ _)
        ((local_types f).length * 2 + raw.length * 3 + 2) [] (start f.parameters.length)
        raw f.body).isSome

def Uniform (image : MIR) (s : Source) (f : Language.Function) :=
  ∀ z : Instance image.program.declarations f, WellTyped z.frame s f .values

theorem sound {image s f} (ok : check image s f) : Uniform image s f := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,
    Option.isSome_iff_exists] at ok
  obtain ⟨unique,raw,row,proof,_⟩ := ok
  unfold Uniform
  rw [← Linked.declarations_eq unique]
  intro z
  exact ⟨trivial,.linear .values (.flat (Linear.trace_sound row)) (proof.down z (Calls.noRequests rfl rfl rfl rfl rfl rfl rfl rfl rfl z rfl (by simp [Calls.empty])))⟩

end Rust.Coverage.Symbolic
