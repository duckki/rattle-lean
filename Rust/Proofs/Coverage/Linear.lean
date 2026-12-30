-- Local: Reconstruct initialized registers and stack homes from Rattle instructions.
module

public import Rust.Proofs.Compatibility.References.Layout
public import Rust.Proofs.Coverage.Footprints
public import Rust.Proofs.Coverage.ByteViews
public import Rust.Proofs.Coverage.Floating
public import Rust.Proofs.Coverage.VariantCells
public import Rust.Proofs.Compatibility.Storage.Aliases
public import Rust.Proofs.Coverage.Results
public import Rust.Proofs.Coverage.Encoding
public import Rust.Proofs.Coverage.Comparisons
public import Rust.Proofs.Coverage.Reports
public import Rust.Proofs.Coverage.LoopHeaders

@[expose] public section
namespace Rust.Coverage.Linear
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.Storage Rust.Storage.Linear Rust.References Rust.Transfers Rust.Borrow.Flow

abbrev Trace := List Rust.Borrow.Places.Event
variable {D : Declarations} {F : Frame D}

theorem operand_total (frame : Frame D) (c : Concrete) (op : Operand) :
    TotalExpression frame (.operand op) [op] [c] c := by
  intro l vs reads types
  cases types with
  | cons hv rest =>
    cases rest
    cases h : Denotation.read (context_for frame) l op <;>
      simp [Language.traverse,h,Language.bind] at reads
    subst_vars
    exact ⟨_,hv,by simp [evaluate,h]⟩

/-- Forgetting non-nullness changes no bytes, including provenance. -/
theorem raw_operand (frame : Frame D) (op : Operand) :
    TotalExpression frame (.operand op) [op] [.scalar .non_null] (.scalar .raw_pointer) := by
  intro l vs read types
  obtain ⟨v,typed,value⟩ := operand_total frame _ op l vs read types
  exact ⟨v,eraseNonNull typed,value⟩

/-- Taking the address of a dereferenced raw pointer is a value
    operation. It resolves the type without accessing the referent. -/
theorem pointer_address (frame : Frame D) (i : Local) {ty c t}
    (res : concrete (context_for frame) ty = some c)
    (ptr : t = Concrete.scalar .raw_pointer ∨ t = .scalar .non_null) :
    TotalExpression frame (.address_of (.deref (.copy i) ty)) [.copy i] [t] t := by
  intro l vs read typed
  cases typed with
  | @cons _ v _ _ hv tail =>
    cases tail
    cases val : l i <;> simp [Language.traverse,Denotation.read,val,Language.bind] at read
    rw [read] at val
    refine ⟨v,hv,?_⟩
    obtain ⟨_,bytes,enc⟩ := hv
    rcases ptr with rfl | rfl <;> cases v <;> try contradiction
    all_goals simp [evaluate,with_place,Denotation.read,val,Language.bind,as_pointer,res]

def computation (frame : Frame D) (x : Local) : (rv : Rvalue) → Option (Expression frame rv)
  | .address_of (.deref (.copy i) ty) => do
    match res : concrete (context_for frame) ty with
    | none => none
    | some _ =>
      if let some (.scalar .non_null) := local_type frame x then
        return ⟨_,_,_,rfl,pointer_address frame i res (.inr rfl)⟩
      return ⟨_,_,_,rfl,pointer_address frame i res (.inl rfl)⟩
  | .operand op => do
    let c ← local_type frame x
    if let .scalar .raw_pointer := c then
      if let some (.scalar .non_null) := operandTy frame op then
        return ⟨[op],_,_,rfl,raw_operand frame op⟩
    return ⟨[op],[c],c,rfl,operand_total frame c op⟩
  | .rounding_cast .strict ty to _ =>
    match h : concrete (context_for frame) ty, g : concrete (context_for frame) to with
    | some (.scalar (.int _)),some (.scalar (.float _)) =>
      some ⟨_,_,_,rfl,Floating.integer_total h g⟩
    | _,_ => none
  | rv => expression frame rv <|> Arithmetic.check frame rv <|> Observations.check frame rv

theorem _root_.Rust.Storage.Linear.Operands.relabel {f : Frame D} {live hidden pending cs ops xs remaining}
    (args : Operands f live hidden pending cs ops xs) (eq : pending = remaining) :
    Operands f live hidden remaining cs ops xs := eq ▸ args

structure Parsed (F : Frame D) (live hidden : Local → Bool) (pending : Pending)
    (cs : List Concrete) (ops : List Operand) (raw : Trace) where
  reads : Trace
  rest : Trace
  shape : raw = reads ++ rest
  typed : Operands F live hidden pending cs ops reads

def operandUse (ptr pending : Bool) (src : Local × Borrow.Places.Path) :
    (e : Borrow.Places.Event) → Option (PLift (∀ D c, (ptr → loanPointer D c) → OperandUse D c src pending e))
  | (i,⟨path,a⟩) => do
    if use : (i,path) = src ∧ (a = .copy ∨ a = .move) then
      return ⟨fun _ _ _ => by
        rw [← show accessEvent src a = (i,⟨path,a⟩) by rw [← use.1]; rfl]
        exact .value use.2⟩
    else if h : ptr = true ∧ i = src.1 ∧ path = src.2 ++ [.behind] ∧ loan a = true then
      return ⟨fun _ _ typed => by
        rw [h.2.1,h.2.2.1]
        exact .reborrow (typed h.1) h.2.2.2⟩
    else if h : ptr = true ∧ pending = true ∧ a = .destroy ∧ i = src.1 ∧
        path.head? = some .behind ∧ path <+: src.2 ∧ Rattle.Typing.Side.behind ∉ src.2.drop path.length then
      return ⟨fun _ _ typed => by
        obtain ⟨allowed,rfl,rfl,rfl,behind,above,inside⟩ := h
        exact .destructive (typed allowed) behind above inside⟩
    else if h : ptr = true ∧ pending = true ∧ i = src.1 ∧ a = .move ∧
        path <+: src.2 ∧ Rattle.Typing.Side.behind ∉ src.2 then
      return ⟨fun _ _ typed => by
        obtain ⟨allowed,rfl,rfl,rfl,above,owned⟩ := h
        exact .component (typed allowed) above owned⟩
    else none

def parse (frame : Frame D) (live hidden : Local → Bool) :
    (pending : Pending) → (cs : List Concrete) → (ops : List Operand) →
    (raw : Trace) → Option (Parsed frame live hidden pending cs ops raw)
  | [],[],[],raw => some ⟨[],raw,rfl,.nil⟩
  | pending,c :: cs,.constant ty n :: ops,raw => do
    let tail ← parse frame live hidden pending cs ops raw
    if h : constantOK frame c ty n then
      return ⟨tail.reads,tail.rest,tail.shape,by
        have ok : Transfers.Input frame c (.operand (.constant ty n)) none :=
          checkInput_sound (fields := noFields D) h
        cases ok with
        | constant eq value => exact .constant eq value tail.typed⟩
    else none
  | pending,c :: cs,.copy x :: ops,raw => do
    if h : live x = true ∧ local_type frame x = some c then
      if tmp : hidden x then
        let tail ← parse frame live hidden pending cs ops raw
        return ⟨tail.reads,tail.rest,tail.shape,.temporary h.2 h.1 tmp tail.typed⟩
      else
        match head : raw with
        | e :: xs =>
          let use ← operandUse (loanPointer D c) (pending.lookup x).isSome (readName pending x) e
          let tail ← parse frame live hidden (pending.filter fun p => p.1 != x) cs ops xs
          return ⟨e :: tail.reads,tail.rest,by simp [head,tail.shape],
            .read h.2 h.1 (use.down _ _ id) tail.typed⟩
        | _ => none
    else none
  | _,_,_,_ => none
termination_by _ cs _ _ => cs.length

theorem valid {c} (ok : (layout_of D c).isSome) : HasLayout D c := by
  obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp ok
  simp [HasLayout,layout_for,eq]

theorem keep {hs : Homes} {x : Local} (ok : ∀ h ∈ hs, h.2.1 ≠ x) :
    Preserves hs x := fun _ _ _ mem => ok _ mem

structure Output (F : Frame D) (hs : Homes) (q : State) (x : Local) (c : Concrete)
    (rest : Body) where
  name : Local
  next : State
  tail : Body
  checked : Destination F hs q x c name next tail rest

/-- Choose a visible write or a temporary before continuing either
    concrete or symbolic execution. A temporary consumes no event. -/
structure Binding (q : State) (x : Local) (refs : Aliases) (rest : Body)
    (name : Local) (written : State) (after : Body) (events : Trace) where
  next : State
  remaining : Trace
  tail : Body
  checked : ∀ {D : Declarations} {frame : Frame D} {hs c},
    Destination frame hs (q.put x refs) x c name written after rest →
    OutputUse frame hs q x c refs events next remaining tail rest

def bindOutput (q : State) (x : Local) (refs : Aliases) (rest : Body)
    (name : Local) (written : State) (after : Body) (events : Trace) :
    Option (Binding q x refs rest name written after events) :=
  if write : events = (name,⟨[],.write⟩) :: events.tail then
    some ⟨written,events.tail,after,fun h => by
      generalize rem : events.tail = xs at write ⊢
      rw [write]
      exact .visible h⟩
  else if tmp : q.reusable x = true ∧ (∀ e ∈ events, e.1 ≠ x) then
    some ⟨q.prepare x [] refs,events,rest,fun _ => .scratch tmp.1 tmp.2⟩
  else none

def tagLayout (D : Declarations) (c : Concrete) : Option (Σ s, PLift (TagLayout D c s)) := do
  if plain : Layouts.plain D c then
    match shape : shape_of D c with
    | some s =>
      if h : leb s.size (max_type_size D.target) = true ∧
          s.tag.start + s.tag.size ≤ s.size ∧ s.variants.length ≤ 2^32 ∧
          tagAlign D s ∣ s.align ∧ tagAlign D s ∣ s.tag.start then
        have rep := Layouts.representation plain shape (by simp [if_small,only_if,h.1])
        return ⟨s,⟨shape,rep,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩⟩
      else none
    | none => none
  else none

/-- A narrow tag identifies the exact variant because the checked
    representation has at most 2^32 alternatives. -/
theorem selectedValue {q : State} {x c s k l v}
    (link : q.links x [] = some (.variant k)) (tag : TagLayout D c s)
    (facts : q.Facts l) (read : l x = some v) (typed : HasType D c v) :
    ∃ fields, v = .aggregate c k fields := by
  obtain ⟨own,j,vs,eq,bits⟩ := facts.selected x _ link
  cases Option.some.inj (read.symm.trans eq)
  obtain ⟨_,bytes,enc⟩ := typed
  simp only [layout_for,tag.layout,Option.getD_some,aggregate_layout] at enc
  by_cases same : own = c
  · subst own
    simp only [same_type,decide_true,Bool.cond_true,encode_variant] at enc
    obtain ⟨fields,actual,_⟩ := Option.bind_eq_some_iff.mp enc
    have lt := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp actual).choose tag.size
    change j % (2 ^ 32) = k at bits
    rw [Nat.mod_eq_of_lt lt] at bits
    subst k
    exact ⟨_,rfl⟩
  · simp [same_type,same] at enc

theorem selectedOrigin {q : State} {x c s k}
    (link : q.links x [] = some (.variant k)) (tag : TagLayout D c s)
    (round : Write.RoundTrip (layout_for D c)) : SpillOrigin D q x c (.selected k) := by
  refine ⟨round,?_⟩
  intro l v facts read typed base
  obtain ⟨_,rfl⟩ := selectedValue link tag facts read typed
  exact Origin.tagged_iff.mpr ⟨_,_,rfl⟩

def spill (D : Declarations) (q : State) (x : Local) (c : Concrete)
    (can : Write.RoundTrip (layout_for D c)) : Σ o, PLift (SpillOrigin D q x c o) :=
  match link : q.links x [],tagLayout D c with
  | some (.variant k),some ⟨_,tag⟩ => ⟨.selected k,⟨selectedOrigin link tag.down can⟩⟩
  | _,_ =>
    match known : q.possible x with
    | some [.aggregate _ k _] =>
      ⟨.selected k,⟨can,by
        intro l v facts read _ _
        obtain ⟨_,w,mem,get⟩ := facts.known x _ known
        cases Option.some.inj (get.symm.trans read)
        cases List.mem_singleton.mp mem
        exact Origin.tagged_iff.mpr ⟨_,_,rfl⟩⟩⟩
    | _ => ⟨.value,⟨can.storable,fun _ _ _ _ => trivial⟩⟩

/-- A returned region can have data and length under the same
    success payload. Only their shared prefix names the whole region. -/
def regionPrefix (r : RegionView) : Trail :=
  ((r.data.zip r.length).takeWhile fun (a,b) => a == b).map Prod.fst

def publicationPaths : ResultRule → List Trail
  | .views entries => entries.map Prod.fst
  | .observed _ path => [path]
  | .alternatives _ _ path true => [path]
  | .pointer _ _ _ path | .slots _ _ path | .graph _ _ path | .refined _ _ path | .storage _ _ path _ => [path]
  | .indirect cell => [cell.path]
  | .indexed r none => [regionPrefix r]
  | .indexed _ (some _) => [[]]
  | _ => []

/-- The contract can suggest a component even when its variant is
    unknown. A later load must establish the exact path separately. -/
def publishedFields (args : RegisterTypes) (q : State) (x : Local) : List Trail := Id.run do
  let some (.projected id pre) := (q.links x []).map Link.detached | return []
  let paths := publicationPaths (args.returns ⟨id,[]⟩)
  return paths.filterMap fun path =>
    if pre.isPrefixOf path then some (path.drop pre.length) else none

/-- Some operations can supply facts about the result register but
    cannot transfer links to its individual fields. Check that once,
    before constructing paths for a potentially large array. -/
def RootOnly (q : State) (x : Local) := ∀ p tail, q.links x (p :: tail) = none

def rootOnly (q : State) (x : Local) (stmt : Statement) (values : Results) :
    Option (PLift (RootOnly ((q.put x (q.resultLinks stmt)).note x values) x)) :=
  if h : (match stmt with
    | .assign _ (.operand ..) | .assign _ (.address_of ..) | .assign _ (.construct ..)
    | .assign _ (.extract ..) | .call .. => false
    | _ => true) = true ∧ exactAggregate values = none then
    some ⟨by
      obtain ⟨h,noFields⟩ := h
      intro p tail
      simp only [State.note,resultObservation,noFields,Option.bind_none,State.put,
        State.install,ite_true]
      unfold State.resultLinks
      split <;> try contradiction
      all_goals try rfl
      have miss (i to) : q.convertLinks i to (p :: tail) = none := by
        unfold State.convertLinks
        cases q.links i [] with
        | none => rfl
        | some v => cases v <;> try rfl
                    split <;> rfl
      rw [miss]
      rfl⟩
  else none

/-- Follow constructed payloads through nested products. A variant
    tag only selects paths to try. Every stored link is checked by
    `State.records` against the value actually written. -/
def constructedFields (D : Declarations) (q : State) (x : Local) :
    Nat → Concrete → Trail → List Trail
  | 0,_,_ => []
  | n+1,c,path => Id.run do
    let some vs := variants_of D c | return []
    let k ← match vs,q.links x path with
      | [_],_ => pure 0
      | _,some (.variant k) => pure k
      | _,_ => return []
    let some fields := vs[k]? | return []
    return fields.zipIdx.flatMap fun (child,j) =>
      let p := path ++ [(k,j)]
      match q.links x p with
      | some (.variant _) => p :: constructedFields D q x n child p
      | none =>
        -- An unchanged field may be nested under a fresh wrapper
        -- whose root does not have the old aggregate's type. Search
        -- untagged products without expanding unobserved arrays.
        match child with
        | .instance_of .. => p :: constructedFields D q x n child p
        | _ => [p]
      | _ => [p]

/-- Propose links for a whole value, fields of a product and any
    suggested components. Independent checking against the live
    register rejects unstable aliases or an incorrect trail. -/
def savedLinks (D : Declarations) (hs : Homes) (q : State) (x : Local) (c : Concrete)
    (trails : List Trail := []) (sparse : Option (PLift (RootOnly q x)) := none) : SavedLinks :=
  let record := fun path => do
    let ref ← (q.links x path).map q.snapshot
    guard (ref.fixed hs)
    match ref with
    | .variant _ =>
      guard (!path.isEmpty || (variants_of D c).any (fun vs => vs.length > 1))
      some (path,ref)
    | .literal .. | .lower .. | .upper .. | .nonzero | .address .. | .parameter .. |
      .captured .. | .functions .. | .projected .. | .protectedResult .. |
      .interior .. | .inputAddress .. => some (path,ref)
    | _ => none
  let common := if sparse.isSome then [] else constructedFields D q x (D.limits.max_type_depth + 1) c []
  let primary := [] :: common
  (if trails.isEmpty then primary else (primary ++ trails).eraseDups).filterMap record

def savedOrigin (D : Declarations) (hs : Homes) (q : State) (x : Local) (c : Concrete)
    (can : Write.RoundTrip (layout_for D c)) (trails : List Trail := [])
    (sparse : Option (PLift (RootOnly q x)) := none) :
    Σ o, PLift (SavedValue D hs q x c o) :=
  let fields := savedLinks D hs q x c trails sparse
  let ⟨o,stored⟩ := spill D q x c can
  if ok : fields ≠ [] ∧ q.records x fields hs then
    ⟨.saved fields o.observations,⟨.fields ⟨can,fun facts read typed base =>
      Origin.observed (stored.down.2 facts read typed base)⟩ ok.2⟩⟩
  else ⟨.plain o,⟨.plain stored.down⟩⟩

def destination (frame : Frame D) (hs : Homes) (q : State) (x : Local) (c : Concrete)
    (rest : Body) (args : RegisterTypes := .empty) (sparse : Option (PLift (RootOnly q x)) := none) :
    Option (Output frame hs q x c rest) :=
  match rest with
  | .seq (.store (.deref (.copy a) ty) (.copy i)) tail =>
    if h : x = i ∧ (hs.any fun u => decide (u = (a,a,c))) = true ∧ concrete (context_for frame) ty = some c ∧
        (layout_of D c).isSome = true ∧ checkSpill D (D.limits.max_type_depth + 1) c = true then
      let ⟨o,stored⟩ := savedOrigin D hs q x c (checkSpill_sound h.2.2.2.2) (publishedFields args q x) sparse
      some ⟨q.owner a,q.saveAs a o,tail,by
        obtain ⟨rfl,mem,res,layout,can⟩ := h
        exact .home (by simpa [List.any_eq_true] using mem) res (valid layout) stored.down⟩
    else some ⟨x,q,_,.register⟩
  | rest => some ⟨x,q,rest,.register⟩

structure Checked (F : Frame D) (imports : RegisterTypes) (q : State) (stmt : Statement) where
  target : Local
  ops : List Operand
  types : List Concrete
  result : Concrete
  typed : Computation F imports q target stmt ops types result

/-- A raw pointer can supply a non-null operand when the state proves
    that its address is nonzero. This recovers a value type only. -/
def registerType (frame : Frame D) (q : State) (op : Operand) (want : Concrete) :=
  if want = .scalar .non_null ∧ operandTy frame op = some (.scalar .raw_pointer) ∧
      (q.operandLinks op []).any Link.nonNull = true then Concrete.scalar .raw_pointer else want

private theorem argument {q : State} {op v c l}
    (facts : q.Facts l) (read : Denotation.read (context_for F) l op = some v)
    (typed : HasType D (registerType F q op c) v) : HasType D c v := by
  unfold registerType at typed
  split at typed
  · next h =>
    obtain ⟨rfl,_,link⟩ := h
    cases op with
    | constant => contradiction
    | copy i =>
      obtain ⟨p,get,ne⟩ := facts.nonzero i [] link
      cases Option.some.inj (get.symm.trans read)
      exact restoreNonNull ne typed
  · exact typed

def registerTypes (frame : Frame D) (q : State) : List Operand → List Concrete → List Concrete
  | op :: ops,c :: cs => registerType frame q op c :: registerTypes frame q ops cs
  | _,cs => cs

theorem registerTypes_sound {q : State} {ops vs cs l}
    (facts : q.Facts l)
    (read : Language.traverse (Denotation.read (context_for F) l) ops = some vs)
    (typed : ArgumentTypes D (registerTypes F q ops cs) vs) : ArgumentTypes D cs vs := by
  induction ops generalizing vs cs with
  | nil => exact typed
  | cons op ops ih =>
    cases cs with
    | nil => exact typed
    | cons c cs =>
      cases h : Denotation.read (context_for F) l op <;>
        cases rest : Language.traverse (Denotation.read (context_for F) l) ops <;>
        simp [Language.traverse,Language.bind,h,rest] at read
      subst vs
      cases typed with
      | cons head tail => exact .cons (argument facts h head) (ih rest tail)

/-- Exposing provenance reports the same address bits as a pure
    address read. Performing the operation still needs a separate
    resource contract, even when the address is discarded. -/
theorem exposure {imports : RegisterTypes} {q : State} {x op t}
    (allowed : Primitive.expose ∈ imports.primitives)
    (ptr : t = Concrete.scalar .raw_pointer ∨ t = .scalar .non_null) :
    Computation F imports q x (.assign x (.intrinsic .expose_provenance [op]))
      [op] [t] (.scalar (.int (unsigned_word D.target))) := by
  refine .primitive rfl rfl ?_
  intro l vs read typed
  cases typed with
  | @cons _ v _ _ input rest =>
    cases rest
    have raw : HasType D (.scalar .raw_pointer) v := by
      rcases ptr with rfl | rfl
      · exact input
      · exact eraseNonNull input
    obtain ⟨w,ok,eq⟩ := Arithmetic.addressBits (F := F) l [v] read (.cons raw .nil)
    obtain ⟨_,_,enc⟩ := raw
    cases v <;> try contradiction
    case ptr p =>
      rw [evaluate,read] at eq
      change gives (usize_value (context_for F) p.address) = gives w at eq
      cases eq
      refine ⟨_,.expose (p := p) allowed,fun _ => usize_value (context_for F) p.address,?_,fun _ => ok⟩
      rw [evaluate,read]
      rfl

def ordinary (frame : Frame D) {imports : RegisterTypes} (calls : DirectCalls imports) (q : State) :
    (stmt : Statement) → Option (Checked frame imports q stmt)
  | .assign x (.table_pointer i) =>
    match h : Rattle.Language.lookup frame.environment i with
    | some (.witness_of _ _) => some ⟨x,[],[],_,.symbol (.table h)⟩
    | _ => none
  | .assign x (.function_pointer (.function id [])) =>
    some ⟨x,[],[],_,.symbol (.function id)⟩
  | .assign x (.intrinsic .expose_provenance [op]) => do
    let t ← operandTy frame op
    if h : Primitive.expose ∈ imports.primitives ∧
        (t = Concrete.scalar .raw_pointer ∨ t = .scalar .non_null) then
      return ⟨x,[op],[t],_,exposure h.1 h.2⟩
    else none
  | .assign x rv => do
    if let some expr := computation frame x rv then
      return ⟨x,expr.ops,registerTypes frame q expr.ops expr.types,expr.result,
        .expression expr.shape fun l vs facts read typed =>
          expr.total l vs read (registerTypes_sound facts read typed)⟩
    match form : rv with
    | .binary op ty a b =>
      if let .copy i := a then
        if ok : op = .sub .strict ∧ ty = .usize ∧ a = .copy i then
          if let some ⟨_,d⟩ := Ranges.difference frame q x i b then
            return ⟨x,[a,b],[.scalar (.int (Ranges.word D)),.scalar (.int (Ranges.word D))],
              .scalar (.int (Ranges.word D)),by
                obtain ⟨rfl,rfl,rfl⟩ := ok
                rw [form]
                exact d.down.typed⟩
      if which : op = .div .strict ∨ op = .rem .strict then
        match t : concrete (context_for frame) ty with
        | some (.scalar (.int k)) =>
          if let some safe := Arithmetic.safePair frame q a b k then
            return ⟨x,[a,b],[.scalar (.int k),.scalar (.int k)],.scalar (.int k),by
              rw [form]; exact Arithmetic.divide which t safe.down⟩
        | _ => pure ()
    | _ => pure ()
    let ⟨v,value⟩ ← Results.exactValue frame q rv
    let c ← local_type frame x
    match shape : pureOperands rv with
    | some ops =>
      let types ← ops.mapM (operandTy frame)
      if h : (layout_of D c).isSome = true ∧ ((layout_for D c).encode 0 v).isSome = true then
        return ⟨x,ops,types,c,.expression shape fun l _ facts _ _ =>
          ⟨v,⟨valid h.1,Option.isSome_iff_exists.mp h.2⟩,value l facts⟩⟩
      else none
    | none => none
  | .call x (.indirect (.copy i)) ops => do
    match link : q.links i [] with
    | some (.functions ids) =>
      let (ps,c) ← ids.head?.bind calls.signature
      if all : ∀ id ∈ ids, calls.signature id = some (ps,c) then
        return ⟨x,.copy i :: ops,.scalar .non_null :: ps,c,
          .indirect link fun id mem => calls.declared id ps c (all id mem)⟩
      else none
    | _ => none
  | .call x (.function id []) ops =>
    match h : calls.signature id with
    | none => none
    | some (ps,c) => some ⟨x,ops,ps,c,.invoke .direct (calls.declared id ps c h)⟩
  | _ => none

structure Load (frame : Frame D) (imports : RegisterTypes) (hs : Homes)
    (q : State) (x : Local) (p : Place) (raw : Trace) where
  next : State
  rest : Trace
  checked : ∀ {n edge tail}, Segment frame imports n edge hs next rest tail →
    Segment frame imports n edge hs q raw (.assign x (.load p) ⨾ tail)

abbrev Cursor := Option (Local × Ty)

def Cursor.read (p : Place) : Cursor → Place
  | none => p
  | some (j,ty) => .deref (.copy j) ty

def Cursor.setup (p : Place) : Cursor → Body → Body
  | none => id
  | some (j,_) => fun rest => .assign j (.address_of p) ⨾ rest

structure ReadPath (F : Frame D) (hs : Homes) (q : State) (a y off : Nat) (c : Concrete)
    (p : Place) (cursor : Cursor) (xs : Trace) where
  name : Local
  path : Borrow.Places.Path
  state : State
  events : Trace
  rest : Trace
  shape : xs = events ++ rest
  empty : state.pending = []
  checked : ReloadPath F hs q a y off c (Cursor.read p cursor) name path state events (Cursor.setup p cursor)

set_option synthInstance.maxSize 512 in
def readPath (frame : Frame D) (hs : Homes) (q : State) {a off p path c} (y : Local)
    (proj : Projection frame a p (.behind :: path) c off)
    (cursor : Cursor) (xs : Trace) : Option (ReadPath frame hs (q.flush.store a) a y off c p cursor xs) := do
  match via : cursor with
  | none => return ⟨q.owner a,path,q.flush.store a,[],xs,rfl,rfl,by
      rw [via]; exact .direct (.direct proj)⟩
  | some (j,ty) =>
    match stream : xs with
    | (i,⟨pre,mode⟩) :: (z,⟨[],.write⟩) :: rest =>
      let ⟨slot,mem⟩ ← hs.attach.find? fun slot => slot.val.1 == a
      if ok : slot.1 = a ∧ slot.2.1 = a ∧
          off + (layout_for D c).size ≤ (layout_for D slot.2.2).size ∧
          i = q.owner a ∧ pre = path ∧ z = j ∧ loan mode = true ∧ j ≠ y ∧
          (∀ u ∈ hs, u.2.1 ≠ j) ∧ local_type frame j = some (.scalar .non_null) ∧
          concrete (context_for frame) ty = some c then
        let addr := (q.flush.store a).issue j ⟨a,off,p⟩ (q.owner a) path mode
        return ⟨j,[.behind],addr,[(q.owner a,⟨path,mode⟩),(j,⟨[],.write⟩)],rest,by
          rw [stream,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2.1]; rfl,rfl,by
          obtain ⟨one,two,bound,_,_,_,action,diff,fresh,dest,resolve⟩ := ok
          have member : (a,a,slot.2.2) ∈ hs := by
            rw [show (a,a,slot.2.2) = slot from Prod.ext one.symm (Prod.ext two.symm rfl)]
            exact mem
          have full : (q.flush.store a).filled a = true := by simp [State.store,enable]
          rw [via]
          exact .borrow member proj bound full rfl action diff
            (keep fresh) dest resolve⟩
      else none
    | _ => none

structure Reload (F : Frame D) (imports : RegisterTypes) (hs : Homes)
    (q : State) (w : Place) (y x : Local) (p : Place) (raw : Trace) (cursor : Cursor) where
  next : State
  rest : Trace
  checked : ∀ {n edge tail}, Segment F imports n edge hs next rest tail →
    Segment F imports n edge hs q raw
      (.store w (.copy y) ⨾ Cursor.setup p cursor (.assign x (.load (Cursor.read p cursor)) ⨾ tail))

set_option synthInstance.maxSize 512 in
/-- Check both source events, the stored type and the layout of the
    part read back. Only a consecutive reload can inherit these links. -/
def reload (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (w : Place) (y x : Local) (p : Place) (raw : Trace) (cursor : Cursor := none) :
    Option (Reload frame imports hs q w y x p raw cursor) := do
  let base ← Products.select frame w
  let a := base.root
  let target ← base.target (q.filled a)
  let part ← Products.relative base p
  let access := q.storeAccess (q.owner a) base.path
  if ok : (hs.any fun h => decide (h = (a,a,base.parent))) = true ∧
      (layout_of D base.child).isSome = true ∧
      checkSpill D (D.limits.max_type_depth + 1) base.child = true ∧
      (∀ u ∈ hs, u.2.1 ≠ x) ∧ local_type frame x = some part.child ∧
      (layout_of D part.child).isSome = true then
    let args ← parse frame q.live q.hidden access.1 [base.child] [.copy y] raw
    let xs := args.rest.tail
    if extra : args.rest = access.2 :: xs then
      let via ← readPath frame hs q y part.project cursor xs
      let refs := via.state.reloaded imports a (base.offset + part.delta) via.name via.path y part.trail
      let next := via.state.put x refs
      have step {pending ys}
          (use : LoadUse frame part.child via.state via.name via.path x pending via.rest ys) :
          ∀ {n edge tail}, Segment frame imports n edge hs { next with pending } ys tail →
            Segment frame imports n edge hs q raw
              (.store w (.copy y) ⨾ Cursor.setup p cursor (.assign x (.load (Cursor.read p cursor)) ⨾ tail)) := by
        intro n edge tail rest
        obtain ⟨home,layout,store,fresh,dest,child⟩ := ok
        rw [args.shape,extra,via.shape]
        exact .reload (by simpa [List.any_eq_true] using home) target.down
          (.direct base.project) (valid layout) (checkSpill_sound store)
          args.typed via.checked part.exactPart (keep fresh) dest (valid child) use rest
      match stream : via.rest with
      | e :: (z,⟨[],.write⟩) :: rest =>
        if direct : z = x then
          if let some use := operandUse (loanPointer D part.child) false (via.name,via.path) e then
            return ⟨{next with pending := []},rest,step (by
              rw [stream,direct]
              exact .bind via.empty (use.down _ _ id))⟩
      | _ => pure ()
      return ⟨{next with pending := [(x,via.name,via.path)]},via.rest,step (by
        simpa [via.empty] using (LoadUse.later (F := frame) (c := part.child) (q := via.state)
          (i := via.name) (path := via.path) (x := x) (xs := via.rest)))⟩
    else none
  else none

structure Cell (frame : Frame D) (imports : RegisterTypes) (hs : Homes)
    (q : State) (p : Place) (chosen : Option Nat := none) where
  name : Local
  path : Borrow.Places.Path
  ty : Concrete
  source : CellSource frame imports hs q p name path ty chosen

structure InputSlot (frame : Frame D) (imports : RegisterTypes) (q : State) (p : Place) where
  name : Local
  path : Borrow.Places.Path
  ty : Concrete
  root : Local
  offset : Nat
  live : q.live root = true
  original : q.original root = true
  address : Location frame q false p root offset name path ty
  member : (offset,ty) ∈ imports.cellsAt root

/-- The source event names the register being dereferenced. Both direct
    inputs and derived pointers can provide a cell at the physical offset
    from the allocation root. Keep the same location proof in either
    search for an input footprint or a protected view. -/
def inputLocation {α : Type} {frame : Frame D} {p : Place} (q : State)
    (part : Footprints.Selection frame p)
    (use : ∀ root offset, Location frame q false p root offset part.root part.path part.ty →
      Option α) : Option α := do
  match path : part.path with
  | .behind :: rest =>
    let loc : Location frame q false p part.root part.offset part.root part.path part.ty := by
      rw [path]
      exact .direct (path ▸ part.projection)
    if let some hit := use part.root part.offset loc then return hit
  | _ => pure ()
  match link : q.alias part.root with
  | some ref => use ref.root (ref.offset + part.offset) (.derived link part.projection)
  | none => none

def inputSlot (frame : Frame D) (imports : RegisterTypes)
    (q : State) (p : Place) : Option (InputSlot frame imports q p) := do
  let part ← Footprints.select frame p
  inputLocation q part fun root offset loc =>
    if h : q.live root = true ∧ q.original root = true ∧
        ((imports.cellsAt root).any fun u => decide (u = (offset,part.ty))) = true then
      some ⟨part.root,part.path,part.ty,root,offset,h.1,h.2.1,loc,
        by simpa [List.any_eq_true] using h.2.2⟩
    else none

/-- Recording an address for a copied pointer keeps its owner
    available for subsequent reads. A transferred storage token
    instead has to follow the copy itself. -/
def copyAddress (imports : RegisterTypes) (i : Local) (link : Option Link) :=
  Footprints.owned imports i && !(link matches some (.captured ..)) &&
    (imports.roots.contains i || match link with
    | some (.returned id _ []) =>
      -- Loading a protected pointer also needs the original slot.
      -- Its parent may have no separate whole-object read share.
      (imports.returns ⟨id,[]⟩ matches .pointer _ _ _ [] | .slots _ _ []) ||
        (imports.returns ⟨id,[]⟩).readableCell.isSome
    | some (.projected id path) => (imports.returns ⟨id,[]⟩ matches .views _ | .pointer .. | .slots ..) ||
        (path.isEmpty && (imports.returns ⟨id,[]⟩).readableCell.isSome)
    | _ => false)

def publication (q : State) (i : Local) (field : Trail := []) :
    Option (Σ id path, PLift (PublicationAt q i field id path)) := do
  match h : q.links i field with
  | some (.returned id _ path) => return ⟨id,path,⟨.direct h⟩⟩
  | some (.projected id path) => return ⟨id,path,⟨.component h⟩⟩
  | some (.stored id path ..) => return ⟨id,path,⟨.saved h⟩⟩
  | _ => none

def graphSource (frame : Frame D) (args : RegisterTypes) (q : State) (i : Local) :
    Option (Σ key src, PLift (GraphSource frame args q i key src)) := do
  match h : q.links i [] with
  | some (.graph key none src) => return ⟨key,src,⟨.child h⟩⟩
  | some (.captured a r none) =>
    if ok : args.nested a r = none ∧ r ∈ args.roots then return ⟨r,none,⟨.input h ok.1 ok.2⟩⟩
    else none
  | _ =>
    let ⟨id,path,pub⟩ ← publication q i
    match rule : args.returns ⟨id,[]⟩,ty : local_type frame i with
    | .graph g key trail,some _ =>
      if ok : g = args.readGraph ∧ path = trail then
        return ⟨key,none,⟨.result pub.down ty (by rw [rule,ok.1,ok.2])⟩⟩
      else none
    | _,_ => none

def graphView (frame : Frame D) (args : RegisterTypes) (q : State) (i : Local) :
    Option (Σ cell, PLift (GraphView frame args q i cell)) := do
  match h : q.links i [] with
  | some (.graph _ (some cell) _) => return ⟨cell,⟨.selected h⟩⟩
  | _ =>
    let ⟨key,_,src⟩ ← graphSource frame args q i
    match lookup : args.readGraph.lookup key with
    | some [cell] => return ⟨cell,⟨.unique src.down lookup⟩⟩
    | _ => none

def regionSource (imports : RegisterTypes) (q : State) (i : Local) :
    Option (Σ r, PLift (RegionSource imports q i r)) := do
  match link : q.links i [] with
  | some (.parameter a _) =>
    match rule : imports.regions.lookup a with
    | some r =>
      return ⟨r,⟨.input link (by
        obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp rule
        simp [eq])⟩⟩
    | none => none
  | _ =>
    let ⟨id,path,pub⟩ ← publication q i
    match rule : imports.returns ⟨id,[]⟩ with
    | .indexed full none =>
      let r := {full with data := full.data.drop path.length, length := full.length.drop path.length}
      if ok : full = regionAt path r then
        return ⟨r,⟨.result pub.down (by rw [← ok]; exact rule)⟩⟩
      else none
    | _ => none

def sharedResult (frame : Frame D) (imports : RegisterTypes) (q : State) (i : Local) :
    Option (Σ parent cap, PLift (SharedResult frame imports q i parent cap)) := do
  match link : q.links i [] with
  | some (.element j view k stride none) =>
    let ⟨r,source⟩ ← regionSource imports q j
    let some cap := r.elementAccess | none
    if h : view = r ∧ r.elementAccess = some cap ∧ r.referent = none ∧ r.tags = [] ∧ k = unsigned_word D.target ∧ stride = (layout_for D r.element).size then
      return ⟨r.element,cap,⟨by
        obtain ⟨rfl,each,plain,noTags,rfl,rfl⟩ := h
        exact .element source.down each plain noTags link⟩⟩
    else none
  | some (.same j path) =>
    let ⟨r,source⟩ ← regionSource imports q j
    match Ranges.boundAt q j r.length, ty : local_type frame i with
    | some ⟨kind,count,bound⟩, some _ =>
      if h : path = r.data ∧ r.elementAccess = none ∧ kind = unsigned_word D.target ∧ 0 < count ∧
          (layout_of D (.array_of r.element count)).isSome = true then
        return ⟨.array_of r.element count,false,⟨by
          obtain ⟨rfl,whole,rfl,pos,lay⟩ := h
          exact .indexed source.down whole link ty bound.down pos (valid lay)⟩⟩
      else none
    | _,_ => none
  | _ =>
    let ⟨id,path,source⟩ ← publication q i
    match h : (imports.returns ⟨id,[]⟩).readableCell with
    | some (c,cap) =>
      if atRoot : path = [] then return ⟨c,cap,⟨.whole (atRoot ▸ source.down) h⟩⟩
      else none
    | none =>
      match rule : imports.returns ⟨id,[]⟩ with
      | .views fields =>
        let (c,cap) ← fields.lookup path
        if ok : (fields.any fun f => decide (f = (path,c,cap))) = true ∧ (local_type frame i).isSome = true then
          return ⟨c,cap,⟨.field source.down rule (by simpa [List.any_eq_true] using ok.1)
            (Option.isSome_iff_exists.mp ok.2).choose_spec⟩⟩
        else none
      | _ => none

/-- Recover the original publication including any displacement saved
    when the cursor last moved. The same root is used for subsequent
    offset and array-window checks. -/
def readBase (frame : Frame D) (imports : RegisterTypes) (q : State) (i : Local) :
    Option (Σ c cap start, PLift (ReadBase frame imports q i c cap start)) := do
  match link : q.links i [] with
  | some (.interior id start _) =>
    match rule : (imports.returns ⟨id,[]⟩).readableCell with
    | some (c,cap) => return ⟨c,cap,start,⟨.interior link rule⟩⟩
    | none => none
  | _ =>
    let ⟨c,cap,source⟩ ← sharedResult frame imports q i
    return ⟨c,cap,0,⟨.direct source.down⟩⟩

/-- Separate slot facts by provider and byte offset. A candidate
    key only selects a holder. The slot type, permission and actual
    offset are checked independently at every load. -/
def fieldKey (id off : Nat) := (id + off) * (id + off) + id

def slotObject (frame : Frame D) (imports : RegisterTypes) (q : State) (i : Local) :
    Option (Σ _ : Nat, Σ parent fields, PLift (SlotObject frame imports q i parent fields)) := do
  let ⟨id,path,pub⟩ ← publication q i
  match rule : imports.returns ⟨id,[]⟩ with
  | .slots parent fields trail =>
    if h : path = trail ∧ (local_type frame i).isSome = true then
      return ⟨id,parent,fields,⟨.result (h.1 ▸ pub.down)
        (Option.isSome_iff_exists.mp h.2).choose_spec rule⟩⟩
    else none
  | _ => none

def publishedTarget (frame : Frame D) (imports : RegisterTypes) (q : State)
    (t : Concrete) (cap : Bool) : Nat → (y : Local) → Option (PLift (PublishedTarget frame imports q y t cap))
  | 0,_ => none
  | fuel+1,y => do
    if let some ⟨id,path,pub⟩ := publication q y then
      let rule := imports.returns ⟨id,[]⟩
      if h : path = [] ∧ rule.readableCell = some (t,cap) then
        return ⟨.whole (h.1 ▸ pub.down) h.2⟩
      match eq : imports.returns ⟨id,[]⟩ with
      | .views fields =>
        if h : (fields.any fun f => decide (f = (path,t,cap))) = true ∧ (local_type frame y).isSome = true then
          return ⟨.field pub.down (Option.isSome_iff_exists.mp h.2).choose_spec eq (by simpa [List.any_eq_true] using h.1)⟩
        else none
      | _ => none
    match link : q.alias y with
    | some ref =>
      if h : ref.offset = 0 then
        let src ← publishedTarget frame imports q t cap fuel ref.root
        return ⟨.address link h src.down⟩
      else none
    | none => none

def withinAllocation (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State) :
    Nat → (i : Local) → (off : Nat) → Option (PLift (WithinAllocation frame imports hs q i off))
  | 0,_,_ => none
  | fuel+1,i,off => do
    if h : off = 0 ∧ q.live i = true ∧ local_type frame i = some (.scalar .non_null) then
      return ⟨h.1.symm ▸ WithinAllocation.unchanged h.2.1 h.2.2⟩
    if let some ⟨_,c,_,obj⟩ := slotObject frame imports q i then
      if h : off ≤ (layout_for D c).size then return ⟨.slots obj.down h⟩
    if let some ⟨id,trail,source⟩ := publication q i then
      match rule : imports.returns ⟨id,[]⟩, ty : local_type frame i with
      | .storage c _ result _ true,some _ =>
        if h : result = trail ∧ q.live i = true ∧ off ≤ (layout_for D c).size then
          return ⟨.allocation source.down (h.1 ▸ rule) h.2.1 ty h.2.2⟩
      | _,_ => pure ()
    if let some ⟨c,_,start,source⟩ := readBase frame imports q i then
      if h : start + off ≤ (layout_for D c).size then return ⟨.published source.down h⟩
    if let some (_,_,c) := hs.find? (fun u => u.1 == i) then
      if h : (hs.any fun u => decide (u = (i,i,c))) = true ∧ off ≤ (layout_for D c).size then
        return ⟨.home (by simpa [List.any_eq_true] using h.1) h.2⟩
    match link : q.links i [] with
    | some (.graph _ (some cell) _) =>
      if fit : off ≤ (layout_for D cell.ty).size then return ⟨.graph link fit⟩
      else none
    | some (.protectedResult cell _ _) =>
      if fit : off ≤ cell.offset + (layout_for D cell.ty).size then
        return ⟨.protectedResult link fit⟩
      else none
    | some (.same j path) =>
      if off == 0 then
        if let [(0,k)] := path then
          match t : local_type frame j with
          | some parent =>
            if let some part := Products.lookup D parent k then
              if h : off = 0 ∧ path = [(0,k)] ∧ part.child = .scalar .non_null ∧ q.live j = true then
                return ⟨by
                  obtain ⟨rfl,rfl,child,live⟩ := h
                  exact .base live t (child ▸ part.typed) link⟩
          | _ => pure ()
      let ⟨r,source⟩ ← regionSource imports q j
      let some cap := r.elementAccess | none
      match ty : local_type frame i, Ranges.boundAt q j r.length with
      | some _,some ⟨kind,count,lower⟩ =>
        if h : r.elementAccess = some cap ∧ path = r.data ∧ kind = unsigned_word D.target ∧
            0 < count ∧ off ≤ count * (layout_for D r.element).size then
          return ⟨by
            obtain ⟨each,rfl,rfl,pos,fits⟩ := h
            exact .elements source.down each link ty lower.down pos fits⟩
        else none
      | _,_ => none
    | some (.captured a d (some _)) =>
      match rule : imports.nested a d with
      | some (_,c) =>
        if h : off ≤ (layout_for D c).size then return ⟨.captured link rule h⟩ else none
      | none => none
    | some (.captured a d) =>
      match rule : imports.nested a d with
      | some (_,c) =>
        if h : off ≤ (layout_for D c).size then return ⟨.captured link rule h⟩ else none
      | none =>
        if let some ok := imports.variants.attach.findSome? (fun ⟨g,mem⟩ => g.payloads.attach.findSome? fun ⟨x,hx⟩ =>
            if h : d = g.holder ∧ off ≤ x.offset + (layout_for D x.ty).size then
              some (PLift.up (WithinAllocation.guarded (F := frame) (homes := hs) (args := imports)
                (h.1 ▸ link) (h.1 ▸ rule) mem hx h.2))
            else none) then return ok
        (imports.views d).attach.findSome? fun ⟨cell,member⟩ =>
          if h : off ≤ cell.offset + (layout_for D cell.ty).size then
            some ⟨.view link rule member h⟩
          else none
    | _ =>
      match alias : q.alias i with
      | some ref =>
        let p ← withinAllocation frame imports hs q fuel ref.root (ref.offset + off)
        return ⟨.derived alias p.down⟩
      | none => none

/-- A load through a saved address and a load through a newly formed
    address use the same physical location. Resolve the base allocation
    and its byte displacement once. The component trail is also needed
    when the parent carries saved references. -/
structure AliasPart (D : Declarations) (parent : Concrete) (off : Nat) (c : Concrete) where
  trail : Trail
  bytes : PartOf D parent .value off c .value
  component : ExactPart D parent off c trail
  write : Unit → Option (PLift (WritablePart D parent off c))

def AliasPart.trans {a b c off delta} (outer : AliasPart D a off b) (inner : AliasPart D b delta c) :
    AliasPart D a (off + delta) c :=
  ⟨outer.trail ++ inner.trail,outer.bytes.trans inner.bytes,outer.component.trans inner.component,fun _ => do
    let lhs ← outer.write ()
    let rhs ← inner.write ()
    return ⟨lhs.down.trans rhs.down⟩⟩

def AliasPart.ofSlot {frame : Frame D} {p} (part : Products.Subplace frame p) :
    AliasPart D part.parent part.offset part.child :=
  ⟨part.trail,part.part,part.exactPart,part.write⟩

/-- A pointer can reach an interior field even after its original
    projection syntax has disappeared. Validate each enclosing layout
    and keep the corresponding update proof available for a store. -/
def findMember (D : Declarations) :
    Nat → (parent : Concrete) → (off : Nat) → (target : Concrete) → Option (AliasPart D parent off target)
  | 0,_,_,_ => none
  | fuel+1,parent,off,target => do
    if h : off = 0 ∧ parent = target then
      return h.1.symm ▸ h.2.symm ▸ (⟨[],.refl,.refl,fun _ => some ⟨.refl⟩⟩ :
        AliasPart D target 0 target)
    let candidates ← match parent with
      | .array_of elem _ => some [off / (layout_for D elem).size]
      | _ => do
        let some [fields] := variants_of D parent | none
        pure (List.range fields.length)
    candidates.findSome? fun j => do
      let member ← Products.lookup D parent j
      if h : member.offset ≤ off ∧
          off + (layout_for D target).size ≤ member.offset + (layout_for D member.child).size then
        let valid ← member.readable
        let outer : AliasPart D parent member.offset member.child :=
          ⟨[(0,j)],valid.down.1,valid.down.2,member.write⟩
        let inner ← findMember D fuel member.child (off - member.offset) target
        return (Nat.add_sub_of_le h.1) ▸ outer.trans inner
      else none

/-- A register used to compute a field address may be a copy of the
    allocation pointer. Suggest that same field path on its physical
    home. Both the offset and the type are checked at the use. -/
def onHome (a : Local) : Place → Place
  | .field_of p k j => .field_of (onHome a p) k j
  | .deref (.copy _) t => .deref (.copy a) t
  | p => p

def aliasPart (frame : Frame D) (parent : Concrete) {p : Place} (ref : Alias)
    (slot : Products.Subplace frame p) :
    Option (AliasPart D parent (ref.offset + slot.offset) slot.child) := do
  if let some home := Products.select frame ref.place then
    if h : home.offset = ref.offset ∧ home.child = slot.parent ∧
        home.parent = parent ∧ home.root = ref.root then
      let outer : AliasPart D parent ref.offset slot.parent := by
        rw [← h.1,← h.2.1,← h.2.2.1]
        exact .ofSlot home
      return outer.trans (.ofSlot slot)
  let outer ← findMember D (D.limits.max_type_depth + 1) parent ref.offset slot.parent
  return outer.trans (.ofSlot slot)

def protectedCell {frame : Frame D} (imports : RegisterTypes) (hs : Homes)
    {q : State} {p : Place} {i off name path c parent}
    (loc : Location frame q false p i off name path c)
    (part : PartOf D parent .value off c .value) : Option (Cell frame imports hs q p) := do
  match link : q.links i [] with
  | some (.captured a d _) =>
    match rule : imports.nested a d with
    | some (_,cell) =>
      if h : cell = parent then
        let source := q.protectedName imports i name a d path
        return ⟨source.1,source.2,c,.inner link rule loc (h.symm ▸ part)⟩
      else none
    | none => none
  | some (.interior id start _) =>
    match rule : (imports.returns ⟨id,[]⟩).readableCell with
    | some (cell,_) =>
      let outer ← findMember D (D.limits.max_type_depth + 1) cell start parent
      let src := q.publishedName imports i name path
      return ⟨src.1,src.2,c,.published (.interior link rule) loc (outer.bytes.trans part)⟩
    | _ => none
  | _ =>
    let ⟨cell,_,source⟩ ← sharedResult frame imports q i
    if h : cell = parent then
      let src := q.publishedName imports i name path
      return ⟨src.1,src.2,c,.returned source.down loc (h.symm ▸ part)⟩
    else none

def homePart (frame : Frame D) (hs : Homes) {p : Place} (ref : Alias)
    (slot : Products.Subplace frame p) :
    Option (Σ parent, AliasPart D parent (ref.offset + slot.offset) slot.child) := do
  let (_,_,parent) ← hs.find? (fun u => u.1 == ref.root)
  return ⟨parent,← aliasPart frame parent ref slot⟩

/-- Resolve nested fields against a declared cell, including an alias
    computed for a subobject of that cell. Both projections must agree
    on the type at the intermediate address and its byte offset. -/
def returnedCell (frame : Frame D) (imports : RegisterTypes) (hs : Homes)
    (q : State) (p : Place) : Option (Cell frame imports hs q p) := do
  let some slot := Products.select frame p | do
    let part ← Products.readable frame (fun _ => .value) p
    protectedCell (q := q) imports hs (.direct part.project) part.part
  let a := slot.root
  match link : q.alias a with
  | none => protectedCell (q := q) imports hs (.direct slot.project) slot.part
  | some ref =>
    let parent ← match q.links ref.root [] with
      | some (.captured i d _) => (imports.nested i d).map Prod.snd
      | _ => (sharedResult frame imports q ref.root).map Sigma.fst
    if let some part := aliasPart frame parent ref slot then
      return ← protectedCell imports hs (.derived link slot.project) part.bytes
    -- Reading a subarray does not give it the identity of a single
    -- field. Reuse the same range proof as for a resident stack home.
    let home ← Products.select frame ref.place
    if h : home.root = ref.root ∧ home.parent = parent then
      let inner ← Products.rebase home.part ref.offset slot.parent
      return ← protectedCell imports hs (.derived link slot.project)
        (h.2 ▸ inner.down.trans slot.part : PartOf D parent .value _ _ .value)
    else none

def inputCell (frame : Frame D) (imports : RegisterTypes) (hs : Homes)
    (q : State) (p : Place) : Option (Cell frame imports hs q p) := do
  let some a := inputSlot frame imports q p | returnedCell frame imports hs q p
  return ⟨a.name,a.path,a.ty,.input a.live a.original a.address a.member⟩

/-- The allocation, source name and byte proof are shared by reads,
    writes, saved components and tag observations. The optional exact
    trail and replacement proof are independent requirements. -/
structure HomeAccess (frame : Frame D) (hs : Homes) (q : State) (p : Place) where
  root : Local
  parent : Concrete
  name : Local
  path : Borrow.Places.Path
  child : Concrete
  offset : Nat
  mem : (root,root,parent) ∈ hs
  loc : Location frame q true p root offset name path child
  part : PartOf D parent (q.sources root) offset child .value
  exactPart : Option (Σ trail, PLift (ExactPartFrom D parent (q.sources root) offset child trail))
  write : Unit → Option (PLift (WritablePart D parent offset child (q.sources root)))

/-- An index into a displaced window is relative to that window.
    Reconstruct a candidate projection in the original array so that
    tag lookup uses the absolute component. The caller checks the
    parent, selected variant, byte offset and child type anew. -/
def arrayProjection (frame : Frame D) (q : State) (ref : Alias) (p : Place) : Option Place := do
  let .field_of (.deref (.copy a) _) 0 _ := ref.place | none
  let parent ← q.alias a
  let .deref (.copy home) t := parent.place | none
  guard (parent.root == ref.root && home == ref.root)
  let .array_of elem count ← concrete (context_for frame) t | none
  let stride := (layout_for D elem).size
  let k := ref.offset / stride
  guard (stride != 0 && k < count && k * stride == ref.offset)
  return Alias.project {ref with place := .field_of parent.place 0 k} p

def homeAccess (frame : Frame D) (hs : Homes) (q : State) (p : Place) :
    Option (HomeAccess frame hs q p) := do
  guard (!hs.isEmpty)
  let (i,_) ← pointerPath p
  if hs.any (fun h => h.1 == i) then
    if let some slot := Products.readable frame q.sources p then
      if mem : (hs.any fun h => decide (h = (slot.root,slot.root,slot.parent))) = true then
        return ⟨slot.root,slot.parent,q.owner slot.root,slot.path,slot.child,slot.offset,
          by simpa [List.any_eq_true] using mem,.direct slot.project,slot.part,slot.exactPart,slot.write⟩
  match link : q.alias i with
  | none => none
  | some ref =>
    guard (hs.any fun h => h.1 == ref.root)
    -- A copy of the allocation pointer can project fields of the
    -- underlying sum directly. The event still names the copy.
    if zero : ref.offset = 0 then
      if let some slot := Products.readable frame (fun _ => q.sources ref.root) p then
        if hit : (hs.any fun h => decide (h = (ref.root,ref.root,slot.parent))) = true ∧ slot.root = i then
          return ⟨ref.root,slot.parent,slot.root,.behind :: slot.path,slot.child,slot.offset,
            by simpa [List.any_eq_true] using hit.1,by
              have alias : q.alias slot.root = some ref := by rw [hit.2,link]
              simpa only [zero,Nat.zero_add] using Location.derived (stack := true) alias slot.project,
            slot.part,slot.exactPart,slot.write⟩
    -- A derived pointer can itself point into a selected variant.
    -- Rebuild the projection from the home so that each tag is
    -- checked at its full path. Check the actual displacement and
    -- result type independently before using the reconstructed path.
    if let some part := Footprints.select frame p then
      let proposed := (arrayProjection frame q ref p).getD (ref.project p)
      if let some full := Products.readable frame (fun _ => q.sources ref.root) proposed then
        if hit : (hs.any fun h => decide (h = (ref.root,ref.root,full.parent))) = true ∧
            full.root = ref.root ∧ part.root = i ∧ full.offset = ref.offset + part.offset ∧
            full.child = part.ty then
          return ⟨ref.root,full.parent,part.root,part.path,full.child,full.offset,
            by simpa [List.any_eq_true] using hit.1,by
              rw [hit.2.2.2.1,hit.2.2.2.2]
              exact .derived (by rw [hit.2.2.1,link]) part.projection,
            full.part,full.exactPart,full.write⟩
    let slot ← Products.select frame p
    if same : slot.root = i then
      have alias : q.alias slot.root = some ref := by rw [same,link]
      if let some ⟨parent,home⟩ := homePart frame hs ref slot then
        if mem : (hs.any fun h => decide (h = (ref.root,ref.root,parent))) = true then
          return ⟨ref.root,parent,slot.root,.behind :: slot.path,slot.child,ref.offset + slot.offset,
            by simpa [List.any_eq_true] using mem,.derived alias slot.project,home.bytes.forget,
            some ⟨home.trail,⟨home.component.under⟩⟩,fun _ => (home.write ()).map fun w => ⟨w.down.forget⟩⟩
      -- The saved address can start in a selected payload. Validate
      -- the intermediate child type before composing the two paths.
      let home ← Products.readable frame (fun _ => q.sources ref.root) (onHome ref.root ref.place)
      if hit : (hs.any fun h => decide (h = (ref.root,ref.root,home.parent))) = true ∧
          home.root = ref.root then
        have mem : (ref.root,ref.root,home.parent) ∈ hs := by simpa [List.any_eq_true] using hit.1
        if ok : home.offset = ref.offset ∧ home.child = slot.parent then
          let precise := home.exactPart.map fun ⟨trail,pr⟩ =>
            (⟨trail ++ slot.trail,⟨pr.down.trans (ok.2.symm ▸ slot.exactPart)⟩⟩ :
              Σ t, PLift (ExactPartFrom D home.parent (q.sources ref.root)
                (home.offset + slot.offset) slot.child t))
          return ⟨ref.root,home.parent,slot.root,.behind :: slot.path,slot.child,home.offset + slot.offset,
            mem,by rw [ok.1]; exact .derived alias slot.project,
            home.part.trans (ok.2.symm ▸ slot.part),precise,fun _ => do
              let outer ← home.write ()
              let inner ← slot.write ()
              return ⟨outer.down.trans (ok.2.symm ▸ inner.down)⟩⟩
        let parent ← Products.rebase home.part ref.offset slot.parent
        return ⟨ref.root,home.parent,slot.root,.behind :: slot.path,slot.child,ref.offset + slot.offset,
          mem,.derived alias slot.project,parent.down.trans slot.part,none,fun _ => none⟩
      else none
    else none

/-- A numeric view of an initialized home does not imply that it is a
    declared component. In particular, no saved link can be recovered
    by reinterpreting some other field with the same size. -/
structure StackView (frame : Frame D) (hs : Homes) (q : State) (p : Place) where
  root : Local
  parent : Concrete
  name : Local
  path : Borrow.Places.Path
  child : Concrete
  offset : Nat
  mem : (root,root,parent) ∈ hs
  filled : q.filled root = true
  loc : Location frame q true p root offset name path child
  bytes : StackWritable D parent offset child (q.sources root)

def stackView (frame : Frame D) (hs : Homes) (q : State) (p : Place) :
    Option (StackView frame hs q p) := do
  guard (!hs.isEmpty)
  let part ← Footprints.select frame p
  let check := fun (a off i path)
      (loc : Location frame q true p a off i path part.ty) => do
    let (_,_,parent) ← hs.find? fun u => u.1 == a
    if ok : q.filled a = true ∧ (hs.any fun h => decide (h = (a,a,parent))) = true then
      let bytes ← ByteViews.writable D parent off part.ty (q.sources a)
      return (⟨a,parent,i,path,part.ty,off,by simpa [List.any_eq_true] using ok.2,
        ok.1,loc,bytes.down⟩ : StackView frame hs q p)
    else none
  if hs.any (fun h => h.1 == part.root) then
    match path : part.path with
    | .behind :: rest =>
      check part.root part.offset (q.owner part.root) rest (.direct (path ▸ part.projection))
    | _ => none
  else
    match alias : q.alias part.root with
    | some ref =>
      check ref.root (ref.offset + part.offset) part.root part.path (.derived alias part.projection)
    | none => none

def cell (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State) (p : Place) :
    Option (Cell frame imports hs q p) := do
  if let some home := homeAccess frame hs q p then
    if filled : q.filled home.root then
      return ⟨home.name,q.stackPath imports home.name home.path,home.child,
        .home home.mem filled (.view home.loc) home.part.stack⟩
  if let some slot := stackView frame hs q p then
    return ⟨slot.name,q.stackPath imports slot.name slot.path,slot.child,
      .home slot.mem slot.filled (.view slot.loc) slot.bytes.read⟩
  inputCell frame imports hs q p

structure InputView (frame : Frame D) (imports : RegisterTypes) (q : State) (p : Place) where
  root : Local
  arg : Local
  key : Local
  cell : CellView
  name : Local
  path : Borrow.Places.Path
  link : q.links root [] = some (.captured arg key)
  rule : imports.nested arg key = none
  member : cell ∈ imports.views key
  loc : Location frame q false p root cell.offset name path cell.ty

def inputView (frame : Frame D) (imports : RegisterTypes) (q : State) (p : Place) :
    Option (InputView frame imports q p) := do
  let part ← Footprints.select frame p
  inputLocation q part fun root offset loc =>
    match link : q.links root [] with
    | some (.captured a d) =>
      if rule : imports.nested a d = none then
        (imports.views d).attach.findSome? fun ⟨cell,mem⟩ =>
          if ok : cell.offset = offset ∧ cell.ty = part.ty then
            some ⟨root,a,d,cell,part.root,part.path,link,rule,mem,by rw [ok.1,ok.2]; exact loc⟩
          else none
      else none
    | _ => none

structure ExactView (frame : Frame D) (imports : RegisterTypes) (q : State) (p : Place) where
  name : Local
  path : Borrow.Places.Path
  cell : CellView
  cap : Bool
  source : ViewSource frame imports q p name path cell cap

def exactView (frame : Frame D) (imports : RegisterTypes) (q : State) (p : Place) :
    Option (ExactView frame imports q p) := do
  if let some v := inputView frame imports q p then
    return ⟨v.name,v.path,v.cell,imports.cap v.key,.holder v.link v.rule v.member v.loc⟩
  let part ← Footprints.select frame p
  inputLocation q part fun root offset loc => do
    let ⟨id,trail,pub⟩ ← publication q root
    match rule : imports.returns ⟨id,[]⟩ with
    | .refined cell cap path =>
      match t : local_type frame root with
      | some _ =>
        if ok : trail = path ∧ cell.offset = offset ∧ cell.ty = part.ty then
          let src := q.publishedName imports root part.root part.path
          return ⟨src.1,src.2,cell,cap,.result (ok.1 ▸ pub.down) t rule
            (by rw [ok.2.1,ok.2.2]; exact loc)⟩
        else none
      | none => none
    | _ => none

/-- Derive the requested interval from one protected decode. A saved
    address may start inside a selected variant. Check its whole path
    and offset before composing the final field projection. -/
def viewPart (frame : Frame D) (q : State) {p : Place}
    (part : Footprints.Selection frame p) (offset : Nat) (cell : CellView) :
    Option (Σ chosen, PLift (PartOf D cell.ty (.tags cell.tags) offset part.ty (viewOrigin chosen))) := do
  let sources : Sources := fun _ => .tags cell.tags
  if let some ref := q.alias part.root then
    -- Reconstruct the complete path before looking up a nested tag.
    -- The saved syntax is a hint. Check type and cumulative offset.
    if let some full := Products.readable frame sources (ref.project p) then
      if ok : full.parent = cell.ty ∧ full.offset = offset ∧ full.child = part.ty then
        if let some ⟨trail,precise⟩ := full.exactPart then
          if let some k := cell.tags.lookup trail then
            if active : (trail,k) ∈ cell.tags then
              return ⟨some k,⟨by
                rw [← ok.1,← ok.2.1,← ok.2.2]
                exact precise.down.selected full.part active⟩⟩
        return ⟨none,⟨by rw [← ok.1,← ok.2.1,← ok.2.2]; exact full.part⟩⟩
    let outer ← Products.readable frame sources ref.place
    let inner ← Products.select frame p
    if ok : outer.parent = cell.ty ∧ outer.child = inner.parent ∧
        outer.offset = ref.offset ∧ outer.offset + inner.offset = offset ∧ inner.child = part.ty then
      return ⟨none,⟨by
        rw [← ok.1,← ok.2.2.2.1,← ok.2.2.2.2]
        exact outer.part.trans (ok.2.1.symm ▸ inner.part)⟩⟩
    else none
  else
    let full ← Products.readable frame sources p
    if ok : full.parent = cell.ty ∧ full.offset = offset ∧ full.child = part.ty then
      if let some ⟨trail,precise⟩ := full.exactPart then
        if let some k := cell.tags.lookup trail then
          if active : (trail,k) ∈ cell.tags then
            return ⟨some k,⟨by
              rw [← ok.1,← ok.2.1,← ok.2.2]
              exact precise.down.selected full.part active⟩⟩
      return ⟨none,⟨by rw [← ok.1,← ok.2.1,← ok.2.2]; exact full.part⟩⟩
    else none

def projectedView (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State) (p : Place) :
    Option (Σ chosen, Cell frame imports hs q p chosen) := do
  let part ← Footprints.select frame p
  inputLocation q part fun root offset loc => do
    match link : q.links root [] with
    | some (.captured a d) =>
      match rule : imports.nested a d with
      | some (cap,ty) =>
        let view := imports.nestedView a d cap ty
        guard view.variant.isSome
        let ⟨chosen,bytes⟩ ← viewPart frame q part offset view
        let src := q.protectedName imports root part.root a d part.path
        return ⟨chosen,src.1,src.2,part.ty,.protectedCell (.whole link rule loc) bytes.down⟩
      | none =>
        (imports.views d).attach.findSome? fun ⟨cell,mem⟩ => do
          if start : cell.offset = 0 then
            let ⟨chosen,bytes⟩ ← viewPart frame q part offset cell
            return ⟨chosen,part.root,part.path,part.ty,.view link rule mem
              (by rw [start,Nat.zero_add]; exact loc) bytes.down⟩
          else none
    | some (.graph _ (some cell) _) =>
      let ⟨chosen,bytes⟩ ← viewPart frame q part offset cell.view
      let name := q.graphName imports part.root part.path
      return ⟨chosen,name.1,name.2,part.ty,.protectedCell (.graph link loc) bytes.down⟩
    | some (.protectedResult cell _ _) =>
      if start : cell.offset = 0 then
        let ⟨chosen,bytes⟩ ← viewPart frame q part offset cell
        let src := q.publishedName imports root part.root part.path
        return ⟨chosen,src.1,src.2,part.ty,.protectedCell
          (.protectedResult link (by rw [start,Nat.zero_add]; exact loc)) bytes.down⟩
      else none
    | some (.element j observed kind stride pos) =>
      let ⟨r,source⟩ ← regionSource imports q j
      if ok : observed = r ∧ r.elementAccess = some false ∧ r.tags ≠ [] ∧
          kind = unsigned_word D.target ∧ stride = (layout_for D r.element).size then
        let view := r.cell fun t => decide (pos = some t)
        let ⟨chosen,bytes⟩ ← viewPart frame q part offset view
        return ⟨chosen,part.root,part.path,part.ty,by
          obtain ⟨rfl,each,marked,rfl,rfl⟩ := ok
          exact .protectedCell (.indexed source.down each marked link loc) bytes.down⟩
      else none
    | _ => do
      let ⟨id,trail,pub⟩ ← publication q root
      match rule : imports.returns ⟨id,[]⟩, ty : local_type frame root with
      | .refined cell cap path, some _ =>
        if ok : trail = path ∧ cell.offset = 0 then
          let ⟨chosen,bytes⟩ ← viewPart frame q part offset cell
          let src := q.publishedName imports root part.root part.path
          return ⟨chosen,src.1,src.2,part.ty,.protectedCell
            (.publication (ok.1 ▸ pub.down) ty rule (by rw [ok.2,Nat.zero_add]; exact loc)) bytes.down⟩
        else none
      | _,_ => none

structure Changing (frame : Frame D) (imports : RegisterTypes) (q : State) (p : Place)
    (view : VariantCell → VariantPayload → CellView) where
  root : Local
  arg : Local
  cell : VariantCell
  field : VariantPayload
  selected : field ∈ cell.payloads
  name : Local
  path : Borrow.Places.Path
  link : q.links root [] = some (.captured arg cell.holder)
  rule : imports.nested arg cell.holder = none
  member : cell ∈ imports.variants
  cap : imports.cap cell.holder = true
  loc : Location frame q false p root (view cell field).offset name path (view cell field).ty

def changing (frame : Frame D) (imports : RegisterTypes) (q : State) (p : Place) :
    (view : VariantCell → VariantPayload → CellView) → Option (Changing frame imports q p view) := fun view => do
  guard (!imports.variants.isEmpty)
  let part ← Footprints.select frame p
  inputLocation q part fun root offset loc => do
    let some (.captured a d) := q.links root [] | none
    imports.variants.attach.findSome? fun ⟨g,mem⟩ => g.payloads.attach.findSome? fun ⟨x,hx⟩ =>
      if h : g.holder = d ∧ q.links root [] = some (.captured a g.holder) ∧
          imports.nested a g.holder = none ∧ imports.cap g.holder = true ∧
          offset = (view g x).offset ∧ part.ty = (view g x).ty then
        some ⟨root,a,g,x,hx,part.root,part.path,h.2.1,h.2.2.1,mem,h.2.2.2.1,
          by rw [← h.2.2.2.2.1,← h.2.2.2.2.2]; exact loc⟩
      else none

/-- An interior pointer can hide projections preceding the dereference.
    Recover them as search hints. Both readers still prove the actual
    address, type and layout of the projected component. -/
def payloadPlace (q : State) (i : Local) (p : Place) :=
  ((q.alias i).map fun ref => ref.project p).getD p

/-- Replay a requested component against the current origin. An
    unobserved sum cannot supply an exact field, even when several
    variants use the same bytes. -/
structure SavedPart (D : Declarations) (parent : Concrete) (src : Storage.Origin) (path : Trail) where
  child : Concrete
  offset : Nat
  part : PartOf D parent src offset child .value
  precise : ExactPartFrom D parent src offset child path

def SavedPart.extend {parent src path} (outer : SavedPart D parent src path)
    (k j : Nat) : Option (SavedPart D parent src (path ++ [(k,j)])) := do
  if h : (path,k) ∈ src.observations then
    if let some f := Products.payloadAt D outer.child k j then
      return ⟨_,_,(outer.precise.selected outer.part h).trans f.part,outer.precise.payload h f.exactPart⟩
  if zero : k = 0 then
    let f ← Products.lookup D outer.child j
    let fits ← f.readable
    return ⟨_,_,outer.part.trans fits.down.1,by rw [zero]; exact outer.precise.trans fits.down.2⟩
  else none

def SavedPart.descend {parent src path} (outer : SavedPart D parent src path) :
    (more : Trail) → Option (SavedPart D parent src (path ++ more))
  | [] => some (by simpa using outer)
  | (k,j) :: rest => do
    let f ← outer.extend k j
    let sub ← f.descend rest
    return (by simpa using sub)

/-- An observation is attached to the slot containing the bytes. The
    trace can still name a derived pointer at the projected address. -/
structure ObservedSite (frame : Frame D) (imports : RegisterTypes) (hs : Homes)
    (q : State) (p : Place) where
  root : Local
  parent : Concrete
  offset : Nat
  name : Local
  path : Borrow.Places.Path
  child : Concrete
  origin : Storage.Origin
  trail : Trail
  site : SavedSite frame imports hs q false root parent p offset name path child origin
  part : PartOf D parent origin offset child .value
  precise : ExactPartFrom D parent origin offset child trail

def ObservedSite.cell {frame : Frame D} {imports hs q p} (s : ObservedSite frame imports hs q p) :
    Cell frame imports hs q p :=
  ⟨s.name,s.path,s.child,by
    obtain ⟨_,_,_,_,_,_,_,_,site,part,_⟩ := s
    cases site with
    | home mem active loc => exact .home mem active (.ordinary loc) part.stack
    | guarded link rule mem member cap active loc =>
      exact .protectedCell (.guarded link rule mem member cap active loc) part⟩

def observedPayload (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State) (p : Place) :
    Option (ObservedSite frame imports hs q p) := do
  guard (!imports.variants.isEmpty)
  let part ← Footprints.select frame p
  inputLocation q part fun root offset loc => do
    let some (.captured a _) := q.links root [] | none
    imports.variants.attach.findSome? fun ⟨g,mem⟩ => g.payloads.attach.findSome? fun ⟨x,hx⟩ => do
      if h : q.links root [] = some (.captured a g.holder) ∧
          imports.nested a g.holder = none ∧ imports.cap g.holder = true ∧ q.filled x.key = true then
        let start : SavedPart D x.ty (.tags (q.payloadView x).tags) [] :=
          ⟨_,_,PartOf.refl.forget,ExactPart.refl.under⟩
        let path := VariantCells.trail (payloadPlace q part.root p)
        (List.range path.length).findSome? fun n => do
          let trail := path.drop n
          let piece ← start.descend trail
          if ok : offset = x.offset + piece.offset ∧ part.ty = piece.child then
            return ⟨_,_,piece.offset,part.root,part.path,piece.child,_,_,
              .guarded h.1 h.2.1 mem hx h.2.2.1 h.2.2.2
                (by rw [← ok.1,← ok.2]; exact loc),piece.part,piece.precise⟩
          else none
      else none

def changingPart (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State) (p : Place) :
    Option (Cell frame imports hs q p) := do
  guard (!imports.variants.isEmpty)
  if let some site := observedPayload frame imports hs q p then return site.cell
  let part ← Footprints.select frame p
  inputLocation q part fun root offset loc => do
    let some (.captured a _) := q.links root [] | none
    imports.variants.attach.findSome? fun ⟨g,mem⟩ => g.payloads.attach.findSome? fun ⟨x,hx⟩ => do
      if h : q.links root [] = some (.captured a g.holder) ∧
          imports.nested a g.holder = none ∧ imports.cap g.holder = true ∧ q.filled x.key = true then
        let ⟨off,bytes⟩ ← VariantCells.part D (x.view true) (payloadPlace q part.root p) offset part.ty
        return ⟨part.root,part.path,part.ty,.protectedCell
          (.guarded h.1 h.2.1 mem hx h.2.2.1 h.2.2.2
            (by rw [← show offset = x.offset + off from bytes.down.1]; exact loc))
          (bytes.down.2.weaken (q.payloadDeclared x))⟩
      else none

def canStore (frame : Frame D) (q : State) (src : Operand) (cell : CellView) :
    Option (PLift (∀ l v, q.Facts l → Denotation.read (context_for frame) l src = some v →
      admits cell.options v)) := do
  match dom : cell.domain with
  | none => return ⟨by intros; simp [CellView.options,dom,admits]⟩
  | some (k,xs) =>
    match read : Denotation.read (context_for frame) (Results.fixed q) src with
    | some (.int j (.pos n)) =>
      if ok : j = k ∧ n ∈ xs then
        return ⟨by
          intro l v facts actual
          have hit := Results.fixed_read facts read
          cases Option.some.inj (actual.symm.trans hit)
          simp [admits,CellView.options,dom,ok.1,ok.2]⟩
      else none
    | _ => none

def preservesView (frame : Frame D) (imports : RegisterTypes) (q : State)
    (src : Operand) (cell : CellView) (tail : Body) :
    Option (PLift ((∀ l v, q.Facts l → Denotation.read (context_for frame) l src = some v →
      admits cell.options v) ∨ abortsImmediately imports tail = true)) :=
  if stops : abortsImmediately imports tail then some ⟨.inr stops⟩
  else (canStore frame q src cell).map fun h => ⟨.inl h.down⟩

/-- An update can narrow a target set, but cannot install a new
    target outside the common invariant. -/
def storeFact (frame : Frame D) (q : State) (src : Operand) (cell : CellView) :
    Option (PLift (∀ l v, q.Facts l → Denotation.read (context_for frame) l src = some v →
      ∀ fact, cell.fact = some fact → fact.accept v)) := do
  match rule : cell.fact with
  | none => return ⟨by intro _ _ _ _ _ eq; rw [rule] at eq; contradiction⟩
  | some (.exactValue w) =>
    if fixed : Denotation.read (context_for frame) (Results.fixed q) src = some w then
      return ⟨by
        intro l v facts actual fact eq
        rw [rule] at eq
        cases Option.some.inj eq
        exact Option.some.inj (actual.symm.trans (Results.fixed_read facts fixed))⟩
    else none
  | some (.atMost k n) =>
    let .copy i := src | none
    if link : src = .copy i ∧ q.links i [] = some (.upper k n) then
      return ⟨by
        intro l v facts read fact eq
        rw [rule] at eq
        cases Option.some.inj eq
        rw [link.1] at read
        obtain ⟨a,le,actual⟩ := facts.upper i [] _ _ link.2
        exact ⟨a,le,Option.some.inj (read.symm.trans actual)⟩⟩
    else none
  | some .nonzero =>
    match op : src with
    | .copy i =>
      if nz : (q.links i []).any Link.nonNull = true then
        return ⟨by
          intro l v facts read fact eq
          rw [rule] at eq
          cases Option.some.inj eq
          rw [op] at read
          obtain ⟨p,actual,ne⟩ := facts.nonzero i [] nz
          exact ⟨p,Option.some.inj (read.symm.trans actual),ne⟩⟩
      else none
    | _ => none
  | some (.functions ids) =>
    match op : src with
    | .copy i =>
      match link : q.links i [] with
      | some (.functions targets) =>
        if subset : targets.all ids.contains then
          return ⟨by
            intro l v facts read fact eq
            rw [rule] at eq
            cases Option.some.inj eq
            obtain ⟨id,mem,get⟩ := facts.function _ _ link
            rw [op] at read
            change l i = some v at read
            rw [read] at get
            exact ⟨id,by simpa using (List.all_eq_true.mp subset id mem),get⟩⟩
        else none
      | _ => none
    | _ => none

/-- The checked read operation, shared by concrete and symbolic
    placement. Its continuation receives exactly the facts recovered
    from the selected location. -/
abbrev Reads (frame : Frame D) (imports : RegisterTypes) (hs : Homes)
    (q : State) (p : Place) (name : Local) (path : Borrow.Places.Path)
    (ty : Concrete) (after : Local → Pending → State) : Prop :=
  ∀ {n edge x pending raw xs tail}, Preserves hs x → q.pending.lookup x = none →
    local_type frame x = some ty → HasLayout D ty → LoadUse frame ty q name path x pending raw xs →
    Segment frame imports n edge hs (after x pending) xs tail →
    Segment frame imports n edge hs q raw (.assign x (.load p) ⨾ tail)

structure Reader (frame : Frame D) (imports : RegisterTypes) (hs : Homes)
    (q : State) (p : Place) where
  name : Local
  path : Borrow.Places.Path
  ty : Concrete
  after : Local → Pending → State
  checked : Reads frame imports hs q p name path ty after

def holderBase (args : RegisterTypes) (q : State) (i : Local) :
    Option (Σ r, PLift (HolderBase args q i r ∧ r ∈ args.roots)) := do
  if h : q.live i = true ∧ q.original i = true ∧ i ∈ args.roots then
    return ⟨i,⟨.original h.1 h.2.1,h.2.2⟩⟩
  match link : q.links i [] with
  | some (.captured j r) =>
    if h : args.nested j r = none ∧ r ∈ args.roots then
      return ⟨r,⟨.component link h.1,h.2⟩⟩
    else none
  | _ => none

def restoreAt {frame : Frame D} {q : State} {p : Place} {off a i path}
    (imports : RegisterTypes) (hs : Homes)
    (loc : Location frame q true p a off i path (.scalar .non_null)) :
    Option (Reader frame imports hs q p) := do
  match source : q.sources a with
  | .root r =>
    if hit : (hs.any fun u => decide (u = (a,a,.scalar .non_null))) = true ∧
        q.filled a = true ∧ off = 0 ∧ r ∈ imports.roots ∧ q.live r = true ∧ q.original r = true then
      return ⟨i,path,.scalar .non_null,fun x pending => {q.point x (identityAddress r) with pending},by
        obtain ⟨mem,filled,zero,root,live,orig⟩ := hit
        refine .restore false (.home (by simpa [List.any_eq_true] using mem) filled loc) (.original ?_ root live orig)
        rw [source,zero]
        exact PartOf.refl⟩
    else none
  | _ => none

def restored (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State) :
    (p : Place) → Option (Reader frame imports hs q p)
  | .deref (.copy a) ty =>
    if h : concrete (context_for frame) ty = some (.scalar .non_null) then
      match link : q.alias a with
      | some _ => restoreAt imports hs (q := q) (.derived link (.base h))
      | none => restoreAt imports hs (q := q) (.direct (.base h))
    else none
  | _ => none

/-- Distinguish the representation in the stack slot from the
    register type used by the following computation. -/
def restoredType (args : RegisterTypes) (refs : Aliases) (src target : Concrete) :
    Option (PLift (RestoreType args refs src target)) :=
  if eq : src = target then some ⟨eq ▸ .same⟩ else
  match src,target with
  | .scalar .non_null,.scalar .raw_pointer => some ⟨.erase⟩
  | .scalar .raw_pointer,.scalar .non_null =>
    match hit : refs [] with
    | some .nonzero => some ⟨.nonzero hit⟩
    | some (.projected id trail) =>
      match rule : args.returns ⟨id,[]⟩ with
      | .storage _ _ atResult true _ =>
        if same : atResult = trail then some ⟨.allocation hit (same ▸ rule)⟩ else none
      | _ => none
    | some (.protectedResult ..) => some ⟨.published hit⟩
    | some (.captured a d _) =>
      match slot : args.nested a d with
      | some (_,_) => some ⟨.captured hit slot⟩
      | none => none
    | _ => none
  | _,_ => none

/-- A record survives only at the physical home carrying its bytes.
    The exact subobject proof checks both the offset and the field trail. -/

def fromMemory (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (p : Place) (want : Option Concrete := none) : Option (Reader frame imports hs q p) := do
  let (i,_) ← pointerPath p
  let root := ((q.alias i).map Alias.root).getD i
  guard (q.memory.entry root matches .saved ..)
  let home ← homeAccess frame hs q p
  let ⟨trail,precise⟩ ← home.exactPart
  match entry : q.memory.entry home.root with
  | .saved links _ =>
    if ok : q.filled home.root = true ∧ ([],Link.parameter home.name true) ∈ links ∧
        q.links home.name [] = some (.parameter home.name true) then
      let refs := q.fromSlot imports home.root home.offset home.name home.path
        (argumentLinks home.name trail)
      return ⟨home.name,home.path,home.child,fun x pending => {q.put x refs with pending},
        .restore true (.home home.mem ok.1 home.loc) (.argument entry ok.2.1 ok.2.2 home.part precise.down)⟩
    guard (links.any fun item => trail.isPrefixOf item.1)
    if h : q.filled home.root = true ∧ (∀ item ∈ links, item.2.fixed hs = true) then
      let saved := links.atPart trail
      let refs := q.fromSlot imports home.root home.offset home.name home.path saved
      let target := want.getD home.child
      let typed ← restoredType imports saved home.child target
      if shape : (layout_of D home.child).isSome = true then
        return ⟨home.name,home.path,target,fun x pending => {q.put x refs with pending},by
          intro n edge x pending raw xs tail keep free dest _ use rest
          exact .restoreUsing true (.home home.mem h.1 home.loc)
            (.component entry h.2 home.part precise.down) typed.down
            keep free dest (valid shape) (.ordinary use) rest⟩
      else none
    else none
  | _ => none

/-- Additional facts from an immutable referent apply only to a load
    of the entire declared type at the original base pointer. -/
def readOnlyCell {α : Type} (frame : Frame D) (imports : RegisterTypes)
    (q : State) (p : Place)
    (use : ∀ root name path a d t, q.links root [] = some (.captured a d) →
      imports.nested a d = some (false,t) → Location frame q false p root 0 name path t → Option α) :
    Option α := do
  let part ← Footprints.select frame p
  inputLocation q part fun root offset loc => do
    match link : q.links root [] with
    | some (.captured a d) =>
      if h : offset = 0 ∧ imports.nested a d = some (false,part.ty) then
        use root part.root part.path a d part.ty link h.2 (h.1 ▸ loc)
      else none
    | _ => none

def publishedAddress (frame : Frame D) (q : State) (i : Local) :
    Option (Σ id path start, PLift (PublishedAddress frame q i id path start)) := do
  match h : q.links i [] with
  | some (.interior id start _) => return ⟨id,[],start,⟨.interior h⟩⟩
  | _ =>
    let ⟨id,path,source⟩ ← publication q i
    match ty : local_type frame i with
    | some _ => return ⟨id,path,0,⟨.component source.down ty⟩⟩
    | none => none

def regionKey (imports : RegisterTypes) (cell : RegionCell) : Option Local :=
  (imports.regions.find? fun (_,r) => decide (r = cell.view)).map Prod.fst

/-- Inspect the actual load, including any displacement accumulated
    on the way to this register. A matching key may expose only the
    region protected by this producer. -/
def publishedHeader (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (p : Place) : Option (Reader frame imports hs q p) := do
  guard (!imports.regions.isEmpty)
  let part ← Footprints.select frame p
  inputLocation q part fun root off loc => do
    let ⟨id,path,start,origin⟩ ← publishedAddress frame q root
    match rule : imports.returns ⟨id,[]⟩ with
    | .indirect cell =>
      let key ← regionKey imports cell
      if h : path = cell.path ∧ start + off = cell.offset ∧ part.ty = cell.ty ∧
          (imports.regions.all fun (a,r) => decide (a = key → r = cell.view)) = true then
        return ⟨part.root,part.path,cell.ty,
          fun x pending => {q.put x (headerLinks D (cell.header key)) with pending},
          .capture (.indirect (h.1 ▸ origin.down) rule h.2.1 (h.2.2.1 ▸ loc) (by
            intro r mem
            exact of_decide_eq_true (List.all_eq_true.mp h.2.2.2 (key,r) mem) rfl))⟩
      else none
    | _ => none

def regionHeader (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (p : Place) : Option (Reader frame imports hs q p) := do
  guard (!imports.headers.isEmpty)
  readOnlyCell frame imports q p fun root name path a d t link rule loc => do
    match has : imports.headers.lookup (a,d) with
    | some h =>
      if mem : a ∈ imports.roots then
        let src := q.protectedName imports root name a d path
        return ⟨src.1,src.2,t,fun x pending => {q.put x (headerLinks D h) with pending},
          .capture (.header link mem rule has loc)⟩
      else none
    | none => none

def pointerSlot (frame : Frame D) (imports : RegisterTypes) (q : State) (i : Local) (offset : Nat) :
    Option (Σ _ : Nat, Σ t cap off full, PLift (PointerSlot frame imports q i t cap off full)) := do
  if let some ⟨id,_,fields,obj⟩ := slotObject frame imports q i then
    let (t,cap) ← fields.lookup offset
    if h : (fields.any fun f => decide (f = (offset,t,cap))) = true then
      return ⟨fieldKey id offset,t,cap,offset,true,⟨.field obj.down (by simpa [List.any_eq_true] using h)⟩⟩
    else none
  match link : q.links i [] with
  | some (.element j view k stride none) =>
    let ⟨r,source⟩ ← regionSource imports q j
    let some (key,t) := r.referent | none
    if h : view = r ∧ r.elementAccess = some false ∧ r.referent = some (key,t) ∧ r.tags = [] ∧
        k = unsigned_word D.target ∧ stride = (layout_for D r.element).size then
      return ⟨key,t,false,0,false,⟨by
        obtain ⟨rfl,each,target,noTags,rfl,rfl⟩ := h
        exact .element source.down each target noTags link⟩⟩
    else none
  | _ =>
    let ⟨id,path,pub⟩ ← publication q i
    match rule : imports.returns ⟨id,[]⟩ with
    | .pointer t cap _ trail =>
      if ok : path = trail ∧ (local_type frame i).isSome = true then
        return ⟨id,t,cap,0,false,⟨.direct (ok.1 ▸ pub.down) (Option.isSome_iff_exists.mp ok.2).choose_spec rule⟩⟩
      else none
    | _ => none

/-- Resolve loads and erased moves by the same exact projections. A tag observed on a sibling cannot justify this path. -/
def moveProjection (D : Declarations) (c : Concrete) (src : Storage.Origin) : Nat →
    (trail : Trail) → Option (Σ dest : Nat × Concrete, PLift (ExactPartFrom D c src dest.1 dest.2 trail))
  | _,[] => some ⟨(0,c),⟨ExactPart.refl.under⟩⟩
  | 0,_ => none
  | n+1,u :: tail => do
    let pre := (u :: tail).dropLast
    let (k,j) := (u :: tail).getLast (by simp)
    let ⟨(off,base),outer⟩ ← moveProjection D c src n pre
    if eq : u :: tail = pre ++ [(k,j)] then
      if active : (pre,k) ∈ src.observations then
        let part ← Products.payloadAt D base k j
        return ⟨(off + part.offset,part.child),⟨by rw [eq]; exact outer.down.payload active part.exactPart⟩⟩
      if single : k = 0 then
        let part ← Products.lookup D base j
        let fits ← part.readable
        return ⟨(off + part.offset,part.child),⟨by rw [eq,single]; exact outer.down.trans fits.down.2⟩⟩
      else none
    else none

/-- Look for the loaded component along a contracted path. Check
    both its exact byte offset and its type. Transparent wrappers
    can have the same offset as their payload. -/
def splitField (D : Declarations) (parent c : Concrete) (off : Nat) (full : Trail) :
    Option (Σ trail path, PLift (ExactPartFrom D parent .value off c trail ∧ full = trail ++ path)) :=
  (List.range (full.length + 1)).findSome? fun n => do
    let trail := full.take n
    let ⟨(start,t),part⟩ ← moveProjection D parent .value (trail.length + 1) trail
    if fit : start = off ∧ t = c then
      return ⟨trail,full.drop n,⟨by
        obtain ⟨rfl,rfl⟩ := fit
        exact ⟨part.down,(List.take_append_drop n full).symm⟩⟩⟩
    else none

def headerField (D : Declarations) (args : RegisterTypes) (h : HeaderView) (t c : Concrete) (off : Nat) :
    Option (Σ trail path ref, PLift (ExactPartFrom D t .value off c trail ∧ HeaderField D args h c trail path ref)) := do
  if let some ⟨trail,path,part⟩ := splitField D t c off h.length then
    return ⟨trail,path,_,⟨part.down.1,.length part.down.2⟩⟩
  args.regions.attach.findSome? fun ⟨(key,r),member⟩ => do
    let some cap := r.elementAccess | none
    if hbase : key = h.publication ∧ r.length = h.length ∧ 0 < h.bound.minimum ∧
        r.elementAccess = some cap ∧ r.referent = none ∧ r.tags = [] ∧ h.publication ∉ args.roots ∧
        args.nested h.publication 0 = some (cap,r.element) then
      let ⟨trail,path,part⟩ ← splitField D t c off r.data
      let ⟨_,child⟩ ← moveProjection D c .value (path.length + 1) path
      return ⟨trail,path,.captured h.publication 0,⟨part.down.1,by
        obtain ⟨rfl,len,pos,each,plain,tags,fresh,lookup⟩ := hbase
        exact .data member len part.down.2 pos each plain tags fresh lookup child.down⟩⟩
    else none

def headerRead (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (p : Place) : Option (Reader frame imports hs q p) := do
  guard (!imports.headers.isEmpty)
  let part ← Footprints.select frame p
  inputLocation q part fun root offset loc => do
    match link : q.links root [] with
    | some (.captured a d _) =>
      match rule : imports.nested a d, found : imports.headers.lookup (a,d) with
      | some (false,t),some h =>
        if mem : a ∈ imports.roots then
          let ⟨_,path,ref,field⟩ ← headerField D imports h t part.ty offset
          let src := q.protectedName imports root part.root a d part.path
          return ⟨src.1,src.2,part.ty,fun x pending => {q.put x (fieldLink path ref) with pending},
            .capture (.projection link mem rule found loc field.down.1 field.down.2)⟩
        else none
      | _,_ => none
    | _ => none

/-- Recover a declared observation only when the exact component is
    active and the load selects its actual address and type. -/
def fieldRead (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (p : Place) : Option (Reader frame imports hs q p) := do
  let part ← Footprints.select frame p
  inputLocation q part fun root offset loc => do
    let check := fun (cell : CellView) (name : Local) (path : Borrow.Places.Path)
        (fromView : ∀ off, offset = cell.offset + off →
          ProtectedView frame imports q p name path part.ty cell off) =>
      cell.fields.attach.findSome? fun ⟨(trail,fact),mem⟩ => do
        guard (!trail.isEmpty && trail.isSuffixOf (VariantCells.trail (q.projectionFrom part.root p)))
        let ⟨(off,t),proof⟩ ← moveProjection D cell.ty (.tags cell.tags) trail.length trail
        if ok : offset = cell.offset + off ∧ t = part.ty then
          let links : Aliases := fun p => if p.isEmpty then some (observedLink fact) else none
          return (⟨name,path,part.ty,fun x pending => {q.put x links with pending},
            .capture (.observed (fromView off ok.1) (by rw [← ok.2]; exact proof.down) mem)⟩ :
              Reader frame imports hs q p)
        else none
    match link : q.links root [] with
    | some (.captured a key) =>
      if rule : imports.nested a key = none then
        (imports.views key).attach.findSome? fun ⟨cell,mem⟩ =>
          check cell part.root part.path fun _ eq => .field link rule mem (eq ▸ loc)
      else none
    | some (.protectedResult cell _ _) =>
      let src := q.publishedName imports root part.root part.path
      check cell src.1 src.2 fun _ eq => .protectedResult link (eq ▸ loc)
    | _ => do
      let ⟨id,trail,pub⟩ ← publication q root
      match rule : imports.returns ⟨id,[]⟩, ty : local_type frame root with
      | .refined cell _ path, some _ =>
        if same : trail = path then
          let src := q.publishedName imports root part.root part.path
          check cell src.1 src.2 fun _ eq =>
            .publication (same ▸ pub.down) ty rule (eq ▸ loc)
        else none
      | _,_ => none

/-- Check a frame for each fact independently. No fact may be
    omitted, even if it describes a different path at the same offset. -/
def separateFields (D : Declarations) (cell : CellView) (off : Nat) (c : Concrete) :
    (fields : List (Trail × ValueFact)) → Option (PLift (∀ f ∈ fields, ∃ start t,
      ExactPartFrom D cell.ty (.tags cell.tags) start t f.1 ∧
      (start + (layout_for D t).size ≤ off ∨ off + (layout_for D c).size ≤ start)))
  | [] => some ⟨by simp⟩
  | (trail,_) :: fs => do
    let ⟨(start,t),proof⟩ ← moveProjection D cell.ty (.tags cell.tags) trail.length trail
    if apart : start + (layout_for D t).size ≤ off ∨ off + (layout_for D c).size ≤ start then
      let more ← separateFields D cell off c fs
      return ⟨by
        intro f mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact ⟨start,t,proof.down,apart⟩
        · exact more.down f rest⟩
    else none

/-- The graph supplies candidate projection paths. Resolve every step
    against the active tags and match the actual load displacement. -/
def graphRead (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (p : Place) : Option (Reader frame imports hs q p) := do
  guard (!imports.readGraph.isEmpty)
  let part ← Footprints.select frame p
  inputLocation q part fun root off loc => do
    let ⟨cell,view⟩ ← graphView frame imports q root
    let path := VariantCells.trail (payloadPlace q part.root p)
    cell.edges.attach.findSome? fun ⟨(trail,child),mem⟩ => do
      guard (trail == path)
      let ⟨(offset,t),bytes⟩ ← moveProjection D cell.ty (.tags cell.tags) trail.length trail
      if ok : offset = off ∧ t = part.ty ∧
          (part.ty = .scalar .non_null ∨ part.ty = .scalar .raw_pointer) then
        let src := q.graphOwner imports frame.locals.length part.root part.path
        let links : Aliases := fun p => if p.isEmpty then some (.graph child none src) else none
        let name := q.graphName imports part.root part.path
        return ⟨name.1,name.2,part.ty,fun x pending => {q.put x links with pending},
          .capture (.graph view.down loc ok.2.2 (by rw [← ok.1,← ok.2.1]; exact bytes.down) mem)⟩
      else none

/-- A protected pointer load uses a holder key outside the frame.
    The lookup checks the exact type before preserving a captured link. -/
def referenceLoad (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (p : Place) : Option (Reader frame imports hs q p) := do
  let (i,_) ← pointerPath p
  guard ((q.links i []).any fun link => link matches .returned .. | .projected .. | .stored .. | .element .. | .address ..)
  let part ← Footprints.select frame p
  let a := frame.locals.length
  inputLocation q part fun root off loc => do
    let ⟨key,t,cap,d,_,slot⟩ ← pointerSlot frame imports q root off
    if h : a ∉ imports.roots ∧ imports.nested a key = some (cap,t) ∧
        off = d ∧ part.ty = Concrete.scalar .non_null then
      let src := q.publishedName imports root part.root part.path
      let owner := capturedHome imports a key root part.root part.path (q.links root [])
      return ⟨src.1,src.2,.scalar .non_null,
        fun x pending => {q.put x (captureLink a key owner) with pending},
        .capture (.reference slot.down (.inl h.1) h.2.1 (h.2.2.1 ▸ h.2.2.2 ▸ loc))⟩
    else none

/-- Recover a stable component from an exclusive field. The location
    proof checks the absolute byte offset of the resulting load. -/
def fromPayload (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (p : Place) : Option (Reader frame imports hs q p) := do
  guard (!imports.variants.isEmpty)
  let part ← Footprints.select frame p
  inputLocation q part fun root offset loc => do
    let some (.captured a _) := q.links root [] | none
    imports.variants.attach.findSome? fun ⟨g,mem⟩ => g.payloads.attach.findSome? fun ⟨x,hx⟩ => do
      match entry : q.memory.entry x.key with
      | .saved fields _ =>
        if h : q.links root [] = some (.captured a g.holder) ∧
            imports.nested a g.holder = none ∧ imports.cap g.holder = true ∧ q.filled x.key = true ∧
            (∀ item ∈ fields, item.2.fixed hs = true) then
          let start : SavedPart D x.ty (.tags (q.payloadView x).tags) [] := ⟨_,_,PartOf.refl.forget,ExactPart.refl.under⟩
          let path := VariantCells.trail (payloadPlace q part.root p)
          (List.range (path.length + 1)).findSome? fun n => do
            let trail := path.drop n
            guard (fields.any fun f => trail.isPrefixOf f.1)
            let piece ← start.descend trail
            if ok : offset = x.offset + piece.offset ∧ part.ty = piece.child then
              return ⟨part.root,part.path,piece.child,fun x pending =>
                {q.put x (fields.atPart trail) with pending},by
                  obtain ⟨link,rule,cap,active,fixed⟩ := h
                  exact .restore (off := piece.offset) false (.guarded link rule mem hx cap active
                    (by rw [← ok.1,← ok.2]; exact loc)) (.component (trail := trail) entry fixed piece.part piece.precise)⟩
            else none
        else none
      | _ => none

/-- Only the sole occurrence of an entry can identify an allocation.
    Search for it once and check the complete split. -/
def deposit (q : State) (id : Nat) : Option (UniqueDeposit q id) := do
  match hs : q.deposits with
  | none => none
  | some entries =>
    let k := entries.findIdx (·.1 == id)
    let before := entries.take k
    match pos : entries.drop k with
    | [] => none
    | (key,old) :: after =>
      if ok : key = id ∧ ((before ++ after).all fun e => e.1 != id) = true then
        some ⟨before,after,old,by
          rw [hs,← ok.1,← pos,List.take_append_drop],by
          intro e mem
          simpa using List.all_eq_true.mp ok.2 e mem⟩
      else none

/-- Search nested products for a typed component at the exact
    displacement of the pointer. The field-by-field layout proof also
    identifies the trail at which scalar observations may be reused. -/
def atOffset (D : Declarations) (child : Concrete) :
    Nat → (parent : Concrete) → (d : Nat) →
    Option (Σ path, PLift (ExactPart D parent d child path))
  | 0,_,_ => none
  | fuel+1,parent,d => do
    if h : parent = child ∧ d = 0 then
      return ⟨[],by rw [h.1,h.2]; exact ⟨ExactPart.refl⟩⟩
    let [fields] ← variants_of D parent | none
    (List.range fields.length).findSome? fun j => do
      let f ← Products.lookup D parent j
      guard (f.offset ≤ d && (d == f.offset || d < f.offset + (layout_for D f.child).size))
      let ok ← f.readable
      let ⟨path,part⟩ ← atOffset D child fuel f.child (d - f.offset)
      if fits : f.offset ≤ d then
        return ⟨(0,j) :: path,⟨by
          have exactPath := ok.down.2.trans part.down
          rw [Nat.add_sub_of_le fits] at exactPath
          exact exactPath⟩⟩
      else none

def readAllocation (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (p : Place) : Option (Reader frame imports hs q p) := do
  guard (q.deposits.any fun entries => entries.any (·.2.isSome))
  let part ← Products.select frame p
  let ⟨id,path,start,origin⟩ ← publishedAddress frame q part.root
  let slot ← deposit q id
  match held : slot.prior, rule : imports.returns ⟨id,[]⟩ with
  | some fields,.storage c _ result .. =>
    if same : path = result then
      let ⟨trail,exactPath⟩ ← atOffset D part.parent (D.limits.max_type_depth+1) c start
      return ⟨part.root,.behind :: part.path,part.child,
        fun x pending => {q.put x (fromDeposit fields (trail ++ part.trail)) with pending},
        .readAllocation slot held (same ▸ origin.down) rule part.project (exactPath.down.trans part.exactPart)⟩
    else none
  | _,_ => none

def reader (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (p : Place) (want : Option Concrete := none) : Option (Reader frame imports hs q p) := do
  if let some slot := restored frame imports hs q p then return slot
  if let some slot := fromMemory frame imports hs q p want then return slot
  if let some slot := regionHeader frame imports hs q p then return slot
  if let some slot := headerRead frame imports hs q p then return slot
  if let some slot := publishedHeader frame imports hs q p then return slot
  if let some slot := readAllocation frame imports hs q p then return slot
  if let some slot := graphRead frame imports hs q p then return slot
  if let some slot := fieldRead frame imports hs q p then return slot
  if let some slot := referenceLoad frame imports hs q p then return slot
  if let some slot := cell frame imports hs q p then
    return ⟨slot.name,slot.path,slot.ty,fun x pending => {q.put x with pending},.load slot.source⟩
  if let some v := exactView frame imports q p then
    return ⟨v.name,v.path,v.cell.ty,fun x pending =>
      ({q.put x with pending} : State).learn x v.cell.fact v.cell.options,
      .readView v.source⟩
  if let some slot := fromPayload frame imports hs q p then return slot
  if let some slot := changingPart frame imports hs q p then
    return ⟨slot.name,slot.path,slot.ty,fun x pending => {q.put x with pending},.load slot.source⟩
  if let some ⟨_,slot⟩ := projectedView frame imports hs q p then
    return ⟨slot.name,slot.path,slot.ty,fun x pending => {q.put x with pending},.load slot.source⟩
  let part ← Footprints.select frame p
  inputLocation q part fun root offset loc => do
    let ⟨r,origin⟩ ← holderBase imports q root
    match nested : imports.captureAt r offset with
    | some (j,key) =>
      if h : part.ty = .scalar .non_null ∨ part.ty = .scalar .raw_pointer then
        return ⟨part.root,part.path,part.ty,
          fun x pending => {q.put x (captureLink j key) with pending},
          .capture (.pointer origin.down.1 origin.down.2 loc nested h)⟩
      else none
    | none => none

structure Writer (frame : Frame D) (imports : RegisterTypes) (hs : Homes)
    (q : State) (p : Place) (src : Operand) where
  name : Local
  path : Borrow.Places.Path
  ty : Concrete
  next : State
  checked : ∀ {n edge reads xs tail}, HasLayout D ty → Storable D ty →
    Operands frame q.live q.hidden (q.storeAccess name path).1 [ty] [src] reads →
    Segment frame imports n edge hs next xs tail →
    Segment frame imports n edge hs q (reads ++ (q.storeAccess name path).2 :: xs)
      (.store p src ⨾ tail)

/-- A separate store can receive exactly the same value as a fused
    destination. Keep its stable links after checking the actual copy
    operand, the full slot and the encoding. -/
def wholeWriter {frame : Frame D} (imports : RegisterTypes) {hs : Homes} {q : State}
    {p : Place} {a c name path} (operand : Operand)
    (member : (a,a,c) ∈ hs) (loc : Location frame q true p a 0 name path c) :
    Writer frame imports hs q p operand := Id.run do
  if let .copy y := operand then
    let fields := savedLinks D hs q y c (publishedFields imports q y)
    if !fields.isEmpty then
      if ok : operand = .copy y ∧ q.records y fields hs ∧
          checkSpill D (D.limits.max_type_depth + 1) c = true then
        return ⟨name,path,c,q.flush.saveAs a (.saved fields),by
          obtain ⟨rfl,records,spill⟩ := ok
          intro n edge reads xs tail layout _
          exact .saveHome member loc layout (checkSpill_sound spill) records⟩
  return ⟨name,path,c,q.flush.store a,.writeHome member loc⟩

def homeWriter (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (p : Place) (operand : Operand := .constant .unit 0) : Option (Writer frame imports hs q p operand) := do
  let part ← Footprints.select frame p
  let a := part.root
  if whole : (hs.any fun h => decide (h = (a,a,part.ty))) = true ∧ part.offset = 0 then
    match path : part.path with
    | .behind :: rest =>
      return wholeWriter imports (name := q.owner a) (path := rest) (a := a) (c := part.ty)
        operand (by simpa [List.any_eq_true] using whole.1)
        (.direct (path ▸ whole.2 ▸ part.projection))
    | _ => none
  else
    match link : q.alias a with
    | some ref =>
      if whole : (hs.any fun h => decide (h = (ref.root,ref.root,part.ty))) = true ∧
          ref.offset + part.offset = 0 then
        return wholeWriter imports (name := a) (path := part.path) (a := ref.root) (c := part.ty)
          operand (by simpa [List.any_eq_true] using whole.1)
          (whole.2 ▸ Location.derived (stack := true) link part.projection)
      else none
    | none => none

def disjointFields (D : Declarations) (parent : Concrete) (off : Nat) (c : Concrete)
    : (fields : SavedLinks)
      → Σ kept : SavedLinks,
          PLift
            (∀ f ∈ kept,
              f ∈ fields
              ∧ ∃ start t,
                  ExactPartFrom D parent .value start t f.1
                  ∧ (start + (layout_for D t).size ≤ off
                      ∨ off + (layout_for D c).size ≤ start))
  | [] => ⟨[],⟨by simp⟩⟩
  | f :: fs => Id.run do
    let ⟨kept,proof⟩ := disjointFields D parent off c fs
    let rest := fun g mem => And.intro (List.mem_cons_of_mem f (proof.down g mem).1) (proof.down g mem).2
    if let some ⟨(start,t),exactPart⟩ := moveProjection D parent .value f.1.length f.1 then
      if apart : start + (layout_for D t).size ≤ off ∨ off + (layout_for D c).size ≤ start then
        return ⟨f :: kept,⟨by
          intro g mem
          rcases List.mem_cons.mp mem with rfl | hit
          · exact ⟨.head _,start,t,exactPart.down,apart⟩
          · exact rest g hit⟩⟩
    return ⟨kept,⟨rest⟩⟩

/-- Reassemble an initialized stack allocation after a write to a
    declared field. Derived addresses must still name the same allocation
    and child offset. -/
def partWriter (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (p : Place) (operand : Operand := .constant .unit 0) : Option (Writer frame imports hs q p operand) := do
  if let some home := homeAccess frame hs q p then
    if filled : q.filled home.root then
      if let some writable := home.write () then
        if let .copy y := operand then
          if let some ⟨trail,_⟩ := home.exactPart then
            if let some ⟨(start,t),part⟩ :=
                moveProjection D home.parent .value trail.length trail then
              let fields := savedLinks D hs q y home.child
              let ⟨kept,checked⟩ :=
                disjointFields D home.parent home.offset home.child
                  (q.memory.entry home.root).fields
              if ok : operand = .copy y
                      ∧ start = home.offset
                      ∧ t = home.child
                      ∧ q.records y fields hs
                      ∧ checkSpill D (D.limits.max_type_depth + 1) home.child = true then
                if !(fields.isEmpty && kept.isEmpty) then
                  let stored :=
                    SlotOrigin.saved
                      ((fields.map fun (path,v) => (trail ++ path,v)) ++ kept)
                  return ⟨
                    home.name,
                    q.stackPath imports home.name home.path,
                    home.child,
                    q.flush.patchHome home.root stored,
                    by
                      obtain ⟨rfl,off,ty,records,spill⟩ := ok
                      intro n edge reads xs tail layout _
                      exact .writeFields home.mem filled (.view home.loc)
                        writable.down.stack layout
                        (.save (checkSpill_sound spill)
                          (by rw [← off,← ty]; exact part.down) records checked.down)
                  ⟩
        return ⟨home.name,q.stackPath imports home.name home.path,home.child,q.flush.forgetHome home.root,
          .writePart home.mem filled (.view home.loc) writable.down.stack⟩
  let slot ← stackView frame hs q p
  return ⟨slot.name,q.stackPath imports slot.name slot.path,slot.child,q.flush.forgetHome slot.root,
    .writePart slot.mem slot.filled (.view slot.loc) slot.bytes⟩

/-- Writing inside a guarded field consumes the old snapshot. Keep
    the constructor proof and forget all previous component origins. -/
def payloadWriter (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (p : Place) (operand : Operand := .constant .unit 0) : Option (Writer frame imports hs q p operand) := do
  guard (!imports.variants.isEmpty)
  let part ← Footprints.select frame p
  inputLocation q part fun root offset loc => do
    let some (.captured a _) := q.links root [] | none
    imports.variants.attach.findSome? fun ⟨g,mem⟩ => g.payloads.attach.findSome? fun ⟨x,hx⟩ => do
      let off := offset - x.offset
      if h : q.links root [] = some (.captured a g.holder) ∧
          imports.nested a g.holder = none ∧ imports.cap g.holder = true ∧
          q.filled x.key = true ∧ offset = x.offset + off then
        let update ← VariantCells.writePart D x (payloadPlace q part.root p) off part.ty
        return ⟨part.root,part.path,part.ty,q.setPayload x.key x.tag [],by
          obtain ⟨link,rule,cap,active,shift⟩ := h
          intro n edge reads xs tail layout can
          exact .writeVariant link rule mem hx cap (.component active update.down can)
            (shift ▸ loc) layout⟩
      else none

def viewWriter (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (p : Place) (operand : Operand := .constant .unit 0) : Option (Writer frame imports hs q p operand) := do
  let part ← Footprints.select frame p
  inputLocation q part fun root offset loc => do
    let restore := fun (cell : CellView)
        (source : UpdateBase frame imports q root cell.offset cell.ty
          (.refined fun _ => cell.accept D) (cell.accept D)) =>
        (show Option (Writer frame imports hs q p operand) from do
      let d := offset - cell.offset
      if eq : offset = cell.offset + d then
        let site := q.projectionFrom part.root p
        let update ← VariantCells.writeView D site d part.ty {cell with fields := []}
        let apart ← separateFields D cell d part.ty cell.fields
        let src := q.publishedName imports root part.root part.path
        return ⟨src.1,src.2,part.ty,q.flush,by
          intro n edge reads xs tail
          exact .writePublished source (eq ▸ loc) (update.down.frameFields (cell := cell) apart.down)⟩
      else none)
    match link : q.links root [] with
    | some (.protectedResult cell true _) => restore cell (.selected link)
    | some (.captured a key) =>
      if h : imports.nested a key = none ∧ imports.cap key = true then
        (imports.views key).attach.findSome? fun ⟨cell,mem⟩ =>
          restore cell (.holder link h.1 mem h.2)
      else none
    | _ => none

theorem uninitLayout {c : Concrete} (small : (layout_within D D.limits.max_type_depth c).isSome) :
    HasLayout D (.maybe_uninit_of c) ∧
    layout_for D (.maybe_uninit_of c) = maybe_uninit_layout c (layout_for D c) := by
  obtain ⟨inner,found⟩ := Option.isSome_iff_exists.mp small
  have wrapped : layout_of D (.maybe_uninit_of c) = some (maybe_uninit_layout c inner) := by
    simp [layout_of,layout_within,found,Language.bind]
  have full : layout_of D c = some inner := Layouts.deeper _ _ _ found
  simp [HasLayout,layout_for,wrapped,full]

def knownField (args : RegisterTypes) (q : State) (i : Local) (path : Trail) :
    Option (Σ v, PLift (FieldValue args q i path v)) := do
  match hit : q.links i path with
  | some (.literal v) => return ⟨v,⟨.literal hit⟩⟩
  | _ =>
    let ⟨id,trail,pub⟩ ← publication q i path
    match rule : args.returns ⟨id,[]⟩ with
    | .observed (.exactValue v) p =>
      if same : p = trail then return ⟨v,⟨.observed pub.down (by rw [rule,same])⟩⟩
      else none
    | _ => none

def knownFields (args : RegisterTypes) (q : State) (i : Local) :
    List Trail → Σ fields : RecordedValues, PLift (∀ e ∈ fields, FieldValue args q i e.1 e.2)
  | [] => ⟨[],⟨by simp⟩⟩
  | path :: paths =>
    let tail := knownFields args q i paths
    match knownField args q i path with
    | none => tail
    | some ⟨v,h⟩ => ⟨(path,v) :: tail.1,⟨by
      rw [List.forall_mem_cons]
      exact ⟨h.down,tail.2.down⟩⟩⟩

/-- The return contract may observe a field inside a value copied
    into a new wrapper. Recheck each proposed trail at the store. -/
def storedFields (D : Declarations) (args : RegisterTypes) (q : State) (x : Local) (c : Concrete) :=
  let paths := [] :: constructedFields D q x (D.limits.max_type_depth+1) c []
  let extra := paths.filterMap fun p => do
    let ⟨id,pre,_⟩ ← publication q x p
    let .observed (.exactValue _) t := args.returns ⟨id,[]⟩ | none
    guard (pre.isPrefixOf t)
    return p ++ t.drop pre.length
  knownFields args q x (paths ++ extra).eraseDups

def writableAllocation (frame : Frame D) (q : State) (i : Local)
    : Option (Σ id trail, PLift (AllocationAddress frame q i id trail)) := do
  if let some ⟨id,trail,source⟩ := publication q i then
    return ⟨id,trail,⟨.direct source.down⟩⟩
  match link : q.links i [] with
  | some (.address ref) =>
      if zero : ref.offset = 0 then
        match ty : local_type frame ref.root with
        | some _ =>
            let ⟨id,trail,source⟩ ← publication q ref.root
            return ⟨id,trail,⟨.alias link zero ty source.down⟩⟩
        | none => none
      else
        none
  | _ => none

def allocationWriter (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    {p i t owner path c ptr} (src : Operand) (shape : p = Place.deref (.copy i) t)
    (target : StorageTarget frame imports q i owner path c)
    (ty : local_type frame i = some ptr) (resolve : concrete (context_for frame) t = some c) :
    Writer frame imports hs q p src := Id.run do
  if q.deposits.isSome then
    match same : src with
    | .copy x =>
          if let some ⟨id,result,pub⟩ := writableAllocation frame q i then
        if let some slot := deposit q id then
          match rule : imports.returns ⟨id,[]⟩ with
          | .storage parent _ trail .. =>
            if ok : parent = c ∧ trail = result ∧ checkSpill D (D.limits.max_type_depth+1) c = true then
              let fields := storedFields D imports q x c
              return ⟨owner,path,c,slot.replace fields.1,by
                rw [shape,same]
                exact .storeAllocation slot fields.1 target pub.down (by rw [rule,ok.1,ok.2.1])
                  fields.2.down (checkSpill_sound ok.2.2) ty resolve⟩
          | _ => pure ()
    | _ => pure ()
  return ⟨owner,path,c,q.flush.discard,by
    rw [shape]
    exact .writeStorage target ty resolve⟩

def writer (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (p : Place) (operand : Operand := .constant .unit 0) : Option (Writer frame imports hs q p operand) := do
  if let some slot := homeWriter frame imports hs q p operand then return slot
  if let some slot := partWriter frame imports hs q p operand then return slot
  if let some slot := payloadWriter frame imports hs q p operand then return slot
  if let some slot := viewWriter frame imports hs q p operand then return slot
  if let some slot := inputSlot frame imports q p then
    if access : imports.cap slot.root then
      return ⟨slot.name,slot.path,slot.ty,q.flush,.write slot.live slot.original access slot.address slot.member⟩
  if let some part := Products.select frame p then
    match link : q.links part.root [] with
    | some (.captured a d _) =>
      if h : imports.nested a d = some (true,part.parent) then
        let update ← part.write ()
        let dst := q.protectedName imports part.root part.root a d (.behind :: part.path)
        return ⟨dst.1,dst.2,part.child,q.flush,
          .writeInner link h (.direct part.project) update.down⟩
    | some (.address ref) =>
      match captured : q.links ref.root [] with
      | some (.captured a d _) =>
        match h : imports.nested a d with
        | some (true,parent) =>
          let home ← aliasPart frame parent ref part
          let update ← home.write ()
          let dst := q.protectedName imports ref.root part.root a d (.behind :: part.path)
          return ⟨dst.1,dst.2,part.child,q.flush,by
            have alias : q.alias part.root = some ref := by simp [State.alias,link]
            intro n edge reads xs tail
            exact .writeInner captured h (.derived alias part.project) update.down⟩
        | _ => pure ()
      | _ => pure ()
      if let some ⟨parent,true,access⟩ := sharedResult frame imports q ref.root then
        let home ← aliasPart frame parent ref part
        let update ← home.write ()
        let src := q.publishedName imports ref.root part.root (.behind :: part.path)
        return ⟨src.1,src.2,part.child,q.flush,by
          have alias : q.alias part.root = some ref := by simp [State.alias,link]
          intro n edge reads xs tail
          exact .writePublished (.plain access.down) (by rw [Nat.zero_add]; exact .derived alias part.project) update.down⟩
    | _ => pure ()
    if let some ⟨parent,true,access⟩ := sharedResult frame imports q part.root then
      if same : parent = part.parent then
        let update ← part.write ()
        let src := q.publishedName imports part.root part.root (.behind :: part.path)
        return ⟨src.1,src.2,part.child,q.flush,
          .writePublished (.plain (same ▸ access.down)) (by rw [Nat.zero_add]; exact .direct part.project) update.down⟩
  match shape : p with
  | .deref (.copy i) t =>
    match link : q.links i [] with
    | some (.returned id owner trail) =>
      match rule : imports.returns ⟨id,[]⟩, ty : local_type frame i with
      | .storage c path fromResult _ _,some _ =>
        if h : q.links owner [] = some (.returned id owner trail) ∧
            fromResult = trail ∧ concrete (context_for frame) t = some c then
          return allocationWriter frame imports hs q operand shape
            (.published (.original link h.1) (h.2.1 ▸ rule)) ty h.2.2
        else none
      | _,_ => none
    | some (.stored id trail a (owner,pre)) =>
      match rule : imports.returns ⟨id,[]⟩, ty : local_type frame i with
      | .storage c path fromResult nz bounded,some _ =>
        if h : q.filled a = true ∧ q.owner a = owner ∧ pre <+: path ∧
            fromResult = trail ∧ concrete (context_for frame) t = some c then
          return allocationWriter frame imports hs q operand shape
            (.published (.saved link h.1 h.2.1 h.2.2.1) (h.2.2.2.1 ▸ rule)) ty h.2.2.2.2
        let suffix := path.drop (Borrow.Places.field 1).length
        if h : q.guardedOwner imports owner pre (.projected id trail) = some a ∧
            q.live owner = true ∧ q.hidden owner = false ∧ path = Borrow.Places.field 1 ++ suffix ∧
            fromResult = trail ∧ concrete (context_for frame) t = some c then
          return allocationWriter frame imports hs q operand shape
            (.installed (suffix := suffix) (nz := nz) (bounded := bounded) link h.1 h.2.1 h.2.2.1
              (by rw [rule,h.2.2.2.1,h.2.2.2.2.1])) ty h.2.2.2.2.2
        else none
      | _,_ => none
    | some (.address ref) =>
        match source : q.links ref.root [], fromTy : local_type frame ref.root,
              ty : local_type frame i with
        | some (.stored id trail a (owner,pre)),some _,some _ =>
            match rule : imports.returns ⟨id,[]⟩ with
            | .storage c path fromResult _ _ =>
                if h : ref.offset = 0
                        ∧ q.filled a = true
                        ∧ q.owner a = owner
                        ∧ pre <+: path
                        ∧ fromResult = trail
                        ∧ concrete (context_for frame) t = some c then
                  return by
                    obtain ⟨zero,filled,own,inside,atResult,resolve⟩ := h
                    exact allocationWriter frame imports hs q operand shape
                      (.alias link zero fromTy (.saved source filled own inside) (atResult ▸ rule)) ty resolve
                else
                  none
            | _ => none
        | _,_,_ => none
    | some (.captured a d (some (key,owner,pre))) =>
      match rule : imports.nested a d,ty : local_type frame i with
      | some (true,.maybe_uninit_of c),some _ =>
        if h : key = a ∧ q.guardedOwner imports owner pre (.captured a d) = some a ∧
            q.live owner = true ∧ q.hidden owner = false ∧ concrete (context_for frame) t = some c ∧
            (layout_within D D.limits.max_type_depth c).isSome = true then
          return ⟨owner,pre ++ (Borrow.Places.field 1 ++ Borrow.Places.field 0),c,q.flush.discard,by
            obtain ⟨rfl,active,live,visible,resolve,small⟩ := h
            obtain ⟨wrapper,bytes⟩ := uninitLayout small
            rw [shape]
            exact .writeStorage (.uninit link active live visible rule wrapper bytes) ty resolve⟩
        else none
      | _,_ => none
    | _ => none
  | _ => none

/-- Distinct elements of size zero share their address. Use the
    first projected access to propose the index. The entire access
    list, byte displacement and bounds are checked below. -/
def elementStart (pre : Borrow.Places.Path) (raw : Trace) (off size : Nat) : Nat :=
  if size != 0 then off / size else
  match raw with
  | [] => 0
  | (_,u) :: _ => ((u.path.drop (pre.length + 2)).takeWhile (· == .right)).length

def window (frame : Frame D) (q : State) (i : Local) (path : Borrow.Places.Path)
    (c : Concrete) (raw : Trace) :
    Option (Σ root pre xs, PLift (∀ x, LoadUse frame c q i path x [(x,root,pre)] raw xs)) := do
  let [(_,root,pre)] := q.pending | none
  let some ref := q.alias i | none
  let home ← Footprints.select frame ref.place
  let .array_of elem count := home.ty | none
  let .array_of _ len := c | none
  let start := elementStart pre raw (ref.offset - home.offset) (layout_for D elem).size
  let rest := raw.drop len
  if h : path = [.behind] ∧ q.pending = [(i,root,pre)] ∧ q.placeAlias i = some ref ∧
      ((root = q.owner ref.root ∧ home.path = .behind :: pre) ∨
        (root = ref.root ∧ home.path = pre)) ∧ home.root = ref.root ∧
      home.ty = .array_of elem count ∧ c = .array_of elem len ∧
      ref.offset = home.offset + start * (layout_for D elem).size ∧ start + len ≤ count ∧
      raw = elementAccesses root pre start len .move ++ rest then
    return ⟨root,pre,(root,⟨pre,.move⟩) :: rest,⟨by
      intro x
      obtain ⟨p,pending,alias,owner,r,arr,child,delta,limit,moves⟩ := h
      rw [moves]
      refine .window p pending alias owner ?_ child delta limit
      rw [← r,← arr]
      exact home.projection⟩⟩
  else none

/-- Prove a compiler-generated metadata read by the exact saved word.
    The source access remains to be checked at the resulting address. -/
def loadMetadata (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State) (x : Local)
    (p : Place) (raw : Trace) : Option (Load frame imports hs q x p raw) := do
  guard (!imports.regions.isEmpty)
  let .field_of _ _ _ := p | none
  let home ← homeAccess frame hs q p
  let ⟨[(k,j)],precise⟩ ← home.exactPart | none
  match entry : q.memory.entry home.root with
  | .saved fields _ =>
    let saved := fields.atPart [(k,j)]
    if ok : home.root = home.name ∧ q.filled home.root = true ∧
        q.savedMetadata home.name x [(k,j)] (saved []) raw = true ∧
        home.path = componentPath [(k,j)] ∧ (∀ item ∈ fields, item.2.fixed hs = true) ∧
        (∀ u ∈ hs, u.2.1 ≠ x) ∧ q.pending.lookup x = none ∧
        local_type frame x = some home.child ∧ (layout_of D home.child).isSome = true then
      let refs := q.fromSlot imports home.root home.offset home.name home.path saved
      return ⟨{q.put x refs with hidden := enable q.hidden x, pending := q.pending},raw,fun rest => by
        obtain ⟨_,full,auxiliary,path,fixed,free,wait,dest,layout⟩ := ok
        exact .restoreUsing true (.home home.mem full home.loc) (.component entry fixed home.part precise.down)
          .same (keep free) wait dest (valid layout) (.saved auxiliary path) rest⟩
    if ok : q.metadata home.name j x k raw = true ∧ home.path = componentPath [(k,j)] ∧
        q.filled home.root = true ∧ ([],Link.parameter home.name true) ∈ fields ∧
        q.links home.name [] = some (.parameter home.name true) ∧
        (∀ u ∈ hs, u.2.1 ≠ x) ∧ q.pending.lookup x = none ∧
        local_type frame x = some home.child ∧ (layout_of D home.child).isSome = true then
      let refs := q.fromSlot imports home.root home.offset home.name home.path
        (argumentLinks home.name [(k,j)])
      return ⟨{q.put x refs with hidden := enable q.hidden x, pending := q.pending},raw,fun rest => by
        obtain ⟨auxiliary,path,full,mem,link,free,wait,dest,layout⟩ := ok
        exact .restoreUsing true (.home home.mem full home.loc) (.argument entry mem link home.part precise.down) .same
          (keep free) wait dest (valid layout) (.metadata auxiliary path rfl) rest⟩
    else none
  | _ => none

/-- Look through the operand loads of an ordered comparison. Saving
    arbitrary values here avoids enumerating the integers of either
    operand. The later subtraction need not be adjacent to the test. -/
def orderedUse (x : Local) : Body → Bool
  | .seq (.assign y (.load _)) rest => x != y && orderedUse x rest
  | .seq (.assign _ (.binary op _ (.copy i) (.copy j))) _ =>
    Ranges.orderTest op && (x == i || x == j)
  | _ => false

/-- The pending access always names the actual stack slot, including
    when a repeated load reuses an earlier comparison. Neither a
    replacement of the slot nor a new value in the original register
    can justify that equality. -/
def remember (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (x : Local) (raw : Trace) (tail : Body) :
    (p : Place) → Option (Load frame imports hs q x p raw)
  | .deref (.copy a) ty => do
    let some (.scalar (.int k)) ← pure (local_type frame x) | none
    guard (!is_signed k)
    let c := Concrete.scalar (.int k)
    if h : (hs.any fun u => decide (u = (a,a,c))) = true ∧ q.filled a = true ∧
        concrete (context_for frame) ty = some c ∧ (∀ u ∈ hs, u.2.1 ≠ x) ∧
        q.pending.lookup x = none ∧ local_type frame x = some c ∧
        (layout_of D c).isSome = true then
      let pending := (x,q.owner a,[]) :: q.pending
      match entry : q.memory.entry a with
      | .saved [([],.same r [])] [] =>
        if ok : q.remembered r = true ∧ q.live r = true then
          return ⟨{q.put x (repeatedLink r) with pending},raw,fun rest => by
            obtain ⟨mem,full,res,keepX,free,dest,layout⟩ := h
            exact .restore false (.home (by simpa [List.any_eq_true] using mem) full (.direct (.base res)))
              (.repeated entry ok.1 ok.2 rfl) (keep keepX) free dest (valid layout) .later rest⟩
        else none
      | .plain .value | .saved [] [] =>
        guard (orderedUse x tail)
        if clear : q.clearFor x (hs ++ variantKeys imports.variants) then
          return ⟨q.rememberRead a x pending,raw,fun rest => by
            obtain ⟨mem,full,res,keepX,free,dest,layout⟩ := h
            exact .remember (by simpa [List.any_eq_true] using mem) full res (keep keepX) clear
              free dest (valid layout) .later rest⟩
        else none
      | _ => none
    else none
  | _ => none

def load (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State) (x : Local)
    (p : Place) (raw : Trace) (tail : Body := .skip) : Option (Load frame imports hs q x p raw) := do
  let slot ← reader frame imports hs q p (local_type frame x)
  if h : (∀ u ∈ hs, u.2.1 ≠ x) ∧ q.pending.lookup x = none ∧
      local_type frame x = some slot.ty ∧ (layout_of D slot.ty).isSome = true then
    match stream : raw with
    | e :: (y,⟨[],.write⟩) :: xs =>
      if direct : y = x ∧ q.pending = [] then
        if let some use := operandUse (loanPointer D slot.ty) false (slot.name,slot.path) e then
          return ⟨slot.after x [],xs,fun rest => by
            rw [stream,direct.1]
            exact slot.checked (keep h.1) h.2.1 h.2.2.1 (valid h.2.2.2)
              (.bind direct.2 (use.down _ _ id)) rest⟩
    | _ => pure ()
    if let some step := remember frame imports hs q x raw tail p then return step
    match taken : raw with
    | (i,⟨p,.destroy⟩) :: xs =>
      if h' : i = slot.name ∧ p = slot.path ∧ slot.path.head? = some .behind ∧
          slot.path.tail ≠ [] ∧ q.pending = [] then
        return ⟨slot.after x [(x,slot.name,slot.path)],(slot.name,⟨slot.path,.move⟩) :: xs,
          fun next => by
            obtain ⟨rfl,rfl,behind,child,empty⟩ := h'
            rw [taken]
            exact slot.checked (keep h.1) h.2.1 h.2.2.1 (valid h.2.2.2)
              (.take behind child empty) next⟩
    | _ => pure ()
    if let some ⟨root,pre,rest,use⟩ := window frame q slot.name slot.path slot.ty raw then
      return ⟨slot.after x [(x,root,pre)],rest,fun next =>
        slot.checked (keep h.1) h.2.1 h.2.2.1 (valid h.2.2.2) (use.down x) next⟩
    match via : q.indirectRead slot.name slot.path x with
    | some remaining =>
      return ⟨slot.after x remaining,raw,fun rest =>
        slot.checked (keep h.1) h.2.1 h.2.2.1 (valid h.2.2.2) (.through via) rest⟩
    | none => pure ()
    return ⟨slot.after x ((x,slot.name,slot.path) :: q.pending),raw,fun rest =>
      slot.checked (keep h.1) h.2.1 h.2.2.1 (valid h.2.2.2) .later rest⟩
  else none

def tagUse (i : Local) (path : Borrow.Places.Path) (a : Borrow.Access) (xs : Trace) :
    Option (Σ rest, PLift (TagUse i path ((i,⟨path,a⟩) :: xs) rest)) :=
  match a with
  | .inspect => some ⟨_,⟨.read⟩⟩
  | .move => some ⟨_,⟨.consume (.inl rfl)⟩⟩
  | .destroy => some ⟨_,⟨.consume (.inr rfl)⟩⟩
  | _ => none

/-- Match a move against complete field steps, so a coincidental
    prefix ending inside the encoding of a field cannot qualify. -/
abbrev TagPath (path : Borrow.Places.Path) (action : Borrow.Access)
    (site : Borrow.Places.Path) (n : Nat) (trail : Trail) :=
  path = site ∨ (action = .inspect ∧ path = site ++ List.replicate n .right) ∨
    ((action = .move ∨ action = .destroy) ∧ Storage.Linear.componentPath trail = site ∧
      ∃ depth ∈ List.range trail.length, Storage.Linear.componentPath (trail.take depth) = path)

theorem tagAccess {i path action events xs site n trail}
    (use : TagUse i path ((i,⟨path,action⟩) :: events) xs)
    (kind : TagPath path action site n trail) :
    TagAccess i site n trail ((i,⟨path,action⟩) :: events) xs := by
  rcases kind with rfl | ⟨rfl,rfl⟩ | ⟨act,siteEq,d,mem,rfl⟩
  · exact .whole use
  · cases use with
    | read => exact .metadata
    | consume impossible => simp at impossible
  · cases use with
    | read => simp at act
    | consume allowed => exact .inside allowed siteEq (List.mem_range.mp mem)

def directAddress (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (p : Place) (i : Local) (path : Borrow.Places.Path) :
    Option (Σ ref, PLift (Address frame imports hs q p i path ref)) := do
  match place : p with
  | .deref (.copy x) ty =>
    match alias : q.alias x, res : concrete (context_for frame) ty with
    | some ref,some _ =>
      if use : q.pending.lookup x = some (i,path) ∧ local_type frame x = some (.scalar .non_null) then
        return ⟨ref,⟨by rw [place]; exact .through use.1 alias use.2 res⟩⟩
    | _,_ => pure ()
  | _ => pure ()
  let part ← Footprints.select frame p
  let a := part.root
  match link : q.links a [] with
  | some (.captured root d _) =>
    let name := q.contents imports a root d part.path
    if h : name.1 = i ∧ name.2 = path then
      if let some bound := withinAllocation frame imports hs q 1 a
          (part.offset + (layout_for D part.ty).size) then
        return ⟨⟨a,part.offset,p⟩,⟨by
          rw [← h.1,← h.2]
          exact .captured link part.projection bound.down⟩⟩
  | _ => pure ()
  -- Preserve the full allocation-relative location, including for
  -- zero-offset fields reached through a previously computed address.
  let bounded : Option (Σ ref, PLift (Address frame imports hs q p i path ref)) :=
    inputLocation q part fun root off loc => do
      guard ((q.alias a).any (·.root == root) ||
        (q.links root [] matches some (.protectedResult ..) | some (.graph ..)) ||
        (slotObject frame imports q root).isSome || (sharedResult frame imports q root).isSome ||
        (publication q root).isSome)
      if h : q.live a = true ∧ q.projectPointer a part.path = some (i,path) then
        let bound ← withinAllocation frame imports hs q (frame.locals.length + 1)
          root (off + (layout_for D part.ty).size)
        return ⟨_,⟨.bounded h.1 loc h.2 bound.down⟩⟩
      else none
  if let some proof := bounded then return proof
  if h : q.projectPointer a part.path = some (i,path) ∧ part.offset = 0 ∧
      q.live a = true ∧ q.hidden a = false ∧
      (local_type frame a = some (.scalar .non_null) ∨
        (local_type frame a = some (.scalar .raw_pointer) ∧ (q.links a []).any Link.nonNull = true)) then
    return ⟨⟨a,0,p⟩,⟨by
      obtain ⟨source,zero,live,visible,ty⟩ := h
      exact .unchanged live visible source ty (zero ▸ part.projection)⟩⟩
  let fromInput := inputLocation q part fun root off loc =>
    if h : q.projectPointer part.root part.path = some (i,path) ∧
        q.live root = true ∧ q.original root = true ∧
        local_type frame root = some (.scalar .non_null) ∧ coversOffset (imports.cellsAt root) off then
      some (⟨⟨root,off,p⟩,⟨by
        obtain ⟨name,live,original,slot,bound⟩ := h
        exact .input live original slot loc name bound⟩⟩ :
          Σ ref, PLift (Address frame imports hs q p i path ref))
    else none
  if let some hit := fromInput then return hit
  let some (_,_,c) := hs.find? (fun u => u.1 == a) | none
  if h : (hs.any fun u => decide (u = (a,a,c))) = true ∧ q.owner a = i ∧
      part.path = .behind :: path ∧ q.filled a = true ∧
      part.offset + (layout_for D part.ty).size ≤ (layout_for D c).size then
    return ⟨⟨a,part.offset,p⟩,⟨by
      obtain ⟨mem,rfl,same,filled,within⟩ := h
      exact .home (by simpa [List.any_eq_true] using mem) filled
        (same ▸ part.projection) within⟩⟩
  else none

-- A physical dereference enters the payload of a stack home directly.
def rootName (hs : Homes) (q : State) (a : Local) (path : Borrow.Places.Path) :=
  if hs.any (fun u => u.1 == a) then (q.owner a,path.tail) else (a,path)

/-- Recover only a subarray of the same element type. A smaller
    allocation with a coincidentally matching byte count cannot
    justify a larger window or a different stride. -/
def arrayWindow (frame : Frame D) {imports : RegisterTypes} {hs : Homes} {q : State}
    {a : Local} (parent c : Concrete) (off : Nat)
    (source : ∀ t total, parent = .array_of t total → ArrayBase frame imports hs q a t total off) :
    Option (PLift (ObjectAt frame imports hs q a c)) := do
  let .array_of _ count := c | none
  let .array_of t total := parent | none
  let stride := (layout_for D t).size
  let start := off / stride
  if h : parent = .array_of t total ∧ c = .array_of t count ∧
      off = start * stride ∧ start + count ≤ total ∧
      off + (layout_for D c).size ≤ (layout_for D parent).size then
    return ⟨by
      obtain ⟨rfl,rfl,align,limit,fit⟩ := h
      exact .window (source _ _ rfl) align limit fit⟩
  else none

def objectAt (frame : Frame D) (imports : RegisterTypes) (hs : Homes)
    (q : State) (a : Local) (c : Concrete) : Option (PLift (ObjectAt frame imports hs q a c)) := do
  if let some ⟨parent,_,off,source⟩ := readBase frame imports q a then
    if h : parent = c ∧ off = 0 then
      return ⟨by obtain ⟨rfl,rfl⟩ := h; exact .whole source.down⟩
    if let some window := arrayWindow (imports := imports) (hs := hs) (q := q) (a := a)
        frame parent c off (fun _ _ h => .published (h ▸ source.down)) then return window
  match link : q.alias a with
  | none => none
  | some ref =>
    let (_,_,parent) ← hs.find? (fun u => u.1 == ref.root)
    if h : (hs.any fun u => decide (u = (ref.root,ref.root,parent))) = true ∧ q.filled ref.root = true then
      have mem : (ref.root,ref.root,parent) ∈ hs := by simpa [List.any_eq_true] using h.1
      if let some part := findMember D (D.limits.max_type_depth + 1) parent ref.offset c then
        return ⟨.home link mem h.2 part.bytes.forget⟩
      arrayWindow frame parent c ref.offset (fun _ _ eq => .home link (eq ▸ mem) h.2)
    else none

def address (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (p : Place) (i : Local) (path : Borrow.Places.Path) :
    Option (Σ ref, PLift (Address frame imports hs q p i path ref)) := do
  match place : p with
  | .further (.deref (.copy a) ty) (.copy idx) =>
    let count ← match q.headerFact i [(0,1)] with
      | some (.number _ count) | some (.lower _ count) => some count
      | _ => none
    match res : concrete (context_for frame) ty, number : q.links idx [] with
    | some elem,some (.number kind k) =>
      let source ← withinAllocation frame imports hs q (frame.locals.length + 1) a
        (k * (layout_for D elem).size)
      if h : q.pending = [(a,i,Borrow.Places.field 0)] ∧
          (q.headerFact i [(0,1)] = some (.number (unsigned_word D.target) count) ∨
            q.headerFact i [(0,1)] = some (.lower (unsigned_word D.target) count)) ∧
          q.live a = true ∧ kind = unsigned_word D.target ∧ k < count ∧
          (layout_of D elem).isSome = true ∧
          k * (layout_for D elem).size + (layout_for D elem).size ≤
            (layout_for D (.array_of elem count)).size ∧
          (path = [.behind,.left] ∨ path = [.behind,.left] ++ Borrow.Places.field k) then
        return ⟨q.displaced a (k * (layout_for D elem).size) p,⟨by
          obtain ⟨waiting,len,live,rfl,lt,lay,bound,label⟩ := h
          rw [place]
          exact .cursor waiting len live source.down number lt res (valid lay) bound label⟩⟩
      else none
    | _,_ => none
  | .element_of base (.copy idx) =>
    let parent ← Footprints.select frame base
    match ty : parent.ty, options : Results.fixed q idx with
    | .array_of elem count,some v =>
      match val : as_usize (context_for frame) v with
      | some k =>
        let (root,pre) := rootName hs q parent.root parent.path
        let ⟨ref,res⟩ ← directAddress frame imports hs q (.field_of base 0 k) root (pre ++ Borrow.Places.field k)
        if h : (i = root ∧ (path = pre ++ [.left] ∨ path = pre ++ .left :: Borrow.Places.field k)) ∨
            (root = parent.root ∧ pre = parent.path ∧
              q.windowElement D hs parent.root parent.path parent.offset elem count k = some (i,path)) then
          return ⟨ref,⟨by
            rw [place]
            exact .element (ty ▸ parent.projection) (fun _ facts =>
              Results.fixed_read (F := frame) (op := .copy idx) facts options) val res.down h⟩⟩
        else none
      | none => none
    | _,_ => none
  | _ => directAddress frame imports hs q p i path

/-- A following field access may begin with exactly the same path as
    the optional index. Reserve its suffix before choosing the prefix. -/
def addressSuffix (x : Local) : Body → Borrow.Places.Path
  | .seq (.assign _ (.address_of p)) _ | .seq (.assign _ (.load p)) _ =>
    match pointerPath p with
    | some (a,.behind :: tail) => if a == x then tail else []
    | _ => []
  | _ => []

def addressName (frame : Frame D) (hs : Homes) (q : State) (p : Place)
    (raw : Trace) (imports : RegisterTypes := .empty) (suffix : Borrow.Places.Path := []) :
    Option (Local × Borrow.Places.Path) := do
  if let some part := Footprints.select frame p then
    if (q.pending.lookup part.root).isNone then
      if let some (.captured root d _) := q.links part.root [] then
        return q.contents imports part.root root d part.path
      if let some name := q.inspectedName part.root part.path then return name
  match p with
  | .further (.deref (.copy a) _) (.copy idx) =>
    let (i,_) ← q.pending.lookup a
    let coarse : Borrow.Places.Path := [.behind,.left]
    if let (j,use) :: _ := raw then
      if i == j && use.path == coarse ++ suffix then return (i,coarse)
      if let some (.number _ k) := q.links idx [] then
        let exactPath := coarse ++ Borrow.Places.field k
        if i == j && exactPath.isPrefixOf use.path then return (i,exactPath)
    return (i,coarse)
  | .element_of base (.copy idx) =>
    let parent ← Footprints.select frame base
    let (i,pre) := rootName hs q parent.root parent.path
    if let .array_of elem count := parent.ty then
      if let some k := (Results.fixed q idx).bind (as_usize (context_for frame)) then
        if let some name := q.windowElement D hs parent.root parent.path parent.offset elem count k then
          if let (owner,use) :: _ := raw then
            if name.1 == owner && name.2.isPrefixOf use.path then return name
    let coarse := pre ++ [.left]
    let label := q.publishedPath imports i coarse
    if let (j,use) :: _ := raw then
      if i = j && label.isPrefixOf use.path then
        if use.path == label ++ suffix then return (i,coarse)
        if let some v := Results.fixed q idx then
          if let some k := as_usize (context_for frame) v then
            if let .array_of _ count := parent.ty then
              if k < count then
                let exactPath := coarse ++ Borrow.Places.field k
                if (label ++ Borrow.Places.field k).isPrefixOf use.path then return (i,exactPath)
        if use.path != label then return (i,use.path)
    return (i,coarse)
  | .deref (.copy i) _ =>
    if let some name := q.pending.lookup i then
      return (q.projectPointer i [.behind]).getD name
    return rootName hs q i [.behind]
  | _ =>
    let part ← Footprints.select frame p
    if (q.pending.lookup part.root).isSome then
      return ← q.projectPointer part.root part.path
    return rootName hs q part.root part.path

structure IssueArgs (allowed : Borrow.Access → Trace → Prop) (raw : Trace) where
  action : Borrow.Access
  dest : Local
  reads : Trace
  rest : Trace
  shape : raw = reads ++ (dest,⟨[],.write⟩) :: rest
  checked : allowed action reads

abbrev AddressArgs (hs : List Local) (q : State) (base i : Local) (path : Borrow.Places.Path)
    (c : Concrete) := IssueArgs (AddressUse hs q base i path c)

def addressArgs (hs : List Local) (q : State) (base i : Local) (path : Borrow.Places.Path) :
    (c : Concrete) → (raw : Trace) → Option (AddressArgs hs q base i path c raw)
  | .scalar .non_null,(k,⟨pre,a⟩) :: (j,⟨[],.write⟩) :: rest =>
    if h : k = i ∧ pre = path ∧ loan a = true then
      some ⟨a,j,[(i,⟨path,a⟩)],rest,by rw [h.1,h.2.1]; rfl,.reference h.2.2⟩
    else none
  | .scalar .raw_pointer,(j,⟨[],.write⟩) :: rest =>
    if h : base ∈ hs ∧ q.owner base = i then
      some ⟨.inspect,j,[],rest,rfl,.stack h.1 h.2⟩
    else none
  | .scalar .raw_pointer,(k,⟨pre,a⟩) :: (j,⟨[],.write⟩) :: rest =>
    if h : k = i ∧ (a = .inspect ∨ a = .copy) ∧ (pre ++ [Rattle.Typing.Side.behind]).isPrefixOf path = true then
      some ⟨a,j,[(i,⟨pre,a⟩)],rest,by rw [h.1]; rfl,.pointer h.2.1 h.2.2⟩
    else none
  | _,_ => none

def loanName (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (i : Local) (path : Borrow.Places.Path) (events : Trace) :
    Σ label, PLift (LoanName D imports hs q i path label) := Id.run do
  if let (j,use) :: _ := events then
    let name := (j,use.path)
    if name == q.publishedName imports i i path then
      return ⟨q.publishedName imports i i path,⟨.inl (.inr rfl)⟩⟩
    if name != (i,path) then
      match hit : q.borrowedHeader imports (hs.map Prod.fst) i path name with
      | none => pure ()
      | some (ref,trail) =>
        if let some home := Products.readable frame q.sources (onHome ref.root ref.place) then
          if let some ⟨p,exact⟩ := home.exactPart then
            if ok : (hs.any fun h => decide (h = (ref.root,ref.root,home.parent))) = true ∧
                home.root = ref.root ∧ home.offset = ref.offset ∧ home.child = .scalar .non_null ∧
                p = trail then
              return ⟨name,⟨.inr ⟨ref,trail,home.parent,hit,by simpa [List.any_eq_true] using ok.1,by
                obtain ⟨_,root,off,ty,eq⟩ := ok
                simpa only [root,off,ty,eq] using exact.down⟩⟩⟩
  return ⟨(i,path),⟨.inl (.inl rfl)⟩⟩

def issueArgs (frame : Frame D) (hs : List Local) (q : State) (ref : Alias) (place : Place)
    (i : Local) (path : Borrow.Places.Path) (c : Concrete) (raw : Trace) :
    Option (IssueArgs (LoanUse frame hs q ref place i path c) raw) := do
  if let some s := addressArgs hs q ref.root i path c raw then
    return ⟨s.action,s.dest,s.reads,s.rest,s.shape,.single s.checked⟩
  let (_,⟨_,a⟩) :: _ := raw | none
  let .deref (.copy ptr) t := place | none
  let some (.array_of elem len) := concrete (context_for frame) t | none
  let some parent := q.alias ptr | none
  let home ← Products.select frame parent.place
  let .array_of _ count := home.child | none
  let stack := hs.contains ref.root
  let first := elementStart path raw (ref.offset - home.offset) (layout_for D elem).size
  let reads := elementAccesses i path first len a
  let (j,⟨[],.write⟩) :: xs := raw.drop len | none
  if h : c = .scalar .non_null ∧ raw = reads ++ (j,⟨[],.write⟩) :: xs ∧
      place = .deref (.copy ptr) t ∧ q.placeAlias ptr = some ⟨ref.root,ref.offset,parent.place⟩ ∧
      q.pending = [(ptr,i,path)] ∧
      home.root = ref.root ∧ home.child = .array_of elem count ∧
      (if stack then q.owner ref.root else ref.root) = i ∧
      (if stack then home.path else .behind :: home.path) = path ∧
      concrete (context_for frame) t = some (.array_of elem len) ∧
      ref.offset = home.offset + first * (layout_for D elem).size ∧
      0 < len ∧ first + len ≤ count ∧ loan a = true then
    return ⟨a,j,reads,xs,h.2.1,by
      obtain ⟨rfl,_,shape,alias,pending,root,arr,owner,label,ty,delta,pos,bound,issue⟩ := h
      refine .interval shape alias pending ?_ ty delta pos bound issue
      rw [← owner,← label]
      exact .direct (by rw [← root,← arr]; exact home.project)⟩
  else none

structure Boundary where
  edge : Edge
  plan : Loops.Plan := {}
  approached : List Nat := []
  stops : ∀ i, Option (PLift (edge.Stops i)) := fun _ => none
  trackBounds : Bool := false
  transfer : (atRow : Option Nat) → (pc k : Local) → (q : State) →
    Option (PLift (edge.accepts atRow pc k q))
  leave : (depth : Option Nat) → (q : State) → (xs : Trace) →
    Option (PLift (edge.leaves depth q xs)) := fun _ _ _ => none

def Boundary.closedWith (plan : Loops.Plan) : Boundary where
  edge := closedEdge plan.enabled
  plan := plan
  transfer _ _ _ _ := none

abbrev Boundary.closed : Boundary := .closedWith {}

/-- Dispatch transfers cannot leave a structured scope implicitly.
    A nested exit counts down to the exact enclosing continuation. -/
def Boundary.enter (dst : Boundary) {resume : State → Trace → Prop}
    (check : (q : State) → (xs : Trace) → Option (PLift (resume q xs))) : Boundary where
  edge := dst.edge.enter resume
  plan := dst.plan
  trackBounds := dst.trackBounds
  transfer _ _ _ _ := none
  leave
    | none | some 0 => check
    | some (n+1) => dst.leave (some n)

def Boundary.dropReads (dst : Boundary) (n : Nat) : Boundary where
  edge := dst.edge.dropReads n
  plan := dst.plan
  trackBounds := dst.trackBounds
  transfer
    | some i,pc,k,q => (dst.transfer (some i) pc k q).map fun p => ⟨rfl,p.down⟩
    | none,_,_,_ => none

def Boundary.after (dst : Boundary) (id : Nat) : Boundary where
  edge := dst.edge.after id
  plan := dst.plan
  trackBounds := dst.trackBounds
  transfer
    | none => dst.transfer (some id)
    | some _ => fun _ _ _ => none

structure Outcomes (dst : Boundary) (cursor : Option Storage.Linear.Cursor) where
  success : Trace
  failure : Trace
  normal : Boundary
  unwind : Boundary
  yes : Option Storage.Linear.Cursor
  no : Option Storage.Linear.Cursor
  checked : ReportRows dst.edge cursor success failure normal.edge unwind.edge yes no

def outcomes (dst : Boundary) (cursor : Option Storage.Linear.Cursor) :
    Option (Outcomes dst cursor) := do
  match rows : dst.edge.exits with
  | [(a,xs),(b,ys)] =>
    return ⟨xs,ys,dst.after a,dst.after b,cursor,cursor,.exits rows⟩
  | [] =>
    match known : cursor with
    | some current =>
      match next : current.next with
      | [a,b] =>
        match x : current.rows a, y : current.rows b with
        | some (xs,js), some (ys,ks) =>
          if ne : a ≠ b then
            return ⟨xs,ys,dst,dst,some {current with next := js},some {current with next := ks},
              .traced rows known next ne x y⟩
          else none
        | _, _ => none
      | _ => none
    | none => none
  | _ => none

def alternatives {P : Body → Prop} (check : (b : Body) → Option (PLift (P b))) :
    (arms : Arms) → Option (PLift (∀ n, P (blockAt n arms)))
  | .otherwise b => do
    let last ← check b
    return ⟨fun _ => last.down⟩
  | .arm keys b arms => do
    let first ← check b
    let rest ← alternatives check arms
    return ⟨fun n => by
      rw [blockAt]
      cases is_some (Language.find (eqb n) keys)
      · exact rest.down n
      · exact first.down⟩

/-- A switch needs a proof for every possible bit pattern. Without a
    finite range, check all branches including the default. -/
def selected {P : State → Body → Prop}
    (check : (r : State) → (b : Body) → Option (PLift (P r b)))
    (q : State) (x : Local) (arms : Arms) :
    Option (PLift (∀ n, q.selects x n → P (q.chosen x n) (blockAt n arms))) := do
  match known : q.switchDomain x with
  | none =>
    have unknown : q.possible x = none := by
      cases h : q.possible x with
      | none => rfl
      | some vs => simp [State.switchDomain,h] at known
    let all ← alternatives (check q.flush) arms
    return ⟨fun n _ => by simpa [State.chosen,State.flush,unknown] using all.down n⟩
  | some vs =>
    if valid : (vs.filterMap as_bits).all fun n => (check (q.chosen x n) (blockAt n arms)).isSome then
      return ⟨by
        intro n possible
        simp only [State.selects,known] at possible
        obtain ⟨p,_⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp valid n possible)
        exact p.down⟩
    else none

/-- Reading a field normally preserves its type. A product field can
    expose a non-null pointer as raw, or recover a non-null pointer
    from a raw field with independent nonzero evidence. This check is
    shared by concrete and symbolic layouts. -/
abbrev FieldRead {α : Type} (q : State) (i k j count : Nat)
    (raw ptr stored requested : α) : Prop :=
  stored = requested ∨
    (k = 0 ∧ count = 1 ∧
      ((stored = ptr ∧ requested = raw) ∨
       (stored = raw ∧ requested = ptr ∧ (q.links i [(0,j)]).any Link.nonNull = true)))

theorem FieldRead.map {α β : Type} {q i k j n} {raw ptr stored requested : α}
    (h : FieldRead q i k j n raw ptr stored requested) (f : α → β) :
    FieldRead q i k j n (f raw) (f ptr) (f stored) (f requested) := by
  rcases h with rfl | ⟨rfl,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl,link⟩⟩
  · exact .inl rfl
  · exact .inr ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  · exact .inr ⟨rfl,rfl,.inr ⟨rfl,rfl,link⟩⟩

/-- The declared type of a field determines its byte layout. This is
    independent of whether the field is read or only consumed. -/
theorem fieldLayout {parent stored vs} {ts : List Concrete} {k j : Nat} {s} {fs : List Field}
    (types : variants_of D parent = some vs) (branch : vs[k]? = some ts)
    (index : ts[j]? = some stored) (placed : HasLayout D stored)
    (shape : shape_of D parent = some s) (fields : s.variants[k]? = some fs)
    (plain : Layouts.plain D parent) (small : leb s.size (max_type_size D.target))
    (len : fs.length = ts.length) :
    layout_of D parent = some (aggregate_layout D.target parent s) ∧
      ∃ part, fs[j]? = some part ∧ layout_of D stored = some part.layout := by
  have within : j < fs.length := by
    rw [len]
    exact (List.getElem?_eq_some_iff.mp index).choose
  have hit := List.getElem?_eq_getElem within
  have tables := Layouts.fields plain types shape branch fields len
  have eq := congrArg (fun xs : List Layout => xs[j]?) tables
  simp only [List.getElem?_map,hit,index,Option.map_some,Option.some.injEq] at eq
  exact ⟨Layouts.representation plain shape (by simp [if_small,only_if,small]),_,
    hit,by rw [placed,← eq]⟩

/-- A product needs no control-flow fact. At a sum, the selected
    payload must be the one observed by the dominating switch. -/
theorem payload_of {parent stored child vs ts k j s fs i} {q : State}
    (types : variants_of D parent = some vs) (branch : vs[k]? = some ts)
    (index : ts[j]? = some stored) (placed : HasLayout D child)
    (read : FieldRead q i k j vs.length (.scalar .raw_pointer) (.scalar .non_null) stored child)
    (shape : shape_of D parent = some s) (fields : s.variants[k]? = some fs)
    (plain : Layouts.plain D parent) (small : leb s.size (max_type_size D.target))
    (len : fs.length = ts.length) (count : s.variants.length = vs.length)
    (choice : vs.length = 1 ∨ vs.length ≤ 2^32 ∧ q.links i [] = some (.variant k)) :
    Payload D q i parent j child k := by
  have real : HasLayout D stored := by
    rcases read with rfl | ⟨_,_,⟨rfl,_⟩ | ⟨rfl,_⟩⟩
    · exact placed
    · rfl
    · rfl
  obtain ⟨layout,_,hit,member⟩ := fieldLayout types branch index real shape fields plain small len
  by_cases one : vs.length = 1
  · obtain ⟨gs,only⟩ := List.length_eq_one_iff.mp (count.trans one)
    rw [only] at fields
    cases k with
    | zero =>
      cases Option.some.inj fields
      have typed : FieldType D parent j stored := ⟨s,_,_,layout,only,hit,member⟩
      rcases read with rfl | ⟨_,_,⟨rfl,rfl⟩ | ⟨rfl,rfl,link⟩⟩
      · exact .product typed
      · exact .raw typed rfl
      · exact .nonzero typed link rfl
    | succ => simp at fields
  · obtain ⟨bound,tag⟩ := choice.resolve_left one
    obtain rfl := read.resolve_right (fun h => one h.2.1)
    exact .selected tag layout (count ▸ bound) fields hit member

def payload (D : Declarations) (q : State) (i : Local) (parent : Concrete)
    (k j : Nat) (child : Concrete) : Option (PLift (Payload D q i parent j child k)) := do
  match types : variants_of D parent, shape : shape_of D parent with
  | some vs, some s =>
    match branch : vs[k]?, fields : s.variants[k]? with
    | some ts, some fs =>
      match index : ts[j]? with
      | none => none
      | some stored => do
        if h : FieldRead q i k j vs.length (.scalar .raw_pointer) (.scalar .non_null) stored child ∧
            (layout_of D child).isSome = true ∧
            Layouts.plain D parent = true ∧ leb s.size (max_type_size D.target) = true ∧
            fs.length = ts.length ∧ s.variants.length = vs.length ∧
            (vs.length = 1 ∨ vs.length ≤ 2^32 ∧ q.links i [] = some (.variant k)) then
          return ⟨by
            obtain ⟨read,ok,plain,small,len,count,choice⟩ := h
            obtain ⟨_,layout⟩ := Option.isSome_iff_exists.mp ok
            exact payload_of types branch index (by simp [HasLayout,layout_for,layout])
              read shape fields plain small len count choice⟩
        else none
    | _,_ => none
  | _,_ => none

/-- An unsigned product field has minimum zero even when the body
    contains no comparison. Derive the bound from the live parent. -/
theorem unsignedField {q : State} {i parent j k t}
    (live : q.live i) (shape : Payload D q i parent j (.scalar (.int t)) k)
    (unsigned : is_signed t = false) :
    ∀ l v, l i = some v → HasType D parent v → q.Facts l →
      ∃ r ∈ [[Refinement.lower i [(k,j)] t 0]], Observed q.live l r := by
  intro l v get typed facts
  obtain ⟨fields,w,rfl,atField,hw⟩ := shape.value typed get facts
  obtain ⟨n,rfl⟩ := Ranges.natural unsigned hw
  refine ⟨_,.head _,?_⟩
  simp [Observed,Refinement.holds,live,Storage.Linear.follow,get,atField]

structure Cover (D : Declarations) (hs : Homes) (q : State) where
  home : Local
  ty : Concrete
  groups : List SavedLinks
  placed : (home,home,ty) ∈ hs
  initialized : q.filled home = true
  covers : SavedLinks.Cover D ty groups

def proposeCover (frame : Frame D) (hs : Homes) (q : State)
    (x : Local) (p : Place) (tail : Body) : Option (Cover D hs q) := do
  if (Ranges.boolBranch x tail).isSome then
    let slot ← Products.select frame p
    let a := slot.root
    guard (((q.memory.entry a).fields.lookup slot.trail).isNone)
    if h : (hs.any fun u => decide (u = (a,a,slot.parent))) = true ∧ q.filled a = true ∧
        slot.child = .scalar .bool then
      return ⟨a,slot.parent,Ranges.boolPieces slot.trail,
        by simpa [List.any_eq_true] using h.1,h.2.1,
        Ranges.coversBool (h.2.2 ▸ slot.exactPart)⟩
    else failure
  let test ← Ranges.inspectTest (.assign x (.load p) ⨾ tail)
  guard (test.source.reg == x && test.source.place == p)
  let slot ← Products.select frame p
  let a := slot.root
  let trail := slot.trail ++ [(0,test.source.field)]
  guard (((q.memory.entry a).fields.lookup trail).isNone)
  let field ← payload D (start 0) 0 slot.child 0 test.source.field (.scalar (.int (Ranges.word D)))
  if h : (hs.any fun u => decide (u = (a,a,slot.parent))) = true ∧ q.filled a = true then
    let cut := Ranges.cutoff test.op test.bound
    return ⟨a,slot.parent,Ranges.pieces trail (Ranges.word D) cut,
      by simpa [List.any_eq_true] using h.1,h.2,
      Ranges.coversField slot.exactPart (Ranges.integerField field.down)
        (by unfold Ranges.word unsigned_word; split <;> rfl)⟩
  else none

theorem selection {frame : Frame D} {imports : RegisterTypes} {q i j parent k child x}
    (shape : Payload D q i parent j child k) :
    Computation frame imports q x (.assign x (.extract (.copy i) k j)) [.copy i] [parent] child := by
  refine .expression rfl ?_
  intro l vs facts read typed
  cases typed with
  | cons first rest =>
    cases rest
    cases val : l i <;> simp [Language.traverse,Denotation.read,Language.bind,val] at read
    subst_vars
    obtain ⟨_,w,rfl,get,hw⟩ := shape.value first val facts
    exact ⟨w,hw,by simp [evaluate,Denotation.read,val,Language.bind,eqb,get]⟩

/-- A checked tag also permits extraction when the operand is an
    intermediate result and the source reads the whole value. -/
def inspect (frame : Frame D) {imports : RegisterTypes} (calls : DirectCalls imports) (q : State)
    (stmt : Statement) : Option (Checked frame imports q stmt) := do
  if let some step := ordinary frame calls q stmt then return step
  match eq : stmt with
  | .assign x (.extract (.copy i) k j) =>
    let parent ← local_type frame i
    let child ← local_type frame x
    let shape ← payload D q i parent k j child
    return ⟨x,[.copy i],[parent],child,by rw [eq]; exact selection shape.down⟩
  | _ => none

def resident (frame : Frame D) (hs : Homes) (q : State) (i : Local) :
    Option (Σ c, PLift (Resident frame hs q i c .value)) := do
  if let some (a,_,c) := hs.find? (fun h => q.owner h.1 == i) then
    if h : (hs.any fun u => decide (u = (a,a,c))) = true ∧ q.owner a = i ∧ q.filled a = true then
      return ⟨c,⟨by
        obtain ⟨mem,rfl,filled⟩ := h
        exact .home (by simpa [List.any_eq_true] using mem) filled⟩⟩
    else none
  else
    match ty : local_type frame i with
    | some c =>
      if h : q.live i = true ∧ q.hidden i = false ∧ (∀ u ∈ hs, u.2.1 ≠ i) then
        return ⟨c,⟨.register h.1 h.2.1 ty (keep h.2.2)⟩⟩
      else none
    | none => none

open Rust.Borrow.Places in
def component (D : Declarations) : Nat → (c : Concrete) → (path : Path) →
    Option (PLift (Component D c path))
  | _,_,[] => some ⟨.whole⟩
  | 0,_,_ => none
  | fuel+1,.array_of elem count,.left :: t => do
    let j ← (List.range t.length).find? fun j => (field j).isPrefixOf t
    let rest := t.drop (field j).length
    let next ← component D fuel elem rest
    if h : j < count ∧ t = field j ++ rest then
      return ⟨by rw [h.2]; exact .element h.1 next.down⟩
    else none
  | fuel+1,c,h :: t => do
    let path := h :: t
    let j ← (List.range path.length).find? fun j => (field j).isPrefixOf path
    let part ← Products.lookup D c j
    let rest := path.drop (field j).length
    let next ← component D fuel part.child rest
    if eq : h :: t = field j ++ rest then
      return ⟨by rw [eq]; exact .part part.typed next.down⟩
    else none

open Rust.Borrow.Places in
/-- Check the field paths once, even if their concrete types depend on
    a substitution. Each path needs a component proof in every instance. -/
def checkedMoves {α : Type} (D : Declarations) (ty : α → Concrete) (src : Storage.Origin)
    (check : (p : Path) → Option (PLift (∀ z, ComponentAt D (ty z) src p)))
    (pre : Path) (parts : List Path) :
    Option (PLift (∀ z, MoveParts D (ty z) pre parts src)) := do
  let parent ← check pre
  if h : parts ≠ [] ∧
      (∀ p ∈ parts, pre <+: p ∧ p ≠ pre ∧ (check p).isSome = true) ∧
      parts.Pairwise (fun p r => ¬ (p <+: r) ∧ ¬ (r <+: p)) then
    return ⟨fun z => by
      refine ⟨parent.down z,h.1,?_,h.2.2⟩
      intro p mem
      obtain ⟨below,proper,ok⟩ := h.2.1 p mem
      exact ⟨below,proper,(Option.isSome_iff_exists.mp ok).choose.down z⟩⟩
  else none

open Rust.Borrow.Places (Path) in
def componentMoves {α : Type} (D : Declarations) (ty : α → Concrete)
    (check : (p : Path) → Option (PLift (∀ z, Component D (ty z) p)))
    (pre : Path) (parts : List Path) :
    Option (PLift (∀ z, MoveParts D (ty z) pre parts)) :=
  checkedMoves D ty .value (fun p => (check p).map fun proof => ⟨fun z => .inl (proof.down z)⟩)
    pre parts

open Rust.Borrow.Places (Path) in
def fixedComponent (D : Declarations) (c : Concrete) (p : Path) :
    Option (PLift (∀ _ : Unit, Component D c p)) :=
  (component D p.length c p).map fun h => ⟨fun _ => h.down⟩

open Rust.Borrow.Places in
def moveParts (D : Declarations) (c : Concrete) (pre : Path) (parts : List Path) :
    Option (PLift (MoveParts D c pre parts)) := do
  let proof ← componentMoves D (fun _ : Unit => c) (fixedComponent D c) pre parts
  return ⟨proof.down ()⟩

open Rust.Borrow.Places in
/-- Propose the ordered field accesses in a straight-line continuation.
    The move checker verifies the paths, and the segment derivation
    still has to consume each proposed operand on every feasible arm. -/
def loadPlaces (a : Local) (pre : Path) : Body → List (Path × Place)
  | .skip => []
  | .seq st tail =>
    let more := loadPlaces a pre tail
    match st with
    | .assign _ (.load p) | .assign _ (.address_of p) | .assign _ (.variant_at p) =>
      match pointerPath p with
      | some (b,.behind :: path) =>
        if a == b && pre.isPrefixOf path then (path,p) :: more else more
      | _ => more
    | _ => more

open Rust.Borrow.Places (Path) in
/-- A source move can cover several disjoint fields in evaluation order.
    When the next operation is on a sibling, the preceding field may
    instead have been dropped without any physical access. In both cases
    the continuation is checked on the resulting trace. -/
def planMove {α : Type} (D : Declarations) (ty : α → Concrete)
    (check : (p : Path) → Option (PLift (∀ z, Component D (ty z) p)))
    (a i : Local) (pre path : Path) (tail : Body) (xs : Trace) :
    Option (Σ events, PLift (∀ z, ∀ {F : Frame D} {hs q args n edge code},
      Resident F hs q i (ty z) .value → q.pending = [] →
      Segment F args n edge hs q events code →
      Segment F args n edge hs q ((i,⟨pre,.move⟩) :: xs) code)) := do
  if pre.isPrefixOf path && pre != path then
    let parts := path :: (loadPlaces a pre tail).map Prod.fst
    let proof ← componentMoves D ty check pre parts
    return ⟨partMoves i parts ++ xs,⟨fun z {_ _ _ _ _ _ _} live clear rest =>
      .expand (.parts live (proof.down z) clear) rest⟩⟩
  guard (!pre.isPrefixOf path && !path.isPrefixOf pre)
  let part ← check pre
  return ⟨xs,⟨fun z {_ _ _ _ _ _ _} live clear rest =>
    .discard (.owned live (.inl (part.down z))) clear rest⟩⟩

open Rust.Borrow.Places (Path) in
/-- Select the same home and origin for every component. A place is
    only a search hint. Check its trail and read the current tag facts
    before accepting a projection through a sum. -/
def observedComponent (frame : Frame D) (q : State) (a : Local) (c : Concrete)
    (places : List (Path × Place)) (p : Path) :
    Option (PLift (∀ _ : Unit, ComponentAt D c (q.sources a) p)) := do
  if let some plain := component D p.length c p then return ⟨fun _ => .inl plain.down⟩
  let place ← places.lookup p
  let part ← Products.readable frame q.sources place
  let ⟨trail,exact⟩ ← part.exactPart
  if h : part.root = a ∧ part.parent = c ∧ componentPath trail = p then
    return ⟨fun _ => .inr ⟨trail,part.offset,part.child,h.2.2,by
      simpa only [h.1,h.2.1] using exact.down⟩⟩
  else none

def splitMove (frame : Frame D) (imports : RegisterTypes) (n : Nat) (edge : Edge)
    (hs : Homes) (q : State) (stmt : Statement) (place : Place) (tail : Body) :
    (raw : Trace) → Option (Σ events, PLift
      (Segment frame imports n edge hs q events (stmt ⨾ tail) →
       Segment frame imports n edge hs q raw (stmt ⨾ tail)))
  | (i,⟨pre,.move⟩) :: xs => do
    let (a,.behind :: path) ← pointerPath place | none
    guard (q.owner a == i && hs.any fun h => h.1 == a)
    guard (pre != path)
    let ⟨c,live⟩ ← resident frame hs q i
    if clear : q.pending = [] then
      if let some ⟨events,proof⟩ := planMove D (fun _ : Unit => c) (fixedComponent D c) a i pre path tail xs then
        return ⟨events,⟨proof.down () live.down clear⟩⟩
      guard (pre.isPrefixOf path && !(q.sources a).observations.isEmpty)
      let places := (path,place) :: loadPlaces a pre tail
      let parts := places.map Prod.fst
      let proof ← checkedMoves D (fun _ : Unit => c) (q.sources a)
        (observedComponent frame q a c places) pre parts
      if h : (hs.any fun u => decide (u = (a,a,c))) = true ∧ q.filled a = true ∧ q.owner a = i then
        have sel : Resident frame hs q i c (q.sources a) := h.2.2 ▸
          Resident.observed (by simpa [List.any_eq_true] using h.1) h.2.1
        return ⟨partMoves i parts ++ xs,⟨fun rest => .expand (.parts sel (proof.down ()) clear) rest⟩⟩
      else none
    else none
  | _ => none

open Rust.Borrow.Places (field) in
/-- A loop that starts at element zero can consume a whole array move
    in index order. Each element needs a distinct path in the resident
    parent. Subsequent instructions must justify the proposed index at
    every occurrence, including after a back edge. -/
def arrayMove (frame : Frame D) (imports : RegisterTypes) (n : Nat) (edge : Edge)
    (hs : Homes) (q : State) (fuel : Nat) (p : Place) (code : Body) :
    (raw : Trace) → Option (Σ events, PLift
      (Segment frame imports n edge hs q events code →
       Segment frame imports n edge hs q raw code))
  | (i,⟨pre,.move⟩) :: xs => do
    let .element_of base (.copy idx) := p | none
    guard (q.hidden idx && as_usize (context_for frame) (← Results.fixed q idx) == some 0)
    let parent ← Footprints.select frame base
    guard (rootName hs q parent.root parent.path == (i,pre))
    let .array_of _ count := parent.ty | none
    guard (count ≤ fuel)
    let parts := (List.range count).map fun j => pre ++ (.left :: field j)
    let ⟨c,live⟩ ← resident frame hs q i
    -- One iteration can drop several fields through the element
    -- temporary. Preserve the order of loads inside each iteration.
    -- These are candidate paths only. MoveParts checks disjointness
    -- and the continuation verifies the index and every access.
    let fields := match code with
      | .seq (.assign x (.address_of _)) tail => (loadPlaces x [] tail).map Prod.fst
      | _ => []
    let components := if fields.length ≥ 2 && fields.length * count ≤ fuel then
        parts.flatMap fun part => fields.map fun suffix => part ++ suffix
      else []
    let ⟨parts,proof⟩ ← (match components with
      | [] => none
      | _ => (moveParts D c pre components).map fun h => (⟨components,h⟩ :
          Σ ps, PLift (MoveParts D c pre ps))) <|>
      (moveParts D c pre parts).map fun h => ⟨parts,h⟩
    if clear : q.pending = [] then
      return ⟨partMoves i parts ++ xs,⟨fun rest => .expand (.parts live.down proof.down clear) rest⟩⟩
    else none
  | _ => none

open Rust.Borrow.Places in
/-- Decode a candidate payload path. Both concrete and symbolic
    checkers reconstruct it against the selected variant. -/
def payloadPath (p : Path) : Option (Nat × Nat × Path) := do
  let k := (p.takeWhile (· == .right)).length
  let tail := p.drop k
  let j ← (List.range tail.length).find? fun j => (field j).isPrefixOf tail
  return (k,j,tail.drop (field j).length)

open Rust.Borrow.Places (Path) in
/-- Recover a possible field trail. The path equality is rechecked
    along with every concrete field and every enclosing variant. -/
def moveTrail : Nat → Path → Option Trail
  | _,[] => some []
  | 0,_ => none
  | n+1,h :: t => do
    let (k,j,rest) ← payloadPath (h :: t)
    return (k,j) :: (← moveTrail n rest)

open Rust.Borrow.Places (Path) in
def observedMove (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (i : Local) (path : Path) :
    Option (PLift (Cleanup frame imports hs q (i,⟨path,.move⟩))) := do
  let (a,_,c) ← hs.find? (fun h => q.owner h.1 == i)
  guard (!(q.sources a).observations.isEmpty)
  let trail ← moveTrail path.length path
  let ⟨(off,child),part⟩ ← moveProjection D c (q.sources a) trail.length trail
  if h : (hs.any fun u => decide (u = (a,a,c))) = true ∧ q.filled a = true ∧
      q.owner a = i ∧ componentPath trail = path then
    return ⟨by
      obtain ⟨mem,filled,rfl,eq⟩ := h
      exact .owned (.observed (a := a) (c := c) (by simpa [List.any_eq_true] using mem) filled)
        (.inr ⟨trail,off,child,eq,part.down⟩)⟩
  else none

open Rust.Borrow.Places (field Path) in
def selectedMove (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (i : Local) (path : Path) :
    Option (PLift (Cleanup frame imports hs q (i,⟨path,.move⟩))) := do
  let (k,j,tail) ← payloadPath path
  let (a,_,c) ← hs.find? (fun h => q.owner h.1 == i)
  match shape : variants_of D c with
  | some vs =>
    match branch : vs[k]? with
    | some fields =>
      match index : fields[j]? with
      | some child =>
        let part ← component D tail.length child tail
        if h : (hs.any fun u => decide (u = (a,a,c))) = true ∧ q.owner a = i ∧
            q.filled a = true ∧ ([],k) ∈ (q.sources a).observations ∧
            path = List.replicate k .right ++ field j ++ tail then
          return ⟨by
            obtain ⟨mem,rfl,filled,tag,rfl⟩ := h
            exact .selected (by simpa [List.any_eq_true] using mem) filled tag shape branch index part.down⟩
        else none
      | none => none
    | none => none
  | none => none

open Rust.Borrow.Places (Path) in
def payloadMove (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (owner : Local) (path : Path) :
    Option (PLift (Cleanup frame imports hs q (owner,⟨path,.move⟩))) := do
  guard (!path.isEmpty && !path.contains .behind && q.filled owner)
  (List.range frame.locals.length).findSome? fun i => do
    match link : q.links i [] with
    | some (.captured a d _) =>
      match cap : imports.nested a d with
      | some (true,c) =>
        let pre := (q.contents imports i a d [.behind]).2
        let rest := path.drop pre.length
        if ok : q.live i = true ∧ q.contents imports i a d [.behind] = (owner,pre) ∧
            Rattle.Typing.Side.behind ∉ pre ∧ path = pre ++ rest then
          let field ← component D rest.length c rest
          return ⟨by rw [ok.2.2.2]; exact .payload ok.1 link cap ok.2.1 ok.2.2.1 field.down⟩
        else none
      | _ => none
    | _ => none

/-- Use the same member resolution as a physical store. The final
    source projection can be narrower than the pointee. -/
def cleanupCell (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (i : Local) (path : Borrow.Places.Path) : Option (PLift (CleanupCell frame imports hs q i path)) := do
  if input : q.exclusiveCell imports i path then return ⟨.inl input⟩
  match link : q.alias i with
  | some ref =>
    let ⟨parent,base⟩ ← (show Option (Σ parent, PLift (
        ((ref.root,ref.root,parent) ∈ hs ∧ q.filled ref.root = true) ∨
          SharedResult frame imports q ref.root parent true)) from do
      if let some (_,_,p) := hs.find? (fun u => u.1 == ref.root) then
        if h : (hs.any fun u => decide (u = (ref.root,ref.root,p))) = true ∧
            q.filled ref.root = true then
          return ⟨p,⟨.inl ⟨by simpa [List.any_eq_true] using h.1,h.2⟩⟩⟩
      let ⟨p,true,published⟩ ← sharedResult frame imports q ref.root | none
      return ⟨p,⟨.inr published.down⟩⟩)
    let sel ← Footprints.select frame ref.place
    let member ← findMember D (D.limits.max_type_depth + 1) parent ref.offset sel.ty
    let writable ← member.write ()
    let part ← component D path.length sel.ty path
    return ⟨.inr ⟨ref.root,ref.offset,parent,sel.ty,.inr ⟨ref,link,rfl,rfl⟩,
      base.down,writable.down,part.down⟩⟩
  | none =>
    let ⟨c,true,base⟩ ← sharedResult frame imports q i | none
    let part ← component D path.length c path
    return ⟨.inr ⟨i,0,c,c,.inl ⟨rfl,rfl⟩,.inr base.down,.refl,part.down⟩⟩

def cleanup (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State) :
    (e : Borrow.Places.Event) → Option (PLift (Cleanup frame imports hs q e))
  | (i,⟨path,.deinit⟩) => do
    match ty : local_type frame i with
    | some c =>
      if let some part := component D path.length c path then
        return ⟨.expire ty (.inl part.down)⟩
      match source : q.homeComponent imports hs frame.locals.length i path with
      | some (parent,sub) =>
        let part ← component D sub.length parent sub
        return ⟨.expire ty (.inr ⟨parent,sub,source,part.down⟩)⟩
      | none => none
    | none => none
  | (i,⟨.behind :: path,.destroy⟩) => do
    if h : q.live i = true ∧ q.hidden i = false ∧ local_type frame i = some (.scalar .non_null) ∧
        Rattle.Typing.Side.behind ∉ path then
      let access ← cleanupCell frame imports hs q i path
      return ⟨.through h.1 h.2.1 h.2.2.1 access.down h.2.2.2⟩
    else none
  | (i,⟨path,.move⟩) => do
    let ⟨c,live⟩ ← resident frame hs q i
    if let some part := component D path.length c path then return ⟨.owned live.down (.inl part.down)⟩
    selectedMove frame imports hs q i path <|> observedMove frame imports hs q i path <|>
      payloadMove frame imports hs q i path
  | _ => none

open Rust.Borrow.Places (Path) in
def publishedDrop {frame : Frame D} {imports hs b} {q : State} (clear : q.pending = [])
    (i root : Local) (path : Path) (xs : Trace) :
    Option (PLift (Expansion frame imports hs q b
      ((i,⟨[],.copy⟩) :: (root,⟨path,.move⟩) :: xs) xs)) := do
  match link : q.links i [] with
  | some (.protectedResult cell true (some (_,_,pre))) =>
    let sub := path.drop pre.length
    if h : q.live i = true ∧ q.hidden i = false ∧
        (local_type frame i = some (.scalar .raw_pointer) ∨ local_type frame i = some (.scalar .non_null)) ∧
        q.storedName i sub = some (root,path) ∧ Rattle.Typing.Side.behind ∉ path then
      let part ← (show Option (PLift (ComponentAt D cell.ty (.tags cell.tags) sub)) from do
        if let some plain := component D sub.length cell.ty sub then return ⟨.inl plain.down⟩
        let trail ← moveTrail sub.length sub
        let ⟨(off,child),exactPart⟩ ← moveProjection D cell.ty (.tags cell.tags) trail.length trail
        if eq : componentPath trail = sub then return ⟨.inr ⟨trail,off,child,eq,exactPart.down⟩⟩
        else none)
      return ⟨.published clear h.1 h.2.1 h.2.2.1 link h.2.2.2.1 h.2.2.2.2 part.down⟩
    else none
  | _ => none

/-- At a jump, only erased cleanup events may remain. -/
def drops {frame : Frame D} {imports n edge hs q b} :
    (raw : Trace) → Option (PLift (Segment frame imports n edge hs q [] b →
      Segment frame imports n edge hs q raw b))
  | [] => some ⟨id⟩
  | e :: xs => do
    if clear : q.pending = [] then
      match he : e, hx : xs with
      | (i,⟨[],.copy⟩), (root,⟨path,.move⟩) :: tail =>
        if let some step := publishedDrop (frame := frame) (imports := imports) (hs := hs) (b := b)
            clear i root path tail then
          let p ← drops (frame := frame) (imports := imports) (n := n)
            (edge := edge) (hs := hs) (q := q) (b := b) tail
          return ⟨by rw [he,hx]; exact fun rest => .expand step.down (p.down rest)⟩
      | _,_ => pure ()
      let erased ← (show Option (PLift (Cleanup frame imports hs q e)) from match e with
        | (i,⟨[],.copy⟩) => do
          let (owner,⟨_,.move⟩) :: _ := xs | none
          let ref ← q.alias i
          let (_,_,c) ← hs.find? fun h => h.1 == ref.root
          guard (owner == q.owner ref.root)
          if ok : q.live i = true ∧ q.hidden i = false ∧
              (local_type frame i = some (.scalar .raw_pointer) ∨ local_type frame i = some (.scalar .non_null)) ∧
              q.alias i = some ref ∧ (hs.any fun u => decide (u = (ref.root,ref.root,c))) = true ∧
              q.filled ref.root = true then
            return ⟨Cleanup.address (c := c) ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1
              (by simpa [List.any_eq_true] using ok.2.2.2.2.1) ok.2.2.2.2.2⟩
          else none
        | other => cleanup frame imports hs q other)
      let p ← drops (frame := frame) (imports := imports) (n := n)
        (edge := edge) (hs := hs) (q := q) (b := b) xs
      return ⟨fun rest => .discard erased.down clear (p.down rest)⟩
    else none

/-- Recover an input publication from pointer and length equalities.
    Check all descriptions attached to the key, including stride and
    layout paths, before making any new facts available. -/
def restricted (D : Declarations) (imports : RegisterTypes) (q : State) (x : Local) :
    Option (Σ result : Local × Trail × Distance, PLift (∃ i data off start cut bound,
      Subregion D imports q x i result.1 data result.2.1 off start cut bound ∧
      result.2.2 = bound.shorten cut)) := do
  let (a,view) ← imports.regions.find? fun (key,r) => match q.links x r.data with
    | some (.advanced src _ _) => decide (∃ same, q.links src [] = some (.parameter key same))
    | _ => false
  let some (.advanced i _ off) := q.links x view.data | none
  let some (.distance _ _ _ (.exact cut)) := q.links x view.length | none
  let k := unsigned_word D.target
  let bound ← match q.links i view.length with
    | some (.number _ n) => some (Distance.exact n)
    | some (.lower _ n) => some (Distance.atLeast n)
    | _ => none
  let start := off / (layout_for D view.element).size
  if ok : q.live i = true ∧ (∃ same, q.links i [] = some (.parameter a same)) ∧
      q.links x view.data = some (.advanced i view.data off) ∧
      q.links x view.length = some (.distance i view.length k (.exact cut)) ∧
      q.links i view.length = some (bound.link k) ∧ start ≤ cut ∧
      ∀ r ∈ imports.regions, r.1 = a → r.2.data = view.data ∧ r.2.length = view.length ∧
        r.2.elementAccess.isSome = true ∧ r.2.tags = [] ∧ off = start * (layout_for D r.2.element).size then
    return ⟨(a,view.length,bound.shorten cut),⟨by
      obtain ⟨live,origin,ptr,len,known,inside,views⟩ := ok
      exact ⟨i,view.data,off,start,cut,bound,⟨live,origin,ptr,len,known,inside,
        fun r mem => views (a,r) mem rfl⟩,rfl⟩⟩⟩
  else none

/-- The region key is proposed by the table. A fixed publication
    actually justifies it only at the matching data and length. -/
def assembled (D : Declarations) (imports : RegisterTypes) (q : State) (x : Local) :
    Option (Σ a, PLift (∃ id n r, AssembledRegion D imports q x a id n r)) :=
  imports.regions.findSome? fun (a,r) => do
    let ⟨id,[],source⟩ ← publication q x r.data | none
    match rule : imports.returns ⟨id,[]⟩ with
    | .indexed v (some n) =>
      if ok : v = r ∧ q.links x r.length = some (.number (unsigned_word D.target) n) ∧
          ∀ item ∈ imports.regions, item.1 = a → item.2 = r then
        return ⟨a,⟨by
          obtain ⟨rfl,size,views⟩ := ok
          exact ⟨id,n,v,⟨source.down,rule,size,fun u mem => views (a,u) mem rfl⟩⟩⟩⟩
      else none
    | _ => none

def prediction (frame : Frame D) (imports : RegisterTypes) (q : State) (x : Local)
    (stmt : Statement) (ops : List Operand) (params : List Concrete) :
    Σ options, PLift (Prediction frame imports q x stmt ops params options) := Id.run do
  match h : stmt with
  | .assign dst (.binary op .raw_pointer (.copy a) (.copy b)) =>
      if same : dst = x ∧ ops = [.copy a,.copy b] ∧ (op = .eq ∨ op = .ne) then
        if let some ⟨id,[],left,base⟩ := publishedAddress frame q a then
          if let some ⟨other,[],right,tip⟩ := publishedAddress frame q b then
            match rule : imports.returns ⟨id,[]⟩, deposit q id with
            | .storage _ _ [] _ _,some slot =>
                if eq : other = id then
                  return ⟨
                    _,
                    ⟨.allocationEquality (by rw [h,same.1]) same.2.1 same.2.2 slot rule
                      base.down (eq ▸ tip.down)⟩
                  ⟩
            | _,_ => pure ()
  | .call dst (.function id []) inputs =>
    if same : dst = x ∧ inputs = ops then
      have shape : stmt = .call x (.function id []) ops := by rw [h,same.1,same.2]
      match rule : imports.returns ⟨id,[]⟩ with
      | .observed (.exactValue v) [] =>
        return ⟨some [v],⟨.provider shape fun _ _ _ w _ _ held => by
          rw [rule] at held
          exact List.mem_singleton.mpr (held w rfl)⟩⟩
      | .alias i =>
        match known : Language.traverse (Denotation.read (context_for frame) (Results.fixed q)) ops with
        | some vs =>
          match value : vs[i]? with
          | some v =>
            return ⟨some [v],⟨.provider shape fun _ _ _ w facts read held => by
              rw [rule] at held
              have eq := Option.some.inj ((Results.fixed_fields facts known).symm.trans read)
              subst vs
              exact List.mem_singleton.mpr (Option.some.inj (held.symm.trans value))⟩⟩
          | none => pure ()
        | none => pure ()
      | _ => pure ()
  | _ => pure ()
  if let [.copy i] := ops then
    if let some ⟨id,path,source⟩ := publication q i then
      match rule : imports.returns ⟨id,[]⟩ with
      | .observed (.exactValue v) trail =>
        if same : trail = path then
          match ty : local_type frame i with
          | some _ =>
            if let ⟨some vs,p⟩ := Results.infer frame (q.note i (some [v])) x stmt ops params then
              return ⟨some vs,⟨.usingValue (v := v) source.down ty (by rw [rule,same]) p.down⟩⟩
          | none => pure ()
      | _ => pure ()
  let ⟨options,predict⟩ := (Ranges.prediction frame q x stmt ops params).getD
    (Results.infer frame q x stmt ops params)
  return ⟨options,⟨.localResult predict.down⟩⟩

def resumeKnown {frame : Frame D} {imports : RegisterTypes} {n edge hs}
    (resume : (next : State) → (xs : Trace) → (b : Body) →
      Option (PLift (Segment frame imports n edge hs next xs b)))
    (x : Local) (q : State) (xs : Trace) (b : Body) :
    Option (PLift (Segment frame imports n edge hs q xs b)) := do
  match link : q.links x [] with
  | some (.returned id _owner []) =>
    match rule : imports.returns ⟨id,[]⟩ with
    | .observed fact [] =>
      let p ← resume (q.learn x (some fact) none) xs b
      return ⟨.observed link rule p.down⟩
    | .alternatives [cell] cap [] true =>
      -- The result already determines the only permitted view. Open
      -- it before a copy or a spill can lose the provider identity.
      match ty : local_type frame x with
      | some _ =>
        let p ← resume (q.record x [] (.protectedResult cell cap)) xs b
        return ⟨.openResult (.direct link) ty rule (by simp) fun _ mem => by
          obtain rfl := List.mem_singleton.mp mem
          exact p.down⟩
      | none => none
    | _ => resume q xs b
  | some (.variant _) =>
    if q.hidden x then return ← resume q xs b
    if let some ⟨a,proof⟩ := assembled D imports q x then
      let p ← resume (q.record x [] (.parameter a)) xs b
      return ⟨by
        obtain ⟨_,_,_,view⟩ := proof.down
        exact .assembleRegion view p.down⟩
    else if let some ⟨(a,size,bound),proof⟩ := restricted D imports q x then
      let p ← resume (q.restrictRegion x a size (unsigned_word D.target) bound) xs b
      return ⟨by
        obtain ⟨_,_,_,_,_,_,view,eq⟩ := proof.down
        change bound = _ at eq
        rw [eq] at p
        exact .subregion view p.down⟩
    else resume q xs b
  | none =>
    if !imports.variants.isEmpty then
      match known : q.possible x with
      | some [.bool bit] =>
        if live : q.live x = true then
          match ty : local_type frame x with
          | none => pure ()
          | some c =>
              let r := [Refinement.literal x [] (.bool bit)]
              let more ← resume (q.refined r) xs b
              return ⟨by
                refine .casesLocal [r] live ty ?_ ?_
                · intro l v read _ facts _
                  obtain ⟨_,w,mem,eq⟩ := facts.known x _ known
                  obtain rfl := List.mem_singleton.mp mem
                  refine ⟨r,by simp,?_⟩
                  intro p h
                  obtain rfl := List.mem_singleton.mp h
                  exact ⟨live,eq⟩
                · intro group h
                  obtain rfl := List.mem_singleton.mp h
                  exact more.down⟩
      | _ => pure ()
    resume q xs b
  | _ => resume q xs b

/-- Keep the computed temporary available to the exact reload rule
    instead of consuming its store in the destination check. -/
def immediateReload (frame : Frame D) (q : State) (x : Local) (refs : Aliases)
    (tail : Body) : Bool := Id.run do
  let .seq (.store (.deref (.copy a) _) (.copy y)) rest := tail | return false
  let some p := (match rest with
    | .seq (.assign _ (.load p)) _ => some p
    | .seq (.assign i (.address_of p)) (.seq (.assign _ (.load (.deref (.copy j) _))) _) =>
      if i == j then some p else none
    | _ => none) | return false
  if x != y || (q.live x && !q.hidden x) then return false
  let some part := Products.select frame p | return false
  let some link := refs part.trail | return false
  -- A single fused reload would discard the proof for another
  -- component of this stored product. Keep both in the same home.
  if let .seq (.assign _ (.load _)) (.seq (.assign _ (.load p')) _) := rest then
    if let some next := Products.select frame p' then
      if next.root == a && next.trail != part.trail && (refs next.trail).isSome then return false
  -- Keep a publication or a sum's tag in the saved home so that
  -- observing the first reload does not discard it at a later join.
  if (link matches .variant _) && part.trail.isEmpty then
    if (variants_of D part.child).any (fun vs => vs.length > 1) then return false
    -- Separate slot observations can follow a whole-product reload.
    -- Keep stable field evidence in the home in that case too.
    if (constructedFields D (q.put x refs) x (D.limits.max_type_depth + 1) part.child []).any
        (fun p => (refs p).any fun v => (q.snapshot v).stable) then return false
  return a == part.root && !(link.detached matches .projected .. | .protectedResult ..)

/-- Type every internal choice of an expression and send the same
    value guarantee to the continuation in every case. -/
def valueWith (frame : Frame D) {imports : RegisterTypes} (n : Nat) (edge : Edge)
    (hs : Homes) (q : State) (raw : Trace) (x : Local) (rv : Rvalue) (rest : Body)
    {ops params ty fact} (shape : pureOperands rv = some ops)
    (checked
      : ∀ l vs,
          Language.traverse (Denotation.read (context_for frame) l) ops = some vs
          → ArgumentTypes D params vs
          → AllValues (ValuePost D ty fact) (evaluate (context_for frame) l rv))
    (resume
      : (next : State)
        → (xs : Trace)
        → (b : Body)
        → Option (PLift (Segment frame imports n edge hs next xs b)))
    : Option (PLift (Segment frame imports n edge hs q raw (.assign x rv ⨾ rest))) := do
  let args ← parse frame q.live q.hidden (q.consumed ops) params ops raw
  if h : local_type frame x = some ty ∧ (∀ u ∈ hs, u.2.1 ≠ x) then
    let xs := args.rest.tail
    if visible : q.consumed ops = q.pending ∧ args.rest = (x,⟨[],.write⟩) :: xs then
      let p ← resume (q.put x (valueLinks fact)) xs rest
      return ⟨by
              rw [args.shape,visible.2]
              exact .value shape (fun l vs _ => checked l vs)
                (args.typed.relabel visible.1) h.1 (keep h.2) .register p.down⟩
    if tmp : q.reusable x = true ∧ (∀ e ∈ args.rest, e.1 ≠ x) then
      let p ← resume (q.prepare x (q.waiting ops) (valueLinks fact)) args.rest rest
      return ⟨by
              rw [args.shape]
              exact .value shape (fun l vs _ => checked l vs)
                args.typed h.1 (keep h.2) (.scratch tmp.1 tmp.2) p.down⟩
  none

def value (frame : Frame D) {imports : RegisterTypes} (n : Nat) (edge : Edge)
    (hs : Homes) (q : State) (raw : Trace) (x : Local) (rv : Rvalue) (rest : Body)
    (resume : (next : State) → (xs : Trace) → (b : Body) →
      Option (PLift (Segment frame imports n edge hs next xs b))) :
    Option (PLift (Segment frame imports n edge hs q raw (.assign x rv ⨾ rest))) := do
  let expr ← Floating.expression frame rv
  valueWith frame n edge hs q raw x rv rest expr.shape expr.typed resume
def operandView (imports : RegisterTypes) (q : State) (i : Local) (arg src : Concrete)
    (fact : Option Trail)
    : Option (PLift (OperandView imports q i arg src fact)) :=
  match fact with
  | some field => do
      if eq : arg = src then
        if link : (q.links i field).any Link.nonNull then
          return ⟨by rw [eq]; exact .nonzeroField link⟩
        let ⟨id,trail,source⟩ ← publication q i field
        match rule : imports.returns ⟨id,[]⟩ with
        | .storage c path atResult true _ =>
            if same : atResult = trail then
              return ⟨by rw [eq]; exact .allocatedField source.down (same ▸ rule)⟩
            else
              none
        | _ => none
      else
        none
  | none => do
      if eq : arg = src then
        return ⟨by rw [eq]; exact .exact⟩
      if h : arg = .scalar .raw_pointer ∧ src = .scalar .non_null then
        if link : (q.links i []).any Link.nonNull then
          return ⟨by rw [h.1,h.2]; exact .nonzero link⟩
        let ⟨id,trail,source⟩ ← publication q i
        match rule : imports.returns ⟨id,[]⟩ with
        | .storage c path atResult true _ =>
            if same : atResult = trail then
              return ⟨by
                      rw [h.1,h.2]
                      exact .allocated source.down (same ▸ rule)⟩
            else
              none
        | _ => none
      else
        none
/-- Propose a path-preserving conversion when the result still has
    tracked components. A tighter source domain requires an input fact. -/
def recode (frame : Frame D) {imports : RegisterTypes} {n edge} (hs : Homes)
    (q : State) (raw : Trace) (x i : Local) (a b : Ty) (rest : Body)
    (resume : (next : State) → (xs : Trace) → (tail : Body) →
      Option (PLift (Segment frame imports n edge hs next xs tail))) :
    Option (PLift (Segment frame imports n edge hs q raw
      (.assign x (.intrinsic (.transmute a b) [.copy i]) ⨾ rest))) := do
  let ⟨src,dst,refs,fact,checked⟩ ← Transmutation.recode frame q a b i
  let arg ← local_type frame i
  guard (decide (arg ≠ src) || (refs []).isSome ||
    (constructedFields D (q.put x refs) x (D.limits.max_type_depth + 1) dst []).any
      fun p => (refs p).isSome)
  let view ← operandView imports q i arg src fact
  let parsed ← parse frame q.live q.hidden q.pending [arg] [.copy i] raw
  if h : local_type frame x = some dst ∧ (∀ u ∈ hs, u.2.1 ≠ x) then
    let out ← destination frame hs (q.put x refs) x dst rest imports
    if write : parsed.rest = (out.name,⟨[],.write⟩) :: parsed.rest.tail then
      let p ← resume out.next parsed.rest.tail out.tail
      return ⟨by
        rw [parsed.shape,write]
        exact .recode rfl view.down parsed.typed checked.down h.1 (keep h.2) (.visible out.checked) p.down⟩
    if tmp : q.reusable x = true ∧ (∀ e ∈ parsed.rest, e.1 ≠ x) then
      let p ← resume (q.prepare x [] refs) parsed.rest rest
      return ⟨by
        rw [parsed.shape]
        exact .recode rfl view.down parsed.typed checked.down h.1 (keep h.2) (.scratch tmp.1 tmp.2) p.down⟩
  none

def rebuild (frame : Frame D) (imports : RegisterTypes) (hs : Homes)
    (q : State) (stmt : Statement) (rest : Body) (raw : Trace) :
    Option (Σ ys, PLift (Expansion frame imports hs q (stmt ⨾ rest) raw ys)) := do
  match head : stmt, events : raw with
  | .assign x rv,(a,⟨[],.copy⟩) :: (b,⟨[],.copy⟩) :: xs =>
    match read : pureOperands rv with
    | some ops =>
      let i ← q.copyInput b
      if h : usesRegister ops a = false ∧ usesRegister ops i = true ∧
          q.copyInput b = some i ∧ q.live a = true ∧ q.live i = true ∧ q.hidden a = false ∧
          q.hidden i = false ∧ a ≠ b ∧ x ≠ a ∧ x ≠ b ∧ x ≠ i ∧ q.reusable x = true ∧
          (∀ e ∈ xs, e.1 ≠ x) then
        return ⟨(b,⟨[],.copy⟩) :: (a,⟨[],.copy⟩) :: xs,⟨by
          rw [head,events]
          obtain ⟨skip,use,name,la,li,va,vi,ne,xa,xb,xi,tmp,free⟩ := h
          exact .copies read skip use name la li va vi ne xa xb xi tmp free⟩⟩
      else none
    | none => none
  | .assign x (.construct ty 0 [.copy a,.copy b]), (owner,⟨path,mode⟩) :: xs =>
    if h : q.pending.lookup a = some (owner,Borrow.Places.field 0) ∧
        q.pending.lookup b = some (owner,Borrow.Places.field 1) ∧ q.hidden a = false ∧
        q.hidden b = false ∧ (owner,⟨path,mode⟩) = headerEvent (owner,[]) mode then
      let ⟨src,source⟩ ← resident frame hs q owner
      match target : concrete (context_for frame) ty with
      | some dst =>
        if ok : rebuildHeader D src dst mode then
          return ⟨headerReads (owner,[]) xs,⟨by
            obtain ⟨a,b,visible,visible',eq⟩ := h
            rw [head,events,eq]
            exact .rebuild source.down target ok a b visible visible'⟩⟩
        else none
      | none => none
    else none
  | _,_ => none

def comparesLoads (q : State) : Statement → Bool
  | .assign _ (.binary op _ lhs rhs) =>
    let within := fun op => match op with
      | Operand.copy i =>
        match q.links i [] with
        | some (.same a []) => q.remembered a
        | some (.distance a p ..) => (q.links a p matches some (.upper ..))
        | some (.upper ..) => true
        | _ => false
      | _ => false
    if Ranges.orderTest op then
      within lhs || within rhs || match lhs,rhs with
        | .copy a,.copy b => (q.links a [] matches some (.same _ [])) &&
          (q.links b [] matches some (.same _ []))
        | _,_ => false
    else (op == .sub .strict && within lhs)
  | _ => false

/-- A single source operation can take several statements. Account for the
    reads where they occur. Only the last assignment has a visible write. -/
def produceCore (frame : Frame D) {imports : RegisterTypes} (calls : DirectCalls imports)
    (n : Nat) (trackBounds : Bool) (edge : Edge) (hs : Homes) (q : State) (raw : Trace) (stmt : Statement) (rest : Body)
    (resume : (next : State) → (xs : Trace) → (b : Body) →
      Option (PLift (Segment frame imports n edge hs next xs b))) :
    Option (PLift (Segment frame imports n edge hs q raw (stmt ⨾ rest))) := do
    match form : stmt with
    | .assign x (.intrinsic (.transmute a b) [.copy i]) =>
      if let some proof := recode frame hs q raw x i a b rest resume then
        return ⟨by rw [form]; exact proof.down⟩
      if let some ⟨_,_,_,cert⟩ := Transmutation.retainsRawAddress frame a b (.copy i) then
        if let some proof :=
            valueWith frame n edge hs q raw x (.intrinsic (.transmute a b) [.copy i])
              rest rfl cert.down resume then
          return ⟨by rw [form]; exact proof.down⟩
    | .call x (.function id []) ops =>
      match rule : imports.returns ⟨id,[]⟩, signature : calls.signature id with
      | .guarded tests cell cap,some (params,c) =>
        if checked : q.checkTags ops tests = true then
          let parsed ← parse frame q.live q.hidden q.pending params ops raw
          let next := q.put x (protectedLink cell cap)
          let out ← destination frame hs next x c rest imports
          let xs := parsed.rest.tail
          if h : parsed.rest = (out.name,⟨[],.write⟩) :: xs ∧
              local_type frame x = some c ∧ (∀ u ∈ hs, u.2.1 ≠ x) then
            let p ← resume out.next xs out.tail
            return ⟨by
              rw [form,parsed.shape,h.1]
              exact .guarded (calls.declared id params c signature) rule checked parsed.typed
                h.2.1 (keep h.2.2) out.checked p.down⟩
      | _,_ => pure ()
    | _ => pure ()
    let some expr := inspect frame calls q stmt | do
      match form : stmt with
      | .assign x rv =>
        let p ← value frame n edge hs q raw x rv rest resume
        return ⟨by rw [form]; exact p.down⟩
      | _ => none
    let x := expr.target
    let parsed ← parse frame q.live q.hidden (q.consumed expr.ops) expr.types expr.ops raw
    let ⟨options,predict⟩ := prediction frame imports q x stmt expr.ops expr.types
    let bounds := if trackBounds || comparesLoads q stmt || (q.hidden x && Ranges.subtracted x rest) then
        Ranges.classify frame q x rest stmt expr.ops expr.types
      else none
    let bound := (q.put x (q.resultLinks stmt)).note x options
    let out ← if immediateReload frame q x (q.resultLinks stmt) rest then
        some (⟨x,bound,rest,.register⟩ : Output frame hs bound x expr.result rest)
      else destination frame hs bound x expr.result rest imports (rootOnly q x stmt options)
    let xs := parsed.rest.tail
    if h : q.consumed expr.ops = q.pending ∧
        parsed.rest = (out.name,⟨[],.write⟩) :: xs ∧
        local_type frame x = some expr.result ∧ (∀ u ∈ hs, u.2.1 ≠ x) then
      if let some ⟨groups,possible⟩ := bounds <|> Results.classify frame q x stmt expr.ops expr.types then
        let check := fun r => resume ((out.next.afterCall stmt).refined r) xs out.tail
        if all : groups.all (fun r => (check r).isSome) then
          return ⟨by
            rw [parsed.shape,h.2.1]
            refine .classify expr.typed predict.down .complete (parsed.typed.relabel h.1) h.2.2.1
              (keep h.2.2.2) out.checked possible.down ?_
            intro r mem
            obtain ⟨rest,_⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all r mem)
            exact rest.down⟩
      let p ← resumeKnown resume x (out.next.afterCall stmt) xs out.tail
      return ⟨by
        have read := (parsed.typed).relabel h.1
        rw [parsed.shape,h.2.1]
        exact .compute expr.typed predict.down read h.2.2.1 (keep h.2.2.2) out.checked p.down⟩
    else if independent : parsed.rest = (x,⟨[],.write⟩) :: xs ∧
        local_type frame x = some expr.result ∧ (∀ u ∈ hs, u.2.1 ≠ x) ∧
        q.pending ≠ [] ∧ q.canDelay x stmt expr.ops = true then
      let p ← resumeKnown resume x ({bound with pending := q.pending}.afterCall stmt) xs rest
      return ⟨by
        rw [parsed.shape,independent.1]
        refine .classify (groups := [[]]) expr.typed predict.down
          (.independent independent.2.2.2.2 rfl)
          parsed.typed independent.2.1 (keep independent.2.2.1) .register ?_ ?_
        · exact fun _ _ _ _ _ _ _ => ⟨[],.head _,by simp [Observed]⟩
        · intro r h
          cases List.mem_singleton.mp h
          exact p.down⟩
    else if empty : q.consumed expr.ops = q.pending ∧ parsed.rest = [] ∧
        local_type frame x = some expr.result ∧
        Encoding.empty D 8 expr.result = true then
      return ⟨by
        have read := (parsed.typed).relabel empty.1
        rw [parsed.shape,empty.2.1,List.append_nil]
        exact .eliminate expr.typed read empty.2.2.1 (fun _ => Encoding.empty_sound empty.2.2.2)⟩
    else if tmp : q.reusable x = true ∧
        local_type frame x = some expr.result ∧ (∀ u ∈ hs, u.2.1 ≠ x) ∧
        (∀ e ∈ parsed.rest, e.1 ≠ x) then
      let scratch := (q.prepare x (q.waiting expr.ops) (q.resultLinks stmt) (q.copies stmt parsed.reads)).note x options
      if let some ⟨groups,possible⟩ := bounds then
        let check := fun r => resume ((scratch.afterCall stmt).refined r) parsed.rest rest
        if all : groups.all (fun r => (check r).isSome) then
          return ⟨by
            obtain ⟨free,dest,fresh,hidden⟩ := tmp
            rw [parsed.shape]
            refine .prepareCases .same expr.typed predict.down parsed.typed dest (keep fresh) free hidden possible.down ?_
            intro r mem
            exact (Option.isSome_iff_exists.mp (List.all_eq_true.mp all r mem)).choose.down⟩
      let p ← resumeKnown resume x (scratch.afterCall stmt) parsed.rest rest
      return ⟨by
        obtain ⟨free,dest,fresh,hidden⟩ := tmp
        rw [parsed.shape]
        exact .prepare .same expr.typed predict.down parsed.typed dest (keep fresh) free hidden p.down⟩
    else none

/-- Refine scalar copies from a provider's checked postcondition before
    the arithmetic search runs. The proof follows the publication through
    moves, field projections and stack saves. -/
def observedInputs (frame : Frame D) (args : RegisterTypes) (q : State) :
    List Operand → Σ next, PLift (∀ n edge homes raw b,
      Segment frame args n edge homes next raw b → Segment frame args n edge homes q raw b)
  | [] => ⟨q,⟨fun _ _ _ _ _ h => h⟩⟩
  | .copy i :: rest => Id.run do
    if let some ⟨id,path,pub⟩ := publication q i then
      match rule : args.returns ⟨id,[]⟩ with
      | .observed (.exactValue (.int k (.pos m))) trail =>
        if eq : trail = path then
          match ty : local_type frame i with
          | some _ =>
            let ⟨next,proof⟩ := observedInputs frame args (q.record i [] (.number k m)) rest
            return ⟨next,⟨fun _ _ _ _ _ h =>
              .observeInteger pub.down ty (by rw [rule,eq]) (proof.down _ _ _ _ _ h)⟩⟩
          | _ => pure ()
      | _ => pure ()
    return observedInputs frame args q rest
  | _ :: rest => observedInputs frame args q rest

def produce (frame : Frame D) {imports : RegisterTypes} (calls : DirectCalls imports)
    (n : Nat) (trackBounds : Bool) (edge : Edge) (hs : Homes) (q : State) (raw : Trace) (stmt : Statement) (rest : Body)
    (resume : (next : State) → (xs : Trace) → (b : Body) →
      Option (PLift (Segment frame imports n edge hs next xs b))) :
    Option (PLift (Segment frame imports n edge hs q raw (stmt ⨾ rest))) := do
  let inputs := match stmt with
    | .assign _ (.binary _ _ a b) => [a,b]
    | _ => []
  let ⟨next,proof⟩ := observedInputs frame imports q inputs
  let out ← produceCore frame calls n trackBounds edge hs next raw stmt rest resume
  return ⟨proof.down _ _ _ _ _ out.down⟩

def wholeRead (q : State) (i : Local) (raw : Trace) : Bool :=
  q.hidden i || raw.head?.any fun u => decide (readName q.pending i = (u.1,u.2.path))

def guarded {P : Prop} [Decidable P] {Q : Prop} (check : Unit → Option (PLift Q)) :
    Option (PLift (P → Q)) := do
  if h : P then
    let p ← check ()
    return ⟨fun _ => p.down⟩
  else return ⟨fun hp => (h hp).elim⟩

/-- Recover all the shared subplaces at a checked array offset.
    Their order, owner and loan key must agree with the access trace. -/
def sharedInterval (frame : Frame D) (imports : RegisterTypes) (q : State)
    (x a : Local) (off : Nat) (tail : Body) (raw : Trace) :
    Option (Σ after xs, PLift (ShiftUse frame imports q x a off tail raw after xs)) := do
  let (_,⟨_,.share key⟩) :: _ := raw | none
  let [(_,root,pre)] := q.pending | none
  let some ref := q.alias a | none
  let home ← Products.select frame ref.place
  let .array_of elem count := home.child | none
  let start := elementStart pre raw off (layout_for D elem).size
  let len := (raw.takeWhile fun (i,u) => i == root && u.action == .share key).length
  let rest := raw.drop len
  if h : q.placeAlias a = some ref ∧ q.pending = [(a,root,pre)] ∧ root = q.owner ref.root ∧
      home.root = ref.root ∧ home.path = pre ∧ home.child = .array_of elem count ∧
      ref.offset = home.offset ∧ off = start * (layout_for D elem).size ∧ 0 < len ∧
      start + len ≤ count ∧ raw = elementAccesses root pre start len (.share key) ++ rest then
    return ⟨q.prepare x [] nonzeroLink,rest,⟨by
      obtain ⟨alias,pending,owner,r,name,arr,base,delta,pos,limit,events⟩ := h
      refine .share alias pending owner ?_ base delta pos limit events
      rw [← r,← name,← arr]
      exact home.project⟩⟩
  else none

/-- Read the retained length from the new header. The original data,
    length and ordering all come from a single live region. -/
def regionInterval (frame : Frame D) (imports : RegisterTypes) (q : State)
    (x a : Local) (off : Nat) (tail : Body) (raw : Trace) :
    Option (Σ after xs, PLift (ShiftUse frame imports q x a off tail raw after xs)) := do
  let (i,⟨path,act⟩) :: xs := raw | none
  let .seq (.assign h (.construct t 0 [.copy _,.copy len])) rest := tail | none
  let some (.distance _ _ _ (.exact cut)) := q.links len [] | none
  let range ← (show Option (PLift (IntervalPath D imports q i off cut path)) from do
    if whole : path = [.behind] ∧ off = 0 ∧ cut = 0 then return ⟨.inl whole⟩
    let ⟨r,source⟩ ← regionSource imports q i
    let stride := (layout_for D r.element).size
    let lo := off / stride
    if ok : r.data = [(0,0)] ∧ r.length = [(0,1)] ∧
        lo ≤ cut ∧ 0 < stride ∧ off = lo * stride ∧
        (path = [.behind] ∨ (path = [.behind,.right] ∧ r.indexing.covers lo (cut-lo) = true)) then
      return ⟨.inr ⟨r,lo,source.down,ok⟩⟩
    else none)
  if ok : q.live i = true ∧ q.pending = [(a,i,Borrow.Places.field 0)] ∧
      q.links a [] = some (.same i [(0,0)]) ∧
      q.links len [] = some (.distance i [(0,1)] (unsigned_word D.target) (.exact cut)) ∧
      q.hidden len = true ∧ len ≠ x ∧
      tail = .seq (.assign h (.construct t 0 [.copy x,.copy len])) rest ∧
      loan act = true ∧ raw = (i,⟨path,act⟩) :: xs then
    return ⟨q.prepare x [] (advancedLink i [(0,0)] off),xs,⟨by
      obtain ⟨live,pending,addr,gap,hidden,ne,code,mode,events⟩ := ok
      exact .interval live pending addr gap hidden ne range.down code mode events⟩⟩
  else none

def shifted (frame : Frame D) (imports : RegisterTypes) (q : State)
    (x a : Local) (off : Nat) (tail : Body) (raw : Trace) (hs : Homes := []) :
    Option (Σ after xs, PLift (ShiftUse frame imports q x a off tail raw after xs)) := do
  -- A projection from the offset pointer completes a pending place.
  -- Keep its allocation and delay the source event until the final
  -- address, where the projection and the byte range are checked.
  if let .seq (.assign _ (.address_of p)) _ := tail then
    -- A one-past pointer can be a value, never a location for a
    -- nonempty subobject. Only propose a location when it fits.
    if let some part := Footprints.select frame p then
      if part.root == x && (withinAllocation frame imports hs q (frame.locals.length + 1) a
          (off + part.offset + (layout_for D part.ty).size)).isSome then
        match alias : q.placeAlias a, pending : q.pending with
        | some _,[(j,_,_)] =>
          if h : j = a then return ⟨_,_,⟨.derived alias (h ▸ pending)⟩⟩
        | _,_ => pure ()
  -- Prefer the interval witness to merely consuming a shared
  -- access. It remembers the original data pointer and byte shift
  -- needed to prove the next region, including across a back edge.
  if let some part := regionInterval frame imports q x a off tail raw then return part
  match use : q.shiftEvents a raw with
  | some xs =>
    -- A raw-to-non-null conversion can use the extent just proved,
    -- including for a one-past pointer. Forgetting the address here
    -- leaves no authority to access a further field through it.
    let retain := match tail with
      | .seq (.assign y (.address_of (.deref (.copy i) _))) _ =>
        !(i == x && (local_type frame y matches some (.scalar .non_null)))
      | _ => true
    return ⟨_,xs,⟨.value retain use⟩⟩
  | none =>
    if let some part := sharedInterval frame imports q x a off tail raw then return part
    match alias : q.placeAlias a, pending : q.pending with
    | some _,[(j,_,_)] =>
      if h : j = a then return ⟨_,_,⟨.derived alias (h ▸ pending)⟩⟩
      else none
    | _,_ => none

-- A copy into a scratch register may carry a pending read. Its
-- eventual use must still discharge the same logical operand.
def relayCopy (frame : Frame D) {imports : RegisterTypes} {n edge}
    (hs : Homes) (q : State) (raw : Trace) (x y : Local) (tail : Body)
    (resume : (next : State) → Option (PLift (Segment frame imports n edge hs next raw tail))) :
    Option (PLift (Segment frame imports n edge hs q raw (.assign x (.operand (.copy y)) ⨾ tail))) := do
  match src : local_type frame y, pending : q.pending.lookup y with
  | some c,some source =>
    if h : q.pending.lookup x = none ∧ q.hidden y = false ∧ q.live y = true ∧
        local_type frame x = some c ∧ (∀ u ∈ hs, u.2.1 ≠ x) ∧
        (q.live x = false ∨ q.hidden x = true) ∧ (∀ e ∈ raw, e.1 ≠ x) then
      let p ← resume (q.relay x y source)
      return ⟨by
        obtain ⟨clear,visible,live,ty,mem,free,unused⟩ := h
        exact .relay pending clear visible live src ty (keep mem) free unused p.down⟩
    else none
  | _,_ => none

/-- A reported variant constrains the exact protected value. Require
    the base offset and the full referent type before using its tag. -/
def nestedTagCell (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State) (p : Place) :
    Option (Σ chosen, Cell frame imports hs q p chosen) := do
  guard (!imports.nestedTags.isEmpty)
  readOnlyCell frame imports q p fun root name path a d t link rule loc => do
    let view := imports.nestedView a d false t
    guard view.variant.isSome
    let src := q.protectedName imports root name a d path
    return ⟨view.variant,src.1,src.2,t,.protectedCell (.whole link rule loc) (PartOf.refl.weaken (viewSelected view))⟩

/-- A tag can also be read from an explicitly supplied cell view.
    Ordinary loads keep the view's value domain via `readView`. -/
def tagCell (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State) (p : Place) :
    Option (Σ chosen, Cell frame imports hs q p chosen) := do
  if let some c := nestedTagCell frame imports hs q p then return c
  if let some c := cell frame imports hs q p then return ⟨none,c⟩
  if let some v := inputView frame imports q p then
    return ⟨v.cell.variant,v.name,v.path,v.cell.ty,.view (off := 0) v.link v.rule v.member v.loc (PartOf.refl.weaken (viewSelected v.cell))⟩
  if let some v := changing frame imports q p (fun _ x => x.view true) then
    if active : q.filled v.field.key then
      return ⟨some v.field.tag,v.name,v.path,v.field.ty,.protectedCell
        (.guarded (off := 0) v.link v.rule v.member v.selected v.cap active v.loc) (PartOf.refl.weaken (q.payloadDeclared v.field))⟩
  if let some field := changingPart frame imports hs q p then return ⟨none,field⟩
  projectedView frame imports hs q p

/-- Find an initialized word at the tag displacement. Only a checked
    product projection can supply a subrange of an existing view. -/
def wordAt (D : Declarations) (s : Shape) : Nat → (c : Concrete) → (off : Nat) →
    Option (Σ t, PLift (PartOf D c .value off t .value ∧ tagWord D s t = true))
  | 0,_,_ => none
  | fuel+1,c,off => do
    if ok : off = 0 ∧ tagWord D s c = true then
      return ⟨c,⟨by rw [ok.1]; exact ⟨PartOf.refl,ok.2⟩⟩⟩
    guard (off + s.tag.size ≤ (layout_for D c).size)
    let some [fields] := variants_of D c | none
    (List.range fields.length).findSome? fun j => do
      let child ← Products.lookup D c j
      guard (child.offset ≤ off && off + s.tag.size ≤ child.offset + (layout_for D child.child).size)
      let bytes ← child.bytes
      let ⟨t,sub⟩ ← wordAt D s fuel child.child (off-child.offset)
      if step : child.offset + (off-child.offset) = off then
        return ⟨t,⟨by
          have part := bytes.down.trans sub.down.1
          rw [step] at part
          exact ⟨part,sub.down.2⟩⟩⟩
      else none

structure TagSlot (frame : Frame D) (imports : RegisterTypes) (hs : Homes)
    (q : State) (p : Place) (chosen : Option Nat) where
  name : Local
  path : Borrow.Places.Path
  ty : Concrete
  shape : Shape
  checked : TagLayout D ty shape
  source : TagSource frame imports hs q p name path ty shape chosen

def tagSlot (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State) (p : Place) :
    Option (Σ chosen, TagSlot frame imports hs q p chosen) := do
  if let some ⟨chosen,slot⟩ := tagCell frame imports hs q p then
    let ⟨s,tag⟩ ← tagLayout D slot.ty
    return ⟨chosen,slot.name,slot.path,slot.ty,s,tag.down,.cell slot.source⟩
  let part ← Footprints.select frame p
  let ⟨s,tag⟩ ← tagLayout D part.ty
  inputLocation q part fun root offset loc => do
    match link : q.links root [] with
    | some (.captured a d) =>
      if rule : imports.nested a d = none then
        (imports.views d).attach.findSome? fun ⟨view,mem⟩ => do
          let delta := offset + s.tag.start - view.offset
          if h : offset + s.tag.start = view.offset + delta then
            let ⟨_,word⟩ ← wordAt D s (D.limits.max_type_depth+1) view.ty delta
            return ⟨none,part.root,part.path,part.ty,s,tag.down,
              .word link rule mem loc h word.down.1.forget word.down.2⟩
          else none
      else none
    | _ => none

def decisionRead (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (i : Local) (stmt : Statement) (tail : Body) :
    Option (Σ use : Borrow.Places.Path × Borrow.Access,
      PLift (DecisionRead q i use.1 (stmt ⨾ tail) use.2)) := do
  match st : stmt, restEq : tail with
  | .assign x (.variant_at p),.seq (.switch (.copy y) arms) rest =>
    let ⟨_,slot⟩ ← tagSlot frame imports hs q p
    if h : x = y ∧ q.pending = [] ∧ slot.name = i then
      return ⟨(slot.path,.inspect),⟨by rw [st,restEq,← h.1]; exact .tag h.2.1⟩⟩
    else none
  | _,_ =>
    let [(x,_,path)] := q.pending | none
    if h : decisionRegister stmt = some x ∧ q.pending = [(x,i,path)] then
      return ⟨(path,.copy),⟨.scalar h.1 h.2⟩⟩
    else none

def inspectTransfer (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State)
    (stmt : Statement) (tail : Body) (raw : Trace) :
    Option (Σ events, PLift (Expansion frame imports hs q (stmt ⨾ tail) raw events)) := do
  let (i,⟨pre,a⟩) :: xs := raw | none
  if h : (a = .move ∨ a = .destroy) ∧ raw = (i,⟨pre,a⟩) :: xs then
    let ⟨(path,mode),use⟩ ← decisionRead frame imports hs q i stmt tail
    let ok ← cleanup frame imports hs q (i,⟨pre,a⟩)
    if part : pre <+: path ∧ Rattle.Typing.Side.behind ∉ path.drop pre.length then
      return ⟨(i,⟨path,mode⟩) :: raw,⟨by
        rw [h.2]
        exact .observe use.down h.1 ok.down part.1 part.2⟩⟩
    else none
  else none

def observedSite (frame : Frame D) (imports : RegisterTypes) (hs : Homes) (q : State) (p : Place) :
    Option (ObservedSite frame imports hs q p) := do
  if let some home := homeAccess frame hs q p then
    if filled : q.filled home.root then
      if let some ⟨trail,precise⟩ := home.exactPart then
        return ⟨_,_,_,_,_,_,_,trail,.home home.mem filled home.loc,home.part,precise.down⟩
  observedPayload frame imports hs q p

/-- The read and its continuation agree on the exact component that
    the discriminant belongs to. A generic read still supplies the set
    of possible indices if no origin can be retained. -/
def readTag (frame : Frame D) (imports : RegisterTypes) (n : Nat) (edge : Edge)
    (hs : Homes) (q : State) (i : Local) (path : Borrow.Places.Path) (action : Borrow.Access)
    (events : Trace) (x : Local) (p : Place) (tail : Body)
    (resume : (next : State) → (xs : Trace) → (b : Body) →
      Option (PLift (Segment frame imports n edge hs next xs b))) :
    Option (PLift (Segment frame imports n edge hs q ((i,⟨path,action⟩) :: events)
      (.assign x (.variant_at p) ⨾ tail))) := do
    match via : q.viaOwner imports (.assign x (.variant_at p)) ((i,⟨path,action⟩) :: events) (hs.map Prod.fst) with
    | some ys =>
      let step ← resume q ys (.seq (.assign x (.variant_at p)) tail)
      return ⟨.viaOwner via step.down⟩
    | none => pure ()
    let ⟨xs,use⟩ ← tagUse i path action events
    let ⟨chosen,slot⟩ ← tagSlot frame imports hs q p
    let s := slot.shape
    if h : (∀ u ∈ hs, u.2.1 ≠ x) ∧ local_type frame x = some (.scalar (.int .u32)) ∧
        (q.live x = false ∨ q.hidden x = true) ∧ (∀ e ∈ xs, e.1 ≠ x) then
      if let some part := observedSite frame imports hs q p then
        let a := part.root
        let source := q.observedPlace part.name part.path
        let label := (source.map Prod.snd).getD part.path
        if home : source = some (i,label) ∧ part.child = slot.ty ∧
            TagPath path action label s.variants.length part.trail then
          let possible := (List.range s.variants.length).filter (fun k => (q.memory.entry a).admits k part.trail)
          let check := fun k => resume (q.observeTag a x k part.trail) xs tail
          if all : possible.all fun k => (check k).isSome || Encoding.excluded D part.child k then
            return ⟨by
              obtain ⟨fresh,reg,free,hidden⟩ := h
              obtain ⟨selected,res,kind⟩ := home
              refine .observeTag part.site part.precise
                (res.symm ▸ slot.checked) (keep fresh) selected reg free hidden ?_ ?_
              · exact tagAccess use.down kind
              intro k lt known actual
              have ok := List.all_eq_true.mp all k (List.mem_filter.mpr ⟨List.mem_range.mpr lt,known⟩)
              simp only [Bool.or_eq_true] at ok
              rcases ok with next | bad
              · exact (Option.isSome_iff_exists.mp next).choose.down
              · exact (Encoding.excluded_sound bad actual).elim⟩
      match name : q.observedPlace slot.name slot.path with
      | some (r,site) =>
        if ok : r = i ∧ TagPath path action site s.variants.length [] then
          let rest ← resume ((q.prepare x).note x (some (tagValues s.variants.length chosen))) xs tail
          return ⟨by
            obtain ⟨fresh,reg,free,hidden⟩ := h
            exact .tag slot.source slot.checked (keep fresh) (ok.1 ▸ name) reg free hidden
              (tagAccess use.down ok.2) rest.down⟩
        else none
      | none => none
    else none

/-- An inspection names the header and a reborrow names the referent.
    Both must reconstruct the two fields of the named destination. -/
def header (q : State) (x i k j : Local) (tail : Body)
    : (raw : Trace) → Option (Σ d : Local, Σ borrow : Bool, Σ events : Trace, PLift
      (∀ {decls : Declarations} {frame : Frame decls} {imports n edge hs},
       headerTypes frame d i borrow = true →
       Segment frame imports n edge hs q events (.assign x (.extract (.copy i) k j) ⨾ tail) →
       Segment frame imports n edge hs q raw (.assign x (.extract (.copy i) k j) ⨾ tail)))
  | event :: raw => do
    let action := event.2.action
    let (extra,events) := match raw with
      | e@(_,⟨_,.share _⟩) :: rest => ([e],rest)
      | _ => ([],raw)
    let (d,⟨[],.write⟩) :: rest := events | none
    if h : (action = .inspect ∨ action = .header ∨ loan action = true) ∧ k = 0 ∧ q.hidden i = false ∧
        headerAccess (readName q.pending i) action event extra = true ∧
        headerCopy x i d tail j = true ∧ raw = extra ++ (d,⟨[],.write⟩) :: rest then
      return ⟨d,loan action,headerReads (readName q.pending i) ((d,⟨[],.write⟩) :: rest),⟨by
        intro _ _ _ _ _ _ wide
        obtain ⟨mode,rfl,visible,site,parts,eq⟩ := h
        rw [eq]
        exact .observe visible (.header mode wide parts site)⟩⟩
    else none
  | _ => none

/-- Exclude an unreachable instruction only by a value that the
    current state or an explicit entry contract must supply. -/
def impossibleValue (frame : Frame D) (imports : RegisterTypes) (q : State) :
    Option (Σ c, PLift (RequiredValue frame imports q c ∧ ∀ v, HasType D c v → False)) := do
  if let some i := (List.range frame.locals.length).find? fun i =>
      q.live i && (local_type frame i).any (Encoding.empty D 8) then
    let some c ← pure (local_type frame i) | none
    if h : q.live i = true ∧ local_type frame i = some c ∧ Encoding.empty D 8 c = true then
      return ⟨c,⟨⟨.register h.1 h.2.1,fun _ => Encoding.empty_sound h.2.2⟩⟩⟩
  let i ← imports.roots.find? fun i => (imports.fields i).any fun part => Encoding.empty D 8 part.2
  let (off,c) ← (imports.fields i).find? fun part => Encoding.empty D 8 part.2
  if h : ((imports.cellsAt i).any fun u => decide (u = (off,c))) = true ∧
      Encoding.empty D 8 c = true then
    return ⟨c,⟨⟨.cell (i := i) (off := off) (by simpa [List.any_eq_true] using h.1),fun _ => Encoding.empty_sound h.2⟩⟩⟩
  else none

/-- A normal-return guard is a postcondition of the provider. A
    differing tag excludes the continuation only with the actual
    operand typed and its value known on this incoming path. -/
def blockedCall (frame : Frame D) {imports : RegisterTypes} (calls : DirectCalls imports)
    (n : Nat) (edge : Edge) (hs : Homes) (q : State) (raw : Trace) (stmt : Statement) (tail : Body) :
    Option (PLift (Segment frame imports n edge hs q raw (stmt ⨾ tail))) := do
  match form : stmt with
  | .call x (.function id []) ops =>
    match rule : imports.returns ⟨id,[]⟩ with
    | .requiresTag i k =>
      match signature : calls.signature id with
      | some (params,c) =>
        match operand : ops[i]? with
        | some (.copy r) =>
          match link : q.links r [] with
          | some (.variant bits) =>
            let parsed ← parse frame q.live q.hidden q.pending params ops raw
            if h : bits ≠ to_bits .u32 (.pos k) ∧ parsed.rest = [] ∧ local_type frame x = some c then
              return ⟨by
                rw [form,parsed.shape,h.2.1,List.append_nil]
                refine .diverge (calls.declared id _ _ signature) parsed.typed h.2.2 ?_
                intro l vs v facts read _ _ result
                rw [rule] at result
                obtain ⟨t,fs,present⟩ := result
                obtain ⟨w,hw,get⟩ := Layouts.traverse_at read operand
                obtain ⟨_,_,_,value,same⟩ := facts.selected _ _ link
                cases Option.some.inj (hw.symm.trans present)
                cases Option.some.inj (value.symm.trans get)
                exact h.1 same.symm⟩
            else none
          | _ => none
        | _ => none
      | none => none
    | _ => none
  | _ => none

/-- Check an allocation once for both an outer prologue and an
    allocation reached through a nested branch. -/
structure Allocation (frame : Frame D) (imports : RegisterTypes)
    (n : Nat) (hs : Homes) (q : State) (a : Local) (ty : Ty) where
  cell : Concrete
  enter : ∀ {edge : Edge} {resume : Option Nat → State → Trace → Prop} {raw b},
    Segment frame imports n (onLeave resume edge.cycles) ((a,a,cell) :: hs) q raw b →
    (∀ d s xs, resume d s xs → edge.releases a d s xs) →
    Segment frame imports n edge hs q raw (.with_storage a ty b ⨾ .skip)

def allocation (frame : Frame D) (imports : RegisterTypes)
    (n : Nat) (hs : Homes) (q : State) (a : Local) (ty : Ty) :
    Option (Allocation frame imports n hs q a ty) := do
  match res : concrete (context_for frame) ty with
  | none => none
  | some c =>
    if h : (∀ u ∈ hs ++ variantKeys imports.variants, u.2.1 ≠ a ∧ a ≠ u.1) ∧
        q.clearFor a (hs ++ variantKeys imports.variants) = true ∧ n ≤ a ∧ q.live a = false ∧
        q.filled a = false ∧ q.pending = [] ∧ local_type frame a = some (.scalar .non_null) ∧
        (layout_of D c).isSome = true then
      return ⟨c,by
        obtain ⟨fresh,unused,bound,free,empty,clear,dest,layout⟩ := h
        intro edge resume raw b body close
        exact .allocate (keep fun u mem => (fresh u (List.mem_append_left _ mem)).1)
          (fun _ _ _ mem => (fresh _ mem).2) unused bound free empty clear dest res (valid layout) body close⟩
    else none

def Boundary.underStorage (dst : Boundary) (a : Local) : Boundary where
  edge := onLeave (dst.edge.releases a) dst.edge.cycles
  plan := dst.plan
  trackBounds := dst.trackBounds
  transfer _ _ _ _ := none
  leave depth s raw := do
    if h : s.live a = false ∧ s.pending = [] then
      let next ← dst.leave depth (s.release a) raw
      return ⟨h.1,h.2,next.down⟩
    else none

/-- The program counter may enter a scope in the middle of a source
    row. Internal labels consume no event. A source successor supplies
    new events only after the old ones have all been checked. -/
def followJump (frame : Frame D) {imports : RegisterTypes} (calls : DirectCalls imports)
    (n : Nat) (dst : Boundary) (hs : Homes) (q : State) (raw : Trace)
    (cursor : Storage.Linear.Cursor) (known : q.tracing = some cursor) (k : Nat)
    (resume : (s : State) → (ys : Trace) → (b : Body) →
      Option (PLift (Segment frame imports n dst.edge hs s ys b))) :
    Option (PLift (Segment frame imports n dst.edge hs q raw (toBlock cursor.pc k ⨾ .skip))) := do
  match pick : cursor.next.find? (fun j => cursor.arm j == k) with
  | none =>
    -- A scope label can have the same number as a synthetic outcome
    -- row. Only the current successors can advance this cursor. The
    -- ordinary assignment preserves the unfinished row and its exits.
    produce frame calls n dst.trackBounds dst.edge hs q raw (toBlock cursor.pc k) .skip resume
  | some j =>
    match row : cursor.rows j with
    | none => none
    | some (xs,js) =>
      let stmt := toBlock cursor.pc k
      let expr ← inspect frame calls q stmt
      let x := expr.target
      let parsed ← parse frame q.live q.hidden (q.consumed expr.ops) expr.types expr.ops []
      let ⟨options,predict⟩ := prediction frame imports q x stmt expr.ops expr.types
      let before ← drops (frame := frame) (imports := imports) (n := n)
        (edge := dst.edge) (hs := hs) (q := q) (b := stmt ⨾ .skip) raw
      if h : q.pending = [] ∧ k < 2^32 ∧
          q.live cursor.pc = true ∧ q.hidden cursor.pc = true ∧
          q.reusable x = true ∧ local_type frame x = some expr.result ∧
          (∀ u ∈ hs, u.2.1 ≠ x) ∧ (∀ e ∈ xs, e.1 ≠ x) then
        let entered := {q with tracing := some {cursor with next := js}}
        let scratch := entered.prepare x (q.waiting expr.ops) (q.resultLinks stmt) (q.copies stmt parsed.reads)
        let next ← resumeKnown resume x ((scratch.note x options).afterCall stmt) xs .skip
        return ⟨by
          apply before.down
          obtain ⟨clear,fit,live,hidden,free,dest,fresh,unused⟩ := h
          have selected := List.find?_some pick
          have step := TraceStep.advance known (List.mem_of_find?_eq_some pick)
            (eq_of_beq selected) row clear fit live hidden
          have nil := (List.append_eq_nil_iff.mp parsed.shape.symm).1
          simpa only [nil,List.append_nil] using
            (Segment.prepare step expr.typed predict.down parsed.typed dest (keep fresh) free unused next.down)⟩
      else none

/-- A typed pointer store can restore a published field when the
    incoming operand has an independent target publication. The
    provider's permission is checked before parsing the source access. -/
def replacePointer (frame : Frame D) (imports : RegisterTypes) (n : Nat)
    (dst : Edge) (hs : Homes) (q : State) (p : Place) (y : Local) (raw : Trace) (tail : Body)
    (resume : (s : State) → (xs : Trace) → (b : Body) →
      Option (PLift (Segment frame imports n dst hs s xs b))) :
    Option (PLift (Segment frame imports n dst hs q raw (.store p (.copy y) ⨾ tail))) := do
  let part ← Footprints.select frame p
  inputLocation q part fun i off loc => do
    let ⟨_,_,fields,obj⟩ ← slotObject frame imports q i
    let some (t,cap) := fields.lookup off | none
    let c := Concrete.scalar .non_null
    if h : (fields.any fun f => decide (f = (off,t,cap))) = true ∧ part.ty = Concrete.scalar .non_null ∧
        (layout_of D c).isSome = true ∧ checkSpill D (D.limits.max_type_depth + 1) c = true then
      let target ← publishedTarget frame imports q t cap (frame.locals.length+1) y
      let access := q.publishedStore imports i part.root part.path
      let args ← parse frame q.live q.hidden access.1 [c] [.copy y] raw
      let xs := args.rest.tail
      if hit : args.rest = access.2 :: xs then
        let after ← resume q.flush xs tail
        return ⟨by
          rw [args.shape,hit]
          exact .replacePointer obj.down (by simpa [List.any_eq_true] using h.1) (h.2.1 ▸ loc) target.down
            (valid h.2.2.1) (checkSpill_sound h.2.2.2) args.typed after.down⟩
      else none
    else none

/-- Select a publication at its first use. These are alternatives
    for this value, not separate requirements on every call to its
    producer. Never split on the contents of an unrelated register. -/
def exposed (frame : Frame D) (imports : RegisterTypes) (n : Nat)
    (dst : Edge) (hs : Homes) (q : State) (p : Place) (raw : Trace) (code : Body)
    (resume : (s : State) → (xs : Trace) → (b : Body) →
      Option (PLift (Segment frame imports n dst hs s xs b))) :
    Option (PLift (Segment frame imports n dst hs q raw code)) := do
  let part ← Footprints.select frame p
  let i := ((q.alias part.root).map (·.root)).getD part.root
  if !imports.readGraph.isEmpty then
    -- Reading a unique edge preserves the publication for further accesses.
    if code matches .seq (.assign _ (.load _)) _ then
      if (graphRead frame imports hs q p).isSome then none
    if let some ⟨key,src,root⟩ := graphSource frame imports q i then
      match lookup : imports.readGraph.lookup key with
      | some cells =>
        let check := fun cell => resume (q.record i [] (.graph key (some cell) src)) raw code
        if ok : cells ≠ [] ∧ cells.all (fun c => (check c).isSome) = true then
          return ⟨.openGraph root.down lookup ok.1 fun cell mem =>
            (Option.isSome_iff_exists.mp (List.all_eq_true.mp ok.2 cell mem)).choose.down⟩
        else none
      | _ => pure ()
  let ⟨id,path,pub⟩ ← publication q i
  match rule : imports.returns ⟨id,[]⟩, ty : local_type frame i with
  | .alternatives cells cap trail true, some _ =>
    if ok : path = trail ∧ cells ≠ [] then
      let check := fun cell => resume (q.record i [] (.protectedResult cell cap)) raw code
      if all : cells.all (fun c => (check c).isSome) then
        return ⟨.openResult (ok.1 ▸ pub.down) ty rule ok.2 fun cell mem =>
          (Option.isSome_iff_exists.mp (List.all_eq_true.mp all cell mem)).choose.down⟩
      else none
    else none
  | _,_ => none

/-- Check a whole-slot reset before interpreting its address as a loan.
    Both uses of the byte type and the address register must agree. -/
def resetSlot (frame : Frame D) (imports : RegisterTypes) (n : Nat) (dst : Edge)
    (hs : Homes) (q : State) (raw : Trace)
    (resume : (s : State) → (xs : Trace) → (b : Body) →
      Option (PLift (Segment frame imports n dst hs s xs b))) :
    (b : Body) → Option (PLift (Segment frame imports n dst hs q raw b))
  | .seq (.assign x (.address_of (.deref (.copy a) fromTy)))
      (.seq (.store (.deref (.copy y) bytes) (.constant other 0)) tail) => do
    let c ← concrete (context_for frame) fromTy
    let addr ← local_type frame x
    let t := Concrete.maybe_uninit_of c
    if h : y = x ∧ other = bytes ∧
        (hs.any fun u => decide (u = (a,a,c))) = true ∧ q.pending = [] ∧ q.reusable x = true ∧
        (∀ u ∈ hs, u.2.1 ≠ x) ∧ (∀ e ∈ raw, e.1 ≠ x) ∧
        concrete (context_for frame) fromTy = some c ∧ local_type frame x = some addr ∧
        (addr = .scalar .raw_pointer ∨ addr = .scalar .non_null) ∧
        concrete (context_for frame) bytes = some t ∧ (layout_of D t).isSome = true ∧
        (layout_for D t).size = (layout_for D c).size ∧
        (layout_for D t).align = (layout_for D c).align ∧
        checkSpill D (D.limits.max_type_depth + 1) t = true ∧ constantOK frame t bytes 0 = true then
      let p ← resume (q.vacate a x) raw tail
      return ⟨by
        obtain ⟨rfl,rfl,mem,empty,free,reserved,hidden,source,dest,ptr,resolve,layout,size,align,spill,ok⟩ := h
        have input : Transfers.Input frame t (.operand (.constant _ 0)) none :=
          checkInput_sound (fields := noFields D) ok
        cases input with
        | constant eq typed =>
          exact .reset (by simpa [List.any_eq_true] using mem) empty free (keep reserved) hidden
            source dest ptr resolve (valid layout) size align (checkSpill_sound spill) eq typed p.down⟩
    else none
  | _ => none

/-- The remaining search is local to a block. Every jump is checked
    against the chosen invariant even when the target is the same block. -/
def segment (frame : Frame D) {imports : RegisterTypes} (calls : DirectCalls imports)
    (n : Nat) (dst : Boundary) :
    Nat → (hs : Homes) → (q : State) → (raw : Trace) → (b : Body) →
    Option (PLift (Segment frame imports n dst.edge hs q raw b))
  | 0,_,_,_,_ => none
  | fuel+1,hs,q,(i,⟨path,.deinit⟩) :: xs,b => do
    if clear : q.pending = [] then
      let erased ← cleanup frame imports hs q (i,⟨path,.deinit⟩)
      let p ← segment frame calls n dst fuel hs q xs b
      return ⟨.discard erased.down clear p.down⟩
    else none
  | _+1,_,q,raw,.skip => do
    let done ← dst.leave none q raw
    return ⟨.finish done.down⟩
  | _+1,_,q,raw,.seq (.exit k) _ => do
    let done ← dst.leave (some k) q raw
    return ⟨.leave done.down⟩
  | fuel+1,hs,q,raw,.seq (.with_storage a ty b) .skip => do
    let slot ← allocation frame imports n hs q a ty
    let inner := dst.underStorage a
    let p ← segment frame calls n inner fuel ((a,a,slot.cell) :: hs) q raw b
    return ⟨slot.enter (resume := inner.edge.leaves) p.down (fun _ _ _ ok => ok)⟩
  | fuel+1,hs,q,raw,.seq (.block b) tail => do
    let inner := dst.enter fun s ys => segment frame calls n dst fuel hs s ys tail
    let body ← segment frame calls n inner fuel hs q raw b
    return ⟨.scope false _ body.down fun _ _ proof => proof⟩
  | fuel+1,hs,q,raw,.seq (.loop b) tail => do
    -- A source back edge can be infeasible at this call site. Keep
    -- precise facts on the first visit, and abstract only when this
    -- dispatcher actually returns to a candidate header. The visited
    -- arms belong to this loop alone, not its nested storage scopes.
    let candidate := Loops.candidate dst.plan n q raw
    if enabled : dst.edge.cycles = true then
      if let some header := candidate then
        if dst.approached.contains header.arm then
          let r : Loops.Region D := ⟨frame,imports,n,dst.edge,hs,b,dst.plan.nodes,header⟩
          let run : r.Run := fun post check s ys =>
            segment frame calls n (dst.enter (resume := post) check) fuel hs s ys b
          if let some proof := r.prove run enabled q raw tail then return proof
          -- A short finite walk can keep the facts needed to discharge
          -- the exit test when a widened invariant loses them.
          if dst.approached.count header.arm > 1 then return ← none
    let approached := match candidate with
      | none => dst.approached
      | some h => h.arm :: dst.approached
    let inner := dst.enter fun s ys =>
      segment frame calls n {dst with approached} fuel hs s ys (.seq (.loop b) tail)
    let body ← segment frame calls n inner fuel hs q raw b
    return ⟨.scope true _ body.down fun _ _ proof => proof⟩
  | _+1,_,q,[],.seq .unreachable .skip => do
    let ⟨_,v⟩ ← impossibleValue frame imports q
    return ⟨.impossible v.down.1 v.down.2⟩
  | _+1,hs,q,raw,.seq (.abort kind) tail => do
    if h : imports.effects (.abort kind) = true ∧ q.pending = [] then
      if writes : raw.all (fun e => e.2.action == .write) = true then
        return ⟨.abort h.1 h.2 writes⟩
      let before ← drops (frame := frame) (imports := imports) (n := n)
        (edge := dst.edge) (hs := hs) (q := q) (b := .abort kind ⨾ tail) raw
      return ⟨before.down (.abort h.1 h.2 rfl)⟩
    else none
  | fuel+1,hs,q,[],.seq (.call d callee ops)
      (.seq (.assign tag (.variant_of (.copy d1)))
        (.seq (.switch (.copy test) (.arm [1]
          (.seq (.assign x (.extract (.copy d2) 1 0)) normal) (.otherwise unwind))) .skip)) => do
    let ⟨target,inputs,params,status,typed⟩ ← ordinary frame calls q (.call d callee ops)
    let branches ← outcomes dst q.tracing
    let success := branches.success
    let failure := branches.failure
    match ty : local_type frame x with
    | some payload =>
      let rep ← Reports.check D status payload
      let p ← parse frame q.live q.hidden q.pending params inputs success
      let after := (q.put d).prepare tag
      let owned := match callee with
        | .function id [] => (imports.returns ⟨id,[]⟩ matches .storage _ _ [(1,0)] _)
        | _ => false
      let refs := outcomeLinks callee (if owned then some x else none)
      let out ← destination frame hs (after.put x refs) x payload normal imports
      let bound ← bindOutput after x refs normal out.name out.next out.tail p.rest
      let ys := failure.drop p.reads.length
      if h : target = d ∧ d1 = d ∧ test = tag ∧ d2 = d ∧ d ≠ tag ∧ local_type frame d = some status ∧
          local_type frame tag = some (.scalar (.int .u32)) ∧
          (∀ u ∈ hs, u.2.1 ≠ d ∧ u.2.1 ≠ tag ∧ u.2.1 ≠ x) ∧
          failure = p.reads ++ ys then
        let yes ← segment frame calls n branches.normal fuel hs
          ({bound.next with tracing := branches.yes}.afterCall (.call d callee ops)) bound.remaining bound.tail
        let no ← segment frame calls n branches.unwind fuel hs ({after with tracing := branches.no}.afterCall (.call d callee ops)) ys unwind
        return ⟨by
          obtain ⟨rfl,rfl,rfl,rfl,ne,reg,disc,kept,common⟩ := h
          exact .report (owned := owned) typed p.typed rep.down reg disc ty ne
            (keep fun _ mem => (kept _ mem).1) (keep fun _ mem => (kept _ mem).2.1)
            (keep fun _ mem => (kept _ mem).2.2) (by
              rw [← common,← p.shape]
              exact branches.checked)
            (bound.checked out.checked) yes.down no.down⟩
      else none
    | none => none
  | fuel+1,hs,q,raw,.seq (.assign pc (.operand (.constant (.int .u32) k))) .skip => do
    match known : q.tracing with
    | some cursor =>
      if h : cursor.pc = pc then
        let p ← followJump frame calls n dst hs q raw cursor known k (segment frame calls n dst fuel hs)
        return ⟨by rw [← h]; exact p.down⟩
      else none
    | none => pure ()
    if h : local_type frame pc = some (.scalar (.int .u32)) ∧ (∀ u ∈ hs, u.2.1 ≠ pc) ∧
        q.live pc = false ∧ q.pending = [] ∧ k < 2 ^ 32 then
      let next ← dst.transfer none pc k q
      let before ← drops (frame := frame) (imports := imports) (n := n)
        (edge := dst.edge) (hs := hs) (q := q) (b := toBlock pc k ⨾ .skip) raw
      return ⟨before.down (.jump h.1 (keep h.2.1) h.2.2.1 h.2.2.2.1 h.2.2.2.2 next.down)⟩
    else none
  | fuel+1,hs,q,raw,.seq (.cond x yes no) tail => do
    -- A pending field may itself be moved into the decision, or be
    -- inspected before a later transfer. An expansion is usable only
    -- when the continuation accounts for the retained event as well.
    if let some ⟨events,expanded⟩ := inspectTransfer frame imports hs q (.cond x yes no) tail raw then
      if let some proof := segment frame calls n dst fuel hs q events (.seq (.cond x yes no) tail) then
        return ⟨.expand expanded.down proof.down⟩
    let args ← parse frame q.live q.hidden q.pending [.scalar .bool] [x] raw
    let p ← guarded (P := q.allowsBool x true) fun _ =>
      segment frame calls n dst fuel hs (q.tested x true) args.rest (Denotation.append yes tail)
    let r ← guarded (P := q.allowsBool x false) fun _ =>
      segment frame calls n dst fuel hs (q.tested x false) args.rest (Denotation.append no tail)
    return ⟨by rw [args.shape]; exact .branch args.typed p.down r.down⟩
  | fuel+1,hs,q,raw,.seq (.switch (.copy x) arms) tail => do
    if let some ⟨events,expanded⟩ := inspectTransfer frame imports hs q (.switch (.copy x) arms) tail raw then
      if let some proof := segment frame calls n dst fuel hs q events (.seq (.switch (.copy x) arms) tail) then
        return ⟨.expand expanded.down proof.down⟩
    let some (.scalar (.int kind)) := local_type frame x | none
    let args ← parse frame q.live q.hidden q.pending [.scalar (.int kind)] [.copy x] raw
    let p ← selected (P := fun r b => Segment frame imports n dst.edge hs r args.rest
        (Denotation.append b tail))
      (fun r b => segment frame calls n dst fuel hs r args.rest (Denotation.append b tail)) q x arms
    return ⟨by rw [args.shape]; exact .choose args.typed p.down⟩
  | fuel+1,hs,q,(i,⟨path,.header⟩) :: xs,.seq (.assign x (.operand (.copy y))) tail => do
    let name := readName q.pending y
    if h : q.hidden y = false ∧ (i,path) = name ∧ local_type frame x = some (.scalar .raw_pointer) ∧
        local_type frame y = some (.scalar .raw_pointer) then
      let p ← produce frame calls n dst.trackBounds dst.edge hs q (accessEvent name .copy :: xs)
        (.assign x (.operand (.copy y))) tail (segment frame calls n dst fuel hs)
      return ⟨by
        rw [(Prod.mk.inj h.2.1).1,(Prod.mk.inj h.2.1).2]
        exact .observe h.1 (.pointer (.inr rfl) h.2.2.1 (.inl h.2.2.2) (.inl rfl)) p.down⟩
    else none
  | fuel+1,hs,q,(i,⟨path,.inspect⟩) :: xs,.seq (.assign x (.operand (.copy y))) tail => do
    let raw := (i,⟨path,.inspect⟩) :: xs
    match via : q.productRead (.assign x (.operand (.copy y))) raw with
    | some ys =>
      let step ← segment frame calls n dst fuel hs q ys (.seq (.assign x (.operand (.copy y))) tail)
      return ⟨.viaOwner (by rw [State.viaOwner,via]; rfl) step.down⟩
    | none => pure ()
    if let some p := relayCopy frame hs q raw x y tail
        (fun next => segment frame calls n dst fuel hs next raw tail) then return p
    let name := readName q.pending y
    if h : q.hidden y = false ∧ i = name.1 ∧ local_type frame x = some (.scalar .raw_pointer) ∧
        (local_type frame y = some (.scalar .raw_pointer) ∨ local_type frame y = some (.scalar .non_null)) ∧
        (path = name.2 ∨ path = name.2 ++ Borrow.Places.field 0) then
      if held : ((q.pending = [] ∧ name.1 = y ∧ name.2 = []) ∨ q.pending = [(y,name)]) ∧
            q.live y = true ∧ local_type frame y = some (.scalar .non_null) ∧
            (∀ u ∈ hs, u.2.1 ≠ x) ∧ xs = (x,⟨[],.write⟩) :: xs.tail then
        let keepAddress := copyAddress imports y (q.links y [])
        let origin := q.ownerInspection imports y
        if keepAddress || (q.links y []).isNone || (q.links y [] matches some (.graph ..)) ||
            (origin.any fun (a,b,_) => a != b) then
          let links := if keepAddress then addressLink (identityAddress y) else q.inspectedLinks y origin
          if let some p := segment frame calls n dst fuel hs (q.put x links) xs.tail tail then
            return ⟨by
              rw [h.2.1]
              apply Segment.observe h.1 (.pointer (.inl rfl) h.2.2.1 h.2.2.2.1 h.2.2.2.2)
              obtain ⟨source,live,ty,clear,write⟩ := held
              rw [write]
              exact .pointerCopy keepAddress origin (.inr (.inr rfl)) (.inl rfl) source h.1 live ty (.inl h.2.2.1) (keep clear) p.down⟩
      let p ← produce frame calls n dst.trackBounds dst.edge hs q (accessEvent name .copy :: xs)
        (.assign x (.operand (.copy y))) tail (segment frame calls n dst fuel hs)
      return ⟨by
        rw [h.2.1]
        exact .observe h.1 (.pointer (.inl rfl) h.2.2.1 h.2.2.2.1 h.2.2.2.2) p.down⟩
    else none
  | fuel+1,hs,q,(i,⟨path,.inspect⟩) :: xs,
      .seq (.assign x (.intrinsic (.transmute a b) [.copy y])) tail => do
    let name := readName q.pending y
    match fromTy : local_type frame y, toTy : local_type frame x, more : unpackLoan frame name x tail xs with
    | some src,some tgt,some ys =>
      let nz ← Transmutation.retainsAddress frame a b src tgt (.copy y)
      let args ← parse frame q.live q.hidden q.pending [src] [.copy y] (accessEvent name .copy :: ys)
      if h : q.hidden y = false ∧ i = name.1 ∧ path = name.2 ++ Borrow.Places.field 0 ∧
          exposesAddress frame x y = true ∧ (∀ u ∈ hs, u.2.1 ≠ x) ∧
          args.rest = (x,⟨[],.write⟩) :: args.rest.tail then
        let p ← segment frame calls n dst fuel hs (q.put x (nonzeroAt [(0,0)])) args.rest.tail tail
        return ⟨by
          obtain ⟨visible,root,atField,wide,clear,write⟩ := h
          rw [root,atField]
          apply Segment.observe visible (.address wide more)
          rw [args.shape,write]
          refine .value (fact := some [(0,0)]) rfl ?_ args.typed toTy (keep clear) .register p.down
          intro l vs _ read types
          obtain ⟨v,typed,eq,ptr⟩ := nz.down l vs read types
          rw [eq]
          exact .single ⟨typed,by simpa using ptr⟩⟩
      else none
    | _,_,_ => none
  | fuel+1,hs,q,(i,⟨path,.inspect⟩) :: xs,.seq (.assign x (.variant_of (.copy y))) tail => do
    if h : q.hidden y = false ∧ (i,path) = readName q.pending y then
      let p ← produce frame calls n dst.trackBounds dst.edge hs q (accessEvent (readName q.pending y) .copy :: xs)
        (.assign x (.variant_of (.copy y))) tail (segment frame calls n dst fuel hs)
      return ⟨by
        rw [← show accessEvent (readName q.pending y) .inspect = (i,⟨path,.inspect⟩) by rw [← h.2]; rfl]
        exact .observe h.1 .tag p.down⟩
    else none
  | fuel+1,hs,q,raw,.seq (.assign x (.extract (.copy i) k j)) tail => do
    if let some ⟨d,borrow,events,proof⟩ := header q x i k j tail raw then
      if wide : headerTypes frame d i borrow then
        let p ← segment frame calls n dst fuel hs q events (.assign x (.extract (.copy i) k j) ⨾ tail)
        return ⟨proof.down wide p.down⟩
    -- A copied header can be expanded into the two pending fields
    -- consumed by its reconstruction. Charging the first extraction
    -- for the entire copy would leave the metadata unaccounted for.
    let rebuildCopy := match tail,raw with
      | .seq (.assign _ (.extract ..)) (.seq (.assign d _) _),(_,⟨_,.copy⟩) :: _ =>
        k == 0 && !q.hidden i && headerCopy x i d tail j
      | .seq (.assign _ (.construct _ 0 [.copy a,.copy b])) _,(_,⟨_,.copy⟩) :: _ =>
        k == 0 && ((a == x && j == 0 && q.pending.lookup b == some (i,Borrow.Places.field 1)) ||
          (b == x && j == 1 && q.pending.lookup a == some (i,Borrow.Places.field 0)))
      | _,_ => false
    if wholeRead q i raw && !rebuildCopy then
      return ← produce frame calls n dst.trackBounds dst.edge hs q raw (.assign x (.extract (.copy i) k j)) tail
        (segment frame calls n dst fuel hs)
    match src : local_type frame i, dest : local_type frame x with
    | some parent, some child =>
      let f ← payload D q i parent k j child
      if h : q.live i = true ∧ q.hidden i = false ∧
          (∀ u ∈ hs, u.2.1 ≠ x) ∧ q.pending.lookup x = none then
        let borrow := raw.head?.any fun u => u.1 == i && u.2.path == [.behind] && loan u.2.action
        let metadata := borrow && k == 0 && j == 1 && match q.pending with
          | [(a,r,path)] => r == i && path == Borrow.Places.field 0 &&
            q.links a [] == some (.same i [(0,0)])
          | _ => false
        if metadata && (q.links i [(k,j)]).isNone then
          match kind : child with
          | .scalar (.int t) =>
            if unsigned : is_signed t = false then
              let r := [Refinement.lower i [(k,j)] t 0]
              if let some p := segment frame calls n dst fuel hs (q.refined r) raw
                  (.seq (.assign x (.extract (.copy i) k j)) tail) then
                return ⟨by
                  subst child
                  refine .casesLocal [r] h.1 src (fun l v get typed facts _ => unsignedField h.1 f.down unsigned l v get typed facts) ?_
                  intro group mem
                  cases List.mem_singleton.mp mem
                  exact p.down⟩
          | _ => pure ()
        let measured := Ranges.subtracted x tail
        -- Retain existing cell or allocation evidence for a narrower
        -- projection before falling back to the identity of the field.
        let remember := (borrow && k == 0 && j == 0 && (child matches .scalar .raw_pointer) &&
            (q.links i [(k,j)]).isNone) ||
          (metadata && measured) ||
          ((regionSource imports q i).any fun src =>
            src.1.data == [(k,j)] ||
              ((measured && src.1.elementAccess.isSome || !measured && dst.trackBounds) &&
                src.1.length == [(k,j)])) ||
          match tail with
          | .seq (.cond (.copy y) ..) _ => y == x
          | _ => false
        let p ← segment frame calls n dst fuel hs (q.extract i j x k raw remember (isArrayValue parent)) raw tail
        return ⟨by
          obtain ⟨live,visible,fresh,free⟩ := h
          exact .extract live visible src f.down dest (keep fresh) free p.down⟩
      else none
    | _,_ => none
  | fuel+1,hs,q,(i,⟨path,action⟩) :: events,.seq (.assign x (.variant_at p)) tail => do
    if let some proof := exposed frame imports n dst.edge hs q p ((i,⟨path,action⟩) :: events)
        (.seq (.assign x (.variant_at p)) tail) (segment frame calls n dst fuel hs) then return proof
    if let some ⟨steps,proof⟩ := splitMove frame imports n dst.edge hs q (.assign x (.variant_at p))
        p tail ((i,⟨path,action⟩) :: events) then
      if let some work := segment frame calls n dst fuel hs q steps (.seq (.assign x (.variant_at p)) tail) then
        return ⟨proof.down work.down⟩
    if let some ⟨steps,proof⟩ := inspectTransfer frame imports hs q (.assign x (.variant_at p))
        tail ((i,⟨path,action⟩) :: events) then
      if let some step := segment frame calls n dst fuel hs q steps (.seq (.assign x (.variant_at p)) tail) then
        return ⟨.expand proof.down step.down⟩
    readTag frame imports n dst.edge hs q i path action events x p tail (segment frame calls n dst fuel hs)
  | fuel+1,hs,q,raw,.seq (.store place src) tail => do
    if let some proof := exposed frame imports n dst.edge hs q place (raw)
        (.seq (.store place src) tail) (segment frame calls n dst fuel hs) then return proof
    match via : q.viaOwner imports (.store place src) raw (hs.map Prod.fst) with
    | some ys =>
      let step ← segment frame calls n dst fuel hs q ys (.seq (.store place src) tail)
      return ⟨.viaOwner via step.down⟩
    | none => pure ()
    if let some v := changing frame imports q place (fun g _ => g.control []) then
      let access := q.storeAccess v.name v.path
      let cell := v.cell.writable q.filled
      let args ← parse frame q.live q.hidden access.1 [cell.ty] [src] raw
      let xs := args.rest.tail
      let good ← preservesView frame imports q src cell tail
      if h : args.rest = access.2 :: xs ∧ (layout_of D cell.ty).isSome = true ∧
          checkSpill D (D.limits.max_type_depth + 1) cell.ty = true then
        let p ← segment frame calls n dst fuel hs q.flush xs tail
        return ⟨by
          rw [args.shape,h.1]
          exact .writeSelector v.link v.rule v.member v.cap v.loc good.down
            (valid h.2.1) (checkSpill_sound h.2.2) args.typed p.down⟩
      else none
    if let some v := changing frame imports q place (fun _ x => x.view true) then
      let access := q.storeAccess v.name v.path
      let args ← parse frame q.live q.hidden access.1 [v.field.ty] [src] raw
      let xs := args.rest.tail
      let ⟨_,tag⟩ ← tagLayout D v.field.ty
      let .copy x := src | none
      if h : src = .copy x ∧ q.links x [] = some (.variant v.field.tag) ∧ args.rest = access.2 :: xs ∧
          (layout_of D v.field.ty).isSome = true ∧
          checkSpill D (D.limits.max_type_depth + 1) v.field.ty = true then
        let candidates := (constructedFields D q x (D.limits.max_type_depth + 1) v.field.ty []).filterMap
            fun path => do
              let ref ← (q.links x path).map q.snapshot
              guard (ref.fixed hs)
              return (path,ref)
        let fields := if q.records x candidates hs then candidates else []
        let p ← segment frame calls n dst fuel hs (q.setPayload v.field.key v.field.tag fields) xs tail
        return ⟨by
          obtain ⟨eq,link,rest,layout,spill⟩ := h
          rw [args.shape,rest]
          have snapshot : fields = [] ∨ ∃ j, src = .copy j ∧ q.records j fields hs := by
            unfold fields
            split
            next ok => exact .inr ⟨x,eq,ok⟩
            next => exact .inl rfl
          exact .writeVariant v.link v.rule v.member v.selected v.cap
            (.whole snapshot
              (fun _ _ facts read typed => selectedValue link tag.down facts (by rw [eq] at read; exact read) typed)
              (checkSpill_sound spill)) v.loc (valid layout) args.typed p.down⟩
      else none
    if let some v := exactView frame imports q place then
      let access := q.storeAccess v.name v.path
      let args ← parse frame q.live q.hidden access.1 [v.cell.ty] [src] raw
      let xs := args.rest.tail
      let good ← preservesView frame imports q src v.cell tail
      let fact ← storeFact frame q src v.cell
      if h : v.cap = true ∧ args.rest = access.2 :: xs ∧
          (layout_of D v.cell.ty).isSome = true ∧
          checkSpill D (D.limits.max_type_depth + 1) v.cell.ty = true ∧
          v.cell.tags = [] ∧ v.cell.fields = v.cell.fact.toList.map ([],·) then
        let p ← segment frame calls n dst fuel hs q.flush xs tail
        return ⟨by
          rw [args.shape,h.2.1]
          exact .writeView v.source h.1 (good.down.imp_left fun domain l value facts read typed =>
            ⟨typed,domain l value facts read,by simp [h.2.2.2.2.1],
              CellView.recordRoot h.2.2.2.2.2 (fact.down l value facts read)⟩)
            (valid h.2.2.1) (checkSpill_sound h.2.2.2.1) args.typed p.down⟩
      else none
    -- A fused reload may consume the first field of an aggregate move.
    -- Commit only when its continuation accounts for the entire trace.
    match atSource : src, more : tail with
    | .copy y, .seq (.assign j (.address_of p)) (.seq (.assign x (.load (.deref (.copy i) ty))) rest) =>
      if same : i = j then
        if let some step := reload frame imports hs q place y x p raw (some (j,ty)) then
          if let some after := segment frame calls n dst fuel hs step.next step.rest rest then
            return ⟨by rw [atSource,more,same]; exact step.checked after.down⟩
    | .copy y, .seq (.assign x (.load p)) rest =>
      if let some step := reload frame imports hs q place y x p raw then
        if let some after := segment frame calls n dst fuel hs step.next step.rest rest then
          return ⟨by rw [atSource,more]; exact step.checked after.down⟩
    | _,_ => pure ()
    match h : src with
    | .copy y =>
      if let some proof := replacePointer frame imports n dst.edge hs q place y raw tail
          (segment frame calls n dst fuel hs) then
        return ⟨by rw [h]; exact proof.down⟩
    | _ => pure ()
    let slot ← writer frame imports hs q place src
    let access := q.storeAccess slot.name slot.path
    let args ← parse frame q.live q.hidden access.1 [slot.ty] [src] raw
    let xs := args.rest.tail
    if h : args.rest = access.2 :: xs ∧
        (layout_of D slot.ty).isSome = true ∧ checkSpill D (D.limits.max_type_depth + 1) slot.ty = true then
      let p ← segment frame calls n dst fuel hs slot.next xs tail
      return ⟨by
        rw [args.shape,h.1]
        exact slot.checked
          (valid h.2.1) (checkSpill_sound h.2.2).storable args.typed p.down⟩
    else none
  | fuel+1,hs,q,raw,.seq (.assign x (.load place)) tail => do
    if let some proof := exposed frame imports n dst.edge hs q place (raw)
        (.seq (.assign x (.load place)) tail) (segment frame calls n dst fuel hs) then return proof
    match via : q.viaOwner imports (.assign x (.load place)) raw (hs.map Prod.fst) with
    | some ys =>
      let step ← segment frame calls n dst fuel hs q ys (.seq (.assign x (.load place)) tail)
      return ⟨.viaOwner via step.down⟩
    | none => pure ()
    if let some ⟨events,proof⟩ := splitMove frame imports n dst.edge hs q (.assign x (.load place)) place tail raw then
      if let some p := segment frame calls n dst fuel hs q events (.seq (.assign x (.load place)) tail) then
        return ⟨proof.down p.down⟩
    if dst.trackBounds then
      if let some plan := proposeCover frame hs q x place tail then
        let check := fun fields => segment frame calls n dst fuel hs (q.observeFields plan.home fields)
          raw (.seq (.assign x (.load place)) tail)
        if all : plan.groups.all (fun fields => (check fields).isSome) then
          return ⟨by
            refine .casesHome plan.groups plan.placed plan.initialized plan.covers ?_
            intro fields mem
            exact (Option.isSome_iff_exists.mp (List.all_eq_true.mp all fields mem)).choose.down⟩
    if let some v := changing frame imports q place (fun g _ => g.control []) then
      let cell := v.cell.control []
      if h : (∀ u ∈ hs, u.2.1 ≠ x) ∧ q.pending.lookup x = none ∧
          local_type frame x = some cell.ty ∧ (layout_of D cell.ty).isSome = true then
        let check := fun pending xs k =>
          segment frame calls n dst fuel hs (q.readSelector x pending v.cell.guards k
            (v.cell.control [k]).options) xs tail
        match stream : raw with
        | e :: (y,⟨[],.write⟩) :: xs =>
          if direct : y = x ∧ q.pending = [] then
            if let some use := operandUse (loanPointer D cell.ty) false (v.name,v.path) e then
              if all : ∀ k ∈ v.cell.values, (check [] xs k).isSome = true then
                return ⟨by
                  rw [stream,direct.1]
                  exact .readSelector v.link v.rule v.member v.cap v.loc (keep h.1) h.2.1 h.2.2.1 (valid h.2.2.2)
                    (.bind direct.2 (use.down _ _ id)) (fun k known =>
                      (Option.isSome_iff_exists.mp (all k known)).choose.down)⟩
        | _ => pure ()
        if all : ∀ k ∈ v.cell.values,
            (check ((x,v.name,v.path) :: q.pending) raw k).isSome = true then
          return ⟨.readSelector v.link v.rule v.member v.cap v.loc (keep h.1) h.2.1 h.2.2.1
            (valid h.2.2.2) .later (fun k known => (Option.isSome_iff_exists.mp (all k known)).choose.down)⟩
        else none
      else none
    if let some step := loadMetadata frame imports hs q x place raw then
      if let some p := segment frame calls n dst fuel hs step.next step.rest tail then
        return ⟨step.checked p.down⟩
    let step ← load frame imports hs q x place raw tail
    let p ← segment frame calls n dst fuel hs step.next step.rest tail
    return ⟨step.checked p.down⟩
  | fuel+1,hs,q,raw,.seq (.assign x (.intrinsic .offset [.copy a,.copy d])) tail => do
    match delta : q.links d [] with
    | some (.number kind off) =>
      let source ← withinAllocation frame imports hs q (frame.locals.length + 1) a off
      let ⟨after,xs,usage⟩ ← shifted frame imports q x a off tail raw hs
      if h : kind = signed_word D.target ∧
          q.hidden d = true ∧
          local_type frame x = some (.scalar .raw_pointer) ∧ (∀ u ∈ hs, u.2.1 ≠ x) ∧
          q.pending.lookup x = none ∧ (q.live x = false ∨ q.hidden x = true) ∧
          (∀ e ∈ xs, e.1 ≠ x) then
        let p ← segment frame calls n dst fuel hs after xs tail
        return ⟨by
          obtain ⟨rfl,tmp,dest,fresh,free,available,hidden⟩ := h
          exact .shift usage.down source.down delta tmp dest (keep fresh) free available hidden p.down⟩
      else none
    | _ =>
      produce frame calls n dst.trackBounds dst.edge hs q raw
        (.assign x (.intrinsic .offset [.copy a,.copy d])) tail
        (segment frame calls n dst fuel hs)
  | fuel+1,hs,q,raw,.seq (.assign x (.address_of place)) tail => do
    if let some p := resetSlot frame imports n dst.edge hs q raw (segment frame calls n dst fuel hs)
        (.seq (.assign x (.address_of place)) tail) then return p
    if let some proof := exposed frame imports n dst.edge hs q place (raw)
        (.seq (.assign x (.address_of place)) tail) (segment frame calls n dst fuel hs) then return proof
    let code := Body.seq (.assign x (.address_of place)) tail
    if let some ⟨events,proof⟩ := arrayMove frame imports n dst.edge hs q fuel place code raw then
      if let some p := segment frame calls n dst fuel hs q events code then
        return ⟨proof.down p.down⟩
    if let some ⟨events,proof⟩ := splitMove frame imports n dst.edge hs q (.assign x (.address_of place))
        place tail raw then
      if let some p := segment frame calls n dst fuel hs q events code then
        return ⟨proof.down p.down⟩
    match via : q.viaOwner imports (.assign x (.address_of place)) raw (hs.map Prod.fst) with
    | some ys =>
      let step ← segment frame calls n dst fuel hs q ys (.seq (.assign x (.address_of place)) tail)
      return ⟨.viaOwner via step.down⟩
    | none => pure ()
    if let .deref (.copy i) _ := place then
      if let some (.scalar .raw_pointer) := local_type frame i then
        if (local_type frame x matches some (.scalar .raw_pointer)) ||
            (q.hidden i && (q.links i []).any Link.nonNull) then
          -- A raw-pointer copy might instead begin a projection.
          -- Its pending source access must then be carried forward.
          if let some proof := produce frame calls n dst.trackBounds dst.edge hs q raw
              (.assign x (.address_of place)) tail (segment frame calls n dst fuel hs) then
            return proof
    match shape : place with
    | .further (.deref (.copy a) ty) (.copy idx) =>
      if let some (.same i _) := q.links a [] then
        if let some ⟨r,source⟩ := regionSource imports q i then
          if let (some cap,some ⟨path,position⟩) := (r.elementAccess,Ranges.inRegion D q i idx r) then
            match slot : local_type frame a with
            | some _ =>
              let xs := raw.drop (q.indexReads place).length
              if ok : r.elementAccess = some cap ∧ q.links a [] = some (.same i r.data) ∧
                  q.pending = [(a,i,Borrow.Places.field 0)] ∧ q.pending.lookup x = none ∧
                  concrete (context_for frame) ty = some r.element ∧ (layout_of D r.element).isSome = true ∧
                  local_type frame x = some (.scalar .non_null) ∧ (∀ u ∈ hs, u.2.1 ≠ x) ∧
                  raw = q.indexReads place ++ xs then
                let next := q.cursor x i r (unsigned_word D.target) (layout_for D r.element).size path
                  (q.regionPosition i idx r)
                let p ← segment frame calls n dst fuel hs next xs tail
                return ⟨by
                  obtain ⟨each,link,pending,free,res,lay,dest,fresh,eq⟩ := ok
                  rw [eq,shape]
                  exact .cursor source.down each link position.down pending free slot res
                    (valid lay) dest (keep fresh) p.down⟩
            | none => pure ()
    | _ => pure ()
    if let .element_of _ (.copy index) := place then
      if (Results.fixed q index).isNone then
        match domain : q.possible index with
        | some vs =>
          let check := fun v => segment frame calls n dst fuel hs (q.note index (some [v]))
            raw (.seq (.assign x (.address_of place)) tail)
          if all : vs.all fun v => (check v).isSome then
            return ⟨.alternatives domain fun v mem =>
              (Option.isSome_iff_exists.mp (List.all_eq_true.mp all v mem)).choose.down⟩
          else none
        | none => pure ()
    let events := raw.drop (q.indexReads place).length
    if pre : raw = q.indexReads place ++ events then
      let (i,path) ← addressName frame hs q place events imports (addressSuffix x tail)
      let ⟨ref,resolved⟩ ← address frame imports hs q place i path
      match ty : local_type frame x with
      | some c =>
        if h : ∀ u ∈ hs, u.2.1 ≠ x then
          if clear : q.canBorrow place i path = true then
            let ⟨label,name⟩ := loanName frame imports hs q i path events
            if let some args := issueArgs frame (hs.map Prod.fst) q ref place label.1 label.2 c events then
              let out ← destination frame hs (q.issue x ref label.1 label.2 args.action) x c tail
              if dest : out.name = args.dest then
                let p ← segment frame calls n dst fuel hs out.next args.rest out.tail
                return ⟨by
                  rw [pre,args.shape,← dest]
                  exact .borrow resolved.down name.down args.checked clear ty (keep h) out.checked p.down⟩
          if fresh : q.pending.lookup x = none ∧ (c = .scalar .non_null ∨ c = .scalar .raw_pointer) then
            let label := q.publishedPath imports i path
            let p ← segment frame calls n dst fuel hs (q.hold i label x ref place) events tail
            return ⟨by rw [pre]; exact .address resolved.down (.inr rfl) fresh.1 ty fresh.2 (keep h) p.down⟩
          else none
        else none
      | none => none
    else none
  | fuel+1,hs,q,raw,.seq (.assign x (.operand (.copy y))) tail => do
    match via : q.viaOwner imports (.assign x (.operand (.copy y))) raw (hs.map Prod.fst) with
    | some ys =>
      let step ← segment frame calls n dst fuel hs q ys (.seq (.assign x (.operand (.copy y))) tail)
      return ⟨.viaOwner via step.down⟩
    | none => pure ()
    if let (i,⟨[],a⟩) :: (j,⟨[],.write⟩) :: xs := raw then
      if h : i = y ∧ j = x ∧ (a = .copy ∨ a = .move) ∧ q.pending = [] ∧
          q.hidden y = false ∧ q.live y = true ∧
          local_type frame y = some (.scalar .non_null) ∧
          (local_type frame x = some (.scalar .raw_pointer) ∨ local_type frame x = some (.scalar .non_null)) ∧
          (∀ u ∈ hs, u.2.1 ≠ x) ∧
          raw = (i,⟨[],a⟩) :: (j,⟨[],.write⟩) :: xs then
        let identity := q.original y && imports.roots.contains y && Footprints.owned imports y
        if (q.links y []).isNone && (identity || decide (local_type frame x = some (.scalar .raw_pointer))) then
          let link := if identity then addressLink (identityAddress y) else erasedLink none
          if let some p := segment frame calls n dst fuel hs (q.put x link) xs tail then
            return ⟨by
              obtain ⟨rfl,rfl,action,clear,visible,live,ty,dest,fresh,rfl⟩ := h
              exact .pointerCopy identity none (.inl rfl) action (.inl ⟨clear,rfl,rfl⟩) visible live ty dest (keep fresh) p.down⟩
    if (q.pending.lookup y).isSome then
      if let some p := relayCopy frame hs q raw x y tail
          (fun next => segment frame calls n dst fuel hs next raw tail) then return p
    produce frame calls n dst.trackBounds dst.edge hs q raw (.assign x (.operand (.copy y))) tail
      (segment frame calls n dst fuel hs)
  | _+1,_,q,raw,.seq (.return op) .skip => do
    let args ← parse frame q.live q.hidden q.pending [frame.result] [op] raw
    if h : args.rest = [] ∧ q.finished = true then
      return ⟨by
        rw [args.shape,h.1,List.append_nil]
        exact .ret h.2 args.typed⟩
    else none
  | fuel+1,hs,q,(i,⟨path,.write⟩) :: xs,
      .seq (.assign x (.construct ty k [op])) (.seq (.store p (.copy y)) tail) => do
    let stmt := Statement.assign x (.construct ty k [op])
    let rest := Statement.store p (.copy y) ⨾ tail
    if let some part := Footprints.select frame p then
      if h : x = y ∧ part.root = i ∧
          path = part.path ++ (List.replicate k .right ++ Borrow.Places.field 0) ∧
          concrete (context_for frame) ty = some part.ty ∧ singlePayload D part.ty k = true then
        let step ← produce frame calls n dst.trackBounds dst.edge hs q ((i,⟨part.path,.write⟩) :: xs)
          stmt rest (segment frame calls n dst fuel hs)
        return ⟨by
          obtain ⟨rfl,root,rfl,eq,wrap⟩ := h
          exact .payloadWrite (root ▸ part.projection) eq wrap step.down⟩
    produce frame calls n dst.trackBounds dst.edge hs q ((i,⟨path,.write⟩) :: xs)
      stmt rest (segment frame calls n dst fuel hs)
  | fuel+1,hs,q,raw,.seq stmt rest => do
    if let some ⟨events,proof⟩ := rebuild frame imports hs q stmt rest raw then
      let step ← produce frame calls n dst.trackBounds dst.edge hs q events stmt rest
        (segment frame calls n dst fuel hs)
      return ⟨.expand proof.down step.down⟩
    if stmt matches .assign _ (.intrinsic (.transmute ..) _) then
      match via : q.viaOwner imports stmt raw (hs.map Prod.fst) with
      | some ys =>
        let step ← segment frame calls n dst fuel hs q ys (.seq stmt rest)
        return ⟨.viaOwner via step.down⟩
      | none => pure ()
    match via : q.productRead stmt raw with
    | some ys =>
      let step ← segment frame calls n dst fuel hs q ys (.seq stmt rest)
      return ⟨.viaOwner (by rw [State.viaOwner,via]; rfl) step.down⟩
    | none => pure ()
    match stream : raw with
    | e :: xs =>
      match selected : q.activation stmt e with
      | some x =>
        let p ← segment frame calls n dst fuel hs (q.activate x) xs (.seq stmt rest)
        return ⟨by rw [stream]; exact .activate selected p.down⟩
      | none => pure ()
    | [] => pure ()
    if let some closed := blockedCall frame calls n dst.edge hs q raw stmt rest then return closed
    produce frame calls n dst.trackBounds dst.edge hs q raw stmt rest (segment frame calls n dst fuel hs)

/-- Search over syntax consumes fuel on each instruction. A successful
    result carries a derivation on the exact linked body and source row. -/
def programAt (frame : Frame D) {imports : RegisterTypes} (calls : DirectCalls imports) (n : Nat)
    (plan : Loops.Plan) :
    Nat → (hs : Homes) → (q : State) → (raw : Trace) → (b : Body) →
    Option (PLift (Storage.Linear.Segment frame imports n (closedEdge plan.enabled) hs q raw b))
  | 0,_,_,_,_ => none
  | fuel+1,hs,q,raw,.seq (.with_storage a ty b) .skip => do
    let slot ← allocation frame imports n hs q a ty
    let p ← programAt frame calls n plan fuel ((a,a,slot.cell) :: hs) q raw b
    return ⟨slot.enter (resume := terminal.leaves) p.down (fun _ _ _ h => False.elim h)⟩
  | fuel+1,hs,q,raw,.seq (.store (.deref (.copy a) ty) (.copy i)) tail => do
    match res : concrete (context_for frame) ty with
    | none => none
    | some c =>
      if h : (hs.any fun u => decide (u = (a,a,c))) = true ∧
          i < n ∧ q.live i = true ∧ q.filled a = false ∧ q.pending = [] ∧
          local_type frame i = some c ∧ (layout_of D c).isSome = true ∧
          checkSpill D (D.limits.max_type_depth + 1) c = true then
        let p ← programAt frame calls n plan fuel hs (q.spill a i) raw tail
        return ⟨by
          obtain ⟨mem,bound,alive,empty,clear,dest,layout,can⟩ := h
          exact .spill (by simpa [List.any_eq_true] using mem) bound alive empty clear dest
            res (valid layout) (checkSpill_sound can).storable p.down⟩
      else segment frame calls n (.closedWith plan) (fuel+1) hs q raw (.store (.deref (.copy a) ty) (.copy i) ⨾ tail)
  | fuel+1,hs,q,raw,b => segment frame calls n (.closedWith plan) (fuel+1) hs q raw b

def programWith (frame : Frame D) {imports : RegisterTypes} (calls : DirectCalls imports) (n : Nat)
    (plan : Loops.Plan) (fuel : Nat) (hs : Homes) (q : State) (raw : Trace) (b : Body) :
    Option (PLift (Storage.Linear.Program frame imports n hs q raw b plan.enabled)) :=
  programAt frame calls n plan fuel hs (q.begin plan.enabled) raw b

abbrev program (frame : Frame D) {imports : RegisterTypes} (calls : DirectCalls imports) (n : Nat) :=
  programWith frame calls n {}

/-- Collapse a terminal row or a choice of terminal rows. Require
    agreement on every event, including access paths and read modes. -/
def trace (rows : Rust.Borrow.Places.Graph Rust.Borrow.Places.Event) : Option Trace := do
  let (xs,js) ← rows 0
  match js with
  | [] => return xs
  | j :: rest =>
    let (ys,[]) ← rows j | none
    if rest.all fun k => decide (rows k = some (ys,[])) then some (xs ++ ys) else none

theorem trace_sound {rows xs} (ok : trace rows = some xs) : SameTrace rows 0 xs := by
  unfold trace at ok
  cases entry : rows 0 with
  | none => simp [entry] at ok
  | some pair =>
    obtain ⟨raw,_|⟨j,rest⟩⟩ := pair
    · simp [entry] at ok
      exact ok ▸ .last entry
    cases first : rows j with
    | none => simp [entry,first] at ok
    | some pair =>
      obtain ⟨ys,_|⟨k,more⟩⟩ := pair
      · simp [entry,first] at ok
        obtain ⟨all,rfl⟩ := ok
        refine .split entry (by simp) ?_
        intro k mem
        rcases List.mem_cons.mp mem with rfl | h
        · exact .last first
        · exact .last (all k h)
      · simp [entry,first] at ok

/-- A nested dispatcher contains an allocation arm that neither a
    common trace nor a loop with fixed homes can describe. The
    certificate follows finite paths through the actual loop syntax. -/
def allocates : Arms → Bool
  | .otherwise (.seq (.with_storage ..) _) | .arm _ (.seq (.with_storage ..) _) _ => true
  | .arm _ _ rest => allocates rest
  | .otherwise _ => false

structure Execution (frame : Frame D) (s : Source) (f : Language.Function)
    (imports : RegisterTypes) (entry : State := start f.parameters.length) where
  cursor : Option Storage.Linear.Cursor
  events : Trace
  cycles : Bool
  initial : InitialTrace s f cursor events cycles
  body : Storage.Linear.Program frame imports f.parameters.length []
    {entry with tracing := cursor} events f.body cycles

/-- Estimate the cost of a path derivation by counting reachable row
    visits, including repeated visits through different predecessors.
    This only schedules proof search. Every visit in the certificate
    still checks the real instructions and their source events. -/
def fitsTraversal (rows : Borrow.Places.Graph Borrow.Places.Event) :
    Nat → List (Nat × List Nat) → Bool
  | _,[] => true
  | 0,_ => false
  | fuel+1,(i,ancestors) :: rest =>
    !ancestors.contains i &&
      match rows i with
      | none => false
      | some (_,next) =>
        fitsTraversal rows fuel ((next.map (·,i :: ancestors)) ++ rest)

def scopedDispatch (frame : Frame D) (s : Source) (f : Language.Function)
    {imports : RegisterTypes} (calls : DirectCalls imports) (finite := false)
    (entry : State := start f.parameters.length) :
    Option (Execution frame s f imports entry) := do
  match syntaxEq : Storage.dispatchBody f.body with
  | .seq (.assign x (.operand (.constant (.int .u32) 0)))
      (.seq (.loop (.seq (.switch (.copy pc) arms) .skip)) .skip) =>
    if finite then
      guard (!allocates arms && fitsTraversal (s.accesses f) 512 [(0,[])])
    else guard (allocates arms)
    match row : s.accesses f 0 with
    | none => none
    | some (xs,js) =>
      if h : x = pc ∧ f.parameters.length ≤ pc ∧ s.arm 0 = 0 then
        let cursor := some (Storage.Linear.Cursor.mk pc (s.accesses f) s.arm js)
        let budget := frame.locals.length * 4 + xs.length * 3 + 12
        let plan := Loops.plan s f budget
        let p ← programWith frame calls f.parameters.length plan
          budget []
          {entry with tracing := cursor} xs f.body
        return ⟨cursor,xs,plan.enabled,.dispatch (arms := arms)
          (by rw [syntaxEq,h.1]; rfl) h.2.1 h.2.2 row Loops.plan_cycle,p.down⟩
      else none
  | _ => none

def certificate (frame : Frame D) (s : Source) (f : Language.Function)
    {imports : RegisterTypes} (calls : DirectCalls imports)
    (entry : State := start f.parameters.length) :
    Option (Execution frame s f imports entry) := do
  match path : trace (s.accesses f) with
  | some xs =>
    if let some p := program frame calls f.parameters.length
        (frame.locals.length * 2 + xs.length * 3 + 2) [] {entry with tracing := none} xs f.body then
      return ⟨none,xs,false,.flat (trace_sound path),p.down⟩
  | none => pure ()
  scopedDispatch frame s f calls false entry

def check (frame : Frame D) (s : Source) (f : Language.Function)
    (imports : RegisterTypes := .empty) (calls : DirectCalls imports := .none _) : Bool :=
  (certificate frame s f calls).isSome

theorem verified {s f inputs} (entry : DirectEntry inputs) (boundary : inputs.EntryMatches F s f)
    {calls : DirectCalls inputs.args} (ok : check F s f inputs.args calls) :
    WellTyped F s f inputs := by
  obtain ⟨proof,_⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨boundary,.linear entry proof.initial proof.body⟩

theorem sound {s f} (ok : check F s f) : WellTyped F s f .values :=
  verified .values trivial (calls := .none _) ok

theorem withImports {s f imports} {calls : DirectCalls imports}
    (ok : holdersMatch F s f imports && check F s f imports calls) :
    WellTyped F s f (.registers imports) := by
  rw [Bool.and_eq_true] at ok
  obtain ⟨matched,body⟩ := ok
  exact verified (.registers imports) (holdersMatch_sound matched) (calls := calls) body

/-- A fallback for acyclic dispatch when different incoming paths
    retain different facts. The frame and entry requirements are the
    same as for a linear derivation. -/
def finite (frame : Frame D) (s : Source) (f : Language.Function)
    {imports : RegisterTypes} (calls : DirectCalls imports) :=
  holdersMatch frame s f imports && (scopedDispatch frame s f calls true).isSome

theorem finite_sound {s f imports} {calls : DirectCalls imports}
    (ok : finite F s f calls) : WellTyped F s f (.registers imports) := by
  obtain ⟨matched,body⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨proof,_⟩ := Option.isSome_iff_exists.mp body
  exact ⟨holdersMatch_sound matched,.linear (.registers imports) proof.initial proof.body⟩

end Rust.Coverage.Linear
