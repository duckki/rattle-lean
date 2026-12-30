-- Local: Resolve the layout of a fixed Rattle place after substituting type arguments.
module

public import Rust.Proofs.Coverage.Substitution
public import Rust.Proofs.Coverage.Control

@[expose] public section
namespace Rust.Coverage.Symbolic.Positions
open Rattle Rattle.Language Rattle.Sep.Statements
open Rust.Borrow.Places Rust.References

variable {D : Declarations} {F : Frame D} {f : Language.Function}

/-- The path depends only on the field numbers. Its byte offset and the
    concrete type of the selected field may vary with the substitution. -/
def name : Place → Option (Local × Ty × Path)
  | .deref (.copy i) t => some (i,t,[])
  | .field_of p k j => do
    let (i,t,path) ← name p
    return (i,t,path ++ (List.replicate k Rattle.Typing.Side.right ++ field j))
  | _ => none

/-- Check the binder of the selected type symbolically. Equal layout
    in a particular instantiation cannot identify distinct parameters. -/
def result (D : Declarations) (g : Generics) : Place → Option Ty
  | .deref (.copy _) t => some t
  | .field_of p k j => do
    let vs ← variants D g (← result D g p)
    let ts ← vs[k]?
    ts[j]?
  | _ => none

/-- For a load the selected type must agree with the destination.
    Address formation only needs the location. -/
abbrev Request := Place × Option Local

/-- Only a declared stack home can use a spill to justify a load.
    A dereference through a reference register needs its own evidence. -/
def allocated (a : Local) (ty : Ty) : Body → Bool
  | .seq (.with_storage i t b) rest =>
    decide (i = a ∧ ty = t) || allocated a ty b || allocated a ty rest
  | .seq _ rest => allocated a ty rest
  | .skip => false

/-- A scratch address can hide a stack read from the layout checker.
    Recover the actual projected place when the next instruction reads
    through that address. Literal indices propose a field, whose index
    must still agree with the value in the register during replay. -/
def through (f : Language.Function) (st : Statement) (tail : Body) : Option Request := do
  let (p,tmp,rest) ← match st,tail with
    | .assign i (.operand (.constant .usize j)),
        .seq (.assign y (.address_of (.element_of base (.copy idx)))) rest => do
      guard (i == idx)
      pure (.field_of base 0 j,y,rest)
    | .assign y (.address_of p),rest => some (p,y,rest)
    | _,_ => none
  let .seq (.assign x (.load (.deref (.copy y) t))) _ := rest | none
  guard (tmp == y && (local_types f)[x]? == some t)
  let (a,ty,_) ← name p
  guard (a ≥ f.parameters.length && allocated a ty f.body)
  return (p,some x)

mutual
def sites (f : Language.Function) : Body → List Request
  | .skip => []
  | .seq st tail => (through f st tail).toList ++ (match st with
    | .with_storage _ _ b | .block b | .loop b => sites f b
    | .cond _ b c => sites f b ++ sites f c
    | .switch _ arms => armSites f arms
    | .assign _ (.address_of p) => [(p,none)]
    | .assign x (.load p) => [(p,some x)]
    | _ => []) ++ sites f tail

def armSites (f : Language.Function) : Arms → List Request
  | .otherwise b => sites f b
  | .arm _ b next => sites f b ++ armSites f next
end

def uses (f : Language.Function) : List Request := sites f f.body

/-- A write through an argument requires a full share of the selected
    field. Compute the footprint from the substituted projection, never
    from the size of the value being written. -/
def stores (D : Declarations) (f : Language.Function) : List (Place × Local × Path × Ty) :=
  Footprints.gather (fun stmt => match stmt with
    | .store p _ =>
      match name p, result D f.generics p with
      | some (i,_,path), some t =>
        if i < f.parameters.length then [(p,i,.behind :: path,t)] else []
      | _,_ => []
    | _ => []) f.body

/-- Loads and stores require the exact cell. Taking an address only
    needs a representable displacement. A single field at the furthest
    requested address suffices when the mandatory cells do not already
    bound it. The footprint still checks exclusive cells for overlap. -/
def fields (frame : Frame D) (f : Language.Function) (i : Local) :=
  let (loads,addresses) := (uses f).partition fun x => x.2.isSome
  let required := (loads.map Prod.fst ++ (stores D f).map Prod.fst).flatMap
    (Footprints.request frame)
  let required := required ++
    Footprints.spilledViews f.body (List.range f.parameters.length) required
  let requests : Footprints.Requests := addresses.flatMap fun (x : Request) => Footprints.request frame x.1
  let requests := requests ++ Footprints.spilledViews f.body (List.range f.parameters.length) requests
  let far := requests.foldl (fun (best : Option (Nat × Concrete)) (x : Local × Nat × Concrete) =>
    if x.1 == i && best.all (fun (b : Nat × Concrete) => decide (b.1 < x.2.1)) then some x.2 else best) none
  let cells := Footprints.fields D required i
  match far with
  | none => cells
  | some far =>
    if Storage.Linear.coversOffset cells far.1 then cells
    else Footprints.fields D ((i,far) :: required) i

def available (cells : List (Nat × Concrete)) (read : Option Local) (off : Nat) (c : Concrete) :=
  if read.isSome then cells.any fun u => decide (u = (off,c))
  else Storage.Linear.coversOffset cells off

def storeCheck (frame : Frame D) (f : Language.Function) (req : Place × Local × Path × Ty) :=
  let (p,i,path,t) := req
  (Footprints.select frame p).any fun (part : Footprints.Selection frame p) =>
    decide (part.root = i) && decide (part.path = path) && decide (part.ty = resolve frame t) &&
    (fields frame f i).any (fun cell => decide (cell = (part.offset,part.ty))) &&
    (layout_of D part.ty).isSome && checkSpill D (D.limits.max_type_depth + 1) part.ty

theorem stored {p i path t} (ok : storeCheck F f (p,i,path,t)) :
    ∃ off, Projection F i p path (resolve F t) off ∧
      (off,resolve F t) ∈ fields F f i ∧ HasLayout D (resolve F t) ∧ Storable D (resolve F t) := by
  simp only [storeCheck,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    List.any_eq_true,exists_eq_right] at ok
  obtain ⟨part,_,⟨⟨⟨⟨⟨root,whereAt⟩,ty⟩,mem⟩,layout⟩,spill⟩⟩ := ok
  rw [← ty]
  exact ⟨part.offset,by rw [← root,← whereAt]; exact part.projection,mem,Linear.valid layout,
    (checkSpill_sound spill).storable⟩

open Rust.Storage
open Rust.Storage.Linear (Trail TagLayout)

/-- A projection through nested sums needs a separate tag for each
    enclosing payload. Each trail starts at the same resident value. -/
abbrev Tag := Trail × Nat

def requiredTags (D : Declarations) (g : Generics) : Place → List Tag
  | .field_of p k _ =>
    let outer := requiredTags D g p
    match (result D g p).bind (variants D g), Control.componentPath p with
    | some [_],_ => outer
    | some _,some (_,trail) => (trail,k) :: outer
    | _,_ => outer
  | _ => []

def allows (tags : List Tag) (o : Origin) :=
  tags.all fun site => decide (site ∈ o.observations)

def origin : List Tag → Origin
  | [] => .value
  | tags => .tags tags

theorem permits {tags : List Tag} {o : Origin} (known : allows tags o) :
    o.Implies (origin tags) := by
  cases tags with
  | nil => exact fun _ _ _ => trivial
  | cons site rest =>
    intro base v old t mem
    exact Origin.observed old t (of_decide_eq_true (List.all_eq_true.mp known _ mem))

/-- An exact projection of a discriminant within an allocated home.
    The byte offset, child type and layout can vary by instantiation. -/
structure TagSite where
  place : Place
  home : Local
  parent : Ty
  path : Path
  trail : Trail
  count : Nat
  required : List Tag
deriving DecidableEq

def tagSite (D : Declarations) (f : Language.Function) (p : Place) : Option TagSite := do
  let (a,t,path) ← name p
  guard (allocated a t f.body)
  let (_,trail) ← Control.componentPath p
  let vs ← variants D f.generics (← result D f.generics p)
  return ⟨p,a,t,path,trail,vs.length,requiredTags D f.generics p⟩

def TagSite.Valid (r : TagSite) (frame : Frame D) : Prop :=
  ∃ off c shape, Projection frame r.home r.place (.behind :: r.path) c off ∧
    ExactPartFrom D (resolve frame r.parent) (origin r.required) off c r.trail ∧
    TagLayout D c shape ∧ shape.variants.length = r.count ∧
    (r.required = [] → Storage.Linear.Component D (resolve frame r.parent) r.path)

def TagSite.certify (r : TagSite) (frame : Frame D) : Option (PLift (r.Valid frame)) := do
  let part ← Products.readable frame (fun _ => origin r.required) r.place
  let ⟨trail,precise⟩ ← part.exactPart
  let ⟨s,layout⟩ ← Linear.tagLayout D part.child
  let comp := Linear.component D r.path.length (resolve frame r.parent) r.path
  if h : part.root = r.home ∧ part.parent = resolve frame r.parent ∧
      part.path = r.path ∧ trail = r.trail ∧ s.variants.length = r.count ∧
      (r.required = [] → comp.isSome = true) then
    return ⟨part.offset,part.child,s,by rw [← h.1,← h.2.2.1]; exact part.project,
      by rw [← h.2.1,← h.2.2.2.1]; exact precise.down,layout.down,h.2.2.2.2.1,
      fun plain => (Option.isSome_iff_exists.mp (h.2.2.2.2.2 plain)).choose.down⟩
  else none

/-- A readable byte range can depend on the substitution but its
    Rattle place, source path and destination register cannot. -/
def StackRead (frame : Frame D) (p : Place) (x i : Local) (t : Ty) (path : Path)
    (tag : List Tag) : Prop :=
  ∃ off c, Projection frame i p (.behind :: path) c off ∧
    PartOf D (resolve frame t) (origin tag) off c .value ∧
    local_type frame x = some c ∧ (layout_of D c).isSome = true ∧
    (tag = [] → ∀ trail, Linear.homePath p = some (i,trail) →
      ExactPart D (resolve frame t) off c trail)

def stackRead (frame : Frame D) (p : Place) (x i : Local) (t : Ty) (path : Path)
    (tag : List Tag) : Option (PLift (StackRead frame p x i t path tag)) := do
  if plain : tag = [] then
    let slot ← Products.select frame p
    if h : slot.root = i ∧ slot.parent = resolve frame t ∧ slot.path = path ∧
        local_type frame x = some slot.child ∧ (layout_of D slot.child).isSome = true ∧
        Linear.homePath p = some (i,slot.trail) then
      return ⟨slot.offset,slot.child,by rw [← h.1,← h.2.2.1]; exact slot.project,
        by rw [← h.2.1,plain]; exact slot.part,h.2.2.2.1,h.2.2.2.2.1,by
          intro _ trail get
          obtain rfl := (Prod.mk.inj (Option.some.inj (get.symm.trans h.2.2.2.2.2))).2
          rw [← h.2.1]
          exact slot.exactPart⟩
    else none
  else
    let slot ← Products.readable frame (fun _ => origin tag) p
    if h : slot.root = i ∧ slot.parent = resolve frame t ∧ slot.path = path ∧
        local_type frame x = some slot.child ∧ (layout_of D slot.child).isSome = true then
      return ⟨slot.offset,slot.child,by rw [← h.1,← h.2.2.1]; exact slot.project,
        by rw [← h.2.1]; exact slot.part,h.2.2.2.1,h.2.2.2.2,fun h => (plain h).elim⟩
    else none

theorem readable {p x i t path tag o} (read : StackRead F p x i t path tag)
    (known : allows tag o) :
    ∃ off c, Projection F i p (.behind :: path) c off ∧
      PartOf D (resolve F t) o off c .value ∧
      local_type F x = some c ∧ (layout_of D c).isSome = true := by
  obtain ⟨off,c,proj,part,ty,ok,_⟩ := read
  refine ⟨off,c,proj,?_,ty,ok⟩
  exact part.weaken (permits known)

/-- A syntactic reload suggests an input footprint. The storage proof
    must separately recover the alias and show the root is unchanged. -/
def reloaded (f : Language.Function) (i : Local) : Option Local :=
  ((Footprints.spilledPointers f.body (List.range f.parameters.length)).lookup i).map Prod.fst

/-- The address of a field can be formed through a reloaded input.
    A request at the spill's register still needs the original input's
    footprint. The live equality with that input is checked at use. -/
def holder (f : Language.Function) (i : Local) : Option Local :=
  if i < f.parameters.length then some i else reloaded f i

def reloadCheck (frame : Frame D) (f : Language.Function) (p : Place)
    (i root x : Local) (path : Path) :=
  (Footprints.select frame p).any fun part =>
    decide (part.root = i ∧ part.path = .behind :: path ∧
      available (fields frame f root) (some x) part.offset part.ty = true ∧
      local_type frame x = some part.ty ∧
      (layout_of D part.ty).isSome = true)

/-- Common projection checks for a concrete substitution. A flat
    register footprint additionally needs each load or address to
    be covered by an entry cell. Structured holders certify their own
    projections and permissions, including whole cells under a tag. -/
def locationWith (direct : Bool) (frame : Frame D) (f : Language.Function) (req : Request) : Bool :=
  match name req.1 with
  | none => true
  | some (i,t,path) =>
    let input := decide (i < f.parameters.length)
    if !input && req.2.isSome then
      if allocated i t f.body then
        req.2.any fun x => (stackRead frame req.1 x i t path (requiredTags D f.generics req.1)).isSome
      else match reloaded f i with
        | some r => !direct || req.2.any fun x => reloadCheck frame f req.1 i r x path
        | none => true
    else
      (Footprints.select frame req.1).any fun part =>
        decide (part.root = i) && (decide (part.path = .behind :: path) &&
        (decide (direct = true → ∀ r ∈ (holder f i).toList,
            available (fields frame f r) req.2 part.offset part.ty = true) &&
        (decide (¬ i < f.parameters.length →
            part.offset + (layout_for D part.ty).size ≤ (layout_for D (resolve frame t)).size) &&
         req.2.toList.all (fun x => decide (local_type frame x = some part.ty) &&
           (layout_of D part.ty).isSome))))

/-- Every projection in this path selects a field of a product.
    An address into a sum alone gives no evidence about its active tag. -/
def productPath (D : Declarations) (g : Generics) : Place → Bool
  | .deref (.copy _) _ => true
  | .field_of parent 0 j =>
    productPath D g parent && ((result D g parent).bind (variants D g)).any fun vs =>
      match vs with
      | [ts] => decide (j < ts.length)
      | _ => false
  | _ => false

/-- A stack address can name a component even when its type never
    occurs in a register. Resolve every intermediate field after
    substitution and check the path in the actual resident type. -/
def addressed (D : Declarations) (f : Language.Function) (req : Request) :
    Option (Local × Ty × Path) := do
  guard req.2.isNone
  let (a,t,path) ← name req.1
  guard (!path.isEmpty && productPath D f.generics req.1 && allocated a t f.body)
  return (a,t,path)

def checkWith (direct : Bool) (frame : Frame D) (f : Language.Function) (req : Request) : Bool :=
  locationWith direct frame f req && match addressed D f req with
    | none => true
    | some (_,t,p) => (Coverage.Linear.component D p.length (resolve frame t) p).isSome

abbrev check {D : Declarations} := @checkWith D true

def Valid (frame : Frame D) (f : Language.Function) (direct : Bool) :=
  ∀ req ∈ uses f, checkWith direct frame f req = true

/-- The direct interface includes enough distinct cells for all
    parameter stores. An overlap cannot be licensed by a type match. -/
def direct (frame : Frame D) (f : Language.Function) :=
  (uses f).all (check frame f) && (stores D f).all (storeCheck frame f)

theorem backed (h : direct F f) : Valid F f true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1

theorem storeCovered (h : direct F f) {r} (mem : r ∈ stores D f) : storeCheck F f r :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ mem

theorem addressedComponent {req a t p} {flat : Bool} (h : Valid F f flat) (mem : req ∈ uses f)
    (found : addressed D f req = some (a,t,p)) :
    Storage.Linear.Component D (resolve F t) p := by
  have ok := (Bool.and_eq_true_iff.mp (h req mem)).2
  rw [found] at ok
  exact (Option.isSome_iff_exists.mp ok).choose.down

theorem select {p x i t path} {flat : Bool} (h : Valid F f flat) (mem : (p,x) ∈ uses f)
    (found : name p = some (i,t,path)) (used : i < f.parameters.length ∨ x = none) :
    ∃ off c, Projection F i p (.behind :: path) c off ∧
      (flat = true → ∀ r ∈ (holder f i).toList, available (fields F f r) x off c = true) ∧
      (¬ i < f.parameters.length → off + (layout_for D c).size ≤ (layout_for D (resolve F t)).size) ∧
      (∀ j ∈ x.toList, local_type F j = some c ∧ (layout_of D c).isSome = true) := by
  have ok := (Bool.and_eq_true_iff.mp (h _ mem)).1
  have valid : (!decide (i < f.parameters.length) && x.isSome) = false := by
    rcases used with lt | rfl
    · simp [lt]
    · simp
  simp only [locationWith,found,valid,Bool.false_eq_true,↓reduceIte,Option.any_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨a,_,root,eq,placed,loads⟩ := ok
  exact ⟨a.offset,a.ty,by rw [← root,← eq]; exact a.projection,placed,loads⟩


theorem reload {p x i t path r} (h : Valid F f true) (mem : (p,some x) ∈ uses f)
    (found : name p = some (i,t,path)) (localSlot : ¬ i < f.parameters.length)
    (outside : allocated i t f.body = false) (root : reloaded f i = some r) :
    ∃ off c, Projection F i p (.behind :: path) c off ∧ (off,c) ∈ fields F f r ∧
      local_type F x = some c ∧ (layout_of D c).isSome = true := by
  have ok := (Bool.and_eq_true_iff.mp (h _ mem)).1
  simp only [locationWith,found,localSlot,decide_false,Bool.not_false,Option.isSome_some,
    Bool.and_self,↓reduceIte,outside,Bool.false_eq_true,root,Bool.not_true,Bool.false_or,Option.any_some,reloadCheck,
    Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨a,_,base,eq,cell,ty,layout⟩ := ok
  exact ⟨a.offset,a.ty,by rw [← base,← eq]; exact a.projection,
    by simpa [available,List.any_eq_true] using cell,ty,layout⟩

theorem stack {p x i t path} {flat : Bool} (h : Valid F f flat) (mem : (p,some x) ∈ uses f)
    (found : name p = some (i,t,path)) (localSlot : ¬ i < f.parameters.length)
    (inFrame : allocated i t f.body) :
    StackRead F p x i t path (requiredTags D f.generics p) := by
  have ok := (Bool.and_eq_true_iff.mp (h _ mem)).1
  simp only [locationWith,found,localSlot,decide_false,Bool.not_false,
    Option.isSome_some,Bool.and_self,↓reduceIte,inFrame,Option.any_some] at ok
  exact (Option.isSome_iff_exists.mp ok).choose.down


/-- An input component can hold a reference even when its containing
    parameter is not itself a reference. The selected places and argument
    slots stay fixed across substitutions. Byte offsets do not. -/
inductive Use where
  | read (x : Local)
  | write (ty : Ty)
  | address
  | tag (count : Nat)
deriving DecidableEq

/-- A use and its position within a typed allocation. Layout checks are
    independent of the contract supplying that allocation. -/
structure AccessAt where
  base : Local
  ty : Ty
  path : Path
  place : Place
  access : Use
deriving DecidableEq

def AccessAt.valid (frame : Frame D) (cap : Bool) (r : AccessAt) : Prop :=
  match r.access with
  | .read x => StackRead frame r.place x r.base r.ty r.path []
  | .tag n => ∃ off c shape,
      Projection frame r.base r.place (.behind :: r.path) c off ∧
      PartOf D (resolve frame r.ty) .value off c .value ∧
      Storage.Linear.TagLayout D c shape ∧ shape.variants.length = n
  | .write t => cap = true ∧ ∃ off,
      Projection frame r.base r.place (.behind :: r.path) (resolve frame t) off ∧
      WritablePart D (resolve frame r.ty) off (resolve frame t) ∧
      HasLayout D (resolve frame t) ∧ Write.RoundTrip (layout_for D (resolve frame t)) ∧
      ∀ trail, Linear.homePath r.place = some (r.base,trail) →
        ExactPart D (resolve frame r.ty) off (resolve frame t) trail
  | .address => ∃ off c,
      Projection frame r.base r.place (.behind :: r.path) c off ∧
      off + (layout_for D c).size ≤ (layout_for D (resolve frame r.ty)).size

def AccessAt.certify (frame : Frame D) (cap : Bool) (r : AccessAt) :
    Option (PLift (r.valid frame cap)) := do
  match which : r.access with
  | .read x =>
    let p ← stackRead frame r.place x r.base r.ty r.path []
    return ⟨by rw [AccessAt.valid,which]; exact p.down⟩
  | .tag n =>
    let part ← Products.readable frame (fun _ => .value) r.place
    let ⟨shape,tag⟩ ← Linear.tagLayout D part.child
    if ok : part.root = r.base ∧ part.parent = resolve frame r.ty ∧ part.path = r.path ∧
        shape.variants.length = n then
      return ⟨by
        rw [AccessAt.valid,which]
        exact ⟨part.offset,part.child,shape,by rw [← ok.1,← ok.2.2.1]; exact part.project,
          by rw [← ok.2.1]; exact part.part,tag.down,ok.2.2.2⟩⟩
    else none
  | .write t =>
    let part ← Products.select frame r.place
    let update ← part.write ()
    if h : cap = true ∧ part.root = r.base ∧ part.parent = resolve frame r.ty ∧
        part.path = r.path ∧ part.child = resolve frame t ∧
        Linear.homePath r.place = some (r.base,part.trail) ∧
        (layout_of D part.child).isSome = true ∧
        checkSpill D (D.limits.max_type_depth+1) part.child = true then
      return ⟨by
        obtain ⟨full,root,ty,path,child,route,layout,spill⟩ := h
        rw [AccessAt.valid,which]
        refine ⟨full,part.offset,?_,?_,?_,?_,?_⟩
        · rw [← root,← path,← child]; exact part.project
        · rw [← ty,← child]; exact update.down
        · rw [← child]; exact Linear.valid layout
        · rw [← child]; exact checkSpill_sound spill
        · intro trail h
          obtain rfl := (Prod.mk.inj (Option.some.inj (h.symm.trans route))).2
          rw [← ty,← child]; exact part.exactPart⟩
    else none
  | .address =>
    let part ← Footprints.select frame r.place
    if h : part.root = r.base ∧ part.path = .behind :: r.path ∧
        part.offset + (layout_for D part.ty).size ≤ (layout_for D (resolve frame r.ty)).size then
      return ⟨by
        rw [AccessAt.valid,which]
        refine ⟨part.offset,part.ty,?_,h.2.2⟩
        rw [← h.1,← h.2.1]
        exact part.projection⟩
    else none

/-- A projected write to an allocated product needs the same
    replacement proof as a write through a published pointer. The
    source of the full share is the stack home, checked at use. -/
def stackWrites (D : Declarations) (f : Language.Function) : List AccessAt :=
  Footprints.gather (fun st => match st with
    | .store p _ => (do
        let (a,t,path) ← name p
        guard (!path.isEmpty && productPath D f.generics p && allocated a t f.body)
        let child ← result D f.generics p
        return AccessAt.mk a t path p (.write child) : Option AccessAt).toList
    | _ => []) f.body

structure RequestAt extends AccessAt where
  owner : Local
  slot : Local
deriving DecidableEq

def RequestAt.valid (frame : Frame D) (args : RegisterTypes) (r : RequestAt) : Prop :=
  args.contents r.owner r.slot = none ∧ ∃ cap,
  args.nested r.owner r.slot = some (cap,resolve frame r.ty) ∧ r.toAccessAt.valid frame cap

def RequestAt.certify (frame : Frame D) (args : RegisterTypes) (r : RequestAt) :
    Option (PLift (r.valid frame args)) := do
  match mem : args.nested r.owner r.slot with
  | some (cap,parent) =>
    if cell : parent = resolve frame r.ty ∧ args.contents r.owner r.slot = none then
      let layout ← r.toAccessAt.certify frame cap
      return ⟨cell.2,cap,by rw [mem,cell.1],layout.down⟩
    else none
  | none => none

/-- Publication supplies a read share. A caller must still show that
    the live pointer at this position came from the specified entry. -/
structure PublishedAt extends AccessAt where
  root : Local
  entry : Nat
  part : Option Trail
  cap : Bool
  contents : Option Path
deriving DecidableEq

/-- Record the permission at the published pointer, even when the
    access goes through a copy of its address. A component additionally
    requires its own trail and type in the contract. -/
def PublishedAt.valid (frame : Frame D) (args : RegisterTypes) (r : PublishedAt) : Prop :=
  args.contents r.root 0 = r.contents ∧
  (match r.part with
   | none => args.returns ⟨r.entry,[]⟩ = .readable (resolve frame r.ty) r.cap
   | some path =>
     ∃ fields, args.returns ⟨r.entry,[]⟩ = .views fields ∧ (path,resolve frame r.ty,r.cap) ∈ fields ∧
       (∃ ty, local_type frame r.root = some ty)) ∧
  r.toAccessAt.valid frame r.cap

def PublishedAt.certify (frame : Frame D) (args : RegisterTypes) (r : PublishedAt) :
    Option (PLift (r.valid frame args)) := do
  if payload : args.contents r.root 0 = r.contents then
    let layout ← r.toAccessAt.certify frame r.cap
    match part : r.part, rule : args.returns ⟨r.entry,[]⟩ with
    | none,.readable parent cap =>
      if ok : parent = resolve frame r.ty ∧ cap = r.cap then
        return ⟨payload,by rw [part,rule,ok.1,ok.2],layout.down⟩
      else none
    | some path,.views fields =>
      -- The publication proves non-nullness for this particular
      -- value, even after a lossless conversion to a raw pointer.
      let some ty := local_type frame r.root | none
      if ok : (fields.any fun u => decide (u = (path,resolve frame r.ty,r.cap))) = true ∧
          local_type frame r.root = some ty then
        return ⟨payload,by rw [part]; exact ⟨fields,rule,by simpa [List.any_eq_true] using ok.1,ty,ok.2⟩,layout.down⟩
      else none
    | _,_ => none
  else none

/-- A slot returned in a result field can supply a replacement for
    a live holder. These are separate names. Only the checked target
    type, access and result path connect them in each frame. -/
structure SlotAt where
  base : Local
  dest : Local
  entry : Nat
  trail : Trail
  target : Ty
  cap : Bool
  owner : Local
  key : Nat
deriving DecidableEq

def SlotAt.valid (F : Frame D) (args : RegisterTypes) (r : SlotAt) : Prop :=
  let t := resolve F r.target
  args.returns ⟨r.entry,[]⟩ = .pointer t r.cap none r.trail ∧
  concrete_type D.target F.environment r.target = some t ∧
  (r.owner ∉ args.roots ∨ r.cap = true) ∧ args.nested r.owner r.key = some (r.cap,t) ∧
  local_type F r.base = some (.scalar .non_null) ∧
  local_type F r.dest = some (.scalar .non_null) ∧ HasLayout D (.scalar .non_null)

def SlotAt.certify (F : Frame D) (args : RegisterTypes) (r : SlotAt) :
    Option (PLift (r.valid F args)) := do
  let t := resolve F r.target
  match rule : args.returns ⟨r.entry,[]⟩ with
  | .pointer ty cap none path =>
    if ok : ty = t ∧ cap = r.cap ∧ path = r.trail ∧
        concrete_type D.target F.environment r.target = some t ∧
        (r.owner ∉ args.roots ∨ r.cap = true) ∧ args.nested r.owner r.key = some (r.cap,t) ∧
        local_type F r.base = some (.scalar .non_null) ∧
        local_type F r.dest = some (.scalar .non_null) ∧
        (layout_of D (.scalar .non_null)).isSome = true then
      return ⟨by
        obtain ⟨rfl,rfl,rfl,res,free,held,base,dest,layout⟩ := ok
        exact ⟨rule,res,free,held,base,dest,Linear.valid layout⟩⟩
    else none
  | _ => none


/-- A provider can expose a fact about the value in a returned cell.
    Its type and the load destination are checked for each substitution.
    The proof of the load separately checks which result reaches it. -/
structure FactAt where
  base : Local
  dest : Local
  entry : Nat
  trail : Trail
  ty : Ty
  fact : ValueFact
  deriving DecidableEq

def FactAt.cell (r : FactAt) (F : Frame D) : CellView :=
  ⟨0,resolve F r.ty,none,[],[([],r.fact)]⟩

def FactAt.valid (F : Frame D) (args : RegisterTypes) (r : FactAt) : Prop :=
  args.returns ⟨r.entry,[]⟩ = .refined (r.cell F) false r.trail ∧
  local_type F r.base = some (.scalar .non_null) ∧
  concrete_type D.target F.environment r.ty = some (resolve F r.ty) ∧
  local_type F r.dest = some (resolve F r.ty) ∧ HasLayout D (resolve F r.ty)

def FactAt.certify (F : Frame D) (args : RegisterTypes) (r : FactAt) :
    Option (PLift (r.valid F args)) := do
  let c := resolve F r.ty
  match rule : args.returns ⟨r.entry,[]⟩ with
  | .refined view false trail =>
    if ok : view = r.cell F ∧ trail = r.trail ∧
        local_type F r.base = some (.scalar .non_null) ∧
        concrete_type D.target F.environment r.ty = some c ∧
        local_type F r.dest = some c ∧ (layout_of D c).isSome = true then
      return ⟨by
        obtain ⟨rfl,rfl,base,res,dest,layout⟩ := ok
        exact ⟨rule,base,res,dest,Linear.valid layout⟩⟩
    else none
  | _ => none

/-- A call can supply a shared or exclusive view or transfer uninitialized storage. The latter
    authorizes an initialization only through the original live owner.
    Resolve the storage type in each frame, before checking any uses. -/
inductive Supply where
  | slot (request : SlotAt)
  | fact (request : FactAt)
  | view (request : PublishedAt)
  | storage (entry : Nat) (ty : Ty) (path : Path) (trail : Trail)
  deriving DecidableEq

def Supply.valid (frame : Frame D) (args : RegisterTypes) : Supply → Prop
  | .slot r => r.valid frame args
  | .fact r => r.valid frame args
  | .view r => r.valid frame args
  | .storage id t path trail =>
    let c := resolve frame t
    args.returns ⟨id,[]⟩ = .storage c path trail ∧
    concrete_type D.target frame.environment t = some c ∧ HasLayout D c ∧ Storable D c

def Supply.certify (frame : Frame D) (args : RegisterTypes) :
    (s : Supply) → Option (PLift (s.valid frame args))
  | .slot r => r.certify frame args
  | .fact r => r.certify frame args
  | .view r => r.certify frame args
  | .storage id t path trail => do
    let c := resolve frame t
    match rule : args.returns ⟨id,[]⟩ with
    | .storage actual p source false false =>
      if ok : actual = c ∧ p = path ∧ source = trail ∧
          concrete_type D.target frame.environment t = some c ∧
          (layout_of D c).isSome = true ∧ checkSpill D (D.limits.max_type_depth + 1) c = true then
        return ⟨by
          obtain ⟨rfl,rfl,rfl,res,layout,store⟩ := ok
          exact ⟨rule,res,Linear.valid layout,(checkSpill_sound store).storable⟩⟩
      else none
    | _ => none

/-- Checked component requirements have a layout interpretation in the
    current frame. They do not assume that a particular register still
    contains the pointer. Each use has to prove that separately. -/
def Supports (frame : Frame D) (args : RegisterTypes) (requests : List RequestAt) : Prop :=
  ∀ r ∈ requests, r.valid frame args

abbrev Domain := Option (IntTy × List Nat)

def options (dom : Domain) : Storage.Linear.Results :=
  dom.map fun (k,xs) => xs.map fun x => .int k (.pos x)

/-- A split holder exposes selected fields. Its value restrictions are
    fixed, but locations and types depend on the concrete substitution. -/
def RequestAt.view (frame : Frame D) (args : RegisterTypes) (r : RequestAt) (dom : Domain) : Prop :=
  args.nested r.owner r.slot = none ∧ args.contents r.owner r.slot = none ∧
    ∃ cell ∈ args.views r.slot, match r.access with
    | .address => ∃ off c, Projection frame r.base r.place (.behind :: r.path) c off ∧
        off + (layout_for D c).size ≤ cell.offset + (layout_for D cell.ty).size
    | .read x => cell.fact = none ∧ cell.options = options dom ∧
        Projection frame r.base r.place (.behind :: r.path) cell.ty cell.offset ∧
        local_type frame x = some cell.ty ∧ HasLayout D cell.ty
    | .tag n => Projection frame r.base r.place (.behind :: r.path) cell.ty cell.offset ∧
        ∃ shape, Storage.Linear.TagLayout D cell.ty shape ∧ shape.variants.length = n
    | .write t => (cell.tags = [] ∧ cell.fields = []) ∧ cell.options = options dom ∧
        Projection frame r.base r.place (.behind :: r.path) cell.ty cell.offset ∧
        args.cap r.slot = true ∧ cell.ty = resolve frame t ∧
        HasLayout D cell.ty ∧ Write.RoundTrip (layout_for D cell.ty)

def RequestAt.certifyView (frame : Frame D) (args : RegisterTypes) (r : RequestAt) (dom : Domain) :
    Option (PLift (r.view frame args dom)) := do
  let part ← Footprints.select frame r.place
  if h : args.nested r.owner r.slot = none ∧ args.contents r.owner r.slot = none ∧
      part.root = r.base ∧ part.path = .behind :: r.path then
    have project : Projection frame r.base r.place (.behind :: r.path) part.ty part.offset :=
      by rw [← h.2.2.1,← h.2.2.2]; exact part.projection
    (args.views r.slot).attach.findSome? fun ⟨cell,mem⟩ => do
      match which : r.access with
      | .address =>
        if bound : part.offset + (layout_for D part.ty).size ≤ cell.offset + (layout_for D cell.ty).size then
          return ⟨h.1,h.2.1,cell,mem,by rw [which]; exact ⟨_,_,project,bound⟩⟩
        else none
      | .tag n =>
        let ⟨shape,tag⟩ ← Linear.tagLayout D cell.ty
        if ok : part.offset = cell.offset ∧ part.ty = cell.ty ∧ shape.variants.length = n then
          return ⟨h.1,h.2.1,cell,mem,by
            rw [which]
            exact ⟨by rw [← ok.1,← ok.2.1]; exact project,shape,tag.down,ok.2.2⟩⟩
        else none
      | .read x =>
        if ok : part.offset = cell.offset ∧ part.ty = cell.ty ∧ cell.domain = dom ∧ cell.fact = none ∧
            local_type frame x = some cell.ty ∧ (layout_of D cell.ty).isSome = true then
          return ⟨h.1,h.2.1,cell,mem,by
            obtain ⟨off,ty,eq,plain,dest,layout⟩ := ok
            rw [which]
            exact ⟨plain,by rw [← eq]; rfl,by rw [← off,← ty]; exact project,dest,Linear.valid layout⟩⟩
        else none
      | .write t =>
        if ok : part.offset = cell.offset ∧ part.ty = cell.ty ∧ cell.domain = dom ∧
            (cell.tags = [] ∧ cell.fields = []) ∧ args.cap r.slot = true ∧ cell.ty = resolve frame t ∧
            (layout_of D cell.ty).isSome = true ∧ checkSpill D (D.limits.max_type_depth+1) cell.ty = true then
          return ⟨h.1,h.2.1,cell,mem,by
            obtain ⟨off,ty,eq,plain,cap,actual,layout,spill⟩ := ok
            rw [which]
            exact ⟨plain,by rw [← eq]; rfl,by rw [← off,← ty]; exact project,cap,actual,
              Linear.valid layout,checkSpill_sound spill⟩⟩
        else none
  else none

/-- Keys, selector values and the tag belong to the candidate invariant.
    Offsets and types are computed independently at each substitution. -/
structure FieldKey where
  key : Local
  tag : Nat
  kind : IntTy
  values : List Nat
  guards : VariantKeys
  deriving DecidableEq

def fieldKey (g : VariantCell) (p : VariantPayload) : FieldKey :=
  ⟨p.key,p.tag,g.kind,g.values,g.guards⟩

def FieldKey.domain (ref : FieldKey) (values : List Nat) : Domain := some (ref.kind,values)

def FieldKey.writable (ref : FieldKey) (u : Local → Bool) :=
  ref.domain (guardedValues ref.guards ref.values u)

theorem control_options {g : VariantCell} {p : VariantPayload} {ref : FieldKey} (eq : fieldKey g p = ref) (k : Nat) :
    (g.control [k]).options = options (ref.domain [k]) := by
  subst ref
  rfl

theorem writable_options {g : VariantCell} {p : VariantPayload} {ref : FieldKey} (eq : fieldKey g p = ref)
    (u : Local → Bool) : (g.writable u).options = options (ref.writable u) := by
  subst ref
  rfl

def RequestAt.guarded (frame : Frame D) (args : RegisterTypes) (r : RequestAt)
    (ref : FieldKey) (control : Bool) : Prop :=
  args.nested r.owner r.slot = none ∧ args.contents r.owner r.slot = none ∧
    args.cap r.slot = true ∧ ∃ g ∈ args.variants, ∃ p ∈ g.payloads,
    g.holder = r.slot ∧ fieldKey g p = ref ∧
    match r.access with
    | .address => ∃ off c, Projection frame r.base r.place (.behind :: r.path) c off ∧
        off + (layout_for D c).size ≤ p.offset + (layout_for D p.ty).size
    | .read x => if control then
        Projection frame r.base r.place (.behind :: r.path) (.scalar (.int g.kind)) g.selector ∧
          local_type frame x = some (.scalar (.int g.kind)) ∧ HasLayout D (.scalar (.int g.kind))
      else ∃ off c, Projection frame r.base r.place (.behind :: r.path) c (p.offset + off) ∧
        PartOf D p.ty (.selected p.tag) off c .value ∧ local_type frame x = some c ∧ HasLayout D c
    | .tag n => ∃ off c, Projection frame r.base r.place (.behind :: r.path) c (p.offset + off) ∧
        PartOf D p.ty (.selected p.tag) off c .value ∧
        ∃ shape, TagLayout D c shape ∧ shape.variants.length = n
    | .write t =>
      let cell := if control then g.control [] else p.view true
      Projection frame r.base r.place (.behind :: r.path) cell.ty cell.offset ∧
        cell.ty = resolve frame t ∧ HasLayout D cell.ty ∧ Write.RoundTrip (layout_for D cell.ty) ∧
        (control = false → ∃ shape, TagLayout D p.ty shape)

def RequestAt.certifyGuard (frame : Frame D) (args : RegisterTypes) (r : RequestAt)
    (ref : FieldKey) (control : Bool) : Option (PLift (r.guarded frame args ref control)) := do
  let part ← Footprints.select frame r.place
  if h : args.nested r.owner r.slot = none ∧ args.contents r.owner r.slot = none ∧
      args.cap r.slot = true ∧ part.root = r.base ∧ part.path = .behind :: r.path then
    have project : Projection frame r.base r.place (.behind :: r.path) part.ty part.offset :=
      by rw [← h.2.2.2.1,← h.2.2.2.2]; exact part.projection
    args.variants.attach.findSome? fun ⟨g,mem⟩ => g.payloads.attach.findSome? fun ⟨p,hp⟩ => do
      if same : g.holder = r.slot ∧ fieldKey g p = ref then
        match which : r.access with
        | .address =>
          if bound : part.offset + (layout_for D part.ty).size ≤ p.offset + (layout_for D p.ty).size then
            return ⟨h.1,h.2.1,h.2.2.1,g,mem,p,hp,same.1,same.2,by rw [which]; exact ⟨_,_,project,bound⟩⟩
          else none
        | .tag n =>
          let ⟨shape,tag⟩ ← Linear.tagLayout D part.ty
          let ⟨off,bytes⟩ ← VariantCells.part D (p.view true) r.place part.offset part.ty
          if ok : shape.variants.length = n then
            return ⟨h.1,h.2.1,h.2.2.1,g,mem,p,hp,same.1,same.2,by
              rw [which]
              exact ⟨off,part.ty,bytes.down.1 ▸ project,bytes.down.2,shape,tag.down,ok⟩⟩
          else none
        | .read x =>
          if ok : local_type frame x = some part.ty ∧ (layout_of D part.ty).isSome = true then
            if key : control then
              if loc : part.offset = g.selector ∧ part.ty = .scalar (.int g.kind) then
                return ⟨h.1,h.2.1,h.2.2.1,g,mem,p,hp,same.1,same.2,by
                  simp only [which,key,ite_true]
                  rw [← loc.1,← loc.2]
                  exact ⟨project,ok.1,Linear.valid ok.2⟩⟩
              else none
            else
              let ⟨off,bytes⟩ ← VariantCells.part D (p.view true) r.place part.offset part.ty
              return ⟨h.1,h.2.1,h.2.2.1,g,mem,p,hp,same.1,same.2,by
                simp only [which,key]
                exact ⟨off,part.ty,bytes.down.1 ▸ project,bytes.down.2,ok.1,Linear.valid ok.2⟩⟩
          else none
        | .write t =>
          let cell := if control then g.control [] else p.view true
          if ok : part.offset = cell.offset ∧ part.ty = cell.ty ∧ cell.ty = resolve frame t ∧
              (layout_of D cell.ty).isSome = true ∧ checkSpill D (D.limits.max_type_depth+1) cell.ty = true then
            let typed ← if tag : control = false then do
                let ⟨shape,layout⟩ ← Linear.tagLayout D p.ty
                pure (PLift.up (show control = false → ∃ shape, TagLayout D p.ty shape from
                  fun _ => ⟨shape,layout.down⟩))
              else pure ⟨fun h => False.elim (tag h)⟩
            return ⟨h.1,h.2.1,h.2.2.1,g,mem,p,hp,same.1,same.2,by
              obtain ⟨off,ty,actual,layout,spill⟩ := ok
              rw [which]
              exact ⟨show Projection _ _ _ _ cell.ty cell.offset by rw [← off,← ty]; exact project,actual,
                Linear.valid layout,checkSpill_sound spill,typed.down⟩⟩
          else none
      else none
  else none

end Rust.Coverage.Symbolic.Positions
