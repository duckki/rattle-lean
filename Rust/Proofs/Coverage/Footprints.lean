-- Local: Resolve projected Rattle places and infer the required input cells.
module

public import Rust.Proofs.Coverage.Dispatch
public import Rust.Proofs.Compatibility.References.Variants

@[expose] public section
namespace Rust.Coverage.Footprints
open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Denotation
open Rust.References Rust.Borrow.Places

variable {D : Declarations}

structure Selection (frame : Frame D) (place : Place) where
  root : Local
  path : Path
  ty : Concrete
  offset : Nat
  projection : Projection frame root place path ty offset

/-- The types and offsets are taken at the same field number in the same
    declared variant. The variant index is part of the source path. -/
def select (frame : Frame D) : (place : Place) → Option (Selection frame place)
  | .deref (.copy i) t =>
    match h : concrete (context_for frame) t with
    | some c => some ⟨i,[.behind],c,0,.base h⟩
    | none => none
  | .field_of p k j => do
    let part ← select frame p
    if h : (layout_of D part.ty).isSome then
      match shape : shape_of D part.ty,types : variants_of D part.ty with
      | some s,some vs =>
        match parts : s.variants[k]?,variant : vs[k]? with
        | some fields,some ts =>
          match index : fields[j]?,ty : ts[j]? with
          | some f,some c =>
            let suffix := List.replicate k Rattle.Typing.Side.right ++ field j
            return ⟨part.root,part.path ++ suffix,c,part.offset + f.offset,by
              obtain ⟨_,layout⟩ := Option.isSome_iff_exists.mp h
              exact .member part.projection (by simp [HasLayout,layout_for,layout])
                shape parts index types variant ty⟩
          | _,_ => none
        | _,_ => none
      | _,_ => none
    else none
  | _ => none

abbrev Requests := List (Local × Nat × Concrete)

def request (frame : Frame D) (p : Place) : Requests :=
  match select frame p with
  | some x => [(x.root,x.offset,x.ty)]
  | none => []

mutual
def gather {α : Type} (collect : Statement → List α) : Body → List α
  | .skip => []
  | .seq h t => statement collect h ++ gather collect t

def statement {α : Type} (collect : Statement → List α) : Statement → List α
  | .with_storage _ _ b | .block b | .loop b => gather collect b
  | .cond _ b c => gather collect b ++ gather collect c
  | .switch _ arms => branches collect arms
  | op => collect op

def branches {α : Type} (collect : Statement → List α) : Arms → List α
  | .otherwise b => gather collect b
  | .arm _ b next => gather collect b ++ branches collect next
end

def requests (frame : Frame D) : Statement → Requests
  | .assign _ (.load p) | .assign _ (.variant_at p)
  | .assign _ (.address_of p) | .store p _ => request frame p
  | _ => []

def primitives : Statement → List Primitive
  | .assign _ (.intrinsic .expose_provenance [_]) => [.expose]
  | _ => []

def requiredPrimitives (b : Body) : List Primitive :=
  (gather primitives b).eraseDups

def aborts : Statement → List AbortKind
  | .abort kind => [kind]
  | _ => []

/-- Exclusively owned regions must be disjoint. Empty fields require no bytes. -/
def separate (D : Declarations) (x y : Nat × Concrete) :=
  Write.apart (range x.1 (layout_for D x.2).size) (range y.1 (layout_for D y.2).size)

/-- Deduplicate identical views. For a shared holder each distinct view
    requires its own read share and decoding proof in the input footprint.
    They may cover some of the same bytes, for example when reading the
    tag of a value and then a field of that value. -/
def views (D : Declarations) (xs : Requests) (i : Local) (exclusive : Bool) : List (Nat × Concrete) :=
  let entries := xs.foldr (fun (j,pair) acc =>
    if i == j && !(acc.any fun other => decide (pair = other)) then pair :: acc else acc)
    ([] : List (Nat × Concrete))
  if !exclusive || entries.all (fun x => entries.all (fun y => decide (x = y) || separate D x y))
    then entries else []

def fields (D : Declarations) (xs : Requests) (i : Local) := views D xs i true

/-- A pointer loaded from a field can be carried by ordinary copies
    before its referent is used. This pass proposes input requirements.
    Every load, copy and dereference still needs a typing derivation. -/
abbrev Slots := List (Local × Local × Nat)
abbrev Targets := List ((Local × Nat) × Bool × Concrete)

def referenceSlot (frame : Frame D) (holders : Slots) : Statement → Slots
  | .assign x (.load p) =>
    match select frame p with
    | some part =>
      if decide (part.ty = .scalar .non_null ∨ part.ty = .scalar .raw_pointer) then
        (holders.lookup part.root).toList.map fun (i,d) => (x,i,d + part.offset)
      else []
    | none => []
  | _ => []

def copies : Statement → List (Local × Local)
  | .assign x (.operand (.copy y)) => [(x,y)]
  | _ => []

def spread (edges : List (Local × Local)) : Nat → Slots → Slots
  | 0,known => known
  | n+1,known =>
    let more := edges.foldl (fun acc (x,y) =>
      match acc.lookup y with
      | none => acc
      | some slot => if (acc.lookup x).isSome then acc else (x,slot) :: acc) known
    if more.length == known.length then more else spread edges n more

def nestedUse (frame : Frame D) (slots : Slots) : Statement → Targets
  | st@(.assign _ (.load (.deref (.copy x) t)))
  | st@(.assign _ (.variant_at (.deref (.copy x) t)))
  | st@(.store (.deref (.copy x) t) _) =>
    match slots.lookup x,concrete (context_for frame) t with
    | some slot,some c => [(slot,(st matches .store ..),c)]
    | _,_ => []
  | _ => []

/-- A field read, tag check or address through a loaded pointer needs
    the enclosing cell type. The projection checks the selected offset. -/
def referent (frame : Frame D) (slots : Slots) : Place → Targets
  | .deref (.copy x) t =>
    match slots.lookup x,concrete (context_for frame) t with
    | some slot,some c => [(slot,false,c)]
    | _,_ => []
  | .field_of p .. | .element_of p .. => referent frame slots p
  | _ => []

def targetsFrom (frame : Frame D) (body : Body) (first : Slots)
    (exclusive : Local → Bool := fun _ => false) : Targets := Id.run do
  if first.isEmpty then return []
  let edges := gather copies body
  let slots := spread edges edges.length first
  let accesses := gather (nestedUse frame slots) body
  let projections := gather (fun st => match st with
    | .assign _ (.address_of p)
    | .assign _ (.load p)
    | .assign _ (.variant_at p) => referent frame slots p
    | .store p _ => (referent frame slots p).map fun (key,_,cell) => (key,true,cell)
    | _ => []) body
  -- Taking the address of a byte view need not read its contents.
  -- When that address is used to initialize the payload, request the
  -- full share of the wrapper from the caller. The store proof still
  -- checks the pointer, the two layouts and the complete write.
  let initialized := if projections.any (fun (_,_,t) => t matches .maybe_uninit_of ..) then
    let writes := gather (fun st => match st with
      | .store (.deref (.copy i) t) _ => [(i,concrete (context_for frame) t)]
      | _ => []) body
    gather (fun st => match st with
      | .assign x (.address_of (.deref (.copy y) t)) =>
        match slots.lookup y,concrete (context_for frame) t with
        | some slot,some (.maybe_uninit_of c) =>
          -- The derived Boolean equality on recursive Concrete
          -- types is opaque to the kernel. Use decidable equality.
          if writes.any (fun (i,t) => i == x && decide (t = some c)) then [slot] else []
        | _,_ => []
      | _ => []) body
    else []
  let uses := accesses ++ projections.filter fun (slot,write,_) =>
    write || (accesses.lookup slot).isNone
  return uses.filterMap fun (slot,_,c) =>
    if uses.all (fun (key,_,t) => decide (key ≠ slot ∨ t = c)) then
      let cap := initialized.contains slot || (uses.any fun (key,write,_) => key == slot && write) ||
        slots.any fun (x,key) => key == slot && exclusive x
      some (slot,cap,c)
    else none

def targets (frame : Frame D) (body : Body) (holders : Slots) : Targets :=
  if holders.isEmpty then [] else targetsFrom frame body (gather (referenceSlot frame holders) body)

/-- Suggest storage attached to a by-value pointer separately from
    pointers loaded out of a protected reference field. Copies preserve
    the base. The control-flow proof must establish each equality. -/
def owned (base : RegisterTypes) (i : Local) : Bool :=
  (base.contents i 0).any fun p => !p.isEmpty && !p.contains .behind

def aliasedViews (aliases : Slots) (xs : Requests) : Requests :=
  if aliases.isEmpty then [] else xs.filterMap fun (i,d,c) => do
    let (root,base) ← aliases.lookup i
    guard (root != i)
    return (root,base+d,c)

/-- Follow parameter stores in the prologue and propose the cells used
    through reloads. These are footprint requests only. Each actual
    reload must preserve the root and every edge checks that equality. -/
def spilled (roots : List Local) : Body → Slots
  | .seq (.with_storage _ _ b) .skip => spilled roots b
  | .seq (.store (.deref (.copy a) _) (.copy i)) tail =>
    if roots.contains i then (a,i,0) :: spilled roots tail else spilled roots tail
  | _ => []

def addressCopies : Statement → List (Local × Local)
  | .assign x (.address_of (.deref (.copy y) _)) => [(x,y)]
  | st => copies st

def spilledPointers (body : Body) (roots : List Local) : Slots := Id.run do
  let first := spilled roots body
  if first.isEmpty then return []
  let edges := gather addressCopies body
  let slots := spread edges edges.length first
  let loads := gather (fun st => match st with
    | .assign x (.load (.deref (.copy i) .non_null)) =>
      (slots.lookup i).toList.map fun slot => (x,slot)
    | _ => []) body
  return spread edges edges.length loads

def spilledViews (body : Body) (roots : List Local) (xs : Requests) : Requests :=
  aliasedViews (spilledPointers body roots) xs

def infer (frame : Frame D) (f : Language.Function) (base : RegisterTypes) : RegisterTypes :=
  let roots := base.roots.filter fun i => decide (local_type frame i = some (.scalar .non_null))
  let owners := (List.range f.parameters.length).filter fun i =>
    !roots.contains i && owned base i && decide (local_type frame i = some (.scalar .non_null))
  let inputs := roots ++ owners
  let holders := if inputs.isEmpty then [] else
    let edges := gather copies f.body
    spread edges edges.length ((inputs.map fun i => (i,i,0)) ++ spilledPointers f.body inputs)
  let nested := targets frame f.body holders
  let xs := gather (requests frame) f.body
  let xs := (xs ++ aliasedViews holders xs).filter fun (i,d,c) =>
    !decide (c = .scalar .non_null ∨ c = .scalar .raw_pointer) || (nested.lookup (i,d)).isNone
  let kinds := gather aborts f.body
  let cap := fun i => owners.contains i || base.cap i
  {base with
    roots := inputs
    cap
    nested := fun i d => nested.lookup (i,d)
    fields := fun i => views D xs i (cap i)
    primitives := (base.primitives ++ requiredPrimitives f.body).eraseDups
    effects := fun op => base.effects op || match op with
      | .abort kind => kinds.any (fun k => decide (kind = k))
      | _ => false}

end Rust.Coverage.Footprints
