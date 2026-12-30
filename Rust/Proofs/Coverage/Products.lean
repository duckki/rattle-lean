-- Local: Check product projections using the declared types and byte layouts.
module

public import Rust.Proofs.Coverage.Spills
public import Rust.Proofs.Coverage.Encoding
public import Rust.Proofs.Compatibility.Storage.Updates

@[expose] public section
namespace Rust.Coverage.Products
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.Storage Rust.References Rust.Transfers Rust.Borrow.Places

variable {D : Declarations}

private theorem scalar {t} (D : Declarations) (h : scalarSpill t) :
    ReadsWithin (layout_for D (.scalar t)) := by
  cases t <;> try contradiction
  case unit => exact fun _ _ _ => rfl
  case bool => exact ReadsWithin.boolean D.target
  case int k => exact ReadsWithin.integer D.target k
  case float fmt => exact ReadsWithin.float D.target fmt
  case raw_pointer => exact ReadsWithin.pointer D.target 0
  case non_null => exact ReadsWithin.pointer D.target 1

def bounded (D : Declarations) : Nat → Concrete → Bool
  | 0,_ => false
  | n + 1,c =>
    match c with
    | .scalar t => scalarSpill t
    | .maybe_uninit_of t => (layout_within D D.limits.max_type_depth t).isSome
    | _ =>
      Layouts.plain D c &&
      (variants_of D c).any fun vs => (shape_of D c).any fun s =>
        leb s.size (max_type_size D.target) &&
        decide (s.tag.start + s.tag.size ≤ s.size) &&
        (List.range s.variants.length).all fun i =>
          (vs[i]?).any fun ts => (s.variants[i]?).any fun fs =>
            decide (fs.length = ts.length ∧ ∀ f ∈ fs, f.offset + f.layout.size ≤ s.size) &&
            ts.all (bounded D n)

theorem bounded_sound {n c} (ok : bounded D n c) : ReadsWithin (layout_for D c) := by
  induction n generalizing c with
  | zero => contradiction
  | succ n ih =>
    unfold bounded at ok
    split at ok
    · exact scalar D ok
    · exact (maybeStorage ok).1
    · simp only [Bool.and_eq_true,Option.any_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
      obtain ⟨plain,vs,types,s,shape,⟨small,tag⟩,test⟩ := ok
      have rep := Layouts.representation plain shape (by simp [if_small,only_if,small])
      rw [layout_for,rep,Option.getD_some]
      refine ReadsWithin.aggregate tag ?_
      intro i fs parts f mem
      have within : i < s.variants.length := (List.getElem?_eq_some_iff.mp parts).choose
      obtain ⟨ts,ty,actual,h,⟨size,fit⟩,each⟩ := test i (List.mem_range.mpr within)
      cases Option.some.inj (h.symm.trans parts)
      have all := Layouts.fields plain types shape ty h size
      have found : f.layout ∈ ts.map (layout_for D) := all ▸ List.mem_map_of_mem mem
      obtain ⟨t,member,equal⟩ := List.mem_map.mp found
      exact ⟨fit f mem,by rw [← equal]; exact ih (each t member)⟩

private theorem neighbors {part : Field} {fs : List Field}
    (apart : fs.Pairwise fun a b => Write.apart (field_range a) (field_range b) = true)
    (mem : part ∈ fs) (f : Field) (atField : f ∈ fs) :
    f = part ∨ Write.apart (field_range part) (field_range f) = true := by
  induction fs with
  | nil => contradiction
  | cons a fs ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp mem with rfl | tailPart <;>
      rcases List.mem_cons.mp atField with rfl | tailField
    · exact .inl rfl
    · exact .inr (before _ tailField)
    · have h := before _ tailPart
      simp only [Write.apart,decide_eq_true_eq] at h ⊢
      exact .inr (by omega)
    · exact ih rest tailPart tailField

def writable {s : Shape} {fs : List Field} {ts : List Concrete}
    {parent c : Concrete} {part : Field}
    (rep : layout_of D parent = some (aggregate_layout D.target parent s))
    (one : s.variants = [fs]) (mem : part ∈ fs)
    (child : layout_of D c = some part.layout)
    (fields : fs.map Field.layout = ts.map (layout_for D))
    (read : PartOf D parent .value part.offset c .value) :
    Option (PLift (WritablePart D parent part.offset c)) := do
  if ok : variant_of_tag s 0 = some 0 ∧ tag_of_variant s 0 = none ∧
      s.untagged = some 0 ∧ s.tag.size = 0 ∧
      fieldBounds s fs = true ∧ ts.all (bounded D (D.limits.max_type_depth + 1)) = true then
    return ⟨by
      obtain ⟨zero,no,tag,empty,good,each⟩ := ok
      rw [fieldBounds_eq,Write.fitsFields,decide_eq_true_eq] at good
      refine WritablePart.product (part := part) read rep one zero no tag empty
        (by simp [layout_for,child]) ?_ good.1 (neighbors good.2 mem)
      intro f inside
      have found : f.layout ∈ ts.map (layout_for D) := fields ▸ List.mem_map_of_mem inside
      obtain ⟨t,m,eq⟩ := List.mem_map.mp found
      rw [← eq]
      exact bounded_sound (List.all_eq_true.mp each t m)⟩
  else none

/-- A payload replacement must leave the tag bytes unchanged or
    reestablish the tag by decoding the updated variant fields. -/
def writablePayload {s : Shape} {fs : List Field} {ts : List Concrete}
    {parent c : Concrete} {part : Field} {k : Nat}
    (rep : layout_of D parent = some (aggregate_layout D.target parent s))
    (branch : s.variants[k]? = some fs) (mem : part ∈ fs)
    (child : layout_of D c = some part.layout)
    (fields : fs.map Field.layout = ts.map (layout_for D))
    (read : PartOf D parent (.selected k) part.offset c .value)
    {off t} (inner : WritablePart D c off t) :
    Option (PLift (WritablePart D parent (part.offset + off) t (.selected k) (StillSelected D parent k))) := do
  if ok : s.tag.start + s.tag.size ≤ s.size ∧
      (Write.apart (range (part.offset + off) (layout_for D t).size) s.tag = true ∨
        checkNiche D s k fs ts = true) ∧
      fieldBounds s fs = true ∧ ts.all (bounded D (D.limits.max_type_depth + 1)) = true then
    return ⟨by
      obtain ⟨fits,apart,good,each⟩ := ok
      rw [fieldBounds_eq,Write.fitsFields,decide_eq_true_eq] at good
      refine WritablePart.selected (part := part) read rep branch fits inner
        (apart.imp_right fun proof => covers_sound (Bool.and_eq_true_iff.mp proof).2 fields
          (fun _ _ => selects_sound))
        (by simp [layout_for,child]) ?_ good.1 (neighbors good.2 mem)
      intro f inside
      have found : f.layout ∈ ts.map (layout_for D) := fields ▸ List.mem_map_of_mem inside
      obtain ⟨t,m,eq⟩ := List.mem_map.mp found
      rw [← eq]
      exact bounded_sound (List.all_eq_true.mp each t m)⟩
  else none

/-- The layout of a child is determined by the same index as the field type.
    It is safe to extract a value even if its byte range cannot be read alone. -/
structure Member (D : Declarations) (parent : Concrete) (j : Nat) where
  child : Concrete
  offset : Nat
  typed : FieldType D parent j child
  project : ∀ {frame : Frame D} {i p path start}, Projection frame i p path parent start →
    Projection frame i (.field_of p 0 j) (path ++ field j) child (start + offset)
  readable : Option (PLift (PartOf D parent .value offset child .value ∧
    ExactPart D parent offset child [(0,j)]))
  write : Unit → Option (PLift (WritablePart D parent offset child))

def Member.bytes {parent j} (m : Member D parent j) :=
  m.readable.map fun ok => PLift.up ok.down.1

def lookup (D : Declarations) (parent : Concrete) (j : Nat) : Option (Member D parent j) := do
  if plain : Layouts.plain D parent then
    match shape : shape_of D parent,types : variants_of D parent with
    | some s,some [ts] =>
      match one : s.variants with
      | [fs] =>
        match index : fs[j]?,ty : ts[j]? with
        | some f,some c =>
          if h : leb s.size (max_type_size D.target) = true ∧ fs.length = ts.length ∧
              (layout_of D c).isSome = true then
            have rep := Layouts.representation plain shape (by simp [if_small,only_if,h.1])
            have ls := Layouts.fields (k := 0) plain types shape (types := ts) (fs := fs) rfl
              (by rw [one]; rfl) h.2.1
            have child : layout_of D c = some f.layout := by
              have eq := congrArg (fun xs : List Layout => xs[j]?) ls
              simp only [List.getElem?_map,index,ty,Option.map_some,Option.some.injEq] at eq
              obtain ⟨_,layout⟩ := Option.isSome_iff_exists.mp h.2.2
              simp [eq,layout_for,layout]
            let l := layout_for D c
            let bytes : Option (PLift (PartOf D parent .value f.offset c .value ∧
                ExactPart D parent f.offset c [(0,j)])) :=
              if ok : f.offset + l.size ≤ s.size ∧ s.align % l.align = 0 ∧
                  f.offset % l.align = 0 ∧ bounded D (D.limits.max_type_depth + 1) c = true then
                let align := fun a (aligned : a % s.align = 0) =>
                  Nat.mod_eq_zero_of_dvd (Nat.dvd_add
                    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero ok.2.1) (Nat.dvd_of_mod_eq_zero aligned))
                    (Nat.dvd_of_mod_eq_zero ok.2.2.1))
                some ⟨PartOf.byValue rep one index child ok.1 align (bounded_sound ok.2.2.2),
                  ExactPart.field rep one index child ok.1 align (bounded_sound ok.2.2.2)⟩
              else none
            return ⟨c,f.offset,⟨s,fs,f,rep,one,index,child⟩,fun p =>
              .fieldOf p (by simp [HasLayout,layout_for,rep]) shape one index types ty,bytes,
              fun _ => bytes.bind fun read =>
                writable rep one (List.mem_of_getElem? index) child ls read.down.1⟩
          else none
        | _,_ => none
      | _ => none
    | _,_ => none
  else none

/-- Pair target fields with consecutive source fields. Equality of
    field types alone would miss different padding or alignment. -/
def supplies (D : Declarations) (parent : Concrete) (off : Nat) :
    (j : Nat) → (fs : List Field) → (ts : List Concrete) →
    fs.map Field.layout = ts.map (layout_for D) →
    Option (PLift (∀ f ∈ fs, SuppliedField D parent off f))
  | _,[],_,_ => some ⟨by simp⟩
  | _,_ :: _,[],_ => none
  | j,f :: fs,c :: ts,eq => do
    let equal := List.cons.inj eq
    let source ← lookup D parent j
    let part ← source.bytes
    if h : source.child = c ∧ source.offset = off + f.offset ∧
        bounded D (D.limits.max_type_depth + 1) c = true then
      let more ← supplies D parent off (j+1) fs ts equal.2
      return ⟨by
        rw [List.forall_mem_cons]
        refine ⟨⟨c,equal.1,?_,?_⟩,more.down⟩
        · rw [equal.1]; exact bounded_sound h.2.2
        · rw [← h.2.1,← h.1]; exact part.down⟩
    else none

def regroup (D : Declarations) (parent : Concrete) (off first : Nat) (child : Concrete) :
    Option (PLift (PartOf D parent .value off child .value)) := do
  if plain : Layouts.plain D child then
    match shape : shape_of D child,types : variants_of D child with
    | some s,some [ts] =>
      match one : s.variants with
      | [fs] =>
        if h : leb s.size (max_type_size D.target) = true ∧ fs.length = ts.length ∧
            variant_of_tag s 0 = some 0 ∧ tag_of_variant s 0 = none ∧
            s.untagged = some 0 ∧ s.tag.size = 0 ∧ fieldBounds s fs = true ∧
            off + s.size ≤ (layout_for D parent).size ∧ (layout_for D parent).align % s.align = 0 ∧
            off % s.align = 0 then
          have rep := Layouts.representation plain shape (by simp [if_small,only_if,h.1])
          have ls := Layouts.fields (k := 0) plain types shape (types := ts) (fs := fs) rfl
            (by rw [one]; rfl) h.2.1
          let fields ← supplies D parent off first fs ts ls
          return ⟨by
            obtain ⟨_,_,zero,no,tag,empty,good,size,align,base⟩ := h
            rw [fieldBounds_eq,Write.fitsFields,decide_eq_true_eq] at good
            exact PartOf.regroup rep one zero no tag empty size
              (fun a aligned => Nat.mod_eq_zero_of_dvd (Nat.dvd_add
                (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero align) (Nat.dvd_of_mod_eq_zero aligned))
                (Nat.dvd_of_mod_eq_zero base))) good.1 fields.down⟩
        else none
      | _ => none
    | _,_ => none
  else none

/-- Recover a subobject from a displaced address. Any load is
    confined to the part that was originally selected. -/
def rebase {D : Declarations} {parent src base c}
    (source : PartOf D parent src base c .value) (off : Nat) (target : Concrete) :
    Option (PLift (PartOf D parent src off target .value)) := do
  if h : off = base ∧ target = c then return ⟨by rw [h.1,h.2]; exact source⟩
  let .array_of elem count := c | none
  let .array_of part len := target | none
  let delta := off - base
  let first := delta / (layout_for D elem).size
  guard (elem = part ∧ first + len ≤ count)
  let group ← regroup D c delta first target
  if h : off = base + delta then
    return ⟨by rw [h]; exact source.trans group.down⟩
  else none

structure Subplace (F : Frame D) (p : Place) where
  root : Local
  parent : Concrete
  path : Path
  child : Concrete
  offset : Nat
  project : Projection F root p (.behind :: path) child offset
  part : PartOf D parent .value offset child .value
  trail : Storage.Linear.Trail
  exactPart : ExactPart D parent offset child trail
  write : Unit → Option (PLift (WritablePart D parent offset child))
  select : ∀ {hs}, (root,root,parent) ∈ hs → Selection F hs (fun _ => .value) root p path child .value

def select (frame : Frame D) : (p : Place) → Option (Subplace frame p)
  | .deref (.copy i) t =>
    match h : concrete (context_for frame) t with
    | some c =>
      some ⟨i,c,[],c,0,.base h,PartOf.refl,[],ExactPart.refl,fun _ => some ⟨WritablePart.refl⟩,
        fun mem => .whole mem h⟩
    | none => none
  | .field_of place 0 j => do
    let base ← select frame place
    let f ← lookup D base.child j
    let fits ← f.readable
    let part := base.part.trans fits.down.1
    return ⟨base.root,base.parent,base.path ++ field j,f.child,base.offset + f.offset,
      f.project base.project,part,base.trail ++ [(0,j)],base.exactPart.trans fits.down.2,fun _ => do
        let outer ← base.write ()
        let inner ← f.write ()
        return ⟨outer.down.trans inner.down⟩,
      fun mem => .field mem (f.project base.project) part⟩
  | _ => none

/-- Resolve a load relative to the place just written. A proper
    descendant must traverse checked product fields at every level. -/
structure Relative {F : Frame D} {w : Place} (base : Subplace F w) (p : Place) where
  path : Path
  child : Concrete
  delta : Nat
  trail : Storage.Linear.Trail
  project : Projection F base.root p (.behind :: path) child (base.offset + delta)
  exactPart : ExactPart D base.child delta child trail

def relative {F : Frame D} {w : Place} (base : Subplace F w)
    (p : Place) : Option (Relative base p) := do
  if same : w = p then
    return ⟨base.path,base.child,0,[],same ▸ base.project,ExactPart.refl⟩
  match atField : p with
  | .field_of prior 0 j =>
    let prev ← relative base prior
    let f ← lookup D prev.child j
    let fits ← f.readable
    return ⟨prev.path ++ field j,f.child,prev.delta + f.offset,prev.trail ++ [(0,j)],
      by rw [atField,← Nat.add_assoc]; exact f.project prev.project,
      prev.exactPart.trans fits.down.2⟩
  | _ => none

def Subplace.target {F : Frame D} {w : Place} (base : Subplace F w) (ready : Bool) :
    Option (PLift (WriteTarget D base.parent ready base.offset base.child)) := do
  if whole : base.offset = 0 ∧ base.parent = base.child then
    return ⟨by rw [whole.1,whole.2]; exact .whole⟩
  if h : ready then
    let part ← base.write ()
    return ⟨.field h part.down⟩
  else none

/-- A readable place may depend on a tag established for the enclosing
    home. A field of a sum is checked against its selected variant. -/
structure Readable (F : Frame D) (sources : Sources) (p : Place) where
  root : Local
  parent : Concrete
  path : Path
  child : Concrete
  offset : Nat
  project : Projection F root p (.behind :: path) child offset
  part : PartOf D parent (sources root) offset child .value
  exactPart : Option (Σ trail, PLift (ExactPartFrom D parent (sources root) offset child trail))
  write : Unit → Option (PLift (WritablePart D parent offset child (sources root)))

/-- One declared payload, with layout and decoding evidence for its
    variant. Reading and replacing a payload share this check. -/
structure Payload (D : Declarations) (parent : Concrete) (k j : Nat) where
  child : Concrete
  offset : Nat
  project : ∀ {frame : Frame D} {i p path start}, Projection frame i p path parent start →
    Projection frame i (.field_of p k j)
      (path ++ (List.replicate k Rattle.Typing.Side.right ++ field j)) child (start + offset)
  part : PartOf D parent (.selected k) offset child .value
  exactPart : ExactPartFrom D parent (.selected k) offset child [(k,j)]
  write : ∀ {d c}, WritablePart D child d c →
    Option (PLift (WritablePart D parent (offset + d) c (.selected k) (StillSelected D parent k)))

def payloadAt (D : Declarations) (parent : Concrete) (k j : Nat) :
    Option (Payload D parent k j) := do
  match shape : shape_of D parent,types : variants_of D parent with
  | some s,some vs =>
    match branch : s.variants[k]?,variant : vs[k]? with
    | some fs,some ts =>
      match index : fs[j]?,ty : ts[j]? with
      | some f,some c =>
        let l := layout_for D c
        if h : Layouts.plain D parent = true ∧
            leb s.size (max_type_size D.target) = true ∧ fs.length = ts.length ∧
            (layout_of D c).isSome = true ∧ f.offset + l.size ≤ s.size ∧
            s.align % l.align = 0 ∧ f.offset % l.align = 0 ∧
            bounded D (D.limits.max_type_depth + 1) c = true then
          have rep := Layouts.representation h.1 shape (by simp [if_small,only_if,h.2.1])
          have ls := Layouts.fields h.1 types shape variant branch h.2.2.1
          have placed : layout_of D c = some f.layout := by
            have eq := congrArg (fun xs : List Layout => xs[j]?) ls
            simp only [List.getElem?_map,index,ty,Option.map_some,Option.some.injEq] at eq
            obtain ⟨_,placed⟩ := Option.isSome_iff_exists.mp h.2.2.2.1
            simp [eq,layout_for,placed]
          have read : PartOf D parent (.selected k) f.offset c .value ∧
              ExactPartFrom D parent (.selected k) f.offset c [(k,j)] := by
            obtain ⟨_,_,_,_,fit,align,start,reads⟩ := h
            exact PartOf.selected rep branch index placed fit
              (fun _ aligned => Nat.mod_eq_zero_of_dvd (Nat.dvd_add
                (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero align) (Nat.dvd_of_mod_eq_zero aligned))
                (Nat.dvd_of_mod_eq_zero start))) (bounded_sound reads)
          return ⟨c,f.offset,
            fun base => .member base (by change HasLayout D parent; simp [HasLayout,layout_for,rep])
              shape branch index types variant ty,
            read.1,read.2,fun {_ _} => writablePayload rep branch (List.mem_of_getElem? index) placed ls read.1⟩
        else none
      | _,_ => none
    | _,_ => none
  | _,_ => none

/-- If every possible constructor supplies the same typed bytes, a
    read needs no hypothesis on the active tag. This gives neither a
    writable field nor an equality to a particular component. -/
def common {parent k j} (part : Payload D parent k j) :
    Option (PLift (PartOf D parent .value part.offset part.child .value)) := do
  match types : variants_of D parent with
  | some vs =>
    if ok : Encoding.compatible D parent vs = true ∧
        (List.range vs.length).all (fun i => (payloadAt D parent i j).any fun f =>
          decide (f.offset = part.offset ∧ f.child = part.child)) = true then
      return ⟨part.part.fits, part.part.aligned, by
        rintro base xs ⟨v,read,typed,_⟩
        obtain ⟨i,ts,values,rfl,hit,_⟩ := Encoding.decode types ok.1 typed
        have matchPart := List.all_eq_true.mp ok.2 i (List.mem_range.mpr
          (List.getElem?_eq_some_iff.mp hit).choose)
        simp only [Option.any_eq_true,decide_eq_true_eq] at matchPart
        obtain ⟨f,_,off,ty⟩ := matchPart
        rw [← off,← ty]
        exact f.part.decode base xs ⟨_,read,typed,Origin.tagged_iff.mpr ⟨_,_,rfl⟩⟩⟩
    else none
  | none => none

/-- A component of a sum can itself be a sum. A tag on one path
    permits only the matching projection. A read common to all
    variants has no exact component path and cannot restore links. -/
def payload {frame : Frame D} {sources : Sources} {p : Place}
    (base : Readable frame sources p) (k j : Nat) :
    Option (Readable frame sources (.field_of p k j)) := do
  let path := List.replicate k Rattle.Typing.Side.right ++ field j
  if let some ⟨trail,exactPart⟩ := base.exactPart then
    if active : (trail,k) ∈ (sources base.root).observations then
      let part ← payloadAt D base.child k j
      let outer := exactPart.down.selected base.part active
      return ⟨base.root,base.parent,base.path ++ path,part.child,base.offset + part.offset,
        part.project base.project,outer.trans part.part,
        some ⟨_,⟨exactPart.down.payload active part.exactPart⟩⟩,fun _ => do
          let top ← base.write ()
          let sub ← part.write .refl
          return ⟨top.down.transWith outer (sub.down.dropPost fun _ h => h.1)⟩⟩
  guard ((variants_of D base.child).any fun vs => vs.length > 1)
  let part ← payloadAt D base.child k j
  let bytes ← common part
  return ⟨base.root,base.parent,base.path ++ path,part.child,base.offset + part.offset,
    part.project base.project,base.part.trans bytes.down,none,fun _ => none⟩

def readable (frame : Frame D) (sources : Sources) : (p : Place) → Option (Readable frame sources p)
  | .field_of p k j => do
    let outer ← readable frame sources p
    if let some member := payload outer k j then return member
    if zero : k = 0 then
      let f ← lookup D outer.child j
      let fits ← f.readable
      let precise := outer.exactPart.map fun ⟨trail,pr⟩ =>
        (⟨trail ++ [(0,j)],⟨pr.down.trans fits.down.2⟩⟩ :
          Σ t, PLift (ExactPartFrom D outer.parent (sources outer.root) (outer.offset + f.offset) f.child t))
      return ⟨outer.root,outer.parent,outer.path ++ field j,f.child,outer.offset + f.offset,
        zero.symm ▸ f.project outer.project, outer.part.trans fits.down.1,precise,fun _ => do
          let parent ← outer.write ()
          let child ← f.write ()
          return ⟨parent.down.trans child.down⟩⟩
    else none
  | p => do
    let slot ← select frame p
    return ⟨slot.root,slot.parent,slot.path,slot.child,slot.offset,slot.project,slot.part.forget,
      some ⟨slot.trail,⟨slot.exactPart.under⟩⟩,fun _ => (slot.write ()).map fun h => ⟨h.down.forget⟩⟩

end Rust.Coverage.Products
