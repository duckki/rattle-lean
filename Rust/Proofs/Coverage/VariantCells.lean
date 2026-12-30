-- Local: Check reads inside a single changing input field.
module

public import Rust.Proofs.Coverage.Products
public import Rust.Logic.Typing.Storage.Linear
public import Rust.Proofs.Typing.Storage.Linear

@[expose] public section
namespace Rust.Coverage.VariantCells
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.Storage Rust.Storage.Linear Rust.References Rust.Transfers

/-- Search only suffixes of the actual field path. The location
    proof checks the entire path from the pointer, while the byte
    proof starts at the independently owned subobject. -/
def trail : Place → Trail
  | .field_of p k j => trail p ++ [(k,j)]
  | _ => []

structure ProjectionPart (D : Declarations) (c : Concrete) (tag : Option Nat) where
  off : Nat
  child : Concrete
  bytes : PartOf D c (viewOrigin tag) off child .value

def step (D : Declarations) (c : Concrete) (tag : Option Nat) (k j : Nat) :
    Option (ProjectionPart D c tag) := do
  if active : tag = some k then
    if let some field := Products.payloadAt D c k j then
      return ⟨field.offset,field.child,by rw [active]; exact field.part⟩
  guard (k == 0)
  let field ← Products.lookup D c j
  let bytes ← field.bytes
  return ⟨_,_,bytes.down.forget⟩

def project (D : Declarations) (c : Concrete) (tag : Option Nat) :
    Trail → Option (ProjectionPart D c tag)
  | [] => some ⟨0,c,PartOf.refl.forget⟩
  | (k,j) :: rest => do
    let first ← step D c tag k j
    let more ← project D first.child none rest
    return ⟨_,_,first.bytes.trans more.bytes⟩

def part (D : Declarations) (cell : CellView) (p : Place) (offset : Nat) (child : Concrete) :
    Option (Σ off, PLift (offset = cell.offset + off ∧
      PartOf D cell.ty (.tags cell.tags) off child .value)) := do
  let path := trail p
  (List.range (path.length + 1)).findSome? fun n => do
    let piece ← project D cell.ty cell.variant (path.drop n)
    -- A displaced address can select a shorter subarray. The
    -- intermediate decode must be justified by this same tag.
    let off := offset - cell.offset
    if h : offset = cell.offset + off then
      let part ← Products.rebase piece.bytes off child
      return ⟨off,⟨h,part.down.weaken (viewSelected cell)⟩⟩
    else none

/-- Continue a checked replacement through product fields while
    retaining the postcondition of the outermost replacement. -/
def descendWrite {D : Declarations} {parent src post} (target : Concrete) (offset : Nat) :
    Trail → ∀ {off c}, WritablePart D parent off c src post →
      Option (PLift (WritablePart D parent offset target src post))
  | [],off,c,part =>
    if h : offset = off ∧ target = c then some ⟨by rw [h.1,h.2]; exact part⟩ else none
  | (k,j) :: rest,_,c,part => do
    guard (k = 0)
    let field ← Products.lookup D c j
    let child ← field.write ()
    descendWrite target offset rest (part.trans child.down)

/-- Start at the selected constructor and check all intervening
    product layouts, the precise byte displacement and the child type. -/
def writeSelected (D : Declarations) (parent : Concrete) (tag : Nat) (p : Place)
    (off : Nat) (c : Concrete) :
    Option (PLift (WritablePart D parent off c (.selected tag) (StillSelected D parent tag))) := do
  let path := trail p
  (List.range path.length).findSome? fun n => do
    let (k,j) :: rest := path.drop n | none
    guard (k = tag)
    let field ← Products.payloadAt D parent tag j
    let d := off - field.offset
    if h : field.offset + d = off then
      let inner ← descendWrite c d rest (WritablePart.refl (D := D) (c := field.child))
      let part ← field.write inner.down
      return ⟨h ▸ part.down⟩
    else none

def writePart (D : Declarations) (x : VariantPayload) (p : Place) (off : Nat) (c : Concrete) :=
  writeSelected D x.ty x.tag p off c

/-- Recover the exact update through an enclosing product even when
    the instruction uses a temporary address of the selected field. -/
def productPath (D : Declarations) (parent : Concrete) :
    (path : Trail) → Option (Σ off, Σ child, PLift
      (WritablePart D parent off child ∧ ExactPart D parent off child path))
  | [] => some ⟨0,parent,⟨.refl,.refl⟩⟩
  | (0,j) :: more => do
    let field ← Products.lookup D parent j
    let first ← field.readable
    let write ← field.write ()
    let ⟨d,t,rest⟩ ← productPath D field.child more
    return ⟨field.offset + d,t,⟨write.down.trans rest.down.1,first.down.2.trans rest.down.2⟩⟩
  | _ => none

/-- Replacing the payload must re-establish the published constructor
    at the same precise trail in the enclosing value. -/
def writeView (D : Declarations) (p : Place) (off : Nat) (c : Concrete) :
    (cell : CellView) → Option (PLift
      (WritablePart D cell.ty off c (.tags cell.tags) (cell.accept D)))
  | ⟨_,parent,none,[(path,k)],[]⟩ => do
    let ⟨start,t,part⟩ ← productPath D parent path
    let d := off - start
    if eq : start + d = off then
      let update ← writeSelected D t k p d c
      return ⟨by
        rw [← eq]
        have projected := part.down.2.under (src := .tags [(path,k)])
        have view := projected.selected part.down.1.read.forget (List.mem_singleton_self _)
        refine part.down.1.liftPost part.down.2 view update.down (fun _ h => h.1) ?_
        intro v w typed seen ok
        refine ⟨typed,trivial,?_,by simp⟩
        intro a mem
        obtain rfl := List.mem_singleton.mp mem
        obtain ⟨fs,rfl⟩ := ok.2
        exact ⟨_,fs,seen⟩⟩
    else none
  | _ => none

end Rust.Coverage.VariantCells
