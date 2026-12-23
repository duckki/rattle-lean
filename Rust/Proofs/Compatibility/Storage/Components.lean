-- Local: Read a Rust stack field from its enclosing Rattle allocation and restore the frame.
module

public import Rust.Proofs.Compatibility.Storage.Homes

@[expose] public section
namespace Rust.Storage

open Rattle Rattle.Language Rattle.Assertions Rattle.Denotation Rattle.Triples
open Rattle.Triples.State Rattle.Sep.Statements Rust.References Rust.Transfers Rust.Proofs
open Rust.Borrow.Places

variable {D : Declarations} {parent c : Concrete} {src o : Origin} {off : Nat}

/-- Nested selections compose without a second copy of the parent's bytes. -/
theorem PartOf.trans {next : Concrete} {t : Origin} {d : Nat}
    (outer : PartOf D parent src off c o) (inner : PartOf D c o d next t)
    : PartOf D parent src (off + d) next t := by
  constructor
  · have := outer.fits
    have := inner.fits
    omega
  · intro a h
    rw [← Nat.add_assoc]
    exact inner.aligned _ (outer.aligned _ h)
  · intro base xs valid
    have h := inner.decode _ _ (outer.decode base xs valid)
    rw [show from_offset (off + d) xs = from_offset d (from_offset off xs) by
      funext i; simp [from_offset,Nat.add_assoc]]
    exact h

private theorem partition (C : Type) (p : Pointer) (xs : Bytes)
    {n size : Nat} (fits : off + n ≤ size)
    : ∃ rest,
        bytes_at C .whole p size xs
        = bytes_at C .whole (offset_by p off) n (from_offset off xs) ∗ rest := by
  let k := size - (off + n)
  have total : size = off + (n + k) := by unfold k; omega
  rw [total,bytes_append,bytes_append C _ _ n k]
  exact ⟨_,by rw [← sep_assoc,sep_comm (bytes_at C .whole p off xs),sep_assoc]⟩

variable {C : Type} {F : Frame D} {L : Logic (space C)} {claim : Claim} {m : RunClaims}
  {homes : Homes} {base : Local → Pointer} {slots : Slots C} {l : Locals}
  {sources : Sources} {init : Local → Bool} {i x : Local} {place : Place} {path : Path}

theorem Selection.base_origin {a : Local} {ty : Ty}
    (sel : Selection F homes sources i (.deref (.copy a) ty) path c o)
    : sources i = o := by
  cases sel
  rfl

/-- A load can temporarily separate the requested byte interval. Keeping
    the very same bytes allows reassembly of every enclosing product. -/
theorem Selection.read (sel : Selection F homes sources i place path c o)
    (machine : L.machine_state = machine_state C m)
    (inv : Installed D base homes slots l) (ready : init i = true)
    (layout : HasLayout D c) (dest : local_type F x = some c)
    : Triple L claim (slots sources init)
        (run_statement (context_for F) F.locals (.assign x (.load place)) l)
        (fun r =>
          given (∃ v, HoldsValue D base o c v ∧ r = .normally (Denotation.update l x v))
            (slots sources init)) := by
  cases sel with
  | whole mem typeOf =>
      obtain ⟨_,addr,_,home⟩ := inv _ _ _ mem
      exact read_home machine ready home ((Projection.base typeOf).locate addr) layout dest
  | @field a parent place path off c o n mem proj part =>
      obtain ⟨p,addr,_,home⟩ := inv _ _ _ mem
      obtain ⟨rest,eq,_⟩ := home sources init
      rw [eq,ready]
      apply (Read.load_from (accept := HoldsValue D base o c) (fun _ h => h.1)
        machine (proj.locate addr) layout dest ?_).sound
      rintro view bank ⟨left,right,join,⟨p',q,bytes,⟨same,aligned,decoded⟩,owns⟩,carried⟩
      cases same
      obtain ⟨other,split⟩ := partition C p bytes part.fits
      have raw : (bytes_at C .whole p (layout_for D parent).size bytes ∗ rest).holds view bank :=
        ⟨left,right,join,owns,carried⟩
      rw [split,sep_assoc] at raw
      refine ⟨.whole,from_offset off bytes,other ∗ rest,part.aligned _ aligned,
        part.decode _ _ decoded,raw,?_⟩
      rw [← sep_assoc,← split]
      rintro u r ⟨x,y,h,hx,hy⟩
      exact ⟨x,y,h,⟨p,q,bytes,⟨rfl,aligned,decoded⟩,hx⟩,hy⟩

end Rust.Storage
