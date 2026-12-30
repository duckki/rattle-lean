-- Local: Construct each stack home from fresh storage and retain it through transfers.
module

public import Rust.Proofs.Compatibility.Storage.Transfers

@[expose] public section
namespace Rust.Storage
open Rattle Rattle.Language Rattle.Assertions Rattle.Denotation Rattle.Triples
open Rattle.Triples.State Rattle.Sep.Statements Rust.References Rust.Transfers Rust.Proofs
open Rust.Borrow.Places Rust.Borrow.Flow Rust.Compatibility

variable {base : Local → Pointer} {C : Type} {D : Declarations}
  {homes : Homes} {l : Locals}
  {slots : Slots C}

/-- Each address register still points at the allocation for its source local. -/
def Installed (D : Declarations) (base : Local → Pointer)
    (homes : Homes) (slots : Slots C) (l : Locals) :=
  ∀ i a c,
    (i,a,c) ∈ homes
    → ∃ p,
        l a = some (.ptr p)
        ∧ (0 < p.address ∧ p.address + (layout_for D c).size < address_space D.target)
        ∧ Home D base slots i c p

theorem Installed.preserve {x : Local} {v : Value}
    (haveSlots : Installed D base homes slots l) (keep : Preserves homes x)
    : Installed D base homes slots (Denotation.update l x v) := by
  intro i a c member
  simpa [Denotation.update,eqb,keep _ _ _ member] using haveSlots _ _ _ member

/-- Neither part of a slot's history matters outside the allocated homes. -/
def LocalTo (homes : Homes) (slots : Slots C) :=
  ∀ (s t : Sources) (u v : Local → Bool),
    (∀ i a c, (i,a,c) ∈ homes → s i = t i ∧ u i = v i) → slots s u = slots t v

def extend (D : Declarations) (base : Local → Pointer)
    (slots : Slots C) (i : Local) (c : Concrete) (p : Pointer)
    (sources : Sources) (init : Local → Bool) :=
  contents C D base (sources i) c p (init i)
  ∗ allocation C .stack p (layout_for D c).size
  ∗ slots sources init

theorem Installed.stack {i a c p} {tracked : Homes} (haveSlots : Installed D base homes slots l)
    (included : homes ⊆ tracked) (constant : LocalTo tracked slots)
    (fresh : ∀ j b d, (j,b,d) ∈ tracked → i ≠ j)
    (keep : Preserves homes a)
    (bounds : 0 < p.address ∧ p.address + (layout_for D c).size < address_space D.target)
    : Installed D base ((i,a,c) :: homes) (extend D base slots i c p)
        (Denotation.update l a (.ptr p)) := by
  intro j b d member
  rcases List.mem_cons.mp member with eq | old
  · obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
    refine ⟨p,by simp [Denotation.update,eqb],bounds,?_⟩
    intro sources init
    refine ⟨_,rfl,?_⟩
    intro o
    have same : slots (replace sources j o) (Transfers.set init j) = slots sources init :=
      constant _ _ _ _ (fun k r t h => by simp [replace,Transfers.set,Ne.symm (fresh k r t h)])
    simp [extend,same,Transfers.set,contents,replace]
  obtain ⟨q,addr,valid,home⟩ := haveSlots _ _ _ old
  refine ⟨q,by simp [Denotation.update,eqb,keep _ _ _ old,addr],valid,?_⟩
  intro sources init
  obtain ⟨rest,before,after⟩ := home sources init
  refine ⟨
    contents C D base (sources i) c p (init i)
    ∗ allocation C .stack p (layout_for D c).size
    ∗ rest,?_,?_
  ⟩
  · rw [extend,before]; ac_rfl
  · intro o
    rw [extend,after,
      show replace sources j o i = sources i by simp [replace,fresh _ _ _ (included old)],
      show Transfers.set init j i = init i by simp [Transfers.set,fresh _ _ _ (included old)]]
    ac_rfl

end Rust.Storage
