-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rust.Proofs.Compatibility.References.Spec
public import Rattle.Logic.Assertions.Separation

import Rattle.Logic.Assertions.GhostLaws
import Rust.Proofs.Compatibility.References.Read

@[expose] public section
namespace Rust.References
open Rattle Rattle.Assertions Rattle.Triples.State Rattle.Language Rattle.Ownership

variable {C : Type} {q : Share} {p : Pointer} {xs : Bytes} {n : Nat}

private theorem split_pair {P Q A B : Pred C}
    (first : Entails P (A ∗ A)) (second : Entails Q (B ∗ B))
    : Entails (P ∗ Q) ((A ∗ B) ∗ (A ∗ B)) := by
  rw [show (A ∗ B) ∗ (A ∗ B) = (A ∗ A) ∗ (B ∗ B) by ac_rfl]
  exact frame first second

private theorem split_byte {x : Byte}
    : Entails (byte_at C q p x) (byte_at C (.half q) p x ∗ byte_at C (.half q) p x) := by
  rintro v r ⟨b,id,h⟩
  let l : Machine.Location := ⟨b,range p.address 1⟩
  have divide : Entails (span_at C q l (fun _ => x))
      (span_at C (.half q) l (fun _ => x) ∗ span_at C (.half q) l (fun _ => x)) := by
    apply split_pair
    · apply Ghost.split
      intro i a k
      dsimp only
      by_cases hit : i = l.block ∧ in_range l.addresses a = true <;> simp only [hit, ↓reduceIte]
      · cases k <;> exact .in_halves _ _
      exact .to_first _
    · rintro view bank ⟨V,more⟩
      let tokens := fun q => over C .accesses l
        (fun _ k => if V k then none else some (q,false))
      have parts : Entails (tokens q) (tokens (.half q) ∗ tokens (.half q)) := by
        apply Ghost.split
        intro i a k
        dsimp only
        split
        · split
          · exact .to_first _
          exact .in_halves _ _
        exact .to_first _
      have vis : Entails (seen V : Pred C) (seen V ∗ seen V) :=
        fun _ bank h => ⟨_,_,(space C).right_unit bank,h,h⟩
      obtain ⟨a,d,j,one,two⟩ := split_pair parts vis view bank more
      exact ⟨a,d,j,⟨V,one⟩,⟨V,two⟩⟩
  have addr : Entails (var C .addresses p.address q ())
      (var C .addresses p.address (.half q) () ∗ var C .addresses p.address (.half q) ()) := by
    apply Ghost.split
    intro i a k
    split
    · exact .in_halves _ _
    exact .to_first _
  obtain ⟨a,d,j,one,two⟩ := split_pair divide addr v r h
  exact ⟨a,d,j,⟨b,id,one⟩,⟨b,id,two⟩⟩

theorem split_bytes
    : Entails (bytes_at C q p n xs)
        (bytes_at C (.half q) p n xs ∗ bytes_at C (.half q) p n xs) := by
  induction n with
  | zero => exact fun _ r _ => ⟨_,_,(space C).right_unit r,trivial,trivial⟩
  | succ n ih => exact split_pair split_byte ih

/-- The parent and shared child each get half of the original share.
    Both see the same bytes and the same past accesses. -/
theorem share_readable {D : Declarations} {c : Concrete} {v : Value}
    : Entails (Readable C D c v) (Readable C D c v ∗ Readable C D c v) := by
  rintro view bank ⟨p,q,xs,h,bytes⟩
  obtain ⟨a,b,j,one,two⟩ := split_bytes (C := C) (q := q) (p := p) (xs := xs)
    (n := (Sep.Statements.layout_for D c).size) view bank bytes
  exact ⟨a,b,j,⟨p,_,xs,h,one⟩,⟨p,_,xs,h,two⟩⟩

/-- A writable argument can be used wherever read permission suffices. -/
theorem as_readable {D : Declarations} {c : Concrete} {v : Value} {exclusive : Bool}
    : Entails (Referent C D c exclusive v) (Readable C D c v) := by
  rintro u r ⟨p,q,bs,ok,own⟩
  exact ⟨p,if exclusive then .whole else q,bs,ok,own⟩

private theorem address_at {i : Nat} (hi : i < n)
    : Entails (bytes_at C q p n xs) (var C .addresses (p.address + i) q ()) := by
  apply (Rust.References.Read.each_at hi).then'
  rintro u r ⟨_,_,h⟩
  exact Rust.References.Read.right u r h

/-- A full byte share excludes any separate reader of an overlapping
    byte. This uses the address token, even for distinct pointer tags. -/
theorem exclusive_bytes {p' : Pointer} {ys : Bytes} {m i j : Nat} (hi : i < n)
    (hj : j < m) (same : p.address + i = p'.address + j)
    : Entails (bytes_at C .whole p n xs ∗ bytes_at C q p' m ys) never := by
  apply (frame (address_at hi) (address_at hj)).then'
  rw [same]
  rintro u r ⟨a,b,join,full,part⟩
  let addr := p'.address + j
  obtain ⟨_,conflict,_⟩ := (join .addresses addr 0 0).sub (full addr 0 0) (part addr 0 0)
  simp [addr,Ghost.fragment] at conflict
  have := conflict.remaining
  contradiction

theorem writable_exclusive {D : Declarations} {c : Concrete} {v : Value}
    (pos : 0 < (Sep.Statements.layout_for D c).size)
    : Entails (Writable C D c v ∗ Readable C D c v) never := by
  rintro u r ⟨a,b,j,⟨p,_,xs,⟨rfl,_⟩,full⟩,⟨p',q,ys,⟨same,_⟩,read⟩⟩
  cases same
  exact exclusive_bytes (C := C) (p := p) (p' := p) (xs := xs) (ys := ys)
    (q := q) pos pos rfl u r ⟨a,b,j,full,read⟩

end Rust.References
