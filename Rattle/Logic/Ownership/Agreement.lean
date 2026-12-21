-- Reference: rattle/logic/types/src/Alive.antt
-- Reference: rattle/logic/sep/src/State/Blocks.antt
-- Reference: rattle/logic/sep/src/State/Bytes.antt
module

public import Rattle.Logic.Ownership.Setting
public import Rattle.Logic.Assertions.GhostLaws

@[expose] public section
namespace Rattle.Ownership
open Rattle.Assertions Rattle.Triples.State Rattle.Machine
variable {C : Type}

-- Cell zero always records whether the atom is live. The cells beyond
-- zero may instead contain knowledge inherited from a borrower.
theorem alive_excludes_dead (a : Nat) (q : Portion) (κ : Lifetime)
    : Entails (sep (atom_alive C a q) (atom_dead_for C κ a)) never := by
  rintro _ _ ⟨_,_,j,⟨_,_,_,_,jl,hl,_⟩,_,_,_,_,jd,hd,_⟩
  obtain ⟨_,bad,_⟩ := (j Table.atoms a 0 0).sub
    ((hl a 0 0).extend (jl Table.atoms a 0 0))
    ((hd a 0 0).extend (jd Table.atoms a 0 0))
  simp only [is_seen, Ghost.fragment] at bad
  cases bad

private theorem held_atom (α : Lifetime) (q : Nat → Portion) {a : Nat} (ha : a ∈ α)
    : Entails (Stored.token_alive C α q) (someA (atom_alive C a)) := by
  induction α generalizing q with
  | nil => cases ha
  | cons b rest ih =>
      rintro v r ⟨x,y,j,hx,hy⟩
      cases ha with
      | head => exact ⟨q 0,(atom_alive C a (q 0)).mono (fun _ => id) j hx⟩
      | tail _ mem =>
          obtain ⟨p,hp⟩ := ih (fun i => q (i+1)) mem v y hy
          exact ⟨p,(atom_alive C a p).mono (fun _ => id) ((space C).comm j) hp⟩

theorem token_excludes_dead (τ : Token) (κ : Lifetime) (shorter : τ.lifetime ⊑ κ)
    : Entails (sep (Stored.token_alive C τ.lifetime τ.portions) (dead C κ)) never := by
  rintro v r ⟨x,y,j,hx,a,ha,hy⟩
  obtain ⟨p,hp⟩ := held_atom (C := C) τ.lifetime τ.portions (shorter a ha) v x hx
  exact alive_excludes_dead (C := C) a p κ v r ⟨x,y,j,hp,hy⟩

theorem live_token_excludes_dead (interpret : C → Pred C) (D : Language.Declarations)
    (m : RunClaims) (contracts : Contracts C) (τ : Token) (κ : Lifetime)
    (shorter : τ.lifetime ⊑ κ)
    : let S := Stored.setting interpret D m contracts
      Entails (sep (Typing.alive S τ) (S.dead κ)) never := by
  exact token_excludes_dead (C := C) τ κ shorter

end Rattle.Ownership

namespace Rattle.Triples.State
open Rattle.Assertions Rattle.Machine Rattle.Language Rattle.Memory Rattle.Ownership
variable {C : Type}

private theorem matches_byte {q : Share} {x : Byte} {s : Stored}
    (h
      : ∀ k,
          ∃ c,
            Ghost.Join (Ghost.fragment (kept_piece s k))
              (Ghost.fragment (value_piece q x k)) c)
    : ∃ writable, s = .stored x writable ∧ (q = .whole → writable = true) := by
  obtain ⟨_,first⟩ := h 0
  cases s with
  | absent => cases first
  | stored y writable =>
      have same : y = x := by cases first; rfl
      refine ⟨writable,by rw [same],?_⟩
      rintro rfl
      cases writable with
      | true => rfl
      | false =>
          obtain ⟨_,second⟩ := h 1
          cases second.comm.remaining

/-- Any nonzero share identifies the live byte. A full share also rules
    out a read-only block. -/
theorem byte_agrees (m : RunClaims) (w : World) (n : Nat) (q : Share)
    (p : Pointer) (x : Byte)
    : Entails (sep (machine_state C m w n) (byte_at C q p x))
        (given
          (∃ id block,
            block_id p = some id
            ∧ w.memory[id]? = some block
            ∧ has_address block p.address = true
            ∧ block.contents p.address = x
            ∧ (q = .whole → block.writable = true))
          emp) := by
  rintro _ _ ⟨_,_,j,⟨_,_,jh,⟨_,_,jb,⟨_,_,_,jv,hv,_⟩,_⟩,_⟩,
    i,hi,_,_,ja,⟨_,_,js,hs,_⟩,_⟩
  have inside : in_range (range p.address 1) p.address = true := by
    simp [in_range,range,end_of,leb,ltb,Nat.ble_eq,Nat.blt_eq]
  have match_at (k : Nat) : ∃ c,
      Ghost.Join (Ghost.fragment (kept_piece (contents_of w.memory i p.address) k))
        (Ghost.fragment (value_piece q x k)) c := by
    have machine := ((hv i p.address k).extend (jv Table.bytes i p.address k)).extend
      (jb Table.bytes i p.address k)
    have user := (hs i p.address k).extend (js Table.bytes i p.address k)
    obtain ⟨c,agree,_⟩ := (j Table.bytes i p.address k).sub
      (machine.extend (jh Table.bytes i p.address k))
      (user.extend (ja Table.bytes i p.address k))
    simp [inside] at agree
    exact ⟨c,agree⟩
  obtain ⟨writable,eq,write⟩ := matches_byte match_at
  unfold contents_of at eq
  cases e : w.memory[i]? with
  | none => simp [e,stored_in] at eq
  | some b =>
      simp only [e,stored_in] at eq
      split at eq
      · next live =>
          cases eq
          exact ⟨⟨i,b,hi,e,live,rfl,write⟩,trivial⟩
      · contradiction

/-- The right to free a block determines its provenance, kind, start and
    size, and is incompatible with a freed or unallocated block. -/
theorem allocation_live (m : RunClaims) (w : World) (n : Nat) (kind : BlockKind)
    (p : Pointer) (size : Nat)
    : Entails (sep (machine_state C m w n) (allocation C kind p size))
        (given
          (∃ id block,
            block_id p = some id
            ∧ w.memory[id]? = some block
            ∧ block.live = true
            ∧ block.kind = kind
            ∧ block.addresses = range p.address size)
          emp) := by
  rintro v r ⟨x,y,j,⟨_,_,jh,⟨_,_,jb,_,_,_,jl,⟨_,_,_,ja,_,_,_,jp,hp,_⟩,_⟩,_⟩,i,hi,ha⟩
  have machine := ((((hp i 0 0).extend (jp Table.blocks i 0 0)).extend
    (ja Table.blocks i 0 0).comm).extend (jl Table.blocks i 0 0)).extend
      (jb Table.blocks i 0 0).comm
  obtain ⟨_,agree,_⟩ := (j Table.blocks i 0 0).sub
    (machine.extend (jh Table.blocks i 0 0)) (ha i 0 0)
  simp only [ite_eq_left, shapes] at agree
  cases e : w.memory[i]? with
  | none =>
      simp only [e,Option.map_none,block_piece,Ghost.fragment] at agree
      cases agree
  | some b =>
      cases live : b.live <;>
        simp only [e,Option.map_some,block_piece,Ghost.fragment,live,Bool.false_eq_true,
          ite_false,ite_true] at agree
      · cases agree
      · have eq
            : BlockState.in_use b.kind b.addresses
              = .in_use kind (range p.address size) := by
          generalize (range p.address size) = addr at *
          cases agree
          rfl
        injection eq with kindEq rangeEq
        exact ⟨⟨i,b,hi,e,live,kindEq,rangeEq⟩,trivial⟩

end Rattle.Triples.State
