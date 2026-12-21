-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/State/Initial.antt
-- Reference: rattle/logic/sep/src/State/Bytes.antt
-- Initial rights to the actual encoded bytes, split by address.
module

public import Rattle.Logic.Sep.Adequate.Loading

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Memory
  Rattle.Triples Rattle.Triples.State Rattle.Ownership
open Rattle.Triples.State.Fresh (Bank view)

variable {C : Type} {m : RunClaims} {p : Program} {z : Placement p.declarations.target}
  {mem : Memory} {item : Static} {items : List Static}

def share_of (writable : Bool) : Share := if writable then .whole else .half .whole

def static_bytes (C : Type) (p : Program) (z : Placement p.declarations.target)
    (item : Static) :=
  someA
    fun x : Loaded p z item =>
      someA
        fun q =>
          given (static_from p z item.id = some q)
            (bytes_at C (share_of item.writable) q x.layout.size x.bytes)

def statics_bytes (C : Type) (p : Program) (z : Placement p.declarations.target)
    : List Static → Pred C
  | [] => emp
  | first :: rest => static_bytes C p z first ∗ statics_bytes C p z rest

namespace Statics

def offered : State.Stored → Nat → Ghost.Cell (Option Byte)
  | .absent, _ => .empty
  | .stored x w, k => Ghost.fragment (value_piece (share_of w) x k)

def grants (C : Type) (mem : Memory) : Bank C
  | .bytes, i, a, k => offered (contents_of mem i a) k
  | .accesses, i, _, _ =>
      if (shapes mem i).isNone then .empty else .part Ghost.full false
  | .addresses, a, _, _ =>
      if (Fresh.spare mem a).isNone then .part Ghost.full () else .empty
  | _, _, _, _ => .empty

variable {r : Bank C}

def HasByte (r : Bank C) (b a : Nat) (w : Bool) (x : Byte) :=
  (∀ k, r Table.bytes b a k = Ghost.fragment (value_piece (share_of w) x k))
  ∧ (∀ k, r Table.accesses b a k = .part Ghost.full false)
  ∧ (∀ j k, r Table.addresses a j k = .part Ghost.full ())

def HasBlock (r : Bank C) (b : Nat) (x : Block) :=
  ∀ a, has_address x a = true → HasByte r b a x.writable (x.contents a)

theorem contains {X : Type} (w : Bool) (x : X)
    : Ghost.contains (.part (Ghost.weight (share_of w)) x) (.part Ghost.full x) := by
  cases w with
  | true => exact ⟨_,.left _⟩
  | false =>
      exact ⟨
        .part (Ghost.half Ghost.full) x,
        .parts
          (by
            change (Ghost.half Ghost.full).amount + (Ghost.half Ghost.full).amount = _; simp only [Ghost.half]; grind)
      ⟩

private theorem one {b a : Nat} {w : Bool} {x : Byte} (h : HasByte r b a w x)
    : (byte_at C (share_of w) (pointer_into b a) x).holds view r := by
  refine ⟨b,rfl,?_⟩
  apply Fresh.split [.bytes,.accesses]
  · apply Fresh.split [.bytes]
    · intro i j k
      change Ghost.contains
        (Ghost.fragment (if i = b ∧ in_range (range a 1) j then
          value_piece (share_of w) x k else none)) (r Table.bytes i j k)
      split
      · rename_i l
        simp [in_range,range,end_of,leb,ltb] at l
        obtain ⟨rfl,lo,hi⟩ := l
        rw [show j = a by omega,h.1]
        exact ⟨_,.left _⟩
      exact ⟨_,.right _⟩
    refine ⟨view,?_⟩
    apply Fresh.split [.accesses]
    · intro i j k
      change Ghost.contains (Ghost.fragment (if i = b ∧ in_range (range a 1) j then
        some (share_of w,false) else none)) (r Table.accesses i j k)
      split
      · rename_i l
        simp [in_range,range,end_of,leb,ltb] at l
        obtain ⟨rfl,lo,hi⟩ := l
        rw [show j = a by omega,h.2.1]
        exact contains _ _
      exact ⟨_,.right _⟩
    exact fun _ => id
  intro i j k
  change Ghost.contains (Ghost.fragment (if i = a then some (share_of w,()) else none))
    (r Table.addresses i j k)
  split
  · subst i; rw [h.2.2]; exact contains _ _
  exact ⟨_,.right _⟩

private def addr : Table → Nat → Nat → Nat
  | .addresses, i, _ => i
  | _, _, a => a

private def pick (r : Bank C) (f : Nat → Bool) : Bank C :=
  fun t i j k => if f (addr t i j) then r t i j k else .empty

private theorem divide (f : Nat → Bool) {P Q : Pred C}
    (l : P.holds view (pick r f)) (a : Q.holds view (pick r (fun i => !(f i))))
    : (P ∗ Q).holds view r := by
  refine ⟨_,_,?_,l,a⟩
  intro t i j k
  unfold pick
  dsimp only
  by_cases e : f (addr t i j) = true <;> simp [e] <;> first | exact .left _ | exact .right _

private theorem keep {b a : Nat} {w : Bool} {x : Byte} {f : Nat → Bool}
    (h : HasByte r b a w x) (e : f a = true)
    : HasByte (pick r f) b a w x := by simpa [HasByte,pick,addr,e] using h

private theorem span {b a n : Nat} {bytes : Bytes} {w : Bool}
    (h : ∀ i, i < n → HasByte r b (a + i) w (bytes i))
    : (bytes_at C (share_of w) (pointer_into b a) n bytes).holds view r := by
  induction n generalizing r with
  | zero => trivial
  | succ n ih =>
      apply divide (fun j => j == a+n)
      · exact one (a := a+n) (keep (h n (by omega)) (by simp))
      apply ih
      intro i lt
      exact keep
        (h i (by omega))
        (by simp; omega)

theorem available {i b} (get : mem[i]? = some b) : HasBlock (grants C mem) i b := by
  intro a addr
  have spare : Fresh.spare mem a = none := by
    simp [Fresh.spare]; exact ⟨b,List.mem_of_getElem? get,addr⟩
  refine ⟨?_,?_,?_⟩
  · intro k
    change offered (contents_of mem i a) k = _
    simp [contents_of,stored_in,get,addr,offered]
  · intro k
    change (if (shapes mem i).isNone then Ghost.Cell.empty else .part Ghost.full false) = _
    simp [shapes,get]; rfl
  · intro j k
    change (if (Fresh.spare mem a).isNone then Ghost.Cell.part Ghost.full () else .empty) = _
    rw [spare]; rfl

private theorem pieces {tail : Memory} (loaded : LoadedList p z items tail)
    (stock
      : ∀ b ∈ tail,
          ∃ i,
            position_of
                (match b.kind with
                  | .static id => id
                  | _ => 0)
                p.statics
              = some i
            ∧ HasBlock r i b)
    : (statics_bytes C p z items).holds view r := by
  induction loaded generalizing r with
  | nil => trivial
  | @cons item items mem x apart _ ih =>
      obtain ⟨i,pos,has⟩ := stock x.block List.mem_cons_self
      change position_of item.id p.statics = some i at pos
      apply divide (has_address x.block)
      · refine ⟨x,pointer_into i (z.of_static item.id),by simp [static_from,pos],?_⟩
        apply span
        intro j hj
        have yes : has_address x.block (z.of_static item.id + j) = true := by
          simp [Loaded.block,new_block,has_address,Language.any,range,in_range,end_of,leb,
            ltb,hj]
        have h := has _ yes
        have e : x.block.contents (z.of_static item.id + j) = x.bytes j := by
          have inBlock
              : in_range (range (z.of_static item.id) x.layout.size)
                  (z.of_static item.id + j)
                = true := by
            simp [in_range,range,end_of,leb,ltb,hj]
          simp only [Loaded.block,new_block,overwrite,inBlock]
          simp [range]
        rw [e] at h
        exact keep h yes
      apply ih
      intro b hb
      obtain ⟨j,hj,ok⟩ := stock b (List.mem_cons_of_mem _ hb)
      refine ⟨j,hj,?_⟩
      intro a ha
      apply keep (ok a ha)
      simp only [Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr (fun e => (apart b hb).2 a e ha)

theorem ready (h : LoadedList p z p.statics mem)
    : (statics_bytes C p z p.statics).holds view (grants C mem) := by
  apply pieces h
  intro b hb
  obtain ⟨i,l,rfl⟩ := List.mem_iff_getElem.mp hb
  have e := List.getElem?_eq_getElem l
  obtain ⟨item,x,eq,pos⟩ := h.lookup e
  refine ⟨i,?_,available e⟩
  rw [eq]
  exact pos

end Statics
end Rattle.Sep.Adequate
