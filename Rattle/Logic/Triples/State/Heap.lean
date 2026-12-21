-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From rattle/logic/triples/src/State/{Bytes,Blocks}.antt.
module

public import Rattle.Logic.Triples.State.Model

@[expose] public section
namespace Rattle.Triples.State
open Rattle.Assertions Rattle.Ownership Rattle.Language Rattle.Machine Rattle.Memory
variable (C : Type)

inductive Stored where
  | absent
  | stored (x : Byte) (writable : Bool)

abbrev Contents := Nat → Nat → Stored

def stored_in : Option Block → Nat → Stored
  | none, _ => .absent
  | some b, a => if has_address b a then .stored (b.contents a) b.writable else .absent

def contents_of (m : Memory) : Contents := fun b => stored_in m[b]?

def kept_piece : Stored → Nat → Ghost.Piece (Option Byte)
  | .absent, _ => some (.whole,none)
  | .stored x w, 0 => some (.half (if w then .whole else .half .whole),some x)
  | .stored _ w, _ + 1 => if w then none else some (.half .whole,none)

def values_state (c : Contents) := owns C .bytes fun b a => kept_piece (c b a)

abbrev Shapes := BlockId → Option Block

def shapes (m : Memory) : Shapes :=
  fun i => m[i]?.map fun b => {b with contents := fun _ => .uninit}

structure Extends (old new : History) : Prop where
  longer : old.accesses.length ≤ new.accesses.length
  accesses : ∀ k, k < old.accesses.length → new.accesses[k]? = old.accesses[k]?
  messages
    : ∀ l : Location,
        0 < l.addresses.size
        → (∀ k a,
            old.accesses.length ≤ k
            → new.accesses[k]? = some a
            → collide l a.location = false)
        → new.messages l = old.messages l
  fenced : Grows old.fenced new.fenced
  woken : ∀ a, Grows (old.woken a) (new.woken a)

def recorded (n : Nat) : Option Access → Pred C
  | none => emp
  | some a =>
      someA
        fun q =>
          over C .accesses a.location
            fun _ k =>
              if n = k then some (q,a.writes) else none

def snapshots_state (h : History) :=
  someA (slots C .snapshots (fun _ old => given (Extends old h) emp) emp)

def Bounded (V : View) (n : Nat) := ∀ k, V k = true → k < n

def IsLatest (c : Contents) (accesses : List Access) (l : Location) : List Message → Prop
  | [] => True
  | m :: _ =>
      (∀ a,
        in_range l.addresses a = true
        → c l.block a = .stored (m.bytes (a - l.addresses.start)) true)
      ∧ ∃ write,
          accesses[m.access]? = some write
          ∧ collide write.location l = true
          ∧ overwrite (range 0 l.addresses.size) m.bytes (fun _ => .uninit) = m.bytes

structure Coherent (c : Contents) (h : History) : Prop where
  views : ∀ t, Bounded (h.views t) h.accesses.length
  fenced : Bounded h.fenced h.accesses.length
  released : ∀ l, ∀ m ∈ h.messages l, Bounded m.view h.accesses.length
  latest : ∀ l, IsLatest c h.accesses l (h.messages l)

def bytes_state (c : Contents) (h : History) :=
  given (Coherent c h)
    (sep (values_state C c)
      (sep (Ghost.each_below h.accesses.length fun k => recorded C k h.accesses[k]?)
        (snapshots_state C h)))

abbrev Labels := BlockId → Option (BlockKind × Range)

def label_of : Option Block → Option (BlockKind × Range)
  | none => none
  | some b =>
      match b.kind with
      | .stack | .pages => none
      | kind => some (kind,b.addresses)

def Complete (labels : Labels) (owner : ThreadId) (locals : List State.ThreadLocal) :=
  ∀ b r id,
    labels b = some (.thread_local id owner,r)
    → locals.find? (·.id == id) = some ⟨id,pointer_into b r.start,r.size⟩

def locals_state (labels : Labels) :=
  someA fun lists => given (∀ t, Complete labels t (lists t)) (halves C .locals lists)

def StaticsPlaced (m : RunClaims) (labels : Labels) :=
  ∀ id p,
    m.static_pointer id = some p
    → (∃ b r, labels b = some (.static id,r))
      ∧ ∀ b r, labels b = some (.static id,r) → pointer_into b r.start = p

def occupies (s : Shapes) (b a : Nat) := (s b).any (has_address · a)

def AreApart (s : Shapes) :=
  ∀ i j a, occupies s i a = true → occupies s j a = true → i = j

def spare_addresses (s : Shapes) :=
  someA
    fun spare : Nat → Option Unit =>
      given (∀ a, spare a = none → ∃ b, occupies s b a = true)
        (owns C .addresses fun a _ _ => (spare a).map fun x => (.whole,x))

def block_piece : Option Block → Ghost.Piece BlockState
  | none => some (.whole,.unmade)
  | some b =>
      some
        (
          .half .whole,
          if b.live then
            .in_use b.kind b.addresses
          else
            .freed b.kind b.addresses
        )

def exposures_state (s : Shapes) :=
  someA
    fun f : Nat → Share =>
      owns C .exposures
        fun b _ _ =>
          let exposed := (s b).any (·.exposed)
          some (if exposed then f b else .whole, exposed)

def layout_state (s : Shapes) :=
  given (AreApart s)
    (sep
      (owns C .accesses
        fun b _ _ =>
          if (s b).isNone then some (.whole,false) else none)
      (sep (owns C .blocks fun b _ _ => block_piece (s b))
        (sep (exposures_state C s) (spare_addresses C s))))

def blocks_state (m : RunClaims) (s : Shapes) :=
  let labels := fun b => label_of (s b)
  sep (layout_state C s) (given (StaticsPlaced m labels) (locals_state C labels))

def heap_state (m : RunClaims) (memory : Memory) (history : History) :=
  sep (bytes_state C (contents_of memory) history) (blocks_state C m (shapes memory))

end Rattle.Triples.State
