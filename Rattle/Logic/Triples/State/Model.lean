-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From rattle/logic/triples/src/{Memory,Obligations,Milestones}.antt,
-- sep/src/State/Model.antt and ownership/src/Stored/Setting.antt.
module

public import Rattle.Logic.Assertions.Ghost
public import Rattle.Logic.Triples.Rule

@[expose] public section
namespace Rattle.Triples.State
open Rattle.Assertions Rattle.Ownership Rattle.Language Rattle.Machine Rattle.Denotation

inductive BlockState where
  | unmade
  | in_use (kind : Memory.BlockKind) (addresses : Range)
  | freed (kind : Memory.BlockKind) (addresses : Range)

structure ThreadLocal where
  id : StaticId
  pointer : Pointer
  size : Nat

inductive Stake where
  | vacant
  | released
  | held (share : Share)

inductive Stage where
  | quiet
  | awaited
  | due (v : View)
  | forsaken
  | parting

structure Site where
  index : Nat
  state : Nat
  right : Nat
  age : Nat
  start : View

inductive Phase where
  | closed (v : View)
  | open_by (τ : Token) (v : View)
  | lent_on (α : Lifetime) (v : View)
  | parked_on (site : Site) (α : Lifetime) (v : View)

inductive Note where
  | value_is (m : Model)
  | follows_names (names : List Nat) (combine : List Model → Model)

-- Separation and disjunction remain syntactic so a loan of a pair
-- can return its two sides separately. C names client-specific atoms.
inductive Formula (C : Type) where
  | atom (x : C)
  | truth
  | both (a b : Formula C)
  | either (a b : Formula C)
  | observed (P : Ends → Prop)
  | alive (i : Nat) (q : Portion)
  | some_model (P : Model → Formula C)

abbrev Reliance := Nat → Option Futex

structure RunClaims where
  static_pointer : StaticId → Option Pointer
  fold : Fold
  is_free : SystemRequest → Bool
  Allowed : List Event → Prop
  system_calls : String → Option SystemCall
  may_hang : SystemRequest → Bool
  sets_back : Exchange → Bool
  Final : Ending → List Exchange → Prop
  joins_all : Bool
  retires_main : Bool

-- Every use of a table selects the same coordinate in the product.
inductive Table where
  | bytes
  | accesses
  | snapshots
  | blocks
  | exposures
  | locals
  | log
  | owed
  | setbacks
  | addresses
  | promises
  | sleeps
  | waits
  | credits
  | retired
  | horizons
  | running
  | stakes
  | receipts
  | closing
  | atoms
  | notes
  | cells
  | phases
  | loans
  | fractions
  | invariants
  | predicates
  | algebras
  | laws
deriving DecidableEq

-- C is the type of stored formula names. Keeping a name instead of a
-- semantic assertion in a cell avoids a recursive resource universe.
def payload (C : Type) : Table → Type
  | .bytes => Option Byte
  | .accesses | .exposures | .setbacks | .horizons | .closing | .atoms => Bool
  | .snapshots => History
  | .blocks => BlockState
  | .locals => List ThreadLocal
  | .log => List Event
  | .owed => List Obligation
  | .addresses | .running | .receipts => Unit
  | .promises => Option (Futex × Stage)
  | .sleeps => Option (Sleep × Bool)
  | .waits => Option (Reliance × (Nat → View))
  | .credits => Option Milestone
  | .retired => Obligation
  | .stakes => Stake
  | .notes => Note
  | .cells => Model
  | .phases => Phase
  | .loans => Lifetime × Formula C × Site
  | .fractions => Lifetime × (Share → Formula C) × View
  | .invariants => Formula C × (View ⊕ (Lifetime × Nat))
  | .predicates => Model → Prop
  | .algebras => C
  | .laws => Formula C → Formula C → Prop

variable (C : Type)
def schema : Ghost.Schema := ⟨Table, payload C⟩
abbrev space := Ghost.resources (schema C)
abbrev Pred := Assertion (space C)

abbrev owns (t : Table) (p : Ghost.Pieces (payload C t)) : Pred C :=
  Ghost.owns (F := schema C) t p

abbrev named (t : Table) (n : Nat) (p : Nat → Nat → Ghost.Piece (payload C t)) : Pred C :=
  Ghost.named (F := schema C) t n p

abbrev var (t : Table) (n : Nat) (q : Share) (x : payload C t) : Pred C :=
  Ghost.var (F := schema C) t n q x

abbrev supply (t : Table) (x : payload C t) : Nat → Pred C :=
  Ghost.supply (F := schema C) t x

abbrev entry (t : Table) (i : Nat) (x : payload C t) : Pred C :=
  Ghost.entry (F := schema C) t i x

abbrev unused (t : Table) : Nat → Pred C := Ghost.unused (F := schema C) t

abbrev slots (t : Table) (B : Nat → payload C t → Pred C) : Pred C → Nat → Pred C :=
  Ghost.slots (F := schema C) t B

def halves (t : Table) (f : Nat → payload C t) :=
  owns C t fun i _ _ => some (.half .whole, f i)

def halves_from (t : Table) (x : payload C t) (n : Nat) :=
  owns C t fun i _ _ => if n ≤ i then some (.half .whole,x) else none

def over (t : Table) (l : Location) (p : Nat → Nat → Ghost.Piece (payload C t)) :=
  owns C t fun b a k => if b = l.block ∧ in_range l.addresses a then p a k else none

def allocation (kind : Memory.BlockKind) (p : Pointer) (size : Nat) :=
  someA
    fun id =>
      given (Memory.block_id p = some id)
        (var C .blocks id (.half .whole) (.in_use kind (range p.address size)))

def value_piece (q : Share) (x : Byte) : Nat → Ghost.Piece (Option Byte)
  | 0 => some (.half q, some x)
  | _ + 1 => some (q,none)

def span_at (q : Share) (l : Location) (contents : Nat → Byte) :=
  sep (over C .bytes l fun a => value_piece q (contents a))
    (someA
      fun V : View =>
        sep
          (over C .accesses l
            fun _ k =>
              if V k then none else some (q,false))
          (seen V))

def byte_at (q : Share) (p : Pointer) (x : Byte) :=
  someA
    fun b =>
      given (Memory.block_id p = some b)
        (sep (span_at C q ⟨b,range p.address 1⟩ fun _ => x)
          (var C .addresses p.address q ()))

def bytes_at (q : Share) (p : Pointer) (size : Nat) (xs : Bytes) :=
  Ghost.each_below size fun i => byte_at C q {p with address := p.address + i} (xs i)

def obligations (me : Nat) := var C .owed me (.half .whole)

def reported (relies : Reliance) (woken : Nat → View) :=
  var C .waits 0 (.half .whole) (some (relies,woken))

def ticket (me : Nat) (s : Sleep) (owed : Bool) :=
  var C .sleeps me (.half .whole) (some (s,owed))

def posted (i : Nat) (m : Milestone) := someA fun q => var C .credits i q (some m)

def farewell (o : Obligation) :=
  someA fun q => var C .promises o.name q (some (o.futex,.parting))

def gone (o : Obligation) := either (someA fun i => entry C .retired i o) (farewell C o)

def pair_at : Nat → Nat × Nat
  | 0 => (0,0)
  | n + 1 =>
      match pair_at n with
      | (a,0) => (0,a + 1)
      | (a,b + 1) => (a + 1,b)

def owner_of (name : Nat) := (pair_at name).1

def leaving (me : Nat) :=
  someA fun o : Obligation => given (owner_of o.name = me) (farewell C o)

def all_joined := someA fun q => var C .closing 0 q true
def enrolled (me : Nat) := var C .receipts me .whole ()

def running (m : RunClaims) (q : Share) :=
  if m.joins_all then var C .running 0 q () else emp

end Rattle.Triples.State
