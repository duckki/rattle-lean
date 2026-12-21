-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From rattle/logic/typing/src/{Context,Context/Reserves,Facts}.antt,
-- specs/src/Accounts.antt and ownership/src/Stage.antt.
module

public import Rattle.Logic.Typing.Holder

@[expose] public section
namespace Rattle.Typing
open Rattle.Assertions Rattle.Ownership Rattle.Language Rattle.Triples
  Rattle.Sep.Statements
universe u
variable {D : Declarations} {R : Resources.{u}} (S : Setting R)

inductive Extent where
  | unbounded
  | up_to (limit : Nat)

structure Alive where
  stages : Extent
  exit_level : Extent

structure Thread where
  id : Nat
  home : Nat
  owes : List Obligation
  share : Share
  running : Option Share
  spare : List Share
  alive : Alive

structure Evaluated (R : Resources) where
  type : Model → Value → Assertion R
  value : Value
  model : Later

def operands : List (Evaluated R) → Assertion R
  | [] => emp
  | e :: rest => sep (valued S (fun m => e.type m e.value) e.model) (operands rest)

def outermost : Scope := ⟨[], 0, 0⟩

def with_atoms : List Live → Token → Token
  | [], t => halved t
  | (_, a) :: rest, t => with_atom a (half_portion entire) (with_atoms rest t)

structure Holding where
  lifetime : Lifetime
  bare : Bare S lifetime
  loans : Loans
  value : Later

abbrev Variables := List (Nat × Holding S)
def variable_in (vs : Variables S) (x : Nat) := vs.lookup x

def held_variable (E : Atoms) (scope : Scope) (h : Holding S) :=
  sep (holding S h.bare.form E scope h.loans h.value) (foreseen S scope h.value)

def variables (E : Atoms) : Variables S → Assertion R
  | [] => emp
  | (_, h) :: rest => sep (held_variable S E outermost h) (variables E rest)

structure Context where
  token : Token
  live : List Live
  variables : Variables S
  operands : List (Evaluated R)
  Facts : Ends → Prop
  others : Hypotheses R
  guards : List (List Key)
  most_guards : Nat

def all_but {S : Setting R} (x : Nat) : Variables S → Variables S
  | [] => []
  | (y,h) :: rest => if x == y then rest else (y,h) :: all_but x rest

def held_by {S : Setting R} {ϝ : Lifetime} (H : Bare S ϝ) (L : Loans) (v : Later)
    : Holding S :=
  ⟨ϝ,H,L,v⟩

section
variable {S}

def all_alive (Γ : Context S) := (with_atoms Γ.live Γ.token).lifetime
def Shows (Γ : Context S) (P : Ends → Prop) := ∀ π, Γ.Facts π → P π
def with_operands (args : List (Evaluated R)) (Γ : Context S) := {Γ with operands := args}

def with_operand (T : Model → Value → Assertion R) (r : Value) (v : Later)
    (Γ : Context S) :=
  with_operands (⟨T,r,v⟩ :: Γ.operands) Γ

def with_variables (vs : Variables S) (Γ : Context S) := {Γ with variables := vs}

-- From typing/src/Facts.antt.
def with_fact (P : Ends → Prop) (Γ : Context S) :=
  {Γ with Facts := fun π => Γ.Facts π ∧ P π}

end

structure Typing (D : Declarations) (R : Resources) where
  frame : Frame D
  fold : Fold
  thread : Thread
  carried : Assertion R
  token : Token
  returned : Assertion R
  post : Value → Assertion R

def activation (X : Typing D R) : Activation D R where
  frame := X.frame
  claim := ⟨X.thread.id, X.fold⟩
  post v := sep (alive S X.token) (sep X.returned (X.post v))

structure Tally where
  total : Nat
  of_key : Key → Nat

def one_more (keys : List Key) (t : Tally) : Tally :=
  ⟨t.total + 1,fun k => if has_key keys k then t.of_key k + 1 else t.of_key k⟩

def tally : List (List Key) → Tally
  | [] => ⟨0,fun _ => 0⟩
  | keys :: rest => one_more keys (tally rest)

theorem tally_counts (guards : List (List Key))
    : tally guards = ⟨guards.length,fun k => (guards.filter (·.contains k)).length⟩ := by
  induction guards with
  | nil => rfl
  | cons keys rest ih =>
      rw [tally,ih,one_more]
      congr 1
      funext k
      by_cases h : k ∈ keys <;> simp [has_key,h]

def all_halved (q : Nat → Portion) := fun i => half_portion (q i)

def pieces (P : Assertion R) : Nat → Assertion R
  | 0 => emp
  | n + 1 => sep P (pieces P n)

abbrev Tokens (R : Resources) := (Nat → Portion) → Assertion R

def remaining (most : Nat) (Φ : Tokens R) (q : Nat → Portion) (count : Nat) :=
  someA
    fun z : {left : Nat // left + count = doubled most} =>
      pieces (Φ fun i => piece_of most (q i)) z.val

def in_reserve (most : Nat) (Φ : Tokens R) (q : Nat → Portion) : Nat → Assertion R
  | 0 => Φ (all_halved q)
  | n + 1 => remaining most Φ q (n + 1)

def of_atom (a : Nat) : Tokens R := fun q => S.atom_alive a (q 0)
def of_token (τ : Token) : Tokens R := fun q => alive S {τ with portions := q}

def reserves (most : Nat) : List Live → Token → Tally → Assertion R
  | [], τ, t => in_reserve most (of_token S τ) τ.portions t.total
  | (k,a) :: rest, τ, t =>
      sep (in_reserve most (of_atom S a) (fun _ => entire) (t.of_key k))
        (reserves most rest τ t)

variable {S}

def atoms_of (Γ : Context S) (ended : List Nat) : Atoms :=
  ⟨Γ.live, ended, Γ.token, Γ.most_guards⟩

def besides_variables (X : Typing D R) (Γ : Context S) : Hypotheses R :=
  [
    ("operands", operands S Γ.operands),
    ("facts", S.observed Γ.Facts),
    ("thread", X.carried),
    ("others", held Γ.others),
    ("reserves", reserves S Γ.most_guards Γ.live Γ.token (tally Γ.guards))
  ]

def hypotheses (X : Typing D R) (Γ : Context S) (ended : List Nat) : Hypotheses R :=
  let E := atoms_of Γ ended
  ("tools", tools S E (with_atoms Γ.live Γ.token))
  :: ("variables", variables S E Γ.variables)
  :: besides_variables X Γ

structure Derivation (X : Typing D R) (Γ : Context S) (g : Assigned × Position R)
    : Prop where
  it : ∀ ended, Proof S.logic (activation S X) (hypotheses X Γ ended) g

abbrev Before (X : Typing D R) (Γ : Context S) (A : Assigned) (stmt : Statement)
    (s : Stack R) :=
  Derivation X Γ (A, .about (.to_run stmt) s)

abbrev Past (X : Typing D R) (Γ : Context S) (A : Assigned) (s : Stack R) :=
  Derivation X Γ (A, settled .to_go_on s)

end Rattle.Typing
