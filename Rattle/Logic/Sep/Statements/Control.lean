-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From rattle/logic/sep/src/Statements/{Known,Symbolic,Control}.antt and
-- rattle/logic/ownership/src/Values.antt.
module

public import Rattle.Logic.Triples.Triple

@[expose] public section
namespace Rattle.Sep.Statements
open Rattle.Assertions Rattle.Denotation Rattle.Language Rattle.Triples
universe u

abbrev Typed := Concrete × Value
abbrev Assigned := List (Nat × Typed)
def local_value (A : Assigned) (x : Nat) := A.lookup x

structure IsValidTarget (t : Target) : Prop where
  pointer_align : ∃ i : Nat, 2 ^ i = t.pointer_align
  int_max_align : ∃ i : Nat, 2 ^ i = t.int_max_align
  max_atomic_size : ∃ i : Nat, 2 ^ i = t.max_atomic_size
  page_size : ∃ i : Nat, 2 ^ i = t.page_size
  pointers_fit : t.pointer_align ≤ word_bytes t
  has_futexes : 4 ≤ t.max_atomic_size

structure Known (D : Declarations) where
  types : Nat → Option TypeDefinition
  impls : Nat → Option Impl
  has_types : ∀ i t, types i = some t → D.types i = some t
  has_impls : ∀ i t, impls i = some t → D.impls i = some t
  depth : Nat
  has_depth : depth ≤ D.limits.max_type_depth

structure Frame (D : Declarations) where
  valid : IsValidTarget D.target
  known : Known D
  environment : Environment
  locals : List Ty
  result : Concrete

variable {D : Declarations} {R : Resources.{u}}

def context_for (F : Frame D) : Denotation.Context := ⟨D, F.environment⟩

def local_type (F : Frame D) (x : Nat) : Option Concrete :=
  F.locals[x]?.bind (concrete_type D.target F.environment)

def layout_for (D : Declarations) (c : Concrete) := (layout_of D c).getD unit_layout

def HasLayout (D : Declarations) (c : Concrete) : Prop :=
  layout_of D c = some (layout_for D c)

def HasType (D : Declarations) (c : Concrete) (v : Value) : Prop :=
  HasLayout D c ∧ ∃ bytes, (layout_for D c).encode 0 v = some bytes

structure Knows (D : Declarations) (A : Assigned) (l : Locals) : Prop where
  each : ∀ x a, local_value A x = some a → l x = some a.2 ∧ HasType D a.1 a.2

structure Started (F : Frame D) : Prop where
  each : ∀ x c, local_type F x = some c → HasLayout D c

inductive Focus where
  | to_run (stmt : Statement)
  | to_assign (x : Nat) (v : Option Value)
  | to_go_on
  | to_exit (depth : Nat)
  | to_return (v : Value)

structure Cut (R : Resources) where
  Ghost : Type
  Allowed : Ghost → Prop
  assigned : Ghost → Assigned
  holds : Ghost → Assertion R
  kept : Hypotheses R

inductive Stack (R : Resources) where
  | in_function
  | before_body (body : Body) (s : Stack R)
  | in_block (s : Stack R)
  | in_loop (cut : Cut R) (s : Stack R)
  | before_join (cut : Cut R) (s : Stack R)
  | in_storage (ty : Ty) (p : Pointer) (s : Stack R)
  | in_scope (env : Environment) (locals : List Ty) (s : Stack R)

inductive Position (R : Resources) where
  | about (focus : Focus) (stack : Stack R)

open Position Focus Stack

def advance : Position R → Position R
  | .about (.to_run (.block b)) s => .about .to_go_on (.before_body b (.in_block s))
  | .about (.to_run (.exit d)) s => .about (.to_exit d) s
  | .about (.to_run (.label _)) s => .about .to_go_on s
  | .about .to_go_on (.before_body .skip s) => .about .to_go_on s
  | .about .to_go_on (.before_body (.seq stmt rest) s) =>
      .about (.to_run stmt) (.before_body rest s)
  | .about .to_go_on (.in_block s) | .about (.to_exit 0) (.in_block s) =>
      .about .to_go_on s
  | .about (.to_exit 0) (.in_loop cut s) => .about .to_go_on (.in_loop cut s)
  | .about (.to_exit (n + 1)) (.in_block s) | .about (.to_exit (n + 1)) (.in_loop _ s) =>
      .about (.to_exit n) s
  | .about (.to_exit d) (.before_body _ s) | .about (.to_exit d) (.before_join _ s) =>
      .about (.to_exit d) s
  | .about (.to_return v) (.before_body _ s)
  | .about (.to_return v) (.in_block s)
  | .about (.to_return v) (.in_loop _ s)
  | .about (.to_return v) (.before_join _ s) =>
      .about (.to_return v) s
  | p => p

def advance_by : Nat → Position R → Position R
  | 0, p => p
  | n + 1, p => advance_by n (advance p)

def settled (f : Focus) (s : Stack R) := advance_by 32 (.about f s)

def Result : Stack R → Type
  | .in_function => Flow
  | .before_body _ s | .in_block s | .in_storage _ _ s | .in_scope _ _ s => Result s
  | .in_loop _ s | .before_join _ s => Locals ⊕ Result s

structure Activation (D : Declarations) (R : Resources) where
  frame : Frame D
  claim : Claim
  post : Value → Assertion R

def at_join : Flow → Locals ⊕ Flow
  | .normally l => .inl l
  | flow => .inr flow

def absorb {B : Type} (k : Flow → Code B) : Locals ⊕ Flow → Code (Locals ⊕ B)
  | .inl l => Trees.pure (.inl l)
  | .inr f => (k f) >>= fun b => Trees.pure (.inr b)

def resume (F : Frame D) : (s : Stack R) → Flow → Code (Result s)
  | .in_function, flow => Trees.pure flow
  | .before_body body s, flow =>
      and_then (run_body (context_for F) F.locals body) flow >>= resume F s
  | .in_block s, flow => resume F s (after_block flow)
  | .in_loop _ s, flow => absorb (resume F s) (after_iteration flow)
  | .before_join _ s, flow => absorb (resume F s) (at_join flow)
  | .in_storage ty p s, flow =>
      run_action (end_storage (context_for F) ty (.ptr p)) >>= fun _ => resume F s flow
  | .in_scope outer locals s, flow =>
      reserving true .end_of_scope
        (resume {F with environment := outer, locals := locals} s
          (after_scope locals.length flow))

def at_cut (D : Declarations) (cut : Cut R) (l : Locals) :=
  someA
    fun g =>
      given (cut.Allowed g ∧ Knows D (cut.assigned g) l)
        (sep (cut.holds g) (held cut.kept))

def post_of (X : Activation D R) : (s : Stack R) → Result s → Assertion R
  | .in_function, .returning v => given (HasType D X.frame.result v) (X.post v)
  | .in_function, _ => never
  | .before_body _ s, r | .in_block s, r | .in_storage _ _ s, r | .in_scope _ _ s, r =>
      post_of X s r
  | .in_loop cut _, .inl l | .before_join cut _, .inl l => at_cut D cut l
  | .in_loop _ s, .inr r | .before_join _ s, .inr r => post_of X s r

def code_at (F : Frame D) (l : Locals) (focus : Focus) (s : Stack R) : Code (Result s) :=
  match focus with
  | .to_run stmt => run_statement (context_for F) F.locals stmt l >>= resume F s
  | .to_assign x result =>
      or_fault result
      >>= fun v => finish_with (context_for F) F.locals l x v >>= resume F s
  | .to_go_on => resume F s (.normally l)
  | .to_exit d => resume F s (.exiting d l)
  | .to_return v => resume F s (.returning v)

def FocusTyped (F : Frame D) : Focus → Prop
  | .to_return v => HasType D F.result v
  | _ => True

def RunsFrom (L : Logic R) (X : Activation D R) (P : Assertion R) (l : Locals)
    : Position R → Prop
  | .about focus s =>
      FocusTyped X.frame focus
      → Triple L X.claim P (code_at X.frame l focus s) (post_of X s)

structure Executes (L : Logic R) (X : Activation D R) (P : Assertion R)
    (A : Assigned) (position : Position R)
    : Prop where
  it : Started X.frame → ∀ l, Knows D A l → RunsFrom L X P l position

-- SepScript.Proof specialized to the executing mode.
structure Proof (L : Logic R) (X : Activation D R) (Γ : Hypotheses R)
    (g : Assigned × Position R)
    : Prop where
  it : Executes L X (held Γ) g.1 g.2

end Rattle.Sep.Statements
