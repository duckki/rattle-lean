-- Ported from rattle/logic/semantics/denotation/tests/src/Trees.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Checks.M
import Logic.Semantics.Language.Layouts

namespace Tests.Denotation.Trees
open Rattle Rattle.Language Rattle.Denotation Rattle.Trees
open Tests.Language.Layouts

def number (n : Nat) : Value := .int .u8 (.pos n)

-- `fn(x: u8) -> u8`, called with `n`, after its prologue.
def tree_of (body : Body) (n : Nat) : Tree (Op ⊕ₛ Call) Value :=
  let f : Rattle.Language.Function := ⟨⟨0, []⟩, [.int .u8], .int .u8, [], body⟩
  run_function ⟨declarations x86_64, []⟩ f [number n]

def add_one : Body :=
  .assign 0 (.binary (.add .strict) (.int .u8) (.copy 0) (.constant (.int .u8) 1))
  ⨾ .return (.copy 0)
  ⨾ .skip

-- A return or fault has no children, so its shape determines the entire tree.
private theorem leaf_eq {E : Signature} {A : Type} {t u : Tree E A}
    (h : t.raw.out.1 = u.raw.out.1) (empty : Encoding.Position u.raw.out.1 → Empty)
    : t = u := by
  suffices t.raw.out = u.raw.out by
    have eq := congrArg AnTT.M.hold this
    rw [Checks.M.hold_out, Checks.M.hold_out] at eq
    exact congrArg from_raw eq
  generalize t.raw.out = x at *
  generalize u.raw.out = y at *
  rcases x with ⟨s, f⟩
  rcases y with ⟨r, g⟩
  change s = r at h
  cases h
  exact congrArg (Sigma.mk s) (funext fun p => (empty p).elim)

-- kernel a_pure_function_is_a_leaf
example : tree_of add_one 41 = Rattle.Trees.pure (number 42) := leaf_eq rfl id
-- kernel overflow_is_a_fault
example : tree_of add_one 255 = node .fault := leaf_eq rfl id
-- kernel so_is_a_missing_return
example : tree_of .skip 0 = node .fault := leaf_eq rfl id

-- kernel a_truncating_cast_is_no_fault
example
    : tree_of
        (.assign 0 (.truncating_cast (.int .u16) (.int .u8) (.constant (.int .u16) 258))
          ⨾ add_one)
        0
      = Rattle.Trees.pure (number 3) :=
  leaf_eq rfl id

def first_operation {A : Type}
    : Node (Op ⊕ₛ Call) A (Tree (Op ⊕ₛ Call) A) → Option (Op ⊕ₛ Call).Operation
  | .op o _ => some o
  | _ => none

-- The tree doesn't depend on what function 7 is, or on whether it exists.
-- case a_call_is_an_operation
#guard
  match first_operation
          (root (tree_of (.call 0 (.function 7 []) [.copy 0] ⨾ add_one) 3)) with
  | some (.inr invocation) =>
      invocation == Invocation.call ⟨7, []⟩ [number 3] (.scalar (.int .u8))
  | _ => false
-- case so_is_an_abort
#guard
  first_operation (root (tree_of (.abort .user_abort ⨾ add_one) 3))
  matches some (.inl (.abort .user_abort))

-- `impl<T: Tr> Tr for W<T>`, whose `Drop` supertrait is made from `T`'s.
def impls : List Impl :=
  let over := fun (count : Nat) (terms : List Term) => Generics.mk count terms
  [
    ⟨0, over 0 [.impl_term 2 []], [0], [], []⟩,
    ⟨0, over 1 [.part_term 0 0, .impl_term 3 [1]], [2], [], [(8, [2])]⟩,
    ⟨1, over 0 [], [], [], [(7, [])]⟩,
    ⟨1, over 1 [], [], [], [(7, [])]⟩
  ]

def nested : Nat → Concrete
  | 0 => .witness_of 0 .no_args
  | depth + 1 => .witness_of 1 (to_args [nested depth])

def calling (target : FunctionRef) (depth : Nat) : Option (Op ⊕ₛ Call).Operation :=
  let known_items := { declarations x86_64 with impls := fun i => impls[i]? }
  let table := Value.ptr ⟨1, .to_table 1 (nested depth)⟩
  first_operation
    (root
      (run_statement ⟨known_items, []⟩ [.unit] (.call 0 target []) fun _ => some table))

def drop_it : FunctionRef := .method (.table_part (.copy 1) 0) 1 0 []

-- case a_shallow_dyn_is_dropped
#guard calling drop_it 3 matches some (.inr (.call ⟨7, []⟩ [] (.scalar .unit)))
-- case a_deep_one_aborts
#guard calling drop_it 130 matches some (.inl (.abort .type_overflow))
-- case so_does_its_own_method
#guard
  calling (.method (.from_table (.copy 1)) 0 0 []) 130
  matches some (.inl (.abort .type_overflow))

-- The machine's tests always make the first choice, so these try another.
-- case a_chosen_nan_comes_out
#guard
  ((with_bits (.maybe_nan .binary32 none)).bind
    fun
    | .choose .ω next => next (0x7f800001 : Nat)
    | _ => none)
  == some (.float .binary32 0x7f800001)

def no_generics : Context := ⟨declarations x86_64, []⟩

def stored : Option Action → Option Nat
  | some (.op (.inl (.on_world (.plain (.store _ size _ bytes)))) _) =>
      read_digits size bytes
  | _ => none

-- case and_is_stored
#guard
  let ty := Ty.maybe_nan .binary32
  stored
    (store_action no_generics (fun _ => none) (.deref (.constant .raw_pointer 0) ty)
      (.constant ty 0x7fc00000) 0x7f800001)
  == some 0x7f800001

-- Local 0 is two NaNs, and local 1 is a mask that is all true.
def two_nans (i : Local) : Option Value :=
  let pair :=
    fun (ty : Ty) (lane : Value) =>
      Value.aggregate (.simd_of (.scalar ty) 2) 0 (to_values [lane, lane])
  [pair (.maybe_nan .binary32) (.maybe_nan .binary32 none), pair .bool (.bool true)][i]?

def planned (ty : Ty) : VectorOp → Option Denotation.Plan :=
  plan_for no_generics two_nans ty 0xffc000027f800001

-- case each_lane_stores_its_own
#guard
  ((planned .unit
      (.masked_store (.true_lanes (.copy 1)) (.constant .raw_pointer 0) (.copy 0))).bind
    fun plan => Language.traverse stored plan.lanes)
  == some [0x7f800001, 0xffc00002]
-- case and_reinterprets_it
#guard
  ((planned (.simd (.int .u64) 1) (.reinterpret (.copy 0))).bind
    fun plan => some (plan.result []))
  == some
      (.aggregate (.simd_of (.scalar (.int .u64)) 1) 0
        (to_values [.int .u64 (.pos 0xffc000027f800001)]))

end Tests.Denotation.Trees
