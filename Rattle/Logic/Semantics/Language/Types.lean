-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/language/src/Types.antt

module

public import Rattle.Logic.Semantics.Language.Limits
public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Target

@[expose] public section
namespace Rattle.Language

open Term
open Ty

-- Types and witnesses with the target and generic arguments filled in.
-- All that a function's meaning depends on besides the function itself. It has no function bodies.
structure Declarations : Type where
  target : Target
  limits : CompilationConfig
  types : TypeId → Option TypeDefinition
  impls : ImplId → Option Impl
  any_trait : TraitId  -- the only trait whose witnesses `is_same` compares
  thread_locals : StaticId → Option ThreadLocal

mutual
  inductive Concrete : Type where
    | scalar : Ty → Concrete
    | array_of : Concrete → (length : Nat) → Concrete
    | simd_of : (lane : Concrete) → (count : Nat) → Concrete
    | maybe_uninit_of : Concrete → Concrete
    | instance_of : TypeId → GenericArgs → Concrete
    | a_const : Nat → Concrete
    | witness_of : ImplId → GenericArgs → Concrete
  deriving _root_.Repr, BEq, DecidableEq

  inductive GenericArgs : Type where
    | no_args : GenericArgs
    | next_arg : Concrete → GenericArgs → GenericArgs
  deriving _root_.Repr, BEq, DecidableEq
end

open Concrete GenericArgs

def as_const : Concrete → Option Nat
  | Concrete.a_const n => some n
  | _ => none

def to_args : List Concrete → GenericArgs
  | [] => GenericArgs.no_args
  | first :: rest => GenericArgs.next_arg first (to_args rest)

def from_args : GenericArgs → List Concrete
  | GenericArgs.no_args => []
  | GenericArgs.next_arg first rest => first :: from_args rest

def apply_witness : (more : List Concrete) → Concrete → Option Concrete
  | more, (Concrete.witness_of id arguments) =>
      some (Concrete.witness_of id (to_args (from_args arguments ++ more)))
  | _, _ => none

-- antt derives the equality of types from one of numbers, which has to unfold.
abbrev compare_numbers (a b : Nat) := decEq a b

abbrev compare_concrete (a b : Concrete) := decEq a b
def same_type (a b : Concrete) := decide (a = b)

abbrev Environment : Type := List (Option Concrete)

def lookup : Environment → TermIndex → Option Concrete
  | environment, index => bind environment[index]? fun found => found

def concrete_type (target : Target) (environment : Environment) : Ty → Option Concrete
  | Ty.usize => some (scalar (int (unsigned_word target)))
  | Ty.isize => some (scalar (int (signed_word target)))
  | array ty count =>
      bind (concrete_type target environment ty)
        fun element => some (Concrete.array_of element count)
  | simd ty count =>
      bind (concrete_type target environment ty)
        fun lane => some (Concrete.simd_of lane count)
  | Ty.maybe_uninit ty =>
      bind (concrete_type target environment ty)
        fun inner => some (Concrete.maybe_uninit_of inner)
  | Ty.named id => some (Concrete.instance_of id GenericArgs.no_args)
  | Ty.generic index => lookup environment index
  | ty => some (scalar ty)

-- The first test is redundant, but computes when the target is unknown.
def fits_usize : Target → Nat → Bool
  | target, n => ltb n 0x100000000 || ltb n (address_space target)

def concrete_term (target : Target)
    (part : (witness : Concrete) → (index : Nat) → Option Concrete)
    : Environment → Term → Option Concrete
  | earlier, (Term.type_term ty) => concrete_type target earlier ty
  | earlier, (Term.named_term id indices) =>
      bind (traverse (lookup earlier) indices)
        fun arguments => some (Concrete.instance_of id (to_args arguments))
  | _, (Term.const_term n) => only_if (fits_usize target n) (Concrete.a_const n)
  | earlier, (Term.array_term element count) =>
      bind (lookup earlier element)
        fun ty =>
          bind (bind (lookup earlier count) as_const)
            fun n => some (Concrete.array_of ty n)
  | earlier, (Term.simd_term lane count) =>
      bind (lookup earlier lane)
        fun ty =>
          bind (bind (lookup earlier count) as_const)
            fun n => some (Concrete.simd_of ty n)
  | earlier, (Term.impl_term id indices) =>
      bind (traverse (lookup earlier) indices)
        fun arguments => some (Concrete.witness_of id (to_args arguments))
  | earlier, (Term.apply_term witness indices) =>
      bind (traverse (lookup earlier) indices)
        fun more => bind (lookup earlier witness) (apply_witness more)
  | earlier, (Term.part_term witness index) =>
      bind (lookup earlier witness) fun found => part found index

def add_terms (target : Target)
    (part : (witness : Concrete) → (index : Nat) → Option Concrete)
    : List Term → Environment → Environment
  | [], earlier => earlier
  | (term :: rest), earlier =>
      (add_terms target part) rest (earlier ++ [(concrete_term target part) earlier term])

def environment_by (target : Target)
    (part : (witness : Concrete) → (index : Nat) → Option Concrete)
    : Generics → List Concrete → Option Environment
  | generics, arguments =>
      only_if (eqb (List.length arguments) generics.parameter_count)
        ((add_terms target part) generics.terms (List.map some arguments))

-- An impl's parts may be defined by other impls' parts, up to a depth.
def part_of (declarations : Declarations)
    : (depth : Nat) → (witness : Concrete) → (index : Nat) → Option Concrete
  | (Nat.succ depth), (Concrete.witness_of id arguments), index => do
      let impl ← declarations.impls id
      let environment ←
        environment_by declarations.target (fun w i => part_of declarations depth w i)
          impl.generics (from_args arguments)
      bind impl.parts[index]? (lookup environment)
  | _, _, _ => none

def instantiate (declarations : Declarations)
    : Generics → List Concrete → Option Environment :=
  environment_by declarations.target
    (part_of declarations declarations.limits.max_type_depth)

-- The field types of each variant.
def variants_of (declarations : Declarations) : Concrete → Option (List (List Concrete))
  | Concrete.array_of element count => some [«repeat» count element]
  | Concrete.simd_of lane count => some [«repeat» count lane]
  | Concrete.instance_of id arguments => do
      let definition ← declarations.types id
      let environment ← instantiate declarations definition.generics (from_args arguments)
      traverse (traverse (concrete_type declarations.target environment))
        definition.variants
  | _ => none

end Rattle.Language
