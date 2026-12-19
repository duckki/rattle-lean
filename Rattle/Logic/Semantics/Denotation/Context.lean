-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/denotation/src/Context.antt

module

public import Rattle.Logic.Semantics.Denotation.Operations
public import Rattle.Logic.Semantics.Integers.Integer
public import Rattle.Logic.Semantics.Language.Layout
public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Target
public import Rattle.Logic.Semantics.Language.Types
public import Rattle.Logic.Semantics.Language.Value
public import Rattle.Logic.Semantics.Trees.Node

@[expose] public section
namespace Rattle.Denotation

open Builtin
open Rattle.Integers
open Rattle.Integers.ℤ
open Rattle.Language
open Rattle.Language.AbortKind
open Rattle.Language.Value
open Rattle.Trees
open Rattle.Trees.Node

-- What expressions and statements are evaluated with, and what an expression does.
structure Context : Type where
  declarations : Declarations
  environment : Environment

-- An expression gives a value after at most one operation or choice. Here as everywhere in
-- evaluation, `none` is undefined behavior.
abbrev Action : Type := Node (Op ⊕ₛ Call) Value (Option Value)

def gives : Value → Option Action
  | value => some (Node.ret value)

def performs : (o : Builtin) → (result : BuiltinAnswer o → Option Value) → Option Action
  | o, result => some (Node.op (Sum.inl o) result)

def as_bool : Value → Option Bool
  | Value.bool b => some b
  | _ => none

def as_pointer : Value → Option Pointer
  | ptr pointer => some pointer
  | _ => none

def as_bits : Value → Option Nat
  | int ty n => some (to_bits ty n)
  | _ => none

def as_number : IntTy → Value → Option Nat
  | ty, (int own (ℤ.pos n)) => only_if (eqb_IntTy own ty) n
  | _, _ => none

def usize_value (context : Context) : Nat → Value
  | n => int (unsigned_word context.declarations.target) (ℤ.pos n)

def as_usize (context : Context) : Value → Option Nat :=
  as_number (unsigned_word context.declarations.target)

def concrete (context : Context) : Ty → Option Concrete :=
  concrete_type context.declarations.target context.environment

def type_layout (context : Context) : Ty → Option Layout
  | ty => Language.bind (concrete context ty) (layout_of context.declarations)

def has_type (context : Context) : Value → Ty → Bool
  | value, ty =>
      is_some (Language.bind (type_layout context ty) fun layout => layout.encode 0 value)

def have_types (context : Context) : List Value → List Ty → Bool
  | [], [] => true
  | (value :: values), (ty :: types) =>
      has_type context value ty && (have_types context) values types
  | _, _ => false

-- Generic code can't rule out a type with no layout, so using one isn't a fault.
def with_layout (context : Context) : Concrete → (Layout → Option Action) → Option Action
  | ty, next =>
      (match (layout_of context.declarations ty) with
        | some layout => next layout
        | none => performs (abort AbortKind.type_overflow) Empty.elim)

end Rattle.Denotation
