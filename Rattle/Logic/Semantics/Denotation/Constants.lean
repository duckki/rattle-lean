-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/denotation/src/Constants.antt

module

public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Types

@[expose] public section
namespace Rattle.Denotation

open Rattle.Language
open Rattle.Language.ImplConstant
open Rattle.Language.GenericArgs
open Rattle.Language.Concrete

-- Where a witness's constants are.
inductive Held : Type where
  | by_static : StaticId → Held
  | by_table : Nat → Held  -- a const argument

open Held

-- Forwarding goes to a smaller witness, so it needs no limit on depth.
mutual
  def constant_of (declarations : Declarations)
      : (witness : Concrete) → TraitId → (index : Nat) → Option Held
    | (Concrete.witness_of id arguments), trait, index =>
        Language.bind (declarations.impls id)
          fun impl =>
            Language.bind (cond (eqb impl.trait trait) impl.constants[index]? none)
              ((fun
                | ImplConstant.in_static found => some (Held.by_static found)
                | ImplConstant.forwarded parameter own which =>
                    constant_in declarations arguments parameter own which
                | ImplConstant.const_parameter parameter =>
                    Language.bind
                      (Language.bind ((from_args arguments)[parameter]?) as_const)
                      fun n => some (Held.by_table n)))
    | _, _, _ => none

  def constant_in (declarations : Declarations)
      : GenericArgs → (parameter : Nat) → TraitId → (index : Nat) → Option Held
    | (GenericArgs.next_arg first _), 0, trait, index =>
        constant_of declarations first trait index
    | (GenericArgs.next_arg _ rest), (Nat.succ parameter), trait, index =>
        constant_in declarations rest parameter trait index
    | GenericArgs.no_args, _, _, _ => none
end

end Rattle.Denotation
