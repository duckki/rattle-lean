-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/denotation/src/Tables.antt

module

public import Rattle.Logic.Semantics.Language.Syntax

@[expose] public section
namespace Rattle.Denotation

open Rattle.Language
open Rattle.Language.Statement
open Rattle.Language.Rvalue
open Rattle.Language.GenericArg
open Rattle.Language.FunctionRef

-- When witness tables are built.
--
-- A function builds all that its body can use as it starts, and so does a `with_witness`. Only a
-- `dyn`'s generic method is built later, since it depends on a value. Nothing else runs out of room
-- for tables. So a backend has to prebuild a static's tables, and a pointer to a function that
-- isn't generic.
--
-- That says only which aborts MIR calls `table_overflow`. A backend that builds a table at any other
-- entry, or before `main`, reports a full cache as an overflow of that frame.
def builds_tables : Language.Function → Bool
  | f => ltb 0 (f.generics.parameter_count + List.length f.generics.terms)

def if_late : FunctionRef → Option FunctionRef
  | (method (GenericArg.known _) _ _ _) => none
  | (method source trait index (first :: rest)) =>
      some (method source trait index (first :: rest))
  | _ => none

def late_method : Statement → Option FunctionRef
  | (Statement.assign _ (Rvalue.function_pointer name)) => if_late name
  | call _ name _ => if_late name
  | _ => none

end Rattle.Denotation
