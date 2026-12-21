-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/ownership/src/Builtin.antt
-- Reference: rattle/logic/ownership/src/References.antt
-- Reference: rattle/logic/ownership/src/Values.antt
module

public import Rattle.Logic.Assertions.Separation
public import Rattle.Logic.Ownership.Lifetime

@[expose] public section
namespace Rattle.Ownership.Builtin
open Rattle.Assertions Rattle.Language

def values_in : Value → Values
  | .aggregate _ _ xs => xs
  | _ => .no_values

def first_value : Values → Value
  | .no_values => .unit
  | .next_value v _ => v

def other_values : Values → Values
  | .no_values => .no_values
  | .next_value _ vs => vs

def variant_number (m : Model) := number_of (left_of m)

-- The shape operations inspect only the length of a field list.
def spread : Nat → Values → Values
  | 0, _ => .no_values
  | n + 1, vs => .next_value (first_value vs) (spread n (other_values vs))

def trimmed : Nat → Model → Model
  | 0, _ => nil
  | n + 1, m => .pair (left_of m) (trimmed n (right_of m))

-- Interpret a field name at its region arguments before using it here.
abbrev Owned (R : Resources) := Model → Value → Assertion R
variable {R : Resources.{0}}

def ffields : List (Owned R) → Model → Values → Assertion R
  | [], _, _ => emp
  | f :: fs, m, vs =>
      f (left_of m) (first_value vs) ∗ ffields fs (right_of m) (other_values vs)

structure IsData (c : Concrete) (variants : List (List (Owned R))) (m : Model) (v : Value)
    : Prop where
  in_range : variant_number m < variants.length
  model_is : .pair (.number (variant_number m)) (right_of m) = m
  is_trimmed
    : trimmed (variants[variant_number m]?.getD []).length (right_of m) = right_of m
  value_is
    : Value.aggregate c (variant_number m)
        (spread (variants[variant_number m]?.getD []).length (values_in v))
      = v

end Rattle.Ownership.Builtin
