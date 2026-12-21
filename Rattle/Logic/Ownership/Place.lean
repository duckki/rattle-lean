-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/ownership/src/Values.antt
-- Reference: rattle/logic/ownership/src/Place.antt
-- Reference: rattle/logic/ownership/src/Place/Niches.antt
-- Reference: rattle/logic/ownership/src/Place/OwnTags.antt
module

public import Rattle.Logic.Sep.Statements.Control

@[expose] public section
namespace Rattle.Ownership
open Rattle.Language Rattle.Sep.Statements

structure IsPlace (D : Declarations) (c : Concrete) (p : Pointer) : Prop where
  has_layout : HasLayout D c
  valid_target : IsValidTarget D.target
  aligned : p.address % (layout_for D c).align = 0
  not_null : 0 < p.address
  in_space : p.address + (layout_for D c).size < address_space D.target

def shape_for (D : Declarations) (c : Concrete) : Shape :=
  (shape_of D c).getD {array_shape unit_layout 0 with variants := []}

def fields_for (D : Declarations) (c : Concrete) (k : Nat) :=
  (shape_for D c).variants[k]?.getD []

def covers : List Field → Nat → Bool
  | [], _ => false
  | f :: fs, i => in_range (field_range f) i || covers fs i

def variant_in (D : Declarations) (shape : Shape) (b : Bytes) :=
  read_variant shape D.target (from_offset shape.tag.start b)

def StandsFor (D : Declarations) (c : Concrete) (k : Nat) (b : Bytes) :=
  (shape_for D c).untagged = some k ∨ variant_in D (shape_for D c) b = some k

structure TagIsApart (D : Declarations) (c : Concrete) (k : Nat) : Prop where
  within : end_of (shape_for D c).tag ≤ (layout_for D c).size
  spare
    : ∀ b,
        StandsFor D c k b
        → ∀ i, in_range (shape_for D c).tag i = true → covers (fields_for D c k) i = false
  reads : ∀ b, StandsFor D c k b → variant_in D (shape_for D c) b = some k

end Rattle.Ownership
