-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/compiler/body/specs/Moves.antt

module

public import Rattle.Compiler.Body.Syntax

@[expose] public section
namespace Rattle.Typed

-- The drop flags describe runtime fullness. Index projections never match.
def same_place : Place → Place → Bool
  | .variable x, .variable y => x == y
  | .deref p _, .deref q _ => same_place p q
  | .field p i _, .field q j _ => i == j && same_place p q
  | .payload p v i _, .payload q w j _ => v == w && i == j && same_place p q
  | _, _ => false

-- A packed value's fields stay empty until it is unpacked.
def is_within (test : Place → Bool) : Place → Bool
  | p@(.field whole _ _) | p@(.deref whole _) => test p || is_within test whole
  | p => test p

def is_payload (whole : Place) (variant : Nat) : Place → Bool
  | .payload base v _ _ => same_place whole base && variant == v
  | _ => false

def fills : Statement → Place → Bool
  | .write p _ => is_within (same_place p)
  | .unpack p v => is_within (is_payload p v)
  | _ => fun _ => false

def empties : Statement → Place → Bool
  | .assign _ (.take p)
  | .assign _ (.borrow .owning p)
  | .assign _ (.borrow .owning_pinned p) =>
      is_within (same_place p)
  | .unpack p _ | .drop p _ => same_place p
  | .await _ future _ _ _ _ _ => is_within (same_place (.variable future))
  | _ => fun _ => false

end Rattle.Typed
