-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/language/src/Limits.antt

module

public import Rattle.AnTT.Native

@[expose] public section
namespace Rattle.Language

-- The bounds on a MIR program that whoever builds it picks. They are the same for all its crates.
structure CompilationConfig : Type where
  -- How deeply types can nest by value, and how long a chain of associated types can be.
  max_type_depth : Nat
  deriving _root_.Repr, BEq, DecidableEq

end Rattle.Language
