-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/trees/src/Tree/Encoding.antt

module

public import Rattle.AnTT.M
public import Rattle.Logic.Semantics.Trees.Node

@[expose] public section
namespace Rattle.Trees.Encoding

open Rattle.AnTT

variable {E : Signature} {A X : Type}

def Position : Node E A Unit → Type
  | .choose arity _ => Choice arity
  | .op o _ => E.Answer o
  | _ => Empty

def split : Node E A X → F (Node E A Unit) Position X
  | .ret a => ⟨.ret a, Empty.elim⟩
  | .fault => ⟨.fault, Empty.elim⟩
  | .choose arity next => ⟨.choose arity fun _ => (), next⟩
  | .op o next => ⟨.op o fun _ => (), next⟩

def join : F (Node E A Unit) Position X → Node E A X
  | ⟨.ret a, _⟩ => .ret a
  | ⟨.fault, _⟩ => .fault
  | ⟨.choose arity _, next⟩ => .choose arity next
  | ⟨.op o _, next⟩ => .op o next

end Rattle.Trees.Encoding
