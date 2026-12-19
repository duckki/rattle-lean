-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/trees/src/Node.antt

module

@[expose] public section
namespace Rattle.Trees

structure Signature where
  Operation : Type
  Answer : Operation → Type

abbrev sum (E F : Signature) : Signature :=
  {
    Operation := E.Operation ⊕ F.Operation
    Answer := Sum.elim E.Answer F.Answer
  }

scoped infixr:30 " ⊕ₛ " => sum

inductive Arity where
  | fin : Nat → Arity
  | ω : Arity
deriving Repr, DecidableEq

def Choice : Arity → Type
  | .fin n => Fin (n + 1)
  | .ω => Nat

inductive Node (E : Signature) (A Child : Type) where
  | ret : A → Node E A Child
  | fault : Node E A Child
  | choose : (arity : Arity) → (Choice arity → Child) → Node E A Child
  | op : (o : E.Operation) → (E.Answer o → Child) → Node E A Child

variable {E : Signature} {A B X Y : Type}

def graft (on_ret : A → Node E B Y) (f : X → Y) : Node E A X → Node E B Y
  | .ret a => on_ret a
  | .fault => .fault
  | .choose arity next => .choose arity fun choice => f (next choice)
  | .op o next => .op o fun answer => f (next answer)

def map_children (f : X → Y) (n : Node E A X) : Node E A Y := graft .ret f n

end Rattle.Trees
