-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From rattle/logic/triples/src/{Leading,Rule,Triple}.antt.
module

public import Rattle.Logic.Triples.Rule

@[expose] public section
namespace Rattle.Triples
open Rattle.Assertions Rattle.Denotation Rattle.Trees
universe u

variable {R : Resources.{u}} {A : Type}
def operation_rule (L : Logic R) (c : Claim) (o : Operation)
    (k : Answer o → Assertion R) :=
  given (MayDo c.fold o) (once_allowed L c o k)

def node_rule (L : Logic R) (c : Claim) (post : A → Assertion R)
    (child : Code A → Assertion R)
    : Node (Op ⊕ₛ Call) A (Code A) → Assertion R
  | .ret a => post a
  | .fault => never
  | .choose _ next => allA (fun x => child (next x))
  | .op o next => operation_rule L c o (fun x => child (next x))

def tree_rule (L : Logic R) (c : Claim) (child : Code A → Assertion R) (t : Code A) :=
  node_rule L c (fun _ => never) child (root t)

def ghostly (L : Logic R) (P : Assertion R) := wand L.mint (shift L (sep L.mint P))

def retry (L : Logic R) (c : Claim) (own : Patience)
    (top : News → Code A → Assertion R) (news : News) (t : Code A) :=
  excused L c.thread own news
    (allA fun later => wand (heard L later) (tree_rule L c (top later) t))

-- Leads specialized to tree_system. Its Jump type is empty, so the
-- by_jumping constructor of the general system has no inhabitants here.
inductive Leads (L : Logic R) (c : Claim)
    : (Code A → Assertion R) → (Code A → Assertion R) → Prop where
  | by_ghost {I O} : (∀ s, Entails (I s) (ghostly L (O s))) → Leads L c I O
  | by_step {I O} : (∀ s, Entails (I s) (tree_rule L c O s)) → Leads L c I O
  | by_way_of {I O K} : Leads L c I K → Leads L c K O → Leads L c I O
  | by_cases {I O} (B : Type u) (K : B → Code A → Assertion R)
    : (∀ s, Entails (I s) (someA fun b => K b s)) → (∀ b, Leads L c (K b) O)
      → Leads L c I O
  | by_waiting {I O} (own : Patience) (top : News → Code A → Assertion R) (news : News)
    : (∀ s, Entails (I s) (retry L c own top news s))
      → (∀ latest,
          Leads L c (top latest) (fun s => either (O s) (retry L c own top latest s)))
      → Leads L c I O
  | by_repeating {I O}
    : ¬ IsTotal c.fold
      → ∀ top : Code A → Assertion R,
          (∀ s, Entails (I s) (free L c.thread (tree_rule L c top s)))
          → Leads L c top (fun s => either (O s) (free L c.thread (tree_rule L c top s)))
          → Leads L c I O

def at_tree (t : Code A) (P : Assertion R) (s : Code A) := given (t = s) P

def at_return (Q : A → Assertion R) (s : Code A) :=
  someA fun a => given (Trees.pure a = s) (Q a)

structure Triple (L : Logic R) (c : Claim) (pre : Assertion R) (t : Code A)
    (post : A → Assertion R)
    : Prop where
  leads : Leads L c (at_tree t pre) (at_return post)

end Rattle.Triples
