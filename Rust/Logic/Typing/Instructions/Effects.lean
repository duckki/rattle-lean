-- Local: instruction contracts using Rattle's primitive operation rules.
module

public import Rattle.Logic.Triples.Triple

@[expose] public section
namespace Rust.Instructions
open Rattle Rattle.Assertions Rattle.Triples Rattle.Trees Rattle.Denotation

variable {R : Resources.{0}}

/-- Primitive effects of one instruction. Every possible answer needs a continuation.
A fault has no introduction rule, so a path to one needs an impossible precondition. -/
inductive Effects (L : Logic R) (c : Claim)
    : {A : Type} → Assertion R → Code A → (A → Assertion R) → Prop where
  | returns {A : Type} {P : Assertion R} {t : Code A} {Q : A → Assertion R} {a : A}
    : root t = .ret a → Entails P (Q a) → Effects L c P t Q
  | impossible {A : Type} {P : Assertion R} {t : Code A} {Q : A → Assertion R}
    : Entails P never → Effects L c P t Q
  | split {A : Type} {P : Assertion R} {t : Code A} {Q : A → Assertion R} {B : Type}
    (S : B → Assertion R)
    : Entails P (someA S) → (∀ b, Effects L c (S b) t Q) → Effects L c P t Q
  | choice {A : Type} {P : Assertion R} {t : Code A} {Q : A → Assertion R} {B : Arity}
    {k : Choice B → Code A}
    : root t = .choose B k → (∀ b, Effects L c P (k b) Q) → Effects L c P t Q
  | operation {A : Type} {P : Assertion R} {t : Code A} {Q : A → Assertion R}
    {o : Operation} {k : Answer o → Code A} (next : Answer o → Assertion R)
    : root t = .op o k → Entails P (operation_rule L c o next)
      → (∀ x, Effects L c (next x) (k x) Q) → Effects L c P t Q

  | fact {A : Type} {P P' : Assertion R} {t : Code A} {Q : A → Assertion R} {h : Prop}
    : Entails P (given h P') → (h → Effects L c P' t Q) → Effects L c P t Q
  | ghost {A : Type} {P P' : Assertion R} {t : Code A} {Q : A → Assertion R}
    : Entails P (ghostly L P') → Effects L c P' t Q → Effects L c P t Q
  | bind {A B : Type} {P : Assertion R} {t : Code B} {k : B → Code A}
    {S : B → Assertion R} {Q : A → Assertion R}
    : Effects L c P t S → (∀ b, Effects L c (S b) (k b) Q) → Effects L c P (t >>= k) Q
  -- An atomic fetch can expand to a retry loop within a single assignment.
  | retry {A B : Type} {step : B → Code (B ⊕ A)} {x : B}
    {I : B → Assertion R} {Q : A → Assertion R}
    : ¬ IsTotal c.fold
      → (∀ y, Effects L c (I y) (step y) (Sum.elim (fun z => free L c.thread (I z)) Q))
      → Effects L c (I x) (iterate step x) Q
  | decreasing {A B : Type} {step : B → Code (B ⊕ A)} {x : B} {lt : B → B → Prop}
    {I : B → Assertion R} {Q : A → Assertion R}
    : WellFounded lt
      → (∀ y, Effects L c (I y) (step y) (Sum.elim (fun z => given (lt z y) (I z)) Q))
      → Effects L c (I x) (iterate step x) Q

end Rust.Instructions
