-- Reference: rattle/logic/checker/src/Invariant.antt
-- Reference: rattle/logic/sep/src/Statements/Control.antt
module

public import Rattle.Logic.Checker.Proofs
public import Rattle.Logic.Triples.Bind

@[expose] public section
namespace Rattle.Checker
open Rattle.Assertions Rattle.Language Rattle.Ownership Rattle.Typing
  Rattle.Sep.Statements Rattle.Triples

variable {D : Declarations} {R : Resources.{0}} {S : Setting R} {Z : Scene D S}
  {laws : HolderLaws Z} {s : State} {around : Around} {Goal : Ends → Models → Prop}

/-- Discharge a function contract from a realized Safe position. The
    relation connects the statement's control flow to the callee tree
    after the prologue, including the return-value check. -/
theorem Safe.body {W : World S} {ended : List Nat} {l : Denotation.Locals}
    {focus : Focus} {stack : Stack R} {t : Machine.Computation}
    {P : Assertion R} {Q : Value → Assertion R}
    {rel : Code (Result stack) → Machine.Computation → Prop}
    (safe : Safe laws s around Goal (.about focus stack))
    (hw : Holds laws s around W) (hg : Always W Goal)
    (start : Started Z.typing.frame) (knows : Knows D W.assigned l)
    (typed : FocusTyped Z.typing.frame focus)
    (pre : Entails P (held (hypotheses Z.typing (context_of Z s around W []) ended)))
    (preserves : Preserves rel)
    (entry : rel (code_at Z.typing.frame l focus stack) t)
    (post
      : ∀ a w,
          rel (Trees.pure a) w
          → Entails (post_of (activation S Z.typing) stack a) (at_return Q w))
    : Triple S.logic (activation S Z.typing).claim P t Q :=
  (safe_iff.mp safe W hw hg ended start l knows typed).transport preserves entry pre post

end Rattle.Checker
