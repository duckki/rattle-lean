-- Reference: rattle/logic/checker/src/Invariant.antt
module

public import Rattle.Logic.Checker.Invariant
public import Rattle.Logic.Triples.Proofs

@[expose] public section
namespace Rattle.Checker
open Rattle.Assertions Rattle.Language Rattle.Ownership Rattle.Typing
  Rattle.Sep.Statements Rattle.Triples
universe u
variable {D : Declarations} {R : Resources.{u}} {S : Setting R} {Z : Scene D S}
  {laws : HolderLaws Z} {s : State} {around : Around} {Goal : Ends → Models → Prop}

-- Expose the precise MIR obligation for proofs that bypass the checker.
theorem safe_iff {focus : Focus} {stack : Stack R}
    : Safe laws s around Goal (.about focus stack)
      ↔ ∀ W : World S,
          Holds laws s around W
          → Always W Goal
          → ∀ ended,
              Started Z.typing.frame
              → ∀ l,
                  Knows D W.assigned l
                  → FocusTyped Z.typing.frame focus
                  → Triple S.logic (activation S Z.typing).claim
                      (held (hypotheses Z.typing (context_of Z s around W []) ended))
                      (code_at Z.typing.frame l focus stack)
                      (post_of (activation S Z.typing) stack) := by
  constructor
  · exact fun h W hw hg ended => ((h W hw hg).it ended).it.it
  · exact fun h W hw hg => ⟨fun ended => ⟨⟨h W hw hg ended⟩⟩⟩

theorem safe_return {v : Value}
    (post
      : ∀ W : World S,
          Holds laws s around W
          → Always W Goal
          → ∀ ended,
              Entails (held (hypotheses Z.typing (context_of Z s around W []) ended))
                ((activation S Z.typing).post v))
    : Safe laws s around Goal (.about (.to_return v) .in_function) := by
  apply safe_iff.mpr
  intro W hw hg ended _ l _ typed
  exact Triple.ret (a := Denotation.Flow.returning v)
    (fun view r hp => ⟨typed, post W hw hg ended view r hp⟩)

-- A reachable MIR 'unreachable' faults immediately. This local consequence
-- does not require the whole-program adequacy theorem.
theorem not_safe_unreachable {W : World S} {ended : List Nat} {l : Denotation.Locals}
    (hw : Holds laws s around W) (hg : Always W Goal)
    (start : Started Z.typing.frame) (knows : Knows D W.assigned l)
    (possible
      : Possible S.logic (held (hypotheses Z.typing (context_of Z s around W []) ended)))
    (stack : Stack R)
    : ¬ Safe laws s around Goal (.about (.to_run .unreachable) stack) := by
  intro h
  exact (safe_iff.mp h W hw hg ended start l knows trivial).no_immediate_fault possible rfl

/-- At a realized position whose first operation is a world request, every
    machine choice avoids undefined behavior. -/
theorem Safe.request_defined {W : World S} {ended : List Nat} {l : Denotation.Locals}
    {focus : Focus} {stack : Stack R} {w : Machine.World} {n : Nat}
    {r : Denotation.Request} {next : Denotation.RequestAnswer r → Code (Result stack)}
    (safe : Safe laws s around Goal (.about focus stack))
    (hw : Holds laws s around W) (hg : Always W Goal)
    (start : Started Z.typing.frame) (knows : Knows D W.assigned l)
    (typed : FocusTyped Z.typing.frame focus)
    (possible
      : PossibleAt S.logic w n (w.history.views Z.typing.thread.id)
          (held (hypotheses Z.typing (context_of Z s around W []) ended)))
    (op
      : Trees.root (code_at Z.typing.frame l focus stack) = .op (.inl (.on_world r)) next)
    (choice : Machine.RequestChoice r)
    : Machine.perform D.target Z.typing.thread.id r choice w ≠ .undefined := by
  rw [← Z.target]
  exact (safe_iff.mp safe W hw hg ended start l knows typed).request_defined possible op choice

end Rattle.Checker
