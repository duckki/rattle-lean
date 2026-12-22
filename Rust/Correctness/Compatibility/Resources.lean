-- Local: Rattle resource obligations for individual arms and the stack prologue.
module

public import Rattle.Logic.Assertions.Separation
public import Rattle.Logic.Checker.Proofs
public import Rattle.Logic.Ownership.Setting
public import Rust.BorrowSafety.Analysis.Reachability

@[expose] public section
namespace Rust.Transfers
open Rattle Rattle.Language

def dispatch (pc : Local) (arms : Arms) : Body :=
  .switch (.copy pc) arms ⨾ .skip

def toBlock (pc : Local) (n : Nat) : Statement :=
  .assign pc (.operand (.constant (.int .u32) n))

/-- Resolve a switch label to its first matching case. -/
def blockAt (bits : Nat) : Arms → Body
  | .arm keys body rest =>
      cond (is_some (Language.find (eqb bits) keys)) body (blockAt bits rest)
  | .otherwise body => body

end Rust.Transfers

namespace Rust.References
open Rattle Rattle.Language Rattle.Assertions Rattle.Triples.State Rattle.Ownership
open Rattle.Sep.Statements (layout_for)

/-- A fresh slot is writable before the old bytes decode. -/
def StorageFor (C : Type) (D : Declarations) (c : Concrete) (p : Pointer) :=
  let layout := layout_for D c
  given (p.address % layout.align = 0) (someA (bytes_at C .whole p layout.size))

end Rust.References

namespace Rust.Compatibility
open Rattle Rattle.Language Rattle.Assertions Rattle.Triples Rattle.Triples.State
open Rattle.Sep.Statements Rattle.Denotation
open Borrow.Places Borrow.Flow Rust.Transfers Rust.References

-- Rattle's two ways to justify a loop. Keep the obligation ledger on a
-- partial back edge, or exhibit a strict decrease for every iteration.
inductive Progress (claim : Claim) where
  | partialClaim (ok : ¬ IsTotal claim.fold)
  | decreasing (lt : Locals → Locals → Prop) (wf : WellFounded lt)

variable {C : Type} {D : Declarations} {claim : Claim}

def Progress.again (L : Logic (space C))
    : Progress claim → Locals → Locals → Pred C → Pred C
  | .partialClaim _, _, _, P => free L claim.thread P
  | .decreasing lt _, l, l', P => given (lt l' l) P

def Selected (pc : Local) (l : Locals) (i : Nat) :=
  ∃ v, l pc = some v ∧ as_bits v = some i

abbrev OwnershipAt (C : Type) := Nat → Point → Locals → Pred C

def resumeAt (arm : Nat → Nat) (g : Graph Step) (count : Nat) (pc : Local)
    (own : OwnershipAt C) (next : List Nat) (p : Point) (l : Locals) :=
  someA
    fun j =>
      someA
        fun q =>
          given (Destination arm g count next p j q ∧ Selected pc l (arm j)) (own j q l)

-- The caller proves a triple for one actual Rattle arm. It can use the
-- source permissions, live loans and initialization facts of this visit.
-- No premise mentions the triple for the enclosing dispatch loop.
def BlockResources (L : Logic (space C)) (F : Frame D) (mode : Progress claim)
    (src : Source) (f : Language.Function) (g : Graph Step) (count pc : Nat)
    (arms : Arms) (own : OwnershipAt C) (post : Flow → Pred C) :=
  ∀ i p,
    src.arm i < count
    → Arrives g (Borrow.Flow.entry src f) i p
    → ∀ xs next,
        g i = some (xs,next)
        → ValidBlock src f p xs
        → ∀ l,
            Selected pc l (src.arm i)
            → Triple L claim (own i p l)
                (run_body (context_for F) F.locals (blockAt (src.arm i) arms) l)
                (fun r =>
                  Sum.elim
                    (fun l' =>
                      mode.again L l l'
                        (resumeAt src.arm g count pc own next (p.after xs) l'))
                    post (after_iteration r))

-- Only stack scopes and parameter stores precede the dispatch. The rules
-- expose each allocated block and require the same bytes and allocation
-- token back on every exit, while allowing the contents to change.
inductive Setup (L : Logic (space C)) (F : Frame D) (claim : Claim)
    (src : Source) (f : Language.Function) (g : Graph Step) (count : Nat)
    : Body → Locals → Pred C → (Flow → Pred C) → Prop where
  | stack {x ty c b l P Q}
    : local_type F x = some (.scalar .non_null) → concrete (context_for F) ty = some c
      → HasLayout D c
      → (∀ p : Pointer,
          HasType D (.scalar .non_null) (.ptr p)
          → let keep := allocation C .stack p (layout_for D c).size
            Setup L F claim src f g count b (Denotation.update l x (.ptr p))
              (StorageFor C D c p ∗ keep ∗ P) (fun r => StorageFor C D c p ∗ keep ∗ Q r))
      → Setup L F claim src f g count (.with_storage x ty b ⨾ .skip) l P Q
  | store {place a b l P P' Q}
    : Triple L claim P (run_statement (context_for F) F.locals (.store place a) l)
        (fun r => given (r = .normally l) P')
      → Setup L F claim src f g count b l P' Q
      → Setup L F claim src f g count (.store place a ⨾ b) l P Q
  | start {pc arms l P Q v} (mode : Progress claim) (own : OwnershipAt C)
    : 0 < count ∧ src.arm 0 = 0
      → (run_statement (context_for F) F.locals (toBlock pc 0) l).raw.out.1
        = .ret (.normally (Denotation.update l pc v))
      → as_bits v = some 0
      → Entails P (own 0 (Borrow.Flow.entry src f) (Denotation.update l pc v))
      → BlockResources L F mode src f g count pc arms own Q
      → Setup L F claim src f g count (toBlock pc 0 ⨾ .loop (dispatch pc arms) ⨾ .skip) l
          P Q

open Rattle.Checker Rattle.Ownership
open Rattle.Typing (activation hypotheses)
variable {interpret : C → Pred C}
  {claims : RunClaims} {contracts : Contracts C}
  {Z : Scene D (Stored.setting interpret D claims contracts)}
  (laws : HolderLaws Z) (s : Checker.State) (around : Around)
  (goal : Ends → Models → Prop)

/-- Resource contracts are local to stack slots, argument stores and
    individual dispatch arms. They must work for the source annotations
    that match this body, whenever the current static block is valid. -/
def ResourcesFor (src : Source) (f : Language.Function) (count : Nat) :=
  ∀ g,
    Matches src f g
    → ∀ W,
        Holds laws s around W
        → Always W goal
        → ∀ ended,
            Started Z.typing.frame
            → ∀ l,
                Knows D W.assigned l
                → let X :=
                    activation (Stored.setting interpret D claims contracts) Z.typing
                  Setup (Stored.setting interpret D claims contracts).logic Z.typing.frame
                    X.claim src f g count f.body l
                    (held
                      (hypotheses Z.typing (Checker.context_of Z s around W []) ended))
                    (post_of X .in_function)

end Rust.Compatibility
