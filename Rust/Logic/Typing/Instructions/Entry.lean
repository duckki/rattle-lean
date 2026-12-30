-- Local: contracts for Rust's structural lowering and Rattle's function boundary.
module

public import Rust.Logic.Typing.References.Operations
public import Rust.Logic.Typing.Instructions.Body
public import Rust.Translation.Readback
public import Rattle.Logic.Assertions.Separation
public import Rattle.Logic.Checker.Proofs
public import Rattle.Logic.Ownership.Setting
public import Rust.Logic.BorrowSafety.Analysis.Reachability

@[expose] public section
namespace Rust.Compatibility
open Rattle Rattle.Language Rattle.Assertions Rattle.Triples Rattle.Triples.State
open Rattle.Sep.Statements Rattle.Denotation
open Borrow.Places Borrow.Flow Rust.Transfers Rust.References

variable {C : Type} {D : Declarations} {claim : Claim}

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

/-- Check each reachable arm with its source facts, permissions and live loans. -/
def BlockChecks (L : Logic (space C)) (mode : Progress claim)
    (src : Source) (f : Language.Function) (g : Graph Step) (count pc : Nat)
    (arms : Arms) (own : OwnershipAt C) (post : Flow → Pred C)
    (check : Body → Locals → Instructions.Rule (space C) Flow) :=
  ∀ i p,
    src.arm i < count
    → Arrives g (Borrow.Flow.entry src f) i p
    → ∀ xs next,
        g i = some (xs,next)
        → ValidBlock src f p xs
        → ∀ l,
            Selected pc l (src.arm i)
            → check (blockAt (src.arm i) arms) l (own i p l)
                (fun r =>
                  Sum.elim
                    (fun l' =>
                      mode.again L l l'
                        (resumeAt src.arm g count pc own next (p.after xs) l'))
                    post (after_iteration r))

open Rattle.Checker Rattle.Ownership
open Rattle.Typing (activation hypotheses)
variable {interpret : C → Pred C}
  {claims : RunClaims} {contracts : Contracts C}
  {Z : Scene D (Stored.setting interpret D claims contracts)}
  (laws : HolderLaws Z) (s : Checker.State) (around : Around)
  (goal : Ends → Models → Prop)

/-- Interpret a local rule under Rattle's actual function entry and return contract. -/
def AtEntry (check : Claim → Locals → Instructions.Rule (space C) Flow) :=
  ∀ W,
    Holds laws s around W
    → Always W goal
    → ∀ ended,
        Started Z.typing.frame
        → ∀ l,
            Knows D W.assigned l
            → let X := activation (Stored.setting interpret D claims contracts) Z.typing
              check X.claim l
                (held (hypotheses Z.typing (Checker.context_of Z s around W []) ended))
                (post_of X .in_function)

end Rust.Compatibility

namespace Rust.Instructions
open Rattle Rattle.Language Rattle.Denotation Rattle.Assertions Rattle.Sep.Statements
open Rattle.Triples Rattle.Triples.State Rattle.Checker Rattle.Ownership
open Rust.Compatibility Rust.Embedding Rust.References Rust.Borrow.Places Rust.Borrow.Flow

variable {C : Type} {D : Declarations}

/-- Traverse the actual stack and argument copies. Only the dispatch needs an
    invariant indexed by source point, and each arm uses the structural rules. -/
def prologue (L : Logic (space C)) (F : Frame D) (claim : Claim)
    (src : Source) (f : Language.Function) (g : Graph Step) (count : Nat)
    : Dispatch → Locals → Rule (space C) Flow
  | .stack x ty rest, l =>
      fun P Q =>
        local_type F x = some (.scalar .non_null)
        ∧ ∃ c,
            concrete (context_for F) ty = some c
            ∧ HasLayout D c
            ∧ ∀ p : Pointer,
                HasType D (.scalar .non_null) (.ptr p)
                → let keep := allocation C .stack p (layout_for D c).size
                  prologue L F claim src f g count rest (Denotation.update l x (.ptr p))
                    (StorageFor C D c p ∗ keep ∗ P)
                    (fun r => StorageFor C D c p ∗ keep ∗ Q r)
  | .store place a tail, l =>
      fun P Q =>
        ∃ P',
          Effects L claim P (run_statement (context_for F) F.locals (.store place a) l)
            (fun r => given (r = .normally l) P')
          ∧ prologue L F claim src f g count tail l P' Q
  | .start pc cases, l =>
      fun P Q =>
        (0 < count ∧ src.arm 0 = 0)
        ∧ local_type F pc = some (.scalar (.int .u32))
        ∧ ∃ (mode : Progress claim) (own : OwnershipAt C),
            Entails P
              (own 0 (Borrow.Flow.entry src f)
                (Denotation.update l pc (.int .u32 (.pos 0))))
            ∧ BlockChecks L mode src f g count pc cases own Q
                (body L claim (context_for F) F.locals)

variable {interpret : C → Pred C}
  {claims : RunClaims} {contracts : Contracts C}
  {Z : Scene D (Stored.setting interpret D claims contracts)}
  (laws : HolderLaws Z) (s : Checker.State) (around : Around)
  (goal : Ends → Models → Prop)

/-- Instruction and invariant obligations for the given loan schedule. -/
def Conditions (src : Source) (f : Language.Function) (g : Graph Step)
    (count : Nat) (plan : Dispatch) :=
  AtEntry laws s around goal
    fun claim =>
      prologue (Stored.setting interpret D claims contracts).logic Z.typing.frame
        claim src f g count plan

end Rust.Instructions
