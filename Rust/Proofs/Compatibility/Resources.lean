-- Local: Rattle resource obligations for individual arms and the stack prologue.
module

public import Rust.Logic.Typing.Instructions.Entry

@[expose] public section
namespace Rust.Compatibility
open Rattle Rattle.Language Rattle.Assertions Rattle.Triples Rattle.Triples.State
open Rattle.Sep.Statements Rattle.Denotation
open Borrow.Places Borrow.Flow Rust.Transfers Rust.References

variable {C : Type} {D : Declarations} {claim : Claim}

/-- Semantic obligations for each visited arm and its successors. -/
def BlockResources (L : Logic (space C)) (F : Frame D) (mode : Progress claim)
    (src : Source) (f : Language.Function) (g : Graph Step) (count pc : Nat)
    (arms : Arms) (own : OwnershipAt C) (post : Flow → Pred C) :=
  BlockChecks L mode src f g count pc arms own post
    fun b l P Q =>
      Triple L claim P (run_body (context_for F) F.locals b l) Q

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
          0 < p.address ∧ p.address + (layout_for D c).size < address_space D.target
          → let keep := allocation C .stack p (layout_for D c).size
            Setup L F claim src f g count b (Denotation.update l x (.ptr p))
              (StorageFor C D c p ∗ keep ∗ P) (fun r => StorageFor C D c p ∗ keep ∗ Q r))
      → Setup L F claim src f g count (.with_storage x ty b ⨾ .skip) l P Q
  | store {place a b l P P' Q}
    : Triple L claim P (run_statement (context_for F) F.locals (.store place a) l)
        (fun r => given (r = .normally l) P')
      → Setup L F claim src f g count b l P' Q
      → Setup L F claim src f g count (.store place a ⨾ b) l P Q
  | start {pc arms l P Q} (mode : Progress claim) (own : OwnershipAt C)
    : 0 < count ∧ src.arm 0 = 0 → local_type F pc = some (.scalar (.int .u32))
      → Entails P
          (own 0 (Borrow.Flow.entry src f) (Denotation.update l pc (.int .u32 (.pos 0))))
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

/-- Stack, store and dispatch obligations for one placement of loan ends. -/
def ResourcesFor (src : Source) (f : Language.Function) (count : Nat) (g : Graph Step) :=
  AtEntry laws s around goal
    fun claim =>
      Setup (Stored.setting interpret D claims contracts).logic Z.typing.frame claim src f
        g count f.body

end Rust.Compatibility
