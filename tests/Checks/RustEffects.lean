-- Local: Prove call typing for field views and correlated reference updates.
import Rust.Proofs.Compatibility.Boundary
import Rust.Proofs.Compatibility.Instructions.Ownership
import Rust.Proofs.Compatibility.Storage.Arguments

namespace Tests.Rust.Effects
open Rattle Rattle.Language Rattle.Denotation Rattle.Assertions Rattle.Triples
open Rattle.Triples.State Rattle.Sep.Statements Rattle.Ownership Rattle.Checker
open Rust.References Rust.Storage Rust.Boundary Rust.Transfers

variable {C : Type} {D : Declarations}
private abbrev ptrTy := Concrete.scalar .non_null

private def twoFields : List (Concrete × ResultRule) :=
  [(ptrTy,.project 0 0),(ptrTy,.project 0 4)]

private def atOffset (i off : Nat) : Origin :=
  .refined fun base w => w = .ptr (offset_by (base i) off)

-- A single input can supply two distinct fields of the returned product.
theorem split (parent : Concrete)
    : Returned [.root 3] (.product D parent twoFields)
        (.product D parent (twoFields.map Prod.fst) [atOffset 3 0,atOffset 3 4]) := by
  refine Returned.product rfl ?_
  intro i f o get hit
  match i with
  | 0 => cases get; cases hit; exact Returned.project (n := 0) 0 rfl
  | 1 => cases get; cases hit; exact Returned.project (n := 0) 4 rfl
  | _ + 2 => cases get

example (parent : Concrete)
    : Reported [.root 3] parent (.reporting parent (.product D parent twoFields))
        (.product D parent (twoFields.map Prod.fst) [atOffset 3 0,atOffset 3 4]) :=
  .success (split parent)

example (p : Pointer) : ¬ ResultRule.Holds D ptrTy [.ptr p] (.ptr p) (.project 0 4) := by
  rintro ⟨q,h,e⟩
  cases h
  have addr := congrArg Pointer.address (Value.ptr.inj e)
  simp [offset_by] at addr

example (src : Rust.Borrow.Flow.Source) (start : Locations)
    (input : src.reference 0 = some true) (out : src.reference 1 = some false)
    : Binding src start 1 [.copy 0] [((0,[]),(1,[]))] (.project 0 4)
        (focus start 1 ((start 0).1,(start 0).2 + 4)) :=
  .project rfl input out (by simp)

example (src : Rust.Borrow.Flow.Source) (start next : Locations) (rule : ResultRule)
    (input : src.reference 0 = some false) (out : src.reference 1 = some true)
    : ¬ Binding src start 1 [.copy 0] [((0,[]),(1,[]))] rule next := by
  intro bind
  cases bind with
  | alias _ h k =>
      rw [input] at h
      rw [out] at k
      cases h
      contradiction
  | project _ h k cap =>
      rw [input] at h
      rw [out] at k
      cases h
      cases k
      cases cap rfl

private def pick (D : Declarations) : ResultRule :=
  .choice D ptrTy [.alias 1,.alias 2]

example : Returned [.value,.root 7,.root 7] (pick D) (.root 7) := by
  apply Returned.choice
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl) <;> exact .alias rfl

-- A selector returns one argument and stores the other. Keep the
-- association on both outcomes, even when the arguments alias.
private def select (D : Declarations) (cell : Value → Value → Pred C) (old : Value)
    : Effect C where
  params := [ptrTy,ptrTy,ptrTy]
  result := ptrTy
  rule := pick D
  pre
    | [slot,_,_] => cell slot old
    | _ => never
  post
    | [slot,a,b], w => cell slot (if w = a then b else a)
    | _, _ => never

example (slot a b w : Value) : (pick D).Holds D ptrTy [slot,a,b] w ↔ w = a ∨ w = b := by
  change (∃ r ∈ [ResultRule.alias 1,.alias 2], r.Holds D ptrTy [slot,a,b] w) ↔ _
  simp [ResultRule.Holds,eq_comm]

theorem select_transfer (interpret : C → Pred C) (claims : RunClaims) (me : Nat)
    (effects : Callee → Effect C → Prop) (callee : Callee)
    (cell : Value → Value → Pred C) (slot old a b : Value)
    (decl : effects callee (select D cell old))
    (typed : ArgumentTypes D [ptrTy,ptrTy,ptrTy] [slot,a,b])
    : let T := Stored.setting interpret D claims (effectContracts D effects)
      let ledger := T.logic.obligations me []
      TransferAt D T.logic ⟨me,partial_fold⟩ (pick D)
        (cell slot old ∗ ledger) callee [slot,a,b] ptrTy
        (fun w => cell slot (if w = a then b else a) ∗ ledger) :=
  Effect.transfer interpret claims me decl typed

-- Both the returned reborrow and the new cell refer to the incoming
-- argument. The borrow judgment separately bounds the result lifetime.
private def reset (cell : Value → Value → Pred C) (old : Value) : Effect C where
  params := [ptrTy,ptrTy]
  result := ptrTy
  rule := .alias 1
  pre
    | [slot,_] => cell slot old
    | _ => never
  post
    | [slot,new], _ => cell slot new
    | _, _ => never

theorem reset_transfer (interpret : C → Pred C) (claims : RunClaims) (me : Nat)
    (effects : Callee → Effect C → Prop) (callee : Callee)
    (cell : Value → Value → Pred C) (slot old new : Value)
    (decl : effects callee (reset cell old))
    (typed : ArgumentTypes D [ptrTy,ptrTy] [slot,new])
    : let T := Stored.setting interpret D claims (effectContracts D effects)
      let ledger := T.logic.obligations me []
      TransferAt D T.logic ⟨me,partial_fold⟩ (.alias 1) (cell slot old ∗ ledger)
        callee [slot,new] ptrTy (fun _ => cell slot new ∗ ledger) :=
  Effect.transfer interpret claims me decl typed

end Tests.Rust.Effects
