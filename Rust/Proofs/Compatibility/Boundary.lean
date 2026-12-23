-- Local: Derive Rattle progress, input and call premises for Rust memory safety.
module

public import Rust.Typing.Boundary
public import Rust.Proofs.Compatibility.Typing

@[expose] public section
namespace Rust.Boundary
open Rattle Rattle.Language Rattle.Assertions Rattle.Checker Rattle.Triples
open Rattle.Triples.State Rattle.Denotation Rattle.Ownership Rattle.Typing
open Rust.References Rust.Transfers

variable {C : Type} {D : Declarations} {S : Setting (space C)} {Z : Scene D S}
  {s : Checker.State} {around : Around} {goal : Ends → Models → Prop}
  {f : Language.Function} {inputs : Inputs}

private theorem return_ledger (Z : Scene D S) (w : Value)
    : (activation S (scene Z).typing).post w = (scene Z).typing.carried := by
  change emp ∗ (S.logic.obligations _ [] ∗ emp) = _
  rw [emp_sep,sep_emp]
  rfl

theorem InputsAt.valid {laws : HolderLaws (scene Z)}
    (h : InputsAt (scene Z) s around f inputs)
    : ValidInputs laws s around goal f inputs := by
  have give (P : Pred C) (w : Value) :
      Entails (P ∗ (scene Z).typing.carried) ((activation S (scene Z).typing).post w) := by
    rw [return_ledger,sep_comm]
    exact discard
  cases h with
  | values entry =>
      refine .values ⟨entry,?_⟩
      intro W _ _ ended w _
      rw [return_ledger]
      simp only [hypotheses,besides_variables,held]
      rw [← sep_assoc,← sep_assoc,← sep_assoc,← sep_assoc,
        sep_comm _ (scene Z).typing.carried, sep_assoc]
      exact discard
  | registers own => exact .registers ⟨own,fun _ w _ => give _ w⟩
  | structured own => exact .structured ⟨own,fun _ _ w _ => give _ w⟩

private theorem borrowed_eq (C : Type) (D : Declarations) (args : RegisterTypes)
    (site : CellCall) (base : Local → Pointer) (vs : List Value)
    (matchArgs : ∀ n i, (n,i) ∈ site.loans → vs[n]? = some (.ptr (base i)))
    : borrowed C D vs (loans args site)
      = lent C D args base (site.loans.map Prod.snd) := by
  unfold loans
  generalize site.loans = xs at *
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      obtain ⟨n,i⟩ := a
      simp only [List.map,borrowed,matchArgs n i (.head _),lent]
      rw [ih (fun n i h => matchArgs n i (.tail _ h))]

variable {interpret : C → Pred C} {claims : RunClaims} {api : Interface}
  {base : Scene D (Stored.setting interpret D claims (contracts C D api))}

private theorem call_row {callee vs result} (row : Row D api callee vs result)
    : let T := Stored.setting interpret D claims (contracts C D api)
      let X := (partialScene base).typing
      CallAt D T.logic (activation T X).claim (resultRule row.payload)
        (borrowed C D vs row.loans ∗ X.carried) callee vs result := by
  intro T X
  let loan := borrowed C D vs row.loans
  let me := base.typing.thread.id
  let ledger := T.logic.obligations me []
  change CallAt D T.logic ⟨me,partial_fold⟩ _ (loan ∗ ledger) _ _ _
  refine ⟨row,emp,⟨fun _ => rfl,.inl trivial⟩,?_,?_,?_⟩
  · rw [sep_emp]; exact entails_refl _
  · intro _
    rw [sep_comm loan]
    exact Rust.Proofs.empty_obligations _ _ _
  · intro w
    rw [sep_emp]
    exact entails_refl _

/-- Discharge the call premise of `Instructions.body_call` without losing
    the dependency of the resource update on the value actually returned. -/
theorem Effect.transfer (interpret : C → Pred C) (claims : RunClaims) (me : Nat)
    {effects : Callee → Effect C → Prop} {e : Effect C} {callee vs}
    (decl : effects callee e) (typed : ArgumentTypes D e.params vs)
    : let T := Stored.setting interpret D claims (effectContracts D effects)
      let ledger := T.logic.obligations me []
      TransferAt D T.logic ⟨me,partial_fold⟩ e.rule (e.pre vs ∗ ledger)
        callee vs e.result (fun w => e.post vs w ∗ ledger) := by
  intro T ledger
  refine ⟨⟨e,decl,rfl,typed⟩,emp,⟨fun _ => rfl,.inl trivial⟩,?_,?_,?_⟩
  · rw [sep_emp]; exact entails_refl _
  · intro _
    rw [sep_comm (e.pre vs)]
    exact Rust.Proofs.empty_obligations _ _ _
  · intro w
    rw [sep_emp]
    exact entails_refl _

theorem sound_calls (h : Uses api inputs) : SoundCalls (partialScene base) inputs := by
  suffices registers :
    ∀ args, Declared api args → SoundCalls (partialScene base) (.registers args) by
    cases inputs with
    | values => trivial
    | registers args => exact registers args h
    | structured p => exact registers p.args h
  intro args declared
  let T := Stored.setting interpret D claims (contracts C D api)
  let X := (partialScene base).typing
  let c := (activation T X).claim
  have plain : CallContracts D T.logic c args X.carried := by
    intro callee params result decl vs typed
    obtain ⟨payload,found,rule⟩ := declared.1 callee params result decl
    rw [rule,← emp_sep X.carried]
    exact call_row (base := base) ⟨params,payload,[],found,typed⟩
  have cellsOk : CellContracts D T.logic c args X.carried := by
    intro site mem root vs typed pointers
    obtain ⟨payload,found,rule⟩ := declared.2 site mem
    rw [rule,← borrowed_eq C D args site root vs pointers]
    exact call_row (base := base) ⟨site.params,payload,loans args site,found,typed⟩
  exact ⟨plain,cellsOk⟩

end Rust.Boundary

namespace Rust.Compatibility
open Rattle Rattle.Checker Rattle.Triples.State Rattle.Ownership
open Rust.Borrow.Flow

variable {C : Type} {D : Language.Declarations} {interpret : C → Pred C}
  {claims : RunClaims} {api : Boundary.Interface}
  {base : Scene D (Stored.setting interpret D claims (Boundary.contracts C D api))}
  {rules : HolderLaws (Boundary.scene base)} {s : Checker.State} {around : Around}
  {goal : Ends → Models → Prop}

/-- When only a typed return is required, the boundary obligations
    reduce to interpreting the parameters and looking up signatures. -/
theorem memory_type_soundness {src : Source} {f : Language.Function} {inputs : Inputs}
    (typed : WellTyped base.typing.frame src f inputs) (borrow : BorrowSafe src f)
    (ownership : Boundary.InputsAt (Boundary.scene base) s around f inputs)
    (uses : Boundary.Uses api inputs)
    : Safe rules s around goal (.about .to_go_on (.before_body f.body .in_function)) :=
  safety_compatibility (Z := Boundary.typedReturn base) (laws := {rules with}) _ _ _
    typed ownership.valid (Boundary.sound_calls uses) borrow

end Rust.Compatibility
