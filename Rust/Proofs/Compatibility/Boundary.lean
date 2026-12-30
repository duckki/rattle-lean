-- Local: Derive Rattle progress, input and call premises for Rust memory safety.
module

public import Rust.Logic.Typing.Boundary
public import Rust.Proofs.Compatibility.Typing

@[expose] public section
namespace Rust.Boundary
open Rattle Rattle.Language Rattle.Assertions Rattle.Checker Rattle.Triples
open Rattle.Triples.State Rattle.Denotation Rattle.Ownership Rattle.Typing
open Rattle.Sep.Statements (Frame context_for)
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
  | structured own => exact .structured ⟨own,fun _ _ _ w _ => give _ w⟩
  | family own => exact .family ⟨own,fun _ _ _ w _ => give _ w⟩
  | indirect own => exact .indirect ⟨own,fun _ _ _ _ => by rw [← sep_assoc]; exact give _ _⟩
  | cell own => exact .cell ⟨own,fun _ _ => by rw [← sep_assoc]; exact give _ _⟩
  | exchange own =>
      refine .exchange ⟨own,?_⟩
      intro left right old oldRight _
      unfold Exchange.frame
      rw [← sep_assoc,← sep_assoc]
      exact give _ _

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

theorem exchange_contract {interpret : C → Pred C} {claims : RunClaims}
    {api : Callee → Effect C → Prop} {effect : Rust.References.Exchange}
    (me : Nat)
    (registered
      : ∀ target,
          effect.callee = some target
          → ∀ left right old oldRight,
              api target (exchangeEffect (D := D) effect left right old oldRight))
    : let L := (Stored.setting interpret D claims (effectContracts D api)).logic
      effect.contract (D := D) L ⟨me,partial_fold⟩ (L.obligations me []) := by
  intro _ target found left right old oldRight lt rt
  have exactArgs : ArgumentTypes D (exchangeEffect (D := D) (C := C) effect
      left right old oldRight).params [.ptr left,.ptr right] := .cons lt (.cons rt .nil)
  have call := Effect.transfer interpret claims me
    (registered target found left right old oldRight) exactArgs
  have eq (P : Pred C) : given True P = P :=
    assertion_eq (fun _ _ h => h.2) (fun _ _ h => ⟨trivial,h⟩)
  simpa only [exchangeEffect,eq] using call

/-- Instantiate the registered resource transition at the actual call.
    Linking must justify each registered instance by the callee's body. -/
theorem exchange_sound_calls {interpret : C → Pred C} {claims : RunClaims}
    {api : Callee → Effect C → Prop} {effect : Rust.References.Exchange}
    (base : Scene D (Stored.setting interpret D claims (effectContracts D api)))
    (registered
      : ∀ target,
          effect.callee = some target
          → ∀ left right old oldRight,
              api target (exchangeEffect (D := D) effect left right old oldRight))
    : SoundCalls (partialScene base) (.exchange effect) :=
  exchange_contract base.typing.thread.id registered

/-- A typed implementation meets the selected registry row. The precondition
    pins the actual arguments, so a row registered for different pointers
    cannot be used to execute the exchange. -/
theorem exchange_meets {interpret : C → Pred C} {claims : RunClaims}
    {api : Callee → Effect C → Prop} {effect : Rust.References.Exchange} {F : Frame D}
    {f : Language.Function} {src : Borrow.Flow.Source} {callee : Callee} {vs : List Value}
    {result : Concrete} {left right old oldRight : Pointer} (me : Nat)
    (row : (effectContracts (C := C) D api).Ghost (.call callee vs result))
    (specified : row.val = exchangeEffect (D := D) effect left right old oldRight)
    (typed : ExchangeBody F src f effect)
    (env : Denotation.context_of D f callee.generic_args = some (context_for F))
    (locals : F.locals = local_types f) (params : f.parameters = [.non_null,.non_null])
    (ret : concrete (context_for F) f.result = some F.result)
    (out : F.result = effect.resultType)
    (registered
      : ∀ target,
          effect.callee = some target
          → ∀ a b x y, api target (exchangeEffect (D := D) effect a b x y))
    : let L := (Stored.setting interpret D claims (effectContracts D api)).logic
      Triple L ⟨me,L.fold (.call callee vs result) row⟩
        (L.pre me (.call callee vs result) row)
        (denotation D f callee.generic_args vs result)
        (L.post me (.call callee vs result) row) := by
  intro L
  obtain ⟨contract,_,rfl,args⟩ := row
  change contract = _ at specified
  subst contract
  let P : Pred C := effect.before (D := D) left right old oldRight
  let ledger := L.obligations me []
  have pre :
      given (vs = [.ptr left,.ptr right]) P ∗ ledger =
        given (vs = [.ptr left,.ptr right]) (P ∗ ledger) := by
    apply assertion_eq
    · rintro v b ⟨x,y,h,⟨eq,p⟩,q⟩
      exact ⟨eq,x,y,h,p,q⟩
    · rintro v b ⟨eq,x,y,h,p,q⟩
      exact ⟨x,y,h,⟨eq,p⟩,q⟩
  change Triple L ⟨me,partial_fold⟩ (given (vs = [.ptr left,.ptr right]) P ∗ ledger) _ _
  rw [pre]
  apply Rust.Proofs.with_fact
  intro eq
  subst vs
  cases args with
  | cons leftTy rest =>
      cases rest with
      | cons rightTy _ =>
          exact typed.denotes (machineClaims := claims) rfl (exchange_contract me registered)
            env locals params ret out leftTy rightTy

theorem sound_calls (h : Uses api inputs) : SoundCalls (partialScene base) inputs := by
  suffices registers :
    ∀ args, Declared api args → SoundCalls (partialScene base) (.registers args) by
    induction inputs with
    | qualified _ _ ih => exact ih h
    | values => trivial
    | indirect | cell => trivial
    | exchange effect => exact fun _ call => by rw [h] at call; contradiction
    | registers args => exact registers args h
    | structured p => exact registers p.args h
    | family first rest => exact fun p mem => registers p.args (h p mem)
  intro args declared
  let T := Stored.setting interpret D claims (contracts C D api)
  let X := (partialScene base).typing
  let c := (activation T X).claim
  have plain : CallContracts D T.logic c args X.carried := by
    intro callee params result decl vs typed
    obtain ⟨payload,found,rule⟩ := declared.1 callee params result decl
    rw [rule]
    cases payload <;> simp only [resultRule,ResultRule.resources,emp_sep] <;>
      rw [← emp_sep X.carried] <;> exact call_row (base := base) ⟨params,_,[],found,typed⟩
  have cellsOk : CellContracts D T.logic c args X.carried := by
    intro site mem root vs typed pointers
    obtain ⟨payload,found,rule⟩ := declared.2.2 site mem
    rw [rule,← borrowed_eq C D args site root vs pointers]
    exact call_row (base := base) ⟨site.params,payload,loans args site,found,typed⟩
  refine ⟨plain,cellsOk,⟨?_,?_⟩⟩
  · intro op _
    change Rattle.Triples.Allows Rattle.Triples.partial_fold op
    unfold Rattle.Triples.Allows
    split <;> first | trivial | rfl
  intro rest op permitted
  change Rust.References.Primitive.Request args.primitives op at permitted
  rw [declared.2.1] at permitted
  cases permitted <;> contradiction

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
