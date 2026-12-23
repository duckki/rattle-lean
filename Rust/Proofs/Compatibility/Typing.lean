-- Local: Derive Rattle entry safety from typing and an independent borrow proof.
module

public import Rust.Correctness.Compatibility
public import Rust.Proofs.Compatibility.Dataflow
public import Rust.Proofs.Compatibility.Storage.Dispatch
public import Rust.Proofs.Compatibility.References.Nested
public import Rust.Proofs.Compatibility.References.Exchange

@[expose] public section
namespace Rust.Compatibility
open Rattle Rattle.Language Rattle.Assertions Rattle.Triples.State Rattle.Checker
  Rattle.Ownership Rust.Borrow.Flow

/-- Check a topological order of the projected source rows. Include
    synthetic rows for cleanup and result writes. Rank the actual
    dispatch arms so splitting source histories cannot mask a cycle. -/
def orderedRows (src : Source) (f : Language.Function) (order : List Nat) : Bool :=
  let rank := (order.map src.arm).reverse.idxOf
  order.contains 0
  && order.all
      fun i =>
        match src.accesses f i with
        | none => false
        | some (_,next) =>
            next.all
              fun j =>
                order.contains j && decide (rank (src.arm j) < rank (src.arm i))

/-- The entry and successor checks cover every visit. The decreasing
    rank also suffices for a total claim with a nonempty ledger. -/
theorem progress_of_order {C : Type} {D : Declarations}
    {S : Rattle.Typing.Setting (space C)} {Z : Scene D S} {src : Source}
    {f : Language.Function} (order : List Nat) (ok : orderedRows src f order = true)
    : Rust.DispatchProgress Z src f := by
  let rank := (order.map src.arm).reverse.idxOf
  rw [orderedRows,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at ok
  have edge {i j xs next} (seen : i ∈ order) (row : src.accesses f i = some (xs,next))
      (mem : j ∈ next) : j ∈ order ∧ rank (src.arm j) < rank (src.arm i) := by
    have here := ok.2 i seen
    rw [row] at here
    simpa [rank] using List.all_eq_true.mp here j mem
  have visits {j prior} (reach : Reaches (src.accesses f) j prior) : j ∈ order := by
    induction reach with
    | entry => exact ok.1
    | edge _ row mem ih => exact (edge ih row mem).1
  exact fun _ _ _ =>
    .inl ⟨rank,fun _ _ _ _ visit row _ h => (edge (visits visit) row h).2⟩

variable {C : Type} {D : Declarations} {interpret : C → Pred C}
  {claims : RunClaims} {contracts : Contracts C}
  {Z : Scene D (Stored.setting interpret D claims contracts)}
  {laws : HolderLaws Z} {s : Checker.State} {around : Around}
  {goal : Ends → Models → Prop}

/-- A typed reference-cell return justifies the Rattle instructions from
    the input holder and result contract, independently of source lifetimes. -/
theorem cell_entry_of_typing {src : Source} {f : Language.Function} {i off : Nat}
    (typed : WellTyped Z.typing.frame src f (.cell i off))
    (input : ValidInputs laws s around goal f (.cell i off))
    : Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function)) := by
  cases input with
  | cell own =>
      cases typed with
      | stack args _ => exact False.elim args
      | loadCell param reference result _ load =>
          exact own.safe param reference result load

/-- Recover the loan schedule from borrow safety. For dispatch, combine
    the typed arms and boundary contracts with the supplied progress proof. -/
theorem type_soundness : Correctness.TypeSoundness laws s around goal := by
  intro src f inputs typed valid calls borrow progress
  cases typed with
  | transfers body path =>
      cases valid with
      | values entry => exact transfer_safe_of_borrow_safe entry body path borrow
  | @spill xs body path =>
      cases valid with
      | values entry =>
          apply Rust.Proofs.safe_body entry
          intro W hw hg ended l ready P
          apply Storage.scoped_body (m := claims) rfl rfl body ready
          rw [Transfers.Initialized,entry.locals]
          obtain ⟨raw,walk,same⟩ := path
          intro i bound
          by_cases param : i < f.parameters.length
          · simp [Transfers.parameters,Borrow.Places.fromEntry,param]
          rcases same i (Nat.le_of_not_lt param) bound with eq | ⟨_,_,eq⟩
          · rw [← eq]
            exact Borrow.Flow.function_initialization src f (fun i => Borrow.Places.onLocal i raw)
              ⟨raw,walk,fun _ _ => rfl⟩ borrow i bound
          · simp [Transfers.parameters,Borrow.Places.fromEntry,param,eq,
              Borrow.Places.afterInitialization]
  | stack arg program =>
      obtain ⟨_,checked⟩ := borrow
      cases valid with
      | values entry =>
          exact dispatch_compatibility _ _ _ _ checked
            (program.resources entry checked progress)
      | registers input => exact program.safe arg input calls checked progress
      | structured input => exact program.structured arg input calls checked progress
      | cell _ => contradiction
      | exchange _ => contradiction
  | direct arg row plain ops =>
      obtain ⟨_,checked⟩ := borrow
      cases valid with
      | registers input => exact input.safe calls arg checked row plain ops
  | loadCell param source result _ body =>
      cases valid with
      | cell input => exact input.safe param source result body
  | exchange arity left right result body =>
      cases valid with
      | exchange input => exact input.safe arity left right result body calls
  | dispatch arg body positive first zero slot plain ops =>
      obtain ⟨g,checked⟩ := borrow
      cases valid with
      | registers input =>
          exact dispatch_compatibility src f _ g checked
            (input.resources calls arg body ⟨positive,first⟩ zero slot plain ops progress checked)

/-- Even a self edge is admissible. The empty ledger is a thread
    resource and does not constrain the live loans along that edge. -/
theorem partial_progress {src : Source} {f : Language.Function}
    : DispatchProgress (partialScene Z) src f :=
  fun _ _ _ =>
    .inr
      ⟨by simp [partialScene,Triples.IsTotal,Triples.partial_fold], emp,(sep_emp _).symm⟩

/-- The partial scene discharges the general theorem's progress premise. -/
theorem safety_compatibility : Correctness.SafetyCompatibility laws s around goal :=
  fun _ _ _ typed valid calls borrow =>
    type_soundness _ _ _ typed valid calls borrow partial_progress

end Rust.Compatibility
