-- Local: Derive Rattle entry safety from typing and an independent borrow proof.
module

public import Rust.Correctness.Compatibility
public import Rust.Proofs.Compatibility.Dataflow
public import Rust.Proofs.Compatibility.Storage.Dispatch
public import Rust.Proofs.Compatibility.References.Nested
public import Rust.Proofs.Compatibility.References.Exchange

@[expose] public section
namespace Rust.Compatibility
open Rattle.Triples Rattle.Sep.Statements Rust.Transfers Rust.References Rust.Proofs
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
      obtain ⟨param,reference,result⟩ := typed.entry
      cases typed.program with
      | linear kind _ _ => cases kind
      | dispatcher kind _ => cases kind
      | stack args _ => exact False.elim args
      | loadCell _ load =>
          exact own.safe param reference result load

/-- Recover the loan schedule from borrow safety. For dispatch, combine
    the typed arms and boundary contracts with the supplied progress proof. -/
theorem type_soundness : Correctness.TypeSoundness laws s around goal := by
  intro src f inputs typed valid calls borrow progress
  obtain ⟨boundary,program⟩ := typed
  induction program with
  | qualified _ ih =>
      cases valid with
      | qualified admitted input => exact ih _ admitted input calls boundary.2
  | linear kind trace body =>
      cases kind with
      | values =>
        cases valid with
        | values entry =>
          apply Rust.Proofs.safe_body entry
          intro W hw hg ended l ready P
          refine Storage.Linear.execute (m := claims) body rfl rfl ?_ ready
          intro enabled
          obtain ⟨mode,extra,split⟩ := trace.partialClaim progress enabled
          refine ⟨mode,?_⟩
          simp only [P,Typing.hypotheses,Typing.besides_variables,held,split]
          rw [← sep_assoc,← sep_assoc,← sep_assoc,← sep_assoc,
            sep_comm _ (_ ∗ extra),sep_assoc,sep_assoc]
          exact ⟨_,rfl⟩
      | registers args =>
        cases valid with
        | registers input =>
          apply safe_iff.mpr
          intro W hw _ ended _ l knows _
          obtain ⟨base,original,_,beginRun⟩ :=
            prepare_registers input.frame boundary.distinct
              (fun i h => ⟨(boundary.parameter i h).1,(boundary.parameter i h).2.1⟩)
              input.holder hw knows ended
          apply beginRun
          let S := Stored.setting interpret D claims contracts
          apply bind_when (Storage.Linear.executeWith (m := claims) (base := base)
            (L := S.logic) (claim := (Typing.activation S Z.typing).claim)
            (carry := Z.typing.carried) body rfl rfl (trace.partialClaim progress) calls.2.2 (at_entry input.frame hw knows) calls.1.frame
            (fun _ _ => ⟨_,emp,input.own,(emp_sep _).symm⟩) (input.nested base) input.fixedFields
            (fun i h _ _ => original i h))
          rintro _ ⟨v,ty,rfl⟩
          exact Triple.ret (fun view r h => ⟨ty,input.result base v ty view r h⟩)
  | dispatcher kind program =>
      obtain ⟨g,checked⟩ := borrow
      cases kind with
      | registers =>
        cases valid with
        | registers input => exact program.safe boundary input calls checked progress
      | components entry =>
        cases valid with
        | structured input =>
          exact Storage.structured_cases
            (fun _ => ⟨boundary,.dispatcher (.components entry) program⟩)
            input (fun _ => calls) checked progress
  | @family first rest programs _ =>
      obtain ⟨g,checked⟩ := borrow
      cases valid with
      | family input =>
        letI : Nonempty (InputCase first rest) := ⟨first,.head _⟩
        exact Storage.structured_cases (params := fun i : InputCase first rest => i.val)
          (fun i => ⟨(boundary i.val i.property).2,programs i.val i.property⟩)
          input (fun i => calls i.val i.property) checked progress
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
      | registers input => exact program.safe boundary input calls checked progress
      | structured input => exact program.structured boundary input calls checked progress
      | family _ | indirect _ | cell _ => contradiction
      | exchange _ | qualified _ _ => contradiction
  | indirect _ body =>
      cases valid with
      | indirect input => exact input.safe boundary.1 boundary.2 body
  | loadCell _ body =>
      obtain ⟨param,source,result⟩ := boundary
      cases valid with
      | cell input => exact input.safe param source result body
  | exchange body =>
      obtain ⟨arity,left,right,result⟩ := boundary
      cases valid with
      | exchange input => exact input.safe arity left right result body calls
  | @blocks args layout params entry blocks =>
      obtain ⟨g,checked⟩ := borrow
      obtain ⟨inv,start,rows⟩ := blocks
      cases valid with
      | registers input =>
          cases layout with
          | straight =>
              obtain ⟨⟨events,next⟩,row⟩ := Option.isSome_iff_exists.mp entry
              obtain ⟨table,plain,done,ops⟩ := rows 0 [] events next rfl .entry row _ start
              subst next
              exact input.safe calls params checked row plain ops
          | loop pc arms count =>
              obtain ⟨body,positive,first,slot,plain⟩ := entry
              exact dispatch_compatibility src f _ g checked
                (input.resources calls params body ⟨positive,first⟩ start slot plain
                  (fun j prior events next state bound visit row ok =>
                    rows j prior events next bound visit row state ok) progress checked)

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
