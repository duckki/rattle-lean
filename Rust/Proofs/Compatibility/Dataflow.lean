-- Local: Derive Rattle Safe from borrow and dataflow witnesses with explicit resource premises.
module

public import Rust.Proofs.BorrowSafety.Dataflow
public import Rust.Proofs.Coverage.Values
public import Rust.Proofs.Compatibility.Control.Branches
public import Rust.Proofs.Compatibility.References.Safety

@[expose] public section
namespace Rust.Compatibility
open Rust.Coverage Rust.Transfers
open Rattle.Checker (Safe)
open scoped Rattle.Language
open Rust.Borrow (available)
open Rust.Borrow.Flow Rust.Borrow.Places
open Rattle.Language (Function local_types)

variable {src : Source} {f : Function}

/-- No particular placement of ends, per-local description or execution
    proof is assumed of the borrow-safety witness. -/
theorem transfer_safe_of_borrow_safe {D : Rattle.Language.Declarations}
    {R : Rattle.Assertions.Resources} {S : Rattle.Typing.Setting R}
    {Z : Rattle.Checker.Scene D S} {laws : Rattle.Checker.HolderLaws Z}
    {s around goal traces}
    : Entry laws s around goal f
      → TypedTransfers Z.typing.frame f.body traces
      → SourcePath src f traces
      → Rust.BorrowSafe src f
      → Safe laws s around goal
          (.about .to_go_on (.before_body f.body .in_function)) := by
  intro entry body path safe
  apply safe_of_initialized entry body
  rw [Initialized,entry.locals]
  exact function_initialization _ _ _ path safe

section Transfers
variable {D : Rattle.Language.Declarations}
  {R : Rattle.Assertions.Resources} {S : Rattle.Typing.Setting R}
  {Z : Rattle.Checker.Scene D S} {laws : Rattle.Checker.HolderLaws Z}
  {s around goal} {xs : Traces}

/-- For typed value transfers, Rattle safety at a possible entry supplies
    initialization. On each projected walk, the source must also permit
    the accesses and exclude reuse of moved places. -/
theorem borrow_safe_of_transfer_safe (frame : FrameMatches Z s around f)
    (real : Realized laws s around goal f)
    (body : TypedTransfers Z.typing.frame f.body xs) (shape : ValueBody src f)
    (safe : Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function)))
    (accesses
      : ∀ raw,
          Walk (src.accesses f) 0 raw
          → ∀ i,
              i < (local_types f).length
              → onLocal i raw <+: xs i
                ∧ Permitted (src.permissions i) (decide (i < f.parameters.length))
                    (onLocal i raw)
                ∧ NoReuse [] (onLocal i raw))
    : Rust.BorrowSafe src f := by
  apply (value_characterization src f shape).mpr
  intro raw walk i hi
  obtain ⟨sub,permissions,noReuse⟩ := accesses raw walk i hi
  have init := initialized_of_safe frame body real safe i (by rw [frame.locals]; exact hi)
  apply (trace_characterization _ _ _).mp
  exact (prefix_conditions body i _ sub init).mpr ⟨permissions,noReuse⟩

/-- Straight-line value transfers with exact source access correspondence.
    Safe observes initialization. Copy, mutability, and use after move are
    the independent static conditions. -/
theorem analysis_transfers
    : Entry laws s around goal f
      → Realized laws s around goal f
      → TypedTransfers Z.typing.frame f.body xs
      → ValueBody src f
      → SourcePath src f xs
      → (∀ raw,
          Walk (src.accesses f) 0 raw
          → ∀ i, i < (local_types f).length → onLocal i raw <+: xs i)
      → (Analyzed src f
          ↔ Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function))
            ∧ ∀ i,
                i < (local_types f).length
                → Permitted (src.permissions i) (decide (i < f.parameters.length)) (xs i)
                  ∧ NoReuse [] (xs i)) := by
  intro entry real body shape path prefixBound
  rw [analyzed_iff]
  constructor
  · intro ok
    refine ⟨transfer_safe_of_borrow_safe entry body path ok,?_⟩
    obtain ⟨raw,walk,same⟩ := path
    intro i hi
    have valid := (value_characterization src f shape).mp ok _ walk i hi
    rw [same i hi] at valid
    exact ((access_conditions body i _ _).mp ((trace_characterization _ _ _).mpr valid)).2
  · rintro ⟨safe,extra⟩
    apply borrow_safe_of_transfer_safe entry.toFrameMatches real body shape safe
    intro raw walk i hi
    have sub := prefixBound raw walk i hi
    have init := initialized_of_safe entry.toFrameMatches body real safe i
      (by rw [entry.locals]; exact hi)
    refine ⟨sub,(prefix_conditions body i _ sub init).mp ?_⟩
    have ok := (access_conditions body i _ _).mpr ⟨init,extra i hi⟩
    obtain ⟨tail,eq⟩ := sub
    rw [← eq] at ok
    generalize parameters f i = b at ok ⊢
    cases b
    · exact ((check_append _ none _ _).mp ok).1
    · exact ((check_append _ (some (fun _ => available)) _ _).mp ok).1

end Transfers

/-- Compiler control flow adds a dispatch local with no source counterpart.
    Each arm has to agree with the actual source accesses for the other locals. -/
theorem analysis_branches {D : Rattle.Language.Declarations}
    {R : Rattle.Assertions.Resources.{0}} {S : Rattle.Typing.Setting R}
    {Z : Rattle.Checker.Scene D S} {laws : Rattle.Checker.HolderLaws Z}
    {s around goal pc arms paths}
    : Entry laws s around goal f
      → f.body = (toBlock pc 0 ⨾ .loop (dispatch pc arms) ⨾ .skip)
      → Routes Z.typing.frame pc arms (toBlock pc 0 ⨾ .skip) paths
      → (∀ xs ∈ paths,
          ∃ raw,
            Walk (src.accesses f) 0 raw
            ∧ ∀ i, i < (local_types f).length → i ≠ pc → onLocal i raw = xs i)
      → Analyzed src f
      → Safe laws s around goal
          (.about .to_go_on (.before_body f.body .in_function)) := by
  intro entry code routes correspondence ok
  apply branch_of_initialized entry code routes
  intro xs hx i hi
  rw [entry.locals] at hi
  obtain ⟨raw,walk,same⟩ := correspondence xs hx
  by_cases eq : i = pc
  · subst i
    cases routes with
    | jump target more =>
        obtain ⟨ys,_,rfl⟩ := List.mem_map.mp hx
        simp [before,fromEntry,afterInitialization]; split <;> rfl
    | finish tail =>
        cases tail with
        | assign _ _ rest => cases rest
    | assign _ _ rest =>
        cases rest with
        | finish tail => cases tail
  · rw [← same i hi eq]
    exact function_initialization src f (fun j => onLocal j raw) ⟨raw,walk,fun _ _ => rfl⟩
      (analyzed_iff.mp ok) i hi

open Rattle.Triples.State Rattle.Ownership
/-- Connecting the same function-wide predicate to a reference contract
    requires the actual ownership and layout facts for memory operations. -/
theorem reference_safe_of_borrow_safe {C : Type} {D : Rattle.Language.Declarations}
    {interpret : C → Pred C} {m : RunClaims} {contracts : Contracts C}
    {Z : Rattle.Checker.Scene D (Stored.setting interpret D m contracts)}
    {laws : Rattle.Checker.HolderLaws Z} {s around goal traces i P}
    : FrameMatches Z s around f
      → i < f.parameters.length
      → Rattle.Sep.Statements.local_type Z.typing.frame i = some (.scalar .non_null)
      → Rust.References.ReferenceTo Z s i P
      → Rust.References.Using Z P [i] f.body traces
      → SourcePath src f traces
      → Rust.BorrowSafe src f
      → Safe laws s around goal
          (.about .to_go_on (.before_body f.body .in_function)) := by
  intro entry param ty ref body path safe
  apply References.initialized_safety entry param ty ref body
  rw [entry.locals]
  exact function_initialization _ _ _ path safe

/-- The proof may insert loan ends at any point in a chain of reference
    operations. Actual reads, writes and reborrows must match a source path. -/
theorem analysis_references {C : Type} {D : Rattle.Language.Declarations}
    {interpret : C → Pred C} {m : RunClaims} {contracts : Contracts C}
    {Z : Rattle.Checker.Scene D (Stored.setting interpret D m contracts)}
    {laws : Rattle.Checker.HolderLaws Z} {s around goal xs i P}
    : FrameMatches Z s around f
      → i < f.parameters.length
      → Rattle.Sep.Statements.local_type Z.typing.frame i = some (.scalar .non_null)
      → Rust.References.ReferenceTo Z s i P
      → Rust.References.Using Z P [i] f.body xs
      → SourcePath src f (fun j => (xs j).filter actual)
      → Analyzed src f
      → Safe laws s around goal
          (.about .to_go_on (.before_body f.body .in_function)) := by
  intro entry param ty ref body path ok
  apply References.initialized_safety entry param ty ref body
  rw [entry.locals]
  intro j hj
  rw [← same_first]
  exact function_initialization _ _ _ path (analyzed_iff.mp ok) j hj

end Rust.Compatibility
