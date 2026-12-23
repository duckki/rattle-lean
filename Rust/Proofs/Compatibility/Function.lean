-- Local: Compose Rust borrow facts with local Rattle resource proofs at dispatch.
module

public import Rust.Proofs.Compatibility.Resources
public import Rust.Proofs.Coverage.OpenCrate
public import Rust.Proofs.Compatibility.Storage.Scope

@[expose] public section

namespace Rust.Compatibility
open Rattle Rattle.Language Rattle.Assertions Rattle.Triples Rattle.Triples.State
open Rattle.Sep.Statements Rattle.Denotation Rattle.Trees Rust.Transfers Rust.Proofs
open Rust.Borrow.Places Rust.Borrow.Flow Rust.Coverage Rust.Translation

variable {C : Type} {D : Declarations} {L : Logic (space C)} {F : Frame D}
  {claim : Claim} {src : Source} {f : Language.Function} {g : Graph Step}
  {count pc : Nat} {arms : Arms} {post : Flow → Pred C} {own : OwnershipAt C}

/-- At a reachable, selected arm the borrow proof supplies block validity.
    Ruling out an immediate machine fault requires the arm's resource proof
    and a possible ownership state for this visit. -/
theorem BlockResources.no_immediate_fault {mode : Progress claim} {i : Nat} {p : Point}
    {l : Locals} (blocks : BlockResources L F mode src f g count pc arms own post)
    (checked : Checks src f g) (bound : src.arm i < count)
    (here : Arrives g (Borrow.Flow.entry src f) i p)
    (selected : Selected pc l (src.arm i)) (possible : Possible L (own i p l))
    : root (run_body (context_for F) F.locals (blockAt (src.arm i) arms) l) ≠ .fault := by
  obtain ⟨xs,next,row,valid⟩ := checked.valid_at here
  exact (blocks i p bound here xs next row valid l selected).no_immediate_fault possible

-- The loop invariant remembers the actual path's borrow state. A join
-- need not identify two incompatible incoming loan environments.
private def atHead (arm : Nat → Nat) (g : Graph Step) (start : Point) (count pc : Nat)
    (own : OwnershipAt C) (l : Locals) :=
  someA
    fun i =>
      someA
        fun p =>
          given (arm i < count ∧ Arrives g start i p ∧ Selected pc l (arm i)) (own i p l)

theorem again_mono {P Q : Pred C} {l y : Locals} (mode : Progress claim) (h : Entails P Q)
    : Entails (mode.again L l y P) (mode.again L l y Q) := by
  cases mode with
  | partialClaim => exact under_free _ h
  | decreasing => exact fun v r h' => ⟨h'.1,h v r h'.2⟩

private theorem one_iteration {mode : Progress claim}
    (checked : Checks src f g)
    (blocks : BlockResources L F mode src f g count pc arms own post) (l : Locals)
    : let J := atHead src.arm g (Borrow.Flow.entry src f) count pc own
      Triple L claim (J l) (run_body (context_for F) F.locals (dispatch pc arms) l)
        (fun r =>
          Sum.elim (fun y => mode.again L l y (J y)) post (after_iteration r)) := by
  intro J
  apply unpack
  intro i
  apply unpack
  intro p
  apply with_fact
  rintro ⟨hi,here,selected⟩
  obtain ⟨xs,next,row,valid⟩ := checked.valid_at here
  obtain ⟨v,read,bits⟩ := selected
  apply dispatch_step read bits
  apply consequence (entails_refl _)
    (blocks i p hi here xs next row valid l ⟨v,read,bits⟩)
  intro r
  cases after_iteration r with
  | inr => exact entails_refl _
  | inl y =>
      apply again_mono
      rintro _ _ ⟨j,q,⟨dest,pcRead⟩,resources⟩
      have path := dest.arrives (start := Borrow.Flow.entry src f)
        (fun _ hj => .edge here row hj)
      exact ⟨j,q,⟨path.1,path.2,pcRead⟩,resources⟩

private theorem cycle {mode : Progress claim} {l : Locals}
    (checked : Checks src f g)
    (blocks : BlockResources L F mode src f g count pc arms own post)
    : Triple L claim (atHead src.arm g (Borrow.Flow.entry src f) count pc own l)
        (run_statement (context_for F) F.locals (.loop (dispatch pc arms)) l) post := by
  cases mode with
  | partialClaim h => exact loop_partial h (one_iteration checked blocks)
  | decreasing _ wf => exact loop_wf wf (one_iteration checked blocks)

theorem setup_safe {claims : RunClaims} {b : Body} {l : Locals} {P : Pred C}
    (machine : L.machine_state = machine_state C claims) (target : L.target = D.target)
    (checked : Checks src f g)
    (proof : Setup L F claim src f g count b l P post)
    : Triple L claim P (run_body (context_for F) F.locals b l) post := by
  induction proof with
  | stack dest concreteTy layout _ ih =>
      apply trailing_skip rfl
      apply Storage.with_storage machine target dest concreteTy layout
      exact ih
  | store step _ ih =>
      rw [run_body]
      apply bind_when step
      rintro _ rfl
      exact ih
  | start mode own first slot enter blocks =>
      rw [run_body]
      change Triple _ _ _ (run_statement _ _ _ _ >>= _) _
      rw [bind_return (run_toBlock slot (n := 0) (by decide)),and_then]
      apply trailing_skip rfl
      apply consequence _ (cycle checked blocks) (fun _ => entails_refl _)
      rintro view bank h
      exact ⟨
        0,
        Borrow.Flow.entry src f,
        ⟨
          by rw [first.2]; exact first.1,
          .entry,
          .int .u32 (.pos 0),
          by simp [Denotation.update,eqb],
          by rw [first.2]; rfl
        ⟩,
        enter view bank h
      ⟩

open Rattle.Checker Rattle.Ownership
variable {interpret : C → Pred C} {claims : RunClaims} {contracts : Contracts C}
  {Z : Scene D (Stored.setting interpret D claims contracts)} {laws : HolderLaws Z}
  {s : Checker.State} {around : Around} {goal : Ends → Models → Prop}

/-- The borrow and resource proofs must use the same placement of loan ends. -/
theorem dispatch_compatibility (src : Source) (f : Language.Function) (count : Nat)
    (g : Graph Step) (checked : Checks src f g)
    (resources : ResourcesFor laws s around goal src f count g)
    : Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function)) := by
  apply safe_iff.mpr
  intro W holds always ended started l knows _
  have body := setup_safe (claims := claims) rfl rfl checked
    (resources W holds always ended started l knows)
  apply bind_triple body
  exact fun _ => Triple.ret (entails_refl _)

/-- Open coverage supplies a checked graph for the lowered function at
    each index. The remaining ownership obligations use that graph. -/
theorem open_dispatch_compatibility
    : ∀ (crate : MIR.Crate) (env : Nat → Structural.Interface)
        (facts : Nat → BorrowEvidence),
        OpenCrateCoverage crate env facts
        → ∀ i src,
            crate[i]? = some src
            → ∃ f g,
                embeddedFunction crate env i = some f
                ∧ Checks ((facts i).openSource crate env i) f g
                ∧ (ResourcesFor laws s around goal ((facts i).openSource crate env i) f
                      src.body.basicBlocks.size g
                    → Safe laws s around goal
                        (.about .to_go_on (.before_body f.body .in_function))) := by
  intro crate env facts covered i src found
  obtain ⟨f,eq,g,checked⟩ := covered i (Array.getElem?_eq_some_iff.mp found).choose
  exact ⟨f,g,eq,checked,dispatch_compatibility _ _ _ _ checked⟩

/-- Lift the dispatch proof to each typed item and its lowered function.
    The remaining resources are indexed by that item's checked graph. -/
theorem module_compatibility (c : MIR.Crate) (env : Nat → Structural.Interface)
    (facts : Nat → BorrowEvidence)
    (runtime : ∀ src ∈ c, Structural.runtime src.body = true)
    (covered : OpenCrateCoverage c env facts)
    : ∃ m : TypedBody.Module,
        Structural.embedCrate (c.map MIR.Function.body) env = some m
        ∧ ∀ i src,
            c[i]? = some src
            → ∃ item f g,
                m.items[i]? = some item
                ∧ m.lower[i]? = some (some f)
                ∧ Typed.lower_function (TypedBody.languageItems m.first) item.body
                  = some f
                ∧ Checks ((facts i).openSource c env i) f g
                ∧ (ResourcesFor laws s around goal ((facts i).openSource c env i) f
                      src.body.basicBlocks.size g
                    → Safe laws s around goal
                        (.about .to_go_on (.before_body f.body .in_function))) := by
  obtain ⟨m,ok,point,_⟩ := open_characterization c env facts runtime
  refine ⟨m,ok,?_⟩
  intro i src found
  obtain ⟨f,g,eq,checked,safe⟩ :=
    open_dispatch_compatibility (laws := laws) (s := s) (around := around) (goal := goal)
      c env facts covered i src found
  have actual : m.lower[i]?.join = some f := (point i).trans eq
  cases atIndex : m.items[i]? with
  | none => simp [TypedBody.Module.lower,TypedBody.Module.functions,atIndex] at actual
  | some item =>
      have mapped : m.lower[i]? =
          some (Typed.lower_function (TypedBody.languageItems m.first) item.body) := by
        simp [TypedBody.Module.lower,TypedBody.Module.functions,atIndex]
      rw [mapped] at actual
      change Typed.lower_function _ item.body = some f at actual
      exact ⟨item,f,g,rfl,mapped.trans (congrArg some actual),actual,checked,safe⟩

end Rust.Compatibility
