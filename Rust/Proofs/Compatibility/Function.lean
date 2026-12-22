-- Local: Compose Rust borrow facts with local Rattle resource proofs at dispatch.
module

public import Rust.Correctness.Compatibility
public import Rust.Proofs.Coverage.OpenCrate
public import Rust.Proofs.Compatibility.Storage.Scope

@[expose] public section

namespace Rust.Compatibility
open Rattle Rattle.Language Rattle.Assertions Rattle.Triples Rattle.Triples.State
open Rattle.Sep.Statements Rattle.Denotation Rattle.Trees Rust.Transfers Rust.Proofs
open Rust.Borrow.Places Rust.Borrow.Flow Rust.Correctness Rust.Coverage Rust.Translation

variable {C : Type} {D : Declarations} {L : Logic (space C)} {F : Frame D}
  {claim : Claim} {src : Source} {f : Language.Function} {g : Graph Step}
  {count pc : Nat} {arms : Arms} {post : Flow → Pred C} {own : OwnershipAt C}

-- The loop invariant remembers the actual path's borrow state. A join
-- need not identify two incompatible incoming loan environments.
private def atHead (arm : Nat → Nat) (g : Graph Step) (start : Point) (count pc : Nat)
    (own : OwnershipAt C) (l : Locals) :=
  someA
    fun i =>
      someA
        fun p =>
          given (arm i < count ∧ Arrives g start i p ∧ Selected pc l (arm i)) (own i p l)

private theorem unpack {A : Type} {t : Code Flow} {P : A → Pred C}
    (cases : ∀ a, Triple L claim (P a) t post)
    : Triple L claim (someA P) t post := by
  constructor
  apply Leads.by_cases A (fun a => at_tree t (P a))
  · rintro _ _ _ ⟨eq,a,h⟩
    exact ⟨a,eq,h⟩
  exact fun a => (cases a).leads

private theorem again_mono {P Q : Pred C} {l y : Locals}
    (mode : Progress claim) (h : Entails P Q)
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
  obtain ⟨live,first,closed⟩ := checked.1.1.complete
  have visited : live i := by
    clear hi selected
    induction here with
    | entry => exact first
    | edge _ row mem ih =>
        obtain ⟨_,_,got,edges⟩ := closed _ ih
        cases Option.some.inj (got.symm.trans row)
        exact edges _ mem
  obtain ⟨xs,next,row,_⟩ := closed i visited
  have valid := ((reachable_blocks _ _ _).mp checked).2 i p here xs next row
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

private theorem setup_safe {claims : RunClaims} {b : Body} {l : Locals} {P : Pred C}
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
  | start mode own first run bits enter blocks =>
      rw [run_body]
      change Triple _ _ _ (run_statement _ _ _ _ >>= _) _
      rw [bind_return run,and_then]
      apply trailing_skip rfl
      apply consequence _ (cycle checked blocks) (fun _ => entails_refl _)
      rintro view bank h
      exact ⟨
        0,
        Borrow.Flow.entry src f,
        ⟨
          by rw [first.2]; exact first.1,
          .entry,
          _,
          by simp [Denotation.update,eqb],
          bits.trans (congrArg some first.2.symm)
        ⟩,
        enter view bank h
      ⟩

open Rattle.Checker Rattle.Ownership
variable {interpret : C → Pred C} {claims : RunClaims} {contracts : Contracts C}
  {Z : Scene D (Stored.setting interpret D claims contracts)} {laws : HolderLaws Z}
  {s : Checker.State} {around : Around} {goal : Ends → Models → Prop}

theorem safety_compatibility : SafetyCompatibility laws s around goal := by
  rintro src f count resources ⟨g,checked⟩
  apply safe_iff.mpr
  intro W holds always ended started l knows _
  have body := setup_safe (claims := claims) rfl rfl checked
    (resources g checked.1.1 W holds always ended started l knows)
  apply bind_triple body
  exact fun _ => Triple.ret (entails_refl _)

theorem open_safety_compatibility
    : ∀ (crate : MIR.Crate) (env : Nat → Structural.Interface)
        (facts : Nat → BorrowEvidence),
        OpenCrateCoverage crate env facts
        → ∀ i src,
            crate[i]? = some src
            → ∀ f,
                embeddedFunction crate env i = some f
                → ResourcesFor laws s around goal ((facts i).openSource crate env i) f
                    src.body.basicBlocks.size
                → Safe laws s around goal
                    (.about .to_go_on (.before_body f.body .in_function)) := by
  intro crate env facts covered i src found f lowered resources
  obtain ⟨other,eq,checked⟩ := covered i (Array.getElem?_eq_some_iff.mp found).choose
  cases Option.some.inj (eq.symm.trans lowered)
  exact safety_compatibility _ _ _ resources checked

theorem module_compatibility : ModuleCompatibility laws s around goal := by
  intro c env facts runtime covered
  obtain ⟨m,ok,point,_⟩ := open_characterization c env facts runtime
  refine ⟨m,ok,?_⟩
  intro i src found
  obtain ⟨f,eq,safe⟩ := covered _ (Array.getElem?_eq_some_iff.mp found).choose
  have actual : m.lower[i]?.join = some f := (point i).trans eq
  cases atIndex : m.items[i]? with
  | none => simp [TypedBody.Module.lower,TypedBody.Module.functions,atIndex] at actual
  | some item =>
      have mapped : m.lower[i]? =
          some (Typed.lower_function (TypedBody.languageItems m.first) item.body) := by
        simp [TypedBody.Module.lower,TypedBody.Module.functions,atIndex]
      rw [mapped] at actual
      change Typed.lower_function _ item.body = some f at actual
      exact ⟨item,f,rfl,mapped.trans (congrArg some actual),actual,safe,
        fun resources => safety_compatibility _ _ _ resources safe⟩

end Rust.Compatibility
