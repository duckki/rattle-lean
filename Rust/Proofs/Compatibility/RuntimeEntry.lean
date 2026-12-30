-- Local: discharge Rattle resources for all open runtime MIR lowerings from instruction rules.
module

public import Rust.Proofs.Compatibility.Typing
public import Rust.Proofs.Compatibility.Storage.Frame
public import Rust.Proofs.Compatibility.Instructions.Soundness
public import Rust.Proofs.Coverage.Import

@[expose] public section
namespace Rust.Compatibility
open Rattle Rattle.Language Rattle.Assertions Rattle.Triples Rattle.Triples.State
open Rattle.Denotation Rattle.Sep.Statements Rattle.Checker Rattle.Ownership
open Rust.Embedding Rust.Instructions Rust.Borrow.Flow Rust.Borrow.Places Rust.Coverage
open Rust.Translation Rust.Translation.Import

variable {C : Type} {D : Declarations} {L : Logic (space C)} {F : Frame D} {claim : Claim}
  {src : Source} {f : Language.Function} {count : Nat} {g : Graph Step} {plan : Dispatch}

theorem setup_of_prologue {l : Locals} {P : Pred C} {Q : Flow → Pred C}
    (ok : prologue L F claim src f g count plan l P Q)
    : Setup L F claim src f g count plan.body l P Q := by
  induction plan generalizing l P Q with
  | stack x ty inner ih =>
      obtain ⟨slot,ty,ok,layout,rest⟩ := ok
      refine .stack slot ok layout fun p hp => ih (rest p ?_)
      exact Storage.address_type hp.1 (Nat.lt_of_le_of_lt (Nat.le_add_right ..) hp.2)
  | store place a tail ih =>
      obtain ⟨_,step,rest⟩ := ok
      exact .store step.sound (ih rest)
  | start pc cases =>
      obtain ⟨first,slot,mode,own,enter,blocks⟩ := ok
      apply Setup.start mode own first slot enter
      intro i p bound arrives xs next found valid l selected
      exact body_sound L claim _ _ _ _ (blocks i p bound arrives xs next found valid l selected)

variable {interpret : C → Pred C} {claims : RunClaims} {contracts : Contracts C}
  {Z : Scene D (Stored.setting interpret D claims contracts)} {laws : HolderLaws Z}
  {s : Checker.State} {around : Around} {goal : Ends → Models → Prop}

theorem resources_of_conditions (shape : f.body = plan.body)
    (ok : Conditions laws s around goal src f g count plan)
    : ResourcesFor laws s around goal src f count g := by
  intro W holds always ended started l knows
  dsimp only
  rw [shape]
  exact setup_of_prologue (ok W holds always ended started l knows)

/-- The structural rules also apply to linked functions with a different
    prologue. In that case the proof handles the whole body directly. -/
theorem entry_of_instructions {b : Body}
    (ok
      : AtEntry laws s around goal
          fun claim =>
            body (Stored.setting interpret D claims contracts).logic claim
              (context_for Z.typing.frame) Z.typing.frame.locals b)
    : Safe laws s around goal (.about .to_go_on (.before_body b .in_function)) := by
  apply safe_iff.mpr
  intro W holds always ended started l knows _
  apply Bind.bind_triple (body_sound _ _ _ _ _ _ (ok W holds always ended started l knows))
  exact fun _ => Triple.ret (entails_refl _)

theorem runtime_entry_soundness
    : Correctness.RuntimeEntrySoundness laws s around goal := by
  intro c env runtime
  obtain ⟨m,_,embedded,first,_,_,_,items⟩ := Structural.crate_embedding c env runtime
  refine ⟨m,embedded,?_⟩
  intro i b found
  obtain ⟨item,atIndex,_,typed,_⟩ := items i b found
  have good := runtime b (Array.mem_iff_getElem?.mpr ⟨i,found⟩)
  let frame := Structural.frame {env i with first := c.size} b
  have itemEq : frame.function b.basicBlocks.toList = item.body := by
    simpa only [Structural.embed,good,↓reduceIte,Option.some.injEq] using typed
  obtain ⟨f,arms,lower,shape,arity,locals⟩ := frame.lowers_frame b.basicBlocks.toList
  have actual : Typed.lower_function (TypedBody.languageItems m.first) item.body = some f := by
    rw [first,← itemEq]
    exact lower
  refine ⟨item,f,arms,atIndex,?_,actual,shape,?_,?_⟩
  · simp [TypedBody.Module.lower,TypedBody.Module.functions,atIndex,actual]
  · intro src inputs typed borrow valid calls progress
    have same : Z.typing.frame.locals = local_types f := by
      clear typed calls
      induction valid with
      | qualified _ _ ih => exact ih
      | values h => exact h.locals
      | registers h => exact h.frame.locals
      | structured h | family h => exact h.frame.locals
      | indirect h => exact h.frame.locals
      | cell h => exact h.frame.locals
      | exchange h => exact h.frame.locals
    exact type_soundness _ _ _ (typed.wellTyped good (same.trans locals) arity shape)
      valid calls borrow progress
  · intro src g checked ok
    exact dispatch_compatibility _ _ _ _ checked (resources_of_conditions shape ok)

/-- Given an open borrow view and source diagnostics, recover a checked graph
    for each lowered function. Entry safety follows either from frame typing
    with boundary and progress premises or from conditions on that graph. -/
theorem imported_type_soundness {d : OpenDocument} {c : MIR.Crate}
    {args : OpenItem → BorrowArgs} {facts : Nat → BorrowEvidence}
    (view : d.borrowView args = .ok ⟨c⟩) (checked : SourceChecked c facts)
    (env : Nat → Structural.Interface)
    : ∃ m : TypedBody.Module,
        Structural.embedCrate d.mir env = some m
        ∧ ∀ (i : Nat) (b : MIR.Function),
            c[i]? = some b
            → let frame := Structural.frame {env i with first := d.mir.size} b.body
              let blocks := b.body.basicBlocks.toList
              ∃ (f : Language.Function) (arms : Language.Arms) (g : Graph Step),
                m.lower[i]? = some (some f)
                ∧ f.body = (frame.plan blocks arms).body
                ∧ let src := (facts i).source c i (some f)
                  Checks src f g
                  ∧ (∀ inputs,
                      FrameTyping Z.typing.frame frame blocks arms src f inputs
                      → ValidInputs laws s around goal f inputs
                      → SoundCalls Z inputs
                      → DispatchProgress Z src f
                      → Safe laws s around goal
                          (.about .to_go_on (.before_body f.body .in_function)))
                  ∧ (Conditions laws s around goal src f g b.body.basicBlocks.size
                        (frame.plan blocks arms)
                      → Safe laws s around goal
                          (.about .to_go_on (.before_body f.body .in_function))) := by
  have runtime : ∀ b ∈ d.mir, Structural.runtime b = true := by
    rw [← borrow_view_bodies view]
    intro b mem
    obtain ⟨src,h,rfl⟩ := Array.mem_map.mp mem
    obtain ⟨i,atIndex⟩ := Array.mem_iff_getElem?.mp h
    exact (checked i src atIndex).1
  obtain ⟨m,h,all⟩ := runtime_entry_soundness (laws := laws) (s := s) (around := around)
    (goal := goal) d.mir env runtime
  obtain ⟨n,hn,borrow⟩ := imported_borrow_safe view checked env
  have eq := Option.some.inj (hn.symm.trans h)
  subst n
  refine ⟨m,h,?_⟩
  intro i b atIndex
  have found : d.mir[i]? = some b.body := by
    rw [← borrow_view_bodies view,Array.getElem?_map,atIndex]
    rfl
  obtain ⟨_,f,arms,_,got,_,shape,typed,safe⟩ := all i b.body found
  obtain ⟨u,hu,g,ok⟩ := borrow i (Array.getElem?_eq_some_iff.mp found).choose
  have same := Option.some.inj (Option.some.inj (hu.symm.trans got))
  subst u
  exact ⟨f,arms,g,got,shape,ok,fun inputs h => typed _ inputs h ⟨g,ok⟩,safe _ g ok⟩

/-- Specialize the typed route to a function with the given frame and dispatch.
    The proof recovers the checked graph and derives the loop invariant. -/
theorem imported_entry {d : OpenDocument} {c : MIR.Crate}
    {args : OpenItem → BorrowArgs} {facts : Nat → BorrowEvidence}
    {env : Nat → Structural.Interface} {i : Nat} {b : MIR.Function}
    {module' : TypedBody.Module} {arms : Arms} {inputs : Inputs}
    (view : d.borrowView args = .ok ⟨c⟩) (checked : SourceChecked c facts)
    (embedded : Structural.embedCrate d.mir env = some module')
    (item : c[i]? = some b) (lowered : module'.lower[i]? = some (some f))
    (shape
      : f.body
        = ((Structural.frame {env i with first := d.mir.size} b.body).plan
            b.body.basicBlocks.toList arms).body)
    (typed
      : FrameTyping Z.typing.frame
          (Structural.frame {env i with first := d.mir.size} b.body)
          b.body.basicBlocks.toList arms ((facts i).source c i (some f)) f inputs)
    (valid : ValidInputs laws s around goal f inputs) (calls : SoundCalls Z inputs)
    (progress : DispatchProgress Z ((facts i).source c i (some f)) f)
    : Rust.BorrowSafe ((facts i).source c i (some f)) f
      ∧ Safe laws s around goal
          (.about .to_go_on (.before_body f.body .in_function)) := by
  obtain ⟨m,hm,all⟩ := imported_type_soundness (laws := laws) (s := s) (around := around)
    (goal := goal) view checked env
  cases Option.some.inj (embedded.symm.trans hm)
  obtain ⟨fn,table,g,get,body,ok,run,_⟩ := all i b item
  cases Option.some.inj (Option.some.inj (lowered.symm.trans get))
  cases Storage.plan_inj (shape.symm.trans body)
  exact ⟨⟨g,ok⟩,run inputs typed valid calls progress⟩

end Rust.Compatibility
