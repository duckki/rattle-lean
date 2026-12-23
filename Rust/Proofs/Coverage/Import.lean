-- Local: Bind source borrow diagnostics to the open document's actual lowered functions.
module

public import Rust.Translation.Projection.Import
public import Rust.Proofs.Embedding.Import
public import Rust.Proofs.Coverage.Diagnostics

@[expose] public section
namespace Rust.Coverage
open Rust.Translation Rust.Translation.Import

variable {args : OpenItem → BorrowArgs}

private theorem borrow_bodies {items : List OpenItem} {fs : List MIR.Function}
    (h : items.mapM (fun f => f.borrowFunction (args f)) = .ok fs)
    : fs.map MIR.Function.body = items.map OpenItem.body := by
  induction items generalizing fs with
  | nil =>
      change Except.ok [] = Except.ok fs at h
      cases h
      rfl
  | cons item items ih =>
      rw [List.mapM_cons] at h
      cases ht : item.borrowTypes (args item) <;> cases hs : items.mapM (fun f => f.borrowFunction (args f)) <;>
        rw [hs] at h <;>
        simp [OpenItem.borrowFunction,ht,Except.mapError,Bind.bind,Except.bind,
          Pure.pure,Except.pure] at h
      subst fs
      exact congrArg (List.cons item.body) (ih hs)

/-- The projection uses the original MIR bodies, including unused items and drop bodies. -/
theorem borrow_view_bodies {d : OpenDocument} {c : MIR.Crate}
    (view : d.borrowView args = .ok ⟨c⟩)
    : c.map MIR.Function.body = d.mir := by
  unfold OpenDocument.borrowView at view
  cases h : d.bodies.toList.mapM (fun f => f.borrowFunction (args f)) <;>
    simp [h,Bind.bind,Except.bind,Pure.pure,Except.pure] at view
  subst c
  apply Array.toList_inj.mp
  simpa [OpenDocument.mir] using borrow_bodies h

/-- No interface-specific checks are needed to transfer diagnostics to the lowering.
    The projection supplies metadata only. The embedded module comes from d.mir. -/
theorem imported_borrow_safe {d : OpenDocument} {c : MIR.Crate}
    {facts : Nat → BorrowEvidence} (view : d.borrowView args = .ok ⟨c⟩)
    (checked : SourceChecked c facts) (env : Nat → Structural.Interface)
    : ∃ m : TypedBody.Module,
        Structural.embedCrate d.mir env = some m
        ∧ ∀ i,
            i < d.mir.size
            → ∃ f,
                m.lower[i]? = some (some f)
                ∧ Rust.BorrowSafe ((facts i).source c i (some f)) f := by
  have good : ∀ src ∈ c, Structural.runtime src.body = true := by
    intro src mem
    obtain ⟨i,atIndex⟩ := Array.mem_iff_getElem?.mp mem
    exact (checked i src atIndex).1
  obtain ⟨m,ok,point,_⟩ := open_characterization c env facts good
  rw [← borrow_view_bodies view,Array.size_map]
  refine ⟨m,ok,?_⟩
  intro i hi
  obtain ⟨f,got,safe⟩ := open_coverage_of_source_checked c facts checked env i hi
  rw [BorrowEvidence.openSource,got] at safe
  have atIndex := (point i).trans got
  exact ⟨f,by cases he : m.lower[i]? <;> simp [he] at atIndex ⊢; exact atIndex,safe⟩

/-- Parsing discharges the runtime premise. Borrow diagnostics still need
    permissions, region bounds and any required call summaries. -/
theorem source_checked_of_parseOpen {text : String} {d : OpenDocument} {c : MIR.Crate}
    {facts : Nat → BorrowEvidence} (parsed : parseOpen text = .ok d)
    (view : d.borrowView args = .ok ⟨c⟩)
    (checks
      : ∀ i src,
          c[i]? = some src
          → ProjectionChecked ((facts i).project c i) src.body.argumentCount
              src.body.locals.size)
    : SourceChecked c facts := by
  intro i src atIndex
  refine ⟨Structural.runtime_of_parseOpen parsed src.body ?_, checks i src atIndex⟩
  rw [← borrow_view_bodies view]
  exact Array.mem_map.mpr ⟨src,Array.mem_iff_getElem?.mpr ⟨i,atIndex⟩,rfl⟩

end Rust.Coverage
