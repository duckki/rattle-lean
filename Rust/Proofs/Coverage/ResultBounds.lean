-- Local: Infer sufficient result lifetime premises for whole-input transfers.
module

public import Rust.Proofs.Coverage.Scan

@[expose] public section
namespace Scan.ResultBounds
open Rust Rust.Coverage Rust.Translation Rust.Translation.Import Rust.Borrow.Flow
open Rattle.Language (local_types)

def project (root : LinkedRoot) (mode : Modes) (out : OutlivesResult) :=
  ({permissions := permissions mode, outlives := out, info := root.info} : BorrowEvidence).project root.projected 0

def required (p : Projection) :=
  ((p.metadata.routes 0).getD []).flatMap fun pair => pair.2.links.map fun l => l.1.1

def copies (p : Projection) (mode : Modes) :=
  ((p.metadata.routes 0).getD []).flatMap fun pair =>
    (pair.2.inputs.map fun a => a.slot).filter fun d => (mode d.1 d.2).1

def check (root : LinkedRoot) (mode : Modes) (f : Rattle.Language.Function) :=
  let p := project root mode (fun _ => False)
  Owned.test p.metadata p.rows f.parameters.length (local_types f).length (copies p mode)
    && (copies p mode).all fun i => (mode i.1 i.2).1

theorem conditional (root : LinkedRoot) (mode : Modes) (f : Rattle.Language.Function)
    (testable : check root mode f)
    (out : OutlivesResult) (bounds : ∀ i ∈ required (project root mode (fun _ => False)), out i) :
    BorrowSafe ((project root mode out).bind (some f)) f := by
  obtain ⟨test,allowed⟩ := Bool.and_eq_true_iff.mp testable
  apply (diagnostic_characterization _ f).mp
  refine transfer_sound _ _ _ _ _ test (List.all_eq_true.mp allowed) bounds ?_
  intro r h l mem
  unfold required
  change (project root mode (fun _ => False)).metadata.routes 0 = some [(0,r)] at h
  rw [h]
  exact List.mem_flatMap.mpr ⟨(0,r),by simp,List.mem_map.mpr ⟨l,mem,rfl⟩⟩

end Scan.ResultBounds

namespace Scan
open Rust Rust.Coverage Rust.Translation Rust.Translation.Import

/-- A transfer with no escaping input origins needs no lifetime assumption.
    Run this test independently of the typing search. -/
def checkBorrow (root : LinkedRoot) (mode : Modes) (f : Rattle.Language.Function) (n : Nat) :=
  borrow ((ResultBounds.project root mode (fun _ => False)).bind (some f)) f mode n ||
    ((ResultBounds.required (ResultBounds.project root mode (fun _ => False))).isEmpty &&
      ResultBounds.check root mode f)

theorem checkBorrow_sound {root mode f n} (ok : checkBorrow root mode f n) :
    BorrowSafe ((ResultBounds.project root mode (fun _ => False)).bind (some f)) f := by
  simp only [checkBorrow,Bool.or_eq_true,Bool.and_eq_true,List.isEmpty_iff] at ok
  rcases ok with basic | ⟨empty,owned⟩
  · exact borrow_sound (p := mode) rfl basic
  apply ResultBounds.conditional root mode f owned
  simp [empty]

end Scan
