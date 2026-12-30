-- Local: Reflect place permissions and signature evidence for a projected transfer.
module

public import Rust.Proofs.Coverage.Owned
public import Rust.Proofs.Coverage.Automation

@[expose] public section
namespace Rust.Coverage
open Rattle.Language (local_types)
open Rust.Translation

open Rust.Borrow.Flow in
theorem checkedTransfer (p : Projection) (f : Rattle.Language.Function) (mode : Modes)
    (copies : List Rust.Borrow.Flow.Slot) (escapes : List Nat)
    (perm : p.metadata.permissions = permissions mode)
    (out : p.metadata.outlivesResult = fun i => i ∈ escapes)
    (test : Owned.test p.metadata p.rows f.parameters.length (local_types f).length copies)
    (allowed : copies.all fun i => (mode i.1 i.2).1)
    (links : (p.metadata.routes 0).any fun rs =>
      rs.all fun pair => pair.2.links.all fun l => escapes.contains l.1.1) :
    BorrowSafe (p.bind (some f)) f := by
  apply (diagnostic_characterization p f).mp
  apply transfer_sound _ _ _ copies escapes test
  · rw [perm]
    exact List.all_eq_true.mp allowed
  · rw [out]
    exact fun _ h => h
  · intro r eq
    simpa [eq,List.all_eq_true] using links

end Rust.Coverage

macro "rust_transfer" p:term:arg f:term:arg mode:term:arg copies:term:arg escapes:term:arg : tactic =>
  `(tactic| exact Rust.Coverage.checkedTransfer $p $f $mode $copies $escapes rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel))
