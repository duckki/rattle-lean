-- Local: Connect the Rust 1.100.1 open decoder to the runtime embedding theorem.
module

public import Rust.Proofs.Embedding.Structural
public import Rust.Translation.Import.Open

@[expose] public section
namespace Rust.Structural
open Rust.Translation.Import Rust.Embedding Rattle

theorem runtime_of_parseOpen {text : String} {d : OpenDocument}
    (h : parseOpen text = .ok d)
    : ∀ b ∈ d.mir, runtime b = true := by
  unfold parseOpen at h
  cases hd : decode (α := OpenDocument) text with
  | error e => simp [hd,Bind.bind,Except.bind] at h
  | ok doc =>
      cases hc : doc.check with
      | error e => simp [hd,hc,Bind.bind,Except.bind] at h
      | ok u =>
          cases u
          cases ha : doc.mir.all runtime <;>
            simp [hd,hc,ha,Bind.bind,Except.bind,Pure.pure,Except.pure,throw] at h
          subst d
          exact Array.all_eq_true_iff_forall_mem.mp ha

/-- Every successfully decoded open document embeds under every interface.
    Each typed item has the input control graph, and lowering succeeds
    with one function per input body. -/
theorem imported_embedding {text : String} {d : OpenDocument}
    (h : parseOpen text = .ok d) (env : Nat → Interface)
    : ∃ (m : TypedBody.Module) (fs : List Language.Function),
        embedCrate d.mir env = some m
        ∧ m.lower = fs.map some
        ∧ fs.length = d.mir.size
        ∧ ∀ (i : Nat) (b : Miri.MIR.Body),
            d.mir[i]? = some b
            → ∃ item : TypedBody.Item,
                m.items[i]? = some item ∧ graph item.body = some (sourceGraph b) := by
  obtain ⟨m,fs,ok,_,_,len,lower,items⟩ := crate_embedding d.mir env (runtime_of_parseOpen h)
  refine ⟨m,fs,ok,lower,len,?_⟩
  intro i b got
  obtain ⟨item,atIndex,_,_,_,_,_,_,_,cfg⟩ := items i b got
  exact ⟨item,atIndex,cfg⟩

end Rust.Structural
