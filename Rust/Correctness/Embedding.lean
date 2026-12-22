-- Local: Crate embedding and distinctions erased by Rattle lowering.
module

public import Rust.Translation.Structural
public import Rust.Translation.Readback

@[expose] public section
namespace Rust.Embedding
open Miri.MIR Rattle Structural

/-- Each arm contains one expansion per statement in source order,
    including empty expansions. -/
def PreservesBlocks (e : Interface) (b : Body) (f : Typed.Function) : Prop :=
  ∃ xs,
    readRows f = some (b.argumentCount,xs)
    ∧ xs.length = b.basicBlocks.size
    ∧ ∀ (i : Nat) (bb : BasicBlock),
        b.basicBlocks[i]? = some bb
        → let s := frame e b
          let t := terminator e ⟨i,bb.statements.size⟩ bb.terminator.kind
          let suffix := s.prepend t.code (s.finish t.last)
          xs[i]? = some (i,(statements e i bb).foldr s.prepend suffix)

/-- Each source local has a stack slot of its translated type. -/
def LocalHomes (e : Interface) (b : Body) (f : Typed.Function) : Prop :=
  ∀ i t,
    b.locals[i]? = some t
    → let s := frame e b
      f.variables[s.home i]? = some (Frame.decl (e.ty t) .on_stack)

/-- Return, unwind and tail call sites report the expected outcomes. -/
def PreservesReports (b : Body) (f : Typed.Function) : Prop :=
  ∀ (i : Nat) (bb : BasicBlock),
    b.basicBlocks[i]? = some bb
    → let found := (readRows f).bind fun r => r.2[i]?.bind fun row => readReport row.2
      match bb.terminator.kind with
      | .Return => found = some .success
      | .UnwindResume => found = some .unwind
      | .TailCall .. => found = some .forwardCall
      | _ => True

/-- Recover the callee and ordered argument registers or the switch keys. -/
def PreservesSites (e : Interface) (b : Body) (f : Typed.Function) : Prop :=
  ∀ (i : Nat) (bb : BasicBlock),
    b.basicBlocks[i]? = some bb
    → ∃ body,
        (readRows f).bind (fun r => r.2[i]?) = some (i,body)
        ∧ let s := frame e b
          let l : Location := ⟨i,bb.statements.size⟩
          match bb.terminator.kind with
          | .Call fn xs .. | .TailCall fn xs _ =>
              let target :=
                match resolve e l fn with
                | some sym => sym.callee e.first
                | none => Typed.Callee.indirect (s.tmp (input l xs.size))
              lastCall body
              = some
                  (
                    s.tmp (status l),
                    target,
                    (List.range xs.size).map fun k => s.move (input l k)
                  )
          | .SwitchInt _ ts => switchKeys body = ts.cases.toList.map fun (.Case k _) => k
          | _ => True

/-- Every argument has its own declared register. -/
def CallSlots (e : Interface) (b : Body) (f : Typed.Function) : Prop :=
  ∀ (i : Nat) (bb : BasicBlock),
    b.basicBlocks[i]? = some bb
    → let s := frame e b
      let l : Location := ⟨i,bb.statements.size⟩
      match bb.terminator.kind with
      | .Call _ xs .. | .TailCall _ xs _ =>
          ∀ k,
            k < xs.size
            → f.variables[s.tmp (input l k)]?
                = some (Frame.decl (e.tempType (input l k)) .in_local)
              ∧ ∀ j, j < xs.size → s.tmp (input l k) = s.tmp (input l j) → k = j
      | _ => True

end Rust.Embedding

namespace Rust.Correctness
open Miri.MIR Rattle Structural Embedding

/-- Each lean-miri runtime body has a typed item at its original index.
    Lowering succeeds for every choice of the external interfaces.
    Proved by `Rust.Structural.crate_embedding` in `Rust.Proofs.Embedding.Structural`. -/
def CrateEmbedding : Prop :=
  ∀ (c : Array Miri.MIR.Body) (env : Nat → Interface),
    (∀ b ∈ c, runtime b = true)
    → ∃ (typed : TypedBody.Module) (lowered : List Language.Function),
        embedCrate c env = some typed
        ∧ typed.first = c.size
        ∧ typed.items.length = c.size
        ∧ lowered.length = c.size
        ∧ typed.lower = lowered.map some
        ∧ ∀ i src,
            c[i]? = some src
            → let e := {env i with first := c.size}
              ∃ item,
                typed.items[i]? = some item
                ∧ item.pc = some src.argumentCount
                ∧ embed e src = some item.body
                ∧ LocalHomes e src item.body
                ∧ PreservesBlocks e src item.body
                ∧ PreservesSites e src item.body
                ∧ PreservesReports src item.body
                ∧ CallSlots e src item.body
                ∧ graph item.body = some (sourceGraph src)

/-- Lowering erases distinctions needed by the separate access projection.
    Proved by `Rust.Structural.lowering_erasures` in `Rust.Proofs.Embedding.Lowering`. -/
def LoweringErasures : Prop :=
  ∀ (c : Typed.Lowering) (x : Nat) (t : Typed.Ty) (p : Typed.Place) (a : Typed.Access),
    c.lower_operand (.copy x) = c.lower_operand (.move x)
    ∧ c.lower_rvalue x t (.read p) = c.lower_rvalue x t (.take p)
    ∧ c.lower_rvalue x t (.borrow a p) = c.lower_rvalue x t (.address p)

end Rust.Correctness
