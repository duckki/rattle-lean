-- Local: Trace and typing premises for proofs about dispatch and branches.
module

public import Rust.Correctness.Compatibility.Resources
public import Rust.Proofs.Compatibility.Transfers.Spec

@[expose] public section
namespace Rust.Transfers
open Rust.Coverage (Traces)

open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Denotation

def dispatchTraces (pc : Local) (xs : List Traces) :=
  xs.map fun x => before (some (pc,⟨[],.write⟩)) (before (some (pc,⟨[],.copy⟩)) x)

/-- Check the target against Rattle's actual switch, including the
    encoded block number and default arm. -/
structure TargetBlock {D : Declarations} (F : Frame D) (pc : Local) (arms : Arms)
    (n : Nat) (block : Body)
    : Prop where
  slot : local_type F pc = some (.scalar (.int .u32))
  number
    : ∃ v k,
        scalar_value (context_for F) (.int .u32) n = some v
        ∧ HasType D (.scalar (.int .u32)) v
        ∧ as_bits v = some k
        ∧ blockAt k arms = block

/-- A finite unfolding of the basic blocks. Both sides of a branch
    contribute complete paths through the join. -/
inductive Routes {D : Declarations} (F : Frame D) (pc : Local) (arms : Arms)
    : Body → List Traces → Prop where
  | finish {b xs} : TypedTransfers F b xs → Routes F pc arms b [xs]
  | assign {i c rv event b xs}
    : local_type F i = some c → Input F c rv event → Routes F pc arms b xs
      → Routes F pc arms (.assign i rv ⨾ b)
          (xs.map fun x => before event (before (some (i,⟨[],.write⟩)) x))
  | branch {src event yes no left right}
    : Input F (.scalar .bool) (.operand src) event → Routes F pc arms yes left
      → Routes F pc arms no right
      → Routes F pc arms (.cond src yes no ⨾ .skip) ((right ++ left).map (before event))
  | jump {n b xs}
    : TargetBlock F pc arms n b → Routes F pc arms b xs
      → Routes F pc arms (toBlock pc n ⨾ .skip) (dispatchTraces pc xs)

-- Describe the instructions of just one dispatch arm. The exit condition
-- records the ordered accesses and successor. A jump stops here so that
-- the typing evidence stays finite even in a cyclic graph.
abbrev Exit := Traces → Option Nat → Prop

inductive Segment {D : Declarations} (F : Frame D) (pc : Local) : Body → Exit → Prop where
  | finish {b xs} {out : Exit} : TypedTransfers F b xs → out xs none → Segment F pc b out
  | jump {n} {out : Exit}
    : out (fun _ => []) (some n) → Segment F pc (toBlock pc n ⨾ .skip) out
  | assign {i c rv event b} {out : Exit}
    : local_type F i = some c → Input F c rv event
      → Segment F pc b (fun xs => out (before event (before (some (i,⟨[],.write⟩)) xs)))
      → Segment F pc (.assign i rv ⨾ b) out
  | branch {src event yes no} {out : Exit}
    : Input F (.scalar .bool) (.operand src) event
      → Segment F pc yes (fun xs => out (before event xs))
      → Segment F pc no (fun xs => out (before event xs))
      → Segment F pc (.cond src yes no ⨾ .skip) out

open Rust.Borrow.Flow Rust.Borrow.Places

/-- Each arm matches its own source row. This is a local condition on
    lowering, with no premise about a run or an unfolding of the graph. -/
def DispatchRows {D : Rattle.Language.Declarations} (F : Rattle.Sep.Statements.Frame D)
    (src : Source) (f : Function) (pc : Nat) (arms : Rattle.Language.Arms)
    (live : Nat → Prop) :=
  live 0
  ∧ ∀ n,
      live n
      → ∃ b,
          TargetBlock F pc arms n b
          ∧ Segment F pc b
              (fun xs exit =>
                ∃ raw next,
                  src.accesses f n = some (raw,next)
                  ∧ (∀ i, i < F.locals.length → i ≠ pc → xs i = onLocal i raw)
                  ∧ match exit with
                    | none => next = []
                    | some j => j ∈ next ∧ live j)

end Rust.Transfers
