-- Local: Rust specification over Rattle MIR.
module

public import Rust.Logic.Transfers

@[expose] public section
namespace Rust.Transfers

open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Denotation

def dispatch (pc : Local) (arms : Arms) : Body :=
  .switch (.copy pc) arms ⨾ .skip

def toBlock (pc : Local) (n : Nat) : Statement :=
  .assign pc (.operand (.constant (.int .u32) n))

def dispatchTraces (pc : Local) (xs : List Traces) :=
  xs.map fun x => before (some (pc,⟨[],.write⟩)) (before (some (pc,⟨[],.copy⟩)) x)

/-- Resolve a switch label to its first matching case. -/
def blockAt (bits : Nat) : Arms → Body
  | .arm keys body rest =>
      cond (is_some (Language.find (eqb bits) keys)) body (blockAt bits rest)
  | .otherwise body => body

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
  | finish {b xs} : TypedBody F b xs → Routes F pc arms b [xs]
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
  | finish {b xs} {out : Exit} : TypedBody F b xs → out xs none → Segment F pc b out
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

end Rust.Transfers
