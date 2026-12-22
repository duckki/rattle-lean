-- Local: Specialize only static borrow paths with known Boolean drop flags.
module

public import Rust.Translation.Projection.Routes

@[expose] public section
namespace Rust.Translation.Flags

open Miri.MIR Rust.Borrow.Places Rust.Borrow.Flow

-- One ternary digit per selected MIR local. Zero is unknown, one is
-- false and two is true. The entry state has no known flags.
def code : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

def decode (n : Nat) : Option Bool :=
  match n % 3 with
  | 1 => some false
  | 2 => some true
  | _ => none

def lookup (s i : Nat) : List Nat → Option Bool
  | [] => none
  | x :: xs => if x = i then decode s else lookup (s / 3) i xs

-- A plain assignment to a different local preserves a flag unless
-- it consumes it. Forget the fact on indirect writes and opaque actions.
def keeps (i : Nat) : Operand → Bool
  | .Move p => p.localId != i
  | _ => true

def step (i : Nat) (v : Option Bool) (st : Statement) : Option Bool :=
  match st.kind with
  | .Assign ⟨j,#[]⟩ rhs =>
      if j = i then
        match rhs with
        | .Use (.Constant ⟨_,_,.Val (.Scalar (.Int n 1)) _⟩) _ =>
            if n < 2 then some (n == 1) else none
        | _ => none
      else
        match rhs with
        | .Use op _ => if keeps i op then v else none
        | .Aggregate _ args => if args.all (keeps i) then v else none
        | _ => none
  | .StorageLive j | .StorageDead j => if i = j then none else v
  | .Nop => v
  | _ => none

def update (b : BasicBlock) (s : Nat) : List Nat → Nat
  | [] => 0
  | i :: is => code (b.statements.foldl (step i) (decode s)) + 3 * update b (s / 3) is

-- Never prune an edge at an unknown switch. Calls, drops and their
-- auxiliary edge blocks forget all flags before the next block.
def transfer (src : MIR.Function) (flags : List Nat) (s bb : Nat) (next : List Nat)
    : Nat × List Nat :=
  Id.run do
    let some b := src.body.basicBlocks[bb]? | return (0,next)
    let state := update b s flags
    match b.terminator.kind with
    | .Goto .. => return (state,next)
    | .SwitchInt (.Copy ⟨i,#[]⟩) arms =>
        let some v := lookup state i flags | return (state,next)
        unless src.body.locals[i]?.bind (src.types[·]?) == some .bool do
          return (state,next)
        let target :=
          (arms.cases.findSome?
            fun (.Case n j) =>
              if n = v.toNat then some j else none).getD
            arms.otherwise
        return (state,if target ∈ next then [target] else next)
    | _ => return (0,next)

-- A copy of a reachable row retains all events and reference routes.
-- Only its successors may depend on the known flag values.
def rows (mir : MIR.Function) (flags : List Nat) (width : Nat) (raw : Graph Event)
    (i : Nat)
    : Option (List Event × List Nat) := do
  let (xs,next) ← raw (i % width)
  guard (next.all (· < width))
  let (s,js) := transfer mir flags (i / width) (i % width) next
  return (xs,js.map fun j => j + s * width)

def split (width : Nat) (src : Source) : Source :=
  {
    src with
      arm := fun i => i % width
      routes := fun i => src.routes (i % width)
      returnsAt := fun i => src.returnsAt (i % width)
  }

end Rust.Translation.Flags
