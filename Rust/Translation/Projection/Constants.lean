-- Local: Recover independent constructions shared by the optimizer.
module

public import Rust.Translation.Projection.Singletons

@[expose] public section
namespace Rust.Translation.Import
open Miri.MIR Projection

namespace ConstantArguments

/-- Replay only literal values. An allocation-backed value must be a
    whole immutable constant. Each load remains an explicit import.
    Never repeat a pointer operand, a loan or a computation. -/
def operand (item : OpenItem) (names : List (LocalId × LocalId)) :
    Operand → Option Operand
  | op@(.Constant ⟨_,_,.Val value _⟩) => do
    match value with
    | .ZeroSized | .Scalar (.Int ..) => pure ()
    | .Indirect i 0 => guard (item.immutableBytes?.bind (·[i]?.join)).isSome
    | _ => none
    return op
  | .Copy ⟨i,#[]⟩ | .Move ⟨i,#[]⟩ => do
    return .Move ⟨← names.lookup i,#[]⟩
  | _ => none

/-- The constructor inputs form a tree, in definition order. Every
    intermediate is consumed exactly once. None may be a parameter,
    reference carrier, live binding, or observed outside the tree. -/
def constructors (item : OpenItem) (m : Rust.MIR.Function) (defs : Array Statement)
    (locals : Array TyId) : Option (Array Statement × Array TyId × List (LocalId × LocalId)) := do
  let mut names : List (Nat × Nat) := []
  let mut types := locals
  let mut stmts := #[]
  for st in defs do
    let .Assign ⟨i,#[]⟩ (.Aggregate k args) := st.kind | none
    guard (i > m.body.argumentCount && (names.lookup i).isNone)
    let t ← m.body.locals[i]?
    let some [] := shape m m.types.size t | none
    let ops ← args.mapM (operand item names)
    let j := types.size
    stmts := stmts.push {st with kind := .Assign ⟨j,#[]⟩ (.Aggregate k ops)}
    names := (i,j) :: names
    types := types.push t
  return (stmts,types,names)

def whole (i : Nat) : Operand → Bool
  | .Copy ⟨k,#[]⟩ | .Move ⟨k,#[]⟩ => i == k
  | _ => false

/-- Follow an uninterrupted chain of calls taking the same closed
    argument by value. Only the last consumes the original spelling.
    Every subsequent call must have just its direct normal predecessor.
    Unwinding must never enter the chain or observe a reused value. -/
def recover (item : OpenItem) (m : Rust.MIR.Function) : Option Rust.MIR.Function := do
  guard (m.body.phase == .Runtime .Optimized)
  let first ← m.body.basicBlocks[0]?
  let .Call _ args .. := first.terminator.kind | none
  let some ⟨_,.Assign ⟨root,#[]⟩ (.Aggregate ..)⟩ := first.statements.back? | none
  guard (args.any fun arg => arg.operand == .Copy ⟨root,#[]⟩)
  let (_,_,names) ← constructors item m first.statements m.body.locals
  let used := fun u => names.any fun (i,_) => PlaceUse.mentions i u
  let uses := first.statements.toList.flatMap fun st => (statementSite st.kind).uses
  for (i,_) in names do
    let us := uses.filter (PlaceUse.mentions i)
    guard (us.length == if i == root then 1 else 2)
  let mut blocks := m.body.basicBlocks
  let mut locals := m.body.locals
  let mut current := some 0
  let mut visited : List Nat := []
  for _ in [:blocks.size] do
    let some j := current | break
    let b ← blocks[j]?
    let .Call fn args dst target unwind src span := b.terminator.kind | none
    guard (!b.cleanup && !visited.contains j)
    let [op] := (args.toList.map (·.operand)).filter (whole root) | none
    let site := terminatorSite b.terminator.kind
    guard (!used (.write dst) &&
      (site.uses.filter used).length == 1 && !site.diagnosticUses.any used)
    let mut dest := root
    let mut statements := b.statements
    if j != 0 then
      let (defs,types,(i,k) :: _) ← constructors item m first.statements locals | none
      guard (i == root)
      locals := types
      dest := k
      statements := statements ++ defs
    let args := args.map fun arg =>
      if whole root arg.operand then {arg with operand := .Move ⟨dest,#[]⟩} else arg
    let term := TerminatorKind.Call fn args dst target unwind src span
    blocks := blocks.set! j {b with statements,terminator := {b.terminator with kind := term}}
    visited := j :: visited
    if op matches .Move .. then
      current := none
    else
      let some next := target | none
      guard (BoxBorrow.solePredecessor m next == some j && unwind != .Cleanup next)
      current := some next
  guard (current.isNone && visited.length > 1)
  for b in m.body.basicBlocks, j in [:m.body.basicBlocks.size] do
    guard (!(BoxBorrow.successors b.terminator.kind).contains 0)
    if j != 0 then
      for st in b.statements do
        let site := statementSite st.kind
        guard (!(site.uses ++ site.diagnosticUses).any used)
    unless visited.contains j do
      guard (names.all fun (i,_) => avoidsLocal i b.terminator.kind)
  return {m with body := {m.body with locals,basicBlocks := blocks}}

end ConstantArguments
end Rust.Translation.Import
