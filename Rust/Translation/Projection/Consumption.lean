-- Local: Conservative consumption of final MIR copies in the open borrow projection.
module

public import Rust.Translation.Projection.Routes

@[expose] public section
namespace Rust.Translation
open Miri.MIR Borrow Borrow.Places Borrow.Flow Projection

namespace Projection

-- Stop at a new definition, but read its operands before killing the old one.
def suffix (i : LocalId) (b : BasicBlock) (start : Nat) : Option (List BasicBlockId) := do
  let uses := PlaceUse.mentions i
  for st in b.statements.extract start b.statements.size do
    match st.kind with
    | .Assign ⟨j,#[]⟩ value =>
        guard (!(rvalueUses value).any uses)
        if i == j then return []
    | .StorageLive j | .StorageDead j => if j == i then return []
    | other => guard (!(statementSite other).uses.any uses)
  let t := b.terminator.kind
  let term := terminatorSite t
  guard (!term.uses.any uses && !term.diagnosticUses.any uses)
  if let .Call _ _ dst .. := t then
    guard (!uses (.write dst) || dst.projection.isEmpty)
  guard (!(t matches .InlineAsm .. | .Yield ..))
  return BoxBorrow.successors t

-- Include cleanup and imaginary successors. A back edge to the original
-- block visits its whole prefix, including the original use.
def finalUse (src : Rust.MIR.Function) (bb i : Nat) (after : Option Nat)
    : Option Unit := do
  guard (i != 0 && !Storage.mayExpose src.body i)
  let blocks := src.body.basicBlocks
  guard
    (!blocks.any
        fun b =>
          b.statements.any
            fun st =>
              match st.kind with
              | .Assign _ (.Reborrow _ _ p) =>
                  p.localId == i && p.projection[0]? != some .Deref
              | _ => false)
  let b ← blocks[bb]?
  let mut pending ←
    match after with
    | some n => suffix i b n
    | none => some (BoxBorrow.successors b.terminator.kind)
  let mut seen := []
  for _ in [:blocks.size] do
    let j :: rest := pending | break
    seen := j :: seen
    let more ← suffix i (← blocks[j]?) 0
    pending := (more ++ rest).eraseDups.filter (fun k => !seen.contains k)
  guard pending.isEmpty

def consumptions (src : Rust.MIR.Function) (families : Families)
    (info : BorrowInfo) (bb : Nat)
    : Option (List Nat) := do
  let (f,activations) ← phasePlan src.calls info bb
  let b ← f.body.basicBlocks[bb]?
  let visit := visitPlace f info.indices
  let (groups,_) ← statementEvents true f visit src.body bb b false
  let collect :=
    fun (uses : List PlaceUse) (events : List Event)
        (after : Option Nat) (offset : Nat) =>
      Id.run do
        let mut found := []
        for u in uses do
          let .copy p := u | continue
          unless p.projection.all (· matches .Field .. | .Downcast ..) do
            continue
          unless (uses.filter (PlaceUse.mentions p.localId)).length == 1 do
            continue
          let some slot := slotOf f p info.indices | continue
          unless families.any (fun (s,_) => decide (Under slot s)) do
            continue
          let [(_,n)] :=
            events.zipIdx.filter
              (fun ((j,use),_) => (j,use.path) == slot && use.action == .copy)
          | continue
          if (finalUse f bb p.localId after).isSome then found := (offset + n) :: found
        return found
  let mut moves := []
  let mut offset := 0
  for st in b.statements, events in groups, k in [:b.statements.size] do
    if let .Assign _ v := st.kind then
      if v matches .Use .. | .Aggregate .. | .Cast (.PointerCoercion .Unsize _) .. then
        moves :=
          collect (statementSite st.kind).uses events (some (k + 1)) offset ++ moves
    offset := offset + events.length
  if let .Call fn args dst .. := b.terminator.kind then
    let uses := (terminatorSite b.terminator.kind).uses ++ [.write dst]
    let reads ← (fn :: args.toList.map (·.operand)).mapM (readOperand visit)
    moves := collect uses reads.flatten none (offset + activations.length) ++ moves
  return moves

-- A temporary copy of a mutable pointer into a call argument
-- borrows the pointee for the temporary's uses. Never duplicate an
-- exclusive family or infer such a reborrow for a result binding.
def temporaryBorrows (src : Rust.MIR.Function) (families : Families) (info : BorrowInfo)
    : List Nat :=
  Id.run do
    let mut keys := info.reborrows
    let mut key := 0
    for b in src.body.basicBlocks do
      for st in b.statements, n in [:b.statements.size] do
        key := key + 1
        let .Assign ⟨i,#[]⟩ (.Use (.Copy p) mode) := st.kind | continue
        unless (mode matches .No)
                || (n + 1 == b.statements.size && argumentCopy src b i p) do
          continue
        unless i > src.body.argumentCount && i != p.localId do
          continue
        let some t := src.body.locals[i]? | continue
        unless src.types[t]? matches some (.ref .Mut _) do
          continue
        unless families.any (fun (s,_) => s.1 == register src i) do
          continue
        unless callOperandType src (.Copy p) == some t do
          continue
        unless (slotOf src {p with projection := p.projection.push .Deref}
                  info.indices).isSome do
          continue
        keys := keys.insert key
    return keys

end Projection

/-- A stronger usage policy for an open body. Consume a whole family on an unaliased
    final read even if optimized MIR permits a copy. This does not recover the original
    source syntax or authorize an otherwise invalid move. -/
def BorrowInfo.consumeFinalUses (info : BorrowInfo) (src : Rust.MIR.Function)
    : BorrowInfo :=
  Id.run do
    let some (src,families) := routeInput src info.indices info.callReborrows
    | return info
    if families.isEmpty then return info
    let info := {info with reborrows := Projection.temporaryBorrows src families info}
    let offsets :=
      src.body.basicBlocks.mapIdx
        fun bb _ =>
          (Projection.consumptions src families info bb).getD []
    return {
      info with
        moved := fun bb n => info.moved bb n || offsets[bb]?.any (·.contains n)
    }

end Rust.Translation
