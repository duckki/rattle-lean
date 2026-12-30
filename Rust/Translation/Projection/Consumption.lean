-- Local: Conservative consumption of final MIR copies in the open borrow projection.
module

public import Rust.Translation.Projection.Routes

@[expose] public section
namespace Rust.Translation
open Miri.MIR Borrow Borrow.Places Borrow.Flow Projection

/-- An unused mutable reference type in a signature cannot itself
    be a receiver. Look for an actual local before inspecting copies.
    This also keeps reduction on long scalar bodies linear in the
    number of locals for a fixed set of mutable types. -/
def hasMutableLocal (m : Rust.MIR.Function) : Bool :=
  let slots := m.types.toList.zipIdx.filterMap fun (t,i) =>
    if t matches .ref .Mut _ then some i else none
  !slots.isEmpty && m.body.locals.toList.any slots.contains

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

/-- Borrowing through a reference in an aggregate exposes the
    referent. Borrowing the field that holds the reference exposes
    the aggregate itself. Restrict the former case to a typed pointer
    projection, leaving ownership through boxes conservative. -/
def exposesBinding (src : Rust.MIR.Function) (i : LocalId) (p : Place) : Bool := Id.run do
  if p.localId != i || p.projection[0]? == some .Deref then return false
  let some n := p.projection.findIdx? (· == .Deref) | return true
  let holder := {p with projection := p.projection.extract 0 n}
  let some t := callOperandType src (.Copy holder) | return true
  return !(src.types[t]? matches some (.ref ..) | some (.raw ..))

-- Include cleanup and imaginary successors. A back edge to the original
-- block visits its whole prefix, including the original use.
def finalUse (src : Rust.MIR.Function) (bb i : Nat) (after : Option Nat)
    : Option Unit := do
  guard (i != 0)
  let blocks := src.body.basicBlocks
  guard (!blocks.toList.any fun b =>
    b.statements.any (fun st => match st.kind with
      | .Assign _ (.Ref _ _ p) | .Assign _ (.Reborrow _ _ p) | .Assign _ (.RawPtr _ p) =>
        exposesBinding src i p
      | _ => false) ||
    match b.terminator.kind with
    | .Drop p .. => p.localId == i && p.projection[0]? != some .Deref
    | _ => false)
  let b ← blocks[bb]?
  let pending ←
    match after with
    | some n => suffix i b n
    | none => some (BoxBorrow.successors b.terminator.kind)
  -- Reachability includes cleanup and imaginary successors. A bit is
  -- set on first discovery and checked at most once. Do not mark bb
  -- after checking its suffix. A loop may still reach its prefix.
  let discover := fun (known : Nat) (more : List Nat) => (show Option Nat from do
    let mut found := known
    for k in more do
      guard (k < blocks.size)
      found := found ||| (1 <<< k)
    return found)
  let mut seen := 0
  let mut reached ← discover 0 pending
  -- Sequential passes avoid repeated array indexing during kernel
  -- reduction. Each nonempty pass checks at least one new block.
  for _ in [:blocks.size] do
    if seen == reached then break
    for (block,j) in blocks.toList.zipIdx do
      unless reached.testBit j && !seen.testBit j do continue
      seen := seen ||| (1 <<< j)
      reached ← discover reached (← suffix i block 0)
  guard (seen == reached)

def consumptions (src : Rust.MIR.Function) (families : Families)
    (info : BorrowInfo) (bb : Nat) (extra : Slot → Place → Bool := fun _ _ => false)
    : Option (List Nat) := do
  let (f,activations) ← phasePlan src.calls info bb
  let b ← f.body.basicBlocks[bb]?
  let visit := visitWithMetadata f info.indices info.wideTail
  let (groups,_) ← statementEvents true f visit src.body bb b false
  let collect :=
    fun (uses : List PlaceUse) (events : List Event)
        (after : Option Nat) (offset : Nat) =>
      Id.run do
        let mut found := []
        for u in uses do
          let .copy p := u | continue
          unless p.projection.all (· matches .Field .. | .Downcast ..) || ownedIndex p do
            continue
          unless (uses.filter (PlaceUse.mentions p.localId)).length == 1 do
            continue
          let some (_,slot) := projectPlace f p true info.indices | continue
          if ownedIndex p && slot.2.contains .behind then continue
          unless extra slot p || families.any (fun (s,_) => decide (Under slot s)) do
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
      if v matches .Use .. | .Aggregate .. | .Cast .Subtype .. | .Cast .Transmute ..
          | .Cast (.PointerCoercion .Unsize _) .. then
        moves :=
          collect (statementSite st.kind).uses events (some (k + 1)) offset ++ moves
    offset := offset + events.length
  if let .Call fn args dst .. := b.terminator.kind then
    let uses := (terminatorSite b.terminator.kind).uses ++ [.write dst]
    let reads ← (fn :: args.toList.map (·.operand)).mapM (readOperand visit)
    moves := collect uses reads.flatten none (offset + activations.length) ++ moves
  return moves

-- A release can claim the first transfer only when it takes a
-- payload from the very allocation being dropped. Keep explicit
-- reborrow keys. This test by itself never authorizes a move.
def releaseCandidate (src : Rust.MIR.Function) (info : BorrowInfo)
    (bb : Nat) (b : BasicBlock) (p : Place) : Bool := (show Option Unit from do
  let .Drop ⟨owner,#[]⟩ _ _ false none := b.terminator.kind | none
  guard (info.dropEffects bb).isNone
  let (r,path) ← slotOf src p info.indices
  guard (r == register src owner)
  let t ← src.body.locals[owner]?
  let _ ← payloadOwner src path.length t path).isSome

-- A temporary copy of a mutable pointer
-- borrows the pointee for the temporary's uses. Never duplicate an
-- exclusive family or infer such a reborrow for a result binding.
def temporaryBorrows (src : Rust.MIR.Function) (families : Families) (info : BorrowInfo)
    (extra : Slot → Place → Bool)
    : List Nat :=
  Id.run do
    unless hasMutableLocal src do return info.reborrows
    let mut keys := info.reborrows
    let mut key := 0
    for (b,bb) in src.body.basicBlocks.toList.zipIdx do
      for (st,n) in b.statements.toList.zipIdx do
        key := key + 1
        let .Assign ⟨i,#[]⟩ (.Use (.Copy p) mode) := st.kind | continue
        unless (mode matches .No) || fieldReceiver src p
                || (n + 1 == b.statements.size && argumentCopy src b i p) do
          continue
        unless i > src.body.argumentCount && i != p.localId do
          continue
        let some t := src.body.locals[i]? | continue
        unless src.types[t]? matches some (.ref .Mut _) do
          continue
        if n == 0 && (mode matches .No) && releaseCandidate src info bb b p then
          continue
        unless families.any (fun (s,_) => s.1 == register src i) do
          unless extra (register src i,[]) ⟨i,#[]⟩ do continue
          -- Preserve the stronger ownership transfer at a last use.
          if p.projection.isEmpty && (finalUse src bb p.localId (some (n+1))).isSome then
            continue
        unless callOperandType src (.Copy p) == some t do
          continue
        unless (slotOf src {p with projection := p.projection.push .Deref}
                  info.indices).isSome do
          continue
        keys := keys.insert key
    return keys

/-- Query just the requested block during kernel reduction. A missing
    block or a failed search never contributes an inferred move. -/
def movesAt (blocks : Array BasicBlock) (find : Nat → Option (List Nat)) :
    Nat → Nat → Bool := fun bb n =>
  if bb < blocks.size then (find bb).any (·.contains n) else false

/-- The native scanner shares the search among all reads of a block. -/
def cachedMovesAt (blocks : Array BasicBlock) (find : Nat → Option (List Nat)) :
    Nat → Nat → Bool :=
  let cache := blocks.mapIdx fun bb _ => Thunk.mk fun _ => find bb
  fun bb n => cache[bb]?.any fun offsets => offsets.get.any (·.contains n)

@[csimp] theorem movesAt_eq : movesAt = cachedMovesAt := by
  funext blocks find bb n
  unfold movesAt cachedMovesAt
  simp only [Array.getElem?_mapIdx]
  by_cases h : bb < blocks.size <;>
    simp only [getElem?_def, h, ↓reduceIte, ↓reduceDIte] <;> rfl

end Projection

/-- A stronger usage policy for an open body. Consume a whole family on an unaliased
    final read even if optimized MIR permits a copy. This does not recover the original
    source syntax or authorize an otherwise invalid move. -/
def BorrowInfo.consumeRoutes (info : BorrowInfo) (routes : Option (Rust.MIR.Function × Families))
    (extra : Option (Slot → Place → Bool)) : BorrowInfo :=
  Id.run do
    let some (src,families) := routes | return info
    if families.isEmpty && extra.isNone then return info
    let productBlocks := if extra.isNone then info.productBlocks else
      src.body.basicBlocks.toList.zipIdx.filterMap fun (b,bb) => do
        guard (b.statements.toList.any fun st => Id.run do
          let .Assign ⟨j,#[]⟩ v := st.kind | return false
          let some i := productInput v | return false
          if j ≤ src.body.argumentCount || j == i then return false
          let some [c] := registerShape src (register src j) info.indices | return false
          return c.mutable && !c.path.isEmpty)
        return bb
    let additional := extra.getD fun _ _ => false
    let info := {info with reborrows := Projection.temporaryBorrows src families info additional}
    let inferred := Projection.movesAt src.body.basicBlocks fun bb =>
      Projection.consumptions src families info bb additional
    return {info with productBlocks, moved := fun bb n => info.moved bb n || inferred bb n}

def BorrowInfo.consumeFinalUses (info : BorrowInfo) (src : Rust.MIR.Function)
    (extra : Option (Slot → Place → Bool) := none) : BorrowInfo :=
  info.consumeRoutes (routeInput src info.indices info.callReborrows) extra

end Rust.Translation
