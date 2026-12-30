-- Local: Recover the borrowed Box place behind rustc's pointer temporaries.
module

public import Rust.Translation.Projection.Paths
public import Rust.Translation.Projection.Extract

@[expose] public section
namespace Rust.Translation.Projection
open Miri.MIR

namespace BoxBorrow

def copiedValue : Operand → Bool
  | .Copy ⟨_,#[]⟩ | .Constant _ => true
  | _ => false

-- The pointer may cross compiler checks, with only register assignments
-- between its capture and the reference construction. These assignments
-- cannot rebind the receiver or change any cell through an alias.
def checkStatement (f : Rust.MIR.Function) (ptr : LocalId) : StatementKind → Bool
  | .Nop => true
  | .Assign ⟨i,#[]⟩ value =>
      i != ptr
      && (f.body.locals[i]?.bind (f.types[·]?)
          matches some (.raw ..) | some (.int _) | some .bool)
      && match value with
          | .Cast .PtrToPtr op _ | .Cast .Transmute op _ | .UnaryOp _ op => copiedValue op
          | .BinaryOp _ lhs rhs => copiedValue lhs && copiedValue rhs
          -- Restoring an inner box reads its header through the outer
          -- pointer. Writing the other register leaves both owners intact.
          | .CopyForDeref p =>
              p.localId == ptr && p.projection[0]? == some .Deref && isBoxHeader f p
          | _ => false
  | _ => false

def checkSuccessor : TerminatorKind → Option BasicBlockId
  | .Goto j _ => some j
  | .Assert op _ (.MisalignedPointerDereference ..) j .Unreachable
  | .Assert op _ .NullReferenceConstructed j .Unreachable
  | .Assert op _ .NullPointerDereference j .Unreachable =>
      if copiedValue op then some j else none
  | _ => none

def successors : TerminatorKind → List BasicBlockId :=
  fun (t : TerminatorKind) =>
    match t with
    | .InlineAsm asm => asm.targets.toList ++ Storage.handler asm.unwind
    | .Yield _ resume _ drop => resume :: drop.toList
    | .Drop _ _ _ _ drop => Storage.successors t ++ drop.toList
    | _ => Storage.successors t

def solePredecessor (f : Rust.MIR.Function) (bb : BasicBlockId)
    : Option BasicBlockId := do
  guard (bb != 0)
  let [i] :=
    (List.range f.body.basicBlocks.size).filter
      fun i =>
        (f.body.basicBlocks[i]?.map
          fun b => (successors b.terminator.kind).contains bb).getD
          false
  | none
  return i

def predecessor (f : Rust.MIR.Function) (bb : BasicBlockId) : Option BasicBlockId := do
  let i ← solePredecessor f bb
  guard (f.body.basicBlocks[i]?.bind (checkSuccessor ·.terminator.kind) == some bb)
  return i

-- Some boxes are initialized by a call in a non-entry block. Recover
-- the owner only while every use of the temporary follows the header
-- read through an uninterrupted chain of compiler pointer checks.
def checkedOwner (f : Rust.MIR.Function) (ptr elem : Nat) : Option LocalId := do
  guard (ptr > f.body.argumentCount)
  let mut owner := none
  let mut active := #[]
  for block in f.body.basicBlocks, bb in [:f.body.basicBlocks.size] do
    for stmt in block.statements, i in [:block.statements.size] do
      if let .Assign ⟨j,#[]⟩ (.Cast kind (.Copy ⟨k,path⟩) t) := stmt.kind then
        if j == ptr then
          guard (owner.isNone && f.body.locals[ptr]? == some t)
          match ← f.types[← f.body.locals[k]?]? with
          | .boxed t | .borrowAllocated t _ => guard (t == elem)
          | _ => none
          -- Drop elaboration sometimes reads Box.0.0 (the NonNull in
          -- Unique) and transmutes that field to the raw payload pointer.
          match kind,path with
          | .BoxDerefTransmute,#[.Field 0 _] => pure ()
          | .Transmute,#[.Field 0 unique,.Field 0 ptrTy] =>
              let .aggregate (.adt _ [_]) (fieldTy :: _) ← f.types[unique]? | none
              guard (fieldTy == ptrTy)
          | _,_ => none
          owner := some (bb,i,k)
          continue
      if (statementSite stmt.kind).uses.any (PlaceUse.mentions ptr) then
        active := active.push (bb,i)
    if (terminatorSite block.terminator.kind).uses.any (PlaceUse.mentions ptr) then
      active := active.push (bb,block.statements.size)
  let some (start,atIndex,k) := owner | none
  for (bb,i) in active do
    let mut current := bb
    let mut stop := i
    for _ in [:f.body.basicBlocks.size] do
      let block ← f.body.basicBlocks[current]?
      let first := if current == start then atIndex + 1 else 0
      guard (first ≤ stop)
      for st in block.statements.extract first stop do
        guard (checkStatement f ptr st.kind)
      if current == start then break
      current ← predecessor f current
      stop := (← f.body.basicBlocks[current]?).statements.size
    guard (current == start)
  return k

/-- Recover the place named by a single address definition. The read
    of the pointer register is still a separate access. The guards
    list registers whose contents (as opposed to their storage) must
    remain fixed until the last use reached from this definition. -/
structure Captured where
  place : Place
  fixed : List LocalId
  header : Bool

def changed (ids : List LocalId) (site : Site) : Bool :=
  (match site.transfer with
    | some (.call _ _ dst ..) => ids.contains dst.localId
    | some (.asm _) | some (.copyNonOverlapping _) | some (.yieldValue ..) => true
    | _ => false) ||
  (site.uses ++ site.diagnosticUses).any fun u =>
    match u with
    | .storageDead i | .storageLive i => ids.contains i
    | .write p | .writeDiscriminant p _ | .drop p | .move p
    | .borrow _ (.Mut _) p | .reborrow _ .Mut p | .rawAddress _ p =>
        ids.contains p.localId
    | _ => false

/-- Check **all** paths from capture to use, including joins and
    unwind edges. A backwards traversal cuts at the definition.
    Reaching entry without it is a failure. No saved address can
    outlive its local's storage or select a newly assigned header. -/
def stable (f : Rust.MIR.Function) (a : Captured) (ptr start atIndex : Nat)
    (uses : Array (Nat × Nat)) : Bool := Id.run do
  let blocks := f.body.basicBlocks
  let mut needed := #[]
  let mut visited := #[]
  let stableSite := fun (s : Site) =>
    !changed a.fixed s && !s.uses.any fun u =>
      match u with
      | .storageDead i | .storageLive i => i == ptr || i == a.place.localId
      | _ => false
  for (bb,i) in uses do
    let some b := blocks[bb]? | return false
    let localDef := bb == start && i > atIndex
    unless (b.statements.extract (if localDef then atIndex+1 else 0) i).all
        (fun st => stableSite (statementSite st.kind)) do return false
    unless localDef || needed.contains bb do needed := needed.push bb
  for _ in [:blocks.size] do
    let some bb := needed.back? | return true
    needed := needed.pop
    if bb == 0 then return false
    visited := visited.push bb
    let mut found := false
    for b in blocks, pred in [:blocks.size] do
      if (successors b.terminator.kind).contains bb then
        found := true
        unless stableSite (terminatorSite b.terminator.kind) do return false
        let first := if pred == start then atIndex+1 else 0
        unless (b.statements.extract first b.statements.size).all
            (fun st => stableSite (statementSite st.kind)) do return false
        unless pred == start || visited.contains pred || needed.contains pred do
          needed := needed.push pred
    unless found do return false
  return needed.isEmpty

-- Pointer addresses in a register are fixed by one definition.
-- Mutating a referent is distinct from rebinding the register.
def binding (f : Rust.MIR.Function) (ptr : Nat) :
    Option (Nat × Nat × Rvalue × Array (Nat × Nat)) := do
  guard (ptr > f.body.argumentCount)
  let mut defn := none
  let mut uses := #[]
  for b in f.body.basicBlocks, bb in [:f.body.basicBlocks.size] do
    let sites := (b.statements.map fun s => statementSite s.kind).push
      (terminatorSite b.terminator.kind)
    for site in sites, n in [:sites.size] do
      match site.transfer with
      | some (.assign ⟨i,#[]⟩ rv) =>
        if i == ptr then
          guard (defn.isNone && !(rvalueUses rv).any (PlaceUse.mentions ptr))
          defn := some (bb,n,rv)
          continue
      | some (.call _ _ p ..) => guard (p.localId != ptr)
      | some (.asm _) | some (.yieldValue ..) | some (.copyNonOverlapping _) => none
      | _ => pure ()
      for u in site.uses ++ site.diagnosticUses do
        if !u.mentions ptr then continue
        match u with
        | .storageDead _ | .storageLive _ => continue
        | .borrow _ _ p | .reborrow _ _ p | .rawAddress _ p
        | .write p | .writeDiscriminant p _ =>
          guard (p.localId == ptr && p.projection[0]? == some .Deref)
        | _ => pure ()
        uses := uses.push (bb,n)
  let some (bb,n,rv) := defn | none
  return (bb,n,rv,uses)

def capture (f : Rust.MIR.Function) : Nat → LocalId → Option Captured
  | 0,_ => none
  | fuel+1,ptr => do
    let t ← f.body.locals[ptr]?
    let .raw mode elem ← f.types[t]? | none
    let (bb,i,rv,uses) ← binding f ptr
    let a ← match boxPointer f rv with
      | .Cast .BoxDerefTransmute (.Copy p) dst => do
        guard (t == dst && isBoxHeader f p)
        let owner := {p with projection := p.projection.pop}
        guard ((ownerType f owner).bind (f.types[·]?) == some (.boxed elem))
        let fields := owner.projection
        if fields[0]? == some .Deref then
          -- A reference can reach an inline owner, including a saved
          -- coroutine field. The type check above validates each
          -- downcast. Keep the dereference in the loan path, and
          -- require the reference and its headers to remain stable.
          if let some (.ref ..) := f.body.locals[owner.localId]?.bind (f.types[·]?) then
            guard ((fields.extract 1 fields.size).all (· matches .Field .. | .Downcast ..))
            pure (Captured.mk ⟨owner.localId,fields.push .Deref⟩ [owner.localId] true)
          else
            -- A pointer to a nested owner depends on both headers.
            let parent ← capture f fuel owner.localId
            guard (parent.header && (fields.extract 1 fields.size).all (· matches .Field ..))
            let path := parent.place.projection ++ fields.extract 1 fields.size
            pure (Captured.mk ⟨parent.place.localId,path.push .Deref⟩
              (owner.localId :: parent.fixed) true)
        else
          guard (fields.all (· matches .Field ..))
          pure (Captured.mk ⟨owner.localId,fields.push .Deref⟩ [owner.localId] true)
      | .RawPtr kind ⟨r,#[.Deref]⟩ => do
        let .ref mutability payload ← f.body.locals[r]?.bind (f.types[·]?) | none
        guard (payload == elem && ((kind == .Const && mode == .Not) ||
          (kind == .Mut && mode == .Mut && mutability == .Mut)))
        -- Taking the address of a stack slot fixes its location, not
        -- the value in it. Its loan and all later accesses are checked
        -- against that same slot, including replacement after a drop.
        let b ← f.body.basicBlocks[bb]?
        let previous : Option StatementKind := if i == 0 then none else b.statements[i-1]?.map (·.kind)
        match previous with
        | some (.Assign ⟨j,#[]⟩ (.Ref _ _ ⟨k,#[]⟩)) =>
          guard (j == r && f.body.locals[k]? == some elem)
          pure (Captured.mk ⟨k,#[]⟩ [] false)
        | _ => do
          -- A shared view can read through a still-live reference.
          -- An exclusive re-exposure through another pointer needs
          -- its own storage and conflict evidence.
          guard (mode == .Not)
          pure (Captured.mk ⟨r,#[.Deref]⟩ [r] false)
      | _ => none
    guard (a.place.localId != ptr && stable f a ptr bb i uses)
    return a

-- A compiler-generated copy can be a transport of the pointer bits
-- of a projected owner. Indices must not change between the original
-- use and its restored dereference. Only fixed paths are eligible.
def boxCopy (f : Rust.MIR.Function) (ptr : LocalId) (elem : TyId) (st : Statement)
    (before : Statement)
    : Option (LocalId × Place × TyId) := do
  let .Assign ⟨i,#[]⟩ (.Cast .BoxDerefTransmute (.Copy ⟨tmp,#[.Field 0 header]⟩) ty) :=
    st.kind | none
  let .Assign ⟨j,#[]⟩ (.Use (.Copy p) .No) := before.kind | none
  guard (i == ptr && j == tmp && tmp > f.body.argumentCount && ty == (← f.body.locals[ptr]?))
  guard (p.localId != tmp && p.localId != ptr)
  let rest := match p.projection.toList with
    | .Deref :: fields => fields
    | fields => fields
  guard (rest.all (· matches .Field .. | .Downcast .. | .ConstantIndex .. | .Index _))
  let box ← stableOwnerType f p
  guard (f.body.locals[tmp]? == some box && f.types[box]? == some (.boxed elem))
  return (tmp,p,header)

-- A drop flag may be set between the copy of an owner and the
-- extraction of its address. Look past independent scalar literal
-- assignments, retaining both original statement positions. Nothing
-- that reads or can alter a pointer, a loan or a lifetime can intervene.
def headerSource (f : Rust.MIR.Function) (b : BasicBlock) (n ptr elem : Nat) (st : Statement)
    : Option (Nat × LocalId × Place × TyId) := do
  let .Assign ⟨i,#[]⟩ (.Cast .BoxDerefTransmute ..) := st.kind | none
  guard (i == ptr)
  for offset in [:n] do
    let m := n - 1 - offset
    let before ← b.statements[m]?
    match before.kind with
    | .Nop => continue
    | .Assign ⟨j,#[]⟩ (.Use (.Constant ⟨_,_,.Val (.Scalar (.Int ..)) t⟩) _) =>
      guard (f.body.locals[j]? == some t && (f.types[t]? matches some .bool | some (.int _)))
    | _ =>
      let (tmp,p,h) ← boxCopy f ptr elem st before
      -- Retain the index read at the capture, before any scalar writes.
      guard (m + 1 == n || !p.projection.any (· matches .Index _))
      return (m,tmp,p,h)
  none

def pointerOrigin (f : Rust.MIR.Function) (ptr : LocalId) (elem : TyId)
    : Nat → BasicBlockId → Nat → Option (BasicBlockId × Nat × LocalId × Place × TyId × Nat)
  | 0, _, _ => none
  | fuel + 1, bb, n => do
      if n = 0 then
        let pred ← predecessor f bb
        let block ← f.body.basicBlocks[pred]?
        pointerOrigin f ptr elem fuel pred block.statements.size
      else
        let block ← f.body.basicBlocks[bb]?
        let st ← block.statements[n - 1]?
        if let some (m,tmp,p,header) := headerSource f block (n - 1) ptr elem st then
          return (bb,m,tmp,p,header,n - 1)
        guard (checkStatement f ptr st.kind)
        let origin ← pointerOrigin f ptr elem fuel bb (n - 1)
        let (_,_,_,source,_) := origin
        -- A raw base can itself be one of the scalar scratch locals.
        if let .Assign dst _ := st.kind then
          guard (dst.localId != source.localId)
        return origin

-- Follow the earlier header reads when a projected owner itself
-- lives under a box pointer. Always look at the original statements,
-- so numbering the consumer block before its producer is harmless.
def originalOwner (f : Rust.MIR.Function) (limit : Nat) :
    Nat → BasicBlockId → Nat → Place → Option Place
  | 0,_,_,_ => none
  | fuel+1,bb,n,p => do
    let some (.raw _ elem) := f.body.locals[p.localId]?.bind (f.types[·]?) | return p
    guard (p.projection[0]? == some .Deref)
    if let some (parent,m,_,before,_) := pointerOrigin f p.localId elem limit bb n then
      let base ← originalOwner f limit fuel parent m before
      return {base with projection := base.projection ++ p.projection}
    let _ ← checkedOwner f p.localId elem
    return p

-- All locals of a borrowed Box type use the same view in this body.
-- A whole receiver move can then retain its root fields across a join.
def borrowsRoot (f : Rust.MIR.Function) (ty : TyId) : Bool :=
  f.body.basicBlocks.any
    fun b =>
      b.statements.any
        fun st =>
          match st.kind with
          | .Assign _ (.Ref _ (.Mut _) ⟨j,#[.Deref,.Deref]⟩) =>
              f.body.locals[j]? == some ty
          | _ => false

-- An unverified header read through a borrowed receiver must not
-- degrade to an ordinary raw-pointer access at a control-flow join.
def borrowedPointer (f : Rust.MIR.Function) (ptr elem : Nat) : Bool :=
  f.body.basicBlocks.toList.any
    fun b =>
      b.statements.toList.zipIdx.any
        fun (st,n) =>
          match st.kind with
          | .Assign ⟨i,#[]⟩ (.CopyForDeref _) => i == ptr
          | .Assign ⟨i,#[]⟩ (.Cast .BoxDerefTransmute ..) =>
              i == ptr
              && n > 0
              && (headerSource f b n ptr elem st).isSome
          | _ => false

/-- A pointer can be materialized for scalar checks without a later
    payload access. Any projection, including an index or a use in
    a diagnostic, still requires tracing the actual place. -/
def valueUsesOnly (f : Rust.MIR.Function) (ptr : LocalId) : Bool :=
  let plain := fun (site : Site) =>
    (site.uses ++ site.diagnosticUses).all fun use =>
      match use with
      | .copy ⟨_,#[]⟩ | .move ⟨_,#[]⟩ | .write ⟨_,#[]⟩ => true
      | _ => !use.mentions ptr
  f.body.basicBlocks.all fun b =>
    b.statements.all (fun st => plain (statementSite st.kind)) &&
    plain (terminatorSite b.terminator.kind)

def scalarHeader (f : Rust.MIR.Function) (b : BasicBlock) (n : Nat) (st : Statement) :
    Option (Nat × LocalId × LocalId × Place × TyId) := do
  let .Assign ⟨ptr,#[]⟩ (.Cast .BoxDerefTransmute ..) := st.kind | none
  guard (n > 0)
  let .raw _ elem ← f.body.locals[ptr]?.bind (f.types[·]?) | none
  let (m,tmp,p,ty) ← headerSource f b n ptr elem st
  guard (valueUsesOnly f ptr)
  return (m,tmp,ptr,p,ty)

def readHeader (m n : Nat) (ptr : LocalId) (p : Place) (ty : TyId) (b : BasicBlock) : BasicBlock :=
  let header := {p with projection := p.projection.push (.Field 0 ty)}
  let stmts := b.statements.modify m fun old => {old with kind := .Nop}
  {b with statements := stmts.modify n fun old =>
    {old with kind := .Assign ⟨ptr,#[]⟩ (.CopyForDeref header)}}

-- This traversal checks temporary liveness before activation planning.
-- A reservation and an ordinary borrow mention the same places.
def unusedBeforeActivation (f : Rust.MIR.Function) (temps : Array LocalId)
    : Option Unit := do
  -- Mentions, diagnostic operands and lifetime boundaries can be
  -- absent from the value trace. They also prevent elimination.
  let unused := fun (site : Site) =>
    !(site.uses ++ site.diagnosticUses).any fun use => temps.any (PlaceUse.mentions · use)
  guard (f.body.basicBlocks.all fun b =>
    b.statements.all (fun st => unused (statementSite st.kind)) &&
    unused (terminatorSite b.terminator.kind))
  unusedTemps (beforeActivation f) temps

/-- Delay header edits until every site has been traced on the original
    function. A payload read in one block may find its header in another. -/
structure Header where
  bb : BasicBlockId
  first : Nat
  second : Nat
  tmp : LocalId
  ptr : LocalId
  owner : Place
  ty : TyId

abbrev Restore := StateM (Array Header)
abbrev Rewrite := Place → Restore Place

def restore (f : Rust.MIR.Function) (fuel bb n : Nat) : Rewrite := fun place => do
  let ⟨ptr,path⟩ := place
  let .Deref :: fields := path.toList | return place
  unless fields.all (· matches .Field .. | .Downcast .. | .ConstantIndex .. | .Subslice ..) do
    return place
  let some (.raw _ elem) := f.body.locals[ptr]?.bind (f.types[·]?) | return place
  let some (parent,m,tmp,p,headerTy,second) := pointerOrigin f ptr elem fuel bb n | return place
  let some p := originalOwner f fuel (f.body.locals.size + 1) parent m p | return place
  modify (·.push ⟨parent,m,second,tmp,ptr,p,headerTy⟩)
  return {p with projection := p.projection ++ path}

def operand (go : Rewrite) : Operand → Restore Operand
  | .Copy p => return .Copy (← go p)
  | .Move p => return .Move (← go p)
  | op => return op

def value (go : Rewrite) : Rvalue → Restore Rvalue
  | .Use x mode => return .Use (← operand go x) mode
  | .Ref r k p => return .Ref r k (← go p)
  | .RawPtr k p => return .RawPtr k (← go p)
  | .Discriminant p => return .Discriminant (← go p)
  | .BinaryOp op x y => return .BinaryOp op (← operand go x) (← operand go y)
  | .UnaryOp op x => return .UnaryOp op (← operand go x)
  | .Aggregate k ops => return .Aggregate k (← ops.mapM (operand go))
  | .Cast k x t => return .Cast k (← operand go x) t
  | .Repeat x n => return .Repeat (← operand go x) n
  | v => return v

def diagnostic (go : Rewrite) : AssertKind → Restore AssertKind
  | .BoundsCheck x y => return .BoundsCheck (← operand go x) (← operand go y)
  | .Overflow op x y => return .Overflow op (← operand go x) (← operand go y)
  | .OverflowNeg x => return .OverflowNeg (← operand go x)
  | .DivisionByZero x => return .DivisionByZero (← operand go x)
  | .RemainderByZero x => return .RemainderByZero (← operand go x)
  | .InvalidEnumConstruction x => return .InvalidEnumConstruction (← operand go x)
  | .MisalignedPointerDereference x y =>
      return .MisalignedPointerDereference (← operand go x) (← operand go y)
  | k => return k

def terminator (go : Rewrite) : TerminatorKind → Restore TerminatorKind
  | .SwitchInt x targets => return .SwitchInt (← operand go x) targets
  | .Assert x v k target unwind => return .Assert (← operand go x) v (← diagnostic go k) target unwind
  | .Drop p target unwind replace next => return .Drop (← go p) target unwind replace next
  | .Call fn args dst target unwind src span => do
      let args ← args.mapM fun arg => return {arg with operand := ← operand go arg.operand}
      -- Returning from a call can change the owner before the result
      -- is written. Keep the original destination in that case.
      return .Call (← operand go fn) args dst target unwind src span
  | k => return k

def block (f : Rust.MIR.Function) (fuel bb : Nat) (b : BasicBlock) : Restore BasicBlock := do
  let mut statements := #[]
  for st in b.statements, n in [:b.statements.size] do
    if let some (m,tmp,ptr,p,ty) := scalarHeader f b n st then
      modify (·.push ⟨bb,m,n,tmp,ptr,p,ty⟩)
    let .Assign dst v := st.kind | statements := statements.push st; continue
    let go := restore f fuel bb n
    let rhs ← value go v
    statements := statements.push {st with kind := .Assign (← go dst) rhs}
  let kind ← terminator (restore f fuel bb statements.size) b.terminator.kind
  return {b with statements, terminator := {b.terminator with kind}}

end BoxBorrow

-- Keep the blocks, pointer checks and statement keys. Read just the
-- Box header into the pointer register and describe the payload access
-- through the original receiver. The erased Box temporary must have
-- no other uses, including diagnostics.
def restoreBoxBorrows (f : Rust.MIR.Function) : Rust.MIR.Function := Id.run do
  -- Every restored header originates in boxCopy, including those
  -- reached through pointerOrigin. Skip the search when no block
  -- has the required cast.
  unless f.body.basicBlocks.toList.any (fun b => b.statements.toList.any fun st =>
      st.kind matches .Assign ⟨_,#[]⟩ (.Cast .BoxDerefTransmute ..)) do return f
  let fuel := (f.body.basicBlocks.toList.map fun b => b.statements.size + 1).sum
  let mut headers := #[]
  let mut blocks := #[]
  for (b,bb) in f.body.basicBlocks.toList.zipIdx do
    let (out,next) := BoxBorrow.block f fuel bb b headers
    blocks := blocks.push out
    headers := next
  if headers.isEmpty then return f
  for h in headers do
    blocks := blocks.modify h.bb (BoxBorrow.readHeader h.first h.second h.ptr h.owner h.ty)
  let restored := {f with body := {f.body with basicBlocks := blocks}}
  return if (BoxBorrow.unusedBeforeActivation restored (headers.map (·.tmp))).isSome
    then restored else f

-- Keep the body traversal out of elaborator conversion on symbolic MIR.
@[irreducible]
def BoxBorrow.borrowsRestoredRoot (f : Rust.MIR.Function) (ty : TyId) : Bool :=
  borrowsRoot (restoreBoxBorrows f) ty

end Rust.Translation.Projection
