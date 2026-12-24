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

def boxCopy (f : Rust.MIR.Function) (ptr : LocalId) (elem : TyId) (st : Statement)
    (before : Statement)
    : Option (LocalId × Place × TyId) := do
  let .Assign ⟨i,#[]⟩ (.Cast .BoxDerefTransmute (.Copy ⟨tmp,#[.Field 0 header]⟩) ty) :=
    st.kind | none
  let .Assign ⟨j,#[]⟩ (.Use (.Copy p) .No) := before.kind | none
  let ⟨owner,#[.Deref]⟩ := p | none
  guard
    (i == ptr && j == tmp && tmp > f.body.argumentCount && ty == (← f.body.locals[ptr]?))
  let .ref _ box ← f.types[← f.body.locals[owner]?]? | none
  guard (f.body.locals[tmp]? == some box && f.types[box]? == some (.boxed elem))
  return (tmp,p,header)

def pointerOrigin (f : Rust.MIR.Function) (ptr : LocalId) (elem : TyId)
    : Nat → BasicBlockId → Nat → Option (BasicBlockId × Nat × LocalId × Place × TyId)
  | 0, _, _ => none
  | fuel + 1, bb, n => do
      if n = 0 then
        let pred ← predecessor f bb
        let block ← f.body.basicBlocks[pred]?
        pointerOrigin f ptr elem fuel pred block.statements.size
      else
        let block ← f.body.basicBlocks[bb]?
        let st ← block.statements[n - 1]?
        if let some (tmp,p,header) :=
            block.statements[n - 2]?.bind (boxCopy f ptr elem st) then
          guard (n ≥ 2)
          return (bb,n - 2,tmp,p,header)
        guard (checkStatement f ptr st.kind)
        pointerOrigin f ptr elem fuel bb (n - 1)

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
              && (b.statements[n - 1]?.bind (boxCopy f ptr elem st)).isSome
          | _ => false

-- This traversal checks temporary liveness before activation planning.
-- A reservation and an ordinary borrow mention the same places.
def unusedBeforeActivation (f : Rust.MIR.Function) (temps : Array LocalId)
    : Option Unit :=
  let blocks :=
    f.body.basicBlocks.map
      fun b =>
        {
          b with
            statements :=
              b.statements.map
                fun st =>
                  match st.kind with
                  | .Assign d (.Ref r (.Mut .TwoPhaseBorrow) p) =>
                      {st with kind := .Assign d (.Ref r (.Mut .Default) p)}
                  | _ => st
        }
  unusedTemps {f with body := {f.body with basicBlocks := blocks}} temps

end BoxBorrow

-- Keep the blocks, pointer checks and statement keys. Read just the
-- Box header into the pointer register and describe the payload access
-- through the original receiver. The erased Box temporary
-- must have no other uses.
def restoreBoxBorrows (f : Rust.MIR.Function) : Rust.MIR.Function :=
  Id.run do
    let fuel := (f.body.basicBlocks.map fun b => b.statements.size + 1).toList.sum
    let mut blocks := f.body.basicBlocks
    let mut erased := #[]
    for b in f.body.basicBlocks, bb in [:f.body.basicBlocks.size] do
      for st in b.statements, n in [:b.statements.size] do
        let some (⟨ptr,path⟩,rewrite) :=
          (match st.kind with
            | .Assign dst (.Ref r k place) =>
                some (place, fun p => StatementKind.Assign dst (.Ref r k p))
            | .Assign dst (.Use (.Copy place) mode) =>
                some (place, fun p => StatementKind.Assign dst (.Use (.Copy p) mode))
            | .Assign place value =>
                some (place, fun p => StatementKind.Assign p value)
            | _ => none)
        | continue
        let .Deref :: fields := path.toList | continue
        unless fields.all (· matches .Field .. | .Downcast ..) do
          continue
        let some (.raw _ elem) := f.body.locals[ptr]?.bind (f.types[·]?) | continue
        let some (parent,m,tmp,p,headerTy) := BoxBorrow.pointerOrigin f ptr elem fuel bb n
        | continue
        erased := erased.push tmp
        let header := {p with projection := p.projection.push (.Field 0 headerTy)}
        blocks :=
          blocks.modify parent
            fun b =>
              {
                b with
                  statements :=
                    (b.statements.modify m fun old => {old with kind := .Nop}).modify
                      (m + 1)
                      fun old =>
                        {old with kind := .Assign ⟨ptr,#[]⟩ (.CopyForDeref header)}
              }
        let payload := {p with projection := p.projection ++ path}
        let restored := {st with kind := rewrite payload}
        blocks :=
          blocks.modify bb
            fun b =>
              {b with statements := b.statements.set! n restored}
    if erased.isEmpty then return f
    let restored := {f with body := {f.body with basicBlocks := blocks}}
    return  if (BoxBorrow.unusedBeforeActivation restored erased).isSome then
              restored
            else
              f

-- Keep the body traversal out of elaborator conversion on symbolic MIR.
@[irreducible]
def BoxBorrow.borrowsRestoredRoot (f : Rust.MIR.Function) (ty : TyId) : Bool :=
  borrowsRoot (restoreBoxBorrows f) ty

end Rust.Translation.Projection
