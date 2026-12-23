-- Local: Restore wrapper and reference-cell reborrows in the borrow projection.
module

public import Rust.Translation.MIR

@[expose] public section
namespace Rust.MIR.Function
open Miri.MIR

-- A wrapper with a single &mut T can be reborrowed fieldwise. Both
-- wrappers must contain exactly one thin reference to the same type.
-- Trait selection and lifetime erasure have already happened in rustc.
def wrapper (f : Rust.MIR.Function) (t : TyId)
    : Except String (TyId × Mutability × TyId) := do
  let some (.aggregate (.adt _ [1]) [field]) := f.types[t]?
  | throw "expected a single-field reborrow wrapper"
  let some (.ref mode elem) := f.types[field]? | throw "expected a reference field"
  let some ty := f.types[elem]? | throw "missing reborrow pointee"
  if ty matches .slice _ then throw "unsized wrapper reborrow"
  return (field,mode,elem)

/-- Expand an implicit wrapper reborrow into a borrow of the pointee
    and a move of that new reference into a constructor. Keep original
    local and block IDs. Appended temporaries, statement keys and
    event offsets belong only to the borrow projection. -/
def expandWrappers (f : Rust.MIR.Function) : Except String Rust.MIR.Function := do
  unless f.body.basicBlocks.toList.any
          (fun b =>
            b.statements.toList.any (fun s => s.kind matches .Assign _ (.Reborrow ..))) do
    return f
  let mut locals := f.body.locals
  let mut blocks := #[]
  for b in f.body.basicBlocks do
    let mut code := #[]
    for st in b.statements do
      let .Assign dest (.Reborrow target mode p) := st.kind
      | code := code.push st; continue
      unless p.projection.isEmpty
              && dest.projection.isEmpty
              && p.localId != dest.localId
              && f.body.locals[dest.localId]? == some target do
        throw "expected distinct whole locals for wrapper reborrow"
      let some src := f.body.locals[p.localId]? | throw "missing wrapper local"
      let (field,Mutability.Mut,elem) ← wrapper f src
      | throw "expected a mutable reference field"
      let (result,m,e) ← wrapper f target
      unless mode == m && elem == e && (mode == .Not || src == target) do
        throw "incompatible reborrow wrapper"
      let place : Place := ⟨p.localId,#[.Field 0 field,.Deref]⟩
      let temp : Place := ⟨locals.size,#[]⟩
      locals := locals.push result
      let kind := if mode == .Mut then BorrowKind.Mut .Default else .Shared
      code := code.push {st with kind := .Assign temp (.Ref .Erased kind place)}
      -- Aggregate layout is selected by the destination's type index.
      let ctor := AggregateKind.Adt target 0 #[] none none
      code := code.push {st with kind := .Assign dest (.Aggregate ctor #[.Move temp])}
    blocks := blocks.push {b with statements := code}
  return {f with body := {f.body with locals := locals,basicBlocks := blocks}}

-- A Copy of &mut &T at mem::swap is a temporary exclusive borrow,
-- not permission to duplicate the receiver. A nested swap may already
-- have two pointer temporaries in the immediately preceding statements.
def swapCell (f : Rust.MIR.Function) (b : BasicBlock) : Option TyId := do
  let .Call (.Constant ⟨_,_,.Val .ZeroSized ty⟩) args _ (some _) .. := b.terminator.kind |
    none
  guard (f.types[ty]? == some (.fnDef (.memory "mem_swap")))
  let #[⟨_,.Copy ⟨i,#[]⟩⟩,⟨_,.Copy ⟨j,#[]⟩⟩] := args | none
  let t ← f.body.locals[i]?
  guard (f.body.locals[j]? == some t)
  let .ref .Mut e ← f.types[t]? | none
  guard (f.types[e]? matches some (.ref ..))
  return t

def swapTemp (f : Rust.MIR.Function) (t : TyId) (i : LocalId) (st : Statement)
    : Option Statement := do
  let .Assign ⟨tmp,#[]⟩ (.Use (.Copy ⟨owner,#[.Deref]⟩) .No) := st.kind | none
  guard (tmp == i && i > f.body.argumentCount)
  let .ref .Mut e ← f.types[← f.body.locals[owner]?]? | none
  guard (e == t)
  let value := Rvalue.Ref .Erased (.Mut .Default) ⟨owner,#[.Deref,.Deref]⟩
  return {st with kind := .Assign ⟨i,#[]⟩ value}

-- Only the access graph gets appended temporaries. Swap borrows both
-- receivers. For other calls, source evidence names each implicit
-- reborrow erased to a copy of a mutable reference in optimized MIR.
def expandReborrows (f : Rust.MIR.Function) (calls : List (BasicBlockId × Nat) := [])
    : Except String Rust.MIR.Function := do
  let f ← f.expandWrappers
  if calls.isEmpty && !f.types.toList.any (· matches .fnDef (.memory "mem_swap")) then
    return f
  let mut locals := f.body.locals
  let mut blocks := #[]
  let mut restored := 0
  for (b,bb) in f.body.basicBlocks.toList.zipIdx do
    let swap := f.swapCell b
    if swap.isNone && !calls.any (·.1 == bb) then
      blocks := blocks.push b
      continue
    let .Call fn args dst target unwind src span := b.terminator.kind
    | throw "expected a call for a receiver reborrow"
    let mut code := b.statements
    let mut ops := #[]
    for (arg,n) in args.toList.zipIdx do
      if swap.isNone then
        unless calls.contains (bb,n) do
          ops := ops.push arg
          continue
        restored := restored + 1
      let .Copy ⟨i,#[]⟩ := arg.operand | throw "expected a copied receiver"
      let some t := f.body.locals[i]? | throw "missing receiver"
      let some (.ref .Mut _) := f.types[t]? | throw "expected a mutable reference"
      if swap.isSome then
        let pos := b.statements.size - 2 + n
        if let some st := b.statements[pos]?.bind (f.swapTemp t i) then
          code := code.set! pos st
          ops := ops.push {arg with operand := .Move ⟨i,#[]⟩}
          continue
      let temp : Place := ⟨locals.size,#[]⟩
      locals := locals.push t
      let value := Rvalue.Ref .Erased (.Mut .Default) ⟨i,#[.Deref]⟩
      code := code.push ⟨b.terminator.sourceInfo,.Assign temp value⟩
      ops := ops.push {arg with operand := .Move temp}
    let kind := TerminatorKind.Call fn ops dst target unwind src span
    blocks :=
      blocks.push {b with statements := code, terminator := {b.terminator with kind}}
  unless restored == calls.length do
    throw "duplicate, redundant or missing call reborrow"
  return {f with body := {f.body with locals,basicBlocks := blocks}}

end Rust.MIR.Function
