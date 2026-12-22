-- Local: Project rustc's Reborrow and CoerceShared into loans for one-reference ADTs.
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
def expandReborrows (f : Rust.MIR.Function) : Except String Rust.MIR.Function := do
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

end Rust.MIR.Function
