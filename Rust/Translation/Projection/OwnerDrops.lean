-- Local: Keep the destruction of hidden owner components explicit.
module

public import Rust.Translation.Projection.Singletons

@[expose] public section
namespace Rust.Translation.Import
open Miri.MIR

/-- An erased allocator has no field address in the pointer representation.
    Pass the remaining owner handle to an external destructor instead.
    The provider drops only the allocator. It must preserve the allocation
    identity established by construction and retained through any prior
    release. It must never free the payload a second time.

    Both projections consume the *whole* handle. This requires all its
    loans and initialization checks, and prevents subsequent reuse. Do
    not fold a replacement, an indirect owner or a payload with loans. -/
def ownerDrops (m : Rust.MIR.Function) : Rust.MIR.Function := Id.run do
  unless m.types.any (· matches .borrowAllocated ..) do return m
  if m.types.back? matches some (.repeatLengths _) then return m
  let some unit := m.types.findIdx? (· == .unit) | return m
  let mut types := m.types
  let mut blocks := m.body.basicBlocks
  let mut locals := m.body.locals
  for b in m.body.basicBlocks, j in [:m.body.basicBlocks.size] do
    let .Drop ⟨i,#[.Field 1 a]⟩ next unwind false none := b.terminator.kind | continue
    let some (.borrowAllocated e allocator) := m.body.locals[i]?.bind (m.types[·]?) | continue
    unless i != 0 && a == allocator && (shape m m.types.size e).any List.isEmpty do continue
    let info := b.terminator.sourceInfo
    let slot := types.size
    let dest := locals.size
    let fn := Operand.Constant ⟨info.span,none,.Val .ZeroSized slot⟩
    let arg : SpannedOperand := ⟨info.span,.Move ⟨i,#[]⟩⟩
    let call := TerminatorKind.Call fn #[arg] ⟨dest,#[]⟩ (some next) unwind .Misc info.span
    blocks := blocks.set! j {b with terminator := ⟨info,call⟩}
    types := types.push (.fnDef (.direct j []))
    locals := locals.push unit
  return {m with types,body := {m.body with locals,basicBlocks := blocks}}

/-- The provider is local to one original drop site. Recover its
    signature only for a checked replacement of that exact terminator.
    A normal function definition index never identifies this import. -/
def OpenItem.allocatorSites (item : OpenItem) (m : Rust.MIR.Function) :
    List (Nat × Nat × TyId × TyId) := Id.run do
  if m.types.size ≤ item.types.size then return []
  return (List.range item.body.basicBlocks.size).filterMap fun j => do
    let b ← item.body.basicBlocks[j]?
    let .Drop ⟨i,#[.Field 1 a]⟩ next unwind false none := b.terminator.kind | none
    let ty ← m.body.locals[i]?
    let .borrowAllocated _ allocator ← m.types[ty]? | none
    let actual ← m.body.basicBlocks[j]?
    let .Call (.Constant ⟨_,_,.Val .ZeroSized slot⟩) #[⟨_,.Move ⟨owner,#[]⟩⟩]
        ⟨dst,#[]⟩ (some target) exit .Misc _ := actual.terminator.kind | none
    guard (slot ≥ item.types.size && m.types[slot]? == some (.fnDef (.direct j [])) &&
      a == allocator && i == owner && target == next && exit == unwind &&
      dst ≥ item.body.locals.size && m.body.locals[dst]?.bind (m.types[·]?) == some .unit)
    return (slot,j,ty,a)

end Rust.Translation.Import
