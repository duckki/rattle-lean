-- Local: Finite distinctions between slice indices for the Rust borrow projection.
module

public import Rust.Translation.Projection.Box
public import Rust.Logic.BorrowSafety.Indices

@[expose] public section
namespace Rust.Translation
open Miri.MIR Borrow Borrow.Places Projection

-- The default projection keeps every index under the same loan path.
-- A pattern distinguishes a prefix and suffix using rustc's minimum length.
-- For stable usize locals use actual values at MIR local numbers.
-- Slices need only their equality classes. Arrays already have one
-- component per concrete index. Cover every possible selection.
inductive SliceIndices where
  | whole
  | pattern (front back : Nat)
  | stable (values : List (LocalId × Nat))
  /-- A single orientation for named positions. Reference-bearing
      components split only at a checked stationary input. -/
  | positions (fromEnd : Bool) (capacity : Nat)
  /-- Distinguish both ends, grouping all other elements together. -/
  | ends (front back : Nat)

namespace SliceIndices

def values (xs : List (LocalId × Nat)) := (xs.map Prod.snd).eraseDups

def components : SliceIndices → SliceIndices
  | .positions .. | .ends .. => .whole
  | plan => plan

def elements : SliceIndices → SliceIndices
  | .positions false n => .pattern n 0
  | .positions true n => .pattern 0 n
  | plan => plan

def count : SliceIndices → Nat
  | .whole => 0
  | .pattern front back => front + back
  | .stable xs => (values xs).length
  | .positions _ n => n
  | .ends front back => front + back + 1

/-- A subslice can share the residual path only if it excludes
    every position named from the selected end of the sequence. -/
def residual (back : Bool) (count lo hi : Nat) : Bool :=
  decide (count ≤ if back then hi else lo)

def constant (plan : SliceIndices) (offset minimum : Nat) (fromEnd : Bool)
    : Option Nat := do
  let .pattern front back := plan | none
  -- Indices counted from one end are comparable for every length
  -- at which they both exist. Opposite ends also need separation.
  guard (front = 0 ∨ back = 0 ∨ front + back ≤ minimum)
  if fromEnd then
    guard (0 < offset ∧ offset ≤ back ∧ offset ≤ minimum)
    return front + (offset - 1)
  guard (offset < front ∧ offset < minimum)
  return offset

def dynamic (plan : SliceIndices) (i : LocalId) : Option Nat := do
  let .stable xs := plan | none
  let value ← xs.lookup i
  return (values xs).idxOf value

-- For xs[0], rustc may initialize a usize temporary in the entry block.
-- Verify its literal before any use. Mask just that write in the input
-- to checkPlaces, keeping all events in the actual projection.
def withoutInitializer (f : Rust.MIR.Function) (i value : Nat)
    : Option Rust.MIR.Function := do
  let entry ← f.body.basicBlocks[0]?
  let unused : Visitor Unit :=
    fun p _ => do
      guard (p.localId != i && !p.projection.contains (.Index i))
      return []
  for st in entry.statements, j in [:entry.statements.size] do
    if let .Assign ⟨k,#[]⟩ (.Use (.Constant ⟨_,_,.Val (.Scalar (.Int n 8)) ty⟩) _) :=
        st.kind then
      if k == i then
        guard (n == value && n < 2 ^ 64 && f.body.locals[i]? == some ty)
        let statements := entry.statements.set! j {st with kind := .Nop}
        let blocks := f.body.basicBlocks.set! 0 {entry with statements}
        return {f with body := {f.body with basicBlocks := blocks}}
    let _ ← readAt f unused (j + 1) st.kind
  none

/-- Carry a proven pattern length through a straight-line sequence
    of local assignments. There are no indirect writes, calls, storage
    changes or replacements of the reference in this sequence. -/
def preservesHeader (holder : LocalId) : StatementKind → Bool
  | .Nop => true
  | .Assign ⟨i,#[]⟩ value =>
    i != holder && !(rvalueUses value).any fun
      | .move p => p.localId == holder && p.projection.isEmpty
      | _ => false
  | _ => false

/-- A reference formed on every incoming path can witness a larger
    minimum length than the immediate test. Only an actual evaluated
    borrow of the same slice can serve as the witness. -/
def inheritedLength (f : Rust.MIR.Function) (bb : BasicBlockId) (holder : LocalId) : Option Nat := do
  let current ← f.body.basicBlocks[bb]?
  guard (current.statements.all fun st => preservesHeader holder st.kind)
  let prior ← f.body.basicBlocks[← BoxBorrow.solePredecessor f bb]?
  match prior.terminator.kind with
  | .Goto .. => pure ()
  | .SwitchInt op _ => guard (!(operandUses op).any (·.mentions holder))
  | _ => none
  let mut minimum := 0
  for st in prior.statements do
    if !preservesHeader holder st.kind then
      minimum := 0
      continue
    if let .Assign _ (.Ref _ kind ⟨base,#[.Deref,.ConstantIndex i m side]⟩) := st.kind then
      if base == holder && (kind matches .Mut _ | .Shared) && MIR.validIndex i m side none then
        minimum := max minimum m
  return minimum

/-- Check every access before using two-sided slots. Arbitrary index
    registers and subslices still need a grouping that can cover all
    their aliases. Include cleanup and outcome rows in the check. -/
def validateEnds (front back : Nat) (src : Rust.MIR.Function) : Option Unit := do
  let f := src.calls
  for bb in [:3 * f.body.basicBlocks.size] do
    let some (parent,_) := sourceBlock f bb | continue
    let check : Visitor Unit := fun p _ => do
      for step in p.projection do
        match step with
        | .ConstantIndex i m side =>
          guard (p.projection[0]? == some .Deref && p.projection[1]? == some step &&
            (p.projection.toList.drop 2).all (· matches .Field .. | .Downcast ..))
          let .ref _ t ← src.types[← src.body.locals[p.localId]?]? | none
          guard ((src.types[t]? matches some (.slice _)) && MIR.validIndex i m side none)
          unless Slice.fixed front back i m side do
            guard (Slice.fixed front back i (← inheritedLength src parent p.localId) side)
        | .Index _ | .Subslice .. => none
        | _ => pure ()
      return []
    let _ ← projectBlock true f check bb src.body

-- A write or an escaping address could change an index across a back
-- edge. Arguments get their values from the caller, temporaries from MIR.
def validate (plan : SliceIndices) (f : Rust.MIR.Function) : Option Unit := do
  if let .ends front back := plan then return ← validateEnds front back f
  let .stable xs := plan | return ()
  let ids := xs.map Prod.fst
  guard ids.Nodup
  let mut checked := f
  for (i,value) in xs do
    guard (0 < i)
    let .int .usize ← f.types[← f.body.locals[i]?]? | none
    if i > f.body.argumentCount then
      checked ← withoutInitializer checked i value
  let check : Visitor Unit :=
    fun p a => do
      guard (!ids.contains p.localId || a == .copy || a == .inspect)
      return []
  checkPlaces checked check

end SliceIndices
end Rust.Translation
