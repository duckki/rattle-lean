-- Local: Finite distinctions between slice indices for the Rust borrow projection.
module

public import Rust.Translation.Projection.Paths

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

namespace SliceIndices

def values (xs : List (LocalId × Nat)) := (xs.map Prod.snd).eraseDups

def count : SliceIndices → Nat
  | .whole => 0
  | .pattern front back => front + back
  | .stable xs => (values xs).length

def constant (plan : SliceIndices) (offset minimum : Nat) (fromEnd : Bool)
    : Option Nat := do
  let .pattern front back := plan | none
  guard (front + back ≤ minimum)
  if fromEnd then
    guard (0 < offset && offset ≤ back)
    return front + (offset - 1)
  guard (offset < front)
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

-- A write or an escaping address could change an index across a back
-- edge. Arguments get their values from the caller, temporaries from MIR.
def validate (plan : SliceIndices) (f : Rust.MIR.Function) : Option Unit := do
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
