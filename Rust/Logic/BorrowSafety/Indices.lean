-- Local: Finite loan paths for the two ends of a contiguous region.
module

@[expose] public section
namespace Rust.Borrow.Slice

/-- Distinguish a prefix, a suffix and one common slot for the interior.
    For short regions the prefix takes priority. -/
def slot (front back n i : Nat) : Nat :=
  if i < front then i else front + min (n - i - 1) back

/-- The slot proposed for a constant offset. Offsets from the end
    count the last element as one. -/
def position (front back offset : Nat) (fromEnd : Bool) : Nat :=
  if fromEnd then front + min (offset - 1) back
  else if offset < front then offset else front + back

/-- A lower bound on the length fixes a suffix offset if it excludes
    the prefix. A forward offset outside the prefix must exclude the
    suffix. Bounds on the index itself are checked separately. -/
def fixed (front back offset lower : Nat) (fromEnd : Bool) : Bool :=
  if fromEnd then decide (front + offset ≤ lower)
  else decide (offset < front ∨ offset + back < lower)

end Rust.Borrow.Slice
