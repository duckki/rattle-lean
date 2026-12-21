-- Local: Lean regression checks for Rattle evaluation.
-- Resource-sensitive checks. Keep the huge shapes in kernel reductions only.
import Checks.M
import Logic.Semantics.Language.Layouts

namespace Tests.Checks.Evaluation
open Rattle Rattle.AnTT Rattle.Language Tests.Language.Layouts

-- At runtime array_shape constructs the list even for a size-only query.
theorem field_count (l : Layout) (n start : Nat) : (elements l start n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp only [elements, List.length_cons, ih]

-- Kernel projections do not need that list. Check the 32-bit target too.
example : measure narrow (.array (.int .u8) (2 ^ 31 - 1)) = some (2 ^ 31 - 1, 1) := by rfl
example : measure narrow (.array (.int .u8) (2 ^ 31)) = none := by rfl
example : measure x86_64 (.array (.int .u64) (2 ^ 60)) = none := by rfl
example : measure x86_64 (.simd (.int .u8) (2 ^ 63)) = none := by rfl

-- Inspect all the actual fields of bounded arrays and vectors. An absent
-- layout is a failure here, including on the 32-bit target.
def checkFields (t : Target) (vector : Bool) (n : Nat) : Bool :=
  Id.run do
    let ty := if vector then Ty.simd (.int .u32) n else Ty.array (.int .u32) n
    let align := if vector then 4 * n else 4
    unless measure t ty == some (4 * n, align) do
      return false
    let some c := concrete_type t [] ty | return false
    let some shape := shape_of (declarations t) c | return false
    let [fields] := shape.variants | return false
    unless fields.length == n do
      return false
    let mut offset := 0
    for field in fields do
      unless field.offset == offset && field.layout.size == 4 do
        return false
      offset := offset + 4
    return offset == shape.size

def layouts : Bool :=
  [x86_64, narrow].all
    fun t =>
      checkFields t false 0
      && [1, 2, 64, 1024, 8192].all
          fun n =>
            checkFields t false n && checkFields t true n

-- Compare a branching M with its seed transition, including both sides of
-- the production cache boundary. The uncached suffix is intentionally short.
def grow (n : Nat) : F Nat (fun _ => Bool) Nat :=
  ⟨n, fun b => if b then n + 3 else n + 1⟩

def checkPath (tree : M Nat (fun _ => Bool)) (steps : Nat) : Bool :=
  Id.run do
    let mut t := tree
    let mut expected := 0
    for i in [:steps] do
      let node := M.out t
      unless node.1 == expected do
        return false
      let b := i % 2 == 1
      t := node.2 b
      expected := expected + (if b then 3 else 1)
    return (M.out t).1 == expected

def cacheBoundary : Bool :=
  checkPath (M.corec grow 0) (65536 + 8)
  && [0, 1, 8, 32].all fun depth => checkPath (M.wrap (Cached.cache grow depth 0)) 40

def branchObservations : List Nat :=
  let root := M.corec grow 0
  let view := M.out (M.hold (M.out root))
  let left := M.out (view.2 false)
  let right := M.out (view.2 true)
  [
    view.1,
    left.1,
    right.1,
    (M.out (left.2 false)).1,
    (M.out (left.2 true)).1,
    (M.out (right.2 false)).1,
    (M.out (right.2 true)).1
  ]

#guard branchObservations == [0,1,3,2,4,4,6]
#guard layouts
#guard cacheBoundary

end Tests.Checks.Evaluation
