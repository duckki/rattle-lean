-- Local: Slice index identity, disjoint loans and reference updates in the borrow projection.
module

public import Rust.Logic.BorrowSafety.Indices
public import Rust.Proofs.BorrowSafety.Places
public import Rust.Translation.Projection.Routes

@[expose] public section
namespace Rust.Borrow.Slice

theorem slot_eq {front back i m n : Nat} {side : Bool}
    (ok : fixed front back i m side) (bound : m ≤ n)
    (valid : if side then 0 < i ∧ i ≤ n else i < n) :
    slot front back n (if side then n-i else i) = position front back i side := by
  cases side <;> simp [slot,position,fixed] at ok valid ⊢ <;> split <;> omega

/-- Coincident addresses cannot be assigned disjoint loans, even
    when the offsets use opposite directions and different bounds. -/
theorem coincident {front back i j m k n : Nat} {a b : Bool}
    (u : fixed front back i m a) (v : fixed front back j k b)
    (p : m ≤ n) (q : k ≤ n)
    (x : if a then 0 < i ∧ i ≤ n else i < n)
    (y : if b then 0 < j ∧ j ≤ n else j < n)
    (same : (if a then n-i else i) = (if b then n-j else j)) :
    position front back i a = position front back j b := by
  rw [← slot_eq u p x,← slot_eq v q y,same]

end Rust.Borrow.Slice

namespace Rust.Translation.SliceIndices
open Borrow Borrow.Places Borrow.Flow

private theorem member {xs : List (Nat × Nat)} {i x : Nat} (h : xs.lookup i = some x)
    : x ∈ values xs := by
  obtain ⟨u,v,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp [values]

/-- Different index registers may hold the same value. The projection
    distinguishes their slots exactly when the values are different. -/
theorem dynamic_eq_iff {xs : List (Nat × Nat)} {i j x y : Nat}
    (a : xs.lookup i = some x) (b : xs.lookup j = some y)
    : (stable xs).dynamic i = (stable xs).dynamic j ↔ x = y := by
  simp [dynamic,a,b]
  refine ⟨fun eq => ?_,by rintro rfl; rfl⟩
  have left := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (member a))
  have right := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (member b))
  have get : (values xs)[(values xs).idxOf x]? = some x :=
    List.getElem?_eq_some_iff.mpr ⟨_,left⟩
  rw [eq] at get
  exact Option.some.inj (get.symm.trans (List.getElem?_eq_some_iff.mpr ⟨_,right⟩))

theorem dynamic_bound {xs : List (Nat × Nat)} {i k : Nat}
    (a : (stable xs).dynamic i = some k)
    : k < (stable xs).count := by
  unfold dynamic at a
  obtain ⟨x,h,v⟩ := Option.bind_eq_some_iff.mp a
  cases Option.some.inj v
  exact List.idxOf_lt_length_iff.mpr (member h)

/-- A front index and a back index must be disjoint for every length
    permitted by the MIR pattern, including the minimum length. -/
theorem pattern_apart {front back i j mi mj n a b : Nat}
    (left : (pattern front back).constant i mi false = some a)
    (right : (pattern front back).constant j mj true = some b)
    (len : mi ≤ n)
    : i ≠ n - j ∧ a ≠ b := by
  simp [constant,guard] at left right
  split at left <;> simp [failure] at left
  split at left <;> simp at left
  split at right <;> simp [failure] at right
  split at right <;> simp at right
  omega

theorem constant_position {front back i mi n a : Nat} {e : Bool}
    (selected : (pattern front back).constant i mi e = some a) (len : mi ≤ n) :
    if e then 0 < i ∧ i ≤ back ∧ i ≤ n ∧ a = front + (i - 1)
    else i < front ∧ i < n ∧ a = i := by
  cases e <;> simp [constant,guard] at selected ⊢ <;>
    split at selected <;> simp [failure] at selected <;>
    split at selected <;> simp at selected <;> omega

/-- Every point within the residual interval is distinct from each
    named position, for all lengths satisfying the point's own test. -/
theorem residual_apart {back side : Bool} {count i m a lo hi j n : Nat}
    (part : residual back count lo hi)
    (selected : (positions back count).elements.constant i m side = some a)
    (bound : m ≤ n) (left : lo ≤ j) (right : j + hi < n) :
    (if side then n-i else i) ≠ j := by
  cases back <;> cases side <;> simp [residual,elements] at part selected ⊢ <;>
    have facts := constant_position selected bound <;> simp at facts <;> omega

/-- The source slots agree exactly when the two indices select the
    same element. The minimum lengths may come from different tests. -/
theorem constant_eq_iff {front back i j mi mj n a b : Nat} {e f : Bool}
    (left : (pattern front back).constant i mi e = some a)
    (right : (pattern front back).constant j mj f = some b)
    (li : mi ≤ n) (lj : mj ≤ n) :
    a = b ↔ (if e then n - i else i) = (if f then n - j else j) := by
  have ha := constant_position left li
  have hb := constant_position right lj
  cases e <;> cases f <;> simp at ha hb ⊢
  · omega
  · have apart := pattern_apart left right li
    omega
  · have apart := pattern_apart right left lj
    omega
  · omega

private theorem codes {i j : Nat} (p q : Path)
    (h
      : (List.replicate i Rattle.Typing.Side.right ++ .left :: p)
        <+: (List.replicate j Rattle.Typing.Side.right ++ .left :: q))
    : i = j := by
  induction i generalizing j with
  | zero => cases j <;> simp_all [List.replicate_succ,List.cons_prefix_cons]
  | succ i ih =>
      cases j with
      | zero => simp [List.replicate_succ,List.cons_prefix_cons] at h
      | succ j =>
          simp only [List.replicate_succ,List.cons_append,List.prefix_cons_inj] at h
          exact congrArg Nat.succ (ih h)

theorem disjoint {i j : Nat} (ne : i ≠ j) (pre p q : Path)
    : ¬ (pre ++ elementSlot i ++ p) <+: (pre ++ elementSlot j ++ q) := by
  simp only [List.append_assoc,List.prefix_append_right_inj,elementSlot,field,
    List.cons_append,List.prefix_cons_inj,List.nil_append]
  exact fun h => ne (codes p q h)

/-- A second exclusive borrow of another element is permitted even
    while the first is live. Repeating the same index is forbidden. -/
theorem lend_iff (i j k l : Nat) (pre : Path)
    : Allowed (advance (fun _ => available) ⟨pre ++ elementSlot i,.lend k⟩)
        ⟨pre ++ elementSlot j,.lend l⟩
      ↔ i ≠ j := by
  constructor
  · rintro ok rfl
    have bad := (ok.2 []).2
    simp [advance,CanWrite] at bad
  · intro ne
    apply allowed_apart
    · simpa using disjoint ne pre [] []
    · simpa using disjoint ne.symm pre [] []

end Rust.Translation.SliceIndices
