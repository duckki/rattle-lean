-- Local: Slice index identity, disjoint loans and reference updates in the borrow projection.
module

public import Rust.Proofs.BorrowSafety.Places
public import Rust.Translation.Projection.Routes

@[expose] public section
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
