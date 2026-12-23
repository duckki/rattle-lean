-- Local: The two strict Rattle subtractions emitted for a Rust slice index.
module

public import Rust.Proofs.Compatibility.References.Index
public import Rust.Typing.Storage.Slices

@[expose] public section
namespace Rust.References
open Rattle Rattle.Integers Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rattle.Assertions Rattle.Triples Rattle.Triples.State Rust.Proofs Rust.Storage

variable {D : Declarations} {F : Frame D} {l : Locals} {n i : Nat}

private theorem word_fits (t : Target)
    : fits (unsigned_word t) (.pos n) = true ↔ n < address_space t := by
  unfold unsigned_word address_space word_bytes
  generalize t.pointer_size = sz
  cases sz <;> simp [fits,min_value,max_value,is_signed,width,leb_ℤ,positive_part,
    negative_part,leb] <;> omega

private theorem sub_nat (n i : Nat) : ℤ.pos n -ℤ ℤ.pos i = difference n i := by
  cases i
  · simp [sub,neg_ℤ,negative,add,difference,leb]
  · rfl

private theorem strict_sub (t : Target) (bound : n < address_space t)
    : binary_value (.sub .strict) (.int (unsigned_word t) (.pos n))
        (.int (unsigned_word t) (.pos i))
      = if i ≤ n then some (.int (unsigned_word t) (.pos (n - i))) else none := by
  have eq : eqb_IntTy (unsigned_word t) (unsigned_word t) = true := by
    unfold unsigned_word; split <;> rfl
  rw [binary_value]
  simp only [is_shift,eq,Bool.or_true,Bool.cond_true,int_binary,int_result,Language.exact,
    sub_nat]
  by_cases h : i ≤ n
  · have fit := (word_fits (n := n-i) t).mpr (by omega)
    simp [difference,leb,h,fit,only_if]
  · have fail : fits (unsigned_word t) (.negsuc (i-Nat.succ n)) = false := by
      unfold unsigned_word
      split <;> simp [fits,min_value,is_signed,leb_ℤ,positive_part,negative_part,leb]
    simp [difference,leb,h,fail,only_if]

/-- A slice index passes both strict subtractions exactly when it is in range. -/
theorem slice_check_iff (t : Target) (bound : n < address_space t)
    : let val := fun k => Value.int (unsigned_word t) (.pos k)
      ((binary_value (.sub .strict) (val n) (val i)).bind
          fun rest => binary_value (.sub .strict) rest (val 1)).isSome
        = true
      ↔ i < n := by
  dsimp only
  rw [strict_sub t bound]
  split
  · rw [Option.bind_some,strict_sub t (by omega)]
    split <;> simp <;> omega
  · simp; omega

theorem word_typed (bound : n < address_space D.target)
    : HasType D (.scalar (.int (unsigned_word D.target)))
        (usize_value (context_for F) n) := by
  have eq : eqb_IntTy (unsigned_word D.target) (unsigned_word D.target) = true := by
    unfold unsigned_word; split <;> rfl
  refine ⟨rfl,?_⟩
  change ∃ xs, (int_layout D.target (unsigned_word D.target)).encode 0
    (.int (unsigned_word D.target) (.pos n)) = some xs
  simp [int_layout,eq,(word_fits D.target).mpr bound,only_if]

theorem word_bound
    (typed : HasType D (SliceAccess.word D) (usize_value (context_for F) n))
    : n < address_space D.target := by
  obtain ⟨_,_,enc⟩ := typed
  change only_if (eqb_IntTy (unsigned_word D.target) (unsigned_word D.target) &&
    fits (unsigned_word D.target) (.pos n)) _ = some _ at enc
  apply (word_fits D.target).mp
  cases h : fits (unsigned_word D.target) (.pos n) <;> simp [h,only_if] at enc ⊢

private theorem subtract {a : Operand} {x : Local} (lt : n < address_space D.target)
    (le : i ≤ n) (slot : local_type F x = some (.scalar (.int (unsigned_word D.target))))
    (length : l x = some (usize_value (context_for F) n))
    (index : Denotation.read (context_for F) l a = some (usize_value (context_for F) i))
    : (run_statement (context_for F) F.locals
        (.assign x (.binary (.sub .strict) .usize (.copy x) a)) l).raw.out.1
      = .ret
          (.normally (Denotation.update l x (usize_value (context_for F) (n - i)))) := by
  have read : read_as (context_for F) l .usize (.copy x) = some (usize_value (context_for F) n) := by
    rw [read_as,Denotation.read,length]
    obtain ⟨_,bytes,encode⟩ := word_typed (F := F) lt
    change only_if (is_some ((layout_for D (.scalar (.int (unsigned_word D.target)))).encode 0
      (usize_value (context_for F) n))) _ = _
    rw [encode]; rfl
  apply assign_value slot (word_typed (F := F) (n := n - i) (by omega)) _ (fun _ => rfl)
  have op : binary_value (.sub .strict) (usize_value (context_for F) n)
      (usize_value (context_for F) i) = some (usize_value (context_for F) (n-i)) :=
    (strict_sub D.target lt).trans (ite_eq_left le)
  simp [evaluate,read,index,op,binary_mode,gives_in]

/-- Run the actual length check with no effect on the other registers. -/
theorem checkIndex_run {C : Type} {L : Logic (space C)} {claim : Claim}
    {P : Pred C} {post : Flow → Pred C} {tail : Body} {count index : Local}
    (lt : n < address_space D.target) (bound : i < n)
    (slot : local_type F count = some (.scalar (.int (unsigned_word D.target))))
    (length : l count = some (usize_value (context_for F) n))
    (position : l index = some (usize_value (context_for F) i))
    (next
      : ∀ l',
          (∀ x, x ≠ count → l' x = l x)
          → Triple L claim P (run_body (context_for F) F.locals tail l') post)
    : Triple L claim P (run_body (context_for F) F.locals (checkIndex count index tail) l)
        post := by
  have first := subtract (a := .copy index) lt (Nat.le_of_lt bound) slot length position
  let mid := Denotation.update l count (usize_value (context_for F) (n-i))
  have len : mid count = some (usize_value (context_for F) (n-i)) := by
    simp [mid,Denotation.update,eqb]
  have one : Denotation.read (context_for F) mid (.constant .usize 1) =
      some (usize_value (context_for F) 1) := by
    have oneFit : 1 < address_space D.target := by
      unfold address_space word_bytes
      split <;> decide
    obtain ⟨_,bytes,encode⟩ := word_typed (F := F) oneFit
    have number : constant_value (.int (unsigned_word D.target)) 1 =
        some (usize_value (context_for F) 1) := by
      change constant_value (.int (unsigned_word D.target)) 1 =
        some (.int (unsigned_word D.target) (.pos 1))
      unfold unsigned_word; split <;> rfl
    change (constant_value (.int (unsigned_word D.target)) 1 >>= fun v =>
      only_if (has_type (context_for F) v .usize) v) = _
    rw [number]
    change only_if (is_some ((layout_for D (.scalar (.int (unsigned_word D.target)))).encode 0
      (usize_value (context_for F) 1))) _ = _
    rw [encode]; rfl
  have second := subtract (n := n-i) (i := 1) (by omega) (by omega) slot len one
  unfold mid at second
  rw [checkIndex,run_body]
  simp only [late_method,is_some,reserving,bind_return first,and_then]
  rw [run_body]
  simp only [late_method,is_some,reserving,bind_return second,and_then]
  exact next _ (fun x h => by simp [Denotation.update,eqb,h])

/-- The footprint rules out modular wraparound of the element address. -/
theorem locate_slice {p : Pointer} {c : Concrete} {ty : Ty} {cursor index : Local}
    (base : l cursor = some (.ptr p))
    (position : l index = some (usize_value (context_for F) i))
    (concreteTy : concrete (context_for F) ty = some c) (layout : HasLayout D c)
    (valid
      : HasType D (.scalar .non_null) (.ptr (offset_by p (i * (layout_for D c).size))))
    : Located F l (.further (.deref (.copy cursor) ty) (.copy index))
        (offset_by p (i * (layout_for D c).size)) c := by
  obtain ⟨_,_,enc⟩ := valid
  have address : p.address + i * (layout_for D c).size < address_space D.target := by
    change only_if (leb 1 _ && ltb _ _) _ = some _ at enc
    generalize h : (leb 1 (offset_by p (i * (layout_for D c).size)).address &&
      ltb (offset_by p (i * (layout_for D c).size)).address (256 ^ word_bytes D.target)) = test at enc
    cases test with
    | false => contradiction
    | true =>
        simpa [ltb,offset_by,Nat.blt_eq,address_space] using (Bool.and_eq_true_iff.mp h).2
  have word : as_word (context_for F) (usize_value (context_for F) i) = some (.pos i) := by
    change only_if (eqb_IntTy (unsigned_of (unsigned_word D.target))
      (unsigned_word D.target)) (ℤ.pos i) = some (.pos i)
    unfold unsigned_word; split <;> rfl
  refine ⟨?_,fun _ => rfl⟩
  intro k
  rw [with_place]
  simp only [Denotation.read,position,Language.bind,word,with_place,base,as_pointer,
    concreteTy,with_layout]
  change (match layout_of D c with | some lay => _ | none => _) = _
  unfold HasLayout at layout
  rw [layout]
  simp [moved_by,offset_by,context_for,Integers.mul,Integers.add,modulo,
    Nat.mod_eq_of_lt address]

end Rust.References
