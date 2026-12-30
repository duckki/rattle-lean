-- Local: Every rounded IEEE value fits its Rattle scalar layout.
module

public import Rust.Proofs.Coverage.Expressions

@[expose] public section
namespace Rust.Coverage.Floating
open Rattle Rattle.Ieee Rattle.Language Rattle.Denotation Rattle.Sep.Statements

/-- The exponential search has enough fuel to supply the interval
    required by the digit counter, including for zero. -/
private theorem climb_bound (n d j : Nat) (room : n ≤ j + d) :
    n < 2 ^ (2 ^ climb d (ltb n (2 ^ (2 ^ j))) j n) := by
  induction d generalizing j with
  | zero =>
    rw [climb]
    have h : j < 2 ^ j := Nat.lt_two_pow_self
    have k : 2 ^ j < 2 ^ (2 ^ j) := Nat.lt_two_pow_self
    omega
  | succ d ih =>
    cases e : ltb n (2 ^ (2 ^ j)) with
    | true =>
      rw [climb]
      exact Nat.blt_eq.mp e
    | false => rw [climb]; exact ih (j+1) (by omega)

private theorem digits (k n : Nat) (room : n < 2 ^ (2 ^ k)) :
    n < 2 ^ span k n ∧ ∀ w : Nat, n < 2 ^ w → span k n ≤ w := by
  induction k generalizing n with
  | zero =>
    rw [span]
    refine ⟨Nat.lt_two_pow_self,?_⟩
    intro w h
    have : n < 2 := room
    cases w with
    | zero => simp at h; omega
    | succ => omega
  | succ k ih =>
    rw [span]
    cases e : ltb n (2 ^ (2 ^ k)) with
    | true =>
      simp only [Bool.cond_true,Nat.pow_zero,Nat.div_one,Nat.zero_add]
      exact ih n (Nat.blt_eq.mp e)
    | false =>
      simp only [Bool.cond_false]
      let s := 2 ^ k
      have base : 2 ^ s ≤ n := by
        apply Nat.le_of_not_lt
        intro h
        have : ltb n (2 ^ s) = true := Nat.blt_eq.mpr h
        simp [s,e] at this
      have pos : 0 < 2 ^ s := Nat.pow_pos (by decide)
      have bound : n / 2 ^ s < 2 ^ s := by
        rw [Nat.div_lt_iff_lt_mul pos,← Nat.pow_add]
        simpa only [s,Nat.pow_succ,Nat.mul_two] using room
      obtain ⟨lo,hi⟩ := ih _ bound
      constructor
      · rw [Nat.pow_add,Nat.mul_comm]
        exact (Nat.div_lt_iff_lt_mul pos).mp lo
      · intro w h
        have sw := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt base h)
        have left : n / 2 ^ s < 2 ^ (w-s) := by
          rw [Nat.div_lt_iff_lt_mul pos,← Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt sw)]
          exact h
        have := hi _ left
        change s + span k (n / 2 ^ s) ≤ w
        omega

private theorem size_bounds (n : Nat) :
    n < 2 ^ Ieee.size n ∧ ∀ w : Nat, n < 2 ^ w → Ieee.size n ≤ w :=
  digits _ n (climb_bound n n 0 (by omega))


private theorem scaling (k l : Nat) :
    up (minus k l) * 2 ^ l = 2 ^ k * down (minus k l) := by
  cases e : leb l k with
  | true =>
    have le := Nat.ble_eq.mp e
    simp only [minus,e,Bool.cond_true,up,down,Nat.mul_one,← Nat.pow_add,Nat.sub_add_cancel le]
  | false =>
    have lt : k < l := by
      apply Nat.lt_of_not_ge
      intro h
      have : leb l k = true := Nat.ble_eq.mpr h
      simp [e] at this
    simp only [minus,e,Bool.cond_false,up,down,Nat.one_mul,← Nat.pow_add]
    rw [show k + (l - k.succ).succ = l by omega]

private theorem magnitude (q k t b : Nat) :
    q / 2 ^ t * up (minus (k+t) b) * 2 ^ b / down (minus (k+t) b) ≤ q * 2 ^ k := by
  have pos : 0 < down (minus (k+t) b) := by
    cases minus (k+t) b with
    | pos => exact Nat.zero_lt_one
    | negsuc n => exact Nat.pow_pos (by decide : 0 < (2 : Nat))
  rw [Nat.mul_assoc,scaling,← Nat.mul_assoc,Nat.mul_div_cancel _ pos,Nat.add_comm k t,
      Nat.pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

/-- The denormal and normal cases share one upper bound on the
    exponent field and one bound on the retained significand. -/
private theorem finite (f : Ieee.Format) (s : Bool) (m : Nat) (e : Integers.ℤ)
    (small : m * up e * 2 ^ low f / down e < 2 ^ (low f + (emax f).succ)) :
    Ieee.to_bits f (.fin s m e) < 256 ^ float_size f := by
  let n := m * up e * 2 ^ low f / down e
  let k := Ieee.size n - prec f
  obtain ⟨digits,least⟩ := size_bounds n
  have exponent : k ≤ low f + (emax f).succ - prec f :=
    Nat.sub_le_sub_right (least _ small) _
  have mantissa : n / 2 ^ k < 2 ^ prec f := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < (2 : Nat))),← Nat.pow_add]
    exact Nat.lt_of_lt_of_le digits (Nat.pow_le_pow_right (by decide) (by unfold k; omega))
  change cond s (top f) 0 + k * hid f + n / 2 ^ k < 256 ^ float_size f
  cases f <;> cases s <;>
    simp only [Bool.cond_true,Bool.cond_false,low,emax,prec,hid,top,ones,float_size,bits_type,width] at exponent mantissa ⊢ <;> omega

private theorem zero_bits (f : Ieee.Format) (s : Bool) :
    Ieee.to_bits f (.fin s 0 (.pos 0)) < 256 ^ float_size f := by
  apply finite
  simp only [Nat.zero_mul,Nat.zero_div]
  exact Nat.pow_pos (by decide : 0 < (2 : Nat))

private theorem units_fit (f : Ieee.Format) (sign : Bool) (q k : Nat) :
    Ieee.to_bits f (units f sign q k) < 256 ^ float_size f := by
  simp only [units]
  cases limit : ltb (q * 2 ^ k) (2 ^ (low f + (emax f).succ)) with
  | false => simp only [Bool.cond_false]; cases f <;> cases sign <;> decide
  | true =>
    have small := Nat.blt_eq.mp limit
    cases q with
    | zero => exact zero_bits f sign
    | succ q =>
      simp only [Bool.cond_true,odd]
      exact finite f _ _ _ (Nat.lt_of_le_of_lt (magnitude _ _ _ _) small)

private theorem rounded (f : Ieee.Format) (sign : Bool) (num den : Nat) :
    Ieee.to_bits f (Ieee.round f sign num den) < 256 ^ float_size f := by
  simp only [Ieee.round]
  apply units_fit

private theorem sum_fit (f : Ieee.Format) (s : Bool) (a : Nat) (t : Bool) (b c : Nat) :
    Ieee.to_bits f (Ieee.sum f s a t b c) < 256 ^ float_size f := by
  simp only [Ieee.sum]
  cases beq s t <;> cases ltb a b <;> exact rounded _ _ _ _

def Fits (f : Ieee.Format) (v : Ieee.Float) :=
  Ieee.to_bits f v < 256 ^ float_size f

private theorem units_number (f : Ieee.Format) (sign : Bool) (q k : Nat) :
    Ieee.is_nan (units f sign q k) = false := by
  simp only [units]
  cases ltb (q * 2 ^ k) (2 ^ (low f + (emax f).succ)) <;> cases q <;> rfl

/-- Rounding an integer can overflow to infinity. Neither finite values
    nor infinities require a choice of NaN bits in strict mode. -/
theorem integer_fit (f : Ieee.Format) (a : Integers.ℤ) :
    Fits f (of_int f a) ∧ Ieee.is_nan (of_int f a) = false := by
  cases a <;> constructor
  all_goals first | exact rounded _ _ _ _ | exact units_number _ _ _ _

private theorem conditional {f : Ieee.Format} {a b : Ieee.Float} {s : Bool}
    (ha : Fits f a) (hb : Fits f b) : Fits f (cond s a b) := by
  cases s <;> assumption

private theorem nan (f : Ieee.Format) : Fits f canonical_nan := by
  unfold Fits
  cases f <;> decide

private theorem inf (f : Ieee.Format) (s : Bool) : Fits f (.inf s) := by
  unfold Fits
  cases f <;> cases s <;> decide

private theorem zero (f : Ieee.Format) (s : Bool) : Fits f (.fin s 0 (.pos 0)) :=
  zero_bits f s

theorem add_fit (f : Ieee.Format) (a b : Ieee.Float) : Fits f (Ieee.add f a b) := by
  cases a <;> cases b <;> simp only [Ieee.add]
  all_goals first | apply sum_fit | apply conditional | skip
  all_goals first | apply nan | apply inf

theorem sub_fit (f : Ieee.Format) (a b : Ieee.Float) : Fits f (Ieee.sub f a b) :=
  add_fit f a (Ieee.neg b)

theorem mul_fit (f : Ieee.Format) (a b : Ieee.Float) : Fits f (Ieee.mul f a b) := by
  cases a <;> cases b <;> simp only [Ieee.mul]
  all_goals first | apply rounded | apply conditional | skip
  all_goals first | apply nan | apply inf

theorem div_fit (f : Ieee.Format) (a b : Ieee.Float) : Fits f (Ieee.div f a b) := by
  cases a <;> cases b <;> simp only [Ieee.div]
  all_goals first | apply rounded | apply conditional | skip
  all_goals first | apply rounded | apply conditional | skip
  all_goals first | apply nan | apply inf | apply zero | apply rounded

theorem choice_fit (f : Ieee.Format) (i : Nat) : some_nan f i < 256 ^ float_size f := by
  simp only [some_nan]
  cases nan_bits f (i % 256 ^ float_size f) with
  | true => exact Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < (256 : Nat)))
  | false => exact nan f

end Rust.Coverage.Floating
