-- Laws of the operations used from antt/lib/src/M.antt, checked against
-- the Lean implementation without assuming any of the AnTT proofs.
import Rattle.AnTT.M

set_option warningAsError true
namespace Tests.Checks.M
open Rattle.AnTT

variable {S : Type} {P : S → Type} {X Y : Type}

def fmap (f : X → Y) (t : F S P X) : F S P Y := ⟨t.1, fun p => f (t.2 p)⟩

-- At depth zero observing the limit must still continue from each successor.
theorem cache_out (c : X → F S P X) (n : Nat) (x : X)
    : (Cached.cache c n x).out = fmap (Cached.cache c (n - 1)) (c x) := by
  cases n <;> rfl

theorem cache_independent (c : X → F S P X) (x : X) (n m : Nat)
    : M.wrap (Cached.cache c n x) = M.wrap (Cached.cache c m x) := by
  apply Quot.sound
  let R := fun a b => ∃ y i j, a = Cached.cache c i y ∧ b = Cached.cache c j y
  refine ⟨R, ⟨x, n, m, rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨y, i, j, rfl, rfl⟩
  refine ⟨(c y).1, _, _, cache_out c i y, cache_out c j y, ?_⟩
  exact fun p => ⟨(c y).2 p, i - 1, j - 1, rfl, rfl⟩

theorem out_wrap (t : Cached S P) : M.out (M.wrap t) = fmap M.wrap t.out := rfl

theorem out_corec (c : X → F S P X) (x : X)
    : M.out (M.corec c x) = fmap (M.corec c) (c x) := by
  unfold M.corec
  rw [out_wrap, cache_out]
  exact congrArg (Sigma.mk (c x).1) (funext fun p => cache_independent c ((c x).2 p) _ _)

-- Lift a relation on public trees to a bisimulation of representatives.
theorem coind (R : M S P → M S P → Prop)
    (step
      : ∀ x y, R x y → ∃ s f g, M.out x = ⟨s, f⟩ ∧ M.out y = ⟨s, g⟩ ∧ ∀ p, R (f p) (g p))
    (a b : M S P) (h : R a b)
    : a = b := by
  induction a using Quot.inductionOn with
  | _ a =>
      induction b using Quot.inductionOn with
      | _ b =>
          apply Quot.sound
          refine ⟨fun x y => R (M.wrap x) (M.wrap y), h, ?_⟩
          intro x y related
          obtain ⟨s, f, g, hx, hy, next⟩ := step _ _ related
          obtain ⟨sx, fx, ex⟩ := (show ∃ s f, x.out = ⟨s, f⟩ from ⟨_, _, rfl⟩)
          obtain ⟨sy, fy, ey⟩ := (show ∃ s f, y.out = ⟨s, f⟩ from ⟨_, _, rfl⟩)
          rw [out_wrap, ex] at hx
          rw [out_wrap, ey] at hy
          unfold fmap at hx hy
          cases hx
          cases hy
          exact ⟨_, fx, fy, ex, ey, next⟩

theorem hold_out (t : M S P) : M.hold (M.out t) = t := by
  apply coind (fun a b => a = M.hold (M.out b)) _ _ _ rfl
  rintro _ y rfl
  unfold M.hold
  rw [out_corec]
  exact ⟨(M.out y).1, _, _, rfl, rfl, fun _ => rfl⟩

theorem out_hold (t : F S P (M S P)) : M.out (M.hold t) = t := by
  unfold M.hold
  rw [out_corec]
  exact congrArg (Sigma.mk t.1) (funext fun p => hold_out (t.2 p))

theorem corec_hold (c : X → F S P X) (x : X)
    : M.corec c x = M.hold (fmap (M.corec c) (c x)) := by
  rw [← out_corec, hold_out]

theorem unique (c : X → F S P X) (f : X → M S P)
    (h : ∀ x, M.out (f x) = fmap f (c x)) (x : X)
    : f x = M.corec c x := by
  apply coind (fun a b => ∃ y, a = f y ∧ b = M.corec c y) _ _ _ ⟨x, rfl, rfl⟩
  rintro _ _ ⟨y, rfl, rfl⟩
  exact ⟨(c y).1, _, _, h y, out_corec c y, fun p => ⟨(c y).2 p, rfl, rfl⟩⟩

end Tests.Checks.M
