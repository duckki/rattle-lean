-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Lean support for the interface in antt/lib/src/M.antt.

module

@[expose] public section
-- Lean realization of std.M. An M-tree is the coherent family of all its
-- finite observations. Successors are functions, so no siblings are forced.
namespace Rattle.AnTT

abbrev F (S : Type) (P : S → Type) (X : Type) := (s : S) × (P s → X)

variable {S : Type} {P : S → Type}

def Approx (S : Type) (P : S → Type) : Nat → Type
  | 0 => Unit
  | n + 1 => F S P (Approx S P n)

def trim : (n : Nat) → Approx S P (n + 1) → Approx S P n
  | 0, _ => ()
  | n + 1, t => ⟨t.1, fun p => trim n (t.2 p)⟩

structure Limit (S : Type) (P : S → Type) where
  see : (n : Nat) → Approx S P n
  coherent : ∀ n, trim n (see (n + 1)) = see n

namespace Limit

theorem same (t : Limit S P) : ∀ n, (t.see (n + 1)).1 = (t.see 1).1
  | 0 => rfl
  | n + 1 => (congrArg Sigma.fst (t.coherent (n + 1))).trans (same t n)

def branch {X : Type} {s : S} (t : F S P X) (h : t.1 = s) (p : P s) : X :=
  t.2 (h.symm ▸ p)

def child (t : Limit S P) (p : P (t.see 1).1) : Limit S P where
  see n := branch (t.see (n + 1)) (same t n) p
  coherent n := by
    have h := t.coherent (n+1)
    exact congrArg (fun u : { u : F S P (Approx S P n) // u.1 = (t.see 1).1 } =>
      branch u.val u.property p)
      (Subtype.ext h : (⟨trim (n+1) (t.see (n+2)), same t (n+1)⟩ : { u : F S P (Approx S P n) // u.1 = (t.see 1).1 }) =
        ⟨t.see (n+1), same t n⟩)

def out (t : Limit S P) : F S P (Limit S P) := ⟨(t.see 1).1, t.child⟩

variable {X : Type} (grow : X → F S P X)

def unfoldTo : (n : Nat) → X → Approx S P n
  | 0, _ => ()
  | n + 1, x =>
      let t := grow x;
      ⟨t.1, fun p => unfoldTo n (t.2 p)⟩

theorem consistent : ∀ n x, trim n (unfoldTo grow (n + 1) x) = unfoldTo grow n x
  | 0, _ => rfl
  | n + 1, x =>
      congrArg (Sigma.mk (grow x).1) (funext fun p => consistent n ((grow x).2 p))

def corec (seed : X) : Limit S P :=
  ⟨fun n => unfoldTo grow n seed, fun n => consistent grow n seed⟩

end Limit

-- Cache a prefix as ordinary nodes so that observing a child need not
-- replay the path from the seed. At the end of the prefix the entire
-- remaining subtree is still available as a coherent limit.
inductive Cached (S : Type) (P : S → Type) where
  | held (s : S) (next : P s → Cached S P)
  | limit (t : Limit S P)

namespace Cached

def out : Cached S P → F S P (Cached S P)
  | .held s next => ⟨s, next⟩
  | .limit t => ⟨t.out.1, fun p => .limit (t.out.2 p)⟩

def cache {X : Type} (grow : X → F S P X) : Nat → X → Cached S P
  | 0, seed => .limit (Limit.corec grow seed)
  | n + 1, seed =>
      let t := grow seed
      .held t.1 fun p => cache grow n (t.2 p)

-- A cache boundary must be unobservable, including in equality of trees.
def Bisimilar (a b : Cached S P) : Prop :=
  ∃ R : Cached S P → Cached S P → Prop,
    R a b ∧ ∀ x y, R x y → ∃ s f g, x.out = ⟨s, f⟩ ∧ y.out = ⟨s, g⟩ ∧ ∀ p, R (f p) (g p)

end Cached

def M (S : Type) (P : S → Type) := Quot (@Cached.Bisimilar S P)

namespace M

def wrap (t : Cached S P) : M S P := Quot.mk Cached.Bisimilar t

def out : M S P → F S P (M S P) :=
  let view :=
    fun (t : F S P (Cached S P)) => (⟨t.1, fun p => wrap (t.2 p)⟩ : F S P (M S P))
  Quot.lift (fun t => view t.out)
    (by
      intro a b h
      obtain ⟨R, related, step⟩ := h
      obtain ⟨s, f, g, ha, hb, next⟩ := step a b related
      rw [ha, hb]
      exact congrArg (Sigma.mk s) (funext fun p => Quot.sound ⟨R, next p, step⟩))

def corec {X : Type} (grow : X → F S P X) (seed : X) : M S P :=
  wrap (Cached.cache grow 65536 seed)

def hold (t : F S P (M S P)) : M S P :=
  corec (fun u : F S P (M S P) => ⟨u.1, fun p => out (u.2 p)⟩) t

end M
end Rattle.AnTT
