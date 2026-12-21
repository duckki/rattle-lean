-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Table and Registry laws from rattle/logic/assertions/src/Ghost.antt.
module

public import Rattle.Logic.Assertions.Ghost

@[expose] public section
namespace Rattle.Assertions.Ghost
open Rattle.Ownership
variable {X : Type} {F : Schema}

theorem owns_objective (i : F.Name) (p : Pieces (F.Value i))
    : Objective (owns (F := F) i p) :=
  fun _ _ _ => id

theorem nothing (i : F.Name) : Entails emp (owns (F := F) i (fun _ _ _ => none)) :=
  fun _ _ _ _ _ _ => ⟨_,.right _⟩

theorem entry_objective (i : F.Name) (n : Nat) (x : F.Value i)
    : Objective (entry (F := F) i n x) :=
  fun _ _ _ => id

theorem unused_objective (i : F.Name) (n : Nat) : Objective (unused (F := F) i n) :=
  fun _ _ _ => id

theorem contains.extend {x a b c : Cell X} (h : contains x a) (j : Join a b c)
    : contains x c := by
  obtain ⟨_,k⟩ := h
  obtain ⟨_,_,t⟩ := k.assoc j
  exact ⟨_,t⟩

inductive Splits : Piece X → Piece X → Piece X → Prop where
  | to_first (x) : Splits x x none
  | to_second (x) : Splits x none x
  | in_halves (q : Share) (x : X)
    : Splits (some (q,x)) (some (.half q,x)) (some (.half q,x))

inductive Changes : Piece X → Piece X → Prop where
  | stays (x) : Changes x x
  | becomes (x y : X) : Changes (some (.whole,x)) (some (.whole,y))

theorem Splits.join {t a b : Piece X} (h : Splits t a b)
    : Join (fragment a) (fragment b) (fragment t) := by
  cases h with
  | to_first => exact .left _
  | to_second => exact .right _
  | in_halves => exact .parts (by simp only [weight,half]; grind)

theorem Join.remaining {x : X} {r t : Cell X} (j : Join (.part full x) r t)
    : r = .empty := by
  cases j with
  | left => rfl
  | @parts _ q u _ h =>
      have := q.positive
      have := u.bounded
      simp only [full] at h
      grind

theorem Join.sub {r s t a b : Cell X} (j : Join r s t) (ha : contains a r)
    (hb : contains b s)
    : ∃ c, Join a b c ∧ contains c t := by
  obtain ⟨r',hr⟩ := ha
  obtain ⟨s',hs⟩ := hb
  obtain ⟨_,hx,hy⟩ := hr.comm.assoc j
  obtain ⟨_,hz,hw⟩ := hs.comm.assoc hx.comm
  obtain ⟨_,_,ht⟩ := hw.comm.assoc hy.comm
  exact ⟨_,hz.comm,_,ht⟩

-- A concrete piece of one table, with nothing in the other tables.
noncomputable def single (i : F.Name) (p : Nat → Nat → Nat → Cell (F.Value i))
    : Bank F := by
  classical
  exact fun k => if e : i = k then e ▸ p else fun _ _ _ => .empty

theorem single_at (i : F.Name) (p : Nat → Nat → Nat → Cell (F.Value i))
    : single (F := F) i p i = p := by simp [single]

theorem single_other {i k : F.Name} (h : i ≠ k) (p : Nat → Nat → Nat → Cell (F.Value i))
    : single (F := F) i p k = fun _ _ _ => .empty := by simp [single,h]

theorem own_single {i : F.Name} {p : Nat → Nat → Nat → Cell (F.Value i)}
    (v : Machine.View)
    : (ownsAt (F := F) i p).holds v (single i p) := by
  intro j k l
  rw [single_at]
  exact ⟨_,.left _⟩

theorem split_at {i : F.Name} {t a b : Nat → Nat → Nat → Cell (F.Value i)}
    (h : ∀ j k l, Join (a j k l) (b j k l) (t j k l))
    : Entails (ownsAt (F := F) i t) (sep (ownsAt i a) (ownsAt i b)) := by
  intro v r hr
  have ex (n : F.Name) (j k l : Nat) :
      ∃ d, Join (single (F := F) i a n j k l) d (r n j k l) ∧
        contains (single (F := F) i b n j k l) d := by
    by_cases e : i = n
    · subst n
      rw [single_at,single_at]
      obtain ⟨_,u⟩ := hr j k l
      obtain ⟨d,hd,hj⟩ := (h j k l).assoc u
      exact ⟨d,hj,_,hd⟩
    · rw [single_other e,single_other e]
      exact ⟨_,.right _,_,.right _⟩
  let rest : Bank F := fun n j k l => Classical.choose (ex n j k l)
  refine ⟨_,rest,fun n j k l => (Classical.choose_spec (ex n j k l)).1,own_single _,?_⟩
  intro j k l
  have hb := (Classical.choose_spec (ex i j k l)).2
  change contains _ (rest i j k l) at hb
  rw [single_at] at hb
  exact hb

theorem split {i : F.Name} {t a b : Pieces (F.Value i)}
    (h : ∀ j k l, Splits (t j k l) (a j k l) (b j k l))
    : Entails (owns (F := F) i t) (sep (owns i a) (owns i b)) :=
  split_at fun j k l => (h j k l).join

theorem combine {i : F.Name} {t a b : Pieces (F.Value i)}
    (h : ∀ j k l, Splits (t j k l) (a j k l) (b j k l))
    : Entails (sep (owns (F := F) i a) (owns i b)) (owns i t) := by
  rintro _ _ ⟨_,_,j,ha,hb⟩ x y z
  obtain ⟨_,hk,hc⟩ := (j i x y z).sub (ha x y z) (hb x y z)
  rw [hk.unique (h x y z).join] at hc
  exact hc

theorem agree {i : F.Name} {a b : Pieces (F.Value i)} {j k l : Nat} {p q : Share}
    {x y : F.Value i} (ha : a j k l = some (p,x)) (hb : b j k l = some (q,y))
    : Entails (sep (owns (F := F) i a) (owns i b)) (given (x = y ∧ p ≠ .whole) emp) := by
  rintro _ _ ⟨_,_,h,va,vb⟩
  obtain ⟨_,hj,_⟩ := (h i j k l).sub (va j k l) (vb j k l)
  dsimp only at hj
  rw [ha,hb] at hj
  refine ⟨⟨?_,?_⟩,trivial⟩
  · cases hj; rfl
  · intro e
    subst p
    have := hj.remaining
    contradiction

theorem change_at {i : F.Name} {a b : Nat → Nat → Nat → Cell (F.Value i)}
    (h : ∀ j k l f t, Join (a j k l) f t → ∃ u, Join (b j k l) f u)
    : Entails (ownsAt (F := F) i a) (upd (ownsAt i b)) := by
  rintro v r ha f ⟨t,j⟩
  have ex (n : F.Name) (x y z : Nat) :
      ∃ u, Join (single (F := F) i b n x y z) (f n x y z) u := by
    by_cases e : i = n
    · subst n
      rw [single_at]
      obtain ⟨_,k,_⟩ := (j i x y z).sub (ha x y z) ⟨_,.left _⟩
      exact h _ _ _ _ _ k
    · rw [single_other e]
      exact ⟨_,.right _⟩
  exact ⟨_,own_single _,fun n x y z => Classical.choose (ex n x y z),
    fun n x y z => Classical.choose_spec (ex n x y z)⟩

theorem change {i : F.Name} {a b : Pieces (F.Value i)}
    (h : ∀ j k l, Changes (a j k l) (b j k l))
    : Entails (owns (F := F) i a) (upd (owns i b)) := by
  apply change_at
  intro j k l f t hf
  specialize h j k l
  generalize a j k l = e at *
  generalize b j k l = e' at *
  cases h with
  | stays => exact ⟨_,hf⟩
  | becomes => rw [hf.remaining]; exact ⟨_,.left _⟩

theorem twice {i : F.Name} (n : Nat) (x : F.Value i)
    : Entails (entry (F := F) i n x) (sep (entry i n x) (entry i n x)) := by
  apply split_at
  intro j _ _
  split
  · exact .entries _
  · exact .left _

theorem entry_agree {i : F.Name} {n : Nat} {x y : F.Value i}
    : Entails (sep (entry (F := F) i n x) (entry i n y)) (given (x = y) emp) := by
  rintro _ _ ⟨_,_,j,h,k⟩
  obtain ⟨_,hj,_⟩ := (j i n 0 0).sub (h n 0 0) (k n 0 0)
  simp only [ite_eq_left] at hj
  cases hj
  exact ⟨rfl,trivial⟩

theorem used {i : F.Name} {m n : Nat} {x : F.Value i}
    : Entails (sep (unused (F := F) i m) (entry i n x)) (given (n < m) emp) := by
  rintro _ _ ⟨_,_,j,h,k⟩
  obtain ⟨_,hj,_⟩ := (j i n 0 0).sub (h n 0 0) (k n 0 0)
  by_cases e : m ≤ n
  · simp only [ite_eq_left,e] at hj; cases hj
  · exact ⟨by omega,trivial⟩

theorem add {i : F.Name} (n : Nat) (x : F.Value i)
    : Entails (unused (F := F) i n) (upd (sep (entry i n x) (unused i (n + 1)))) := by
  let fresh := fun j (_ _ : Nat) => if j = n then Cell.entry x
    else if n+1 ≤ j then .unused else .empty
  have update : Entails (unused (F := F) i n) (upd (ownsAt i fresh)) := by
    apply change_at
    intro j _ _ f t h
    dsimp [fresh] at *
    by_cases e : j = n
    · subst j; simp at h ⊢; cases h; exact ⟨_,.left _⟩
    · by_cases le : n ≤ j
      · simp [e,le,show n+1 ≤ j by omega] at h ⊢
        exact ⟨_,h⟩
      · simp [e,le,show ¬ n+1 ≤ j by omega] at h ⊢
        exact ⟨_,h⟩
  have separate : Entails (ownsAt (F := F) i fresh) (sep (entry i n x) (unused i (n+1))) := by
    apply split_at
    intro j _ _
    dsimp [fresh]
    by_cases e : j = n
    · subst j; simp [show ¬ n+1 ≤ n by omega]; exact .left _
    · rw [ite_eq_right e,ite_eq_right e]; exact .right _
  intro v r h f ok
  obtain ⟨b,hb,k⟩ := update v r h f ok
  exact ⟨b,separate v b hb,k⟩

end Rattle.Assertions.Ghost
