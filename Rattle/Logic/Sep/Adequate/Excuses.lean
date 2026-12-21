-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From sep/src/Adequate/{Excuses,Fair}.antt.
module

public import Rattle.Logic.Sep.Adequate.Traps
public import Rattle.Logic.Triples.State.Ledger

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Trees
  Rattle.Triples

variable {R : Resources.{0}} {L : Logic R} {p : Program} {me : Nat} {f : Fold}

def Lower (mine : Option Obligation) : Milestone → Prop
  | .is_kept p => ∀ o, mine = some o → Precedes p.futex o.futex
  | .is_visible _ => True
  | _ => False

-- A credit can justify a retry either by being noticed for the first
-- time or by naming an awaitable milestone that has yet to be reached.
def Finding (mine : Option Obligation) (own : Patience) (old : News)
    (told : Milestone → Prop) :=
  (Lower mine own.1 ∧ own.1 ∉ old)
  ∨ ∃ i m,
      i < own.2
      ∧ told (.is_noticed i m)
      ∧ (.is_noticed i m ∉ old ∨ (Lower mine m ∧ m ∉ old))

universe u
variable {X : Type u} {step : X → X → Prop} {T U : Trap step}

structure Bulletin (step : X → X → Prop) where
  news : X → News
  grows : ∀ {x y}, step x y → ∀ {m}, m ∈ news x → m ∈ news y
  unique : ∀ {x i m n}, .is_noticed i m ∈ news x → .is_noticed i n ∈ news x → m = n
  visible : ∀ n (T : Trap step), ∃ x, T.has x ∧ .is_visible n ∈ news x

namespace Bulletin
variable (b : Bulletin step)

def Reaches (m : Milestone) := ∀ T : Trap step, ∃ x, T.has x ∧ m ∈ b.news x

def Knows (T : Trap step) (m : Milestone) := ∀ ⦃x⦄, T.has x → m ∈ b.news x

def knowing {x m} (h : T.has x) (g : m ∈ b.news x) : Trap step :=
  T.narrow (fun y => m ∈ b.news y) ⟨x,h,g⟩ (fun s _ => b.grows s)

variable {mine : Option Obligation}

theorem wait_out (reaches : ∀ m, Lower mine m → b.Reaches m) (m : Milestone)
    (T : Trap step)
    : ∃ U, Inner T U ∧ (Lower mine m → b.Knows U m) := by
  by_cases l : Lower mine m
  · obtain ⟨x,h,g⟩ := reaches m l T
    exact ⟨b.knowing h g,fun _ a => a.1,fun _ _ a => a.2⟩
  exact ⟨T,fun _ a => a,fun e => False.elim (l e)⟩

def Spent (mine : Option Obligation) (i : Nat) (T : Trap step) :=
  ∀ ⦃x m⦄,
    T.has x
    → .is_noticed i m ∈ b.news x
    → b.Knows T (.is_noticed i m) ∧ (Lower mine m → b.Knows T m)

theorem credit (reaches : ∀ m, Lower mine m → b.Reaches m) (i : Nat) (T : Trap step)
    : ∃ U, Inner T U ∧ b.Spent mine i U := by
  by_cases h : ∃ x m, T.has x ∧ .is_noticed i m ∈ b.news x
  · obtain ⟨x,m,hx,g⟩ := h
    obtain ⟨U,sub,k⟩ := b.wait_out reaches m (b.knowing hx g)
    refine ⟨U,fun _ a => (sub a).1,?_⟩
    intro y n hy f
    have eq := b.unique (sub hy).2 f
    subst n
    exact ⟨fun _ a => (sub a).2,k⟩
  exact ⟨T,fun _ a => a,fun x m a g => False.elim (h ⟨x,m,a,g⟩)⟩

theorem credits (reaches : ∀ m, Lower mine m → b.Reaches m) (n : Nat) (T : Trap step)
    : ∃ U, Inner T U ∧ ∀ i, i < n → b.Spent mine i U := by
  induction n with
  | zero => exact ⟨T,fun _ a => a,by intros; omega⟩
  | succ n ih =>
      obtain ⟨U,s,g⟩ := ih
      obtain ⟨V,t,l⟩ := b.credit reaches n U
      refine ⟨V,fun _ a => s (t a),?_⟩
      intro i lt
      by_cases e : i = n
      · subst i; exact l
      intro x m hx h
      obtain ⟨a,c⟩ := g i (by omega) (t hx) h
      exact ⟨fun _ k => a (t k),fun low _ k => c low (t k)⟩

theorem runs_out (reaches : ∀ m, Lower mine m → b.Reaches m) (own : Patience)
    (T : Trap step)
    : ∃ U,
        Inner T U
        ∧ ∀ ⦃x y⦄, U.has x → U.has y → ¬ Finding mine own (b.news x) (· ∈ b.news y) := by
  obtain ⟨U,s,k⟩ := b.wait_out reaches own.1 T
  obtain ⟨V,t,spent⟩ := b.credits reaches own.2 U
  refine ⟨V,fun _ h => s (t h),?_⟩
  rintro x y hx hy (⟨l,g⟩|⟨i,m,lt,h,g⟩)
  · exact g (k l (t hx))
  obtain ⟨a,c⟩ := spent i lt hy h
  rcases g with g | ⟨l,g⟩
  · exact g (a hx)
  · exact g (c l hx)

-- A thread under pressure can always make a plan move somewhere in
-- each subtrap. This includes ghost moves that only reconsider a wait.
structure Driven (T : Trap step) (mine : Option Obligation) where
  plan : X → Plan
  follows
    : ∀ {x y},
        step x y
        → T.has x
        → plan y = plan x
          ∨ Move (b.news x)
              (fun own old => ∃ z, step x z ∧ Finding mine own old (· ∈ b.news z)) False
              (plan x) (plan y)
  moves
    : ∀ U,
        Inner T U
        → ∃ x y,
            U.has x
            ∧ step x y
            ∧ Move (b.news x)
                (fun own old => ∃ z, step x z ∧ Finding mine own old (· ∈ b.news z)) False
                (plan x) (plan y)

theorem cannot_go_on (reaches : ∀ m, Lower mine m → b.Reaches m) (d : b.Driven T mine)
    : False := by
  let can := fun x own old => ∃ y, step x y ∧ Finding mine own old (· ∈ b.news y)
  apply Pressure.impossible (T := T)
  refine ⟨fun x a => d.plan x = a,fun _ => ⟨_,rfl⟩,b.news,can,?_,?_,?_⟩
  · rintro x y a s h rfl
    exact (d.follows s h).imp_right fun g => ⟨_,g,rfl⟩
  · intro U sub a e
    obtain ⟨x,y,h,s,m⟩ := d.moves U sub
    cases e h
    exact ⟨x,y,_,h,s,m,rfl⟩
  · intro own U _
    obtain ⟨V,s,h⟩ := b.runs_out reaches own U
    refine ⟨V,s,?_⟩
    rintro x y hx hy ⟨z,j,g⟩
    exact h hx (V.closed j hy) g

theorem always_kept
    (press
      : ∀ o (T : Trap step),
          (∀ x, T.has x → .is_kept o ∉ b.news x)
          → (∀ m, Lower (some o) m → b.Reaches m)
          → Nonempty (b.Driven T (some o)))
    (o : Obligation)
    : b.Reaches (.is_kept o) := by
  obtain ⟨i,f⟩ := o
  induction f using precedes_wf.induction generalizing i with
  | h f ih =>
      intro T
      apply Classical.byContradiction
      intro no
      have earlier (m) (l : Lower (some ⟨i,f⟩) m) : b.Reaches m := by
        cases m with
        | is_kept o => exact ih _ (l _ rfl) o.name
        | is_visible n => exact b.visible n
        | _ => contradiction
      obtain ⟨d⟩ := press ⟨i,f⟩ T (fun x h g => no ⟨x,h,g⟩) earlier
      exact b.cannot_go_on earlier d

end Bulletin
end Rattle.Sep.Adequate
