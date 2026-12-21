-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/typing/src/Holders/Shell.antt
-- Reference: rattle/logic/typing/src/Proofs/Holder.antt
module

public import Rattle.Logic.Assertions.Separation
public import Rattle.Logic.Typing.Holders.Rules

@[expose] public section
namespace Rattle.Typing.Holders
open Rattle.Assertions Rattle.Ownership
variable {R : Resources.{0}} {S : Setting R} {ϝ : Lifetime} {σ : Token} {E F : Atoms}
  {scope : Scope} {L K : Loans} {C : Cell R} {A : Form C}
  {P Q X Y : Assertion R} {v w : Later}

-- The interpretation of the two formulas supplied by a shell.
structure Shell (R : Resources) where
  owned : Assertion R
  lent : Lifetime → Assertion R

structure LoanRules (S : Setting R) : Prop extends Rules S where
  merge
    : ∀ a n,
        Entails
          (S.atom_alive a (portion_left (n + 1)) ∗ S.atom_alive a (portion_left (n + 1)))
          (S.atom_alive a (portion_left n))
  expire
    : ∀ {E σ a age κ P}, Steps S E σ (S.atom_alive a entire ∗ S.lender age (a :: κ) P) P
  promise
    : ∀ {E σ a n α},
        Steps S E σ (S.atom_alive a (portion_left n))
          (S.lender 0 α (S.atom_alive a (portion_left n)))

-- A shareable resource may start a loan at a fresh atom, then give
-- out a read through a shorter lifetime in exchange for one pledge.
structure Lending (S : Setting R) (P : Assertion R) (read : Lifetime → Assertion R)
    : Prop where
  lend
    : ∀ {E σ age κ},
        Steps S E σ P
          (someA
            fun a =>
              S.atom_alive a entire ∗ read (a :: κ) ∗ S.lender age (a :: κ) P)
  shorten
    : ∀ {E σ a n α κ},
        α ⊑ κ
        → Steps S E σ
            (S.atom_alive a (portion_left n) ∗ read (a :: κ))
            ((S.atom_alive a (portion_left (n + 1))
                ∗ S.lender 0 α (S.atom_alive a (portion_left (n + 1))))
              ∗ read (a :: κ)
              ∗ read α)

def CanShare (S : Setting R) (P : Assertion R) (read : Lifetime → Assertion R) :=
  (∀ α, Entails emp (read α)) ∨ Lending S P read

theorem shares_nothing (P : Assertion R) : CanShare S P (fun _ => emp) :=
  .inl (fun _ => entails_refl _)

theorem shares_fact (p : Prop) : CanShare S (given p emp) (fun _ => given p emp) := by
  by_cases h : p
  · exact .inl fun _ _ _ _ => ⟨h,trivial⟩
  · refine .inr ⟨pure_step ?_, fun _ => pure_step ?_⟩
    · rintro _ _ ⟨bad,_⟩
      exact (h bad).elim
    · rintro _ _ ⟨_,_,_,_,⟨bad,_⟩⟩
      exact (h bad).elim

def shell (S : Setting R) (C : Cell R) (m : Model) (E : Atoms) (s : Scope) (L : Loans) :=
  (leaf_form S C).apart E s L m

def issued (S : Setting R) (C : Cell R) (m : Model) (E : Atoms) (s : Scope)
    (keys : List Key) (a n : Nat) :=
  S.atom_alive a (portion_left n)
  ∗ pledges S E keys a n
  ∗ C.lent (a :: s.bound) m
  ∗ S.lender s.age (a :: s.bound) (C.full m)

variable {keys more : List Key} {a n : Nat} {α β : Lifetime} {m : Model}

theorem pledged (fit : ∀ κ, IsAmong E keys κ → IsAmong F more κ)
    : Entails (pledges S E keys a n) (pledges S F more a n) := by
  induction n with
  | zero => exact entails_refl _
  | succ n ih =>
      apply frame _ ih
      rintro _ _ ⟨κ,x,h⟩
      exact ⟨κ,fit _ x,h⟩

theorem shell_weaken
    (fit : ∀ κ, IsAmong E (marks L).readers κ → IsAmong F (marks K).readers κ)
    : Entails (shell S C m E scope L) (shell S C m F scope K) := by
  rintro u r ⟨b,h⟩
  cases b
  · obtain ⟨a,n,α,x,g⟩ := h
    exact ⟨false,a,n,α,fit _ x,frame (entails_refl _) (frame (pledged fit)
      (entails_refl _)) u r g⟩
  · exact ⟨true,h⟩

theorem shell_fact (p : Prop) (owned : Entails (C.full m) (given p emp))
    (lent : ∀ α, Entails (C.lent α m) (given p emp))
    : Entails (shell S C m E scope L) (given p emp) := by
  rintro u r ⟨b,h⟩
  cases b
  · obtain ⟨a,_,_,_,_,_,_,_,_,_,_,_,c,_,_,sub,_⟩ := h
    exact ⟨(lent (a :: scope.bound) u c sub).choose,trivial⟩
  · exact owned u r h

theorem issued_shell (x : IsAmong E (marks L).readers α)
    : Entails (issued S C m E scope (marks L).readers a n) (shell S C m E scope L) :=
  fun _ _ p => ⟨false,a,n,α,x,p⟩

theorem shell_cases (own : Steps S E σ (C.full m) P)
    (out
      : ∀ a n α,
          IsAmong E (marks L).readers α
          → Steps S E σ (issued S C m E scope (marks L).readers a n) P)
    : Steps S E σ (shell S C m E scope L) P := by
  apply cases_step
  intro b
  cases b
  · exact cases_step fun a => cases_step fun n => cases_step fun α => from_fact (out a n α)
  · exact own

variable (B : LoanRules S)
include B

theorem pledges_back (no : (!keys.isEmpty) = false)
    : Steps S E σ (S.atom_alive a (portion_left n) ∗ pledges S E keys a n)
        (S.atom_alive a entire) := by
  induction n with
  | zero => exact pure_step discard
  | succ n ih =>
      rw [pledges,← sep_assoc]
      apply then_step _ ih
      apply keep
      rw [sep_comm]
      apply cases_left
      intro κ
      apply cases_left
      intro among
      exact finish (keep (reclaim B.toRules no among) _) (B.merge _ _)

theorem shell_rejoin (no : has .a_reader (marks L) = false)
    : Steps S E σ (shell S C m E scope L) (C.full m) := by
  apply shell_cases (pure_step (entails_refl _))
  intro a n _ _
  unfold issued
  rw [← sep_assoc]
  apply then_step _ (B.expire (a := a) (κ := scope.bound) (age := scope.age))
  exact on_each (pledges_back B no) (pure_step ((same (sep_comm _ _)).then' discard))

theorem pledges_tidy (alive : IsAmong {E with ended := []} keys β)
    : Steps S E σ (pledges S E keys a n) (pledges S {E with ended := []} keys a n) := by
  induction n with
  | zero => exact pure_step (entails_refl _)
  | succ n ih =>
      rw [pledges,pledges]
      apply on_each _ ih
      apply cases_step
      intro α
      apply from_fact
      intro among
      cases among with
      | still_out k mem e =>
          exact pure_step fun _ _ h => ⟨α,.still_out k mem e,h⟩
      | expired i e sub =>
          exact finish (then_step (B.reclaim e sub) B.promise) (fun _ _ h => ⟨β,alive,h⟩)

theorem shell_tidy
    : Steps S E σ (shell S C m E scope L) (shell S C m {E with ended := []} scope L) := by
  by_cases alive : ∃ β, IsAmong {E with ended := []} (marks L).readers β
  · obtain ⟨β,x⟩ := alive
    apply shell_cases
    · exact pure_step fun _ _ h => ⟨true,h⟩
    intro a n _ _
    apply finish _ (issued_shell (a := a) (n := n) x)
    exact on_each (pure_step (entails_refl _)) (keep (pledges_tidy B x) _)
  · have no : ∀ α, IsAmong E (marks L).readers α → IsAmong E (marks clean).readers α := by
      intro α e
      cases e with
      | still_out k p q => exact False.elim (alive ⟨α,.still_out k p q⟩)
      | expired i g h => exact .expired i g h
    apply then_step (pure_step (shell_weaken (K := clean) no))
    exact finish (shell_rejoin B rfl) (fun _ _ h => ⟨true,h⟩)

theorem shell_returns
    : Entails (shell S C m E scope L)
        (S.eventually scope.age scope.bound (C.full m)) := by
  rintro u r ⟨b,h⟩
  cases b
  · obtain ⟨a,n,α,x,_,_,j,_,_,_,k,_,_,_,l,_,p⟩ := h
    let own := S.lender scope.age (a::scope.bound) (C.full m)
    exact B.waits (α := a::scope.bound) (fun _ e => List.Mem.tail _ e) u r
      (own.mono (fun _ => id) (R.comm j) (own.mono (fun _ => id) (R.comm k)
        (own.mono (fun _ => id) (R.comm l) p)))
  · exact B.already u _ h

omit B in
theorem shell_share (law : CanShare S (C.full m) (fun α => C.lent α m))
    (le : α ⊑ scope.bound) (listed : IsAmong E (marks L).readers α)
    : Steps S E σ (shell S C m E scope L) (shell S C m E scope L ∗ C.lent α m) := by
  rcases law with empty | lend
  · exact pure_step (add_right (empty α))
  have give (a n : Nat) : Steps S E σ (issued S C m E scope (marks L).readers a n)
      (shell S C m E scope L ∗ C.lent α m) := by
    let W := S.lender scope.age (a::scope.bound) (C.full m)
    let M := pledges S E (marks L).readers a n
    have combine : Entails
        (((S.atom_alive a (portion_left (n+1)) ∗
           S.lender 0 α (S.atom_alive a (portion_left (n+1)))) ∗
          C.lent (a::scope.bound) m ∗ C.lent α m) ∗ M ∗ W)
        (shell S C m E scope L ∗ C.lent α m) := by
      apply Entails.then' _ (frame (issued_shell (a := a) (n := n+1) listed) (entails_refl _))
      unfold issued
      rw [pledges]
      let H := S.lender 0 α (S.atom_alive a (portion_left (n+1)))
      refine Entails.then' (Q := (S.atom_alive a (portion_left (n+1)) ∗
        (H ∗ M) ∗ C.lent (a::scope.bound) m ∗ W) ∗ C.lent α m) (same (by dsimp only [H]; ac_rfl)) ?_
      exact frame (frame (entails_refl _) (frame
        (frame (fun _ _ h => ⟨α,listed,h⟩) (entails_refl _)) (entails_refl _))) (entails_refl _)
    apply then_step _ (finish (keep (lend.shorten (a := a) (n := n) le) (M ∗ W)) combine)
    unfold issued
    exact pure_step (same (by dsimp only [M,W]; ac_rfl))
  apply shell_cases
  · apply then_step (lend.lend (κ := scope.bound) (age := scope.age))
    apply cases_step
    intro a
    apply then_step _ (give a 0)
    unfold issued
    rw [pledges,emp_sep]
    exact pure_step (entails_refl _)
  · exact fun a n _ _ => give a n

theorem leaf (C : Cell R) (discard : ∀ m, Entails (C.full m) C.empty)
    (lend : ∀ m, CanShare S (C.full m) (fun α => C.lent α m))
    : Holder S ϝ (leaf_form S C) := by
  let t := B.toRules
  let H := leaf_form S C
  have pack E s L m := state_at t H.value (H.apart E s L) m
  constructor
  · exact discard
  · intro E F s L K z fit
    exact shell_weaken (fun _ => (fit.at_path []).readers _)
  · intro E σ s L m _ _ _
    exact pure_step (Entails.then' (Q := shell S C m E s L) (fun _ _ p => ⟨true,p⟩) (pack E s L m))
  · intro E σ s L m _ free
    exact finish (shell_rejoin B (free.at_path [] trivial).2.1) (valued_at t _ _)
  · intro E σ s L m writable
    exact finish (shell_rejoin B (writable.at_path [] trivial).2.1) (discard m)
  · intro E σ s L m _ _
    exact finish (shell_tidy B) (pack _ _ _ m)
  · intro E s L m _
    exact (shell_returns B).then' (map_later t (valued_at t _ _))
  · rintro E σ s L m α ⟨_,_,le,k,e,_,keys⟩
    exact finish (shell_share (lend m) le (.still_out k (keys []) e))
      (frame (pack _ _ _ m) (valued_at t _ _))
  · intro E σ s L m _ _
    exact pure_step ((pack E s L m).then' (add_right (valued_at t (fun _ => emp) m)))

end Rattle.Typing.Holders
