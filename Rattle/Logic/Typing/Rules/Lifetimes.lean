-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From typing/src/Rules/Lifetimes.antt.
module

public import Rattle.Logic.Typing.Proofs.Context
public import Rattle.Logic.Typing.Proofs.Loans

@[expose] public section
namespace Rattle.Typing.Rules
open Rattle.Assertions Rattle.Language Rattle.Ownership Rattle.Sep.Statements
variable {D : Declarations} {R : Resources.{0}} {S : Setting R}
  {X : Typing D R} {Γ : Context S} {g : Assigned × Position R}

def may_end (key : Key) (guards : List (List Key)) :=
  !(forever == key) && (tally guards).of_key key == 0

theorem has_an_atom (key : Key) (guards : List (List Key))
    (may : may_end key guards = true)
    : (forever == key) = false := by
  simpa using (Bool.and_eq_true_iff.mp may).1

def may_begin (key : Key) (live : List Live) (guards : List (List Key)) :=
  !is_live_key key live && (tally guards).of_key key == 0

-- The three local resource operations needed by the two rules. The
-- stored model supplies these independently of any particular MIR body.
def Splits (S : Setting R) : Prop :=
  ∀ a q,
    Entails (S.atom_alive a q)
      (S.atom_alive a (half_portion q) ∗ S.atom_alive a (half_portion q))

def NewAtom (S : Setting R) : Prop :=
  Entails S.logic.world (S.logic.world ∗ someA (fun a => S.atom_alive a entire))

def Expires (S : Setting R) : Prop :=
  ∀ a, Entails (S.atom_alive a entire) (upd (S.dead [a]))

def all_tokens (S : Setting R) (most : Nat) (live : List Live) (τ : Token) (t : Tally) :=
  alive S (with_atoms live τ) ∗ reserves S most live τ t

private def of_entry (S : Setting R) (most : Nat) (e : Live) (t : Tally) :=
  S.atom_alive e.2 (half_portion entire)
  ∗ in_reserve most (fun q => S.atom_alive e.2 (q 0)) (fun _ => entire) (t.of_key e.1)

private theorem first_entry (most : Nat) (e : Live) (live : List Live) (τ : Token)
    (t : Tally)
    : all_tokens S most (e :: live) τ t
      = of_entry S most e t ∗ all_tokens S most live τ t := by
  rcases e with ⟨k,a⟩
  exact assertion_eq Holders.interchange Holders.interchange

private theorem atom_added (most : Nat) (new : Live) (live : List Live) (τ : Token)
    (t : Tally)
    : of_entry S most new t ∗ all_tokens S most live τ t
      = all_tokens S most (now_live new live) τ t := by
  induction live with
  | nil => exact (first_entry ..).symm
  | cons e rest ih =>
      rw [now_live]
      split
      · rw [first_entry,first_entry,← ih]
        ac_rfl
      · exact (first_entry ..).symm

theorem atoms_end (merge : Combines S) (expire : Expires S)
    (most : Nat) (key : Key) (live : List Live) (ended : List Nat) (τ : Token)
    (guards : List (List Key)) (may : may_end key guards = true)
    : Entails (all_dead S ended ∗ all_tokens S most live τ (tally guards))
        (upd
          (all_dead S (now_ended key live ended)
            ∗ all_tokens S most (still_live key live) τ (tally guards))) := by
  have unguarded := beq_iff_eq.mp (Bool.and_eq_true_iff.mp may).2
  induction live with
  | nil => exact preserve (entails_refl _)
  | cons e rest ih =>
      rcases e with ⟨k,a⟩
      rw [first_entry,sep_comm (of_entry ..),← sep_assoc]
      apply upd_then (upd_frame ih)
      by_cases eq : k = key
      · subst k
        simp only [now_ended,beq_self_eq_true,ite_true,still_live,List.filter_cons,
          bne_self_eq_false,Bool.false_eq_true,ite_false,all_dead]
        rw [sep_comm,sep_assoc]
        unfold of_entry
        rw [unguarded]
        exact upd_frame ((merge a entire).then' (expire a))
      · apply preserve
        simp [now_ended,still_live,eq,first_entry]
        exact Holders.same (by ac_rfl)

private def rest (X : Typing D R) (Γ : Context S) :=
  operands S Γ.operands ∗ S.observed Γ.Facts ∗ X.carried ∗ held Γ.others

private theorem packed (X : Typing D R) (Γ : Context S) (ended : List Nat)
    : held (hypotheses X Γ ended)
      = (all_dead S ended ∗ all_tokens S Γ.most_guards Γ.live Γ.token (tally Γ.guards))
        ∗ variables S (atoms_of Γ ended) Γ.variables
        ∗ rest X Γ := by
  simp only [hypotheses,besides_variables,held,tools,atoms_of,sep_emp,all_tokens,rest]
  ac_rfl

theorem by_end (merge : Combines S) (expire : Expires S) (key : Key)
    (may : may_end key Γ.guards = true)
    (next
      : Derivation X
          {
            Γ with
              live := still_live key Γ.live
              variables := with_loans (after_end key) Γ.variables
          }
          g)
    : Derivation X Γ g := by
  constructor
  intro ended
  constructor
  apply (next.it (now_ended key Γ.live ended)).it.update
  rw [packed,packed,sep_comm,sep_comm S.logic.world]
  apply upd_frame
  have fit := variables_weaken (after_end key) Γ.variables fun L =>
    fits_end (atoms_of Γ ended) key L (by simpa using has_an_atom key Γ.guards may)
  exact (frame (entails_refl _) (frame fit (entails_refl _))).then'
    (upd_frame (atoms_end merge expire _ key Γ.live ended Γ.token _ may))

theorem by_begin (split : Splits S) (fresh : NewAtom S) (key : Key)
    (may : may_begin key Γ.live Γ.guards = true)
    (next : ∀ a, Derivation X {Γ with live := now_live (key,a) Γ.live} g)
    : Derivation X Γ g := by
  obtain ⟨new,unguarded⟩ : is_live_key key Γ.live = false ∧ (tally Γ.guards).of_key key = 0 := by
    simpa [may_begin] using may
  constructor
  intro ended
  constructor
  let Δ := fun a => {Γ with live := now_live (key,a) Γ.live}
  let Q := fun a => held (hypotheses X (Δ a) ended)
  apply (Executes.cases (Q := Q) fun a => ((next a).it ended).it).update
  apply preserve
  apply (frame fresh (entails_refl _)).then'
  rw [sep_assoc]
  apply frame (entails_refl _)
  rintro v z ⟨x,y,j,⟨a,h⟩,p⟩
  refine ⟨a,?_⟩
  unfold Q Δ
  rw [packed] at p ⊢
  have entry : Entails (S.atom_alive a entire)
      (of_entry S Γ.most_guards (key,a) (tally Γ.guards)) := by
    simp only [of_entry,unguarded,in_reserve]
    exact split a entire
  have keep : Entails (variables S (atoms_of Γ ended) Γ.variables)
      (variables S (begin_key (key,a) (atoms_of Γ ended)) Γ.variables) := by
    have h := variables_weaken id Γ.variables (fits_begin (atoms_of Γ ended) (key,a) new)
    simpa [with_loans] using h
  have combine := frame entry (frame (entails_refl (all_dead S ended ∗ all_tokens S Γ.most_guards Γ.live Γ.token (tally Γ.guards)))
    (frame keep (entails_refl (rest X Γ))))
  simp only [atoms_of,begin_key,rest] at combine ⊢
  rw [← atom_added]
  exact (combine.then' (Holders.same (by ac_rfl))) v z ⟨x,y,j,h,p⟩

end Rattle.Typing.Rules
