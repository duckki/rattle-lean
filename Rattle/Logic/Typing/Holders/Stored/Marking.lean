-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/types/src/Alive.antt
-- Reference: rattle/logic/types/src/Stored/Loans.antt
module

public import Rattle.Logic.Typing.Holders.Stored.Earliest

@[expose] public section
namespace Rattle.Typing.Holders.Stored
open Rattle.Assertions Rattle.Triples.State Rattle.Ownership Rattle.Ownership.Stored
variable {C : Type} {κ : Lifetime} {P Q X : Pred C}

abbrev live (C : Type) (τ : Token) := token_alive C τ.lifetime τ.portions

theorem split_portion (a : Nat) (q : Portion)
    : Entails (atom_alive C a q)
        (atom_alive C a (half_portion q) ∗ atom_alive C a (half_portion q)) := by
  rintro v r ⟨z,f,h⟩
  let cell := fun (g p : Portion) =>
    named C .atoms a fun _ k => some (if is_seen (numbers_of z) k then g k else p k,true)
  have halves : Entails (cell f q)
      (cell (half_portion f) (half_portion q) ∗ cell (half_portion f) (half_portion q)) := by
    apply Ghost.split
    intro i j k
    by_cases e : i = a <;> cases g : is_seen (numbers_of z) k <;> simp [e,g] <;>
      first | exact .in_halves _ _ | exact .to_first _
  have duplicate : Entails (knows C [] z) (knows C [] z ∗ knows C [] z) :=
    (frame (copy_marks z)
      (show Entails (seen (view_for [] z)) (seen _ ∗ seen _) from
        fun _ b p => ⟨b,_,(space C).right_unit _,p,p⟩)).then' interchange
  obtain ⟨x,y,j,p,t⟩ := ((frame halves duplicate).then' interchange) v r h
  exact ⟨x,y,j,⟨z,_,p⟩,⟨z,_,t⟩⟩

theorem alive_split (τ : Token)
    : Entails (live C τ) (live C (halved τ) ∗ live C (halved τ)) := by
  rcases τ with ⟨α,q⟩
  induction α generalizing q with
  | nil => exact fun _ r _ => ⟨r,_,(space C).right_unit _,trivial,trivial⟩
  | cons a rest ih =>
      exact (frame (split_portion a (q 0)) (ih fun i => q (i+1))).then' interchange

theorem alive_join (τ : Token)
    : Entails (live C (halved τ) ∗ live C (halved τ)) (live C τ) := by
  rcases τ with ⟨α,q⟩
  induction α generalizing q with
  | nil => exact forget
  | cons a rest ih =>
      exact interchange.then' (frame (merge_portion a (q 0)) (ih fun i => q (i+1)))

private theorem assuming (h : Entails (P ∗ Q) X) : Entails P (wand Q X) := by
  intro v a p w g b r j q
  exact h w r ⟨a,b,j,P.mono g ((space C).right_unit _) p,q⟩

private theorem knows_twice (m : Ownership.Marks)
    : Entails (knows C [] m) (knows C [] m ∗ knows C [] m) :=
  (frame (copy_marks m)
    (show Entails (seen (view_for [] m)) (seen _ ∗ seen _) from fun _ b p =>
      ⟨b,_,(space C).right_unit _,p,p⟩)).then'
    interchange

private theorem knows_both (z m : Ownership.Marks)
    : Entails (knows C [] z ∗ knows C [] m) (knows C [] (.two_marks z m)) := by
  apply interchange.then' (frame (entails_refl _) _)
  rintro _ _ ⟨_,_,_,hm,hl⟩ i seen
  exact (Bool.or_eq_true_iff.mp seen).elim (hm i) (hl i)

-- Only the cells of the new mark are split. The old marks and the
-- unmarked portion must be retained when the token is reassembled.
private theorem leave_behind (a : Nat) (q : Portion) (m : Ownership.Marks)
    : Entails (atom_alive C a q)
        (left_behind C a (numbers_of m) ∗ wand (knows C [] m) (atom_alive C a q)) := by
  rintro v r ⟨z,g,h⟩
  let f : Portion := fun k => if is_seen (numbers_of z) k then g k else q k
  let rest : Portion := fun k => if is_seen (numbers_of m) k then .half (f k) else f k
  let cell := named C .atoms a fun _ k =>
    some (if is_seen (numbers_of (.two_marks z m)) k then rest k else q k,true)
  have split : Entails (named C .atoms a fun _ k => some (f k,true))
      (left_behind C a (numbers_of m) ∗ cell) := by
    have take : Entails (named C .atoms a fun _ k => some (f k,true))
        ((named C .atoms a fun _ k =>
          if is_seen (numbers_of m) k then some (half_portion f k,true) else none) ∗ cell) := by
      apply Ghost.split
      intro i _ k
      have eq : is_seen (numbers_of (.two_marks z m)) k =
          (is_seen (numbers_of z) k || is_seen (numbers_of m) k) := by cases k <;> rfl
      by_cases e : i = a <;> cases l : is_seen (numbers_of m) k <;>
        cases b : is_seen (numbers_of z) k <;>
        simp [e,eq,l,b,rest,f,half_portion] <;>
        first | exact .in_halves _ _ | exact .to_second _
    exact take.then' (frame (fun _ _ p => ⟨half_portion f,p⟩) (entails_refl _))
  apply (frame split (entails_refl (knows C [] z))).then' _ v r h
  rw [sep_assoc]
  apply frame (entails_refl _) (assuming _)
  rw [sep_assoc]
  exact (frame (entails_refl _) (knows_both z m)).then'
    fun _ _ p => ⟨.two_marks z m,rest,p⟩

private theorem all_behind (α : Lifetime) (q : Nat → Portion) (m : Ownership.Marks)
    : Entails (token_alive C α q)
        (each_behind C α (numbers_of m) ∗ wand (knows C [] m) (token_alive C α q)) := by
  induction α generalizing q with
  | nil =>
      exact fun _ r _ => ⟨r,_,(space C).right_unit _,trivial,fun _ _ _ _ _ _ => trivial⟩
  | cons a rest ih =>
      apply ((frame (leave_behind a (q 0) m) (ih fun i => q (i+1))).then' interchange).then'
      apply frame (entails_refl _) (assuming _)
      exact (frame (entails_refl _) (knows_twice m)).then'
        (interchange.then' (frame apply_wand apply_wand))

theorem mark (τ : Token) (V : Machine.View) (le : τ.lifetime ⊑ κ)
    : Entails (live C τ ∗ seen V) (live C τ ∗ marked C κ V) := by
  let m := Ownership.Marks.one_mark τ.lifetime V
  have eq : view_for κ m = V := by
    funext i
    simp [m,view_for,Machine.view_if]
    exact fun _ => le
  have less : Entails (seen V (R := space C)) (seen (view_for [] m)) := by
    intro v r h i e
    exact h i (by simpa [m,view_for,Machine.view_if] using e)
  have made := all_marked (C := C) κ m
  rw [eq] at made
  have save := (all_behind (C := C) τ.lifetime τ.portions m).then'
    (frame ((copy_marks m).then' (frame (entails_refl _) made)) (entails_refl _))
  apply (frame save less).then'
  unfold knows
  exact (same (by ac_rfl)).then'
    (frame
      (apply_wand (P := marks_made C m ∗ seen (view_for [] m))
        (Q := token_alive C τ.lifetime τ.portions))
      (entails_refl _))

-- Take the unmarked cells to another view. The wand retains exactly
-- the old knowledge needed to restore the token at the caller's view.
private theorem atom_anywhere (a : Nat) (q : Portion) (V : Machine.View)
    : Entails (atom_alive C a q)
        (someA
          fun r =>
            at_view (atom_alive C a r) V
            ∗ wand (atom_alive C a r) (atom_alive C a q)) := by
  rintro v r ⟨z,g,x,y,j,h,k⟩
  let part : Portion := fun i => if is_seen (numbers_of z) i then g i else q i
  refine ⟨part,x,y,j,⟨.no_marks,part,x,_,(space C).right_unit _,?_,
    _,_,(space C).right_unit _,trivial,fun _ h => nomatch h⟩,?_⟩
  · intro i u n
    have empty : is_seen (numbers_of .no_marks) n = false := by cases n <;> rfl
    simpa only [empty,Bool.false_eq_true,ite_false,part] using h i u n
  · apply assuming _ v y k
    rintro w b ⟨u,d,l,old,m,f,c,t,s,cells,extra⟩
    obtain ⟨ut,j',s'⟩ := (space C).assoc s ((space C).comm l)
    let rest : Portion := fun i => if is_seen (numbers_of m) i then f i else part i
    refine ⟨.two_marks z m,rest,c,ut,s',?_,knows_both z m w _ ⟨u,t,(space C).comm j',old,extra⟩⟩
    intro i j n
    have eq : is_seen (numbers_of (.two_marks z m)) n =
        (is_seen (numbers_of z) n || is_seen (numbers_of m) n) := by cases n <;> rfl
    cases a' : is_seen (numbers_of z) n <;> cases b' : is_seen (numbers_of m) n <;>
      simpa [eq,rest,part,a',b'] using cells i j n

theorem alive_anywhere (τ : Token) (V : Machine.View)
    : Entails (live C τ)
        (someA
          fun q =>
            at_view (token_alive C τ.lifetime q) V
            ∗ wand (token_alive C τ.lifetime q) (live C τ)) := by
  rcases τ with ⟨α,q⟩
  induction α generalizing q with
  | nil =>
      exact fun _ r _ => ⟨q,r,_,(space C).right_unit _,trivial,fun _ _ _ _ _ _ => trivial⟩
  | cons a α ih =>
      rintro v r ⟨x,y,j,h,k⟩
      obtain ⟨s,g⟩ := atom_anywhere (C := C) a (q 0) V v x h
      obtain ⟨t,f⟩ := ih (fun i => q (i+1)) v y k
      refine ⟨before s t,?_⟩
      let A := atom_alive C a s
      let B := token_alive C α t
      let P := atom_alive C a (q 0)
      let Q := token_alive C α (fun i => q (i+1))
      change (at_view (A ∗ B) V ∗ wand (A ∗ B) (P ∗ Q)).holds v r
      rw [at_sep]
      have back : Entails (wand A P ∗ wand B Q) (wand (A ∗ B) (P ∗ Q)) :=
        assuming (interchange.then' (frame apply_wand apply_wand))
      exact (interchange.then' (frame (entails_refl _) back)) v r ⟨x,y,j,g,f⟩

private theorem take_atom (a : Nat)
    : Entails (supply C .atoms true a)
        (supply C .atoms true (a + 1) ∗ atom_alive C a entire) := by
  have split : Entails (supply C .atoms true a)
      (supply C .atoms true (a+1) ∗ var C .atoms a .whole true) := by
    apply Ghost.split
    intro i _ _
    by_cases e : i = a
    · subst i; simp [show ¬ a+1 ≤ a by omega]; exact .to_second _
    · by_cases le : a ≤ i
      · simp [e,le,show a+1 ≤ i by omega]; exact .to_first _
      · simp [e,le,show ¬ a+1 ≤ i by omega]; exact .to_first _
  apply split.then' (frame (entails_refl _) _)
  intro v r h
  refine ⟨
    .no_marks,
    entire,
    r,
    _,(space C).right_unit _,?_,
    _,
    _,(space C).right_unit _,
    trivial,?_
  ⟩
  · simp only [ite_self]; exact h
  · intro i e; cases e

theorem more_atoms {P Q T : Pred C} (h : Entails P (P ∗ T))
    : Entails (P ∗ Q) ((P ∗ Q) ∗ T) :=
  (frame h (entails_refl _)).then' (same (by ac_rfl))

theorem loan_atom {m : RunClaims} {interpret : C → Pred C}
    : Entails (loan_world interpret m)
        (loan_world interpret m ∗ someA fun a => atom_alive C a entire) := by
  have next : Entails (someA (supply C .atoms true))
      (someA (supply C .atoms true) ∗ someA fun a => atom_alive C a entire) := by
    rintro v r ⟨a,h⟩
    obtain ⟨x,y,j,left,right⟩ := take_atom a v r h
    exact ⟨x,y,j,⟨a+1,left⟩,⟨a,right⟩⟩
  exact more_atoms (more_atoms next)

theorem new_atom_loan {m : RunClaims} {interpret : C → Pred C}
    : Update (loan_world interpret m) emp (someA fun a => atom_alive C a entire) := by
  unfold Update; rw [sep_emp]; exact preserve loan_atom

end Rattle.Typing.Holders.Stored
