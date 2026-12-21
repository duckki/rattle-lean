-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/typing/src/Holders/Pair.antt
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

-- Paths through product fields and variants.
abbrev Path := List Bool

def path : Path → List Side
  | [] => []
  | x :: xs => (if x then Side.left else Side.right) :: path xs

def at_path : Path → Loans → Loans
  | [],L => L
  | x :: xs,L => at_path xs (below (if x then .left else .right) L)

def variant (k : Nat) : Path := List.replicate k false ++ [true]

theorem marks_below (p : Path) (L : Loans) (q : List Side)
    : marks_at q (at_path p L) = marks_at (path p ++ q) L := by
  induction p generalizing L with
  | nil => rfl
  | cons a p ih => exact ih _

theorem fit_below (p : Path) (h : Fits E L F K)
    : Fits E (at_path p L) F (at_path p K) := by
  constructor
  intro q
  rw [marks_below,marks_below]
  exact h.at_path _

theorem without_below {deep ts} (p : Path) (h : Without deep ts L)
    : Without deep ts (at_path p L) := by
  constructor
  intro q seen
  rw [marks_below]
  apply h.at_path
  induction p with
  | nil => exact seen
  | cons x p ih => cases x <;> exact ih

theorem tidy_below (p : Path) (h : MayTidy L) : MayTidy (at_path p L) := by
  refine ⟨without_below _ h.unguarded,?_⟩
  intro q r
  rw [marks_below,← List.append_assoc]
  exact h.is_whole _ _

theorem settled_below (p : Path) (h : IsSettled L) : IsSettled (at_path p L) := by
  induction p generalizing L with
  | nil => exact h
  | cons x p ih =>
      apply ih
      cases L with
      | only => exact h
      | node =>
          cases x
          · exact h.2.2.2.1
          · exact h.2.2.1

theorem share_below {α} (p : Path) (h : MayShare ϝ E σ scope L α)
    : MayShare ϝ E σ scope (at_path p L) α := by
  obtain ⟨a,b,c,k,e,r,g⟩ := h
  refine ⟨a,b,c,k,e,without_below _ r,?_⟩
  intro q
  rw [marks_below]
  exact g _

export Rattle.Ownership (left_of right_of)

def IsPair (m : Model) := m = .pair (left_of m) (right_of m)

def field_model : Nat → Model → Model
  | 0, fields => left_of fields
  | i + 1, fields => field_model i (right_of fields)

def with_field : Nat → Model → Model → Model
  | 0, x, fields => .pair x (right_of fields)
  | i + 1, x, fields => .pair (left_of fields) (with_field i x (right_of fields))

theorem get_with_field (i : Nat) (x fields : Model)
    : field_model i (with_field i x fields) = x := by
  induction i generalizing fields with
  | zero => rfl
  | succ i ih => exact ih _

def pair_cell (C D : Cell R) : Cell R where
  full m := given (IsPair m) (C.full (left_of m) ∗ D.full (right_of m))
  empty := C.empty ∗ D.empty
  lent α m := given (IsPair m) (C.lent α (left_of m) ∗ D.lent α (right_of m))

def paired (z : Later × Later) : Later := fun π => .pair (z.1 π) (z.2 π)

variable {D : Cell R} {B : Form D}

def fsides (S : Setting R) (A : Form C) (B : Form D)
    (E : Atoms) (scope : Scope) (L : Loans) (z : Later × Later) :=
  holding S A E scope (below .left L) z.1 ∗ holding S B E scope (below .right L) z.2

def pair_form (S : Setting R) (A : Form C) (B : Form D) : Form (pair_cell C D) :=
  ⟨Later × Later,paired,fsides S A B⟩

variable (T : Rules S)
include T

theorem valued_pair {U V W : Model → Assertion R} (z : Later × Later)
    (law : ∀ x y, Entails (U x ∗ V y) (W (.pair x y)))
    : Entails (valued S U z.1 ∗ valued S V z.2) (valued S W (paired z)) := by
  rintro v r ⟨a,b,j,⟨x,hx⟩,y,hy⟩
  refine ⟨.pair x y,?_⟩
  apply interchange.then' _ v r ⟨a,b,j,hx,hy⟩
  exact frame (law x y) (T.both (fun π a b => (congrArg (fun t => Model.pair t (z.2 π)) a).trans (congrArg (Model.pair x) b)))

theorem model_pair (v w : Later)
    : Entails (has_model S v ∗ has_model S w) (has_model S (paired (v,w))) :=
  valued_pair T (v,w) fun _ _ => forget

theorem beside (a : Holder S ϝ A) (b : Holder S ϝ B) : Holder S ϝ (pair_form S A B) := by
  let H := pair_form S A B
  have pack (E scope L) (z : Later × Later) :=
    state_at T H.value (H.apart E scope L) z
  have join (z : Later × Later) : Entails (valued S C.full z.1 ∗ valued S D.full z.2)
      (valued S (pair_cell C D).full (paired z)) :=
    valued_pair T z fun _ _ _ _ h => ⟨rfl,h⟩
  constructor
  · rintro m u r ⟨_,h⟩
    exact frame (a.discard _) (b.discard _) u r h
  · intro E F scope L K z fit
    exact frame (weaken a (fit_below [true] fit)) (weaken b (fit_below [false] fit))
  · intro E σ scope L m _ g _
    apply pure_step
    rintro u r ⟨e,h⟩
    refine ⟨(fun _ => left_of m,fun _ => right_of m),r,R.unit,R.right_unit _,?_,
      T.always (fun _ => e) _ _ trivial⟩
    exact frame (full T A E scope _ (without_below [true] g))
      (full T B E scope _ (without_below [false] g)) u r h
  · intro E σ scope L z use free
    exact finish (on_each (rejoin T a use (without_below [true] free))
      (rejoin T b use (without_below [false] free))) (join z)
  · intro E σ scope L z w
    exact on_each (vacate T a (without_below [true] w)) (vacate T b (without_below [false] w))
  · intro E σ scope L z use may
    exact finish (on_each (tidy T a use (tidy_below [true] may))
      (tidy T b use (tidy_below [false] may))) (pack _ _ _ z)
  · intro E scope L z intact
    exact (frame (returns T a (without_below [true] intact)) (returns T b (without_below [false] intact))).then'
      (T.later (join z))
  · intro E σ scope L z α may
    refine finish (on_each (share T a (share_below [true] may)) (share T b (share_below [false] may)))
      (interchange.then' (frame (pack _ _ _ z) (valued_pair T z ?_)))
    exact fun _ _ _ _ h => ⟨rfl,h⟩
  · intro E σ scope L z use s
    refine finish (on_each (settle T a use (settled_below [true] s))
      (settle T b use (settled_below [false] s))) (interchange.then'
        (frame (pack _ _ _ z) (valued_pair T z fun _ _ => forget)))

def holding_sides (S : Setting R) (A : Form C) (B : Form D)
    (E : Atoms) (scope : Scope) (L : Loans) (v w : Later) :=
  fsides S A B E scope L (v,w)

theorem enter_pair (A : Form C) (B : Form D) (E : Atoms) (σ : Token)
    (scope : Scope) (L : Loans) (v : Later) (ok : IsPresent L)
    : Steps S E σ (holding S (pair_form S A B) E scope L v)
        (holding_sides S A B E scope L (fun π => left_of (v π)) (fun π => right_of (v π))
          ∗ S.observed (fun π => IsPair (v π))) := by
  let a := fun π => left_of (v π)
  let b := fun π => right_of (v π)
  have from_parts (x y : Later) : Entails
      (holding_sides S A B E scope L x y ∗ ends_as S v (paired (x,y)))
      (holding_sides S A B E scope L a b ∗ S.observed (fun π => IsPair (v π))) := by
    let same := fun π => v π = paired (x,y) π
    have left : Entails (S.observed same) (ends_as S a x) :=
      observation T fun _ e => congrArg left_of e
    have right : Entails (S.observed same) (ends_as S b y) :=
      observation T fun _ e => congrArg right_of e
    have obs : Entails (S.observed same) (S.observed (fun π => IsPair (v π))) :=
      observation T fun π e => by rw [e]; rfl
    have copies := (T.copy same).then' (frame ((T.copy same).then' (frame left right)) obs)
    apply (frame (entails_refl _) copies).then'
    rw [← sep_assoc]
    apply frame _ (entails_refl _)
    exact interchange.then' (frame
      (state_as T (stance_value A) (stance S A E scope (below .left L)) a x)
      (state_as T (stance_value B) (stance S B E scope (below .right L)) b y))
  apply present T ok
  · intro m free
    apply cases_left
    intro isPair
    apply pure_step
    have split := frame (full T A E scope (left_of m) (without_below [true] free))
      (full T B E scope (right_of m) (without_below [false] free))
    have pair : Entails (ends_as S v (fun _ => m))
        (ends_as S v (paired (fun _ => left_of m,fun _ => right_of m))) :=
      observation T fun _ e => e.trans isPair
    exact (frame split pair).then' (from_parts _ _)
  · exact fun z => pure_step (from_parts z.1 z.2)

theorem leave_pair (A : Form C) (B : Form D) (E : Atoms) (scope : Scope)
    (L : Loans) (v w : Later)
    : Entails (holding_sides S A B E scope L v w)
        (holding S (pair_form S A B) E scope L (paired (v,w))) :=
  (state_at T paired ((pair_form S A B).apart E scope L) (v,w)).then'
    (parts (A := pair_form S A B))

end Rattle.Typing.Holders
