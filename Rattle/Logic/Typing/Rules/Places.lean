-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From typing/src/Rules/Places.antt.
-- Reference: rattle/logic/typing/src/{Cursor,Skeleton}.antt
module

public import Rattle.Logic.Typing.Holders.Local
public import Rattle.Logic.Typing.Proofs.Loans
public import Rattle.Logic.Typing.Cursor
public import Rattle.Logic.Typing.Holders.Reference

@[expose] public section
namespace Rattle.Typing.Rules
open Rattle.Assertions Rattle.Language Rattle.Ownership Rattle.Sep.Statements
variable {D : Declarations} {R : Resources.{0}} {S : Setting R}
  {X : Typing D R} {Γ : Context S} {g : Assigned × Position R}
  {h : Holding S} {purpose : Purpose} {route : Route S}

def HasSomeVariant (count : Nat) (m : Model) := Builtin.variant_number m < count

def IsAtVariant (count k : Nat) (m : Model) :=
  HasSomeVariant count m → Builtin.variant_number m = k

def from_variable (purpose : Purpose) (x : Nat) (h : Holding S) (vs : Variables S)
    : Route S where
  behind := []
  may_leave _ := true
  variables L w :=
    let v :=
      match purpose with
      | .to_read => h.value
      | .to_change => w
    (x,held_by h.bare L v) :: all_but x vs

def left_lens (L : Loans) : Lens :=
  ⟨
    fun part => with_below .left part L,
    fun _ => true,
    Holders.left_of,
    fun x m => .pair x (Holders.right_of m)
  ⟩

def right_lens (L : Loans) : Lens :=
  ⟨
    fun part => with_below .right part L,
    fun _ => true,
    Holders.right_of,
    fun x m => .pair (Holders.left_of m) x
  ⟩

def part_lens {I : Type} (d : Holders.Part R I) (i : I) (L : Loans) : Lens where
  loans inner := with_variant (d.label i) inner L
  may_leave _ := true
  get := d.content
  put y _ := d.build i y

def referent_lens (L : Loans) : Lens where
  loans part := with_below .behind part L
  may_leave part := has .a_guard (marks L) || !any_of true [.a_move,.a_break] part
  get m := Holders.left_of (Holders.right_of m)
  put x m :=
    let name :=
      match Holders.left_of m with
      | .number n => n
      | _ => 0
    Holders.mut_model name x

private def returned_value : Purpose → Holding S → Later → Later
  | .to_read, h, _ => h.value
  | .to_change, _, w => w

private theorem variable_back (laws : Holders.Rules S)
    (promise : PromisesModel S outermost) (E : Atoms) (σ : Token) (purpose : Purpose)
    (h : Holding S) (L : Loans) (w : Later)
    : Steps S E σ
        (held_variable S E outermost (held_by h.bare L w)
          ∗ S.observed (IsKept purpose h.value w))
        (held_variable S E outermost
          (held_by h.bare L (returned_value purpose h w))) := by
  cases purpose with
  | to_read => exact held_as laws promise (held_by h.bare L w) h.value
  | to_change => exact Holders.pure_step discard

theorem at_variable (laws : Holders.Rules S) (promise : PromisesModel S outermost)
    (x : Nat) (purpose : Purpose) (found : variable_in S Γ.variables x = some h)
    (next : Reached X Γ purpose (from_variable purpose x h Γ.variables) h g)
    : Derivation X Γ g := by
  constructor
  intro ended
  let E := atoms_of Γ ended
  let σ := with_atoms Γ.live Γ.token
  let spot : Spot (all_alive Γ) := ⟨[],0,0,σ,fun _ => id,fun _ e => nomatch e⟩
  let route := from_variable purpose x h Γ.variables
  let rest := variables S E (all_but x Γ.variables)
  have back : Entails rest (way_back E σ σ outermost purpose route h) := by
    intro u r vars L w _ v grows b t j givenBack
    have saved := rest.mono grows (R.right_unit _) vars
    have put : Entails (rest ∗ S.world ∗ handed_back E σ outermost purpose h L w)
        (upd (S.world ∗ tools S E σ ∗ variables S E (route.variables L w))) := by
      rw [sep_comm rest]
      unfold handed_back
      rw [← sep_assoc S.world]
      apply upd_then (upd_frame (variable_back laws promise E σ purpose h L w))
      apply preserve
      apply Holders.same
      cases purpose <;> simp only [route,from_variable,returned_value,variables,rest] <;> ac_rfl
    exact put v t ⟨r,b,j,saved,givenBack⟩
  apply staying next ended spot
  have inc : Entails emp (included S [] []) := fun _ _ _ => ⟨[],fun _ => id,trivial⟩
  have openVar := (variable_out E x Γ.variables found).then'
    (frame (entails_refl _) (back.then' ((Holders.add_right inc).then'
      (Holders.same (sep_comm _ _)))))
  apply frame (entails_refl _)
  simp only [held]
  exact (frame openVar (entails_refl _)).then'
    (Holders.same (by simp only [sep_assoc]; rfl))

theorem leave (laws : Holders.Rules S) (world : S.logic.world = S.world)
    (may : route.may_leave h.loans = true)
    (next : Derivation X (with_variables (route.variables h.loans h.value) Γ) g)
    : Reached X Γ purpose route h g := by
  constructor
  intro ended spot
  let E := atoms_of Γ ended
  let σ := with_atoms Γ.live Γ.token
  let scope := scope_at spot
  let T := tools S E spot.token
  let P := held_variable S E scope h
  let B := way_back E σ spot.token scope purpose route h
  let I := included S route.behind spot.bound
  let F := held (besides_variables X Γ)
  let Q := tools S E σ ∗ variables S E (route.variables h.loans h.value)
  have kept : Entails emp (S.observed (IsKept purpose h.value h.value)) := by
    apply laws.always
    intro π
    cases purpose <;> simp [IsKept]
  have pick : Entails B (wand (S.world ∗ handed_back E spot.token scope purpose h h.loans h.value)
      (upd (S.world ∗ Q))) := fun _ _ back => back _ _ may
  have use : Entails (B ∗ S.world ∗ T ∗ P) (upd (S.world ∗ Q)) :=
    (frame pick (frame (entails_refl _) (frame (entails_refl _) (Holders.add_right kept)))).then'
      apply_wand
  constructor
  apply (next.it ended).it.update
  rw [world]
  change Entails (S.world ∗ T ∗ P ∗ I ∗ B ∗ F) (upd (S.world ∗ _))
  apply Entails.then'
    (frame (entails_refl _)
      (frame (entails_refl _)
        (frame (entails_refl _) ((Holders.same (sep_comm I _)).then' discard))))
  apply Entails.then' _ (upd_then (upd_frame (F := F) use) _)
  · exact Holders.same (by ac_rfl)
  · apply preserve
    change Entails ((S.world ∗ Q) ∗ F) (S.world ∗ tools S E σ ∗ variables S E
      (route.variables h.loans h.value) ∗ F)
    exact Holders.same (by unfold Q; ac_rfl)

theorem at_stated {ϝ : Lifetime} {K : Loans} (laws : Holders.Rules S)
    (promise : PromisesModel S outermost) (x : Nat) (purpose : Purpose)
    (H : Bare S ϝ) (L : Loans) (v : Later)
    (found : variable_in S Γ.variables x = some (held_by H K v))
    (fit : FitsByComputing K L)
    (next
      : Reached X Γ purpose (from_variable purpose x (held_by H L v) Γ.variables)
          (held_by H L v) g)
    : Derivation X Γ g := by
  apply at_variable laws promise x purpose found
  constructor
  intro ended spot
  apply staying next ended spot
  let E := atoms_of Γ ended
  exact frame (entails_refl _) (frame
    (held_weaken (scope_at spot) (held_by H K v) (fits_computed E K L fit))
    (entails_refl _))

def StaysValid : Purpose → (Model → Ends → Prop) → Loans → Prop
  | .to_read, _, _ => True
  | .to_change, valid, L => if has .a_break (marks L) then True else ∀ m π, valid m π

theorem always_valid (purpose : Purpose) (L : Loans)
    : StaysValid purpose (fun _ _ => True) L := by
  cases purpose <;> simp [StaysValid]

theorem stays_valid (purpose : Purpose) (valid : Model → Ends → Prop) (L : Loans)
    (v w : Later) (π : Ends) (law : StaysValid purpose valid L)
    (unbroken : has .a_break (marks L) = false) (ok : valid (v π) π)
    (kept : IsKept purpose v w π)
    : valid (w π) π := by
  cases purpose with
  | to_read => exact (show v π = w π from kept) ▸ ok
  | to_change =>
      simp only [StaysValid,unbroken,Bool.false_eq_true,ite_false] at law
      exact law _ _

def by_fields {ϝ : Lifetime} (laws : Holders.Rules S) (a b : Bare S ϝ) : Bare S ϝ :=
  ⟨_,_,Holders.beside laws a.holder b.holder⟩

private theorem project_field (laws : Holders.Rules S) (world : S.logic.world = S.world)
    (promise : ∀ scope, PromisesModel S scope) (split : ∀ scope, SplitsModel S scope)
    (h part : Holding S) (lens : Lens) (F : Atoms → Scope → Assertion R)
    (enter
      : ∀ E σ scope,
          Steps S E σ
            (holding S h.bare.form E scope h.loans h.value)
            ((holding S part.bare.form E scope part.loans (fun π => lens.get (h.value π))
                ∗ F E scope)
              ∗ S.observed (PutsBack lens h.value)))
    (restore
      : ∀ E scope L w,
          lens.may_leave L = true
          → Entails (F E scope ∗ holding S part.bare.form E scope L w)
              (holding S h.bare.form E scope (lens.loans L)
                (fun π => lens.put (w π) (h.value π))))
    (next
      : Reached X Γ purpose (through lens h.value route.behind route)
          {part with value := fun π => lens.get (h.value π)} g)
    : Reached X Γ purpose route h g := by
  constructor
  intro ended spot
  let E := atoms_of Γ ended
  let scope := scope_at spot
  let T := tools S E spot.token
  let B := way_back E (with_atoms Γ.live Γ.token) spot.token scope purpose route h
  let I := included S route.behind spot.bound
  let other := held (besides_variables X Γ)
  let found := {part with value := fun π => lens.get (h.value π)}
  let P := held_variable S E scope found
  let U := S.observed (PutsBack lens h.value)
  let V := foreseen S scope h.value
  have openField := Holders.on_each (enter E spot.token scope)
    (foreseen_part laws (promise scope) (split scope) lens.get h.value)
  have back := way_back_through_fields laws E (with_atoms Γ.live Γ.token) spot.token scope
    promise (split scope) purpose route h part lens (F E scope)
    (fun L w may => discard.then' (restore E scope L w may))
  constructor
  apply (next.it ended spot).it.update
  rw [world]
  change Entails (S.world ∗ T ∗ held_variable S E scope h ∗ I ∗ B ∗ other)
    (upd (S.world ∗ T ∗ P ∗ I ∗ way_back E (with_atoms Γ.live Γ.token) spot.token scope
      purpose (through lens h.value route.behind route) found ∗ other))
  rw [← sep_assoc S.world,← sep_assoc (S.world ∗ T)]
  apply upd_then (upd_frame openField)
  apply preserve
  rw [sep_assoc S.world]
  apply Entails.then' _ (frame (entails_refl _) (frame (entails_refl _)
    (frame (entails_refl _) (frame (entails_refl _) (frame back (entails_refl _))))))
  exact Holders.same (by unfold T P found held_variable I B; ac_rfl)

-- Bare carries the form and its laws. The form equality below and IsPresent
-- are the pair specialization of the upstream Passable test.
theorem this_field {ϝ : Lifetime} {a b : Bare S ϝ} {L : Loans} {v : Later}
    (laws : Holders.Rules S) (world : S.logic.world = S.world)
    (promise : ∀ scope, PromisesModel S scope) (split : ∀ scope, SplitsModel S scope)
    (pass : h = held_by (by_fields laws a b) L v ∧ IsPresent L)
    (next
      : Reached X Γ purpose (through (left_lens L) v route.behind route)
          (held_by a (below .left L) (fun π => left_of (v π))) g)
    : Reached X Γ purpose route h g := by
  obtain ⟨rfl,ok⟩ := pass
  exact project_field laws world promise split _ (held_by a (below .left L) v) (left_lens L)
    (fun E scope => holding S b.form E scope (below .right L) (fun π => right_of (v π)))
    (fun E σ scope => Holders.enter_pair laws a.form b.form E σ scope L v ok)
    (fun E scope K w _ => (Holders.same (sep_comm _ _)).then'
      (Holders.leave_pair laws a.form b.form E scope (with_below .left K L)
        w (fun π => right_of (v π)))) next

theorem later_fields {ϝ : Lifetime} {a b : Bare S ϝ} {L : Loans} {v : Later}
    (laws : Holders.Rules S) (world : S.logic.world = S.world)
    (promise : ∀ scope, PromisesModel S scope) (split : ∀ scope, SplitsModel S scope)
    (pass : h = held_by (by_fields laws a b) L v ∧ IsPresent L)
    (next
      : Reached X Γ purpose (through (right_lens L) v route.behind route)
          (held_by b (below .right L) (fun π => right_of (v π))) g)
    : Reached X Γ purpose route h g := by
  obtain ⟨rfl,ok⟩ := pass
  apply project_field laws world promise split _ (held_by b (below .right L) v) (right_lens L)
    (fun E scope => holding S a.form E scope (below .left L) (fun π => left_of (v π))) _ _ next
  · intro E σ scope
    apply Holders.finish (Holders.enter_pair laws a.form b.form E σ scope L v ok)
    exact frame (Holders.same (sep_comm _ _)) (entails_refl _)
  · intro E scope K w _
    exact Holders.leave_pair laws a.form b.form E scope (with_below .right K L)
      (fun π => left_of (v π)) w

section Parts
open Holders
variable {ϝ : Lifetime} {I : Type} {d : Part R I} {C : Cell R}

def by_part (B : LoanRules S) (inner : I → Bare S ϝ)
    (law : IsPart d S C (fun i => (inner i).cell))
    : Bare S ϝ :=
  ⟨_,_,around B (forms := fun i => (inner i).form) law (fun i => (inner i).holder)⟩

theorem part_way_back (B : LoanRules S) (inner : I → Bare S ϝ)
    (law : IsPart d S C (fun i => (inner i).cell))
    (E : Atoms) (start σ : Token) (s : Scope)
    (promise : ∀ scope, PromisesModel S scope) (split : SplitsModel S s)
    (purpose : Purpose) (route : Route S) (L : Loans) (v : Later) (i : I)
    (stays : StaysValid purpose d.IsValid L)
    : Entails
        (way_back E start σ s purpose route (held_by (by_part B inner law) L v)
          ∗ outside d S i E s L
          ∗ foreseen S s v
          ∗ S.observed
              (fun π => PutsBack (part_lens d i L) v π ∧ ValidUnlessBroken d L v π))
        (way_back E start σ s purpose (through (part_lens d i L) v route.behind route)
          (held_by (inner i) L (fun π => d.content (v π)))) := by
  let lens := part_lens d i L
  let valid := ValidUnlessBroken d L v
  let rest := outside d S i E s L ∗ S.observed valid
  have facts : Entails (S.observed (fun π => PutsBack lens v π ∧ valid π))
      (S.observed valid ∗ S.observed (PutsBack lens v)) :=
    (B.copy _).then' (frame (observation B.toRules (fun _ h => h.2))
      (observation B.toRules (fun _ h => h.1)))
  apply Entails.then' (frame (entails_refl _) (frame (entails_refl _)
    (frame (entails_refl _) facts)))
  apply Entails.then' _ (way_back_through_fields B.toRules E start σ s promise split
    purpose route (held_by (by_part B inner law) L v) (held_by (inner i) L v) lens rest _)
  · exact Holders.same (by unfold rest; ac_rfl)
  intro K w _
  let new := fun π => d.build i (w π)
  let loans := with_variant (d.label i) K L
  have shell : outside d S i E s L = outside d S i E s loans := by
    unfold loans
    cases d.label i <;> rfl
  have child : K = in_variant (d.label i) loans := in_with_variant _ _ _
  have obs : Entails (S.observed valid ∗ S.observed (IsKept purpose v new))
      (S.observed (ValidUnlessBroken d loans new)) := by
    apply B.both
    intro π ok kept clear
    have intact := (congrArg (has .a_break) (marks_with_variant (d.label i) K L)).trans clear
    exact stays_valid purpose _ L v new π stays intact (ok intact) kept
  apply Entails.then' _
    (leave_part B C d (fun j => (inner j).form) E s loans i w)
  unfold rest
  rw [sep_assoc]
  apply interchange.then'
  exact frame (frame (Holders.same shell)
    (Holders.same (congrArg (fun l => holding S (inner i).form E s l w) child))) obs

-- The outer tag is known conditionally on there being a variant. The
-- shell, even if lent, supplies the range proof needed to use that fact.
theorem in_fields {count : Nat} {rem : Nat → Shell R} {valid : Model → Ends → Prop}
    {L : Loans} {v : Later} (B : LoanRules S) (world : S.logic.world = S.world)
    (possible : ∀ P, Entails (S.observed P) (given (∃ π, P π) emp))
    (promise : ∀ scope, PromisesModel S scope) (split : ∀ scope, SplitsModel S scope)
    (inner : Nat → Bare S ϝ)
    (law : IsPart (variant_part count rem valid) S C (fun i => (inner i).cell))
    (k : Nat) (pass : h = held_by (by_part B inner law) L v ∧ IsPresent L)
    (stays : StaysValid purpose valid L)
    (known : Shows Γ (fun π => IsAtVariant count k (v π)))
    (next
      : Reached X Γ purpose
          (through (part_lens (variant_part count rem valid) k L) v route.behind route)
          (held_by (inner k) (in_variant k L) (fun π => right_of (v π))) g)
    : Reached X Γ purpose route h g := by
  obtain ⟨rfl,ok⟩ := pass
  constructor
  intro ended spot
  let d := variant_part count rem valid
  let E := atoms_of Γ ended
  let s := scope_at spot
  let T := tools S E spot.token
  let I := included S route.behind spot.bound
  let other := held (besides_variables X Γ)
  let root := held_by (by_part B inner law) L v
  let back := way_back E (with_atoms Γ.live Γ.token) spot.token s purpose route root
  let child := fun π => right_of (v π)
  let found := fun j π => PutsBack (part_lens d j L) v π ∧ ValidUnlessBroken d L v π
  let piece := fun j => outside d S j E s L ∗
    holding S (inner j).form E s (in_variant j L) child ∗ S.observed (found j)
  have select : Entails (someA piece ∗ other) (piece k ∗ other) := by
    rintro u r ⟨a,b,join,⟨j,p⟩,rest⟩
    have range : Entails (outside d S j E s L) (given (j < count) emp) :=
      shell_fact _ (fun _ _ h => ⟨h.choose,trivial⟩) (fun _ _ _ h => ⟨h.choose,trivial⟩)
    have existsThere := (discard.then' range) u a p
    have tag : Entails (piece j) (S.observed (found j)) := by
      unfold piece
      rw [← sep_assoc,sep_comm]
      exact discard
    have facts : Entails other (S.observed Γ.Facts) := by
      unfold other besides_variables
      simp only [held]
      rw [sep_comm]
      exact discard.then' discard
    have agree : Entails (S.observed (found j) ∗ S.observed Γ.Facts)
        (S.observed (fun _ => j = k)) := by
      apply B.both
      intro π f a
      have tagEq : v π = .pair (.number j) (right_of (v π)) := f.1
      have num : Builtin.variant_number (v π) = j := congrArg Builtin.variant_number tagEq
      exact num.symm.trans (known π a (by unfold HasSomeVariant; rw [num]; exact existsThere.choose))
    obtain ⟨⟨_,eq⟩,_⟩ := (agree.then' (possible _)) u r ⟨a,b,join,tag u a p,facts u b rest⟩
    exact ⟨a,b,join,eq ▸ p,rest⟩
  have enter : Steps S E spot.token (held_variable S E s root)
      (someA piece ∗ foreseen S s v ∗ foreseen S s child) :=
    on_each (enter_part B law (fun j => (inner j).form) E spot.token s L v ok)
      (foreseen_part B.toRules (promise s) (split s) right_of v)
  have restore := part_way_back B inner law E (with_atoms Γ.live Γ.token) spot.token s
    promise (split s) purpose route L v k stays
  constructor
  apply (next.it ended spot).it.update
  rw [world]
  change Entails (S.world ∗ T ∗ held_variable S E s root ∗ I ∗ back ∗ other)
    (upd (S.world ∗ T ∗ held_variable S E s (held_by (inner k) (in_variant k L) child) ∗ I ∗
      way_back E (with_atoms Γ.live Γ.token) spot.token s purpose
        (through (part_lens d k L) v route.behind route)
        (held_by (inner k) L child) ∗ other))
  rw [← sep_assoc S.world,← sep_assoc (S.world ∗ T)]
  apply upd_then (upd_frame enter)
  apply preserve
  apply Entails.then' _ (frame (entails_refl _) (frame (entails_refl _)
    (frame (entails_refl _) (frame (entails_refl _) (frame restore (entails_refl _))))))
  let keep := S.world ∗ T ∗ I ∗ back ∗ foreseen S s v ∗ foreseen S s child
  apply Entails.then' _ ((frame (entails_refl keep) select).then' _)
  · exact Holders.same (by unfold keep T; ac_rfl)
  · exact Holders.same (by unfold keep T piece found back root held_variable child d; ac_rfl)

end Parts
end Rattle.Typing.Rules
