-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From typing/src/Cursor.antt and ownership/src/Stored/Setting.antt.
module

public import Rattle.Logic.Typing.Proofs.Context

@[expose] public section
namespace Rattle.Typing
open Rattle.Assertions Rattle.Ownership Rattle.Language Rattle.Sep.Statements
variable {D : Declarations} {R : Resources.{0}} {S : Setting R}

def included_by (S : Setting R) : List Nat → Lifetime → Lifetime → Assertion R
  | [], κ, β => given (κ ⊑ β) emp
  | a :: rest, κ, β => S.propped κ a ∗ included_by S rest (a :: κ) β

def included (S : Setting R) (κ β : Lifetime) :=
  someA fun reasons => included_by S reasons κ β

structure Spot (alive_now : Lifetime) where
  bound : Lifetime
  age : Nat
  floor : Nat
  token : Token
  extends_token : token.lifetime ⊑ alive_now
  reaches : token.lifetime ⊑ bound

def scope_at {κ} (spot : Spot κ) : Scope := ⟨spot.bound,spot.age,spot.floor⟩

inductive Purpose where
  | to_read
  | to_change

structure Route (S : Setting R) where
  behind : Lifetime
  may_leave : Loans → Bool
  variables : Loans → Later → Variables S

def IsKept : Purpose → Later → Later → Ends → Prop
  | .to_read, v, w, π => v π = w π
  | .to_change, _, _, _ => True

def handed_back (E : Atoms) (σ : Token) (scope : Scope) (purpose : Purpose)
    (h : Holding S) (L : Loans) (w : Later) :=
  tools S E σ
  ∗ held_variable S E scope (held_by h.bare L w)
  ∗ S.observed (IsKept purpose h.value w)

-- The resource set aside on the way in must restore all the variables
-- for any permitted loans and value on the way out.
def way_back (E : Atoms) (start σ : Token) (scope : Scope) (purpose : Purpose)
    (route : Route S) (h : Holding S) :=
  allA
    fun L =>
      allA
        fun w =>
          allA
            fun _ : route.may_leave L = true =>
              wand (S.world ∗ handed_back E σ scope purpose h L w)
                (upd (S.world ∗ tools S E start ∗ variables S E (route.variables L w)))

def at_cursor (X : Typing D R) (Γ : Context S) (purpose : Purpose)
    (route : Route S) (h : Holding S) (ended : List Nat) (spot : Spot (all_alive Γ))
    : Hypotheses R :=
  let E := atoms_of Γ ended
  let scope := scope_at spot
  [
    ("tools",tools S E spot.token),("place",held_variable S E scope h),
    ("included",included S route.behind spot.bound),
    ("back",way_back E (with_atoms Γ.live Γ.token) spot.token scope purpose route h)
  ]
  ++ besides_variables X Γ

structure Reached (X : Typing D R) (Γ : Context S) (purpose : Purpose)
    (route : Route S) (h : Holding S) (g : Assigned × Position R)
    : Prop where
  it
    : ∀ ended spot,
        Proof S.logic (activation S X) (at_cursor X Γ purpose route h ended spot) g

variable {X : Typing D R} {Γ : Context S} {g : Assigned × Position R} {purpose : Purpose}
  {route : Route S} {h : Holding S}

theorem staying (next : Reached X Γ purpose route h g)
    (ended : List Nat) (spot : Spot (all_alive Γ)) {Δ : Hypotheses R}
    (pre : Entails (held Δ) (held (at_cursor X Γ purpose route h ended spot)))
    : Proof S.logic (activation S X) Δ g :=
  ⟨(next.it ended spot).it.weaken pre⟩

theorem never_reached (possible : ∀ P, Entails (S.observed P) (given (∃ π, P π) emp))
    (shows : Shows Γ (fun _ => False))
    : Reached X Γ purpose route h g := by
  constructor
  intro ended spot
  constructor
  apply refute
  have drop {P Q : Assertion R} : Entails (P ∗ Q) Q :=
    (Holders.same (sep_comm P Q)).then' discard
  have bad : Entails (S.observed Γ.Facts) never := by
    intro u b obs
    obtain ⟨⟨π,f⟩,_⟩ := possible _ u b obs
    exact shows π f
  exact drop.then' (drop.then' (drop.then' (drop.then' (drop.then' (discard.then' bad)))))

structure Lens where
  loans : Loans → Loans
  may_leave : Loans → Bool
  get : Model → Model
  put : Model → Model → Model

def through (lens : Lens) (whole : Later) (behind : Lifetime) (route : Route S)
    : Route S :=
  ⟨
    behind,
    fun L => lens.may_leave L && route.may_leave (lens.loans L),
    fun L w => route.variables (lens.loans L) (fun π => lens.put (w π) (whole π))
  ⟩

def PutsBack (lens : Lens) (v : Later) (π : Ends) :=
  v π = lens.put (lens.get (v π)) (v π)

theorem kept_whole (purpose : Purpose) (lens : Lens) (v w : Later) (π : Ends)
    (round : PutsBack lens v π) (kept : IsKept purpose (fun ρ => lens.get (v ρ)) w π)
    : IsKept purpose v (fun ρ => lens.put (w ρ) (v ρ)) π := by
  cases purpose with
  | to_change => trivial
  | to_read => exact round.trans (congrArg (fun x => lens.put x (v π)) kept)

theorem foreseen_part {E : Atoms} {σ : Token} {scope : Scope} (laws : Holders.Rules S)
    (promise : PromisesModel S scope) (split : SplitsModel S scope)
    (get : Model → Model) (v : Later)
    : Steps S E σ (foreseen S scope v)
        (foreseen S scope v ∗ foreseen S scope (fun π => get (v π))) := by
  let part := fun π => get (v π)
  have project : Entails (has_model S v) (has_model S part) := by
    rintro u r ⟨m,h⟩
    refine ⟨get m,?_⟩
    simp only [emp_sep] at h ⊢
    exact Holders.observation laws (p := fun π => v π = m)
      (q := fun π => part π = get m) (fun _ e => congrArg get e) u r h
  apply Holders.then_step (foreseen_twice laws promise split v)
  apply Holders.on_each (Holders.pure_step (entails_refl _))
  apply Holders.cases_step
  intro f
  apply Holders.cases_step
  rintro ⟨names,combine,eq,reads⟩
  have same : Entails (ends_as S v f) (ends_as S part (fun π => get (f π))) :=
    Holders.observation laws fun _ e => congrArg get e
  have future := (laws.waits (age := scope.age) (κ := scope.bound) (fun _ => id)).then'
    (Holders.map_later laws project)
  apply Holders.then_step (Holders.pure_step (frame same future))
  apply Holders.finish
    (Holders.on_each (Holders.pure_step (entails_refl _)) (promise part))
  exact fun _ _ h => ⟨fun π => get (f π),
    ⟨names,fun xs => get (combine xs),fun π => congrArg get (eq π),
      fun π ρ e => congrArg get (reads π ρ e)⟩,h⟩

-- The return route can cross a borrow. Rebuilding then consumes the
-- inner tools and restores the outer ones, even at a different scope.
theorem way_back_through (laws : Holders.Rules S)
    (E : Atoms) (start σ τ : Token) (purpose : Purpose) (route : Route S)
    (h part : Holding S) (lens : Lens) (κ : Lifetime) (F : Assertion R)
    (outer inner : Scope) (promise : ∀ s, PromisesModel S s) (split : SplitsModel S inner)
    (widen
      : ∀ w, Entails (S.world ∗ foreseen S inner w) (upd (S.world ∗ foreseen S outer w)))
    (rebuild
      : ∀ L w,
          lens.may_leave L = true
          → Entails
              (S.world
                ∗ F
                ∗ tools S E τ
                ∗ holding S part.bare.form E inner L w
                ∗ foreseen S inner w
                ∗ S.observed
                    (IsKept purpose h.value (fun π => lens.put (w π) (h.value π))))
              (upd
                (S.world
                  ∗ tools S E σ
                  ∗ holding S h.bare.form E outer (lens.loans L)
                      (fun π => lens.put (w π) (h.value π)))))
    : Entails
        (way_back E start σ outer purpose route h
          ∗ F
          ∗ foreseen S outer h.value
          ∗ S.observed (PutsBack lens h.value))
        (way_back E start τ inner purpose (through lens h.value κ route)
          {part with value := fun π => lens.get (h.value π)}) := by
  intro u r has L w may v grows b t joined givenBack
  obtain ⟨partOk,outerOk⟩ := Bool.and_eq_true_iff.mp may
  let whole := fun π => lens.put (w π) (h.value π)
  let B := way_back E start σ outer purpose route h
  let V := foreseen S outer h.value
  let A := holding S part.bare.form E inner L w
  let K := S.observed (IsKept purpose (fun π => lens.get (h.value π)) w)
  let U := S.observed (PutsBack lens h.value)
  let kept := S.observed (IsKept purpose h.value whole)
  let rest := B ∗ F ∗ V ∗ U
  let output := S.world ∗ tools S E start ∗ variables S E (route.variables (lens.loans L) whole)
  let parent := holding S h.bare.form E outer (lens.loans L) whole
  have both : Entails (U ∗ K) (kept ∗ kept) :=
    (laws.both (kept_whole purpose lens h.value w)).then' (laws.copy _)
  have pick : Entails B (wand (S.world ∗ handed_back E σ outer purpose h (lens.loans L) whole)
      (upd output)) := fun _ _ back => back _ _ outerOk
  have restore : Entails (rest ∗ S.world ∗ tools S E τ ∗ (A ∗ foreseen S inner w) ∗ K)
      (upd output) := by
    have twice : Steps S E τ (foreseen S inner w) (foreseen S inner w ∗ foreseen S inner w) :=
      foreseen_twice laws (promise inner) split w
    have combine : Steps S E σ (foreseen S outer w ∗ V) (foreseen S outer whole) :=
      foreseen_both laws (promise outer) lens.put w h.value
    apply Entails.then' _ (upd_then (upd_frame (F := B ∗ F ∗ V ∗ A ∗ U ∗ K) twice) _)
    · exact Holders.same (by unfold rest; ac_rfl)
    apply Entails.then' (frame (entails_refl _) (frame (entails_refl _) (frame (entails_refl _)
      (frame (entails_refl _) (frame (entails_refl _) both)))))
    apply Entails.then' _ (upd_then (upd_frame (F := B ∗ V ∗ kept ∗ foreseen S inner w)
      (rebuild L w partOk)) _)
    · exact Holders.same (by unfold A kept whole; ac_rfl)
    apply Entails.then' _ (upd_then (upd_frame (F := B ∗ V ∗ kept ∗ tools S E σ ∗ parent)
      (widen w)) _)
    · exact Holders.same (by unfold parent whole; ac_rfl)
    apply Entails.then' _ (upd_then (upd_frame (F := B ∗ kept ∗ parent) combine) _)
    · exact Holders.same (by ac_rfl)
    apply Entails.then' _ ((frame pick (entails_refl _)).then' apply_wand)
    exact Holders.same (by unfold handed_back held_variable held_by parent kept; ac_rfl)
  exact restore v t ⟨r,b,joined,rest.mono grows (R.right_unit _) has,givenBack⟩

-- Structural projections keep the same token and scope.
theorem way_back_through_fields (laws : Holders.Rules S)
    (E : Atoms) (start σ : Token) (scope : Scope)
    (promise : ∀ s, PromisesModel S s) (split : SplitsModel S scope)
    (purpose : Purpose) (route : Route S) (h part : Holding S) (lens : Lens)
    (F : Assertion R)
    (rebuild
      : ∀ L w,
          lens.may_leave L = true
          → Entails
              ((F ∗ holding S part.bare.form E scope L w)
                ∗ S.observed
                    (IsKept purpose h.value (fun π => lens.put (w π) (h.value π))))
              (holding S h.bare.form E scope (lens.loans L)
                (fun π => lens.put (w π) (h.value π))))
    : Entails
        (way_back E start σ scope purpose route h
          ∗ F
          ∗ foreseen S scope h.value
          ∗ S.observed (PutsBack lens h.value))
        (way_back E start σ scope purpose (through lens h.value route.behind route)
          {part with value := fun π => lens.get (h.value π)}) := by
  apply way_back_through laws E start σ σ purpose route h part lens route.behind F scope
    scope promise split (fun _ => preserve (entails_refl _))
  intro L w may
  apply preserve
  apply frame (entails_refl _)
  apply Entails.then' _
    (frame (entails_refl _) ((discard (Q := foreseen S scope w)).then' (rebuild L w may)))
  exact Holders.same (by ac_rfl)

end Rattle.Typing
