-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Adequate/Books.antt
-- Reference: rattle/logic/sep/src/Adequate/Pool.antt
-- The pool, unused names and the persistent news of a fair execution.
module

public import Rattle.Logic.Sep.Adequate.Beds

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Trees
  Rattle.Triples

variable {R : Resources.{0}} {L : Logic R} {p : Program} {me : Nat} {f : Fold}

open Rattle.Triples.State Rattle.Ownership
variable {C : Type} {m : RunClaims} {w : World} {n : Nat} {v : View} {F : Pred C}
  {interpret : C → Pred C} {D : Declarations} {contracts : Contracts C}
local notation "M" => Typing.Setting.logic (Stored.setting interpret D m contracts)

variable {ts : List Thread} {t : Thread} {a : Plan} {news : News}

structure Stamp where
  plan : Plan
  pin : Option Berth := none
  scope : Scope := {}

structure Books where
  desk : Nat → Stamp
  news : News
  horizon : Nat

def Books.put (b : Books) (i : Nat) (s : Stamp) : Books :=
  { b with desk := fun j => if j = i then s else b.desk j }

def Seats (L : Logic R) (p : Program) (i : Nat) (w : World) (s : Stamp) (t : Thread)
    (P : Assertion R) :=
  Paced L p i s.scope t s.plan P
  ∧ (is_blocked w i = true → Entails P (Account L i (Strict L i s.scope) s.pin))

def chair (L : Logic R) (p : Program) (ts : List Thread) (w : World) (b : Books)
    (i : Nat) :=
  someA
    fun t =>
      someA
        fun P =>
          given (ts[i]? = some t ∧ Seats L p i w (b.desk i) t P)
            (at_view P (w.history.views i))

def rooms (L : Logic R) (p : Program) (ts : List Thread) (w : World) (b : Books) :=
  Ghost.each_below ts.length (chair L p ts w b)

def others (L : Logic R) (p : Program) (ts : List Thread) (w : World) (b : Books)
    (me : Nat) :=
  Ghost.each_below ts.length fun i => if i = me then emp else chair L p ts w b i

def unborn (C : Type) (k : Nat) :=
  halves_from C .owed [] k ∗ halves_from C .locals [] k ∗ halves_from C .stakes .vacant k

def enrolled_pool (L : Logic R) (k : Nat) :=
  Ghost.each_below k fun t => if t = 0 then emp else L.enrolled t

def funds (C : Type) (L : Logic (space C)) (k : Nat) (b : Books) :=
  enrolled_pool L k ∗ unborn C k ∗ heard L b.news ∗ supply C .horizons false b.horizon

def aside (L : Logic (space C)) (p : Program) (ts : List Thread) (w : World)
    (b : Books) (me : Nat) :=
  others L p ts w b me ∗ funds C L ts.length b

def Good (L : Logic (space C)) (p : Program) (ts : List Thread) (w : World)
    (n : Nat) (b : Books) :=
  Valid (rooms L p ts w b ∗ everything L w n ∗ L.mint ∗ funds C L ts.length b)

variable {b : Books} {A : Logic (space C)} {u : World}

theorem hole {k i : Nat} (e : i < k) (P : Nat → Assertion R)
    : Ghost.each_below k P
      = P i ∗ Ghost.each_below k (fun j => if j = i then emp else P j) := by
  induction k with
  | zero => contradiction
  | succ k ih =>
      rw [Ghost.each_below,Ghost.each_below]
      by_cases h : k = i
      · subst i
        rw [ite_eq_left rfl,emp_sep]
        congr 1
        suffices g : ∀ l, l ≤ k → Ghost.each_below l P =
            Ghost.each_below l (fun j => if j = k then emp else P j) from g k (Nat.le_refl _)
        intro l hl
        induction l with
        | zero => rfl
        | succ l ih =>
            rw [Ghost.each_below,Ghost.each_below,ite_eq_right (by omega),ih (by omega)]
      rw [ite_eq_right h,ih (by omega)]
      ac_rfl

theorem take_seat (h : Good A p ts w n b) (found : ts[me]? = some t)
    : ∃ P, Seats A p me w (b.desk me) t P ∧ AtSeat A w n me P (aside A p ts w b me) := by
  have lt := (List.getElem?_eq_some_iff.mp found).choose
  rw [Good,rooms,hole lt,sep_assoc] at h
  obtain ⟨t',h⟩ := h.extract
  obtain ⟨P,h⟩ := h.extract
  obtain ⟨⟨e,g⟩,live⟩ := h.fact
  rw [found] at e
  have E := Option.some.inj e
  subst t'
  refine ⟨P,g,?_⟩
  unfold AtSeat Live aside others
  exact Valid.permute (by ac_rfl) live

theorem fill_seat {P : Pred C} (found : ts[me]? = some t)
    (s : Seats A p me w (b.desk me) t P) (h : AtSeat A w n me P (aside A p ts w b me))
    : Good A p ts w n b := by
  have lt := (List.getElem?_eq_some_iff.mp found).choose
  rw [Good,rooms,hole lt,sep_assoc]
  have g : Entails (at_view P (w.history.views me)) (chair A p ts w b me) :=
    fun _ _ h => ⟨t,P,⟨found,s⟩,h⟩
  unfold aside others at h
  exact Valid.permute (by ac_rfl) (h.map g)

theorem each_mono {a b : Nat → Assertion R} {k : Nat}
    (h : ∀ i, i < k → Entails (a i) (b i))
    : Entails (Ghost.each_below k a) (Ghost.each_below k b) := by
  induction k with
  | zero => exact entails_refl _
  | succ k ih => exact frame (h k (by omega)) (ih fun i e => h i (by omega))

def Preserves (w u : World) (me : Nat) :=
  Growth w.history u.history ∧ ∀ i, i ≠ me → is_blocked u i = true → is_blocked w i = true

theorem rest_moves {s : Stamp} (g : Preserves w u me) (t : Thread)
    : Entails (others L p ts w b me) (others L p (ts.set me t) u (b.put me s) me) := by
  unfold others
  rw [List.length_set]
  apply each_mono
  intro i _
  by_cases e : i = me
  · simp [e]; exact entails_refl _
  simp only [ite_eq_right e]
  rintro _ _ ⟨x,P,⟨eq,h,z⟩,l⟩
  have d : (b.put me s).desk i = b.desk i := by simp [Books.put,e]
  refine ⟨x,P,⟨?_,?_⟩,P.mono (g.1 i) (R.right_unit _) l⟩
  · simpa [List.getElem?_set,Ne.symm e] using eq
  · rw [d]; exact ⟨h,fun a => z (g.2 i e a)⟩

theorem return_seat {P : Pred C} {s : Stamp} (lt : me < ts.length) (g : Preserves w u me)
    (seated : Seats A p me u s t P) (h : AtSeat A u n me P (aside A p ts w b me))
    : Good A p (ts.set me t) u n (b.put me s) := by
  apply fill_seat (me := me) (t := t) (P := P)
  · simp [lt]
  · simpa [Books.put] using seated
  have x : Valid (others A p ts w b me ∗ at_view P (u.history.views me) ∗
      everything A u n ∗ A.mint ∗ funds C A ts.length b) := by
    unfold AtSeat Live aside at h
    exact Valid.permute (by ac_rfl) h
  unfold AtSeat Live aside
  rw [List.length_set]
  change Valid (_ ∗ _ ∗ _ ∗ _ ∗ funds C A ts.length b)
  exact Valid.permute (by ac_rfl) (x.map (rest_moves (s := s) g t))

theorem bulletin : Broadcast M where
  toObjectiveState := (support interpret D m contracts).toObjectiveState
  hears := Ledger.twice_heard
  pays _ _ := Ledger.duplicate (t := .credits)

theorem listen
    : Entails (aside M p ts w b me)
        (at_view (heard M b.news) v ∗ aside M p ts w b me) := by
  have obj : Objective (heard M b.news) := by
    induction b.news with
    | nil => exact fun _ _ _ => id
    | cons z _ ih =>
        apply Objective.pair _ ih
        cases z with
        | is_kept _ => exact Objective.eitherA (fun _ _ _ => id) (fun _ _ _ => id)
        | is_visible n => cases n <;> exact fun _ _ _ => id
        | _ => exact fun _ _ _ => id
  rw [obj.at_eq]
  unfold aside funds
  apply (frame (entails_refl _) (frame (entails_refl _) (frame (entails_refl _)
    (frame (Ledger.twice_heard _) (entails_refl _))))).then'
  apply (show ∀ P Q : Pred C, P = Q → Entails P Q
          from by rintro _ _ rfl; exact entails_refl _)
  ac_rfl

theorem frontier : Frontier M b.horizon (aside M p ts w b me) := by
  apply Frontier.more
  apply Frontier.more
  apply Frontier.more
  apply Frontier.more
  rintro i l _ _ ⟨_,_,_,j,⟨q,h⟩,_,_,k,s,_⟩
  obtain ⟨_,bad,_⟩ := (j Table.horizons i 0 0).sub (h i 0 0)
    ((s i 0 0).extend (k Table.horizons i 0 0))
  simp only [ite_eq_left,l,Ghost.fragment] at bad
  cases bad

end Rattle.Sep.Adequate
