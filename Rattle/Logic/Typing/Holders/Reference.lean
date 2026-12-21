-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/typing/src/Holders/Reference.antt
-- Reference: rattle/logic/typing/src/Proofs/Holder.antt
module

public import Rattle.Logic.Assertions.Separation
public import Rattle.Logic.Typing.Holders.Pair
public import Rattle.Logic.Typing.Holders.Shell

@[expose] public section
namespace Rattle.Typing.Holders
open Rattle.Assertions Rattle.Ownership
variable {R : Resources.{0}} {S : Setting R} {ϝ : Lifetime} {σ : Token} {E F : Atoms}
  {scope : Scope} {L K : Loans} {C : Cell R} {A : Form C}
  {P Q X Y : Assertion R} {v w : Later}

structure Access where
  name : Nat
  lifetime : Lifetime
  age : Nat

def behind (s : Scope) (a : Access) : Scope :=
  ⟨s.bound ++ a.lifetime, s.age + a.age + 1, s.floor + a.name⟩

structure Parked where
  access : Access
  atoms : Atoms
  loans : Loans
  referent : Later

def mut_model (name : Nat) (x : Model) : Model :=
  .pair (.number name) (.pair x (.number 0))

def current (z : Parked) : Later := fun π => mut_model z.access.name (z.referent π)

-- Openings can extend the outside token. The return ticket holds the
-- guard and the resources needed to restore the original token.
structure Opening (σ : Token) (a : Access) where
  token : Token
  reaches : token.lifetime ⊑ a.lifetime
  extends_token : token.lifetime ⊑ σ.lifetime

structure Borrowing (R : Resources) where
  lifetime : Lifetime
  own : Model → Assertion R
  lent : Lifetime → Model → Assertion R
  target : Cell R
  parked : Scope → Parked → Assertion R → Assertion R
  ticket : Scope → Access → Atoms → Loans → Token → Token → Later → Assertion R

variable (b : Borrowing R)

def ref_cell : Cell R := ⟨b.own, emp, b.lent⟩

def referent (S : Setting R) (form : Form b.target) (s : Scope) (z : Parked) :=
  holding S form z.atoms (behind s z.access) (below .behind z.loans) z.referent

def ref_form (S : Setting R) (form : Form b.target) : Form (ref_cell b) where
  State := Parked
  value := current
  apart E s L z := given (Fits z.atoms z.loans E L) (b.parked s z (referent b S form s z))

-- Inside a reference the outside tools have been consumed. Taking
-- empty tools here reuses the ordinary separation and update laws.
def emptyToken : Token := ⟨[],fun _ => entire⟩
abbrev Transfer (S : Setting R) := Steps S ⟨[],[],emptyToken,0⟩ emptyToken

theorem transfer_iff : Transfer S P Q ↔ Entails (S.world ∗ P) (upd (S.world ∗ Q)) := by
  change Entails ((S.world ∗ emp ∗ emp) ∗ P) (upd ((S.world ∗ emp ∗ emp) ∗ Q)) ↔ _
  rw [sep_emp,sep_emp]

theorem passing_tools
    : Steps S E σ P Q ↔ Transfer S (tools S E σ ∗ P) (tools S E σ ∗ Q) := by
  rw [transfer_iff,← sep_assoc,← sep_assoc]
  rfl

def key (S : Setting R) (s : Scope) (a : Access) (E : Atoms) (L : Loans) (σ : Token)
    (o : Opening σ a) (v : Later) :=
  tools S E (halved o.token) ∗ b.ticket s a E L σ o.token v

def opened (S : Setting R) (s : Scope) (a : Access) (E : Atoms) (L : Loans) (σ : Token)
    (v : Later) (P : Assertion R) :=
  someA fun o => key b S s a E L σ o v ∗ P

-- The stored model records a formula for each parked payload. Other
-- interpretations may support arbitrary assertions directly.
structure AccessRules (S : Setting R)
    (supports : Scope → Parked → Assertion R → Prop := fun _ _ _ => True)
    : Prop where
  begin_borrow
    : ∀ {E} {σ : Token} {s : Scope} {L m},
        σ.lifetime ⊑ b.lifetime
        → IsUnguarded L
        → Transfer S (tools S E σ ∗ b.own m)
            (someA
              fun a : Access =>
                someA
                  fun x =>
                    given (m = mut_model a.name x)
                      (opened b S s a E L σ (fun _ => x) (b.target.full x)))
  unpark
    : ∀ {E} {σ : Token} {s L} {z : Parked} {P},
        σ.lifetime ⊑ b.lifetime
        → Fits z.atoms z.loans E L
        → Transfer S (tools S E σ ∗ b.parked s z P)
            (opened b S s z.access E L σ z.referent P)
  close
    : ∀ {E σ s a L v x} (o : Opening σ a),
        IsFree L
        → Transfer S (key b S s a E L σ o v ∗ b.target.full x ∗ ends_as S v (fun _ => x))
            (tools S E σ ∗ b.own (mut_model a.name x) ∗ ends_as S v (fun _ => x))
  park
    : ∀ {E F σ s a L v P} (o : Opening σ a),
        (F = E ∨ (F = {E with ended := []} ∧ IsUnguarded L))
        → supports s ⟨a,F,L,v⟩ P
        → (has .a_guard (marks L) = false
            → Entails P
                (S.eventually (behind s a).age (behind s a).bound
                  (valued S b.target.full v)))
        → Transfer S (key b S s a E L σ o v ∗ P) (tools S E σ ∗ b.parked s ⟨a,F,L,v⟩ P)
  later
    : ∀ s z P,
        Entails (b.parked s z P) (S.eventually s.age s.bound (valued S b.own (current z)))
  shorten
    : ∀ {E σ s a L v x α} (o : Opening σ a),
        Transfer S (key b S s a E L σ o v ∗ b.target.lent (a.lifetime ++ α) x)
          (key b S s a E L σ o v ∗ b.lent α (mut_model a.name x))

-- The ticket is framed around a step with the inner tools. This is
-- derived for every reference protocol, including the stored model.
theorem use_token {b : Borrowing R} {s a} (o : Opening σ a)
    (step : Steps S E (halved o.token) P Q)
    : Transfer S (key b S s a E L σ o v ∗ P) (key b S s a E L σ o v ∗ Q) := by
  unfold key
  rw [sep_assoc,sep_comm (b.ticket ..),← sep_assoc,
    sep_assoc (tools S E (halved o.token)) _ Q, sep_comm (b.ticket ..) Q,← sep_assoc _ Q]
  exact keep (passing_tools.mp step) _

theorem fits_trans (a : Fits E L F K) {G M} (b : Fits F K G M) : Fits E L G M := by
  constructor
  intro p
  have x := a.at_path p
  have y := b.at_path p
  exact ⟨fun α h => y.writers α (x.writers α h), fun α h => y.readers α (x.readers α h),
    fun h => y.moved (x.moved h),fun h => y.broken (x.broken h),x.guard.trans y.guard,
    fun k s e h => y.spare k s (x.guard.symm.trans e) (x.spare k s e h)⟩

theorem deeper {ts} (h : Without true ts L) : Without true ts (below .behind L) :=
  ⟨fun p e => h.at_path (.behind :: p) ⟨rfl,e⟩⟩

theorem ends_shorter {k : Key} {α β : Lifetime} (le : β ⊑ α) {live : List Live}
    (h : EndsBy live k α)
    : EndsBy live k β := by
  induction live with
  | nil => exact h
  | cons x xs ih =>
      obtain ⟨_,_⟩ := x
      rcases h with ⟨e,t⟩ | rest
      · exact .inl ⟨e,fun _ m => le _ (t _ m)⟩
      · exact .inr (ih rest)

theorem share_behind {a : Access} (o : Opening σ a) {α} (may : MayShare ϝ E σ scope L α)
    : MayShare ϝ E (halved o.token) (behind scope a) (below .behind L)
        (a.lifetime ++ α) := by
  obtain ⟨use,live,within,k,e,r,keys⟩ := may
  refine ⟨fun _ m => o.extends_token _ (use _ m),?_,?_,k,ends_shorter ?_ e,
    deeper r,fun p => keys (.behind::p)⟩
  · intro i m
    exact (List.mem_append.mp m).elim (o.reaches i) (fun x => o.extends_token i (live i x))
  · intro i m
    exact List.mem_append.mpr ((List.mem_append.mp m).elim
      (fun x => .inr (within i x)) Or.inl)
  · exact fun _ m => List.mem_append.mpr (.inr m)

section
variable {b} {A : Form b.target} {supports : Scope → Parked → Assertion R → Prop}
  (T : Rules S) (law : AccessRules b S supports) (h : Holder S ϝ A)
  (outlives : ϝ ⊑ b.lifetime)
  (store : ∀ s z, supports s z (referent b S A s z))
include law h outlives

theorem open_ref (z : Parked) (use : σ.lifetime ⊑ ϝ)
    : Transfer S (tools S E σ ∗ (ref_form b S A).apart E scope L z)
        (opened b S scope z.access E L σ z.referent
          (holding S A E (behind scope z.access) (below .behind L) z.referent)) := by
  rw [sep_comm]
  apply cases_left
  intro fit
  rw [sep_comm]
  apply then_step (law.unpark (fun _ m => use _ (outlives _ m)) fit)
  apply pure_step
  rintro u r ⟨o,x⟩
  exact ⟨o,frame (entails_refl _) (weaken h ⟨fun p => fit.at_path (.behind::p)⟩) u r x⟩

include T
include store in
omit outlives in
theorem park_ref {a : Access} (o : Opening σ a)
    (same_atoms : F = E ∨ (F = {E with ended := []} ∧ IsUnguarded L))
    (may : has .a_guard (marks L) = false → IsIntact (below .behind L))
    : Transfer S
        (key b S scope a E L σ o v ∗ holding S A F (behind scope a) (below .behind L) v)
        (tools S E σ
          ∗ holding_apart S (ref_form b S A) F scope L
              (fun π => mut_model a.name (v π))) := by
  apply finish (law.park o same_atoms (store scope ⟨a,F,L,v⟩) (fun no => returns T h (may no)))
  apply frame (entails_refl _)
  intro u r x
  exact ⟨⟨a,F,L,v⟩,r,R.unit,R.right_unit _,⟨fits_refl F L,x⟩,T.always (fun _ => rfl) u _ trivial⟩

omit law h outlives in
theorem under (f : Model → Model)
    : Entails (has_model S v) (has_model S (fun π => f (v π))) := by
  rintro u r ⟨x,p⟩
  exact ⟨f x,frame (entails_refl _) (observation T (fun _ e => congrArg f e)) u r p⟩

omit T law h outlives in
theorem may_park (s : IsSettled L) (no : has .a_guard (marks L) = false)
    : IsIntact (below .behind L) := by
  cases L with
  | only readers =>
      constructor
      intro p seen
      clear seen
      have eq : marks_at p (.only readers) = marks (.only readers) := by
        induction p with
        | nil => rfl
        | cons x p ih => exact ih
      change Lacks _ (marks_at p (.only readers))
      rw [eq]
      exact ⟨rfl,rfl,trivial⟩
  | node m l r b =>
      exact s.2.1.elim (fun x => False.elim (Bool.false_ne_true (no.symm.trans x))) id

include store in
theorem referring_with : Holder S ϝ (ref_form b S A) := by
  constructor
  · exact fun _ => forget
  · rintro E F s L K z fit _ _ ⟨e,p⟩
    exact ⟨fits_trans e fit,p⟩
  · intro E σ s L m use free intact
    rw [passing_tools]
    apply then_step (law.begin_borrow (s := s) (fun _ x => use _ (outlives _ x)) free)
    apply cases_step
    intro a
    apply cases_step
    intro x
    apply from_fact
    intro eq
    subst m
    apply cases_step
    intro o
    apply then_step _ (park_ref T law h store o (.inl rfl) (fun _ => deeper intact))
    exact pure_step (frame (entails_refl _)
      (full T A E (behind s a) x (deeper free)))
  · intro E σ s L z use free
    rw [passing_tools]
    apply then_step (open_ref law h outlives z use)
    apply cases_step
    intro o
    apply then_step (use_token o (rejoin T h (fun _ m => o.extends_token _ (use _ m))
      (deeper free)))
    rw [sep_comm]
    apply cases_left
    intro x
    rw [sep_comm]
    apply finish (law.close o free)
    apply frame (entails_refl _)
    intro u r p
    exact ⟨mut_model z.access.name x,frame (entails_refl _)
      (observation T (fun _ e => congrArg (mut_model z.access.name) e)) u r p⟩
  · exact fun _ _ _ _ _ _ => pure_step forget
  · intro E σ s L z use may
    rw [passing_tools]
    apply then_step (open_ref law h outlives z use)
    apply cases_step
    intro o
    have sub : MayTidy (below .behind L) :=
      ⟨deeper may.unguarded,fun p => may.is_whole (.behind::p)⟩
    exact then_step (use_token o (tidy T h (fun _ x => o.extends_token _ (use _ x)) sub))
      (park_ref T law h store o (.inr ⟨rfl,may.unguarded⟩)
        (fun _ => ⟨fun p _ => may.is_whole [] p⟩))
  · rintro E s L z _ u r ⟨_,p⟩
    exact law.later s z _ u r p
  · intro E σ s L z α may
    rw [passing_tools]
    apply then_step (open_ref law h outlives z may.1)
    apply cases_step
    intro o
    apply then_step (use_token o (share T h (share_behind o may)))
    obtain ⟨_,_,read,_⟩ := may.2.2.2
    have ok : IsIntact (below .behind L) := deeper ⟨fun p e => (read.at_path p e).2⟩
    rw [← sep_assoc,sep_comm]
    apply cases_left
    intro x
    have e := law.shorten (E := E) (s := s) (L := L) (v := z.referent) (x := x) (α := α) o
    rw [sep_comm (key _ _ _ _ _ _ _ _ _),← sep_assoc,sep_comm,sep_assoc,← sep_assoc]
    rw [sep_comm (ends_as _ _ _)]
    apply then_step (finish (keep e _) interchange)
    rw [← sep_assoc (tools S E σ)]
    apply finish (keep (park_ref T law h store o (.inl rfl) (fun _ => ok)) _)
    apply frame (entails_refl _)
    intro u r p
    exact ⟨mut_model z.access.name x,frame (entails_refl _)
      (observation T (fun _ t => congrArg (mut_model z.access.name) t)) u r p⟩
  · intro E σ s L z use settled
    rw [passing_tools]
    apply then_step (open_ref law h outlives z use)
    apply cases_step
    intro o
    have below_settled : IsSettled (below .behind L) := by
      cases L with
      | only => exact settled
      | node => exact settled.2.2.2.2
    apply then_step (use_token o (settle T h (fun _ x => o.extends_token _ (use _ x))
      below_settled))
    rw [← sep_assoc]
    rw [← sep_assoc (tools S E σ)]
    exact finish (keep (park_ref T law h store o (.inl rfl) (may_park settled)) _)
      (frame (entails_refl _) (under T (mut_model z.access.name)))

end

theorem referring {b : Borrowing R} {A : Form b.target} (T : Rules S)
    (law : AccessRules b S) (h : Holder S ϝ A) (outlives : ϝ ⊑ b.lifetime)
    : Holder S ϝ (ref_form b S A) :=
  referring_with T law h outlives (fun _ _ => trivial)

end Rattle.Typing.Holders
