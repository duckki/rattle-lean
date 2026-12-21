-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/typing/src/Holders/Part.antt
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

-- The label selects a loan subtree. The model projection must also work
-- when two choices have the same label, as for a stored pointer.
structure Part (R : Resources) (I : Type) where
  label : I → Nat
  shell : I → Shell R
  build : I → Model → Model
  content : Model → Model
  IsValid : Model → Ends → Prop

variable {I : Type} (d : Part R I) {cells : I → Cell R}

def casing (i : I) : Cell R :=
  ⟨fun _ => (d.shell i).owned,emp,fun α _ => (d.shell i).lent α⟩

def outside (S : Setting R) (i : I) (E : Atoms) (s : Scope) (L : Loans) :=
  shell S (casing d i) nil E s L

def built (z : I × Later) : Later := fun π => d.build z.1 (z.2 π)

def ValidUnlessBroken (L : Loans) (v : Later) (π : Ends) :=
  has .a_break (marks L) = false → d.IsValid (v π) π

def finside (S : Setting R) (forms : ∀ i, Form (cells i)) (E : Atoms) (s : Scope)
    (L : Loans) (z : I × Later) :=
  (outside d S z.1 E s L ∗ holding S (forms z.1) E s (in_variant (d.label z.1) L) z.2)
  ∗ S.observed (ValidUnlessBroken d L (built d z))

def part_form (S : Setting R) (C : Cell R) (forms : ∀ i, Form (cells i)) : Form C :=
  ⟨I × Later,built d,finside d S forms⟩

def taken_apart (cells : I → Cell R) (m : Model) :=
  someA
    fun i =>
      someA
        fun x =>
          given (m = d.build i x) ((d.shell i).owned ∗ (cells i).full x)

def lent_apart (S : Setting R) (cells : I → Cell R) (i : I) (x : Model)
    (α : Lifetime) (σ : Token) :=
  (d.shell i).lent α ∗ (cells i).lent α x ∗ alive S σ

structure IsPart (S : Setting R) (C : Cell R) (cells : I → Cell R) : Prop where
  can_share : ∀ i, CanShare S (d.shell i).owned (d.shell i).lent
  content_is : ∀ i x, d.content (d.build i x) = x
  take_apart : ∀ m, Entails (C.full m) (S.observed (d.IsValid m) ∗ taken_apart d cells m)
  put_together
    : ∀ i x,
        Entails
          (S.observed (d.IsValid (d.build i x)) ∗ (d.shell i).owned ∗ (cells i).full x)
          (C.full (d.build i x))
  emptied_together : ∀ i, Entails ((d.shell i).owned ∗ (cells i).empty) C.empty
  lent_together
    : ∀ i x α (σ : Token),
        σ.lifetime ⊑ α
        → Entails
            (S.world
              ∗ S.observed (d.IsValid (d.build i x))
              ∗ lent_apart d S cells i x α σ)
            (upd (S.world ∗ C.lent α (d.build i x) ∗ alive S σ))

structure IsPlainPart (S : Setting R) (C : Cell R) (cells : I → Cell R) : Prop where
  can_share : ∀ i, CanShare S (d.shell i).owned (d.shell i).lent
  content_is : ∀ i x, d.content (d.build i x) = x
  take_apart : ∀ m, Entails (C.full m) (taken_apart d cells m)
  put_together
    : ∀ i x, Entails ((d.shell i).owned ∗ (cells i).full x) (C.full (d.build i x))
  emptied_together : ∀ i, Entails ((d.shell i).owned ∗ (cells i).empty) C.empty
  lent_together
    : ∀ i x α (σ : Token),
        σ.lifetime ⊑ α
        → Entails (S.world ∗ lent_apart d S cells i x α σ)
            (upd (S.world ∗ C.lent α (d.build i x) ∗ alive S σ))

variable {d}

theorem always_holds (T : Rules S) {p} (h : ∀ π, p π) : Entails P (S.observed p ∗ P) := by
  rw [sep_comm]
  exact add_right (T.always h)

theorem plain_part (T : Rules S) (valid : ∀ m π, d.IsValid m π)
    (h : IsPlainPart d S C cells)
    : IsPart d S C cells where
  can_share := h.can_share
  content_is := h.content_is
  take_apart m := (h.take_apart m).then' (always_holds T (valid m))
  put_together i x := (same (sep_comm _ _)).then' (discard.then' (h.put_together i x))
  emptied_together := h.emptied_together
  lent_together i x α σ le :=
    (frame (entails_refl _) ((same (sep_comm _ _)).then' discard)).then'
      (h.lent_together i x α σ le)

theorem at_variant (k : Nat) (L : Loans) : at_path (variant k) L = in_variant k L := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
      simpa [variant,List.replicate_succ,at_path,in_variant] using ih (below .right L)

private theorem in_branch {deep ts} (k : Nat) (h : Without deep ts L)
    : Without deep ts (in_variant k L) :=
  at_variant k L ▸ without_below (variant k) h

private theorem unpack (law : IsPart d S C cells) (m : Model)
    : Entails (C.full m)
        (someA
          fun i =>
            someA
              fun x =>
                given (m = d.build i x)
                  (((d.shell i).owned ∗ (cells i).full x)
                    ∗ S.observed (d.IsValid m))) := by
  intro u r h
  obtain ⟨a,b,j,obs,i,x,eq,sub⟩ := law.take_apart m u r h
  exact ⟨i,x,eq,b,a,R.comm j,sub,obs⟩

private theorem put (law : IsPart d S C cells) (i : I) (x : Model)
    : Entails
        (((d.shell i).owned ∗ (cells i).full x) ∗ S.observed (d.IsValid (d.build i x)))
        (C.full (d.build i x)) :=
  (same (sep_comm _ _)).then' (law.put_together i x)

private theorem lend (law : IsPart d S C cells) (i : I) (x : Model) (α : Lifetime)
    (le : σ.lifetime ⊑ α)
    : Steps S E σ
        (((d.shell i).lent α ∗ (cells i).lent α x) ∗ S.observed (d.IsValid (d.build i x)))
        (C.lent α (d.build i x)) := by
  have loan := upd_frame (F := all_dead S E.ended) (law.lent_together i x α σ le)
  unfold Steps tools
  unfold lent_apart at loan
  simp only
  refine Eq.mp ?_ loan
  congr 1
  · ac_rfl
  · congr 1
    ac_rfl

variable (B : LoanRules S)
include B

private theorem content {d : Part R I} {i : I} {U : Model → Assertion R}
    {W : Model → Assertion R} (ok : has .a_break (marks L) = false)
    (put
      : ∀ x, Entails ((P ∗ U x) ∗ S.observed (d.IsValid (d.build i x))) (W (d.build i x)))
    : Entails ((P ∗ valued S U v) ∗ S.observed (ValidUnlessBroken d L (built d (i,v))))
        (valued S W (built d (i,v))) := by
  have e : Entails ((P ∗ valued S U v) ∗ S.observed (ValidUnlessBroken d L (built d (i,v))))
      (someA fun x => (P ∗ U x) ∗ ends_as S v (fun _ => x) ∗
        S.observed (ValidUnlessBroken d L (built d (i,v)))) := by
    rintro u r ⟨a,b,j,⟨c,f,k,hp,x,hx⟩,obs⟩
    exact ⟨x,(same (show (P ∗ U x ∗ ends_as S v (fun _ => x)) ∗
        S.observed (ValidUnlessBroken d L (built d (i,v))) = _ by ac_rfl)) u r ⟨a,b,j,⟨c,f,k,hp,hx⟩,obs⟩⟩
  intro u r h
  obtain ⟨x,xs,y,k,hx,hy⟩ := e u r h
  have obs : Entails (ends_as S v (fun _ => x) ∗ S.observed (ValidUnlessBroken d L (built d (i,v))))
      (S.observed (d.IsValid (d.build i x)) ∗
        ends_as S (built d (i,v)) (fun _ => d.build i x)) := by
    apply Entails.then' (frame (B.copy _) (entails_refl _))
    rw [sep_assoc,sep_comm]
    apply frame
    · exact B.both (fun π eq val => by change v π = x at eq; rw [← eq]; exact val ok)
    · exact observation B.toRules (fun _ eq => congrArg (d.build i) eq)
  exact ⟨d.build i x,((frame (entails_refl _) obs).then'
    ((same (sep_assoc _ _ _).symm).then' (frame (put x) (entails_refl _))))
    u r ⟨xs,y,k,hx,hy⟩⟩

private theorem share_content {i : I} {α : Lifetime} (d : Part R I)
    (law : IsPart d S C cells) (le : σ.lifetime ⊑ α) (ok : has .a_break (marks L) = false)
    : Steps S E σ
        (((d.shell i).lent α ∗ valued S ((cells i).lent α) v)
          ∗ S.observed (ValidUnlessBroken d L (built d (i,v))))
        (valued S (C.lent α) (built d (i,v))) := by
  let V := fun m => someA fun x => given (m = d.build i x)
    (((d.shell i).lent α ∗ (cells i).lent α x) ∗ S.observed (d.IsValid m))
  apply then_step (pure_step (content (B := B) (W := V) ok
    (fun x _ _ h => ⟨x,rfl,h⟩)))
  apply cases_step
  intro m
  apply cases_left
  intro x
  apply cases_left
  intro e
  subst m
  exact finish (keep (lend law i x α le) _) (fun _ _ h => ⟨_,h⟩)

private theorem inside_split (law : IsPart d S C cells) (forms : ∀ i, Form (cells i))
    (E : Atoms) (s : Scope) (L : Loans) (m : Model) (g : IsUnguarded L)
    : Entails (C.full m)
        (holding_apart S (part_form d S C forms) E s L (fun _ => m)) := by
  intro u r p
  obtain ⟨i,x,eq,base⟩ := unpack law m u r p
  subst m
  apply state_at B.toRules (built d) (finside d S forms E s L) (i,fun _ => x) u r
  apply frame _ _ u r base
  · exact frame (fun _ _ e => ⟨true,e⟩)
      (full B.toRules (forms i) E s x (in_branch _ g))
  · exact observation B.toRules (fun _ a _ => a)

theorem around {forms : ∀ i, Form (cells i)} (law : IsPart d S C cells)
    (h : ∀ i, Holder S ϝ (forms i))
    : Holder S ϝ (part_form d S C forms) := by
  let H := part_form d S C forms
  have pack E s L z := state_at B.toRules H.value (H.apart E s L) z
  constructor
  · intro m u r hm
    obtain ⟨i,x,_,p⟩ := unpack law m u r hm
    exact law.emptied_together i u r (frame (entails_refl _) ((h i).discard x) u r (discard u r p))
  · intro E F s L K z fit
    refine frame
      (frame (shell_weaken (fun _ => (fit.at_path []).readers _))
        (weaken (h _) (by rw [← at_variant]; rw [← at_variant]; exact fit_below _ fit)))
      ?_
    apply observation B.toRules
    intro π good same
    apply good
    cases e : has .a_break (marks L) with
    | false => rfl
    | true =>
        exact False.elim (Bool.false_ne_true (same.symm.trans ((fit.at_path []).broken e)))
  · intro E σ s L m _ g _
    exact pure_step (inside_split B law forms E s L m g)
  · intro E σ s L z use free
    refine finish (keep (on_each (shell_rejoin B (free.at_path [] trivial).2.1)
      (rejoin B.toRules (h _) use (in_branch _ free))) _)
      (content B (free.at_path [] trivial).2.2.2.1 (put law _))
  · intro E σ s L z write
    apply then_step (pure_step discard)
    exact finish (on_each (shell_rejoin B (write.at_path [] trivial).2.1)
      (vacate B.toRules (h _) (in_branch _ write))) (law.emptied_together _)
  · intro E σ s L z use may
    exact finish (keep (on_each (shell_tidy B)
      (tidy B.toRules (h _) use (by rw [← at_variant]; exact tidy_below _ may))) _) (pack _ _ _ z)
  · intro E s L z intact
    have later := B.later (age := s.age) (κ := s.bound)
      (entails_refl ((d.shell z.1).owned ∗ valued S (cells z.1).full z.2))
    exact (frame ((frame (shell_returns B)
      (returns B.toRules (h _) (in_branch _ intact))).then' later)
      (entails_refl _)).then' (later_frame B.toRules (scope := s)
        (content B (intact.at_path [] trivial).2.1 (put law _)))
  · intro E σ s L z α may
    obtain ⟨k,ends,read,keys⟩ := may.2.2.2
    have a : Steps S E σ (outside d S z.1 E s L) (outside d S z.1 E s L ∗ (d.shell z.1).lent α) :=
      shell_share (C := casing d z.1) (m := .number 0) (law.can_share z.1)
        may.2.2.1 (.still_out k (keys []) ends)
    have b := share B.toRules (h z.1) (v := z.2) (show MayShare ϝ E σ s (in_variant (d.label z.1) L) α by rw [← at_variant]; exact share_below _ may)
    apply then_step (on_each (finish (on_each a b) interchange) (pure_step (B.copy _)))
    apply then_step (pure_step interchange)
    exact on_each (pure_step (pack _ _ _ z)) (share_content B d law may.2.1
      (read.at_path [] trivial).2.2.1)
  · intro E σ s L z use settled
    have inside := settle B.toRules (h z.1) (v := z.2) (scope := s) (E := E) use
      (show IsSettled (in_variant (d.label z.1) L) by rw [← at_variant]; exact settled_below _ settled)
    apply finish (keep (on_each (pure_step (entails_refl _)) inside) _)
    rw [← sep_assoc (outside _ _ _ _ _ _),sep_assoc,sep_comm (has_model _ _),← sep_assoc]
    refine frame (pack _ _ _ z) ?_
    rintro u r ⟨m,a,b,j,hp,he⟩
    exact ⟨d.build z.1 m,a,b,j,hp,
      observation B.toRules (p := fun π => z.2 π = m)
        (fun π e => congrArg (d.build z.1) e) u b he⟩

-- Only presence is needed. The parent invariant may have been broken.
theorem enter_part (law : IsPart d S C cells) (forms : ∀ i, Form (cells i))
    (E : Atoms) (σ : Token) (s : Scope) (L : Loans) (v : Later) (ok : IsPresent L)
    : Steps S E σ (holding S (part_form d S C forms) E s L v)
        (someA
          fun i =>
            outside d S i E s L
            ∗ holding S (forms i) E s (in_variant (d.label i) L)
                (fun π => d.content (v π))
            ∗ S.observed
                (fun π =>
                  v π = d.build i (d.content (v π)) ∧ ValidUnlessBroken d L v π)) := by
  let A := part_form d S C forms
  let child := fun π => d.content (v π)
  have split : Steps S E σ (holding S A E s L v) (holding_apart S A E s L v) := by
    apply present B.toRules ok
    · intro m g
      exact pure_step ((frame (inside_split B law forms E s L m g) (entails_refl _)).then'
        (state_as B.toRules A.value (A.apart E s L) v (fun _ => m)))
    · exact fun z => pure_step fun _ _ h => ⟨z,h⟩
  apply finish split
  rintro u r ⟨⟨i,w⟩,p⟩
  let eq := fun π => v π = built d (i,w) π
  have inside (π : Ends) (e : eq π) : child π = w π :=
    (congrArg d.content e).trans (law.content_is i (w π))
  have child_eq : Entails (S.observed eq) (ends_as S child w) := observation B.toRules inside
  have parent : Entails (S.observed (ValidUnlessBroken d L (built d (i,w))) ∗ S.observed eq)
      (S.observed (fun π => v π = d.build i (child π) ∧ ValidUnlessBroken d L v π)) := by
    apply B.both
    intro π valid e
    refine ⟨e.trans (congrArg (d.build i) (inside π e).symm),?_⟩
    unfold ValidUnlessBroken
    rw [show v π = _ from e]
    exact valid
  refine ⟨i,?_⟩
  change (((outside d S i E s L ∗ holding S (forms i) E s (in_variant (d.label i) L) w) ∗
    S.observed (ValidUnlessBroken d L (built d (i,w)))) ∗ S.observed eq).holds u r at p
  apply (frame (entails_refl _) (B.copy eq)).then' _ u r p
  apply interchange.then'
  rw [sep_assoc (outside _ _ _ _ _ _),sep_assoc (outside _ _ _ _ _ _)]
  exact frame (entails_refl _) (frame
    ((frame (entails_refl _) child_eq).then'
      (state_as B.toRules (stance_value (forms i))
        (stance S (forms i) E s (in_variant (d.label i) L)) child w)) parent)

theorem leave_part (C : Cell R) (d : Part R I) (forms : ∀ i, Form (cells i))
    (E : Atoms) (s : Scope) (L : Loans) (i : I) (w : Later)
    : Entails (finside d S forms E s L (i,w))
        (holding S (part_form d S C forms) E s L (fun π => d.build i (w π))) :=
  (state_at B.toRules (built d) (finside d S forms E s L) (i,w)).then'
    (parts (A := part_form d S C forms))

end Rattle.Typing.Holders
