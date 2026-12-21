-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Adequate/Seats.antt
-- Reference: rattle/logic/sep/src/Adequate/Books.antt
-- New threads keep the enrollment receipt until the program ends.
module

public import Rattle.Logic.Sep.Adequate.Motion

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Trees
  Rattle.Triples

variable {R : Resources.{0}} {L : Logic R} {p : Program} {me : Nat} {f : Fold}

open Rattle.Triples.State Rattle.Ownership
variable {C : Type} {m : RunClaims} {w : World} {n : Nat} {v : View} {F : Pred C}
  {interpret : C → Pred C} {D : Declarations} {contracts : Contracts C}
local notation "M" => Typing.Setting.logic (Stored.setting interpret D m contracts)

open Machine.Thread
variable {ts us : List Thread} {t s : Thread} {a : Plan} {b : Books} {u : World}
  {A : Logic (space C)} {i : Invocation}

theorem unborn_at {k : Nat} (l : k ≤ me)
    : Entails (unborn C k) (obligations C me []) := by
  apply discard.then'
  have div : Entails (halves_from C .owed [] k)
      (obligations C me [] ∗ owns C .owed (fun j _ _ =>
        if j ≠ me ∧ k ≤ j then some (.half .whole,[]) else none)) := by
    apply Ghost.split
    intro j _ _
    by_cases e : j = me
    · subst j; simp [l]; exact .to_first _
    · simp [e]; exact .to_second _
  exact div.then' discard

theorem unborn_awake (h : Good M p ts w n b) : is_blocked w ts.length = false := by
  cases e : is_blocked w ts.length with
  | false => rfl
  | true =>
      rw [Good,sep_comm,sep_assoc] at h
      obtain ⟨book,G,h,_⟩ := Ledger.inspect h
      have a : Valid (pages C book ∗ sleep_state C w.sleepers w.history.woken ∗
          obligations C ts.length []) := by
        obtain ⟨r,x,y,j,hx,_,z,k,_,a,c,l,ha,hc⟩ := h
        have get : Entails (funds C M ts.length b) (obligations C ts.length []) :=
          Ledger.right.then' (discard.then' (unborn_at (Nat.le_refl _)))
        refine ⟨r,x,y,j,hx,?_⟩
        apply (sleep_state C w.sleepers w.history.woken ∗ obligations C ts.length []).mono
          (fun _ => id) ((space C).comm k)
        exact ⟨a,c,l,ha,(Ledger.right.then' (discard.then' (Ledger.right.then' get))) _ _ hc⟩
      rcases Ledger.blocked_debt (pin := none) (strict := True) (interpret := interpret)
          (D := D) (m := m) (contracts := contracts) a e (fun _ _ g => ⟨[],g⟩) with h|⟨_,z,_⟩
      · exact False.elim (h.1 trivial)
      · contradiction

theorem funded {k : Nat} (v : View)
    : Entails (unborn C k)
        (at_view ((M).thread_start k ∗ (M).vacant_stake k) v ∗ unborn C (k + 1)) := by
  apply (frame next_half (frame next_half next_half)).then'
  change Entails _ (((obligations C k [] ∗ var C .locals k (.half .whole) []) ∗
    var C .stakes k (.half .whole) .vacant) ∗ unborn C (k+1))
  unfold unborn obligations
  apply (show ∀ P Q : Pred C, P = Q → Entails P Q from by rintro _ _ rfl; exact entails_refl _)
  ac_rfl

theorem with_child {d : Stamp} {child : Thread} {P : Pred C}
    (h : Seats A p ts.length w d child P) (pos : 0 < ts.length)
    : Entails
        (at_view P (w.history.views ts.length)
          ∗ A.enrolled ts.length
          ∗ rooms A p ts w b
          ∗ enrolled_pool A ts.length)
        (rooms A p (ts ++ [child]) w (b.put ts.length d)
          ∗ enrolled_pool A (ts ++ [child]).length) := by
  simp only [rooms,enrolled_pool,List.length_append,List.length_singleton,
    Ghost.each_below]
  rw [ite_eq_right (Nat.ne_of_gt pos)]
  rw [← sep_assoc,sep_comm (at_view _ _),sep_assoc,sep_comm (A.enrolled _),sep_assoc,
    sep_comm (A.enrolled _) (Ghost.each_below _ _)]
  rw [← sep_assoc,← sep_assoc,sep_assoc (_ ∗ _)]
  apply frame _ (entails_refl _)
  apply frame
  · intro v r hp
    refine ⟨child,P,⟨by simp,?_⟩,hp⟩
    simpa [Books.put] using h
  apply each_mono
  intro i l
  simp [chair,List.getElem?_append_left l,Books.put,Nat.ne_of_lt l]
  exact entails_refl _

set_option maxHeartbeats 1200000 in
theorem birth {K : Bool → Pred C} {J : Pred C} (bodies : Bodies M p)
    (good : Good M p ts w n b) (lt : me < ts.length) (awake : is_blocked w me = false)
    (lim : Allowed M me (b.desk me).scope f)
    (next : Paced M p me (b.desk me).scope s a (K true ∗ J))
    (move : Took M p ts w n b me a)
    (h : AtSeat M w n me (allA (spawns M f i K) ∗ J) (aside M p ts w b me))
    : Advanced M p ts w n b me (ts.set me s ++ [new_thread i]) (new_world w me ts.length)
        n := by
  let k := ts.length
  let v := w.history.views me
  let u := new_world w me k
  let B := (M).thread_start k ∗ (M).vacant_stake k
  let E := starts M f k i (finishes M ⟨k,f⟩)
  let Z := others M p ts w b me ∗ enrolled_pool M k ∗ heard M b.news ∗ supply C .horizons false b.horizon
  have pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) lt
  have grow : Preserves w u me := ⟨learned _ _ _,fun _ _ => id⟩
  have inh : Grows v (u.history.views k) := by
    intro z e
    simp [u,new_world,Machine.learn,Machine.join,eqb,
      show w.history.views me z = true from e]
  have action := (separate h).specialize (some ⟨k,pos⟩)
  have start : Valid (unborn C k ∗ at_view (wand B
      (shift M (((M).enrolled k ∗ E) ∗ K true))) v ∗ everything M w n ∗ (M).mint ∗
        at_view J v ∗ Z) := by
    rw [spawns] at action
    dsimp only [B,E,v,Z,k,aside,funds] at *
    exact Valid.permute (by ac_rfl) action
  have x : Valid (at_view (wand B (shift M (((M).enrolled k ∗ E) ∗ K true))) v
        ∗ at_view B v ∗ everything M w n ∗ (M).mint ∗
        at_view J v ∗ Z ∗ unborn C (k+1)) :=
    Valid.permute (by ac_rfl) (start.map (funded v))
  let S := support interpret D m contracts
  have y := change_world (S.learn w n me k) (shift_live S.toObjectiveState x.applyAt)
  obtain ⟨op,first⟩ := first_budget bodies k {limit := (b.desk me).scope.limit} i
  let child : Stamp := ⟨[op,endingJob],none,{limit := (b.desk me).scope.limit}⟩
  let parent : Stamp := ⟨a,none,(b.desk me).scope⟩
  let c := b.put me parent
  let d := c.put k child
  have cs : Seats M p k u child (new_thread i) E := by
    have lax : ¬ Strict M k child.scope := fun e => Nat.ne_of_gt pos ((e.2.resolve_right (by simp [child])).1)
    refine ⟨.weaken ?_ (launch ⟨lim.1,(fun e => False.elim (lax e)),lim.limited⟩ rfl first),?_⟩
    · rintro _ _ ⟨z,inc,g⟩
      exact ⟨z,⟨inc,fun h => False.elim (lax h)⟩,g⟩
    · intro e
      exact False.elim (Bool.noConfusion ((unborn_awake good).symm.trans e))
  have pa : Entails (at_view (K true ∗ J) v) (chair M p (ts.set me s) u c me) := by
    intro _ r hr
    refine ⟨s,K true ∗ J,⟨by simp [lt],?_⟩,(K true ∗ J).mono (grow.1 me) ((space C).right_unit _) hr⟩
    simp only [c,Books.put,ite_eq_left]
    exact ⟨next,fun e => False.elim (Bool.noConfusion (awake.symm.trans e))⟩
  have put : Entails (at_view (K true ∗ J) v ∗ others M p ts w b me)
      (rooms M p (ts.set me s) u c) := by
    unfold rooms
    rw [hole (i := me) (by simpa using lt)]
    exact frame pa (rest_moves grow s)
  have ch : Entails (at_view E v) (at_view E (u.history.views k)) :=
    fun _ _ => E.mono inh ((space C).right_unit _)
  have join := with_child (b := c) (ts := ts.set me s) (child := new_thread i)
    (P := E) (w := u) (d := child) (A := M) (p := p) (by simpa using cs) (by simpa using pos)
  simp only [List.length_set] at join
  have ok : Good M p (ts.set me s ++ [new_thread i]) u n d := by
    let H := everything M u n ∗ (M).mint ∗ unborn C (k+1) ∗ heard M b.news ∗
      supply C .horizons false b.horizon
    have l : Valid ((at_view E v ∗ (M).enrolled k ∗
        (at_view (K true ∗ J) v ∗ others M p ts w b me) ∗ enrolled_pool M k) ∗ H) := by
      rw [Live,at_sep,at_sep] at y
      have obj : at_view ((M).enrolled k) v = (M).enrolled k := rfl
      rw [obj] at y
      rw [at_sep (K true)]
      unfold H
      unfold Z at y
      exact Valid.permute (by ac_rfl) y
    have result := (l.map (frame ch (frame (entails_refl _) (frame put (entails_refl _))))).map join
    unfold Good funds
    simp only [List.length_append,List.length_singleton,List.length_set,d,c,Books.put,H,k]
      at *
    exact Valid.permute (by ac_rfl) result
  refine ⟨
    d,
    ok,
    rfl,
    ⟨?_,by simp,id,?_⟩,
    by simpa [d,c,Books.put,k,Nat.ne_of_lt lt,parent] using move,
    ?_
  ⟩
  · intro j
    by_cases e : j = k
    · subst j; right; exact ⟨Nat.le_refl _,by simp [d,Books.put,child],me,by simp [d,Books.put,child]⟩
    left
    simp only [d,c,Books.put,ite_eq_right e]
    by_cases a : j = me <;> simp [a,parent]
  · intro j l
    simp only [d,c,Books.put,k,ite_eq_right (Nat.ne_of_lt l)]
    by_cases h : j = me
    · subst j; right; simpa [parent] using move
    left; simp [h]
  intro i l lt
  simp only [List.length_append,List.length_singleton,List.length_set] at lt
  have eq : i = k := by unfold k; omega
  simp [eq,d,Books.put,child]

end Rattle.Sep.Adequate
