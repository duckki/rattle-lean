-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Adequate/Plans.antt
-- Reference: rattle/logic/sep/src/Adequate/Traps.antt
-- Exposing a tree instruction while retaining the intervening plan moves.
module

public import Rattle.Logic.Sep.Adequate.Paced

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Trees
  Rattle.Triples

variable {R : Resources.{0}} {L : Logic R} {p : Program} {me : Nat} {f : Fold}

open Machine.Thread
variable {scope : Scope} {w : World} {n : Nat} {F P Q J : Assertion R} {t : Thread}
  {news : News} {a b rest : Plan} {cs : List Caller}

structure Broadcast (L : Logic R) : Prop extends ObjectiveState L where
  hears : ∀ news, Entails (heard L news) (heard L news ∗ heard L news)
  pays : ∀ i m, Entails (L.posted i m) (L.posted i m ∗ L.posted i m)

abbrev AtSeat (L : Logic R) (w : World) (n me : Nat) (P F : Assertion R) :=
  Live L w n (w.history.views me) P F

def Sitting (L : Logic R) (p : Program) (me : Nat) (scope : Scope) (w : World) (n : Nat)
    (F : Assertion R) (t : Thread) (a : Plan) :=
  ∃ P, Paced L p me scope t a P ∧ AtSeat L w n me P F

def Shows (L : Logic R) (p : Program) (me : Nat) (scope : Scope) (w : World) (n : Nat)
    (F : Assertion R) (t : Thread) (a : Plan) (owes : List Obligation)
    (paid : Assertion R) :=
  ∃ P,
    Paced L p me scope t a P
    ∧ Entails P (L.obligations me owes)
    ∧ AtSeat L w n me (paid ∗ P) F

def CanRetry (L : Logic R) (p : Program) (me : Nat) (scope : Scope) (w : World) (n : Nat)
    (F : Assertion R) (t : Thread) (a : Plan) (own : Patience) (old : News) :=
  ∃ e : Excuse own old, Shows L p me scope w n F t a e.owes (payment L e.source)

def CanReset (L : Logic R) (p : Program) (me : Nat) (scope : Scope) (w : World) (n : Nat)
    (F : Assertion R) (t : Thread) (a : Plan) :=
  ¬ Strict L me scope ∧ Shows L p me scope w n F t a [] emp

abbrev LocalMove (L : Logic R) (p : Program) (me : Nat) (scope : Scope) (w : World)
    (n : Nat) (F : Assertion R) (news : News) (t : Thread) (a b : Plan) :=
  Move news (CanRetry L p me scope w n F t a) (CanReset L p me scope w n F t a) a b

inductive Unfolds (L : Logic R) (p : Program) (me : Nat) (scope : Scope) (w : World)
    (n : Nat) (F : Assertion R) (news : News) (t : Thread)
    : Plan → Prop where
  | now {a : Plan} {P : Assertion R}
    : Exposed L p me scope t a P → AtSeat L w n me P F
      → Unfolds L p me scope w n F news t a
  | later {a b : Plan}
    : Sitting L p me scope w n F t a → LocalMove L p me scope w n F news t a b
      → Unfolds L p me scope w n F news t b → Unfolds L p me scope w n F news t a

theorem Unfolds.here (h : Unfolds L p me scope w n F news t a)
    : Sitting L p me scope w n F t a := by
  cases h with
  | now g l => exact ⟨_,g.paced,l⟩
  | later s => exact s

theorem pop {job : Job} (h : Offers job []) {r : Plan}
    {can : Patience → News → Prop} {lax : Prop}
    : Move news can lax (job :: r) r :=
  Move.pick (b := []) h

theorem pop_tick {r : Plan} {can : Patience → News → Prop} {lax : Prop}
    : Move news can lax (tick :: r) r :=
  pop (job := tick) (.inl rfl)

theorem expose {job : Job} {O : Line R} {s : Computation}
    (lim : Allowed L me scope f) (money : Budget L p me f job)
    (tail : ∀ u, Paced L p me scope (at_node (root u) cs) rest (O u ∗ J))
    (h : AtSeat L w n me (tree_rule L ⟨me,f⟩ O s ∗ J) F)
    : Unfolds L p me scope w n F news (at_node (root s) cs) (job :: rest) := by
  unfold tree_rule at h
  generalize root s = node at *
  cases node with
  | ret | fault => exact False.elim (Valid.impossible (separate h))
  | choose arity k =>
      have offer : Offers job [] := by cases money; assumption
      exact .now (.choose (I := O) offer fun i => tail (k i)) h
  | op op k =>
      obtain ⟨allow,l⟩ := (separate h).factAt
      exact .now (.action lim (.usual money allow) (fun x => tail (k x))) (combine l)

theorem free_out : Entails (free L me P) P := by
  rintro v r ⟨a,b,j,x,y⟩
  exact y v (fun _ => id) a r (R.comm j) x

theorem offer_news (v : View)
    (supply : Entails F (at_view (heard L news) v ∗ F))
    (h : Live L w n v (wand (heard L news) P ∗ J) F)
    : Live L w n v (P ∗ J) F := by
  have x : Valid (F ∗ at_view (wand (heard L news) P) v ∗ at_view J v ∗
      everything L w n ∗ L.mint) := by
    rw [Live,at_sep] at h
    exact Valid.permute (by ac_rfl) h
  have y : Valid (at_view (wand (heard L news) P) v ∗ at_view (heard L news) v ∗
      everything L w n ∗ L.mint ∗ at_view J v ∗ F) :=
    Valid.permute (by ac_rfl) (x.map supply)
  exact combine y.applyAt

theorem Broadcast.paid (o : Broadcast L) {own m} (s : Source own m)
    : Entails (payment L s) (payment L s ∗ payment L s) := by
  cases s with
  | its_own => rw [payment,sep_emp]; exact entails_refl _
  | _ => exact o.pays _ _

set_option maxHeartbeats 1200000 in
theorem unroll (o : Broadcast L) {op : Job} {I O : Line R} {s : Computation}
    (supply : Entails F (at_view (heard L news) (w.history.views me) ∗ F))
    (lim : Allowed L me scope f) (money : Budget L p me f op)
    (d : Rated L ⟨me,f⟩ op I O a)
    (tail : ∀ u, Paced L p me scope (at_node (root u) cs) rest (O u ∗ J))
    (ready
      : ∀ u,
          ¬ Arrived scope (at_node (root u) cs)
          → AtSeat L w n me (O u ∗ J) F
          → Unfolds L p me scope w n F news (at_node (root u) cs) rest)
    (outside : ¬ Arrived scope (at_node (root s) cs)) (h : AtSeat L w n me (I s ∗ J) F)
    : Unfolds L p me scope w n F news (at_node (root s) cs) (a ++ rest) := by
  induction d generalizing s rest with
  | done => exact ready _ outside h
  | ghost e =>
      exact .later ⟨_,.run s lim money (.ghost e) tail,h⟩ pop_tick
        (ready _ outside (combine (ghost_live o.toObjectiveState ((separate h).mapAt (e s)))))
  | step e => exact expose lim money tail (h.mapAt (frame (e s) (entails_refl _)))
  | seq d g ih jh =>
      rw [List.append_assoc]
      exact ih (fun u => .run u lim money g tail) (fun u no h => by
        exact jh tail ready no h) outside h
  | cases e each ih =>
      obtain ⟨i,x⟩ := ((separate h).mapAt (e s)).extractAt
      exact .later ⟨_,.run s lim money (.cases e each) tail,h⟩
        (.pick (.inr ⟨i,rfl⟩)) (ih i tail ready outside (combine x))
  | @wait I O own top old body e d _ =>
      have here : Sitting L p me scope w n F (at_node (root s) cs)
          (.wait own (fun n => op :: body n) old :: rest) :=
        ⟨_,.run s lim money (.wait e d) tail,h⟩
      obtain ⟨b,hb⟩ := ((separate h).mapAt (e s)).extractAt
      cases b with
      | true => exact .later here .leave (ready s outside (combine hb))
      | false =>
          obtain ⟨exc,x⟩ := hb.extractAt
          let Z :=
            fun u =>
              allA fun later => wand (heard L later) (tree_rule L ⟨me,f⟩ (top later) u)
          let K := fun u => payment L exc.source ∗ L.obligations me exc.owes ∗
            wand (L.obligations me exc.owes) (Z u)
          have again : Rated L ⟨me,f⟩ op K O [.wait own (fun n => op :: body n) old] :=
            .wait (fun _ _ _ y => ⟨false,exc,y⟩) d
          have can : CanRetry L p me scope w n F (at_node (root s) cs)
              (.wait own (fun n => op :: body n) old :: rest) own old := by
            refine ⟨exc,_,.run s lim money again tail,discard.then' (Ledger.right.then' discard),?_⟩
            have g : Entails (K s ∗ J) (payment L exc.source ∗ K s ∗ J) := by
              unfold K
              rw [sep_assoc,← sep_assoc (payment L exc.source) (payment L exc.source)]
              exact frame (o.paid _) (entails_refl _)
            exact (combine x).mapAt g
          have z : AtSeat L w n me (wand (heard L news)
              (tree_rule L ⟨me,f⟩ (top news) s) ∗ J) F :=
            combine ((x.mapAt (Ledger.right.then' (fun v r ⟨a,b,j,x,y⟩ => y v (fun _ => id) a r (R.comm j) x))).specialize news)
          refine .later here (.again can) ?_
          have back
              : Rated L ⟨me,f⟩ op
                  (fun u => either (O u) (retry L ⟨me,f⟩ own top news u)) O
                  [.wait own (fun n => op :: body n) news] :=
            .wait (fun _ => entails_refl _) d
          apply expose lim money _ (offer_news _ supply z)
          intro u
          exact .run u lim money (d news) (fun v => .run v lim money back tail)
  | @«repeat» I O top a lax e d _ =>
      have here : Sitting L p me scope w n F (at_node (root s) cs) (.jump :: rest) :=
        ⟨_,.run s lim money (.repeat lax e d) tail,h⟩
      obtain ⟨b,hb⟩ := ((separate h).mapAt (e s)).extractAt
      cases b with
      | true => exact .later here .finish (ready s outside (combine hb))
      | false =>
          let K := fun u => free L me (tree_rule L ⟨me,f⟩ top u)
          have again : Rated L ⟨me,f⟩ op K O [.jump] :=
            .repeat lax (fun _ _ _ y => ⟨false,y⟩) d
          have can
              : CanReset L p me scope w n F (at_node (root s) cs) (.jump :: rest) := by
            refine ⟨fun h => lax (lim.2 h),_,.run s lim money again tail,discard.then' discard,?_⟩
            rw [emp_sep]
            exact combine hb
          have back : Rated L ⟨me,f⟩ op (fun u => either (O u) (K u)) O [.jump] :=
            .repeat lax (fun _ => entails_refl _) d
          refine .later here (.jump can) (b := op :: (a ++ .jump :: rest)) ?_
          exact expose lim money
            (fun u => .run u lim money d (fun v => .run v lim money back tail))
            (combine (hb.mapAt (free_out (L := L) (me := me))))

theorem prepare (o : Broadcast L)
    (supply : Entails F (at_view (heard L news) (w.history.views me) ∗ F))
    (awake : awaken me w = w)
    (outside : ¬ Arrived scope t) (h : Sitting L p me scope w n F t a)
    : Unfolds L p me scope w n F news t a := by
  obtain ⟨P,good,live⟩ := h
  induction good with
  | arrived e => exact False.elim (outside e)
  | weaken e _ ih => exact ih outside (live.mapAt e)
  | run s lim money d tail ih => exact unroll o supply lim money d tail ih outside live
  | ret s _ ih =>
      obtain ⟨x,hx⟩ := (separate live).extractAt
      obtain ⟨eq,g⟩ := hx.factAt
      subst s
      exact ih x outside (combine g)
  | resume h _ => exact .now (.resume h) live
  | action l a g _ => exact .now (.action l a g) live
  | choose l g _ => exact .now (.choose l g) live
  | end_thread whole lim =>
      obtain ⟨k,hk⟩ := live.extractAt
      cases k with
      | zero => exact False.elim (Valid.impossible hk)
      | succ k =>
          refine .later ⟨_,.end_thread whole lim,live⟩
            (.pick (b := closePlan (k+1)) (.inr ⟨_,rfl⟩)) ?_
          rw [List.append_nil]
          exact .now (.closing whole lim) hk
  | @closing f x k whole lim =>
      cases k with
      | zero => exact False.elim (Valid.impossible live)
      | succ => exact .now (.closing whole lim) live
  | @dozing t P J _ _ ih =>
      rw [AtSeat,Live,at_sep,sep_assoc] at live
      have x : Live L w n (w.history.views me) (on_waking L me P)
          (at_view J (w.history.views me) ∗ F) := Valid.permute (by ac_rfl) live
      have y : Entails (on_waking L me P)
          (wand (everything L w n) (upd (everything L w n ∗ P))) := by
        intro v r h
        have z := h w n
        rwa [awake] at z
      have z := x.mapAt y
      have e := (o.toObjectiveState.all w n).at_eq (w.history.views me)
      have g : Valid (at_view (wand (everything L w n) (upd (everything L w n ∗ P)))
          (w.history.views me) ∗ at_view (everything L w n) (w.history.views me) ∗
          L.mint ∗ at_view J (w.history.views me) ∗ F) := by
        conv => rhs; rhs; lhs; rw [e]
        exact z
      have a := g.applyAt.updateAt (entails_refl _)
      rw [at_sep,e] at a
      apply ih outside
      rw [AtSeat,Live,at_sep]
      exact Valid.permute (by ac_rfl) a

end Rattle.Sep.Adequate
