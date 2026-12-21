-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Finite responses and cleanup from sep/src/Adequate/{Pool,Thread}.antt.
module

public import Rattle.Logic.Sep.Adequate.Thread
public import Rattle.Logic.Sep.Adequate.Views

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Trees
  Rattle.Triples
variable {R : Resources.{0}} {L : Logic R} {w : World} {n me : Nat} {v : View}
  {P Q F G : Assertion R} {c : Claim}

open Machine.Thread

theorem separate (h : Live L w n v (P ∗ Q) F) : Live L w n v P (at_view Q v ∗ F) := by
  rw [Live, at_sep] at h
  exact Valid.permute (by ac_rfl) h

theorem combine (h : Live L w n v P (at_view Q v ∗ F)) : Live L w n v (P ∗ Q) F := by
  rw [Live,at_sep]
  exact Valid.permute (by ac_rfl) h

theorem grow_frame {v' : View} (g : Grows v v') (h : Live L w n v' P (at_view Q v ∗ F))
    : Live L w n v' (P ∗ Q) F := by
  apply combine
  have a : Valid (at_view Q v ∗ at_view P v' ∗ everything L w n ∗ L.mint ∗ F) :=
    Valid.permute (by ac_rfl) h
  have b : Entails (at_view Q v) (at_view Q v') :=
    fun _ _ => Q.mono g (R.right_unit _)
  exact Valid.permute (by ac_rfl) (a.map b)

/-- For finite safety the visibility frontier stays at zero. -/
def Cold (L : Logic R) (F : Assertion R) : Prop :=
  ∀ i v G, ¬ Valid (at_view (L.horizon i) v ∗ F ∗ G)

theorem Cold.more (h : Cold L F) : Cold L (P ∗ F) := by
  intro i v G x
  exact h i v (P ∗ G) (Valid.permute (by ac_rfl) x)

theorem view_update {K : World → Nat → Assertion R}
    (h : Live L w n (w.history.views me) (from_view L me K) F)
    : Valid (K w n ∗ L.mint ∗ F) := by
  obtain ⟨V,x⟩ := h.extractAt
  obtain ⟨_,_,_,j,⟨a,b,k,act,seen⟩,s,m,t,hs,hm⟩ := x
  obtain ⟨ab',kas,krest⟩ := R.assoc (R.comm t) (R.comm j)
  obtain ⟨bs,jbs,jas⟩ := R.assoc k (R.comm kas)
  have ext := (everything L w n).mono (fun _ => id) (R.comm jbs) hs
  obtain ⟨y,hy,z,hyz⟩ := act w n seen (fun _ => false) (fun _ => id)
    bs _ jas ext m ⟨_,R.comm krest⟩
  exact ⟨z,y,m,hyz,hy,hm⟩

theorem start_request (cold : Cold L F)
    {r : Request} {K : RequestAnswer r → Assertion R} {f : Fold}
    (h : Live L w n (w.history.views me) (performs L ⟨me,f⟩ r K) F)
    : Valid
        (fresh_replies L 0 me r w n (fun a => afterwards L ⟨me,f⟩ r (K a))
          ∗ L.mint
          ∗ F) := by
  have e : Entails (performs L ⟨me,f⟩ r K)
      (acts L ⟨me,f⟩ r fun a => afterwards L ⟨me,f⟩ r (K a)) := by
    cases r <;> first | exact entails_refl _ | exact fun _ _ g => g none
  obtain ⟨i,live⟩ := (h.mapAt e).extractAt
  rw [at_sep,sep_assoc] at live
  cases i with
  | zero => exact view_update live.drop
  | succ i =>
      obtain ⟨k,hk⟩ := live.extractAt
      obtain ⟨_,bad⟩ := hk.factAt
      refine False.elim (cold k (w.history.views me)
        (at_view (from_view L me fun a b => fresh_replies L (i+1) me r a b
          (fun j => afterwards L ⟨me,f⟩ r (K j))) (w.history.views me)
          ∗ everything L w n ∗ L.mint) ?_)
      exact Valid.permute (by ac_rfl) bad

def before (b : Bool) (n : Nat) := if b then n + 1 else n

theorem do_request (cold : Cold L F)
    {r : Request} {K : RequestAnswer r → Assertion R} {f : Fold}
    {k : RequestAnswer r → Computation} {cs : List Caller}
    {a : RequestAnswer r} {u : World} {choice : RequestChoice r}
    (reply : perform L.target me r choice w = .done (a,u))
    (h
      : Live L w (before (is_setback L r choice) n) (w.history.views me)
          (performs L ⟨me,f⟩ r K ∗ Q) F)
    (next : ∀ x, Handles L me (at_node (root (k x)) cs) (K x ∗ Q))
    : Occupied L me u n F (at_node (root (k a)) cs) := by
  have g := request_growth reply me
  have res := start_request cold.more (separate h)
  obtain ⟨_,all⟩ := res.fact
  let z : Reply L me r w := ⟨choice,a,u,reply,g⟩
  have enough : is_setback L r choice = true → 0 < before (is_setback L r choice) n := by
    intro b; simp [before,b]
  have upd := all.map (fun _ _ x => x z (fun _ _ => Nat.zero_le _) enough)
  have ok := upd.update (entails_refl _)
  have count : (if is_setback L r choice then before (is_setback L r choice) n - 1
      else before (is_setback L r choice) n) = n := by
    cases is_setback L r choice <;> simp [before]
  dsimp only [z] at ok
  rw [count] at ok
  have final : Live L u n (u.history.views me) (afterwards L ⟨me,f⟩ r (K a) ∗ Q) F :=
    grow_frame g (Valid.permute (by ac_rfl) ok)
  cases r <;> try exact ⟨_,next a,final⟩
  exact ⟨_,Handles.dozing (next a),final.mapAt
    (frame (fun _ _ act => act none) (entails_refl _))⟩

theorem finish_at (o : ObjectiveState L) {a : Value} {f : Fold}
    (h : Live L w n (w.history.views me) (finishes L ⟨me,f⟩ a) F)
    (which : Option (Cleanup me w))
    : ∃ k,
        Valid
          (at_view (stops_or_cleans L ⟨me,f⟩ a (finishes_in L ⟨me,f⟩ a k) w n which)
              (w.history.views me)
            ∗ (L.world ∗ L.outer)
            ∗ L.mint
            ∗ F) := by
  obtain ⟨k,hk⟩ := h.extractAt
  cases k with
  | zero => exact False.elim (Valid.impossible hk)
  | succ k =>
      rw [finishes_in] at hk
      have x := ((shift_live o hk).specialize w).specialize n
      have y := x.specialize which
      unfold everything at y
      rw [sep_comm (L.world ∗ L.outer),sep_assoc] at y
      conv at y => rhs; rhs; lhs; rw [← (o.state w n).at_eq (w.history.views me)]
      exact ⟨k,y.applyAt⟩

theorem return_final (o : ObjectiveState L) {a : Value} {f : Fold}
    (h : Live L w n (w.history.views 0) (finishes L ⟨0,f⟩ a) F)
    : L.Final (.with_result a) (calls_of w.trace) := by
  obtain ⟨k,ok⟩ := finish_at o h none
  let check := allA fun i => wand (everything L w i)
    (given (L.Final (.with_result a) (calls_of w.trace)) emp)
  rw [stops_or_cleans,at_sep,(o.state w n).at_eq] at ok
  have hcheck : Entails (may_stop L ⟨0,f⟩ a w) check :=
    fun _ _ p => by
      obtain ⟨_,_,j,⟨_,_,k,x,_⟩,_⟩ := p
      exact check.mono (fun _ => id) j (check.mono (fun _ => id) k x)
  have good := ok.map (frame (entails_refl _) (Q := _) (G := at_view check (w.history.views 0))
    (fun _ => hcheck _))
  have x : Valid (at_view check (w.history.views 0) ∗
      at_view (everything L w n) (w.history.views 0) ∗ L.mint ∗ F) := by
    rw [(o.all w n).at_eq]
    unfold everything
    exact Valid.permute (by ac_rfl) good
  exact ((x.specialize n).applyAt.factAt).1

theorem cleanup (o : ObjectiveState L) {a : Value} {f : Fold}
    (lim : Within L.program_fold f)
    (h : Live L w n (w.history.views me) (finishes L ⟨me,f⟩ a) F)
    (z : Cleanup me w)
    : Occupied L me w n F
        (at_node (.op (.inl (on_memory z.operation)) fun _ => Trees.pure a) []) := by
  obtain ⟨k,ok⟩ := finish_at o h (some z)
  rw [stops_or_cleans] at ok
  have y := ok.updateAt (entails_refl _)
  rw [at_sep,(o.state w n).at_eq] at y
  let c : Claim := ⟨me,f⟩
  let K := fun _ : MemoryAnswer z.operation => finishes_in L c a k
  have live : Live L w n (w.history.views me)
      (shift L (given (Allows f (on_memory z.operation))
        (unless_spawn L c (.inl (on_memory z.operation)) K))) F := by
    unfold Live everything
    exact Valid.permute (by ac_rfl) y
  obtain ⟨allow,x⟩ := (shift_live o live).factAt
  have rule_ok : Handles L me (at_node (.op (.inl (on_memory z.operation))
      fun _ => Trees.pure a) [])
      (rule L me f (.inl (on_memory z.operation)) K ∗ emp) := by
    apply Handles.action (op := .inl (on_memory z.operation)) (K := K) (J := emp) lim
    · exact allow
    intro _
    rw [sep_emp]
    exact Handles.weaken (Q := finishes L ⟨me,f⟩ a) (fun _ _ p => ⟨k,p⟩) (Handles.end_thread lim)
  rw [sep_emp] at rule_ok
  exact ⟨_,rule_ok,x⟩

end Rattle.Sep.Adequate
