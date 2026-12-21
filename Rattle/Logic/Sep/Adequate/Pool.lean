-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From sep/src/Adequate/{Pool,Runs}.antt and sep/src/Conclusion.antt.
module

public import Rattle.Logic.Sep.Adequate.Operations

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Trees
  Rattle.Triples
variable {R : Resources.{0}} {L : Logic R} {w : World} {n me : Nat} {v : View}
  {P Q F G : Assertion R} {c : Claim}

open Machine.Thread

def seat (L : Logic R) (i : Nat) (t : Thread) (h : History) :=
  someA fun P => given (Handles L i t P) (at_view P (h.views i))

def seats (L : Logic R) (h : History) : Nat → List Thread → Assertion R
  | _,[] => emp
  | i,t :: ts => seat L i t h ∗ seats L h (i + 1) ts

private theorem move_seat {h g : History} (growth : Growth h g) (i : Nat) (t : Thread)
    : Entails (seat L i t h) (seat L i t g) := by
  rintro _ _ ⟨P,d,p⟩
  exact ⟨P,d,P.mono (growth i) (R.right_unit _) p⟩

private theorem move_seats {h g : History} (growth : Growth h g) (i : Nat)
    (ts : List Thread)
    : Entails (seats L h i ts) (seats L g i ts) := by
  induction ts generalizing i with
  | nil => exact entails_refl _
  | cons _ _ ih => exact frame (move_seat growth i _) (ih _)

theorem extra (L : Logic R) (h : History) (i : Nat) (ts : List Thread) (t : Thread)
    : seats L h i (ts ++ [t]) = seats L h i ts ∗ seat L (i + ts.length) t h := by
  induction ts generalizing i with
  | nil => simp [seats]
  | cons a ts ih =>
      simp only [List.cons_append,seats,ih,List.length_cons,sep_assoc]
      rw [show i + 1 + ts.length = i + (ts.length+1) by omega]

variable {ts : List Thread} {t : Thread}

theorem pick (L : Logic R) (i : Nat) (found : ts[me]? = some t)
    : ∃ rest : History → Assertion R,
        (∀ h, seats L h i ts = seat L (i + me) t h ∗ rest h)
        ∧ (∀ h s, seats L h i (ts.set me s) = seat L (i + me) s h ∗ rest h)
        ∧ (∀ h g, Growth h g → Entails (rest h) (rest g)) := by
  induction ts generalizing i me with
  | nil => contradiction
  | cons a ts ih =>
      cases me with
      | zero =>
          change some a = some t at found
          cases found
          exact ⟨fun h => seats L h (i+1) ts,fun _ => rfl,fun _ _ => rfl,
            fun _ _ g => move_seats g _ _⟩
      | succ j =>
          obtain ⟨rest,init,put,grow⟩ := ih (i+1) found
          refine ⟨fun h => seat L i a h ∗ rest h,?_,?_,fun h g e => frame
            (move_seat e _ _) (grow h g e)⟩
          · intro h
            simp only [seats,init,show i+1+j = i+(j+1) by omega]
            ac_rfl
          · intro h s
            simp only [List.set,seats,put,show i+1+j = i+j.succ by omega]
            ac_rfl

def new_world (w : World) (parent child : Nat) :=
  {w with history := learn child (w.history.views parent) w.history}

def refused (w : World) (size : Nat) :=
  {w with trace := w.trace ++ [Event.spawn_refused size]}

-- The resources left outside the active pool provide each new thread
-- with its initial stake. These laws are proved for the concrete setting.
structure Support (L : Logic R) extends ObjectiveState L where
  joins_all : Bool
  allowed : List Event → Prop
  trace : ∀ w n, Entails (L.machine_state w n) (given (allowed w.trace) emp)
  awaken : ∀ w n i, Entails (L.machine_state w n) (L.machine_state (Machine.awaken i w) n)
  refusal : ∀ w n size, Entails (L.machine_state w n) (L.machine_state (refused w size) n)
  learn : ∀ w n i k, Entails (L.machine_state w n) (L.machine_state (new_world w i k) n)
  reserve : Nat → Assertion R
  cold : ∀ i, Cold L (reserve i)
  fresh
    : ∀ i v,
        Entails (reserve i)
          (at_view (L.thread_start i ∗ L.vacant_stake i) v ∗ reserve (i + 1))

structure Bodies (L : Logic R) (p : Program) : Prop where
  target : p.declarations.target = L.target
  platform : p.system_calls = L.system_calls
  meets : ∀ i me z, Triple L ⟨me,L.fold i z⟩ (L.pre me i z) (enter p i) (L.post me i z)

def Permitted (L : Logic R) (events : List Event) : Outcome → Prop
  | .faulted => False
  | .stopped => ExitsAs L.Final events
  | .returned x => L.Final (.with_result x) (calls_of events)
  | .aborted kind => Allows L.program_fold (.abort kind)

def Safe (S : Support L) (n : Nat) : Machine.State → Prop
  | .running ts w =>
      Valid (seats L w.history 0 ts ∗ everything L w n ∗ L.mint ∗ S.reserve ts.length)
  | .halted outcome events => Permitted L events outcome ∧ S.allowed events

variable {S : Support L}

theorem trace_allowed (S : Support L) (h : Valid (everything L w n ∗ F))
    : S.allowed w.trace := by
  obtain ⟨_,_,_,_,⟨_,_,_,_,p⟩,_⟩ := h
  exact (S.trace w n _ _ p).choose

theorem safe_trace {s : Machine.State} (h : Safe S n s) : S.allowed (trace_of s) := by
  cases s with
  | halted => exact h.2
  | running ts w =>
      rw [Safe,sep_comm (seats _ _ _ _),sep_assoc (everything _ _ _)] at h
      exact trace_allowed S h

theorem reseat {rest : History → Assertion R} {u : World} {s : Thread}
    (put : ∀ h s, seats L h 0 (ts.set me s) = seat L me s h ∗ rest h)
    (grow : ∀ h g, Growth h g → Entails (rest h) (rest g))
    (g : Growth w.history u.history)
    (x : Occupied L me u n (rest w.history ∗ S.reserve ts.length) s)
    : Safe S n (.running (ts.set me s) u) := by
  obtain ⟨P,d,h⟩ := x
  have move : Entails (at_view P (u.history.views me)) (seat L me s u.history) :=
    fun _ _ hp => ⟨P,d,hp⟩
  have y := h.map move
  rw [Safe,put,List.length_set]
  have z : Valid (rest w.history ∗ seat L me s u.history ∗ everything L u n ∗
      L.mint ∗ S.reserve ts.length) := Valid.permute (by ac_rfl) y
  exact Valid.permute (by ac_rfl) (z.map (grow _ _ g))

theorem thread_step {p : Program} (b : Bodies L p) {s : Thread}
    (move : ThreadStep p t s) (ready : Ready L me w n F t)
    : Occupied L me w n F s := by
  cases move with
  | chooses _ _ _ i => exact ready i
  | returns => exact ready
  | reserves =>
      obtain ⟨_,_,_,_,_,next,x⟩ := ready
      exact ⟨_,next (),x⟩
  | calls i k cs =>
      obtain ⟨f,K,J,lim,_,next,x⟩ := ready
      have y : Live L w n (w.history.views me) (starts L f me i K)
          (at_view J (w.history.views me) ∗ F) := separate x
      obtain ⟨z,live⟩ := y.extractAt
      obtain ⟨inc,pre⟩ := live.factAt
      let W := allA fun v => wand (L.post me i z v) (K v)
      have e : Entails (meets_row L me i z K ∗ J)
          (at_tree (enter p i) (L.pre me i z) (enter p i) ∗ W ∗ J) := by
        unfold meets_row
        rw [sep_assoc]
        exact frame (fun _ _ hp => ⟨rfl,hp⟩) (entails_refl _)
      refine ⟨_,Handles.run (enter p i) (fun o a => lim o (includes inc o a))
        (b.meets i me z).leads ?_, (combine pre).mapAt e⟩
      intro a
      apply Handles.resume
      apply Handles.weaken _ (next a)
      rw [← sep_assoc,sep_comm (L.post me i z a)]
      exact frame (Entails.then' (frame (fun _ _ h => h a) (entails_refl _)) apply_wand)
        (entails_refl _)

theorem change_world {u : World} (e : Entails (L.machine_state w n) (L.machine_state u n))
    (h : Live L w n v P F)
    : Live L u n v P F := by
  unfold Live at *
  rw [sep_comm,sep_assoc] at h
  rw [sep_comm,sep_assoc]
  exact h.map (frame (entails_refl _) e)

theorem fork {rest : History → Assertion R} {f : Fold} {i : Invocation}
    {K : Bool → Assertion R} {s : Thread} {J : Assertion R}
    (put : ∀ h s, seats L h 0 (ts.set me s) = seat L me s h ∗ rest h)
    (grow : ∀ h g, Growth h g → Entails (rest h) (rest g)) (pos : 0 < ts.length)
    (lim : Within L.program_fold f) (next : Handles L me s (K true ∗ J))
    (h
      : Live L w n (w.history.views me) (allA (spawns L f i K) ∗ J)
          (rest w.history ∗ S.reserve ts.length))
    : Safe S n (.running (ts.set me s ++ [new_thread i]) (new_world w me ts.length)) := by
  let k := ts.length
  let v := w.history.views me
  let u := new_world w me k
  let B := L.thread_start k ∗ L.vacant_stake k
  let D := starts L f k i (finishes L ⟨k,f⟩)
  have g : Growth w.history u.history := learned _ _ _
  have inh : Grows v (u.history.views k) := by
    intro a e
    simp [u,new_world,Machine.learn,Machine.join,eqb,
      show w.history.views me a = true from e]
  have action := (separate h).specialize (some ⟨k,pos⟩)
  have a : Valid (S.reserve k ∗ at_view (wand B
      (shift L ((L.enrolled k ∗ D) ∗ K true))) v ∗ everything L w n ∗ L.mint ∗
        at_view J v ∗ rest w.history) := by
    rw [spawns] at action
    dsimp [B,D,v,k] at *
    exact Valid.permute (by ac_rfl) action
  have b := a.map (S.fresh k v)
  have y : Live L w n v (shift L ((L.enrolled k ∗ D) ∗ K true))
      (at_view J v ∗ rest w.history ∗ S.reserve (k+1)) := by
    have x : Valid (at_view (wand B (shift L ((L.enrolled k ∗ D) ∗ K true))) v
        ∗ at_view B v ∗ everything L w n ∗ L.mint ∗
        at_view J v ∗ rest w.history ∗ S.reserve (k+1)) :=
      Valid.permute (by ac_rfl) b
    exact x.applyAt
  have z := change_world (S.learn w n me k) (shift_live S.toObjectiveState y)
  have child : Entails (at_view (L.enrolled k ∗ D) v) (seat L k (new_thread i) u.history) := by
    rintro _ _ ⟨_,_,j,_,p⟩
    exact ⟨D,starts_thread lim,D.mono inh (R.comm j) p⟩
  have parent : Entails (at_view (K true ∗ J) v) (seat L me s u.history) :=
    fun _ _ p => ⟨_,next,(K true ∗ J).mono (g me) (R.right_unit _) p⟩
  rw [Live,at_sep] at z
  have a' : Valid ((at_view (L.enrolled k ∗ D) v ∗ at_view (K true ∗ J) v ∗ rest w.history)
      ∗ everything L u n ∗ L.mint ∗ S.reserve (k+1)) := by
    rw [at_sep (K true)]
    exact Valid.permute (by ac_rfl) z
  have done := a'.map (frame child (frame parent (grow _ _ g)))
  rw [Safe,extra,put,List.length_append,List.length_set,List.length_singleton,
    Nat.zero_add]
  exact Valid.permute (by ac_rfl) done

end Rattle.Sep.Adequate
