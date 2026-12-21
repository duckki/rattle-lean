-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Adequate/Settled.antt
-- Reference: rattle/logic/sep/src/Operations/Ledger/Joining.antt
-- Ending a thread and observing the join gate without consuming
-- its continuation or any other thread's resources.
module

public import Rattle.Logic.Sep.Adequate.Blocked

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

namespace Moment
variable {r : Journey (Stored.setting interpret D m contracts).logic p} {x y : Moment r}
  {T : Region r}

open Ledger

theorem ledger_frame (h : Accounted x F)
    : ∃ b G,
        Valid
          (pages C b
            ∗ roll C m
            ∗ G
            ∗ machine_state C m (r.world x.time) (r.left x.time)
            ∗ F)
        ∧ ∀ z,
            Valid
              (reached M z
                ∗ someA (pages C)
                ∗ roll C m
                ∗ G
                ∗ machine_state C m (r.world x.time) (r.left x.time)
                ∗ F)
            → x.Possible z := by
  obtain ⟨G,e⟩ := split_ledger (interpret := interpret) (D := D) (m := m) (contracts := contracts)
  have v := h.valid
  rw [everything,e,ledger,sep_assoc,sep_assoc,sep_assoc] at v
  obtain ⟨b,hb⟩ := v.extract
  refine ⟨b,G,hb,?_⟩
  intro z g
  apply h.emit
  unfold everything
  rw [e,ledger]
  change Valid (_ ∗ (((_ ∗ _) ∗ _) ∗ machine_state C m _ _) ∗ _)
  exact Valid.permute (by ac_rfl) g

theorem gate (h : Valid (roll C m ∗ F)) (e : Entails F (all_joined C))
    : Valid (all_joined C ∗ roll C m ∗ F) := by
  unfold roll at *
  dsimp only
  rw [sep_comm _ (either _ _),sep_assoc] at h
  obtain ⟨b,g⟩ := h.extract
  cases b with
  | true =>
      obtain ⟨_,g⟩ := g.fact
      obtain ⟨r,x,y,j,u,v⟩ := g
      obtain ⟨q,hq⟩ := (Ledger.right.then' e) _ _ v
      exact False.elim
        ((var_agree (C := C) (t := .closing) (i := 0) (x := false) (y := true)
            (a := .whole) (b := q) _ _ ⟨x,y,j,u,hq⟩).choose.2
          rfl)
  | false =>
      let W := Triples.State.running C m .whole
      let P := given (m.retires_main = false) (var C .closing 0 .whole false)
      have dup : Entails (all_joined C ∗ W)
          (all_joined C ∗ either P (all_joined C ∗ W)) := by
        apply (frame (duplicate (C := C) (i := 0) (t := .closing) (x := true)) (entails_refl W)).then'
        rw [sep_assoc]
        exact frame (entails_refl _) (fun _ _ g => ⟨false,g⟩)
      have z := g.map dup
      unfold P W at z
      exact Valid.permute (by ac_rfl) z

def Clears (C : Type) (me : Nat) :=
  either (obligations C me [])
    (someA
      fun o =>
        obligations C me [o] ∗ share C .stakes me .released)

theorem cleared {o : Obligation} (own : owner_of o.name = me) {b : Book}
    (h : Valid (pages C b ∗ roll C m ∗ F)) (clears : Entails F (Clears C me))
    : Valid (gone C o ∗ someA (pages C) ∗ roll C m ∗ F) := by
  by_cases paid : Owed b.debts o
  case neg => exact record paid h
  rw [Owed,own] at paid
  obtain ⟨r,x,y,j,p,z,w,k,u,v⟩ := h
  obtain ⟨choice,g⟩ := clears _ _ v
  cases choice with
  | true =>
      have eq := owing (C := C) (b := b) (F := obligations C me [])
        ⟨r,x,y,j,p,(obligations C me []).mono (fun _ => id) ((space C).comm k) g⟩ (entails_refl _)
      rw [eq] at paid
      contradiction
  | false =>
      obtain ⟨other,g⟩ := g
      have eq := owing (C := C) (b := b) (F := obligations C me [other])
        ⟨r,x,y,j,p,(obligations C me [other]).mono (fun _ => id) ((space C).comm k)
          (discard _ _ g)⟩ (entails_refl _)
      rw [eq,List.mem_singleton] at paid
      subst other
      let H := both F (share C .stakes me .released)
      have use' : Valid (roll C m ∗ H ∗ pages C b) := by
        rw [← sep_assoc]
        exact ⟨r,y,x,(space C).comm j,⟨z,w,k,u,v,Ledger.right _ _ g⟩,p⟩
      have leave := released use' (.inl (discard.then' (fun _ _ a => a.2)))
      have g' : Valid (pages C b ∗ leaving C me ∗ roll C m ∗ H) :=
        Valid.permute (by ac_rfl) leave
      obtain ⟨r,x,y,j,hx,t,s,l,⟨q,owner,qfare⟩,a,d,jd,sa,hd,_⟩ := g'
      have promise := promised (b := b) (C := C) (o := q) (F := farewell C q)
        ⟨r,x,y,j,hx,(farewell C q).mono (fun _ => id) l qfare⟩ (entails_refl _)
      have due := b.stands q.name
      rw [promise] at due
      have same : q ∈ b.debts (owner_of q.name) := due
      rw [owner,eq,List.mem_singleton] at same
      subst q
      have goal : Valid (someA (pages C) ∗ gone C o ∗ roll C m ∗ F) :=
        ⟨r,x,y,j,⟨b,hx⟩,t,s,l,⟨false,qfare⟩,a,d,jd,sa,hd⟩
      exact Valid.permute (by ac_rfl) goal

def Returns (C : Type) (me : Nat) :=
  (if me = 0 then all_joined C else emp) ∗ Clears C me

theorem ending_account {P : Pred C} {v : Value}
    (found : (r.pool x.time)[me]? = some (at_node (.ret v) []))
    (awake : is_asleep (r.world x.time) me = false)
    (g : Exposed M p me (x.scope me) (at_node (.ret v) []) (x.cost me) P)
    (h
      : AtSeat M (r.world x.time) (r.left x.time) me P
          (aside M p (r.pool x.time) (r.world x.time) x.books me))
    : ∃ F,
        Accounted x F
        ∧ Entails
            (machine_state C m (r.world x.time) (r.left x.time) ∗ F) (Returns C me) := by
  generalize eq : x.cost me = a at g
  cases g with
  | @closing f _ k whole lim =>
      rw [finishes_in] at h
      have z := shift_live (support interpret D m contracts).toObjectiveState h
      let B := allA fun w => allA fun n => allA fun c => wand ((M).machine_state w n)
        (stops_or_cleans M ⟨me,f⟩ v (finishes_in M ⟨me,f⟩ v k) w n c)
      have seated
          : Seats M p me (r.world x.time) (x.books.desk me) (at_node (.ret v) []) B := by
        refine ⟨
          ?_,
          fun e => False.elim (Bool.noConfusion ((unblocked awake).symm.trans e))
        ⟩
        rw [show (x.books.desk me).plan = _ from eq]
        apply Paced.weaken _ (.closing whole lim)
        rw [finishes_in]
        exact shift_intro
      refine ⟨_,atDesk found seated z,?_⟩
      rintro _ _ ⟨u,w,j,mach,a,b,k,act,_⟩
      let V := (r.world x.time).history.views me
      have s :=
        machine_objective (C := C) (m := m) (w := r.world x.time) (n := r.left x.time)
      have work := B.mono (fun _ => id) k act
      have ok := work (r.world x.time) (r.left x.time) none V (fun _ => id)
        u _ ((space C).comm j) (s _ _ _ mach)
      have end' := Ledger.right _ _ ok
      obtain ⟨d,e,l,head,tail⟩ := end'
      refine ⟨d,e,l,?_,?_⟩
      · simp only at head
        by_cases h : me = 0
        · rw [ite_eq_left h]
          rw [ite_eq_left h] at head
          have z := Ledger.right V d head
          exact z
        rw [ite_eq_right h]
        trivial
      · obtain ⟨side,u⟩ := tail
        cases side <;> first | exact ⟨false,u⟩ | exact ⟨true,u⟩

theorem joined {me : Nat} (main : me = 0) (h : Accounted x F)
    (done
      : Entails (machine_state C m (r.world x.time) (r.left x.time) ∗ F) (Returns C me))
    : x.Possible .are_joined := by
  obtain ⟨b,G,hb,emit⟩ := ledger_frame h
  subst me
  have e := done.then' (discard (Q := Clears C 0))
  have copy := gate (F := (G ∗ machine_state C m (r.world x.time) (r.left x.time) ∗ F) ∗ pages C b)
    (m := m) (Valid.permute (by ac_rfl) hb) (discard.then' (Ledger.right.then' e))
  apply emit
  have y : Valid (pages C b ∗ all_joined C ∗ roll C m ∗ G ∗
      machine_state C m (r.world x.time) (r.left x.time) ∗ F) := Valid.permute (by ac_rfl) copy
  have z := y.map (Q := someA (pages C)) (fun _ _ g => ⟨b,g⟩)
  rw [reached]
  change Valid (all_joined C ∗ _)
  exact Valid.permute (by ac_rfl) z

theorem retired {me : Nat} {o : Obligation} (own : owner_of o.name = me)
    (h : Accounted x F)
    (done
      : Entails (machine_state C m (r.world x.time) (r.left x.time) ∗ F) (Returns C me))
    : x.Possible (.is_kept o) := by
  obtain ⟨b,G,hb,emit⟩ := ledger_frame h
  exact emit _ (cleared own hb (Ledger.right.then' (done.then' Ledger.right)))

theorem leaves (joins : m.joins_all = true) (pos : 0 < me) (born : x.born me)
    (joined : .are_joined ∈ x.news)
    : x.Possible (.is_leaving me) := by
  have acc := packed x
  obtain ⟨b,G,hb,emit⟩ := ledger_frame acc
  let F := baggage M p (r.pool x.time) (r.world x.time) x.books
  let H := G ∗ machine_state C m (r.world x.time) (r.left x.time) ∗ F
  have receipt : Entails F (enrolled C me) := by
    apply Ledger.right.then' (Ledger.right.then' (discard.then' _))
    unfold enrolled_pool
    rw [hole born,ite_eq_right (Nat.ne_of_gt pos)]
    exact discard
  have copy := released (F := H ∗ pages C b) (me := me) (m := m)
    (by unfold H F; exact Valid.permute (by ac_rfl) hb)
    (.inr ⟨joins,discard.then' (Ledger.right.then' (Ledger.right.then' receipt)),
      discard.then' (Ledger.right.then' (Ledger.right.then' (acc.hears.then' (tells joined))))⟩)
  apply emit
  have t : Valid (pages C b ∗ leaving C me ∗ roll C m ∗ H) := Valid.permute (by ac_rfl) copy
  have z := t.map (Q := someA (pages C)) (fun _ _ g => ⟨b,g⟩)
  change Valid (leaving C me ∗ someA (pages C) ∗ roll C m ∗ H)
  exact Valid.permute (by ac_rfl) z

end Moment
end Rattle.Sep.Adequate
