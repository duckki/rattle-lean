-- Reference: rattle/logic/sep/src/State/Initial.antt
-- Reference: rattle/logic/sep/src/Proofs/MainThread.antt
-- Initial resources for programs with no statics. The join gate starts
-- closed. A program that must join all children keeps the running share
-- in the ledger from the start.
module

public import Rattle.Logic.Sep.Adequate.State
public import Rattle.Logic.Triples.State.Fresh

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Triples
open Rattle.Triples.State Rattle.Ownership
open Rattle.Triples.State.Fresh (Bank view)

variable {C : Type} {m : RunClaims} {interpret : C → Pred C} {D : Declarations}
  {contracts : Contracts C}
local notation "L" => Typing.Setting.logic (Stored.setting interpret D m contracts)

private def outside (C : Type) : Bank C
  | .owed,_,_,_ => .part (Ghost.half Ghost.full) []
  | .locals,_,_,_ => .part (Ghost.half Ghost.full) []
  | .stakes,_,_,_ => .part (Ghost.half Ghost.full) .vacant
  | .horizons,_,_,_ => .part Ghost.full false
  | .closing,i,_,_ => if i = 0 then .part (Ghost.half Ghost.full) true else .empty
  | .credits,_,_,_ => .part Ghost.full none
  | _,_,_,_ => .empty

private def together (C : Type) (n : Nat) : Bank C
  | .owed,_,_,_ => .part Ghost.full []
  | .locals,_,_,_ => .part Ghost.full []
  | .stakes,_,_,_ => .part Ghost.full .vacant
  | .horizons,_,_,_ => .part Ghost.full false
  | .closing,i,_,_ => if i = 0 then .part Ghost.full true else .empty
  | .credits,_,_,_ => .part Ghost.full none
  | t,i,j,k => Fresh.together_at (.truth (C := C)) n true t i j k

private theorem joined (C : Type) (n : Nat)
    : (space C).join (outside C) (Fresh.together_at .truth n true) (together C n) := by
  intro t i j k
  cases t <;> first | exact .left _ | exact .right _ |
    exact .parts (by simp only [Ghost.half]; grind) | skip
  cases i with
  | zero => exact .parts (by simp only [Ghost.half]; grind)
  | succ _ => exact .left _

private theorem supply_ready
    : ((L).mint ∗ (L).all_joined ∗ reserve C 0).holds view (outside C) := by
  apply Fresh.split [.credits]
  · exact ⟨0,Fresh.give fun _ _ _ => rfl⟩
  apply Fresh.split [.closing]
  · refine ⟨.half .whole,?_⟩
    apply Fresh.give
    intro i _ _
    cases i <;> rfl
  apply Fresh.split [.horizons]
  · exact Fresh.give fun _ _ _ => rfl
  apply Fresh.split [.owed]
  · exact Fresh.give fun _ _ _ => rfl
  apply Fresh.split [.locals] <;> exact Fresh.give fun _ _ _ => rfl

def main_rights {R : Resources} (logic : Logic R) :=
  logic.all_joined ∗ logic.thread_start 0 ∗ logic.vacant_stake 0

private theorem main_resources {p : Program} (noStatics : p.statics = [])
    (static : ∀ j, m.static_pointer j = none) (allowed : m.Allowed [])
    (z) (mem) (e : initial_memory p z = .done mem) (n : Nat)
    : Live L (initial mem) n (empty_history.views 0) (main_rights L)
        ((support interpret D m contracts).reserve 1) := by
  have loader : initial_memory p z = .done [] := by
    unfold initial_memory
    rw [noStatics]
    rfl
  rw [loader] at e
  cases e
  have all : Valid (((L).mint ∗ (L).all_joined ∗ reserve C 0) ∗ everything L (initial []) n) :=
    ⟨_,_,_,joined C n,supply_ready,_,_,Fresh.compatible_at .truth n true,
      Fresh.owners_ready_for interpret true (by intro h; contradiction) (P := .truth) trivial,
      Fresh.system_ready_at n static allowed⟩
  have ready : Valid (reserve C 0 ∗ (L).mint ∗ (L).all_joined ∗ everything L (initial []) n) :=
    Valid.permute (by ac_rfl) all
  let S := support interpret D m contracts
  have split := ready.map (S.fresh 0 view)
  have own : Valid (at_view (main_rights L) view ∗ everything L (initial []) n ∗
      (L).mint ∗ S.reserve 1) := by
    unfold main_rights
    rw [at_sep]
    have same : at_view (L).all_joined view = (L).all_joined := rfl
    rw [same]
    exact Valid.permute (by ac_rfl) split
  exact own

private theorem defined_load {p : Program} (noStatics : p.statics = []) (z)
    : initial_memory p z ≠ .undefined := by
  unfold initial_memory
  rw [noStatics]
  intro h
  contradiction

-- Compatibility with the original detached-thread initializer.
theorem initialized {p : Program} {i : Invocation} (noStatics : p.statics = [])
    (static : ∀ j, m.static_pointer j = none) (allowed : m.Allowed [])
    (_main : m.joins_all = false)
    (begin : Entails (main_rights L) (entry L i))
    : Initialized (support interpret D m contracts) p i where
  defined := defined_load noStatics
  resources z mem e n := (main_resources noStatics static allowed z mem e n).mapAt begin

theorem started {p : Program} {i : Invocation} (noStatics : p.statics = [])
    (static : ∀ j, m.static_pointer j = none) (allowed : m.Allowed [])
    (begin : Entails (main_rights L) (main_call L i))
    : Started (support interpret D m contracts) p i where
  defined := defined_load noStatics
  resources z mem e n := (main_resources noStatics static allowed z mem e n).mapAt begin

theorem shift_intro {R : Resources} {L' : Logic R} {P : Assertion R}
    : Entails P (shift L' P) := by
  intro v r hp w n u g s t j h _ ok
  exact ⟨t,⟨s,r,R.comm j,h,P.mono g ((R).right_unit _) hp⟩,ok⟩

-- The main thread's empty list of thread-local blocks agrees with the
-- machine's list. This rules out every possible cleanup request.
private theorem no_cleanup {w : World} {n : Nat} {v : View}
    (x : Cleanup 0 w) {r : (space C).Carrier}
    (h : (var C .locals 0 (.half .whole) [] ∗ machine_state C m w n).holds v r)
    : False := by
  obtain ⟨_,_,j,local',_,_,jh,⟨_,_,jb,_,_,_,jl,_,_,lists,complete,hs⟩,_⟩ := h
  obtain ⟨_,agree,_⟩ := (j Table.locals 0 0 0).sub (local' 0 0 0)
    ((((hs 0 0 0).extend (jl Table.locals 0 0 0).comm).extend
        (jb Table.locals 0 0 0).comm).extend (jh Table.locals 0 0 0))
  have empty : lists 0 = [] := by
    simp only [ite_eq_left,Ghost.fragment] at agree
    generalize lists 0 = l at agree ⊢
    cases agree
    rfl
  obtain ⟨id,op,chosen⟩ := x
  cases e : w.memory[id]? with
  | none => rw [e] at chosen; contradiction
  | some b =>
      rw [e] at chosen
      change Memory.cleanup 0 id b = some op at chosen
      cases kind : b.kind <;> simp [Memory.cleanup,kind,only_if] at chosen
      rename_i name owner
      have main : owner = 0 := chosen.1.1
      subst owner
      have bad := complete 0 id b.addresses name (by simp [shapes,e,label_of,kind])
      rw [empty] at bad
      contradiction

theorem main_finishes {x : Value} (final : ∀ events, m.Final (.with_result x) events)
    : Entails (main_rights L) (finishes L ⟨0,m.fold⟩ x) := by
  intro v r h
  refine ⟨1,shift_intro v r ?_⟩
  intro w n next u g a b j mach
  have hr := (main_rights L).mono g ((space C).right_unit _) h
  cases next with
  | some z =>
      have locals : Entails (main_rights L) (var C .locals 0 (.half .whole) []) := by
        rintro _ _ ⟨_,_,l,_,_,_,k,⟨_,_,s,_,hp⟩,_⟩
        exact (var C .locals 0 (.half .whole) []).mono (fun _ => id) ((space C).comm l)
          ((var C .locals 0 (.half .whole) []).mono (fun _ => id) k
            ((var C .locals 0 (.half .whole) []).mono (fun _ => id) ((space C).comm s)
              hp))
      exact False.elim (no_cleanup (C := C) (m := m) (n := n) (v := u) z
        ⟨r,a,j,locals u r hr,mach⟩)
  | none =>
      obtain ⟨d,e,k,hj,qa,s,l,ht,_⟩ := hr
      refine ⟨a,r,(space C).comm j,mach,d,e,k,?_,true,?_⟩
      · exact ⟨(space C).unit,d,(space C).comm ((space C).right_unit _),
          (fun _ _ _ _ _ _ _ => ⟨final _,trivial⟩),hj⟩
      · exact (obligations C 0 []).mono (fun _ => id) l (discard u qa ht)

end Rattle.Sep.Adequate
