-- Reference: rattle/logic/sep/src/Adequate/Machine.antt
-- Reference: rattle/logic/semantics/machine/src/Proofs/History.antt
-- View growth for every successful machine operation.
module

public import Rattle.Logic.Sep.Adequate.Progress

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Trees
  Rattle.Triples
variable {R : Resources.{0}} {L : Logic R} {w : World} {n me : Nat} {v : View}
  {P Q F G : Assertion R} {c : Claim}

open Rattle.Memory

theorem awake_eq (h : is_asleep w me = false) : awaken me w = w := by
  have keep (l : List Sleeper) (g : Language.any (fun s => eqb s.thread me) l = false)
      : without (fun s => eqb s.thread me) l = l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
        simp only [Language.any,Bool.or_eq_false_iff] at g
        simp [without,g.1,ih g.2]
  rw [awaken,keep w.sleepers h]

def Growth (a b : History) := ∀ i, Grows (a.views i) (b.views i)

theorem Growth.refl (a : History) : Growth a a := fun _ _ => id

theorem Growth.trans {a b c : History} (h : Growth a b) (g : Growth b c) : Growth a c :=
  fun i k x => g i k (h i k x)

theorem learned (a : History) (i : Nat) (V : View) : Growth a (learn i V a) := by
  intro t k x
  simp only [learn]
  cases eqb t i <;> simp [Machine.join,x]

private theorem bound {A B : Type} {a : Result A} {k : A → Result B} {b : B}
    (h : Memory.bind a k = .done b)
    : ∃ x, a = .done x ∧ k x = .done b := by
  cases a with
  | done x => exact ⟨x,rfl,h⟩
  | _ => contradiction

private theorem record {h h' : History} {a : Access}
    (ok : record_access me a h = .done h')
    : Growth h h' := by
  unfold record_access at ok
  obtain ⟨_,_,ok⟩ := bound ok
  cases ok
  exact learned _ _ _

variable {T : Target} {w' : World}

private theorem plain {op : MemoryOp} {c : MemoryChoice op} {x : MemoryAnswer op}
    (ok : perform_plain T me op c w = .done (x,w'))
    : Growth w.history w'.history := by
  unfold perform_plain at ok
  obtain ⟨r,_,ok⟩ := bound ok
  obtain ⟨a,g,ok⟩ := bound ok
  cases ok
  split at g
  · exact record g
  · cases g; exact .refl _

private theorem atomic {op : AtomicOp} {p : Pointer} {size age : Nat} {x : Bytes}
    (ok : perform_atomic T me op p size age w = .done (x,w'))
    : Growth w.history w'.history := by
  unfold perform_atomic at ok
  obtain ⟨_,_,ok⟩ := bound ok
  obtain ⟨_,_,ok⟩ := bound ok
  obtain ⟨f,_,ok⟩ := bound ok
  obtain ⟨_,_,ok⟩ := bound ok
  obtain ⟨_,_,ok⟩ := bound ok
  have acq : Growth w.history (cond (reads op) (learn me f.view w.history) w.history) := by
    cases reads op
    · exact .refl _
    · exact learned _ _ _
  split at ok
  · obtain ⟨_,g,ok⟩ := bound ok
    cases ok
    have e := record g
    exact acq.trans e
  · obtain ⟨_,_,ok⟩ := bound ok
    obtain ⟨_,g,ok⟩ := bound ok
    obtain ⟨_,_,ok⟩ := bound ok
    obtain ⟨_,_,ok⟩ := bound ok
    cases ok
    have e := record g
    exact acq.trans e

private theorem send {bs : List Buffer} {junk : Nat → Nat} {x : List (List Nat)}
    (ok : send_buffers T me junk bs w = .done (x,w'))
    : Growth w.history w'.history := by
  induction bs generalizing w x with
  | nil => rw [send_buffers] at ok; cases ok; exact .refl _
  | cons b bs ih =>
      rw [send_buffers] at ok
      obtain ⟨⟨_,_⟩,g,ok⟩ := bound ok
      obtain ⟨⟨_,_⟩,h,ok⟩ := bound ok
      cases ok
      exact (plain g).trans (ih h)

private theorem fill {bs : List Buffer} {x : List (List Nat)}
    (ok : fill_buffers T me bs x w = .done w')
    : Growth w.history w'.history := by
  induction bs generalizing w x with
  | nil =>
      rw [fill_buffers] at ok
      obtain ⟨_,_,ok⟩ := bound ok
      cases ok
      exact .refl _
  | cons b bs ih =>
      rw [fill_buffers] at ok
      obtain ⟨_,_,ok⟩ := bound ok
      obtain ⟨_,_,ok⟩ := bound ok
      obtain ⟨⟨_,_⟩,g,ok⟩ := bound ok
      exact (plain g).trans (ih ok)

theorem platform_growth {f : Option SystemCall} {name : String} {args : List Value}
    {junk : Nat → Nat} {x : OpenCall}
    (ok : start_call T me f name args junk w = .done (x,w'))
    : Growth w.history w'.history := by
  unfold start_call at ok
  obtain ⟨_,_,ok⟩ := bound ok
  obtain ⟨⟨_,_⟩,g,ok⟩ := bound ok
  obtain ⟨⟨_,_⟩,h,ok⟩ := bound ok
  obtain ⟨_,_,ok⟩ := bound ok
  obtain ⟨⟨_,_⟩,i,ok⟩ := bound ok
  obtain ⟨_,_,ok⟩ := bound ok
  cases ok
  have s := send i
  exact (plain g).trans ((plain h).trans s)

theorem request_growth {r : Request} {c : RequestChoice r} {x : RequestAnswer r}
    (ok : perform T me r c w = .done (x,w'))
    : Growth w.history w'.history := by
  cases r with
  | plain => exact plain ok
  | remap_pages =>
      cases c with
      | none => rw [perform] at ok; cases ok; exact .refl _
      | some =>
          rw [perform] at ok
          obtain ⟨⟨_,_⟩,g,ok⟩ := bound ok
          obtain ⟨⟨_,_⟩,h,ok⟩ := bound ok
          obtain ⟨⟨_,_⟩,i,ok⟩ := bound ok
          obtain ⟨_,_,ok⟩ := bound ok
          obtain ⟨⟨_,_⟩,j,ok⟩ := bound ok
          cases ok
          exact (plain g).trans ((plain h).trans ((plain i).trans (plain j)))
  | atomic order op p s =>
      cases order with
      | acquire_release =>
          rw [perform] at ok
          obtain ⟨⟨_,_⟩,g,ok⟩ := bound ok
          cases ok
          exact atomic g
      | seq_cst =>
          rw [perform] at ok
          obtain ⟨_,_,ok⟩ := bound ok
          obtain ⟨⟨_,_⟩,g,ok⟩ := bound ok
          cases ok
          have a := atomic g
          exact (learned w.history me (view_if (reads op) w.history.fenced)).trans a
  | find_thread_local =>
      rw [perform] at ok
      obtain ⟨_,_,ok⟩ := bound ok
      cases ok
      exact .refl _
  | fence => rw [perform] at ok; cases ok; exact learned _ _ _
  | wait =>
      rw [perform] at ok
      obtain ⟨_,_,ok⟩ := bound ok
      obtain ⟨_,_,ok⟩ := bound ok
      obtain ⟨_,_,ok⟩ := bound ok
      obtain ⟨_,_,ok⟩ := bound ok
      obtain ⟨_,_,ok⟩ := bound ok
      obtain ⟨_,g,ok⟩ := bound ok
      cases ok
      exact record g
  | wake => simp only [perform.eq_def] at ok; cases ok; exact .refl _
  | await_reply =>
      obtain ⟨_,_⟩ := c
      rw [perform] at ok
      obtain ⟨_,g,ok⟩ := bound ok
      obtain ⟨_,_,ok⟩ := bound ok
      cases ok
      have a := fill g
      exact a

end Rattle.Sep.Adequate
