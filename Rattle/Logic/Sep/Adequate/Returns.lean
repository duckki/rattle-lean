-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Adequate/Calls.antt
-- Total calls on fair runs, independent of any claim by the caller.
module

public import Rattle.Logic.Sep.Adequate.Observe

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

-- Follow the real run up to the call. Rebuild just this thread's plan
-- with a total row, then use the ledger to exclude an infinite suffix.
theorem total_call (bodies : Bodies M p) (total : AlwaysTotal M i)
    {since : Nat} {k : Caller} {cs : List Caller} (start : x.time = 0)
    (moved : r.turn since = some (me,at_node (.op (.inr i) k) cs))
    (inside : ∀ j v, since < j → (r.pool j)[me]? ≠ some (at_node (root (k v)) cs))
    : False := by
  obtain ⟨step,count,_,turn⟩ := r.step since
  rw [turn] at moved
  rcases decompose (A := M) step (r.left (since+1)) with ⟨no,_⟩ |
      ⟨id,t,move,yes,found,awake,c,_⟩
  · rw [no] at moved; contradiction
  rw [yes] at moved
  cases moved
  obtain ⟨pool,world,off⟩ := call_taken (L := M) move
  rw [c,off] at count
  obtain ⟨y,hy,ey,_⟩ := until_time (T := everyone x) bodies (x := x) trivial
    (k := since) (by omega)
  rw [← ey] at found awake
  obtain ⟨z,_,same,_,P,g,h⟩ := ready hy found awake
  rw [ey] at found awake
  rw [same,ey] at h
  let sc : Scope := { exit := some (k,cs) }
  obtain ⟨a,Q,act,live⟩ := observe (scope' := sc) bodies bulletin.toObjectiveState
    total rfl (fun _ t l => ⟨l,fun _ => t,by simp [sc]⟩) g h
  obtain ⟨plan,_,H,d,u⟩ := move_local (news := z.news) bodies (.calls i k cs) act live
  let s : Stamp := ⟨plan,none,sc⟩
  let book := z.books.put me s
  have lt := (List.getElem?_eq_some_iff.mp found).choose
  have good : Good M p (r.pool (since+1)) (r.world (since+1)) (r.left (since+1)) book := by
    rw [pool,world,← show r.left since = r.left (since+1) from count]
    apply return_seat (s := s) lt ⟨.refl _,fun _ _ => id⟩ _ u
    exact ⟨d,fun e => by rw [unblocked awake] at e; contradiction⟩
  have clear : Clear r (since+1) book.desk := by
    intro j
    by_cases e : j = me
    · subst j
      simp only [book,Books.put,ite_eq_left,s,sc]
      refine ⟨trivial,?_⟩
      rintro m late t f ⟨k',cs',v,eq,rfl⟩
      cases eq
      exact inside m v late f
    simp only [book,Books.put,ite_eq_right e]
    exact ⟨(z.clear j).1,fun m l => (z.clear j).2 m (by omega)⟩
  let y : Moment r := ⟨since+1,book,good,fun _ e => z.fresh _ (by omega),clear⟩
  have born : y.born me := by simp [born,y,pool,lt]
  have eq : y.scope me = sc := by simp [scope,y,book,Books.put,s]
  let T := (everyone y).narrow (fun a => a.born me ∧ a.scope me = sc)
    ⟨y,trivial,born,eq⟩ (by
      intro a b e _ h
      exact ⟨later e h.1,((e.2.scopes me).resolve_right
        (fun l => Nat.not_le_of_gt h.1 l.1)).trans h.2⟩)
  apply cannot_stay (me := me) bodies (T := T)
  intro a ha
  have same : a.scope me = sc := ha.2.2
  refine ⟨ha.2.1,by simp,fun _ => .inl ⟨(a.clear me).1,.inr ?_⟩,?_⟩
  · simp [same,sc]
  · intro _ whole; simp [same,sc] at whole

end Moment

theorem total_from {main : Invocation} {source : Machine.State → Prop}
    (bodies : Bodies M p)
    (init : ∀ s, source s → Launched (support interpret D m contracts) main s)
    (total : AlwaysTotal M i)
    : CallReturns M p main i source := by
  intro run start endless fair quiet me since k cs moved inside
  obtain ⟨r,e,turn,_,x,z,_⟩ := journey bodies (init _ start) endless false fair quiet
  rw [← turn] at moved
  apply Moment.total_call bodies total z moved
  intro j v late
  have h := inside j v late
  rwa [e,thread_in] at h

theorem total_call_returns {main : Invocation} (bodies : Bodies M p)
    (init : Started (support interpret D m contracts) p main)
    (total : AlwaysTotal M i)
    : CallReturns M p main i :=
  total_from bodies (fun _ => init.launch) total

end Rattle.Sep.Adequate
