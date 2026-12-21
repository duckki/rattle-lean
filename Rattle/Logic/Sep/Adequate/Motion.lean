-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/sep/src/Adequate/Plans.antt
-- Reference: rattle/logic/sep/src/Adequate/Machine.antt
-- One plan transition, with any number of other threads left alone.
module

public import Rattle.Logic.Sep.Adequate.Books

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

def Took (A : Logic (space C)) (p : Program) (ts : List Thread) (w : World) (n : Nat)
    (b : Books) (me : Nat) (cost : Plan) :=
  ∃ t,
    ts[me]? = some t
    ∧ is_blocked w me = false
    ∧ LocalMove A p me (b.desk me).scope w n (aside A p ts w b me) b.news t
        (b.desk me).plan cost

structure Follows (A : Logic (space C)) (p : Program) (ts : List Thread) (w : World)
    (n : Nat) (b : Books) (us : List Thread) (c : Books)
    : Prop where
  scopes
    : ∀ i,
        (c.desk i).scope = (b.desk i).scope
        ∨ ts.length ≤ i
          ∧ (c.desk i).scope.exit = none
          ∧ ∃ j, (c.desk i).scope.limit = (b.desk j).scope.limit
  count : ts.length ≤ us.length
  grows : ∀ {z}, z ∈ b.news → z ∈ c.news
  plans : ∀ i, i < ts.length → c.desk i = b.desk i ∨ Took A p ts w n b i (c.desk i).plan

theorem put_same (s : Stamp) : aside A p ts w (b.put me s) me = aside A p ts w b me := by
  have eq : (fun j => if j = me then emp else chair A p ts w (b.put me s) j) =
      (fun j => if j = me then emp else chair A p ts w b j) := by
    funext i
    by_cases e : i = me
    · simp [e]
    · simp [chair,Books.put,e]
  unfold aside others
  rw [eq]
  rfl

theorem at_same {P : Pred C} {s : Stamp} (found : ts[me]? = some t)
    (off : is_blocked w me = false) (g : Paced A p me s.scope t s.plan P)
    (h : AtSeat A w n me P (aside A p ts w b me))
    : Good A p ts w n (b.put me s) := by
  apply fill_seat found (P := P)
  · simp only [Books.put,ite_eq_left]
    exact ⟨g,fun e => by rw [off] at e; contradiction⟩
  rwa [put_same]

theorem follows_put {s : Stamp} (lt : ts.length ≤ us.length)
    (same : s.scope = (b.desk me).scope) (took : Took A p ts w n b me s.plan)
    : Follows A p ts w n b us (b.put me s) where
  -- A new thread inherits the parent's limit and starts with an empty stack.
  scopes := by
    intro j; left; by_cases e : j = me <;> simp [Books.put,e,same]
  count := lt
  grows := id
  plans := by
    intro i _
    by_cases h : i = me
    · subst i; right; simpa [Books.put] using took
    · left; simp [Books.put,h]

def Advanced (A : Logic (space C)) (p : Program) (ts : List Thread) (w : World) (n : Nat)
    (b : Books) (me : Nat) (us : List Thread) (u : World) (k : Nat) :=
  ∃ c,
    Good A p us u k c
    ∧ c.horizon = b.horizon
    ∧ Follows A p ts w n b us c
    ∧ Took A p ts w n b me (c.desk me).plan
    ∧ ∀ i,
        ts.length ≤ i
        → i < us.length
        → (c.desk i).scope.exit = none ∧ (c.desk i).scope.limit = (b.desk me).scope.limit

theorem changed {k : Nat} (lt : me < ts.length) (g : Preserves w u me)
    (move : Took A p ts w n b me a)
    (alive : is_blocked u me = false)
    (next : Sitting A p me (b.desk me).scope u k (aside A p ts w b me) t a)
    : Advanced A p ts w n b me (ts.set me t) u k := by
  obtain ⟨P,e,h⟩ := next
  let z : Stamp := ⟨a,none,(b.desk me).scope⟩
  have x : Seats A p me u z t P := ⟨e,fun h => by rw [alive] at h; contradiction⟩
  exact ⟨
    b.put me z,
    return_seat lt g x h,
    rfl,
    follows_put (by simp) rfl move,
    by simpa [Books.put,z] using move,
    by simp; omega
  ⟩

def both (P Q : Assertion R) : Assertion R where
  holds v x := P.holds v x ∧ Q.holds v x
  mono g j h := ⟨P.mono g j h.1,Q.mono g j h.2⟩

-- If the wait blocks, keep the identity of its ticket until this
-- thread moves. Both sides of afterwards use the same resource.
theorem after_wait {scope : Scope} {f : Fold} {K J : Pred C} {r : Request}
    (lim : Allowed A me scope f)
    (sleep : is_blocked u me = true → Waits r false)
    (next : Paced A p me scope t a (K ∗ J))
    (h : AtSeat A u n me (afterwards A ⟨me,f⟩ r K ∗ J) F)
    : ∃ pin P, Seats A p me u ⟨a,pin,scope⟩ t P ∧ AtSeat A u n me P F := by
  cases r <;> try exact ⟨none,_,⟨next,fun e => False.elim (sleep e)⟩,h⟩
  rename_i ptr expected timeout
  by_cases e : is_blocked u me = true
  · have no : timeout = false := sleep e
    subst timeout
    let wake := on_waking A me K
    have g
        : Entails (afterwards A ⟨me,f⟩ (.wait ptr expected false) K)
            (someA fun pin => both wake (Account A me (Strict A me scope) pin)) := by
      intro v r h
      have x := h none
      obtain ⟨side,y⟩ := h (some ⟨rfl⟩)
      cases side with
      | true => exact ⟨none,x,y⟩
      | false =>
          obtain ⟨s,b,z,l,j,ticket,proof⟩ := y
          refine ⟨some (s,b),x,?_,(A.ticket me s b).mono (fun _ => id) j ticket⟩
          intro eq
          subst b
          obtain ⟨⟨dead,empty⟩,_⟩ := proof
          exact ⟨fun strict => by
            have := total_iff.mp (lim.2 strict)
            change may_deadlock f = true at dead
            rw [this] at dead; contradiction,empty⟩
    obtain ⟨pin,x⟩ := ((separate h).mapAt g).extractAt
    refine ⟨
      pin,
      both wake (Account A me (Strict A me scope) pin) ∗ J,
      ⟨
        .weaken (frame (fun _ _ h => h.1) (entails_refl _)) (.dozing next),
        fun _ => discard.then' (fun _ _ h => h.2)
      ⟩,
      combine x
    ⟩
  exact ⟨none,_,⟨.dozing next,fun g => False.elim (e g)⟩,
    h.mapAt (frame (fun _ _ h => h none) (entails_refl _))⟩

theorem physical_request {j : Nat} {r : Request} {k : RequestAnswer r → Computation}
    {cs : List Caller} {x : RequestAnswer r} {choice : RequestChoice r} {P : Pred C}
    (found : ts[me]? = some (at_node (.op (.inl (.on_world r)) k) cs))
    (awake : is_blocked w me = false)
    (ok : perform (M).target me r choice w = .done (x,u))
    (fresh : Fresh b.horizon (passed_over w r choice))
    (g
      : Exposed M p me (b.desk me).scope (at_node (.op (.inl (.on_world r)) k) cs)
          (b.desk me).plan P)
    (h : AtSeat M w (before (is_setback M r choice) j) me P (aside M p ts w b me))
    : Advanced M p ts w (before (is_setback M r choice) j) b me
        (ts.set me (at_node (root (k x)) cs)) u j := by
  generalize eq : (b.desk me).plan = a at g
  cases g with
  | @action f job _ K _ _ rest J _ lim action next =>
      have lt := (List.getElem?_eq_some_iff.mp found).choose
      have keep : Preserves w u me := ⟨request_growth ok,fun i ne e =>
        (blocked_after ok i e).resolve_right (fun h => ne h.1)⟩
      have sleep : is_blocked u me = true → Waits r false := fun e =>
        ((blocked_after ok me e).resolve_left (by simp [awake])).2
      have done : Offers job [] := by
        cases action with
        | usual budget => exact budget.done
        | request e => subst job; exact .inl rfl
      have act : AtSeat M w (before (is_setback M r choice) j) me
          (performs M ⟨me,f⟩ r K ∗ J) (aside M p ts w b me) := by cases action <;> exact h
      have x' := future_request frontier ok fresh act
      obtain ⟨pin,_,seated,live⟩ := after_wait lim sleep (next x) x'
      have moved : Took M p ts w (before (is_setback M r choice) j) b me rest :=
        ⟨_,found,awake,by rw [eq]; exact pop done⟩
      refine ⟨
        _,
        return_seat lt keep seated live,
        rfl,
        follows_put (by simp) rfl moved,?_,
        by simp; omega
      ⟩
      simpa [Books.put] using moved

end Rattle.Sep.Adequate
