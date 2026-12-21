-- Reference: rattle/logic/sep/src/Proofs/Leads.antt
-- Reference: rattle/logic/triples/src/Leading.antt
module

public import Rattle.Logic.Triples.Monotone
public import Rattle.Logic.Triples.Proofs

@[expose] public section
namespace Rattle.Triples
open Rattle.Assertions Rattle.Denotation Rattle.Trees
variable {R : Resources.{0}} {L : Logic R} {c : Claim} {A B : Type}

-- A change in result type can change the return node. Each operation
-- and its possible answers must be preserved up to that point.
inductive Related (rel : Code A → Code B → Prop)
    : Node (Op ⊕ₛ Call) A (Code A) → Node (Op ⊕ₛ Call) B (Code B) → Prop where
  | ret {a t} : Related rel (.ret a) t
  | fault {t} : Related rel .fault t
  | choice {n k k'} (next : ∀ x, rel (k x) (k' x))
    : Related rel (.choose n k) (.choose n k')
  | op {o k k'} (next : ∀ x, rel (k x) (k' x)) : Related rel (.op o k) (.op o k')

def Preserves (rel : Code A → Code B → Prop) :=
  ∀ t u, rel t u → Related rel (root t) (root u)

variable {rel : Code A → Code B → Prop} {t : Code A} {u : Code B}
  {I O : Code A → Assertion R}

def push (rel : Code A → Code B → Prop) (I : Code A → Assertion R) (u : Code B) :=
  someA fun t => given (rel t u) (I t)

theorem Preserves.step (h : Preserves rel) (e : rel t u)
    : Entails (tree_rule L c I t) (tree_rule L c (push rel I) u) := by
  have same := h t u e
  unfold tree_rule
  generalize root t = a at *
  generalize root u = b at *
  cases same with
  | ret | fault => exact fun _ _ bad => False.elim bad
  | choice next => exact fun _ _ k x => ⟨_,next x,k x⟩
  | @op o k k' next =>
      rintro v r ⟨may,p⟩
      exact ⟨may,under_operation (L := L) (c := c) o (F := fun x => I (k x))
        (G := fun x => push rel I (k' x)) (fun x _ _ y => ⟨_,next x,y⟩) v r p⟩

theorem Preserves.retry_step (h : Preserves rel) (e : rel t u)
    {own : Patience} {top : News → Code A → Assertion R} {news : News}
    : Entails (retry L c own top news t)
        (retry L c own (fun n => push rel (top n)) news u) := by
  rintro v r ⟨reason,x,y,j,p,q⟩
  refine ⟨reason,x,y,j,p,?_⟩
  exact frame (entails_refl _) (under_wand _ (under_all fun _ =>
    under_wand _ (h.step e))) v y q

theorem Leads.transport (d : Leads L c I O) (h : Preserves rel)
    : Leads L c (push rel I) (push rel O) := by
  induction d with
  | @by_ghost I O g =>
      apply Leads.by_ghost
      rintro u v r ⟨t,e,p⟩
      have move : Entails (O t) (push rel O u) := fun _ _ a => ⟨t,e,a⟩
      exact under_wand _ (under_shift (frame (entails_refl _) move)) v r (g t v r p)
  | by_step g =>
      apply Leads.by_step
      rintro u v r ⟨t,e,p⟩
      exact h.step e v r (g t v r p)
  | by_way_of _ _ a b => exact .by_way_of a b
  | by_cases X k g _ ih =>
      apply Leads.by_cases X (fun i => push rel (k i)) _ ih
      rintro u v r ⟨t,e,p⟩
      obtain ⟨i,a⟩ := g t v r p
      exact ⟨i,t,e,a⟩
  | by_waiting own top news g _ ih =>
      apply Leads.by_waiting own (fun n => push rel (top n)) news
      · rintro u v r ⟨t,e,p⟩
        exact h.retry_step e v r (g t v r p)
      · intro n
        apply Leads.by_way_of (ih n)
        apply skip
        rintro u v r ⟨t,e,b,p⟩
        cases b
        · exact ⟨false,h.retry_step e v r p⟩
        · exact ⟨true,t,e,p⟩
  | by_repeating partial' top g _ ih =>
      apply Leads.by_repeating partial' (push rel top)
      · rintro u v r ⟨t,e,p⟩
        exact under_free _ (h.step e) v r (g t v r p)
      · apply Leads.by_way_of ih
        apply skip
        rintro u v r ⟨t,e,b,p⟩
        cases b
        · exact ⟨false,under_free _ (h.step e) v r p⟩
        · exact ⟨true,t,e,p⟩

theorem Triple.transport {P P' : Assertion R} {Q : A → Assertion R} {Q' : B → Assertion R}
    (d : Triple L c P t Q) (h : Preserves rel) (e : rel t u)
    (pre : Entails P' P)
    (post : ∀ a w, rel (Trees.pure a) w → Entails (Q a) (at_return Q' w))
    : Triple L c P' u Q' := by
  constructor
  apply Leads.by_way_of _ (Leads.by_way_of (d.leads.transport h) _)
  · apply skip
    rintro _ v r ⟨rfl,p⟩
    exact ⟨t,e,rfl,pre v r p⟩
  · apply skip
    rintro w v r ⟨_,eq,a,rfl,p⟩
    exact post a w eq v r p

end Rattle.Triples
