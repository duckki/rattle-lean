-- Reference: rattle/logic/semantics/trees/src/Proofs/Tree.antt
-- Reference: rattle/logic/triples/src/Triple.antt
-- Reference: rattle/logic/sep/src/Proofs/Leads.antt
module

public import Rattle.Logic.Triples.Transport

@[expose] public section
namespace Rattle.Triples.Bind

open Rattle Rattle.AnTT Rattle.Trees Rattle.Triples Rattle.Assertions

-- A generated tree caches a finite prefix. Its children continue from
-- their own seeds, independently of how much of that cache remains.
section
variable {S : Type} {P : S → Type} {X : Type} (g : X → F S P X)

private theorem cached (n : Nat) (x : X)
    : (Cached.cache g n x).out
      = ⟨(g x).1, fun p => Cached.cache g (n - 1) ((g x).2 p)⟩ := by
  cases n with
  | succ => rfl
  | zero =>
      have child (p : P (g x).1) :
          (Limit.corec g x).child p = Limit.corec g ((g x).2 p) := by
        unfold Limit.child Limit.corec
        congr 1
      exact congrArg (Sigma.mk (g x).1) (funext fun p => congrArg Cached.limit (child p))

private theorem depth (n m : Nat) (x : X)
    : M.wrap (Cached.cache g n x) = M.wrap (Cached.cache g m x) := by
  apply Quot.sound
  refine ⟨fun a b => ∃ i j y, a = Cached.cache g i y ∧ b = Cached.cache g j y,
    ⟨n,m,x,rfl,rfl⟩,?_⟩
  rintro a b ⟨i,j,y,rfl,rfl⟩
  exact ⟨_,_,_,cached g i y,cached g j y,fun _ => ⟨_,_,_,rfl,rfl⟩⟩

private theorem unfold_corec (x : X)
    : (M.corec g x).out = ⟨(g x).1, fun p => M.corec g ((g x).2 p)⟩ := by
  exact congrArg (Sigma.mk (g x).1) (funext fun _ => depth g _ _ _)

private theorem reproduce (inj : M S P → X)
    (step : ∀ t, g (inj t) = ⟨t.out.1, fun p => inj (t.out.2 p)⟩)
    (t : M S P)
    : M.corec g (inj t) = t := by
  induction t using Quot.inductionOn with
  | _ raw =>
      apply Quot.sound
      refine ⟨fun a b => ∃ n, a = Cached.cache g n (inj (M.wrap b)), ⟨_,rfl⟩, ?_⟩
      rintro a b ⟨n,rfl⟩
      rw [cached,step]
      exact ⟨_,_,_,rfl,rfl,fun _ => ⟨_,rfl⟩⟩

end

variable {A B : Type} {E : Signature}
theorem root_node (n : Node E A (Tree E A)) : root (node n) = n := by
  unfold root node from_raw M.hold
  simp only [unfold_corec]
  cases n <;> simp only [map_children,graft,Encoding.split,Encoding.join]
  all_goals
    congr 1
    funext i
    apply congrArg Tree.mk
    exact reproduce (fun u : F (Node E A Unit) Encoding.Position (M (Node E A Unit) Encoding.Position) => ⟨u.1, fun p => M.out (u.2 p)⟩) M.out (fun _ => rfl) _

theorem generated {X : Type} (grow : X → Node E A X) (x : X)
    : root (generate grow x) = map_children (generate grow) (grow x) := by
  unfold root generate from_raw
  simp only [unfold_corec]
  cases grow x <;> rfl

-- After a return the bind generator copies the entire right subtree.
private theorem copy (k : A → Tree E B) (t : Tree E B)
    : generate (grow_bind k) (.inr t) = t := by
  change Tree.mk _ = Tree.mk t.raw
  apply congrArg Tree.mk
  exact reproduce (fun x => Encoding.split (grow_bind k x))
    (fun raw => Sum.inr (from_raw raw))
    (by
      intro raw
      change Encoding.split (map_children Sum.inr (map_children from_raw (Encoding.join raw.out))) = _
      generalize raw.out = h
      obtain ⟨s,f⟩ := h
      cases s <;> first | rfl | simp [Encoding.join, map_children, graft, Encoding.split, from_raw]
      all_goals congr; first | exact Subsingleton.elim _ _ | funext i; cases i)
    t.raw

theorem root_bind (t : Tree E A) (k : A → Tree E B)
    : root (t >>= k) = graft (fun a => root (k a)) (fun x => x >>= k) (root t) := by
  change root (generate (grow_bind k) (.inl t)) = _
  rw [generated, grow_bind]
  cases root t <;> try rfl
  case ret a =>
    simp only [graft]
    cases root (k a) <;> simp only [map_children,graft,copy]

theorem rebuild (t : Tree E A) : node (root t) = t := by
  change Tree.mk _ = Tree.mk t.raw
  apply congrArg Tree.mk
  have eq : Encoding.split (map_children Tree.raw (root t)) = t.raw.out := by
    unfold root
    generalize t.raw.out = h
    obtain ⟨s,f⟩ := h
    cases s <;> first | rfl | simp [Encoding.join, map_children, graft, Encoding.split]
    all_goals congr; first | exact Subsingleton.elim _ _ | funext i; cases i
  change M.hold (Encoding.split (map_children Tree.raw (root t))) = _
  rw [eq]
  exact reproduce (fun u => ⟨u.1, fun p => M.out (u.2 p)⟩) M.out (fun _ => rfl) t.raw

theorem bind_return {t : Code A} {k : A → Code B} {a : A} (h : t.raw.out.1 = .ret a)
    : (t >>= k) = k a := by
  apply (rebuild _).symm.trans
  rw [root_bind, eq_pure h]
  exact rebuild _

theorem bind_operation {t : Code A} {o : Operation} {next : Answer o → Code A}
    (h : root t = .op o next) (k : A → Code B)
    : root (t >>= k) = .op o (fun i => next i >>= k) := by
  rw [root_bind,h]
  rfl

-- The left computation can use any of Rattle's Leads rules. Upon a
-- return, continue with the proof for that particular result.
theorem bind_triple {R : Resources.{0}} {L : Logic R} {c : Claim} {t : Code A}
    {k : A → Code B} {P : Assertion R} {Q : A → Assertion R} {T : B → Assertion R}
    (first : Triple L c P t Q) (more : ∀ a, Triple L c (Q a) (k a) T)
    : Triple L c P (t >>= k) T := by
  let rel := fun x y => (x >>= k) = y
  have preserves : Preserves rel := by
    rintro x _ rfl
    rw [root_bind]
    cases root x with
    | ret => exact .ret
    | fault => exact .fault
    | choose => exact .choice (fun _ => rfl)
    | op => exact .op (fun _ => rfl)
  constructor
  apply Leads.by_way_of _ (Leads.by_way_of (first.leads.transport preserves) _)
  · apply skip
    rintro _ _ _ ⟨rfl,p⟩
    exact ⟨t,rfl,rfl,p⟩
  · apply Leads.by_cases A (fun a => at_tree (k a) (Q a)) _ (fun a => (more a).leads)
    rintro _ _ _ ⟨_,rfl,a,rfl,q⟩
    exact ⟨a,(bind_return (a := a) rfl).symm,q⟩

/-- Chain a step whose response satisfies a pure condition. -/
theorem bind_when {R : Resources.{0}} {L : Logic R} {c : Claim} {t : Code A}
    {k : A → Code B} {P : Assertion R} {Q : A → Assertion R} {T : B → Assertion R}
    {valid : A → Prop}
    (first : Triple L c P t (fun a => given (valid a) (Q a)))
    (more : ∀ a, valid a → Triple L c (Q a) (k a) T)
    : Triple L c P (t >>= k) T := by
  apply bind_triple first
  intro a
  constructor
  apply Leads.by_cases (PLift (valid a)) (fun _ => at_tree (k a) (Q a))
  · rintro _ _ _ ⟨rfl,h,p⟩
    exact ⟨⟨h⟩,rfl,p⟩
  · intro h
    exact (more a h.down).leads

/-- Change only the precondition and the resources returned at each exit. -/
theorem consequence {R : Resources.{0}} {L : Logic R} {c : Claim} {t : Code A}
    {P P' : Assertion R} {Q Q' : A → Assertion R}
    (pre : Entails P' P) (run : Triple L c P t Q) (post : ∀ a, Entails (Q a) (Q' a))
    : Triple L c P' t Q' := by
  constructor
  apply Leads.by_way_of _ (Leads.by_way_of run.leads _)
  · exact skip (fun _ v r ⟨e,h⟩ => ⟨e,pre v r h⟩)
  · exact skip (fun _ v r ⟨a,e,h⟩ => ⟨a,e,post a v r h⟩)

theorem with_fact {R : Resources.{0}} {L : Logic R} {c : Claim} {t : Code A}
    {P : Assertion R} {Q : A → Assertion R} {fact : Prop}
    (run : fact → Triple L c P t Q)
    : Triple L c (given fact P) t Q := by
  constructor
  apply Leads.by_cases (PLift fact) (fun _ => at_tree t P)
  · exact fun _ _ _ ⟨e,h,p⟩ => ⟨⟨h⟩,e,p⟩
  · exact fun h => (run h.down).leads

end Rattle.Triples.Bind

namespace Rattle.Triples
open Rattle.Assertions Rattle.Denotation Rattle.Trees

theorem Triple.reserve {R : Resources.{0}} {L : Logic R} {c : Claim}
    {A : Type} {t : Code A} {room : Room} {next : Unit → Code A}
    {P : Assertion R} {Q : A → Assertion R}
    (head : root t = .op (.inl (.reserve room)) next)
    (rest : Triple L c P (next ()) Q)
    : Triple L c P t Q := by
  constructor
  apply Leads.by_way_of _ rest.leads
  apply Leads.by_step
  rintro _ v r ⟨rfl,hp⟩
  unfold tree_rule
  rw [head]
  exact ⟨trivial,rfl,hp⟩

end Rattle.Triples

namespace Rattle.Triples.Bind
open Rattle.Assertions Rattle.Trees
variable {A B C : Type} {R : Resources.{0}} {L : Logic R} {c : Claim}
  {P : Assertion R} {Q : C → Assertion R}

theorem pure_bind (a : A) (k : A → Code B) : (Trees.pure a >>= k) = k a :=
  bind_return rfl

-- Reassociate a continuation without inspecting finite prefixes of the tree.
-- Until the first computation returns, the two nestings take the same steps.
theorem reassociate {t : Code A} {f : A → Code B} {g : B → Code C}
    (h : Triple L c P (t >>= fun a => f a >>= g) Q)
    : Triple L c P ((t >>= f) >>= g) Q := by
  let rel := fun (x y : Code C) =>
    x = y ∨ ∃ u : Code A, (u >>= fun a => f a >>= g) = x ∧ ((u >>= f) >>= g) = y
  have self (x : Code C) : Related rel (root x) (root x) := by
    cases root x
    · exact .ret
    · exact .fault
    · exact .choice fun _ => .inl rfl
    · exact .op fun _ => .inl rfl
  have step : Preserves rel := by
    rintro x y (rfl | ⟨u,rfl,rfl⟩)
    · exact self _
    rw [root_bind,root_bind (u >>= f),root_bind]
    cases root u with
    | ret a =>
        change Related rel (root (f a >>= g)) (graft _ _ (root (f a)))
        rw [← root_bind]
        exact self _
    | fault => exact .fault
    | choose n k => exact .choice fun i => .inr ⟨k i,rfl,rfl⟩
    | op o k => exact .op fun i => .inr ⟨k i,rfl,rfl⟩
  apply h.transport step (.inr ⟨t,rfl,rfl⟩) (entails_refl _)
  intro a w e
  have eq : Trees.pure a = w := by
    rcases e with e | ⟨u,e,rfl⟩
    · exact e
    have result := congrArg root e
    rw [root_bind] at result
    change _ = Node.ret a at result
    cases hu : root u with
    | ret b =>
        have hu' : u = Trees.pure b := (rebuild u).symm.trans (congrArg node hu)
        rw [hu',pure_bind] at e ⊢
        exact e.symm
    | _ => rw [hu] at result; cases result
  exact fun _ _ p => ⟨a,eq,p⟩

end Rattle.Triples.Bind
