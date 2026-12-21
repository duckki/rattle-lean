-- Reference: rattle/logic/triples/src/Triple.antt
-- Reference: rattle/logic/sep/src/Proofs/Possible.antt
module

public import Rattle.Logic.Triples.Triple

@[expose] public section
namespace Rattle.Triples
open Rattle.Assertions Rattle.Denotation Rattle.Trees
universe u
variable {R : Resources.{u}} {A : Type} {L : Logic R} {c : Claim}

theorem skip {I O : Code A → Assertion R} (h : ∀ s, Entails (I s) (O s))
    : Leads L c I O := by
  apply Leads.by_ghost
  intro s v x p v' e m xm j hm w n v'' d b z k hb f ok
  exact ⟨z,⟨b,xm,R.comm k,hb,m,x,R.comm j,L.mint.mono d (R.right_unit _) hm,
    (O s).mono (fun _ g => d _ (e _ g)) (R.right_unit _) (h s v x p)⟩,ok⟩

theorem Triple.ret {P : Assertion R} {a : A} {Q : A → Assertion R} (h : Entails P (Q a))
    : Triple L c P (Trees.pure a) Q := by
  refine ⟨.by_ghost ?_⟩
  rintro t v r ⟨rfl,hp⟩ w g m s j hm world n w' g' b y k hb f frame
  have hq := (Q a).mono (fun i e => g' i (g i e)) (R.right_unit r) (h v r hp)
  exact ⟨y, ⟨b,s,R.comm k,hb,m,r,R.comm j,L.mint.mono g' (R.right_unit m) hm,a,rfl,hq⟩, frame⟩

-- A return has no children. The denotation of a statement can be equal
-- to a pure return even if the two trees were built with different seeds.
theorem eq_pure {t : Code A} {a : A} (h : t.raw.out.1 = .ret a) : t = Trees.pure a := by
  obtain ⟨raw⟩ := t
  change (AnTT.M.out raw).1 = Node.ret a at h
  change Tree.mk raw = Tree.mk (Trees.pure a).raw
  apply congrArg Tree.mk
  induction raw using Quot.inductionOn with
  | _ x =>
      change x.out.1 = .ret a at h
      apply Quot.sound
      refine ⟨fun x y => x.out.1 = .ret a ∧ y.out.1 = .ret a, ⟨h,rfl⟩, ?_⟩
      rintro x y ⟨hx,hy⟩
      generalize x.out = p at hx ⊢
      generalize y.out = q at hy ⊢
      obtain ⟨s,f⟩ := p
      obtain ⟨u,g⟩ := q
      change s = _ at hx
      change u = _ at hy
      cases hx
      cases hy
      exact ⟨.ret a,f,g,rfl,rfl,fun p => nomatch p⟩

theorem Triple.of_ret {P : Assertion R} {t : Code A} {a : A} {Q : A → Assertion R}
    (result : t.raw.out.1 = .ret a) (post : Entails P (Q a))
    : Triple L c P t Q := by
  rw [eq_pure result]
  exact Triple.ret post

-- A fault contradicts a derivation when the precondition is compatible
-- with the mint and a machine state.
def Possible (L : Logic R) (P : Assertion R) :=
  ∃ v r, (sep P (sep L.mint (someA fun w => someA (everything L w)))).holds v r

def PossibleAt (L : Logic R) (w : Machine.World) (n : Nat) (v : Machine.View)
    (P : Assertion R) :=
  ∃ r, (sep P (sep L.mint (everything L w n))).holds v r

variable {w : Machine.World} {n : Nat} {v : Machine.View}

theorem PossibleAt.possible {P : Assertion R} (h : PossibleAt L w n v P)
    : Possible L P := by
  obtain ⟨r,a,b,j,hp,m,t,k,hm,ht⟩ := h
  exact ⟨v,r,a,b,j,hp,m,t,k,hm,w,n,ht⟩

private theorem possible_ghost {P Q : Assertion R} (h : Entails P (ghostly L Q))
    (p : PossibleAt L w n v P)
    : PossibleAt L w n v Q := by
  obtain ⟨r,a,b,j,hp,m,t,k,hm,ht⟩ := p
  obtain ⟨ma,jma,jr⟩ := R.assoc (R.comm k) (R.comm j)
  obtain ⟨y,⟨s,u,k',hs,m',q,j',hm',hq⟩,_⟩ :=
    h v a hp v (fun _ => id) m ma (R.comm jma) hm w n v (fun _ => id) t r (R.comm jr) ht
      R.unit ⟨r, R.right_unit _⟩
  obtain ⟨ms,kms,ky⟩ := R.assoc (R.comm j') (R.comm k')
  exact ⟨y,q,ms,ky,hq,m',s,kms,hm',hs⟩

-- Eliminate the ghost derivation up to the first machine step.
private theorem possible_leads {I O : Code A → Assertion R} {t : Code A}
    (noStep : ∀ K, ¬ PossibleAt L w n v (tree_rule L c K t))
    (d : Leads L c I O) (p : PossibleAt L w n v (I t))
    : PossibleAt L w n v (O t) := by
  induction d with
  | by_ghost h => exact possible_ghost (h t) p
  | by_step h =>
      obtain ⟨r,a,b,j,hp,hb⟩ := p
      exact False.elim (noStep _ ⟨r,a,b,j,h t v a hp,hb⟩)
  | by_way_of _ _ ih jk => exact jk (ih p)
  | by_cases _ _ h _ ih =>
      obtain ⟨r,a,b,j,hp,hb⟩ := p
      obtain ⟨i,hi⟩ := h t v a hp
      exact ih i ⟨r,a,b,j,hi,hb⟩
  | by_waiting _ top _ h _ _ =>
      obtain ⟨r,x,y,k,hp,hy⟩ := p
      obtain ⟨_,_,s,j',_,a,b,j,ha,hb⟩ := h t v x hp
      have step := hb v (fun _ => id) a s (R.comm j) ha [] v (fun _ => id)
        R.unit s (R.right_unit _) trivial
      exact False.elim (noStep (top []) ⟨r,x,y,k,
        (tree_rule L c (top []) t).mono (fun _ => id) (R.comm j') step,hy⟩)
  | by_repeating _ top h _ _ =>
      obtain ⟨r,x,y,k,hp,hy⟩ := p
      obtain ⟨a,b,j,ha,hb⟩ := h t v x hp
      exact False.elim (noStep top ⟨r,x,y,k,hb v (fun _ => id) a x (R.comm j) ha,hy⟩)

theorem Triple.first {P : Assertion R} {t : Code A} {Q : A → Assertion R}
    (d : Triple L c P t Q) (p : PossibleAt L w n v P)
    : (∃ a, Trees.pure a = t) ∨ ∃ K, PossibleAt L w n v (tree_rule L c K t) := by
  by_cases step : ∃ K, PossibleAt L w n v (tree_rule L c K t)
  · exact .inr step
  obtain ⟨r,a,b,j,hp,hb⟩ := p
  obtain ⟨_,_,_,_,⟨x,e,_⟩,_⟩ :=
    possible_leads (fun K hk => step ⟨K,hk⟩) d.leads (t := t)
      (v := v) ⟨r,a,b,j,⟨rfl,hp⟩,hb⟩
  exact .inl ⟨x,e⟩

theorem Triple.no_immediate_fault {P : Assertion R} {t : Code A} {Q : A → Assertion R}
    (d : Triple L c P t Q) (p : Possible L P)
    : root t ≠ .fault := by
  intro fault
  obtain ⟨v,r,a,b,j,hp,m,s,k,hm,w,n,hs⟩ := p
  rcases d.first (w := w) (n := n) (v := v) ⟨r,a,b,j,hp,m,s,k,hm,hs⟩ with ⟨x,e⟩ | ⟨K,hK⟩
  · rw [← e] at fault
    change Node.ret x = Node.fault at fault
    cases fault
  · unfold tree_rule at hK
    rw [fault] at hK
    obtain ⟨_,_,_,_,bad,_⟩ := hK
    exact bad

private theorem performs_acts {r : Request} {Φ : RequestAnswer r → Assertion R}
    : Entails (performs L c r Φ) (acts L c r fun a => afterwards L c r (Φ a)) := by
  cases r <;> first | exact fun _ _ => id | exact fun _ _ h => h none

/-- For every choice at an initial world request, the machine operation
    is defined. This includes requests that do not return an answer. -/
theorem Triple.request_defined {P : Assertion R} {t : Code A} {Q : A → Assertion R}
    (d : Triple L c P t Q) (p : PossibleAt L w n (w.history.views c.thread) P)
    {r : Request} {next : RequestAnswer r → Code A}
    (op : root t = .op (.inl (.on_world r)) next)
    : IsDefined L c.thread r w := by
  rcases d.first p with ⟨x,e⟩ | ⟨K,hK⟩
  · rw [← e] at op
    change Node.ret x = Node.op _ _ at op
    cases op
  unfold tree_rule at hK
  rw [op] at hK
  obtain ⟨all,x,y,j,⟨_,h⟩,mint,state,k,_,hw⟩ := hK
  obtain ⟨_,_,f,js,_,V,a,b,jv,hact,hseen⟩ :=
    performs_acts (L := L) (r := r) (c := c) (Φ := fun ans => K (next ans)) _ _ h
  obtain ⟨xs,hxs,_⟩ := R.assoc k (R.comm j)
  obtain ⟨fs,hfs,_⟩ := R.assoc js (R.comm hxs)
  obtain ⟨as,has,_⟩ := R.assoc (R.comm jv) hfs
  obtain ⟨_,⟨defined,_⟩,_⟩ := hact w n hseen (w.history.views c.thread) (fun _ e => False.elim (Bool.false_ne_true e))
    state as has hw R.unit ⟨_, R.right_unit _⟩
  exact defined

end Rattle.Triples
