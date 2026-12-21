-- Reference: rattle/logic/assertions/src/Derived.antt
-- Reference: rattle/logic/specs/src/Proofs/SepAssertion.antt
module

public import Rattle.Logic.Assertions.Assertion

@[expose] public section
namespace Rattle.Assertions
open Rattle.Machine
universe u
variable {R : Resources.{u}} {P Q F G H : Assertion R}

scoped infixr:54 " ∗ " => sep

theorem entails_refl (P : Assertion R) : Entails P P := fun _ _ => id

theorem Entails.then' (h : Entails P Q) (k : Entails Q G) : Entails P G :=
  fun v r p => k v r (h v r p)

theorem assertion_eq (h : Entails P Q) (k : Entails Q P) : P = Q := by
  cases P
  cases Q
  congr
  funext v r
  exact propext ⟨h v r,k v r⟩

theorem frame (h : Entails P Q) (e : Entails F G) : Entails (P ∗ F) (Q ∗ G) := by
  rintro v _ ⟨a,b,j,p,f⟩
  exact ⟨a,b,j,h v a p,e v b f⟩

theorem sep_comm (P Q : Assertion R) : P ∗ Q = Q ∗ P := by
  apply assertion_eq <;> rintro v _ ⟨a,b,j,p,q⟩ <;> exact ⟨b,a,R.comm j,q,p⟩

theorem sep_assoc (P Q F : Assertion R) : (P ∗ Q) ∗ F = P ∗ Q ∗ F := by
  apply assertion_eq
  · rintro _ _ ⟨_,c,k,⟨a,b,j,p,q⟩,f⟩
    obtain ⟨bc,t,l⟩ := R.assoc j k
    exact ⟨a,bc,l,p,b,c,t,q,f⟩
  · rintro _ _ ⟨a,_,k,p,b,c,j,q,f⟩
    obtain ⟨ab,t,l⟩ := R.assoc (R.comm j) (R.comm k)
    exact ⟨ab,c,R.comm l,⟨a,b,R.comm t,p,q⟩,f⟩

instance : Std.Commutative (@sep R) := ⟨sep_comm⟩
instance : Std.Associative (@sep R) := ⟨sep_assoc⟩

theorem discard : Entails (P ∗ Q) P := by
  rintro _ _ ⟨_,_,j,h,_⟩
  exact P.mono (fun _ => id) j h

@[simp]
theorem sep_emp (P : Assertion R) : P ∗ emp = P := by
  apply assertion_eq discard
  exact fun _ r h => ⟨r,R.unit,R.right_unit _,h,trivial⟩

@[simp] theorem emp_sep (P : Assertion R) : emp ∗ P = P := by rw [sep_comm,sep_emp]

theorem apply_wand : Entails (wand P Q ∗ P) Q := by
  rintro v _ ⟨a,b,j,w,p⟩
  exact w v (fun _ => id) b _ j p

theorem preserve (h : Entails P Q) : Entails P (upd Q) :=
  fun v r hp _ ok => ⟨r,h v r hp,ok⟩

theorem upd_frame (h : Entails P (upd Q)) : Entails (P ∗ F) (upd (Q ∗ F)) := by
  rintro v _ ⟨a,b,j,p,f⟩ s ⟨_,k⟩
  obtain ⟨bs,t,l⟩ := R.assoc j k
  obtain ⟨x,q,_,u⟩ := h v a p bs ⟨_,l⟩
  obtain ⟨xb,jb,ks⟩ := R.assoc (R.comm t) (R.comm u)
  exact ⟨xb,⟨x,b,R.comm jb,q,f⟩,_,R.comm ks⟩

theorem upd_then (h : Entails P (upd Q)) (k : Entails Q (upd G)) : Entails P (upd G) := by
  intro v r hp f ok
  obtain ⟨s,hq,ok⟩ := h v r hp f ok
  exact k v s hq f ok

theorem at_sep (P Q : Assertion R) (v : View)
    : at_view (P ∗ Q) v = at_view P v ∗ at_view Q v :=
  rfl

theorem Objective.at_eq (h : Objective P) (v : View) : at_view P v = P :=
  assertion_eq (fun w => h v w) (fun w => h w v)

def Valid (P : Assertion R) : Prop := ∃ r, P.holds (fun _ => false) r

theorem Valid.permute (eq : P = Q) (h : Valid Q) : Valid P := eq.symm ▸ h

theorem Valid.map (h : Valid (P ∗ F)) (e : Entails P Q) : Valid (Q ∗ F) := by
  obtain ⟨r,p⟩ := h
  exact ⟨r,frame e (entails_refl F) _ _ p⟩

theorem Valid.update (h : Valid (P ∗ F)) (e : Entails P (upd Q)) : Valid (Q ∗ F) := by
  obtain ⟨_,a,b,j,p,f⟩ := h
  obtain ⟨x,q,_,t⟩ := e _ a p b ⟨_,j⟩
  exact ⟨_,x,b,t,q,f⟩

theorem Valid.extract {A : Sort _} {K : A → Assertion R} (h : Valid (someA K ∗ F))
    : ∃ i, Valid (K i ∗ F) := by
  obtain ⟨_,a,b,j,⟨i,p⟩,f⟩ := h
  exact ⟨i,_,a,b,j,p,f⟩

theorem Valid.fact {p : Prop} (h : Valid (given p P ∗ F)) : p ∧ Valid (P ∗ F) := by
  obtain ⟨e,t⟩ := h.extract
  exact ⟨e,t⟩

theorem Valid.drop (h : Valid (P ∗ F)) : Valid F := by
  obtain ⟨_,_,b,_,_,f⟩ := h
  exact ⟨b,f⟩

theorem Valid.impossible (h : Valid (never ∗ F)) : False := by
  obtain ⟨_,_,_,_,bad,_⟩ := h
  exact bad

end Rattle.Assertions

namespace Rattle.Assertions
open Rattle.Machine
variable {R : Resources} {P Q F : Assertion R} {v : View}

theorem Valid.mapAt (h : Valid (at_view P v ∗ F)) (e : Entails P Q)
    : Valid (at_view Q v ∗ F) :=
  h.map (fun _ => e v)

theorem Valid.updateAt (h : Valid (at_view P v ∗ F)) (e : Entails P (upd Q))
    : Valid (at_view Q v ∗ F) :=
  h.update (fun _ => e v)

theorem Valid.extractAt {A : Sort _} {K : A → Assertion R}
    (h : Valid (at_view (someA K) v ∗ F))
    : ∃ i, Valid (at_view (K i) v ∗ F) :=
  Valid.extract (K := fun i => at_view (K i) v) h

theorem Valid.factAt {p : Prop} (h : Valid (at_view (given p P) v ∗ F))
    : p ∧ Valid (at_view P v ∗ F) := by
  obtain ⟨e,t⟩ := h.extractAt
  exact ⟨e,t⟩

theorem Valid.specialize {A : Sort _} {K : A → Assertion R}
    (h : Valid (at_view (allA K) v ∗ F)) (i : A)
    : Valid (at_view (K i) v ∗ F) :=
  h.mapAt (fun _ _ a => a i)

theorem Valid.applyAt (h : Valid (at_view (wand P Q) v ∗ at_view P v ∗ F))
    : Valid (at_view Q v ∗ F) := by
  rw [← sep_assoc,← at_sep] at h
  exact h.mapAt apply_wand

theorem Valid.empAt (h : Valid F) (v : View) : Valid (at_view emp v ∗ F) := by
  change Valid (emp ∗ F)
  rwa [emp_sep]

end Rattle.Assertions
