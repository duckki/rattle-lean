-- Reference: rattle/logic/types/src/Stored/Loans.antt
-- Reference: rattle/logic/types/src/Alive.antt
-- Issue promises in the loan world. Lift the result to the typing context separately.
module

public import Rattle.Logic.Typing.Holders.Shell
public import Rattle.Logic.Typing.Holders.Stored.World

@[expose] public section
namespace Rattle.Typing.Holders.Stored
open Rattle.Assertions Rattle.Triples.State Rattle.Ownership Rattle.Ownership.Stored
variable {C : Type} {P Q X : Pred C} {κ α : Lifetime} {interpret : C → Pred C}
  {D : Language.Declarations} {m : RunClaims} {contracts : Contracts C}

private theorem view_shorter (le : α ⊑ κ) (m : Ownership.Marks)
    : Grows (view_for α m) (view_for κ m) := by
  induction m with
  | no_marks => exact fun _ => id
  | two_marks _ _ a b =>
      intro i e
      rcases Bool.or_eq_true_iff.mp e with p|q
      · exact Bool.or_eq_true_iff.mpr (.inl (a i p))
      · exact Bool.or_eq_true_iff.mpr (.inr (b i q))
  | one_mark β V =>
      intro i e
      simp [view_for,Machine.view_if] at e ⊢
      exact ⟨fun a ha => e.1 a (le a ha),e.2⟩

theorem dead_shorter (le : α ⊑ κ) : Entails (dead C κ) (dead C α) := by
  rintro _ _ ⟨a,inside,z,f,x,y,j,p,b,d,k,h,g⟩
  exact ⟨a,le a inside,z,f,x,y,j,p,b,d,k,h,fun i e => g i (view_shorter le z i e)⟩

theorem end_atom (a : Nat) (κ : Lifetime)
    : Entails (atom_alive C a entire) (upd (dead C (a :: κ))) := by
  rintro v r ⟨m,f,h⟩
  let live := named C .atoms a fun _ k => some (if is_seen (numbers_of m) k then f k else entire k,true)
  let closed := named C .atoms a fun _ k => some (if is_seen (numbers_of m) k then f k else entire k,
    is_seen (numbers_of m) k)
  have change : Entails live (upd closed) := by
    apply Ghost.change
    intro i j k
    by_cases e : i = a <;> cases g : is_seen (numbers_of m) k <;> simp [e,g] <;>
      first | exact .stays _ | exact .becomes _ _
  refine upd_then (upd_frame (F := knows C [] m) change) (preserve ?_) v r h
  rintro _ _ ⟨x,y,j,hx,b,d,k,p,g⟩
  have le : (a::κ) ⊑ [] := fun _ e => nomatch e
  exact ⟨a,.head _,m,(fun k => if is_seen (numbers_of m) k then f k else entire k),
    x,y,j,hx,b,d,k,p,fun i e => g i (view_shorter le m i e)⟩

private theorem under {F : Pred C} (h : Entails P (upd Q))
    : Entails (F ∗ P) (upd (F ∗ Q)) := by
  rw [sep_comm F P,sep_comm F Q]
  exact upd_frame h

-- A fresh registry entry leaves a permanent receipt with its caller.
theorem register {t : Table} (B : Nat → payload C t → Pred C) (n : Nat) (x : payload C t)
    : Entails (slots C t B emp n ∗ B n x)
        (upd (slots C t B emp (n + 1) ∗ entry C t n x)) := by
  let all := fun j => Ghost.each_below (R := space C) j fun k => someA fun y =>
    entry C t k y ∗ B k y
  have assemble : Entails (wand emp (all n) ∗ B n x ∗ entry C t n x)
      (wand emp (all (n+1)) ∗ entry C t n x) := by
    have duplicate := frame (entails_refl (wand emp (all n)))
      (frame (entails_refl (B n x)) (Ghost.twice (F := schema C) (i := t) n x))
    apply duplicate.then'
    rw [← sep_assoc (B n x),← sep_assoc]
    apply frame _ (entails_refl _)
    rintro v r ⟨a,b,j,g,c,d,k,h,u⟩ w grow e f q _
    obtain ⟨ae,m,j'⟩ := (space C).assoc ((space C).comm j) q
    exact ⟨b,ae,j',⟨x,d,c,(space C).comm k,(entry C t n x).mono grow
      ((space C).right_unit _) u,(B n x).mono grow ((space C).right_unit _) h⟩,g w grow e ae m trivial⟩
  unfold slots Ghost.slots
  rw [sep_assoc]
  apply upd_then (upd_frame (Ghost.add (F := schema C) (i := t) n x))
  apply preserve
  change Entails ((entry C t n x ∗ unused C t (n+1)) ∗ wand emp (all n) ∗ B n x)
    ((unused C t (n+1) ∗ wand emp (all (n+1))) ∗ entry C t n x)
  rw [sep_assoc (unused C t (n+1))]
  exact (same (by ac_rfl)).then' (frame (entails_refl _) assemble)

private def phases (C : Type) := supply C .phases (.closed (fun _ => false))

private theorem phase (n : Nat)
    : Entails (phases C n) (slot_key C n ∗ phases C (n + 1)) := by
  apply Ghost.split
  intro i _ _
  by_cases e : i = n
  · subst i; simp [show ¬ n+1 ≤ n by omega]; exact .to_first _
  · by_cases le : n ≤ i
    · simp [e,le,show n+1 ≤ i by omega]; exact .to_second _
    · simp [e,le,show ¬ n+1 ≤ i by omega]; exact .to_second _

private theorem fresh (m : RunClaims)
    : Entails (unused_names C m)
        (unused_names C m ∗ someA fun i => slot_key C i ∗ slot_key C (i + 1)) := by
  have take : Entails (someA (phases C)) ((someA (phases C)) ∗
      someA fun i => slot_key C i ∗ slot_key C (i+1)) := by
    rintro v r ⟨i,h⟩
    have g := (phase (C := C) i).then' (frame (entails_refl _) (phase _))
    rw [← sep_assoc,sep_comm] at g
    obtain ⟨x,y,j,a,b⟩ := g v r h
    exact ⟨x,y,j,⟨_,a⟩,i,b⟩
  unfold unused_names
  apply Entails.then' (frame (entails_refl _) (frame (entails_refl _)
    (frame (entails_refl _) (frame take (entails_refl _)))))
  exact same (by unfold phases; ac_rfl)

private def book (interpret : C → Pred C) (age n : Nat) :=
  slots C .loans (loan_slot interpret age) emp n

private def books (interpret : C → Pred C) :=
  someA fun age => someA (book interpret age)

-- The age bound is existential in the loan world. Raising it keeps
-- every previous entry intact when a deeper scope creates a promise.
private theorem raise_bound {a b : Nat} (le : a ≤ b) (n : Nat)
    : Entails (book interpret a n) (book interpret b n) := by
  let items := fun age => fun k => someA fun x =>
    entry C .loans k x ∗ loan_slot interpret age k x
  have raise (j : Nat)
      : Entails (Ghost.each_below j (items a)) (Ghost.each_below j (items b)) := by
    induction j with
    | zero => exact entails_refl _
    | succ k ih =>
        apply frame _ ih
        rintro _ _ ⟨⟨κ,F,z⟩,l,r,t,u,h,p⟩
        exact ⟨(κ,F,z),l,r,t,u,Nat.le_trans h le,p⟩
  apply frame (entails_refl _)
  exact fun _ _ h v g r t j p => raise n v t (h v g r t j p)

-- types/src/Stored/Loans.antt, made_earlier. The permanent receipt
-- of every dependency must precede the fresh index at the same age.
private theorem made_earlier {age n : Nat} (b : Bundle C)
    {v a d t} (join : (space C).join a d t) (fresh : (unused C .loans n).holds v a)
    (h : (rights (fun z => age ≤ z.age) α b).holds v d)
    : (rights (Before age n) α b).holds v d := by
  induction b generalizing d t with
  | no_loans => exact h
  | one_side left F =>
      obtain ⟨κ,z,⟨le,old⟩,x,y,k,hx,hy⟩ := h
      obtain ⟨s,l,_⟩ := (space C).assoc ((space C).comm k) ((space C).comm join)
      have lt : z.index < n := (Ghost.used (F := schema C) (i := .loans)
        (n := z.index) (x := (κ,F,z)) v s ⟨a,x,(space C).comm l,fresh,hx⟩).choose
      exact ⟨κ,z,⟨le,.inr ⟨old,lt⟩⟩,x,y,k,hx,hy⟩
  | two_bundles b c ih ig =>
      obtain ⟨x,y,k,p,q⟩ := h
      obtain ⟨_,l,_⟩ := (space C).assoc ((space C).comm k) ((space C).comm join)
      obtain ⟨_,r,_⟩ := (space C).assoc k ((space C).comm join)
      exact ⟨x,y,k,ih ((space C).comm l) p,ig ((space C).comm r) q⟩

def issued (age : Nat) (α : Lifetime) (F : Formula C) (phase : Machine.View → Phase) :=
  someA
    fun z : Site =>
      given (z.age = age)
        ((listed_as α F z ∗ in_phase C z (phase z.start)) ∗ seen z.start)

-- The table bound and unused tail are available to the proof that
-- dependencies precede this entry. Neither leaves the registry.
private def Fill (interpret : C → Pred C) (age : Nat) (α : Lifetime) (F : Formula C)
    (phase : Machine.View → Phase) (Q : Pred C) :=
  ∀ (z : Site),
    z.age = age
    → ∀ {a d t},
        (space C).join a d t
        → (unused C .loans z.index).holds z.start a
        → Q.holds z.start d
        → (contents interpret α F z (phase z.start)).holds z.start d

private theorem issue (age : Nat) (α : Lifetime) (F : Formula C)
    (φ : Machine.View → Phase) (view : ∀ v, view_of (φ v) = v)
    (fill : Fill interpret age α F φ Q)
    : Entails
        (books interpret ∗ (someA fun i => slot_key C i ∗ slot_key C (i + 1)) ∗ Q)
        (upd (books interpret ∗ issued age α F φ ∗ lender_for age α F)) := by
  rintro v r ⟨a,b,j,⟨old,n,h⟩,c,d,k,⟨i,u⟩,p⟩
  let z : Site := ⟨n,i,i+1,age,v⟩
  let x : payload C .loans := (α,F,z)
  let phase := φ v
  obtain ⟨_,da,_⟩ := (space C).assoc k ((space C).comm j)
  have deposited := fill z rfl ((space C).comm da) (discard v a h) p
  let pending := var C .phases i .whole phase
  have write : Entails (slot_key C i) (upd pending) := by
    apply Ghost.change
    intro j _ _
    by_cases e : j = i <;> simp [e] <;> first | exact .becomes _ _ | exact .stays _
  have deposit' : Entails (pending ∗ at_view (contents interpret α F z phase) v)
      (loan_slot interpret (max old age) n x ∗ in_phase C z phase) := by
    have split : Entails pending
        (in_phase C z phase ∗ in_phase C z phase) := by
      apply Ghost.split
      intro j _ _
      by_cases e : j = i <;> simp [e,z]
      · exact .in_halves _ _
      · exact .to_first _
    rw [sep_comm (loan_slot _ _ _ _)]
    apply (frame split (entails_refl _)).then'
    rw [sep_assoc]
    apply frame (entails_refl _) _
    rintro w _ ⟨a,b,j,key,hb⟩
    have eq : view_of phase = v := view v
    refine ⟨Nat.le_max_right _ _,true,phase,a,b,j,key,b,_,(space C).right_unit _,?_,?_⟩
    · rw [eq]; exact hb
    · rw [eq]
      exact ⟨(fun _ => false),(fun _ e => Bool.or_eq_true_iff.mpr (.inl e)),
        fun _ _ _ _ _ _ _ => ⟨(fun _ e => nomatch e),trivial⟩⟩
  let rest := in_phase C z phase ∗ slot_key C (i+1)
  have put := upd_frame (F := rest) (register (C := C) (t := .loans) (loan_slot interpret (max old age)) n x)
  rw [sep_assoc,sep_assoc] at put
  have send : Entails ((slot_key C i ∗ slot_key C (i+1)) ∗ at_view (contents interpret α F z phase) v)
      (upd (loan_slot interpret (max old age) n x ∗ rest)) := by
    rw [sep_assoc,sep_comm (slot_key C (i+1)),← sep_assoc]
    unfold rest
    rw [← sep_assoc (loan_slot _ _ _ _)]
    exact upd_frame (upd_then (upd_frame write) (preserve deposit'))
  have use := upd_then (under send) put
  intro fr ok
  obtain ⟨_,⟨t,s,e,ht,f,g,y,hf,hg⟩,ok⟩ :=
    use v r ⟨a,b,j,raise_bound (Nat.le_max_left old age) n v a h,c,d,k,u,deposited⟩ fr ok
  let A := listed_as α F z
  have copy : Entails A (A ∗ A) := Ghost.twice (F := schema C) (i := .loans) n x
  have pack : Entails (A ∗ rest) ((A ∗ in_phase C z phase) ∗ A ∗ slot_key C z.right) :=
    (frame copy (entails_refl _)).then' (same (by unfold rest z; ac_rfl))
  obtain ⟨l,r',join,left,right⟩ := pack v s ⟨f,g,y,hf,hg⟩
  exact ⟨
    _,
    ⟨
      t,
      s,
      e,
      ⟨max old age,n + 1,ht⟩,
      l,
      r',
      join,
      ⟨z,rfl,l,_,(space C).right_unit _,left,fun _ => id⟩,
      z,
      Nat.le_refl _,
      by
        obtain ⟨l',u',k',h',t'⟩ := right
        exact ⟨l',u',k',h',u',_,(space C).right_unit _,t',fun _ => id⟩
    ⟩,
    ok
  ⟩

local notation "S" => setting interpret D m contracts

private theorem new_loan (age : Nat) (α : Lifetime) (F : Formula C)
    (φ : Machine.View → Phase) (view : ∀ v, view_of (φ v) = v)
    (fill : Fill interpret age α F φ Q)
    : Update (loan_world interpret m) Q (issued age α F φ ∗ lender_for age α F) := by
  change Entails ((unused_names C m ∗ books interpret) ∗ _) (upd ((_ ∗ books interpret) ∗ _))
  rw [sep_assoc,sep_assoc]
  apply Entails.then' (frame (fresh _) (entails_refl _))
  apply Entails.then' _ (under (issue age α F φ view fill))
  exact same (by ac_rfl)

theorem make_loan (age : Nat) (α : Lifetime) (F : Formula C)
    : Update (loan_world interpret m) (mean interpret F)
        (loan α F ∗ lender_for age α F) := by
  refine (new_loan age α F .closed (fun _ => rfl) ?_).map (frame ?_ (entails_refl _))
  · exact fun _ _ _ _ _ _ _ h => h
  · exact fun _ _ ⟨z,_,h⟩ => ⟨z,.closed z.start,h⟩

theorem issue_open (age : Nat) (α : Lifetime) (F : Formula C) (τ : Token)
    : Update (loan_world interpret m)
        (given (τ.lifetime ⊑ α) (token_alive C τ.lifetime τ.portions))
        (issued age α F (.open_by τ) ∗ lender_for age α F) :=
  new_loan age α F (.open_by τ) (fun _ => rfl) (fun _ _ _ _ _ _ _ h => h)

theorem make_promise (age : Nat) (α : Lifetime) (F : Formula C)
    : Update (loan_world interpret m) (eventually interpret age α (mean interpret F))
        (lender_for age α F) := by
  refine (new_loan age α F (.lent_on α) (fun _ => rfl) ?_).map
    ((same (sep_comm _ _)).then' discard)
  rintro z eq a d t j fresh ⟨bundle,x,y,l,hx,hy⟩
  obtain ⟨_,xa,_⟩ := (space C).assoc ((space C).comm l) ((space C).comm j)
  subst age
  exact ⟨fun _ => id,bundle,x,y,l,
    made_earlier (α := α) (age := z.age) bundle ((space C).comm xa) fresh hx,hy⟩

theorem already {age} : Entails P (eventually interpret age κ P) := by
  intro v r h
  refine ⟨.no_loans,_,r,(space C).comm ((space C).right_unit _),trivial,?_⟩
  intro _ g _ t j _ _ compatible
  exact ⟨t,P.mono g j h,compatible⟩

theorem promise_for {E σ} (age : Nat) (α : Lifetime) (F : Formula C)
    : Steps S E σ (eventually interpret age α (mean interpret F)) (lender_for age α F) :=
  loan_step (make_promise age α F)

theorem promise {E σ} (age : Nat) (α : Lifetime) (F : Formula C)
    : Steps S E σ (eventually interpret age α (mean interpret F))
        (lender interpret age α (mean interpret F)) :=
  finish (promise_for age α F) fun _ _ h => ⟨F,rfl,h⟩

theorem pledge_at {E σ} (age : Nat) (α : Lifetime) (F : Formula C)
    : Steps S E σ (mean interpret F) (lender interpret age α (mean interpret F)) :=
  then_step (pure_step already) (promise age α F)

theorem pledge {E σ} (α : Lifetime) (F : Formula C)
    : Steps S E σ (mean interpret F) (lender interpret 0 α (mean interpret F)) :=
  pledge_at 0 α F

end Rattle.Typing.Holders.Stored
