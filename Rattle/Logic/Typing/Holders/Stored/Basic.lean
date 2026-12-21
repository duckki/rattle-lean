-- Reference: rattle/logic/types/src/Observing.antt
-- Reference: rattle/logic/types/src/Alive.antt
-- Reference: rattle/logic/types/src/Stored/World.antt
-- Reference: rattle/logic/types/src/Stored/Loans.antt
-- Reference: rattle/logic/types/src/Stored/Returns.antt
-- The observation, sharing and pending-loan rules in the stored model.
module

public import Rattle.Logic.Typing.Holders.Pledges

@[expose] public section
namespace Rattle.Typing.Holders.Stored
open Rattle.Assertions Rattle.Triples.State Rattle.Ownership Rattle.Ownership.Stored
variable {C : Type} {P Q X : Pred C} {κ : Lifetime} {interpret : C → Pred C}

private theorem swap (P Q X Y : Pred C) : (P ∗ Q) ∗ (X ∗ Y) = (P ∗ X) ∗ (Q ∗ Y) := by
  ac_rfl

private theorem copy_pair (p : Entails P (P ∗ P)) (q : Entails Q (Q ∗ Q))
    : Entails (P ∗ Q) ((P ∗ Q) ∗ P ∗ Q) :=
  (frame p q).then' (same (swap _ _ _ _))

private theorem copy_emp : Entails (emp (R := space C)) (emp ∗ emp) := by
  rw [sep_emp]; exact entails_refl _

private theorem copy_frozen (es : Equations)
    : Entails (all_frozen C es) (all_frozen C es ∗ all_frozen C es) := by
  induction es with
  | nil => exact copy_emp
  | cons e es ih =>
      apply copy_pair _ ih
      rintro v r ⟨q,h⟩
      have halves : Entails (var C .notes e.1 q e.2)
          (var C .notes e.1 (.half q) e.2 ∗ var C .notes e.1 (.half q) e.2) := by
        apply Ghost.split
        intro i j k
        split
        · exact .in_halves _ _
        · exact .to_first _
      obtain ⟨x,y,j,a,b⟩ := halves v r h
      exact ⟨x,y,j,⟨_,a⟩,⟨_,b⟩⟩

private theorem append {a b : Equations} (x : IsAcyclic a) (y : IsAcyclic b)
    : IsAcyclic (a ++ b) := by
  induction a with
  | nil => exact y
  | cons e es ih =>
      obtain ⟨tail,f,h,eq⟩ := x
      exact ⟨ih tail,f,h,fun π s => eq π (fun i hi => s i (List.mem_append_left _ hi))⟩

theorem copy (p) : Entails (observed C p) (observed C p ∗ observed C p) := by
  rintro v r ⟨es,h,f⟩
  obtain ⟨x,y,j,a,b⟩ := copy_frozen es v r f
  exact ⟨x,y,j,⟨_,h,a⟩,⟨_,h,b⟩⟩

theorem both {p q r} (h : ∀ π, p π → q π → r π)
    : Entails (observed C p ∗ observed C q) (observed C r) := by
  rintro _ _ ⟨x,y,j,⟨a,⟨ha,sa⟩,u⟩,b,⟨hb,sb⟩,v⟩
  refine ⟨a++b,⟨append ha hb,fun π w => h π
    (sa π fun e he => w e (List.mem_append_left _ he))
    (sb π fun e he => w e (List.mem_append_right _ he))⟩,?_⟩
  have eq : all_frozen C (a ++ b) = all_frozen C a ∗ all_frozen C b := by
    clear ha sa u
    induction a with
    | nil => exact (emp_sep _).symm
    | cons e es ih => exact (congrArg (sep _) ih).trans (sep_assoc _ _ _).symm
  rw [eq]
  exact ⟨x,y,j,u,v⟩

theorem copy_marks (m : Ownership.Marks)
    : Entails (marks_made C m) (marks_made C m ∗ marks_made C m) := by
  induction m with
  | no_marks => exact copy_emp
  | two_marks _ _ ih jh => exact copy_pair ih jh
  | one_mark α V =>
      suffices ∀ (β : Lifetime) (W : Machine.View),
          Entails (each_behind C β W) (each_behind C β W ∗ each_behind C β W) from this _ _
      intro β W
      induction β with
      | nil => exact copy_emp
      | cons a as ih =>
          apply copy_pair _ ih
          rintro v r ⟨f,h⟩
          let piece (g : Portion) : Pred C := named C .atoms a fun _ k =>
            if is_seen W k then some (g k,true) else none
          have halves
              : Entails (piece f) (piece (half_portion f) ∗ piece (half_portion f)) := by
            apply Ghost.split
            intro i j k
            by_cases e : i = a <;> cases g : is_seen W k <;> simp [e,g] <;>
              first | exact .in_halves _ _ | exact .to_first _
          obtain ⟨x,y,j,u,v⟩ := halves v r h
          exact ⟨x,y,j,⟨_,u⟩,⟨_,v⟩⟩

theorem copy_dead : Entails (dead C κ) (dead C κ ∗ dead C κ) := by
  rintro v r ⟨a,ha,m,f,p⟩
  let piece (g : Portion) : Pred C := named C .atoms a fun _ k =>
    some (g k,is_seen (numbers_of m) k)
  have halves : Entails (piece f) (piece (half_portion f) ∗ piece (half_portion f)) := by
    apply Ghost.split
    intro i j k
    by_cases e : i = a <;> simp [e]
    · exact .in_halves _ _
    · exact .to_first _
  have knows' : Entails (knows C κ m) (knows C κ m ∗ knows C κ m) :=
    copy_pair (copy_marks m) (fun _ r h => ⟨r,_,(space C).right_unit _,h,h⟩)
  have h := (frame halves knows').then' (same (swap _ _ _ _))
  obtain ⟨x,y,j,u,w⟩ := h v r p
  exact ⟨x,y,j,⟨a,ha,m,_,u⟩,⟨a,ha,m,_,w⟩⟩

private theorem update_pair {P' Q' : Pred C} (p : Entails P (upd P'))
    (q : Entails Q (upd Q'))
    : Entails (P ∗ Q) (upd (P' ∗ Q')) := by
  apply upd_then (upd_frame p)
  rw [sep_comm P' Q,sep_comm P' Q']
  exact upd_frame q

theorem later {age} (h : Entails (P ∗ Q) X)
    : Entails (eventually interpret age κ P ∗ eventually interpret age κ Q)
        (eventually interpret age κ X) := by
  rintro v r ⟨x,y,j,⟨a,ha⟩,b,hb⟩
  refine ⟨.two_bundles a b,?_⟩
  let A := returned interpret a
  let B := returned interpret b
  let K := fun (p q : Pred C) => wand (dead C κ ∗ p) (upd q)
  have follow : Entails (K A P ∗ K B Q) (wand (dead C κ ∗ A ∗ B) (upd X)) := by
    intro v r hp w g s t j hs
    have first : ((K A P ∗ K B Q) ∗ dead C κ ∗ A ∗ B).holds w t :=
      ⟨r,s,j,(K A P ∗ K B Q).mono g ((space C).right_unit _) hp,hs⟩
    have e : Entails (dead C κ ∗ A ∗ B) ((dead C κ ∗ A) ∗ dead C κ ∗ B) :=
      (frame copy_dead (entails_refl _)).then' (same (swap _ _ _ _))
    have f := (frame (entails_refl (K A P ∗ K B Q)) e).then' (same (swap _ _ _ _))
    exact upd_then (f.then' (update_pair apply_wand apply_wand)) (preserve h) w t first
  let D := rights (C := C) (fun z => age ≤ z.age) κ
  exact (same (swap (D a) (K A P) (D b) (K B Q))).then'
    (frame (entails_refl _) follow) v r ⟨x,y,j,ha,hb⟩

theorem both_sides (F : Formula C)
    : mean interpret (side true F) ∗ mean interpret (side false F)
      = mean interpret F := by
  cases F <;> first | rfl | exact sep_emp _

private theorem two_rights {age α} (F : Formula C) (within : α ⊑ κ)
    : Entails (lender_for age α F)
        (rights (fun z => age ≤ z.age) κ (.one_side true F)
          ∗ rights (fun z => age ≤ z.age) κ (.one_side false F)) := by
  rintro v r ⟨z,ok,x,y,j,hx,xy⟩
  let list := listed_as α F z
  have copy_list : Entails list (list ∗ list) := by
    apply Ghost.split_at
    intro i _ _
    by_cases e : i = z.index <;> simp [e]
    · exact .entries _
    · exact .left _
  have keys : Entails (slot_key C z.right) (side_key C z true ∗ side_key C z false) := by
    apply Ghost.split
    intro i _ k
    by_cases e : i = z.right <;> cases k <;> simp [e] <;>
      first | exact .to_first _ | exact .to_second _
  have views : Entails (seen (R := space C) z.start) (seen z.start ∗ seen z.start) :=
    fun _ r h => ⟨r,_,(space C).right_unit _,h,h⟩
  have split := (frame keys views).then' (same (swap _ _ _ _))
  have both := (frame copy_list split).then' (same (swap _ _ _ _))
  obtain ⟨a,b,k,u,w⟩ := both v r ⟨x,y,j,hx,xy⟩
  exact ⟨a,b,k,⟨α,z,⟨within,ok⟩,u⟩,⟨α,z,⟨within,ok⟩,w⟩⟩

theorem sides_wait {age} (F : Formula C)
    : Entails (lender_for age κ F)
        (eventually interpret age κ (mean interpret (side true F))
          ∗ eventually interpret age κ (mean interpret (side false F))) := by
  have one (b : Bool) : Entails (rights (fun z => age ≤ z.age) κ (.one_side b F))
      (eventually interpret age κ (mean interpret (side b F))) := by
    intro v r h
    refine ⟨.one_side b F,r,_,(space C).right_unit _,h,?_⟩
    intro w _ s t j p
    exact preserve ((same (sep_comm _ _)).then' discard) w t
      ((dead C κ ∗ mean interpret (side b F)).mono (fun _ => id) ((space C).comm j) p)
  exact (two_rights F (fun _ => id)).then' (frame (one true) (one false))

theorem split_promise {m : RunClaims} {age} (F G : Formula C)
    : Update (loan_world interpret m)
        (eventually interpret age κ (mean interpret F ∗ mean interpret G))
        (eventually interpret age κ (mean interpret F)
          ∗ eventually interpret age κ (mean interpret G)) :=
  (make_promise age κ (.both F G)).map (sides_wait (.both F G))

theorem waits {age α} (within : α ⊑ κ)
    : Entails (lender interpret age α P) (eventually interpret age κ P) := by
  rintro v r ⟨F,rfl,h⟩
  refine ⟨.two_bundles (.one_side true F) (.one_side false F),r,_,(space C).right_unit _,
    two_rights F within _ _ h,?_⟩
  intro _ _ _ t j' h
  change ((dead C κ ∗ mean interpret (side true F) ∗ mean interpret (side false F)).holds _ _) at h
  rw [both_sides,sep_comm] at h
  exact preserve discard _ t
    (((mean interpret F) ∗ dead C κ).mono (fun _ => id) ((space C).comm j') h)

private theorem half (n : Nat) (q : Portion)
    : halved_times n (half_portion q) = half_portion (halved_times n q) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => exact ih _

theorem merge_portion (a : Nat) (portion : Portion)
    : Entails
        (atom_alive C a (half_portion portion) ∗ atom_alive C a (half_portion portion))
        (atom_alive C a (portion)) := by
  rintro v r ⟨x,y,j,⟨m,f,hx⟩,l,g,hy⟩
  let part := fun (m : Ownership.Marks) (f : Portion) => named C .atoms a fun _ k =>
    some (if is_seen (numbers_of m) k then f k else half_portion portion k,true)
  have both := same (swap (part m f) (knows C [] m) (part l g) (knows C [] l))
    v r ⟨x,y,j,hx,hy⟩
  obtain ⟨u,w,k,⟨b,d,t,p,q⟩,h⟩ := both
  let take := fun i => if is_seen (numbers_of m) i then f i else g i
  refine ⟨.two_marks m l,take,u,w,k,?_,?_⟩
  · intro i j k
    by_cases e : i = a
    · subst i
      have eq : is_seen (numbers_of (.two_marks m l)) k =
          (is_seen (numbers_of m) k || is_seen (numbers_of l) k) := by cases k <;> rfl
      have left := p a j k
      have right := q a j k
      simp only [eq,take] at left right ⊢
      cases em : is_seen (numbers_of m) k
      <;> cases el : is_seen (numbers_of l) k
      <;> simp only [em,el,Bool.false_or,Bool.true_or,ite_true,Bool.false_eq_true,
            ite_false]
            at left right ⊢
      · obtain ⟨_,sub,ok⟩ := (t Table.atoms a j k).sub left right
        have halves : Ghost.Splits (some (portion k,true))
            (some (half_portion portion k,true)) (some (half_portion portion k,true)) := by
          exact .in_halves _ _
        rw [sub.unique halves.join] at ok
        exact ok
      · exact right.extend (t Table.atoms a j k).comm
      · exact left.extend (t Table.atoms a j k)
      · exact left.extend (t Table.atoms a j k)
    · simp [e,Ghost.fragment]
      exact ⟨_,.right _⟩
  · unfold knows at h
    rw [swap] at h
    refine frame (entails_refl _) ?_ v w h
    rintro _ _ ⟨_,_,_,hm,hl⟩ i seen
    rcases Bool.or_eq_true_iff.mp seen with e | e
    · exact hm i e
    · exact hl i e

theorem merge (a n : Nat)
    : Entails
        (atom_alive C a (portion_left (n + 1)) ∗ atom_alive C a (portion_left (n + 1)))
        (atom_alive C a (portion_left n)) := by
  unfold portion_left
  rw [halved_times,half]
  exact merge_portion a _

variable {D : Language.Declarations} {m : RunClaims} {contracts : Contracts C}
local notation "S" => setting interpret D m contracts

private theorem one_dead {a : Nat} {xs : List Nat} (h : a ∈ xs)
    : Entails (all_dead S xs) (all_dead S xs ∗ dead C [a]) := by
  induction h with
  | head =>
      rw [all_dead,sep_assoc,sep_comm _ (dead C _),← sep_assoc]
      exact frame copy_dead (entails_refl _)
  | tail _ _ ih =>
      rw [all_dead,sep_assoc]
      exact frame (entails_refl _) ih

-- Recovery from a dead lifetime is the registry operation used by
-- both reclamation of an expired reader and expiry of the last share.
def Recovery (interpret : C → Pred C) (m : RunClaims) :=
  ∀ {age α F},
    Entails (loan_world interpret m ∗ dead C α ∗ lender_for age α F)
      (upd (loan_world interpret m ∗ mean interpret F))

theorem take_back (reg : Recovery interpret m) {E σ age α}
    : Steps S E σ (dead C α ∗ lender interpret age α P) P := by
  let fraction := someA (slots C .fractions fraction_slot emp)
  let inv := someA (slots C .invariants (invariant_slot interpret) emp)
  let rest := tools S E σ
  let W := ((loan_world interpret m ∗ fraction) ∗ inv) ∗ rest
  have use : Entails (loan_world interpret m ∗ dead C α ∗ lender interpret age α P)
      (upd (loan_world interpret m ∗ P)) := by
    rintro v r ⟨a,b,j,h,x,y,k,d,F,rfl,f⟩
    exact reg (age := age) (α := α) (F := F) v r ⟨a,b,j,h,x,y,k,d,f⟩
  change Entails (W ∗ _) (upd (W ∗ _))
  have h := upd_frame (F := fraction ∗ inv ∗ rest) use
  apply Entails.then' _ (upd_then h (preserve (same (by unfold W; ac_rfl))))
  exact same (by unfold W; ac_rfl)

theorem reclaim (reg : Recovery interpret m) {E : Atoms} {σ a age α}
    (ended : a ∈ E.ended) (le : α ⊑ [a])
    : Steps S E σ (lender interpret age α P) P := by
  have extra : Entails (tools S E σ) (tools S E σ ∗ dead C α) := by
    rw [tools,sep_assoc]
    exact frame (entails_refl _) ((one_dead ended).then'
      (frame (entails_refl _) (dead_shorter le)))
  have h := take_back (D := D) (contracts := contracts) (E := E) (σ := σ)
    (age := age) (α := α) (P := P) reg
  unfold Steps at h ⊢
  dsimp only at h ⊢
  apply Entails.then' _ h
  rw [sep_assoc,sep_assoc,← sep_assoc (tools ..) (dead ..)]
  exact frame (entails_refl _) (frame extra (entails_refl _))

theorem expire (reg : Recovery interpret m) {E σ a age κ}
    : Steps S E σ (atom_alive C a entire ∗ lender interpret age (a :: κ) P) P := by
  apply then_step _ (take_back reg (age := age) (α := a::κ))
  unfold Steps
  dsimp only
  rw [sep_comm _ (atom_alive .. ∗ _),sep_comm _ (dead .. ∗ _)]
  exact upd_frame (upd_frame (end_atom a κ))

theorem loan_rules_of_recovery (reg : Recovery interpret m) : LoanRules S where
  always h _ _ _ := ⟨[],⟨trivial,fun _ _ => h _⟩,trivial⟩
  copy := copy
  both := both
  already := already
  later := later
  waits := waits
  reclaim := reclaim reg
  merge := merge
  expire := expire reg
  promise := fun { _ _ a n α } => pledge α (.alive a (portion_left n))

end Rattle.Typing.Holders.Stored
