-- Reference: rattle/logic/typing/src/Skeleton.antt
-- Reference: rattle/logic/typing/src/Holder.antt
module

public import Rattle.Logic.Ownership.Setting
public import Rattle.Logic.Checker.Invariant

@[expose] public section
namespace Rattle.Checker
open Rattle.Assertions Rattle.Ownership Rattle.Typing Rattle.Triples.State

-- A direct use of Skeleton.undivided. This form keeps a whole value
-- throughout. It requires that sharing leaves the full assertion intact.
def whole_form {R : Resources} (c : Cell R) : Form c where
  State := Model
  value m _ := m
  apart _ _ _ := c.full

structure Whole {R : Resources} (c : Cell R) : Prop where
  discard : ∀ m, Entails (c.full m) c.empty
  share : ∀ m α, Entails (c.full m) (sep (c.full m) (c.lent α m))

private theorem unchanged {R : Resources} {S : Setting R} {E σ} {P Q : Assertion R}
    (h : Entails P Q)
    : Steps S E σ P Q := by
  rintro v r ⟨a,b,j,ha,hb⟩ _ frame
  exact ⟨r,⟨a,b,j,ha,h v b hb⟩,frame⟩

variable {C : Type} {interpret : C → Pred C} {D : Language.Declarations}
  {m : RunClaims} {contracts : Contracts C}
local notation "S" => Stored.setting interpret D m contracts

theorem whole_holder {c : Cell (space C)} (h : Whole c) (ϝ : Lifetime)
    : Holder S ϝ (whole_form c) := by
  have value (p : Model → Pred C) (x : Model) : Entails (p x) (valued S p (fun _ => x)) :=
    fun _ r hp => ⟨x,r,(space C).unit,(space C).right_unit _,hp,[],
      ⟨trivial,fun _ _ => rfl⟩,trivial⟩
  have apart (E scope L x) :
      Entails (c.full x) (holding_apart S (whole_form c) E scope L (fun _ => x)) :=
    value c.full x
  constructor
  · exact h.discard
  · exact fun _ _ _ _ _ _ _ _ _ => id
  · exact fun _ _ _ _ _ _ _ _ => unchanged (apart _ _ _ _)
  · exact fun _ _ _ _ _ _ _ => unchanged (value c.full _)
  · exact fun _ _ _ _ _ _ => unchanged (h.discard _)
  · exact fun _ _ _ _ _ _ _ => unchanged (apart _ _ _ _)
  · intro E scope L x _ v r hp
    refine ⟨Stored.Bundle.no_loans,(space C).unit,r,(space C).comm ((space C).right_unit _),
      trivial,?_⟩
    intro w grows a b j _ _ frame
    exact ⟨b,value _ x w b ((c.full x).mono grows j hp),frame⟩
  · intro E σ scope L x α _
    apply unchanged
    intro v r hp
    obtain ⟨a,b,j,ha,hb⟩ := h.share x α v r hp
    exact ⟨a,b,j,apart _ _ _ _ v _ ha,value (c.lent α) _ v _ hb⟩
  · intro E σ scope L x _ _
    apply unchanged
    intro v r hp
    exact ⟨r,(space C).unit,(space C).right_unit _,apart _ _ _ _ v _ hp,
      value (fun _ => emp) x v _ trivial⟩

-- Construct the whole-place witnesses from local entailments. No client
-- proof of a typing judgment or of the nine holder laws is needed.
def whole_laws (Z : Scene D S)
    (mir : ∀ t, (Z.tables.info t).has_mir = true)
    (memory : ∀ t κ p, Whole (in_memory (Z.types t) κ p))
    (pinned : ∀ t κ p, Whole (pinned_cell (Z.types t) κ p))
    : HolderLaws Z where
  planted ϝ _ t κ p := ⟨_,whole_holder (memory t κ p) ϝ⟩
  pinned_bare ϝ t κ p := ⟨_,whole_holder (pinned t κ p) ϝ⟩
  local_tree ϝ t κ v :=
    let c := value_cell (Z.types t) κ v (fun _ _ => emp)
    have hw : Whole c :=
      ⟨
        fun _ _ _ _ => trivial,
        fun _ _ _ r hp =>
          ⟨r,(space C).unit,(space C).right_unit _,hp,trivial⟩
      ⟩
    ⟨_,_,whole_holder hw ϝ⟩
  ghost_holder _ t _ h := by rw [mir] at h; contradiction

end Rattle.Checker
