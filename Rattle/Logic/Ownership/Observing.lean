-- Existence of a valuation for the stored interpretation of observed.
-- See types/src/Observing.antt and ownership/src/Observations.antt.
module

public import Rattle.Logic.Ownership.Alive
public import Rattle.Logic.Assertions.GhostLaws
public import Rattle.Logic.Assertions.Separation

@[expose] public section
namespace Rattle.Ownership
open Rattle.Assertions Rattle.Triples.State
variable {C : Type} {es : Equations}

private theorem frozen_at (e : Nat × Note) (mem : e ∈ es)
    : Entails (all_frozen C es) (someA fun q => var C .notes e.1 q e.2) := by
  induction mem with
  | head => exact discard
  | tail _ _ ih =>
      rw [all_frozen,List.foldr_cons,sep_comm]
      exact discard.then' ih

-- Equal names in the tail already have their meaning fixed. It is the
-- agreement of the frozen resources that rules out conflicting equations.
private theorem freeze_functions (ok : IsAcyclic es) {v r}
    (held : (all_frozen C es).holds v r)
    : ∃ F : Nat → Ends → Model,
        (∀ i π π', (∀ j, i < j → π j = π' j) → F i π = F i π')
        ∧ ∀ π, (∀ e ∈ es, π e.1 = F e.1 π) → Solves π es := by
  classical
  induction es generalizing r with
  | nil => exact ⟨fun _ _ => .number 0,fun _ _ _ _ => rfl,fun _ _ _ h => nomatch h⟩
  | cons e rest ih =>
      obtain ⟨tail,f,hf,agrees⟩ := ok
      obtain ⟨x,y,j,⟨q,here⟩,there⟩ := held
      obtain ⟨F,later,solve⟩ := ih tail there
      by_cases same : ∃ b, (e.1,b) ∈ rest
      · obtain ⟨b,hb⟩ := same
        obtain ⟨_,other⟩ := frozen_at (C := C) _ hb v y there
        obtain ⟨_,eq,_⟩ := (j Table.notes e.1 0 0).sub (here e.1 0 0) (other e.1 0 0)
        simp only [Ghost.fragment,ite_true] at eq
        have agree : e.2 = b := by cases eq; rfl
        refine ⟨F,later,?_⟩
        intro π fixed
        have sol := solve π fun z hz => fixed z (.tail _ hz)
        intro z hz
        rcases List.mem_cons.mp hz with hz | hz
        · subst z; rw [agree]; exact sol _ hb
        · exact sol z hz
      · refine ⟨fun i => if i = e.1 then f else F i,?_,?_⟩
        · intro i π π' eq
          by_cases h : i = e.1
          · subst i; simpa using hf π π' eq
          · simpa [h] using later i π π' eq
        intro π fixed
        have sol := solve π (by
          intro z hz
          have ne : z.1 ≠ e.1 := by
            intro eq
            exact same ⟨z.2,by rw [← eq]; exact hz⟩
          simpa [ne] using fixed z (.tail _ hz))
        intro z hz
        rcases List.mem_cons.mp hz with hz | hz
        · subst z
          exact (by simpa using fixed e (.head _) : π e.1 = f π).trans (agrees π sol)
        · exact sol z hz

-- Assign the names from largest to smallest. Each new equation depends
-- only on the part of the valuation already chosen.
private theorem fixed_above (F : Nat → Ends → Model)
    (later : ∀ i π π', (∀ j, i < j → π j = π' j) → F i π = F i π')
    (n : Nat) (lower : Nat)
    : ∃ π : Ends, ∀ i, lower ≤ i → i < lower + n → π i = F i π := by
  induction n generalizing lower with
  | zero => exact ⟨fun _ => .number 0,fun _ _ _ => by omega⟩
  | succ n ih =>
      obtain ⟨π,ok⟩ := ih (lower+1)
      let π' := fun i => if i = lower then F i π else π i
      refine ⟨π',?_⟩
      intro i ge lt
      rw [← later i π π' (fun j hj => by simp [π', show j ≠ lower by omega])]
      by_cases eq : i = lower
      · simp [π',eq]
      · simpa [π',eq] using ok i (by omega) (by omega)

theorem observed_possible (P : Ends → Prop)
    : Entails (observed C P) (given (∃ π, P π) emp) := by
  rintro v r ⟨es,⟨ok,h⟩,frozen⟩
  obtain ⟨F,later,solve⟩ := freeze_functions (C := C) ok frozen
  obtain ⟨π,fixed⟩ := fixed_above F later ((es.map Prod.fst).sum+1) 0
  refine ⟨⟨π,h π (solve π ?_)⟩,trivial⟩
  intro e mem
  apply fixed _ (Nat.zero_le _)
  suffices e.1 ≤ (es.map Prod.fst).sum by omega
  clear ok h frozen solve fixed
  induction mem with
  | head => simp
  | tail _ _ ih => simp; omega

end Rattle.Ownership
