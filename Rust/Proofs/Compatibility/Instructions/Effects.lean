-- Local: interpret instruction effects as Rattle resource transitions.
module

public import Rust.Logic.Typing.Instructions.Effects
public import Rust.Proofs.Compatibility.Control.Loops
public import Rattle.Logic.Triples.Monotone

@[expose] public section
namespace Rust.Instructions
open Rattle Rattle.Assertions Rattle.Triples Rattle.Trees Rattle.Denotation

theorem Effects.sound {R : Resources.{0}} {A : Type} {L : Logic R} {c : Claim}
    {P : Assertion R} {t : Code A} {Q : A → Assertion R} (h : Effects L c P t Q)
    : Triple L c P t Q := by
  induction h with
  | @returns A P t Q a eq h =>
      rw [← Bind.rebuild t,eq]
      exact Triple.ret h
  | impossible no =>
      constructor
      apply Rattle.Triples.skip
      rintro _ v r ⟨_,h⟩
      exact False.elim (no v r h)
  | split S parts _ ih =>
      exact Bind.consequence parts (Proofs.unpack ih) (fun _ => entails_refl _)
  | @choice A P t Q B k eq _ ih =>
      constructor
      let K := fun x => at_tree (k x) P
      apply Leads.by_way_of (K := fun s => someA (fun x => K x s))
      · apply Leads.by_step
        rintro _ v r ⟨rfl,h⟩
        rw [tree_rule,eq]
        exact fun x => ⟨x,rfl,h⟩
      · exact Leads.by_cases (Choice B) K (fun _ => entails_refl _) (fun x => (ih x).leads)
  | @operation A P t Q o k next eq allow _ ih =>
      constructor
      let K := fun x => at_tree (k x) (next x)
      apply Leads.by_way_of (K := fun s => someA (fun x => K x s))
      · apply Leads.by_step
        rintro _ v r ⟨rfl,h⟩
        rw [tree_rule,eq]
        obtain ⟨may,ok⟩ := allow v r h
        refine ⟨may,?_⟩
        exact under_operation (L := L) (c := c) o (F := next)
          (G := fun y => someA (fun x => K x (k y)))
          (fun x _ _ hx => ⟨x,rfl,hx⟩) v r ok
      · exact Leads.by_cases _ K (fun _ => entails_refl _) (fun x => (ih x).leads)

  | fact pre _ ih =>
      exact Bind.consequence pre (Bind.with_fact ih) (fun _ => entails_refl _)
  | @ghost A P P' t Q adjust _ ih =>
      constructor
      apply Leads.by_way_of _ ih.leads
      apply Leads.by_ghost
      rintro _ v r ⟨rfl,h⟩
      apply under_wand L.mint _ v r (adjust v r h)
      apply under_shift
      rintro _ _ ⟨x,y,j,m,p⟩
      exact ⟨x,y,j,m,rfl,p⟩
  | bind _ _ start next => exact Bind.bind_triple start next
  | retry partialClaim _ ih => exact Proofs.iterate_partial partialClaim ih
  | decreasing wf _ ih => exact Proofs.iterate_wf wf ih

/-- A single primitive request followed by a pure answer. The continuation is
    determined by the tree, but its proof can use values unpacked from ownership. -/
theorem Effects.request {R : Resources.{0}} {A : Type} {L : Logic R} {c : Claim}
    {P : Assertion R} {t : Code A} {Q : A → Assertion R} (o : Operation)
    (step
      : ∀ v r,
          P.holds v r
          → ∃ k,
              root t = .op o k
              ∧ (operation_rule L c o (fun x => at_return Q (k x))).holds v r)
    : Effects L c P t Q := by
  refine Effects.split (fun k : Answer o → Code A =>
    given (root t = .op o k) (operation_rule L c o (fun x => at_return Q (k x)))) ?_ ?_
  · intro v r h
    obtain ⟨k,eq,allowed⟩ := step v r h
    exact ⟨k,eq,allowed⟩
  intro k
  apply Effects.fact (entails_refl _)
  intro head
  apply Effects.operation _ head (entails_refl _)
  intro x
  apply Effects.split (fun a => given (Trees.pure a = k x) (Q a)) (entails_refl _)
  intro a
  apply Effects.fact (entails_refl _)
  intro eq
  rw [← eq]
  exact .returns rfl (entails_refl _)

end Rust.Instructions
