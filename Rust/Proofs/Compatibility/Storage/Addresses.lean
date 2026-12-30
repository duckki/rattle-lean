-- Local: Account for every nonzero address of a Rattle function or table.
module

public import Rust.Logic.Typing.Storage.Linear
public import Rust.Proofs.Compatibility.Storage.Scope
public import Rust.Proofs.Compatibility.Instructions.Effects
public import Rust.Proofs.Compatibility.Transfers.Safety

@[expose] public section
namespace Rust.Storage.Linear
open Rattle Rattle.Assertions Rattle.Language Rattle.Sep.Statements Rattle.Denotation
open Rattle.Triples Rattle.Triples.State Rattle.Trees Rust.Proofs Rust.Transfers Rust.Instructions

variable {D : Declarations} {F : Frame D} {C : Type} {L : Logic (space C)}
  {claim : Claim} {l : Locals} {P : Pred C} {post : Flow → Pred C} {x : Local} {rv : Rvalue}

theorem Symbol.eval (s : Symbol F rv) :
    ∃ provenance, late_method (.assign x rv) = none ∧
      run_rvalue (context_for F).declarations.target rv (evaluate (context_for F) l rv) =
        run_action (any_pointer (context_for F) l provenance) ∧
      ∀ id, rv = .function_pointer (.function id []) →
        ∀ n, as_callee (pointer_to provenance n) = some ⟨id,[]⟩ := by
  cases s with
  | @table i id args h =>
    refine ⟨fun origin => .to_table origin (.witness_of id args),rfl,?_,by intros; contradiction⟩
    simp [run_rvalue,evaluate,context_for,h]
  | function id =>
    refine ⟨fun origin => .to_function origin ⟨id,[]⟩,rfl,rfl,?_⟩
    rintro j eq n
    cases eq
    simp [pointer_to,as_callee,eqb,only_if]

private theorem choice (provenance : Nat → Provenance) :
    Triple L claim P (run_action (any_pointer (context_for F) l provenance))
      (fun v => given (HasType D (.scalar .non_null) v ∧ ∃ n, v = pointer_to provenance n) P) := by
  apply Effects.sound
  let next := fun a : Choice (nonzero_addresses D.target) =>
    Trees.pure (E := Op ⊕ₛ Call) (pointer_to provenance a.1)
  refine .choice (k := next) ?_ ?_
  · simp only [run_action,any_pointer,map_children,Bind.root_node]; rfl
  intro a
  refine .returns (a := pointer_to provenance a.1) rfl ?_
  have lt : a.1 < address_space D.target - 2 + 1 := a.2
  have room : 2 ≤ address_space D.target := by
    unfold address_space word_bytes
    split <;> decide
  have typed : HasType D (.scalar .non_null) (pointer_to provenance a.1) :=
    address_type (Nat.succ_pos _) (show a.1 + 1 < address_space D.target by omega)
  exact fun _ _ h => ⟨⟨typed,_,rfl⟩,h⟩

theorem Symbol.run {code : Body} (s : Symbol F rv)
    (dest : local_type F x = some (.scalar .non_null))
    (done : ∀ v, HasType D (.scalar .non_null) v →
      (∀ id, rv = .function_pointer (.function id []) → as_callee v = some ⟨id,[]⟩) →
      Triple L claim P (run_body (context_for F) F.locals code (Denotation.update l x v)) post) :
    Triple L claim P (run_body (context_for F) F.locals (.assign x rv ⨾ code) l) post := by
  obtain ⟨provenance,early,eq,resolve⟩ := s.eval (x := x) (l := l)
  rw [run_body]
  simp only [early,is_some,reserving,run_statement,eq]
  apply bind_when (Q := fun _ => P)
    (valid := fun result => ∃ v, HasType D (.scalar .non_null) v ∧
      (∃ n, v = pointer_to provenance n) ∧ result = Flow.normally (Denotation.update l x v))
  · apply bind_when (choice (F := F) (l := l) provenance)
    rintro v ⟨hv,w⟩
    simp only [finish_with,write_ok dest hv,Language.bind,or_fault]
    exact Triple.ret (fun _ _ h => ⟨⟨v,hv,w,rfl⟩,h⟩)
  rintro _ ⟨v,hv,⟨n,rfl⟩,rfl⟩
  exact done _ hv (fun id h => resolve id h n)

end Rust.Storage.Linear
