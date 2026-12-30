-- Local: Run the common continuation of two Rattle branches only on normal exit.
module

public import Rattle.Logic.Semantics.Denotation.Coroutine
public import Rust.Proofs.Compatibility.Control.Loops

@[expose] public section
namespace Rust.Proofs

open Rattle Rattle.Assertions Rattle.Language Rattle.Denotation Rattle.Triples Rattle.Trees

/-- A checker can distribute a common suffix into the selected arm. Calls,
    choices and nonlocal exits must still agree at every step of the tree. -/
theorem run_append {R : Resources.{0}} {L : Logic R} {c : Claim}
    {P : Assertion R} {Q : Flow → Assertion R} {ctx : Context} {types : List Ty}
    {b rest : Body} {l : Locals}
    (d : Triple L c P (run_body ctx types (Denotation.append b rest) l) Q) :
    Triple L c P (run_body ctx types b l >>= and_then (run_body ctx types rest)) Q := by
  let run := run_body ctx types
  let next := fun b => and_then (run b)
  let left := fun b (t : Code Flow) => t >>= next (Denotation.append b rest)
  let right := fun b (t : Code Flow) => (t >>= next b) >>= next rest
  let rel := fun x y => x = y ∨ ∃ b t, left b t = x ∧ right b t = y
  let agrees := fun x y => Related rel (root x) (root y) ∧
    ∀ a, root x = .ret a → root y = .ret a
  have same (x : Code Flow) : agrees x x := by
    refine ⟨?_,fun _ h => h⟩
    cases root x
    · exact .ret
    · exact .fault
    · exact .choice fun _ => .inl rfl
    · exact .op fun _ => .inl rfl
  let rec step (b : Body) (t : Code Flow) : agrees (left b t) (right b t) := by
    cases e : root t with
    | ret a =>
      have eq : t = Trees.pure a := (Bind.rebuild _).symm.trans (congrArg node e)
      simp only [left,right,eq,Bind.pure_bind,next,and_then]
      cases a with
      | normally loc =>
        cases b with
        | skip =>
          simp only [Denotation.append,and_then,run,run_body,Bind.pure_bind]
          exact same _
        | seq s more =>
          simp only [Denotation.append,run,run_body]
          exact step more _
      | _ =>
        simp only [and_then,Bind.pure_bind]
        exact same _
    | fault =>
      unfold agrees left right
      rw [Bind.root_bind,Bind.root_bind (t >>= _),Bind.root_bind,e]
      exact ⟨.fault,fun _ h => by cases h⟩
    | choose n k =>
      unfold agrees left right
      rw [Bind.root_bind,Bind.root_bind (t >>= _),Bind.root_bind,e]
      exact ⟨.choice fun i => .inr ⟨b,k i,rfl,rfl⟩,fun _ h => by cases h⟩
    | op o k =>
      unfold agrees left right
      rw [Bind.root_bind,Bind.root_bind (t >>= _),Bind.root_bind,e]
      exact ⟨.op fun i => .inr ⟨b,k i,rfl,rfl⟩,fun _ h => by cases h⟩
  have ok : ∀ x y, rel x y → agrees x y := by
    rintro x y (rfl | ⟨u,t,rfl,rfl⟩)
    · exact same _
    · exact step u t
  apply d.transport (rel := rel) (fun x y h => (ok x y h).1) _ (entails_refl _)
  · intro a w h
    have ret := (ok _ _ h).2 a rfl
    exact fun _ _ p => ⟨a, ((Bind.rebuild w).symm.trans (congrArg node ret)).symm,p⟩
  · refine .inr ⟨b,Trees.pure (.normally l),?_,?_⟩ <;>
      simp only [left,right,Bind.pure_bind] <;> rfl

end Rust.Proofs
