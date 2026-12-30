-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rust.Proofs.Compatibility.Instructions.Effects
public import Rust.Proofs.Compatibility.References.Projection
public import Rust.Proofs.Compatibility.References.Read
public import Rust.Proofs.Compatibility.Transfers.Safety

@[expose] public section
namespace Rust.References.Read
open Rattle Rattle.Language Rattle.Denotation Rattle.Trees Rattle.Triples
open Rattle.Sep.Statements Rust.References

variable {A B : Type} {req : Request} {ans : RequestAnswer req}

-- The two observations needed for a request whose continuation returns
-- without another machine operation.
def Responds (t : Code A) (req : Request) (ans : RequestAnswer req) (a : A) :=
  ∃ k : RequestAnswer req → Code A,
    root t = .op (.inl (.on_world req)) k ∧ (k ans).raw.out.1 = .ret a

theorem Responds.bind {t : Code A} {a : A} {k : A → Code B} {b : B}
    (h : Responds t req ans a) (ret : (k a).raw.out.1 = .ret b)
    : Responds (t >>= k) req ans b := by
  obtain ⟨next, head, result⟩ := h
  refine ⟨_,Proofs.bind_operation head k,?_⟩
  rw [Proofs.bind_return result]
  exact ret

theorem load_input {D : Declarations} {F : Frame D} {l : Locals} {place : Place}
    {p : Pointer} {c : Concrete} {layout : Layout} {bytes : Bytes} {v : Value}
    (atPlace : Located F l place p c)
    (shape : layout_of D c = some layout) (decode : layout.decode bytes = some v)
    : let rv := Rvalue.load place
      Responds (run_rvalue D.target rv (evaluate (context_for F) l rv))
        (.plain (.load p layout.size layout.align)) bytes v := by
  intro rv
  have eval : evaluate (context_for F) l rv =
      Denotation.performs (on_memory (.load p layout.size layout.align)) layout.decode := by
    simp only [rv, evaluate, atPlace.resolve, with_layout]
    change (match layout_of D c with | some l => _ | none => _) = _
    simp only [shape]
    rw [atPlace.align]
  rw [eval]
  have responds (answer : Bytes) (val : Value) (e : layout.decode answer = some val) :
      Responds (run_action (Denotation.performs
        (on_memory (.load p layout.size layout.align)) layout.decode))
        (.plain (.load p layout.size layout.align)) answer val := by
    refine ⟨_, rfl, ?_⟩
    change (or_fault (layout.decode answer)).raw.out.1 = _
    rw [e]
    rfl
  exact responds bytes v decode

open Rattle.Assertions Rattle.Triples.State Rust.References

open Rust.Instructions

/-- A load temporarily exposes a decodable interval and restores the
    same assertion. The share and the frame may depend on the bytes. -/
def Exposes {C : Type} (D : Declarations) (c : Concrete) (accept : Value → Prop)
    (p : Pointer) (P : Pred C) : Prop :=
  ∀ view r, P.holds view r → ∃ q bytes, ∃ carry : Pred C,
    p.address % (layout_for D c).align = 0 ∧ DecodesAs D c accept bytes ∧
    (bytes_at C q p (layout_for D c).size bytes ∗ carry).holds view r ∧
    Entails (bytes_at C q p (layout_for D c).size bytes ∗ carry) P

theorem exposes {C : Type} {D : Declarations} {c : Concrete} {accept : Value → Prop}
    {p : Pointer} {exclusive : Bool} {carry P : Pred C}
    (eq : P = ReferentAs C D c accept exclusive (.ptr p) ∗ carry) :
    Exposes D c accept p P := by
  rw [eq]
  rintro view r ⟨left,right,together,⟨other,q,bytes,⟨eq,aligned,decoded⟩,owns⟩,carried⟩
  cases eq
  refine ⟨if exclusive then .whole else q,bytes,carry,aligned,decoded,
    ⟨left,right,together,owns,carried⟩,?_⟩
  rintro u bank ⟨x,y,h,hx,hy⟩
  exact ⟨x,y,h,⟨p,q,bytes,⟨rfl,aligned,decoded⟩,hx⟩,hy⟩

theorem load_into {target : Concrete} {C : Type} {m : RunClaims} {L : Logic (space C)}
    {D : Declarations} {F : Frame D} {l : Locals} {j : Local} {p : Pointer}
    {place : Place} {c : Concrete} {P : Pred C} {claim : Claim}
    {accept : Value → Prop} (typed : ∀ v, accept v → HasType D target v)
    (machine : L.machine_state = machine_state C m)
    (atPlace : Located F l place p c)
    (shape : HasLayout D c) (dest : local_type F j = some target)
    (split : Exposes D c accept p P)
    : Effects L claim P
        (run_statement (context_for F) F.locals (.assign j (.load place)) l)
        (fun flow =>
          given (∃ x, accept x ∧ flow = .normally (Denotation.update l j x)) P) := by
  apply Effects.request
    (.inl (.on_world (.plain (.load p (layout_for D c).size (layout_for D c).align))))
  intro view r owned
  obtain ⟨q,bytes,carry,aligned,⟨answer,decode,valid⟩,raw,back⟩ := split view r owned
  have step := load_input atPlace shape decode
  have write : (finish_with (context_for F) F.locals l j answer).raw.out.1 =
      .ret (.normally (Denotation.update l j answer)) := by
    simp only [finish_with, Transfers.write_ok dest (typed _ valid), Language.bind]
    rfl
  obtain ⟨next, head, ret⟩ := step.bind write
  refine ⟨next,?_,trivial,?_⟩
  · rw [run_statement, show (context_for F).declarations.target = D.target from rfl]
    exact head
  let post := fun flow => given (∃ x, accept x ∧ flow = Flow.normally (Denotation.update l j x)) P
  apply load (K := fun a => at_return post (next a)) (c := claim)
    (q := q) (xs := bytes) (F := carry) machine aligned _ view r raw
  intro u bank h
  exact ⟨_,(eq_pure ret).symm,⟨answer,valid,rfl⟩,back u bank h⟩

theorem load_from {C : Type} {m : RunClaims} {L : Logic (space C)}
    {D : Declarations} {F : Frame D} {l : Locals} {j : Local} {p : Pointer}
    {place : Place} {c : Concrete} {P : Pred C} {claim : Claim}
    {accept : Value → Prop} (typed : ∀ v, accept v → HasType D c v)
    (machine : L.machine_state = machine_state C m)
    (atPlace : Located F l place p c)
    (shape : HasLayout D c) (dest : local_type F j = some c)
    (split : Exposes D c accept p P)
    : Effects L claim P
        (run_statement (context_for F) F.locals (.assign j (.load place)) l)
        (fun flow =>
          given (∃ x, accept x ∧ flow = .normally (Denotation.update l j x)) P) :=
  load_into typed machine atPlace shape dest split

theorem load_as {C : Type} {m : RunClaims} {L : Logic (space C)}
    {D : Declarations} {F : Frame D} {l : Locals} {j : Local} {p : Pointer}
    {place : Place} {c : Concrete} {exclusive : Bool} {carry : Pred C} {claim : Claim}
    {accept : Value → Prop} (typed : ∀ v, accept v → HasType D c v)
    (machine : L.machine_state = machine_state C m)
    (atPlace : Located F l place p c)
    (shape : HasLayout D c) (dest : local_type F j = some c)
    : let P := ReferentAs C D c accept exclusive (.ptr p) ∗ carry
      Effects L claim P
        (run_statement (context_for F) F.locals (.assign j (.load place)) l)
        (fun flow =>
          given (∃ x, accept x ∧ flow = .normally (Denotation.update l j x)) P) := by
  intro P
  apply load_from typed machine atPlace shape dest
  exact exposes rfl

theorem load_effects {C : Type} {m : RunClaims} {L : Logic (space C)}
    {D : Declarations} {F : Frame D} {l : Locals} {j : Local} {p : Pointer}
    {place : Place} {c : Concrete} {exclusive : Bool} {carry : Pred C} {claim : Claim}
    (machine : L.machine_state = machine_state C m)
    (atPlace : Located F l place p c)
    (shape : HasLayout D c) (dest : local_type F j = some c)
    : let P := Referent C D c exclusive (.ptr p) ∗ carry
      Effects L claim P
        (run_statement (context_for F) F.locals (.assign j (.load place)) l)
        (fun flow =>
          given (∃ x, HasType D c x ∧ flow = .normally (Denotation.update l j x)) P) := by
  exact load_as (fun _ h => h) machine atPlace shape dest

theorem load_statement {C : Type} {m : RunClaims} {L : Logic (space C)}
    {D : Declarations} {F : Frame D} {l : Locals} {j : Local} {p : Pointer}
    {place : Place} {c : Concrete} {exclusive : Bool} {carry : Pred C} {claim : Claim}
    (machine : L.machine_state = machine_state C m)
    (atPlace : Located F l place p c)
    (shape : HasLayout D c) (dest : local_type F j = some c)
    : let P := Referent C D c exclusive (.ptr p) ∗ carry
      Triple L claim P
        (run_statement (context_for F) F.locals (.assign j (.load place)) l)
        (fun flow =>
          given (∃ x, HasType D c x ∧ flow = .normally (Denotation.update l j x)) P) := by
  exact (load_effects machine atPlace shape dest).sound

end Rust.References.Read
