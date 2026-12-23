-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rust.Proofs.Compatibility.References.Write
public import Rust.Proofs.Compatibility.References.Load

@[expose] public section
namespace Rust.References.Write

open Rattle Rattle.Language Rattle.Denotation Rattle.Trees Rattle.Triples
open Rattle.Sep.Statements Rattle.Assertions Rattle.Triples.State Rust.References

variable {C : Type} {m : RunClaims} {L : Logic (space C)}
  {D : Declarations} {F : Frame D} {l : Locals} {p : Pointer} {x : Value}
  {place : Place} {c : Concrete} {carry : Pred C} {claim : Claim} {src : Operand}

theorem bool_storable : Storable D (.scalar .bool) := by
  intro v typed nans
  obtain ⟨layout,bytes,enc⟩ := typed
  cases v <;> try contradiction
  case bool b =>
    refine ⟨_,rfl,.bool b,?_,layout,bytes,enc⟩
    change (bool_layout D.target).decode
      (overwrite (range 0 1)
        (number_bytes D.target.endianness 1 (cond b 1 0) .no_provenance)
        (fun _ => .uninit)) = some (.bool b)
    simp only [bool_layout]
    cases D.target.endianness <;> cases b <;> rfl

open Rust.Instructions

theorem choices (P : Pred C) (value : Option Value)
    : Effects L claim P (choose_nans value) (fun _ => P) := by
  simp only [choose_nans]
  cases holds_of value has_nan with
  | false => exact .returns rfl (entails_refl _)
  | true =>
      exact .choice (B := .ω) (k := Trees.pure) (Bind.root_node _)
        (fun _ => .returns rfl (entails_refl _))

private theorem store_input {nans : Nat} {ys : Bytes}
    (atPlace : Located F l place p c)
    (shape : HasLayout D c) (source : Denotation.read (context_for F) l src = some x)
    (encoded : (layout_for D c).encode nans x = some ys)
    : let layout := layout_for D c
      let action := store_action (context_for F) l place src nans
      Read.Responds (run_action action) (.plain (.store p layout.size layout.align ys)) ()
        .unit := by
  intro layout action
  have eq
      : action
        = Denotation.performs (on_memory (.store p layout.size layout.align ys))
            (fun _ => some Value.unit) := by
    simp only [action, store_action, atPlace.resolve, with_layout]
    change (match layout_of D c with | some l => _ | none => _) = _
    unfold HasLayout at shape
    simp only [shape]
    rw [atPlace.align]
    change (do
      let bytes ← Denotation.read (context_for F) l src >>= layout.encode nans
      Denotation.performs (on_memory (.store p layout.size layout.align bytes)) (fun _ => some Value.unit)) = _
    rw [source]
    change Option.bind (layout.encode nans x) _ = _
    rw [encoded]
    rfl
  rw [eq]
  exact ⟨_,rfl,rfl⟩

/-- A full write establishes a valid representation, even when the
    previous bytes were uninitialized. -/
theorem initialize_as {accept : Value → Prop} {pre : Pred C}
    (machine : L.machine_state = machine_state C m) (atPlace : Located F l place p c)
    (shape : HasLayout D c)
    (valid
      : ∀ nans, ∃ xs, (layout_for D c).encode nans x = some xs ∧ DecodesAs D c accept xs)
    (source : Denotation.read (context_for F) l src = some x)
    (storage : Entails pre (StorageFor C D c p))
    : Effects L claim (pre ∗ carry)
        (run_statement (context_for F) F.locals (.store place src) l)
        (fun flow =>
          given (flow = .normally l)
            (ReferentAs C D c accept true (.ptr p) ∗ carry)) := by
  rw [run_statement]
  apply Effects.bind (choices (pre ∗ carry) _)
  intro nans
  obtain ⟨ys,encoded,decodes⟩ := valid nans
  apply Effects.request (.inl (.on_world (.plain (.store p (layout_for D c).size (layout_for D c).align ys))))
  rintro view r ⟨left,right,together,before,carried⟩
  obtain ⟨aligned,bytes,owns⟩ := storage view left before
  have step := store_input atPlace shape source encoded
  obtain ⟨next,head,ret⟩ := step.bind (k := fun _ => Trees.pure (Flow.normally l))
    (b := Flow.normally l) rfl
  refine ⟨next,head,trivial,?_⟩
  let post := fun flow => given (flow = Flow.normally l) (ReferentAs C D c accept true (.ptr p) ∗ carry)
  apply store (K := fun a => at_return post (next a)) (claim := claim)
    (xs := bytes) (ys := ys) (F := carry) machine aligned _ view r
    ⟨left,right,together,owns,carried⟩
  rintro u bank ⟨a,b,j,stored,rest⟩
  exact ⟨_,(eq_pure ret).symm,rfl,a,b,j,⟨p,.whole,ys,⟨rfl,aligned,decodes⟩,stored⟩,rest⟩

theorem initialize_effects {pre : Pred C} (machine : L.machine_state = machine_state C m)
    (atPlace : Located F l place p c)
    (shape : HasLayout D c) (valid : Storable D c)
    (source : Denotation.read (context_for F) l src = some x) (typed : HasType D c x)
    (storage : Entails pre (StorageFor C D c p))
    : Effects L claim (pre ∗ carry)
        (run_statement (context_for F) F.locals (.store place src) l)
        (fun flow => given (flow = .normally l) (Writable C D c (.ptr p) ∗ carry)) := by
  exact initialize_as machine atPlace shape (valid x typed) source storage

theorem initialize_slot {pre : Pred C} (machine : L.machine_state = machine_state C m)
    (atPlace : Located F l place p c)
    (shape : HasLayout D c) (valid : Storable D c)
    (source : Denotation.read (context_for F) l src = some x) (typed : HasType D c x)
    (storage : Entails pre (StorageFor C D c p))
    : Triple L claim (pre ∗ carry)
        (run_statement (context_for F) F.locals (.store place src) l)
        (fun flow => given (flow = .normally l) (Writable C D c (.ptr p) ∗ carry)) := by
  exact (initialize_effects machine atPlace shape valid source typed storage).sound

theorem store_statement (machine : L.machine_state = machine_state C m)
    (atPlace : Located F l place p c)
    (shape : HasLayout D c) (valid : Storable D c)
    (source : Denotation.read (context_for F) l src = some x) (typed : HasType D c x)
    : let P := Writable C D c (.ptr p) ∗ carry
      Triple L claim P
        (run_statement (context_for F) F.locals (.store place src) l)
        (fun flow => given (flow = .normally l) P) := by
  apply initialize_slot machine atPlace shape valid source typed
  rintro _ _ ⟨_,_,xs,⟨eq,aligned,_⟩,bytes⟩
  cases eq
  exact ⟨aligned,xs,bytes⟩

end Rust.References.Write
