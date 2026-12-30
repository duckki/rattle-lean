-- Local: Interpret typed pointer loads by opening the existing Rattle input holder.
module

public import Rust.Logic.Typing.References.Nested
public import Rust.Proofs.Compatibility.Instructions.Ownership
public import Rust.Proofs.Compatibility.References.Safety

@[expose] public section
namespace Rust.References
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rattle.Assertions Rattle.Triples Rattle.Triples.State Rattle.Checker
open Rattle.Ownership Rattle.Typing Rust.Proofs

variable {C : Type} {D : Declarations} {F : Frame D} {L : Logic (space C)}
  {claim : Claim} {l : Locals} {i : Local} {off : Nat}
  {events : List Borrow.Places.Event} {code : Body}
  {P : Value → Pred C} {carry : Pred C} {Q : Flow → Pred C} {slot p : Pointer}

private theorem copied {j : Local}
    (read : l i = some (.ptr p)) (dest : local_type F j = some (.scalar .non_null))
    (typed : HasType D (.scalar .non_null) (.ptr p))
    : (run_statement (context_for F) F.locals (.assign j (.operand (.copy i)))
        l).raw.out.1
      = .ret (.normally (Denotation.update l j (.ptr p))) :=
  assign_value dest typed (by simp [evaluate,Denotation.read,read]) (fun _ => rfl)

private theorem CellReturn.run (typed : CellReturn F i off events code)
    (read : l i = some (.ptr p)) (ptr : HasType D (.scalar .non_null) (.ptr p))
    (fits : FitsOffset D P off)
    (post
      : HasType D (.scalar .non_null) (.ptr (offset_by p off))
        → Entails (ReferenceCell C D slot p ∗ P (.ptr p) ∗ carry)
            (Q (.returning (.ptr (offset_by p off)))))
    : Triple L claim (ReferenceCell C D slot p ∗ P (.ptr p) ∗ carry)
        (run_body (context_for F) F.locals code l) Q := by
  cases typed with
  | direct =>
      have zero : offset_by p 0 = p := by cases p <;> simp [offset_by]
      rw [zero] at post
      apply Instructions.body_sound
      exact Instructions.body_return (op := .copy i) read (post ptr)
  | address _ field dest =>
      rw [show ReferenceCell C D slot p ∗ P (.ptr p) ∗ carry
        = P (.ptr p) ∗ (ReferenceCell C D slot p ∗ carry) by ac_rfl]
      apply with_owned_fact (fits p ptr)
      intro fit
      rw [show P (.ptr p) ∗ (ReferenceCell C D slot p ∗ carry)
        = ReferenceCell C D slot p ∗ P (.ptr p) ∗ carry by ac_rfl]
      apply Instructions.body_sound
      apply Instructions.body_assign (borrow_statement (field.locate read) fit dest)
      exact Instructions.body_return (by simp [Denotation.read,Denotation.update,eqb])
        (post fit)

/-- The cell and its referent remain in the proof frame. The load determines
    the pointer used for every subsequent projection and by the postcondition. -/
theorem LoadCell.run {m : RunClaims} (typed : LoadCell F i off events code)
    (machine : L.machine_state = machine_state C m)
    (read : l i = some (.ptr slot)) (fits : FitsOffset D P off)
    (post
      : ∀ p,
          HasType D (.scalar .non_null) (.ptr (offset_by p off))
          → Entails (ReferenceCell C D slot p ∗ P (.ptr p) ∗ carry)
              (Q (.returning (.ptr (offset_by p off)))))
    : Triple L claim (NestedReference D P (.ptr slot) ∗ carry)
        (run_body (context_for F) F.locals code l) Q := by
  cases typed with
  | @load t j _ _ _ code _ _ scratch dest tail =>
      rw [NestedReference.frame]
      apply unpack
      intro p
      have base := (Projection.base (F := F) (i := i) (ty := .non_null) rfl).locate read
      have zero : offset_by slot 0 = slot := by cases slot <;> simp [offset_by]
      rw [zero] at base
      rw [run_body]
      simp only [late_method,is_some,reserving]
      apply bind_when ((Read.load_as
        (accept := fun v => HasType D (.scalar .non_null) v ∧ v = .ptr p)
        (fun _ h => h.1) machine base rfl scratch).sound)
      rintro _ ⟨_,⟨ptr,rfl⟩,rfl⟩
      have put := copied (i := t) (l := Denotation.update l t (.ptr p))
        (by simp [Denotation.update,eqb]) dest ptr
      change Triple _ _ _
        (run_body _ _ (.assign j (.operand (.copy t)) ⨾ code) (Denotation.update l t (.ptr p)))
        _
      rw [run_body]
      simp only [late_method,is_some,reserving,bind_return put,and_then]
      exact tail.run (by simp [Denotation.update,eqb]) ptr fits (post p)

variable {interpret : C → Pred C} {claims : RunClaims} {contracts : Contracts C}
  {Z : Scene D (Stored.setting interpret D claims contracts)}
  {laws : HolderLaws Z} {s : Checker.State} {around : Around}
  {goal : Ends → Models → Prop} {f : Language.Function}

/-- The straight-line load initializes every register read by the return.
    The holder and result contract account for the memory and provenance. -/
theorem CellInput.safe (input : CellInput Z s around f i off P)
    (param : i < f.parameters.length)
    (source : local_type Z.typing.frame i = some (.scalar .non_null))
    (result : Z.typing.frame.result = .scalar .non_null)
    (typed : LoadCell Z.typing.frame i off events f.body)
    : Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function)) := by
  apply reference_body input.frame param source input.holder
  intro l value located pointer _
  obtain ⟨slot,rfl⟩ := pointer_of_non_null pointer
  apply typed.run (m := claims) rfl located input.fits
  intro p valid view bank owns
  exact ⟨result.symm ▸ valid,input.result slot p view bank owns⟩

theorem LoadBind.run {j c tail} {accept : Value → Prop} {exclusive : Bool}
    (load : LoadBind F i c j tail code)
    (machine : L.machine_state = machine_state C claims)
    (read : l i = some (.ptr p)) (typed : ∀ v, accept v → HasType D c v)
    (next : ∀ (l' : Locals) v, l' j = some v → accept v →
      Triple L claim (ReferentAs C D c accept exclusive (.ptr p) ∗ carry)
        (run_body (context_for F) F.locals tail l') Q) :
    Triple L claim (ReferentAs C D c accept exclusive (.ptr p) ∗ carry)
      (run_body (context_for F) F.locals code l) Q := by
  cases load with
  | @read ty t _ _ concrete layout scratch dest =>
    have base := (Projection.base (F := F) (i := i) concrete).locate read
    rw [show offset_by p 0 = p by cases p <;> simp [offset_by]] at base
    rw [run_body]
    simp only [late_method,is_some,reserving]
    apply bind_when ((Read.load_as typed machine base layout scratch).sound)
    rintro _ ⟨v,h,rfl⟩
    have put : (run_statement (context_for F) F.locals (.assign j (.operand (.copy t)))
        (Denotation.update l t v)).raw.out.1 =
        .ret (.normally (Denotation.update (Denotation.update l t v) j v)) :=
      assign_value dest (typed v h)
        (by simp [evaluate,Denotation.read,Denotation.update,eqb]) (fun _ => rfl)
    change Triple _ _ _ (run_body _ _ (.assign j (.operand (.copy t)) ⨾ tail)
      (Denotation.update l t v)) _
    rw [run_body]
    simp only [late_method,is_some,reserving,bind_return put,and_then]
    exact next _ v (by simp [Denotation.update,eqb]) h

theorem IndirectInput.safe (input : IndirectInput Z s around f i)
    (param : i < f.parameters.length)
    (source : local_type Z.typing.frame i = some (.scalar .non_null))
    (typed : Indirect Z.typing.frame i events f.body)
    : Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function)) := by
  apply reference_body input.frame param source input.holder
  intro l value located pointer _
  obtain ⟨slot,rfl⟩ := pointer_of_non_null pointer
  rw [NestedReference.frame]
  apply unpack
  intro p
  generalize f.body = code at typed ⊢
  cases typed with
  | read first second =>
    apply first.run (accept := fun v => HasType D (.scalar .non_null) v ∧ v = .ptr p)
      (claims := claims) rfl located (fun _ h => h.1)
    rintro l' _ read ⟨_,rfl⟩
    let R := Readable C D Z.typing.frame.result (.ptr p)
    let A := ReferenceCell C D slot p
    erw [show A ∗ R ∗ Z.typing.carried = R ∗ (A ∗ Z.typing.carried) by ac_rfl]
    apply second.run (claims := claims) rfl read (fun _ h => h)
    intro l'' v dest valid
    erw [show R ∗ (A ∗ Z.typing.carried) = A ∗ R ∗ Z.typing.carried by ac_rfl]
    apply Instructions.body_sound
    apply Instructions.body_return (op := .copy _) dest
    exact fun view bank owns => ⟨valid,input.result slot p v valid view bank owns⟩

end Rust.References
