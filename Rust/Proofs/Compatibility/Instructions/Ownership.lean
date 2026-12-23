-- Local: Transfer ownership across Rust calls and exchanges in the instruction judgment.
module

public import Rust.Proofs.Compatibility.Instructions.Soundness
public import Rust.Proofs.Compatibility.References.Operations
public import Rust.Proofs.Compatibility.References.Store
public import Rust.Proofs.Compatibility.References.Scalars

@[expose] public section
namespace Rust.Instructions
open Rattle Rattle.Assertions Rattle.Triples Rattle.Triples.State Rattle.Language
open Rattle.Trees Rattle.Denotation Rattle.Sep.Statements Rust.Proofs Rust.Transfers
  Rust.References

variable {C : Type} {D : Declarations} {F : Frame D} {L : Logic (space C)}
  {c : Claim} {l : Locals} {P : Pred C} {Q : Flow → Pred C}
  {dst tag x : Local} {ty status payload : Concrete}
  {callee : Callee} {name : FunctionRef} {args : List Operand} {vs : List Value}
  {tail normal unwind : Body}

/-- After a call the destination identifies both the returned value and its resources. -/
theorem body_call {after : Value → Pred C} {rule : ResultRule}
    (depth : callee_too_deep (context_for F) l name = false)
    (resolve : read_callee (context_for F) l name = some callee)
    (read : Language.traverse (Denotation.read (context_for F) l) args = some vs)
    (dest : local_type F dst = some ty)
    (contract : TransferAt D L c rule P callee vs ty after)
    (next
      : ∀ v,
          HasType D ty v
          → rule.Holds D ty vs v
          → body L c (context_for F) F.locals tail (Denotation.update l dst v) (after v)
              Q)
    : body L c (context_for F) F.locals (.call dst name args ⨾ tail) l P Q := by
  obtain ⟨z,rest,can,pre,ledger,post⟩ := contract
  let valid := fun f => ∃ v, HasType D ty v ∧ rule.Holds D ty vs v ∧
    f = Flow.normally (Denotation.update l dst v)
  let out : Flow → Pred C := fun f => match f with
    | .normally y => (y dst).elim never after
    | _ => never
  have get (v) : out (.normally (Denotation.update l dst v)) = after v := by
    simp [out,Denotation.update,eqb]
  rw [body]
  refine ⟨valid,out,?_,?_⟩
  · rw [statement]
    apply call_effects depth resolve read dest z can pre ledger
    intro v view bank h
    obtain ⟨⟨typed,fact⟩,h⟩ := post v view bank h
    exact ⟨typed,⟨v,typed,fact,rfl⟩,by rw [get]; exact h⟩
  · rintro _ ⟨v,typed,fact,rfl⟩
    rw [get]
    exact next v typed fact

/-- A register assignment with a pure result preserves the owned resources. -/
theorem body_assign {rv : Rvalue} {v : Value}
    (exec
      : (run_statement (context_for F) F.locals (.assign dst rv) l).raw.out.1
        = .ret (.normally (Denotation.update l dst v)))
    (next : body L c (context_for F) F.locals tail (Denotation.update l dst v) P Q)
    : body L c (context_for F) F.locals (.assign dst rv ⨾ tail) l P Q := by
  rw [body]
  refine ⟨(· = .normally (Denotation.update l dst v)),fun _ => P,?_,?_⟩
  · rw [statement]
    apply Effects.returns (a := .normally (Denotation.update l dst v))
    · exact (congrArg root (eq_pure exec)).trans rfl
    · exact fun _ _ h => ⟨rfl,h⟩
  · rintro _ rfl; exact next

private theorem reportSwitch {bit : Bool}
    (get : l tag = some (.int .u32 (.pos bit.toNat)))
    (next : body L c (context_for F) F.locals (cond bit normal unwind) l P Q)
    : body L c (context_for F) F.locals
        (dispatch tag (.arm [1] normal (.otherwise unwind))) l P Q := by
  have one (T : Pred C) : given True T = T :=
    assertion_eq (fun _ _ h => h.choose_spec) (fun _ _ h => ⟨trivial,h⟩)
  rw [dispatch,body]
  refine ⟨fun _ => True,Q,?_,?_⟩
  · simp only [one]
    rw [statement]
    refine ⟨(· = bit.toNat),fun _ => P,?_,?_⟩
    · cases bit <;> simp only [Denotation.read,get,Language.bind,as_bits,require,result] <;>
        exact fun _ _ h => ⟨rfl,h⟩
    · rintro _ rfl
      cases bit <;> exact next
  · intro f _
    cases f <;> first | exact entails_refl _ | rw [body]; exact entails_refl _

/-- Transfer the success payload's ownership only after extracting the success tag. -/
theorem body_report {good : Value → Pred C} {bad : Pred C}
    (depth : callee_too_deep (context_for F) l name = false)
    (resolve : read_callee (context_for F) l name = some callee)
    (read : Language.traverse (Denotation.read (context_for F) l) args = some vs)
    (dest : local_type F dst = some status)
    (disc : local_type F tag = some (.scalar (.int .u32))) (keep : dst ≠ tag)
    (value : local_type F x = some payload)
    (contract : TransferAt D L c (.report payload) P callee vs status (onReport good bad))
    (ok
      : ∀ a,
          HasType D payload a
          → body L c (context_for F) F.locals normal
              (Denotation.update (outcomeLocals l dst tag status (some a)) x a) (good a)
              Q)
    (panic
      : HasType D status (outcome status none)
        → body L c (context_for F) F.locals unwind (outcomeLocals l dst tag status none)
            bad Q)
    : body L c (context_for F) F.locals (callReport dst tag x name args normal unwind) l P
        Q := by
  refine body_call depth resolve read dest contract ?_
  rintro _ statusOk ⟨r,rfl,typed⟩
  have bits : (if r.isSome then 1 else 0) < 2^32 := by split <;> decide
  have test := assign_value (l := Denotation.update l dst (outcome status r))
    (rv := .variant_of (.copy dst)) disc (block_number (F := F) bits).2
    (by cases r <;> simp [evaluate,Denotation.read,Denotation.update,eqb,outcome,Language.bind])
    (fun _ => rfl)
  apply body_assign test
  cases r with
  | none =>
      apply reportSwitch (bit := false) (by simp [Denotation.update,eqb])
      exact panic statusOk
  | some a =>
      apply reportSwitch (bit := true) (by simp [Denotation.update,eqb])
      let y := outcomeLocals l dst tag status (some a)
      have take :=
        assign_value (l := y) (rv := .extract (.copy dst) 1 0) value
          (typed a rfl)
          (by
            simp [evaluate,Denotation.read,y,outcomeLocals,Denotation.update,eqb,keep,
              outcome, Language.bind,to_values,from_values])
          (fun _ => rfl)
      exact body_assign take (ok a (typed a rfl))

/-- A load uses the returned byte share and leaves it available for later
    calls. Memory outside the cell stays in the caller's frame. -/
theorem body_load {m : RunClaims} {place : Place} {p : Pointer} {exclusive : Bool}
    {carry : Pred C}
    (machine : L.machine_state = machine_state C m)
    (atPlace : Located F l place p ty)
    (layout : HasLayout D ty) (dest : local_type F dst = some ty)
    (next
      : ∀ v,
          HasType D ty v
          → body L c (context_for F) F.locals tail (Denotation.update l dst v)
              (Referent C D ty exclusive (.ptr p) ∗ carry) Q)
    : body L c (context_for F) F.locals (.assign dst (.load place) ⨾ tail) l
        (Referent C D ty exclusive (.ptr p) ∗ carry) Q := by
  rw [body]
  refine ⟨fun f => ∃ v, HasType D ty v ∧ f = .normally (Denotation.update l dst v),
    fun _ => Referent C D ty exclusive (.ptr p) ∗ carry,?_,?_⟩
  · rw [statement]
    exact Read.load_effects machine atPlace layout dest
  · rintro _ ⟨v,h,rfl⟩
    exact next v h

/-- Establish a writable typed cell from a returned storage region, without
    requiring the old bytes to be initialized. -/
theorem body_init {m : RunClaims} {place : Place} {p : Pointer}
    {carry : Pred C} {src : Operand} {v : Value}
    (machine : L.machine_state = machine_state C m)
    (atPlace : Located F l place p ty)
    (layout : HasLayout D ty) (storable : Storable D ty)
    (read : Denotation.read (context_for F) l src = some v) (typed : HasType D ty v)
    (next : body L c (context_for F) F.locals tail l (Writable C D ty (.ptr p) ∗ carry) Q)
    : body L c (context_for F) F.locals (.store place src ⨾ tail) l
        (StorageFor C D ty p ∗ carry) Q := by
  rw [body]
  refine ⟨(· = .normally l),fun _ => Writable C D ty (.ptr p) ∗ carry,?_,?_⟩
  · rw [statement]
    exact Write.initialize_effects machine atPlace layout storable read typed (entails_refl _)
  · rintro _ rfl; exact next

/-- Loading a reference preserves its exact pointer, including provenance.
    The cell and the rest of the frame remain available to the continuation. -/
theorem body_load_cell {m : RunClaims} {place : Place}
    {slot old : Pointer} {carry : Pred C}
    (machine : L.machine_state = machine_state C m)
    (before : Located F l place slot (.scalar .non_null))
    (dest : local_type F dst = some (.scalar .non_null))
    (next
      : HasType D (.scalar .non_null) (.ptr old)
        → body L c (context_for F) F.locals tail (Denotation.update l dst (.ptr old))
            (ReferenceCell C D slot old ∗ carry) Q)
    : body L c (context_for F) F.locals (.assign dst (.load place) ⨾ tail) l
        (ReferenceCell C D slot old ∗ carry) Q := by
  let valid := fun v => HasType D (.scalar .non_null) v ∧ v = .ptr old
  rw [body]
  refine ⟨fun f => ∃ v, valid v ∧ f = .normally (Denotation.update l dst v),
    fun _ => ReferenceCell C D slot old ∗ carry,?_,?_⟩
  · rw [statement]
    exact Read.load_as (accept := valid) (fun _ h => h.1) machine before rfl dest
  · rintro _ ⟨_,⟨hold,rfl⟩,rfl⟩
    exact next hold

/-- A store changes the pointer in one owned cell. Its referents and
    any other cells stay in the frame. -/
theorem body_store_cell {m : RunClaims} {place : Place} {src : Operand}
    {slot old new : Pointer} {carry : Pred C}
    (machine : L.machine_state = machine_state C m)
    (atPlace : Located F l place slot (.scalar .non_null))
    (read : Denotation.read (context_for F) l src = some (.ptr new))
    (typed : HasType D (.scalar .non_null) (.ptr new))
    (next
      : body L c (context_for F) F.locals tail l (ReferenceCell C D slot new ∗ carry) Q)
    : body L c (context_for F) F.locals (.store place src ⨾ tail) l
        (ReferenceCell C D slot old ∗ carry) Q := by
  rw [body]
  refine ⟨(· = .normally l),fun _ => ReferenceCell C D slot new ∗ carry,?_,?_⟩
  · rw [statement]
    apply Write.initialize_as machine atPlace rfl _ read
    · rintro _ _ ⟨_,_,xs,⟨eq,aligned,_⟩,bytes⟩
      cases eq
      exact ⟨aligned,xs,bytes⟩
    · intro nans
      obtain ⟨xs,enc,dec⟩ := Write.non_null_roundtrip typed nans
      exact ⟨xs,enc,_,dec,typed,rfl⟩
  · rintro _ rfl
    exact next

/-- Exchange the reference in a cell. Only the continuation after the
    store receives the displaced pointer. The two denotation steps use
    the same slot and preserve the caller's other resources. -/
theorem body_replace {m : RunClaims} {place : Place} {src : Operand}
    {slot old new : Pointer} {carry : Pred C}
    (machine : L.machine_state = machine_state C m)
    (before : Located F l place slot (.scalar .non_null))
    (dest : local_type F dst = some (.scalar .non_null))
    (after
      : Located F (Denotation.update l dst (.ptr old)) place slot (.scalar .non_null))
    (read
      : Denotation.read (context_for F) (Denotation.update l dst (.ptr old)) src
        = some (.ptr new))
    (typed : HasType D (.scalar .non_null) (.ptr new))
    (next
      : HasType D (.scalar .non_null) (.ptr old)
        → body L c (context_for F) F.locals tail (Denotation.update l dst (.ptr old))
            (ReferenceCell C D slot new ∗ carry) Q)
    : body L c (context_for F) F.locals
        (.assign dst (.load place) ⨾ .store place src ⨾ tail) l
        (ReferenceCell C D slot old ∗ carry) Q := by
  apply body_load_cell machine before dest
  intro hold
  exact body_store_cell machine after read typed (next hold)

theorem body_return {op : Operand} {v : Value}
    (read : Denotation.read (context_for F) l op = some v)
    (post : Entails P (Q (.returning v)))
    : body L c (context_for F) F.locals (.return op ⨾ tail) l P Q := by
  rw [body]
  refine ⟨(· = .returning v),Q,?_,?_⟩
  · rw [statement,read]
    exact fun w r h => ⟨rfl,post w r h⟩
  · rintro _ rfl; exact entails_refl _

end Rust.Instructions
