-- Local: Verify the parameterized RefCell guard model in Rattle's memory logic.
module

public import Rust.Logic.Typing.Library.RefCell
public import Rust.Proofs.Compatibility.Instructions.Effects

import Rust.Proofs.Compatibility.References.Projection
import Rust.Proofs.Compatibility.References.Read
import Rust.Proofs.Compatibility.References.Write

@[expose] public section

namespace Rust.Library.RefCell

open Rattle Rattle.Assertions Rattle.Denotation Rattle.Language Rattle.Ownership
open Rattle.Sep.Statements Rattle.Trees Rattle.Triples Rattle.Triples.State
open Rust.Boundary Rust.Instructions Rust.References

variable {C : Type}

theorem write_counter {C A : Type} {before after : Nat} {result : A}
    {L : Logic (space C)} {claims : RunClaims} {c : Claim} {p : Pointer} {rest : Pred C}
    (machine : L.machine_state = machine_state C claims)
    : Triple L c (counterAt C p before ∗ rest) (writeCounter p after result)
        (fun value => given (value = result) (counterAt C p after ∗ rest)) := by
  apply Effects.sound
  apply Effects.request (.inl (.on_world (writeRequest p after)))
  rintro v r ⟨a,b,j,⟨aligned,owned⟩,keep⟩
  refine ⟨fun _ => Trees.pure result,Bind.root_node _,trivial,?_⟩
  apply Rust.References.Write.store machine aligned _ v r ⟨a,b,j,owned,keep⟩
  rintro view bank ⟨x,y,together,stored,h⟩
  exact ⟨result,rfl,rfl,x,y,together,⟨aligned,stored⟩,h⟩

theorem read_counter {C : Type} {L : Logic (space C)} {claims : RunClaims}
    {c : Claim} {p : Pointer} {rest : Pred C} (n : Nat)
    (machine : L.machine_state = machine_state C claims)
    : Triple L c (counterAt C p n ∗ rest) (loadFlag p)
        (fun bytes =>
          given (bytes = overwrite (range 0 8) (counterBytes n) (fun _ => .uninit))
            (counterAt C p n ∗ rest)) := by
  apply Effects.sound
  apply Effects.request (.inl (.on_world (loadRequest p)))
  rintro v r ⟨a,b,j,⟨aligned,owned⟩,keep⟩
  refine ⟨Trees.pure,Bind.root_node _,trivial,?_⟩
  apply Rust.References.Read.load machine aligned _ v r ⟨a,b,j,owned,keep⟩
  rintro view bank ⟨x,y,together,stored,h⟩
  exact ⟨_,rfl,rfl,x,y,together,⟨aligned,stored⟩,h⟩

/-- The one-writer flag protocol transfers the borrow when free and
    leaves the flag alone after an unsuccessful request. -/
theorem acquire {C : Type} {L : Logic (space C)} {claims : RunClaims}
    {c : Claim} {p : Pointer} {rest : Pred C} (busy : Bool)
    (machine : L.machine_state = machine_state C claims)
    : Triple L c (flag C p busy ∗ rest) (tryAcquire p)
        (fun result => given (result = !busy) (flag C p true ∗ rest)) := by
  unfold tryAcquire
  apply Bind.bind_triple (read_counter (flagValue busy) machine)
  intro bytes
  apply Rust.Proofs.with_fact
  intro exactBytes
  subst bytes
  cases busy
  · exact write_counter machine
  · exact Triple.ret fun _ _ h => ⟨rfl,h⟩

/-- The single unsplit guard owns the full counter and releases it. -/
theorem release {C : Type} {L : Logic (space C)} {claims : RunClaims}
    {c : Claim} {p : Pointer} {rest : Pred C}
    (machine : L.machine_state = machine_state C claims)
    : Triple L c (flag C p true ∗ rest) (releaseCode p)
        (fun value => given (value = .unit) (flag C p false ∗ rest)) := by
  apply Bind.bind_triple (read_counter (flagValue true) machine)
  intro bytes
  apply Rust.Proofs.with_fact
  intro exactBytes
  subst bytes
  have decoded : read_number x86_64.endianness 8
      (overwrite (range 0 8) (counterBytes (flagValue true)) (fun _ => .uninit)) = some (flagValue true) := by
    decide +kernel
  have writingFlag : ¬ flagValue true < 2 ^ 63 := by decide +kernel
  have released : (flagValue true + 1) % (2 ^ 64) = flagValue false := by decide +kernel
  simpa only [decoded,ite_eq_right writingFlag,released,flag]
    using (write_counter (before := flagValue true) (after := flagValue false)
            (result := Value.unit) (c := c) (p := p) (rest := rest) machine)

/-- Partition the actual cell into the borrow flag, any alignment gap,
    the payload and the trailing padding. The field pointers keep provenance. -/
theorem split_bytes (C : Type) (p : Pointer) (gap size padding : Nat) (xs : Bytes)
    : bytes_at C .whole p (((8 + gap) + size) + padding) xs
      = bytes_at C .whole p 8 xs
        ∗ (bytes_at C .whole (offset_by p 8) gap (from_offset 8 xs)
            ∗ (bytes_at C .whole (offset_by p (8 + gap)) size (from_offset (8 + gap) xs)
                ∗ bytes_at C .whole (offset_by p (8 + gap + size)) padding
                    (from_offset (8 + gap + size) xs))) := by
  rw [Rust.References.bytes_append C .whole p ((8 + gap) + size) padding,
    Rust.References.bytes_append C .whole p (8 + gap) size,
    Rust.References.bytes_append C .whole p 8 gap]
  simp only [sep_assoc]

private theorem deref_run {a : Abi} {D : Declarations} {L : Logic (space C)}
    {claims : RunClaims} {c : Claim} {q p : Pointer} {xs : Bytes} {rest : Pred C}
    (machine : L.machine_state = machine_state C claims)
    (decode : a.DecodesGuard D p xs) (cleanup : Bool)
    : Triple L c (a.guardHome C D q xs ∗ rest) (a.deref D cleanup [.ptr q])
        (fun v => given (v = a.reportValue cleanup p) (a.guardHome C D q xs ∗ rest)) := by
  apply Effects.sound
  apply Effects.request (.inl (.on_world (a.derefRequest D q)))
  rintro v r ⟨x,y,j,⟨aligned,owned⟩,keep⟩
  refine ⟨_,Bind.root_node _,trivial,?_⟩
  apply Rust.References.Read.load machine aligned _ v r ⟨x,y,j,owned,keep⟩
  rintro u bank ⟨left,right,together,stored,h⟩
  refine ⟨a.reportValue cleanup p,?_,rfl,left,right,together,⟨aligned,stored⟩,h⟩
  change Trees.pure (a.reportValue cleanup p) = (match (layout_for D a.guard).decode
    (overwrite (range 0 (layout_for D a.guard).size) xs (fun _ => .uninit)) with
    | some guard =>
      match Rust.Storage.Linear.follow (some guard) [(0,0),(0,0)] with
      | some (.ptr p) => Trees.pure
          (Rust.References.outcome a.report (if cleanup then none else some (.ptr p)))
      | _ => node .fault
    | _ => node .fault)
  rw [decode]
  rfl

private theorem acquire_run {a : Abi} {L : Logic (space C)}
    {claims : RunClaims} {c : Claim} {p : Pointer} {rest : Pred C}
    (machine : L.machine_state = machine_state C claims) (busy : Bool)
    : Triple L c (flag C p busy ∗ rest) (a.acquire [.ptr p])
        (fun v => given (v = a.borrowResult p busy) (flag C p true ∗ rest)) := by
  unfold Abi.acquire
  apply Bind.bind_when (acquire busy machine)
  intro grant same
  subst grant
  cases busy <;> exact Triple.ret (fun _ _ h => ⟨rfl,h⟩)

theorem factor_fact (fact : Prop) (P Q : Pred C)
    : given fact P ∗ Q = given fact (P ∗ Q) :=
  assertion_eq
    (fun _ _ ⟨a,b,j,⟨same,owned⟩,keep⟩ => ⟨same,a,b,j,owned,keep⟩)
    (fun _ _ ⟨same,a,b,j,owned,keep⟩ => ⟨a,b,j,⟨same,owned⟩,keep⟩)

theorem meets_exact {D : Declarations} {L : Logic (space C)} {c : Claim}
    {exec : List Value → Code Value} {args vs : List Value} {ty : Concrete}
    {value : Value} {before after rest : Pred C} (valid : HasType D ty value)
    (run
      : Triple L c (before ∗ rest) (exec args)
          (fun v => given (v = value) (after ∗ rest)))
    : Triple L c (given (vs = args) before ∗ rest) (exec vs)
        (fun w => given (HasType D ty w ∧ w = value) (after ∗ rest)) := by
  rw [factor_fact]
  apply Rust.Proofs.with_fact
  rintro rfl
  apply Bind.consequence (entails_refl _) run
  rintro _ _ _ ⟨rfl,h⟩
  exact ⟨⟨valid,rfl⟩,h⟩

/-- A linked specialization satisfies every registered RefCell row. Type
    and decoding premises refer to the concrete layouts in the linked code. -/
theorem meets {D : Declarations} {a : Abi} {imports : Nat → Option Entry}
    {claims : RunClaims} {cleanup : Bool} (interpret : C → Pred C)
    {api : Callee → Effect C → Prop} (wf : a.WellFormed D) {me : Nat} {callee : Callee}
    {vs : List Value} {result : Concrete}
    (row : (effectContracts D api).Ghost (.call callee vs result))
    (selected : Registered a C D imports cleanup callee row.val)
    : let L := (Stored.setting interpret D claims (effectContracts D api)).logic
      Triple L ⟨me,partial_fold⟩ (L.pre me (.call callee vs result) row)
        (a.provider D imports cleanup callee.id vs result)
        (L.post me (.call callee vs result) row) := by
  intro L
  obtain ⟨e,_,resultEq,args⟩ := row
  change Registered a C D imports cleanup callee e at selected
  change result = e.result at resultEq
  subst result
  let ledger := L.obligations me []
  cases selected with
  | new which v =>
      simp only [Abi.provider,which]
      change ArgumentTypes D [a.payload] vs at args
      change Triple L ⟨me,partial_fold⟩
        (given (vs = [v]) emp ∗ ledger) (a.construct vs)
        (fun w => given (HasType D a.cell w ∧ w = a.init v) (emp ∗ ledger))
      rw [factor_fact]
      apply Rust.Proofs.with_fact
      rintro rfl
      cases args with
      | cons typed _ =>
          exact Triple.ret (fun _ _ h => ⟨⟨wf.init v typed,rfl⟩,h⟩)
  | acquire which busy bounds =>
      simp only [Abi.provider,which]
      exact meets_exact (wf.borrow _ bounds busy) (acquire_run (claims := claims) rfl busy)
  | @deref id which q p xs bounds decode =>
      simp only [Abi.provider,which]
      apply meets_exact (wf.report p bounds cleanup)
      change Triple L ⟨me,partial_fold⟩
        ((a.guardHome C D q xs ∗ flag C p true) ∗ ledger) (a.deref D cleanup [.ptr q])
        (fun v => given (v = a.reportValue cleanup p)
          ((a.guardHome C D q xs ∗ flag C p true) ∗ ledger))
      rw [sep_assoc]
      exact deref_run (claims := claims) rfl decode cleanup
  | @drop id which p =>
      simp only [Abi.provider,which]
      change Triple L ⟨me,partial_fold⟩
        (given (flagPointer vs = some p) (flag C p true) ∗ ledger) (dropGuard vs)
        (fun w => given (HasType D (.scalar .unit) w ∧ w = .unit) (flag C p false ∗ ledger))
      rw [factor_fact]
      apply Rust.Proofs.with_fact
      intro flagArg
      simp only [dropGuard,flagArg]
      apply Bind.consequence (entails_refl _) (release (claims := claims) rfl)
      rintro _ _ _ ⟨rfl,h⟩
      exact ⟨⟨⟨rfl,_,rfl⟩,rfl⟩,h⟩

end Rust.Library.RefCell
