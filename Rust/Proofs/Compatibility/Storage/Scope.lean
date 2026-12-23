-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rust.Proofs.Compatibility.Storage.Stack
public import Rust.Proofs.Compatibility.References.Through
public import Rust.Proofs.Compatibility.Control.Loops

@[expose] public section
namespace Rust.Storage
open Rust.Coverage

open Rattle Rattle.Language Rattle.Assertions Rattle.Triples Rattle.Triples.State
open Rattle.Denotation Rattle.Trees Rattle.Sep.Statements
open Rust.References Rust.Transfers Rust.Proofs

variable {C : Type} {D : Declarations} {F : Frame D} {L : Logic (space C)} {m : RunClaims}
  {claim : Claim} {P : Pred C} {Q : Flow → Pred C} {i : Local} {ty : Ty}
  {c : Concrete} {l : Locals} {b : Body} {xs : Traces}

private def slot (C : Type) (D : Declarations) (c : Concrete) (P : Pred C)
    : Value → Pred C
  | .ptr p => StorageFor C D c p ∗ allocation C .stack p (layout_for D c).size ∗ P
  | _ => never

theorem address_type {p : Pointer} (pos : 0 < p.address)
    (space : p.address < address_space D.target)
    : HasType D (.scalar .non_null) (.ptr p) := by
  refine ⟨rfl,number_bytes D.target.endianness (word_bytes D.target) p.address p.provenance,?_⟩
  change only_if (leb 1 p.address && ltb p.address (address_space D.target)) _ = _
  simp [only_if,leb,ltb,space]
  exact Nat.ne_of_gt pos

private theorem begin_slot (machine : L.machine_state = machine_state C m)
    (target : L.target = D.target)
    (concreteTy : concrete (context_for F) ty = some c) (layout : HasLayout D c)
    : Triple L claim P (run_action (begin_storage (context_for F) ty))
        (fun v =>
          given
            (∃ p : Pointer,
              v = .ptr p
              ∧ 0 < p.address
              ∧ p.address + (layout_for D c).size < address_space D.target)
            (slot C D c P v)) := by
  let shape := layout_for D c
  have eq : begin_storage (context_for F) ty =
      Denotation.performs (on_memory (.allocate_stack shape.size shape.align))
        (fun p => some (.ptr p)) := by
    simp only [begin_storage,concreteTy,Language.bind,with_layout]
    change (match layout_of D c with | some l => _ | none => _) = _
    unfold HasLayout at layout
    rw [layout]
  rw [eq]
  constructor
  apply Leads.by_step
  rintro _ view bank ⟨rfl,h⟩
  let post := fun v => given
    (∃ p : Pointer, v = Value.ptr p ∧ 0 < p.address
      ∧ p.address + (layout_for D c).size < address_space D.target)
    (slot C D c P v)
  have op : ∃ k : Pointer → Code Value,
      root (run_action (Denotation.performs (on_memory (.allocate_stack shape.size shape.align))
        (fun p => some (.ptr p)))) =
        .op (.inl (.on_world (.plain (.allocate_stack shape.size shape.align)))) k ∧
      ∀ p, (k p).raw.out.1 = .ret (.ptr p) := ⟨_,rfl,fun _ => rfl⟩
  obtain ⟨k,head,ret⟩ := op
  rw [tree_rule,head]
  refine ⟨trivial,?_⟩
  apply allocate_stack (claim := claim) (n := shape.size) (align := shape.align)
    (K := fun p => at_return post (k p)) machine _ view bank h
  intro p pos fits align
  rw [target] at fits
  rw [sep_assoc]
  rintro u r ⟨x,y,j,owned,carry⟩
  exact ⟨_,(eq_pure (ret p)).symm,⟨p,rfl,pos,fits⟩,x,y,j,⟨align,_,owned⟩,carry⟩

private theorem end_slot (p : Pointer) (machine : L.machine_state = machine_state C m)
    (concreteTy : concrete (context_for F) ty = some c) (layout : HasLayout D c)
    : Triple L claim (slot C D c P (.ptr p))
        (run_action (end_storage (context_for F) ty (.ptr p))) (fun _ => P) := by
  let n := (layout_for D c).size
  have eq : end_storage (context_for F) ty (.ptr p) =
      Denotation.performs (on_memory (.free_stack p n)) (fun _ => some Value.unit) := by
    have get : type_layout (context_for F) ty = some (layout_for D c) := by
      simp only [type_layout,concreteTy,Language.bind]
      exact layout
    rw [end_storage,get]
    rfl
  rw [eq,slot,← sep_assoc]
  constructor
  apply Leads.by_step
  rintro _ view bank ⟨rfl,x,y,j,⟨r,s,k,⟨_,bytes,owned⟩,tok⟩,carry⟩
  have op : Read.Responds (run_action (Denotation.performs (on_memory (.free_stack p n))
    (fun _ => some Value.unit))) (.plain (.free_stack p n)) () .unit := ⟨_,rfl,rfl⟩
  obtain ⟨next,head,ret⟩ := op
  rw [tree_rule,head]
  refine ⟨trivial,?_⟩
  apply free_stack (claim := claim) (p := p) (n := n) (xs := bytes) (F := P)
    (K := fun _ => at_return (fun _ => P) (next ())) machine _
    view bank ⟨x,y,j,⟨r,s,k,owned,tok⟩,carry⟩
  exact fun _ _ h => ⟨_,(eq_pure ret).symm,h⟩

/-- The inner proof may change the contents, leave them uninitialized,
    and exit with any flow. The same block and all its bytes must come back. -/
theorem with_storage (machine : L.machine_state = machine_state C m)
    (target : L.target = D.target) (dest : local_type F i = some (.scalar .non_null))
    (concreteTy : concrete (context_for F) ty = some c) (layout : HasLayout D c)
    (inner
      : ∀ p : Pointer,
          0 < p.address ∧ p.address + (layout_for D c).size < address_space D.target
          → let keep := allocation C .stack p (layout_for D c).size
            Triple L claim (StorageFor C D c p ∗ keep ∗ P)
              (run_body (context_for F) F.locals b (Denotation.update l i (.ptr p)))
              (fun flow => StorageFor C D c p ∗ keep ∗ Q flow))
    : Triple L claim P (run_statement (context_for F) F.locals (.with_storage i ty b) l)
        Q := by
  rw [run_statement]
  apply bind_when (begin_slot machine target concreteTy layout)
  rintro _ ⟨p,rfl,bounds⟩
  have fit := bounds.2
  have valid := address_type bounds.1 (Nat.lt_of_le_of_lt (Nat.le_add_right ..) fit)
  rw [write_ok dest valid,bind_return (a := Denotation.update l i (.ptr p)) rfl]
  apply bind_triple (inner p bounds)
  intro flow
  apply bind_triple (end_slot (P := Q flow) p machine concreteTy layout)
  intro _
  exact Triple.ret (entails_refl _)

/-- An initialized stack slot may surround further spills and arbitrary
    control flow. Its token stays with the caller's other live resources. -/
theorem with_spill {src : Operand}
    (machine : L.machine_state = machine_state C m) (target : L.target = D.target)
    (dest : local_type F i = some (.scalar .non_null))
    (concreteTy : concrete (context_for F) ty = some c) (layout : HasLayout D c)
    (valid : Storable D c)
    (inner
      : ∀ p : Pointer,
          HasType D (.scalar .non_null) (.ptr p)
          → let entered := Denotation.update l i (.ptr p)
            let own := Writable C D c (.ptr p)
            let keep := allocation C .stack p (layout_for D c).size
            (∃ x, Denotation.read (context_for F) entered src = some x ∧ HasType D c x)
            ∧ Triple L claim (own ∗ keep ∗ P)
                (run_body (context_for F) F.locals b entered)
                (fun flow => own ∗ keep ∗ Q flow))
    : Triple L claim P
        (run_body (context_for F) F.locals
          (.with_storage i ty (.store (.deref (.copy i) ty) src ⨾ b) ⨾ .skip) l)
        Q := by
  apply trailing_skip rfl
  apply with_storage machine target dest concreteTy layout
  intro p bounds keep
  have typed := address_type bounds.1 (Nat.lt_of_le_of_lt (Nat.le_add_right ..) bounds.2)
  obtain ⟨⟨x,read,hx⟩,body⟩ := inner p typed
  have loc : Located F (Denotation.update l i (.ptr p)) (.deref (.copy i) ty) p c :=
    (Projection.base concreteTy).locate (by simp [Denotation.update,eqb])
  rw [run_body]
  apply bind_when
    (Write.initialize_slot machine loc layout valid read hx (entails_refl _))
  rintro _ rfl
  apply consequence (entails_refl _) body
  intro flow
  apply frame _ (entails_refl _)
  rintro _ _ ⟨_,_,bytes,⟨eq,align,_⟩,owned⟩
  cases eq
  exact ⟨align,bytes,owned⟩

-- A spilled value gives a whole writable cell. Recover every permission
-- used by the alias proof from the static type and offset equalities.
private theorem slot_chain {refs} (ops : SlotUses F c refs b xs)
    : Chain F (Writable C D c) (fun _ _ => True) refs b xs := by
  induction ops with
  | finish tail post => exact .finish tail post
  | returnRef reg mode result post => exact .returnRef reg mode result post
  | assign dest input _ ih => exact .assign dest input ih
  | project reg mode proj zero slot _ ih =>
      exact .project reg mode proj (by rw [zero]; exact .base) slot ih
  | read reg proj same layout dest _ ih =>
      obtain ⟨rfl,zero,rfl⟩ := same
      exact .read reg proj (by rw [zero]; exact .whole) layout dest ih
  | store reg proj same layout valid input _ ih =>
      obtain ⟨rfl,zero,_⟩ := same
      exact .store reg proj (by rw [zero]; exact .whole) layout valid input ih
  | endLoan _ ih => exact .endLoan ih

theorem scoped_body {init : Local → Bool}
    (machine : L.machine_state = machine_state C m) (target : L.target = D.target)
    (body : Scoped F b xs) (ready : Ready F init l) (ok : Initialized F init xs)
    : Triple L claim P (run_body (context_for F) F.locals b l)
        (fun flow => given (∃ v, HasType D F.result v ∧ flow = .returning v) P) := by
  cases body with
  | @spill i ty c src event tail rest dest concreteTy layout valid source more =>
      apply with_spill machine target dest concreteTy layout valid
      intro p typed entered own keep
      have stored : entered i = some (.ptr p) := by simp [entered,Denotation.update,eqb]
      have known : set init i i = true := by simp [Transfers.set]
      have start := write_ready dest typed ready
      obtain ⟨next,x,hx,read⟩ := eval_operand source start (on_write.mp ok)
      refine ⟨⟨x,read,hx⟩,?_⟩
      have same : ∀ j ∈ [i], set init i j = true ∧ entered j = some (.ptr p) := by
        intro j hj; cases List.mem_singleton.mp hj; exact ⟨known,stored⟩
      apply run_chain machine (slot_chain more) typed same start
        (after_access next (.inl known))
      intro result has _
      apply frame (entails_refl _)
      apply frame (entails_refl _)
      exact fun _ _ h => ⟨⟨result,has,rfl⟩,h⟩

open Rattle.Checker Rattle.Ownership Rattle.Typing
open Rust.Borrow (Describes Permissions)
open Rust.Borrow.Places (Use Path)
variable {interpret : C → Pred C} {contracts : Contracts C}
  {Z : Scene D (Stored.setting interpret D m contracts)}
  {laws : HolderLaws Z} {s : Checker.State} {around : Around}
  {goal : Ends → Models → Prop}
  {f : Language.Function} {desc : Describes Use} {perms : Local → Path → Permissions}

/-- Parameters already have typed values. A spill may read a parameter
    where the source took its address. For every other register, including
    generated temporaries, check the accesses used to justify initialization. -/
theorem stack_safety
    : Entry laws s around goal f
      → Storage.Scoped Z.typing.frame f.body xs
      → (∀ i, f.parameters.length ≤ i → i < (local_types f).length → desc f.body i (xs i))
      → Covered (some f) desc perms
      → Safe laws s around goal
          (.about .to_go_on (.before_body f.body .in_function)) := by
  intro entry body evidence covered
  have ok := covered_locals entry.locals evidence covered
  apply safe_body entry
  intro W hw hg ended l ready P
  exact scoped_body (m := m) rfl rfl body ready ok

end Rust.Storage
