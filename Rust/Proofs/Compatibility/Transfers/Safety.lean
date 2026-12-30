-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rust.Proofs.Compatibility.Transfers.Moves

import Rust.Proofs.Compatibility.Bind

@[expose] public section
namespace Rust.Transfers
open Rust.Coverage
open Rattle Rattle.Language Rattle.Denotation Rattle.Triples Rattle.Sep.Statements
open Rattle.Assertions Rattle.Checker Rattle.Typing Rattle.Ownership
open Rust.Borrow Rust.Borrow.Places

universe u
variable {D : Declarations} {F : Frame D} {i : Local} {c : Concrete}
  {l : Locals} {init : Local → Bool} {xs : Traces}

/- Only the first read matters to the evaluator. Moving a value leaves
   its machine representation intact. -/
def Initialized (F : Frame D) (init : Local → Bool) (xs : Traces) :=
  ∀ i, i < F.locals.length → (fromEntry (init i) (xs i)).isSome = true

def Ready (F : Frame D) (init : Local → Bool) (l : Locals) :=
  ∀ i c, local_type F i = some c → init i = true → ∃ v, l i = some v ∧ HasType D c v

private def EmptyAt (init : Local → Bool) (l : Locals) :=
  ∀ i, init i = false → l i = none

def set (init : Local → Bool) (i : Local) : Local → Bool :=
  fun j => if j = i then true else init j

theorem on_write
    : Initialized F init (before (some (i, ⟨[], .write⟩)) xs)
      ↔ Initialized F (set init i) xs := by
  apply forall_congr'
  intro j
  by_cases h : j = i
  · subst j
    simp [before, set, fromEntry, afterInitialization]
    split <;> simp
  · simp [before, set, h]

theorem on_observe {p : Path} {a : Access} (mode : ReadMode a ∨ a = .inspect ∨ a = .header)
    (bound : i < F.locals.length)
    : Initialized F init (before (some (i, ⟨p, a⟩)) xs)
      ↔ init i = true ∧ Initialized F init xs := by
  cases hi : init i with
  | false =>
      simp only [Bool.false_eq_true, false_and, iff_false]
      intro h
      specialize h i bound
      rcases mode with (rfl | rfl) | rfl | rfl <;> cases p <;>
        simp [before, hi, fromEntry, afterInitialization] at h
  | true =>
      simp only [true_and]
      apply forall_congr'
      intro j
      by_cases h : j = i
      · subst j
        simp [before, fromEntry, hi]
      · simp [before, h]

theorem on_read {p : Path} {a : Access} (mode : ReadMode a) (bound : i < F.locals.length)
    : Initialized F init (before (some (i, ⟨p, a⟩)) xs)
      ↔ init i = true ∧ Initialized F init xs :=
  on_observe (.inl mode) bound

private theorem in_range (ty : local_type F i = some c) : i < F.locals.length := by
  apply Nat.lt_of_not_le
  intro h
  simp [local_type, List.getElem?_eq_none h] at ty

theorem write_ready {v : Value} (ty : local_type F i = some c)
    (hv : HasType D c v) (ready : Ready F init l)
    : Ready F (set init i) (Denotation.update l i v) := by
  intro j d tj hj
  by_cases h : j = i
  · subst j
    cases Option.some.inj (ty.symm.trans tj)
    exact ⟨v, by simp [Denotation.update, eqb, Nat.beq_refl], hv⟩
  · have ne : eqb j i = false := by simp [eqb, Bool.eq_false_iff, Nat.beq_eq, h]
    simp only [Denotation.update, ne, Bool.cond_false]
    exact ready j d tj (by simpa [set, h] using hj)

private theorem write_empty {v : Value} (empty : EmptyAt init l)
    : EmptyAt (set init i) (Denotation.update l i v) := by
  intro j hj
  have h : j ≠ i := by rintro rfl; simp [set] at hj
  have ne : eqb j i = false := by simp [eqb, Bool.eq_false_iff, Nat.beq_eq, h]
  simp only [Denotation.update, ne, Bool.cond_false]
  exact empty j (by simpa [set, h] using hj)

theorem write_ok {v : Value} (ty : local_type F i = some c) (hv : HasType D c v)
    : write (context_for F) F.locals l i v = some (Denotation.update l i v) := by
  obtain ⟨t, slot, concreteTy⟩ := Option.bind_eq_some_iff.mp ty
  change concrete (context_for F) t = some c at concreteTy
  obtain ⟨layout, bytes, enc⟩ := hv
  simp only [write, slot, Language.bind, only_if, has_type, type_layout, concreteTy]
  change (layout_of D c) = _ at layout
  change (cond (is_some (Language.bind (layout_of D c) _)) _ _) = _
  rw [layout, Language.bind, enc]
  rfl

theorem encoded_field {fields : List Field} {vs : Values} {bytes : Bytes}
    {part : Field} (get : fields[i]? = some part)
    (enc : encode_fields 0 fields vs = some bytes)
    : ∃ v,
        (from_values vs)[i]? = some v ∧ ∃ data, part.layout.encode 0 v = some data := by
  induction fields generalizing vs i bytes with
  | nil => simp at get
  | cons first rest ih =>
      cases vs with
      | no_values => contradiction
      | next_value v vs =>
          rw [encode_fields] at enc
          obtain ⟨data, head, tail⟩ := Option.bind_eq_some_iff.mp enc
          obtain ⟨other, body, _⟩ := Option.bind_eq_some_iff.mp tail
          cases i with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at get
              subst part
              exact ⟨v, rfl, data, by simpa using head⟩
          | succ j => exact ih (i := j) get body

theorem field_value {parent : Concrete} {v : Value}
    (shape : FieldType D parent i c) (typed : HasType D parent v)
    : ∃ fields w,
        v = .aggregate parent 0 fields
        ∧ (from_values fields)[i]? = some w
        ∧ HasType D c w := by
  obtain ⟨sh, fs, part, layout, one, get, child⟩ := shape
  obtain ⟨_, bytes, enc⟩ := typed
  simp only [layout_for, layout, Option.getD_some, aggregate_layout] at enc
  cases v <;> try contradiction
  case aggregate own variant vs =>
    by_cases eq : own = parent
    · subst own
      simp only [same_type, decide_true, Bool.cond_true, encode_variant, one] at enc
      obtain ⟨fields, hit, more⟩ := Option.bind_eq_some_iff.mp enc
      obtain ⟨data, good, _⟩ := Option.bind_eq_some_iff.mp more
      cases variant with
      | zero =>
          cases Option.some.inj hit
          obtain ⟨w, idx, encoded⟩ := encoded_field get good
          refine ⟨vs, w, rfl, idx, ?_⟩
          simpa [HasType, HasLayout, layout_for, child] using encoded
      | succ _ => simp at hit
    · simp [same_type, eq] at enc

private theorem input {rv event} (h : Input F c rv event) (ready : Ready F init l)
    (xs : Traces)
    : ((Initialized F init (before event xs) ↔ Initialized F init xs)
        ∧ ∃ v, HasType D c v ∧ evaluate (context_for F) l rv = gives v)
      ∨ (¬ Initialized F init (before event xs)
          ∧ (EmptyAt init l → evaluate (context_for F) l rv = none)) := by
  cases h with
  | constant val typed =>
      exact .inl ⟨Iff.rfl, _, typed, by simp [evaluate, Denotation.read, val]⟩
  | @read j a ty mode =>
      rw [on_read mode (in_range ty)]
      cases e : init j with
      | false =>
          exact .inr ⟨fun h => Bool.noConfusion h.1, fun empty => by simp [evaluate, Denotation.read, empty j e]⟩
      | true =>
          obtain ⟨v, val, typed⟩ := ready j c ty e
          exact .inl
            ⟨and_iff_right rfl, v, typed, by simp [evaluate, Denotation.read, val]⟩
  | @field j a parent n ty shape mode =>
      rw [on_read mode (in_range ty)]
      cases e : init j with
      | false =>
          exact .inr ⟨fun h => Bool.noConfusion h.1, fun empty => by simp [evaluate, Denotation.read, empty j e, Language.bind]⟩
      | true =>
          obtain ⟨v, val, typed⟩ := ready j parent ty e
          obtain ⟨fields, w, rfl, get, hw⟩ := field_value shape typed
          refine .inl ⟨and_iff_right rfl, w, hw, ?_⟩
          simp [evaluate, Denotation.read, val, Language.bind, eqb, get]

section
open Rattle.Trees
variable {A B : Type} {t : Code A} {k : A → Code B}

private theorem root_fault (h : t.raw.out.1 = .fault) : root t = .fault := by
  unfold root
  generalize t.raw.out = p at *
  rcases p with ⟨s, f⟩
  change s = _ at h
  cases h
  rfl

private theorem bind_fault (h : t.raw.out.1 = .fault) : (t >>= k).raw.out.1 = .fault := by
  change (Encoding.split (grow_bind k (.inl t))).1 = _
  rw [grow_bind, root_fault h]
  rfl

private theorem bind_ret {a : A} (h : t.raw.out.1 = .ret a)
    : (t >>= k).raw.out.1 = (k a).raw.out.1 := by
  rw [Proofs.bind_return h]

end

private theorem operand {src : Operand} {v : Option Value}
    (h : evaluate (context_for F) l (.operand src) = v.bind gives)
    : Denotation.read (context_for F) l src = v := by
  rw [evaluate] at h
  cases e : Denotation.read (context_for F) l src <;> cases v <;>
    simp_all [gives]

private theorem run_input {rv event v} (source : Input F c rv event)
    (h : evaluate (context_for F) l rv = gives v)
    : (run_rvalue (context_for F).declarations.target rv
        (evaluate (context_for F) l rv)).raw.out.1
      = .ret v := by
  rw [h]
  cases source <;> rfl

private theorem bad_input {rv event} (source : Input F c rv event)
    (h : evaluate (context_for F) l rv = none)
    : (run_rvalue (context_for F).declarations.target rv
        (evaluate (context_for F) l rv)).raw.out.1
      = .fault := by
  rw [h]
  cases source <;> rfl

private theorem execution {b : Body} (body : TypedTransfers F b xs)
    (ready : Ready F init l)
    : let code := run_body (context_for F) F.locals b l
      (Initialized F init xs
        → ∃ v, HasType D F.result v ∧ code.raw.out.1 = .ret (.returning v))
      ∧ (EmptyAt init l → ¬ Initialized F init xs → code.raw.out.1 = .fault) := by
  induction body generalizing l init with
  | @ret src event source =>
      have done : Initialized F init (fun _ => []) := by
        intro i _
        cases init i <;> rfl
      dsimp only
      rcases input source ready (fun _ => []) with ⟨iff, v, hv, val⟩ | ⟨bad, fault⟩
      · refine ⟨fun _ => ⟨v, hv, ?_⟩, fun _ no => (no (iff.mpr done)).elim⟩
        simp only [run_body, run_statement, late_method, is_some, reserving,
          operand (v := some v) val]
        rfl
      · refine ⟨fun ok => (bad ok).elim, fun empty _ => ?_⟩
        simp only [run_body, run_statement, late_method, is_some, reserving,
          operand (v := none) (fault empty)]
        rfl
  | @assign i c rv event b rest ty source _ ih =>
      dsimp only
      have early : late_method (.assign i rv) = none := by cases source <;> rfl
      rcases input source ready (before (some (i, ⟨[], .write⟩)) rest) with
        ⟨iff, v, hv, val⟩ | ⟨bad, fault⟩
      · have written : (run_statement (context_for F) F.locals (.assign i rv) l).raw.out.1 =
            .ret (.normally (Denotation.update l i v)) := by
          rw [run_statement, bind_ret (run_input source val)]
          simp only [finish_with, write_ok ty hv, Language.bind]
          rfl
        rw [iff, on_write, run_body]
        simp only [early, is_some, reserving, bind_ret written, and_then]
        have next := ih (write_ready ty hv ready)
        exact ⟨next.1, fun empty => next.2 (write_empty empty)⟩
      · refine ⟨fun ok => (bad ok).elim, fun empty _ => ?_⟩
        simp only [run_body, early, is_some, reserving, run_statement]
        exact bind_fault (bind_fault (bad_input source (fault empty)))

variable {R : Resources.{u}} {S : Setting R} {Z : Scene D S}
  {laws : HolderLaws Z} {s : Checker.State} {around : Around}
  {goal : Ends → Models → Prop}
  {f : Language.Function} {desc : Describes Use} {perms : Local → Path → Permissions}

def parameters (f : Language.Function) (i : Local) :=
  decide (i < f.parameters.length)

theorem at_entry (entry : FrameMatches Z s around f) {W : World S}
    (hw : Holds laws s around W) (knows : Knows D W.assigned l)
    : Ready Z.typing.frame (parameters f) l := by
  intro i c ty hi
  obtain ⟨bound, has, same⟩ := entry.parameters i (of_decide_eq_true hi)
  let seat := (hw i bound).seat
  obtain ⟨val, typed⟩ := knows.each i _ (seat.local has)
  rw [Option.some.inj (ty.symm.trans (same seat.value))]
  exact ⟨_, val, typed⟩

theorem covered_locals (locals : F.locals = local_types f)
    (seen
      : ∀ j, f.parameters.length ≤ j → j < (local_types f).length → desc f.body j (xs j))
    (covered : Coverage.Covered (some f) desc perms)
    : Initialized F (parameters f) xs := by
  obtain ⟨_,eq,ok⟩ := covered
  cases Option.some.inj eq
  intro j hj
  rw [locals] at hj
  by_cases param : j < f.parameters.length
  · simp [fromEntry,parameters,param]
  have accepts := (ok j hj).2 _ (seen j (Nat.le_of_not_gt param) hj)
  unfold Borrow.Places.AcceptsFrom at accepts
  unfold parameters
  generalize fromEntry (decide (j < f.parameters.length)) _ = x at accepts ⊢
  cases x with
  | none => exact False.elim accepts
  | some => rfl

theorem covered_init (locals : F.locals = local_types f)
    (seen : ∀ j, j < (local_types f).length → desc f.body j (xs j))
    (covered : Coverage.Covered (some f) desc perms)
    : Initialized F (parameters f) xs :=
  covered_locals locals (fun j _ => seen j) covered

theorem first_read {p : Path} (ty : local_type F i = some c)
    (h : Initialized F init (before (some (i, ⟨p, .copy⟩)) xs))
    : init i = true :=
  ((on_read (.inl rfl) (in_range ty)).mp h).1

theorem eval_operand {src event} (h : Input F c (.operand src) event)
    (ready : Ready F init l) (ok : Initialized F init (before event xs))
    : Initialized F init xs
      ∧ ∃ v, HasType D c v ∧ Denotation.read (context_for F) l src = some v := by
  rcases input h ready xs with ⟨iff,v,ty,eq⟩ | ⟨bad,_⟩
  · exact ⟨iff.mp ok,v,ty,operand (v := some v) eq⟩
  exact False.elim (bad ok)

theorem run_assign {rv event} (dest : local_type F i = some c) (src : Input F c rv event)
    (ready : Ready F init l)
    (ok : Initialized F init (before event (before (some (i, ⟨[], .write⟩)) xs)))
    : Initialized F (set init i) xs
      ∧ ∃ v,
          HasType D c v
          ∧ (run_statement (context_for F) F.locals (.assign i rv) l).raw.out.1
            = .ret (.normally (Denotation.update l i v)) := by
  rcases input src ready (before (some (i, ⟨[], .write⟩)) xs) with
    ⟨iff, v, hv, val⟩ | ⟨bad, _⟩
  · refine ⟨on_write.mp (iff.mp ok),v,hv,?_⟩
    rw [run_statement, bind_ret (run_input src val)]
    simp only [finish_with, write_ok dest hv, Language.bind]
    rfl
  exact False.elim (bad ok)

theorem run_transfers {b : Body} (body : TypedTransfers F b xs)
    (ready : Ready F init l) (ok : Initialized F init xs)
    : ∃ v,
        HasType D F.result v
        ∧ (run_body (context_for F) F.locals b l).raw.out.1 = .ret (.returning v) :=
  (execution body ready).1 ok

/-- A faulting first read contradicts safety at a possible entry.
    This direction uses no postcondition entailment. -/
theorem initialized_of_safe (frame : FrameMatches Z s around f)
    (body : TypedTransfers Z.typing.frame f.body xs)
    (real : Realized laws s around goal f)
    (safe : Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function)))
    : Initialized Z.typing.frame (parameters f) xs := by
  obtain ⟨W, l, ended, ⟨hw⟩, hg, start, knows, empty, possible⟩ := real
  have no_fault := (safe_iff.mp safe W hw hg ended start l knows trivial).no_immediate_fault possible
  have missing : EmptyAt (parameters f) l := by
    intro i e
    exact empty i (Nat.le_of_not_gt (of_decide_eq_false e))
  apply Classical.byContradiction
  intro missingRead
  have fault := (execution body (at_entry frame hw knows)).2 missing missingRead
  apply no_fault
  exact root_fault
    (bind_fault (k := resume Z.typing.frame (Stack.in_function (R := R))) fault)

theorem safe_of_initialized (entry : Entry laws s around goal f)
    (body : TypedTransfers Z.typing.frame f.body xs)
    (init : Initialized Z.typing.frame (parameters f) xs)
    : Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function)) := by
  apply safe_iff.mpr
  intro W hw hg ended _ l knows _
  obtain ⟨v, ty, ret⟩ := (execution body (at_entry entry.toFrameMatches hw knows)).1 init
  apply Triple.of_ret (a := Flow.returning v)
  · exact (bind_ret (k := resume Z.typing.frame (Stack.in_function (R := R))) ret).trans rfl
  · exact fun view r pre => ⟨ty, entry.post W hw hg ended v ty view r pre⟩

/-- The exact part of the access discipline visible in local execution. -/
theorem transfer_initialization
    : Entry laws s around goal f
      → TypedTransfers Z.typing.frame f.body xs
      → Realized laws s around goal f
      → (Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function))
          ↔ ∀ i,
              i < (local_types f).length
              → (fromEntry (decide (i < f.parameters.length)) (xs i)).isSome = true) := by
  intro entry body real
  rw [← entry.locals]
  exact ⟨initialized_of_safe entry.toFrameMatches body real, safe_of_initialized entry body⟩

/-- Construct a derivation at the actual MIR position for every checker world.
    The forward implication needs coverage of the actual trace. Extra
    conservative paths in the source evidence are harmless. -/
theorem transfer_safety
    : Entry laws s around goal f
      → TypedTransfers Z.typing.frame f.body xs
      → (∀ i, i < (local_types f).length → desc f.body i (xs i))
      → Covered (some f) desc perms
      → Safe laws s around goal
          (.about .to_go_on (.before_body f.body .in_function)) := by
  rintro entry body describes ⟨g, eq, covered⟩
  cases Option.some.inj eq
  apply safe_of_initialized entry body
  intro i hi
  rw [entry.locals] at hi
  exact ((access_conditions body i _ _).mp ((covered i hi).2 _ (describes i hi))).1

/-- Exact comparison at the entry to a typed straight-line body.
    With exact source traces and a possible entry, the extra Rust conditions
    are permissions and non-overlap with prior moves since the last write. -/
theorem transfer_equivalence
    : Entry laws s around goal f
      → TypedTransfers Z.typing.frame f.body xs
      → (∀ i, i < (local_types f).length → ∀ uses, desc f.body i uses ↔ uses = xs i)
      → Realized laws s around goal f
      → (Covered (some f) desc perms
          ↔ Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function))
            ∧ ∀ i,
                i < (local_types f).length
                → Permitted (perms i) (decide (i < f.parameters.length)) (xs i)
                  ∧ NoReuse [] (xs i)) := by
  intro entry body describes real
  have covers := fun i hi => (describes i hi _).mpr rfl
  constructor
  · intro covered
    refine ⟨transfer_safety entry body covers covered, ?_⟩
    obtain ⟨g, eq, checked⟩ := covered
    cases Option.some.inj eq
    exact fun i hi => ((access_conditions body i _ _).mp
      ((checked i hi).2 _ (covers i hi))).2
  · rintro ⟨safe, extra⟩
    have init := (transfer_initialization entry body real).mp safe
    refine ⟨f, rfl, ?_⟩
    intro i hi
    refine ⟨⟨_, covers i hi⟩, ?_⟩
    intro ys hy
    rw [(describes i hi ys).mp hy]
    exact (access_conditions body i _ _).mpr
      ⟨init i hi, extra i hi⟩

end Rust.Transfers
