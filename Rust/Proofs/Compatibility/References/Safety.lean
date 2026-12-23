-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rust.Proofs.Compatibility.References.Spec
public import Rust.Proofs.Compatibility.References.Through

import Rattle.Logic.Typing.Holders.Stored

@[expose] public section
namespace Rust.References
open Rust.Coverage
open Rust.Borrow.Places (fromEntry)

open Rattle Rattle.Language Rattle.Triples Rattle.Triples.State Rattle.Assertions
  Rattle.Ownership
open Rattle.Typing Rattle.Checker Rattle.Sep.Statements
open Rust.Borrow (Describes Permissions)
open Rust.Borrow.Places (Use Path)
open Rust.Transfers

variable {C : Type} {D : Declarations} {S : Setting (space C)}
  {Z : Scene D S} {laws : HolderLaws Z} {s : Checker.State} {around : Around}
  {f : Language.Function} {W : Checker.World S} {l : Denotation.Locals}
  {c : Concrete} {i : Local} {exclusive : Bool}

-- Remove exactly one binding from the separating product. Other lookups
-- are unchanged, even when the variable list includes shadowed bindings.
private theorem separate {h : Holding S} {vs : Variables S} (E : Atoms)
    (get : variable_in S vs i = some h)
    : ∃ rest,
        variables S E vs = held_variable S E outermost h ∗ variables S E rest
        ∧ ∀ j, j ≠ i → variable_in S rest j = variable_in S vs j := by
  obtain ⟨a,b,rfl,fresh⟩ := List.lookup_eq_some_iff.mp get
  clear get fresh
  refine ⟨a ++ b,?_,?_⟩
  · induction a with
    | nil => rfl
    | cons x xs ih =>
        rw [List.cons_append,List.cons_append,variables,variables,ih]
        ac_rfl
  · intro j ne
    simp [variable_in,List.lookup_append,List.lookup_cons,
      show (j == i) = false from beq_eq_false_iff_ne.mpr ne]

private theorem open_binding {P : Value → Pred C} (rules : Holders.Rules S)
    (typed : FrameMatches Z s around f) (param : i < f.parameters.length)
    (ref : ReferenceTo Z s i P) (hw : Holds laws s around W)
    (knows : Knows D W.assigned l) (ended : List Nat)
    : let Γ := Checker.context_of Z s around W []
      let E := atoms_of Γ ended
      let σ := with_atoms Γ.live Γ.token
      ∃ v h,
        l i = some v
        ∧ variable_in S W.variables i = some h
        ∧ Steps S E σ (held_variable S E outermost h) (P v) := by
  intro Γ E σ
  obtain ⟨bound,has,_⟩ := typed.parameters i param
  let placed := hw i bound
  let it := (binding_of s.variables i).kind
  let κ := lifetimes_of Z W.atoms it.regions
  let mem := (binding_of s.variables i).is_in_memory
  let slot := around.slots i
  let value := placed.seat.value
  let v := (local_for Z mem slot it.type value).2
  let held := holding_for laws it κ (site_for mem slot value) placed.loans (fun π => W.models π i)
  have get : variable_in S W.variables i = some held := placed.is
  refine ⟨v,held,(knows.each i _ (placed.seat.local has)).1,get,?_⟩
  have own (x : Model) : Entails (held.bare.cell.full x) (P v) := by
    have place : has_places Z.tables mem it.type = true := ref.addressable
    have valid := ref.valid
    dsimp only at valid
    unfold held v
    cases eq : mem with
    | true =>
        rw [eq] at place
        unfold mem at eq
        rw [eq] at valid
        simp only [holding_for, site_for, local_for, bare_for, bare_within, place,
          ↓reduceIte, Certified.bare, Checker.in_memory]
        exact valid κ x slot
    | false =>
        rw [eq] at place
        change (Z.tables.info it.type).has_mir = true at place
        unfold mem at eq
        rw [eq] at valid
        simp only [holding_for, site_for, local_for, bare_for, bare_within, place,
          Bool.false_eq_true, ↓reduceIte, Certified.bare, value_cell]
        exact valid κ x value
  have holder := held.bare.holder
  have start : Entails (held_variable S E outermost held)
      (holding S held.bare.form E outermost placed.seat.case.loans held.value) :=
    discard.then' (Holders.weaken holder (placed.fits E))
  apply Holders.then_step (Holders.pure_step start)
  have use : σ.lifetime ⊑ held.lifetime := ref.lifetime W.atoms
  apply Holders.finish (Holders.rejoin rules holder use (ref.free _ placed.seat.listed))
  rintro view bank ⟨m, both⟩
  exact own m view bank (discard _ _ both)

private theorem collect {roots : List Local} {E : Atoms} {σ : Token}
    {vs : Variables S} {values : Local → Value} {P : Local → Value → Pred C}
    (distinct : roots.Nodup)
    (each
      : ∀ i ∈ roots,
          ∃ h,
            variable_in S vs i = some h
            ∧ Steps S E σ (held_variable S E outermost h) (P i (values i)))
    : Steps S E σ (variables S E vs) (supplied P values roots) := by
  induction roots generalizing vs with
  | nil => exact Holders.pure_step Holders.forget
  | cons i rest ih =>
      obtain ⟨h,get,step⟩ := each i (.head _)
      obtain ⟨others,eq,keep⟩ := separate E get
      rw [eq,supplied]
      apply Holders.on_each step
      apply ih distinct.tail
      intro j mem
      obtain ⟨h',get',step'⟩ := each j (.tail _ mem)
      have ne : j ≠ i := by rintro rfl; exact (List.nodup_cons.mp distinct).1 mem
      exact ⟨h',(keep j ne).trans get',step'⟩

-- Run the holder's ghost steps before the program performs its first
-- operation. All other threads, the mint and the machine are framed out.
private theorem ghost {E : Atoms} {σ : Token} {P Q F T : Pred C}
    (world : S.logic.world = S.world) (step : Steps S E σ P Q)
    (finish : Entails (Q ∗ F) T)
    : Entails (tools S E σ ∗ P ∗ F) (ghostly S.logic T) := by
  intro v r before v' more mint both jm hm w n u larger sys total js state
  have stock := (tools S E σ ∗ P ∗ F).mono (fun k h => larger k (more k h)) ((space C).right_unit _) before
  have all : ((tools S E σ ∗ P ∗ F) ∗ S.logic.mint ∗ everything S.logic w n).holds u total := by
    obtain ⟨extra,pair,together⟩ := (space C).assoc jm js
    exact ⟨r,extra,together,stock,mint,sys,pair,S.logic.mint.mono larger ((space C).right_unit _) hm,state⟩
  unfold everything at *
  rw [world] at all ⊢
  have keep := upd_frame (F := F ∗ S.logic.mint ∗ S.logic.outer ∗ S.logic.machine_state w n) step
  have next := upd_then keep (preserve (Holders.same (show _ =
      ((S.world ∗ S.logic.outer) ∗ S.logic.machine_state w n) ∗ S.logic.mint ∗ (Q ∗ F) ∗ tools S E σ
      from by ac_rfl)))
  refine upd_then next (preserve (frame (entails_refl _)
    (frame (entails_refl _) (discard.then' finish)))) u total ?_
  exact Holders.same (show (tools S E σ ∗ P ∗ F) ∗ S.logic.mint ∗
    (S.world ∗ S.logic.outer) ∗ S.logic.machine_state w n = _ from by ac_rfl) u total all

private theorem right {P Q : Pred C} : Entails (P ∗ Q) Q := by
  rw [sep_comm]
  exact discard

private theorem start {Γ : Typing.Context S} {X : Typing D (space C)}
    {ended : List Nat} {P : Pred C}
    (world : S.logic.world = S.world)
    (step
      : Steps S (atoms_of Γ ended) (with_atoms Γ.live Γ.token)
          (variables S (atoms_of Γ ended) Γ.variables) P)
    {t : Code Denotation.Flow} {Q : Denotation.Flow → Pred C}
    (run : Triple S.logic (activation S X).claim (P ∗ X.carried) t Q)
    : Triple S.logic (activation S X).claim (held (hypotheses X Γ ended)) t Q := by
  constructor
  apply Leads.by_way_of (K := at_tree t (P ∗ X.carried))
  · apply Leads.by_ghost
    rintro _ v r ⟨rfl, pre⟩
    have move := ghost (F := X.carried) world step
      (T := at_tree t (P ∗ X.carried) t) (fun _ _ h => ⟨rfl,h⟩)
    apply move v r
    simp only [hypotheses,held] at pre
    exact frame (entails_refl _) (frame (entails_refl _)
      (right.then' (right.then' discard))) v r pre
  · exact run.leads

section
variable {interpret : C → Pred C} {m : RunClaims} {contracts : Contracts C}
  {Z' : Scene D (Stored.setting interpret D m contracts)} {laws' : HolderLaws Z'}
  {goal : Ends → Models → Prop} {xs : Traces} {desc : Describes Use}
  {perms : Local → Path → Permissions}

/-- Recover the assertion of each selected parameter at the actual
    register value, including aggregate-valued parameters. -/
theorem prepare_values {Q : Local → Value → Pred C} {taken : List Local}
    (entry : FrameMatches Z' s around f) (distinct : taken.Nodup)
    (bound : ∀ i ∈ taken, i < f.parameters.length)
    (holders : ∀ i ∈ taken, ReferenceTo Z' s i (Q i))
    {W : Checker.World (Stored.setting interpret D m contracts)}
    (hw : Holds laws' s around W) (knows : Knows D W.assigned l) (ended : List Nat)
    : let S := Stored.setting interpret D m contracts
      let X := activation S Z'.typing
      ∃ values : Local → Value,
        (∀ i ∈ taken, l i = some (values i))
        ∧ ∀ (t : Code Denotation.Flow) post,
            Triple S.logic X.claim (supplied Q values taken ∗ Z'.typing.carried) t post
            → Triple S.logic X.claim
                (held (hypotheses Z'.typing (Checker.context_of Z' s around W []) ended))
                t post := by
  intro S X
  let values := fun i => (l i).getD (.bool false)
  have opened (i : Local) (mem : i ∈ taken) := open_binding
    (Holders.Stored.loan_rules interpret D m contracts).toRules entry (bound i mem)
    (holders i mem) hw knows ended
  refine ⟨values,?_,fun _ _ => ?_⟩
  · intro i h
    obtain ⟨v,_,read,_⟩ := opened i h
    simp [values,read]
  apply start (Γ := Checker.context_of Z' s around W []) (X := Z'.typing) rfl
  apply collect distinct
  intro i mem
  obtain ⟨v,h,read,get,step⟩ := opened i mem
  exact ⟨h,get,by simpa only [values,read,Option.getD_some] using step⟩

/-- Rejoin each distinct incoming holder once and keep their product
    around the body. A reborrow never contributes a second copy. -/
theorem prepare_registers {P : Local → Value → Pred C} {roots : List Local}
    (entry : FrameMatches Z' s around f) (distinct : roots.Nodup)
    (params
      : ∀ i ∈ roots,
          i < f.parameters.length
          ∧ local_type Z'.typing.frame i = some (.scalar .non_null))
    (refs : ∀ i ∈ roots, ReferenceTo Z' s i (P i))
    {W : Checker.World (Stored.setting interpret D m contracts)}
    (hw : Holds laws' s around W) (knows : Knows D W.assigned l) (ended : List Nat)
    : let S := Stored.setting interpret D m contracts
      let X := activation S Z'.typing
      ∃ base : Local → Pointer,
        (∀ i ∈ roots, l i = some (.ptr (base i)))
        ∧ (∀ i ∈ roots, HasType D (.scalar .non_null) (.ptr (base i)))
        ∧ ∀ (t : Code Denotation.Flow) Q,
            Triple S.logic X.claim (bundle P base roots ∗ Z'.typing.carried) t Q
            → Triple S.logic X.claim
                (held (hypotheses Z'.typing (Checker.context_of Z' s around W []) ended))
                t Q := by
  intro S X
  let base : Local → Pointer := fun i => match l i with
    | some (.ptr p) => p
    | _ => ⟨0,.no_provenance⟩
  have pointers (i) (mem : i ∈ roots) :
      l i = some (.ptr (base i)) ∧ HasType D (.scalar .non_null) (.ptr (base i)) := by
    obtain ⟨bound,ty⟩ := params i mem
    obtain ⟨v,get,typed⟩ := at_entry entry hw knows i _ ty (decide_eq_true bound)
    obtain ⟨p,rfl⟩ := pointer_of_non_null typed
    simpa [base,get] using And.intro get typed
  refine ⟨base,fun i h => (pointers i h).1,fun i h => (pointers i h).2,fun _ _ => ?_⟩
  obtain ⟨values,reads,run⟩ := prepare_values entry distinct
    (fun i h => (params i h).1) refs hw knows ended
  intro triple
  apply run
  have eq : ∀ i ∈ roots, values i = .ptr (base i) :=
    fun i h => Option.some.inj ((reads i h).symm.trans (pointers i h).1)
  suffices same : supplied P values roots = bundle P base roots by
    rw [same]
    assumption
  clear run reads distinct params refs pointers triple
  induction roots with
  | nil => rfl
  | cons i rest ih =>
      rw [supplied,bundle,eq i (.head _),ih (fun j h => eq j (.tail _ h))]

/-- Use the type-specific holder before entering an arbitrary body,
    including a dispatch loop with effects in different arms. -/
theorem reference_body {P : Value → Pred C}
    (entry : FrameMatches Z' s around f) (param : i < f.parameters.length)
    (source : local_type Z'.typing.frame i = some (.scalar .non_null))
    (ref : ReferenceTo Z' s i P)
    (run
      : ∀ (l : Denotation.Locals) v,
          l i = some v
          → HasType D (.scalar .non_null) v
          → Ready Z'.typing.frame (parameters f) l
          → let S := Stored.setting interpret D m contracts
            Triple S.logic (activation S Z'.typing).claim (P v ∗ Z'.typing.carried)
              (Denotation.run_body (context_for Z'.typing.frame) Z'.typing.frame.locals
                f.body l)
              (post_of (activation S Z'.typing) .in_function))
    : Safe laws' s around goal (.about .to_go_on (.before_body f.body .in_function)) := by
  apply safe_iff.mpr
  intro W hw _ ended _ l knows _
  obtain ⟨base,value,typed,beginRun⟩ :=
    prepare_registers (roots := [i]) (P := fun _ => P) entry (by simp)
      (by simpa using And.intro param source) (by simpa using ref) hw knows ended
  apply beginRun
  rw [bundle,bundle,sep_emp]
  apply Proofs.bind_triple (run l (.ptr (base i)) (value i (.head _))
    (typed i (.head _)) (at_entry entry hw knows))
  intro flow
  exact Triple.ret (entails_refl _)

/-- For an independent derivation, it suffices that the registers are
    initialized. The reference contract still has to supply all bytes. -/
theorem initialized_safety {P : Value → Pred C}
    : FrameMatches Z' s around f
      → i < f.parameters.length
      → Rattle.Sep.Statements.local_type Z'.typing.frame i = some (.scalar .non_null)
      → Rust.References.ReferenceTo Z' s i P
      → Rust.References.Using Z' P [i] f.body xs
      → (∀ j,
          j < Z'.typing.frame.locals.length
          → (fromEntry (decide (j < f.parameters.length)) (xs j)).isSome = true)
      → Safe laws' s around goal
          (.about .to_go_on (.before_body f.body .in_function)) := by
  intro entry param source ref body ok
  apply reference_body entry param source ref
  intro l v value typed ready
  have hi : parameters f i = true := decide_eq_true param
  have same : ∀ j ∈ [i], parameters f j = true ∧ l j = some v := by
    intro j h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨hi,value⟩
  exact through_body (m := m) rfl body typed same ready ok

/-- One referent supplies reads, reborrows and, with full ownership, stores.
    In-memory bindings use the place interpretation at their stack slot. -/
theorem projected_safety {P : Value → Pred C}
    : FrameMatches Z' s around f
      → i < f.parameters.length
      → Rattle.Sep.Statements.local_type Z'.typing.frame i = some (.scalar .non_null)
      → Rust.References.ReferenceTo Z' s i P
      → Rust.References.Using Z' P [i] f.body xs
      → (∀ j, j < (local_types f).length → desc f.body j (xs j))
      → Covered (some f) desc perms
      → Safe laws' s around goal
          (.about .to_go_on (.before_body f.body .in_function)) := by
  intro entry param source ref body seen covered
  exact initialized_safety entry param source ref body (covered_init entry.locals seen covered)

theorem through_safety
    : FrameMatches Z' s around f
      → i < f.parameters.length
      → Rattle.Sep.Statements.local_type Z'.typing.frame i = some (.scalar .non_null)
      → Rust.References.ReferenceTo Z' s i (Referent C D c exclusive)
      → Rust.References.Using Z' (Referent C D c exclusive) [i] f.body xs
      → (∀ j, j < (local_types f).length → desc f.body j (xs j))
      → Covered (some f) desc perms
      → Safe laws' s around goal (.about .to_go_on (.before_body f.body .in_function)) :=
  projected_safety

/-- Derive the actual checker judgment from type-specific ownership,
    typing of the load and its continuation, and all-local coverage. -/
theorem reference_safety
    : FrameMatches Z' s around f
      → Rust.References.Load Z' s f.body xs
      → (∀ i, i < (local_types f).length → desc f.body i (xs i))
      → Covered (some f) desc perms
      → Safe laws' s around goal
          (.about .to_go_on (.before_body f.body .in_function)) := by
  intro entry load seen covered
  generalize eq : f.body = code at load
  cases load with
  | @deref i j ty c b traces source target layout dest ref body post =>
      have param := first_read source (covered_init entry.locals seen covered)
      rw [← eq]
      apply through_safety entry (of_decide_eq_true param) source ref _ seen covered
      rw [eq]
      exact .read (i := i) (.head _) (.base target) .whole layout dest (.finish body post)

end
end Rust.References
