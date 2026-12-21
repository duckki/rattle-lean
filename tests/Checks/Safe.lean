-- Reference: rattle/logic/checker/src/Invariant.antt
-- Reference: rattle/logic/typing/src/Context/Reserves.antt
import Rattle

namespace Tests.Safe
open Rattle Rattle.Assertions Rattle.Checker Rattle.Language Rattle.Ownership
open Rattle.Sep.Statements Rattle.Triples Rattle.Typing

-- Context/Reserves.antt increments the count once for each guard
-- containing the key, including guards that list a key more than once.
example (guard : List Key) (rest : List (List Key)) (k : Key)
    : (tally (guard :: rest)).of_key k
      = if has_key guard k then (tally rest).of_key k + 1 else (tally rest).of_key k :=
  rfl

-- A node can pass loans_fit while introducing a guard. The exact-mark
-- check in FitsByComputing rules out this join.
private def guardedLoan := with_marks {marks clean with exact := ⟨false,some [9]⟩} clean

example : loans_fit clean guardedLoan = true := rfl

example (E : Atoms) : ¬ Fits E clean E guardedLoan := by
  intro h
  have clash : (none : Option (List Key)) = some [9] := (h.at_path []).guard
  contradiction

-- A one-element algebra for testing the judgment on a Boolean local.
-- This instance has no contracts, memory ownership or external services.
private def R : Resources where
  Carrier := Unit
  unit := ()
  join _ _ _ := True
  unique := fun _ _ => rfl
  comm := fun _ => trivial
  assoc := fun _ _ => ⟨(),trivial,trivial⟩
  right_unit _ := trivial
  core _ := ⟨(),trivial,⟨(),trivial⟩,fun _ _ _ => ⟨(),trivial⟩⟩

private def logic : Logic R where
  target := x86_64
  world := emp
  outer := emp
  objective := fun _ _ _ => id
  Ghost _ := Empty
  fold _ _ := partial_fold
  pre _ _ _ := never
  post _ _ _ _ := never
  system_calls _ := none
  program_fold := partial_fold
  may_hang _ := false
  sets_back _ := false
  Final _ _ := False
  machine_state _ _ := emp
  mint := emp
  obligations _ _ := never
  posted _ _ := never
  gone _ := never
  horizon _ := never
  leaving _ := never
  all_joined := never
  has_retired _ := never
  ticket _ _ _ := never
  thread_start _ := never
  vacant_stake _ := never
  enrolled _ := never

private def S : Setting R where
  logic := logic
  atom_alive _ _ := never
  dead _ := never
  observed f := given (f (fun _ => .number 0)) emp
  lender _ _ P := P
  eventually _ _ P := P
  world := emp
  stack_allocation _ _ := never

private theorem loanRules : Holders.LoanRules S where
  always h _ _ _ := ⟨h _,trivial⟩
  copy _ _ _ h := ⟨(),(),trivial,h,h⟩
  both := by
    rintro _ _ _ f _ _ ⟨_,_,_,⟨p,_⟩,⟨q,_⟩⟩
    exact ⟨f _ p q,trivial⟩
  already := entails_refl _
  later h := h
  waits _ := entails_refl _
  reclaim _ _ := Holders.pure_step (entails_refl _)
  merge := by rintro _ _ _ _ ⟨_,_,_,bad,_⟩; cases bad
  expire := Holders.pure_step (by rintro _ _ ⟨_,_,_,bad,_⟩; cases bad)
  promise := Holders.pure_step (by rintro _ _ bad; cases bad)

private def D : Declarations :=
  ⟨x86_64, ⟨1⟩, fun _ => none, fun _ => none, 0, fun _ => none⟩

private def frame : Frame D where
  valid := ⟨⟨3,rfl⟩,⟨4,rfl⟩,⟨3,rfl⟩,⟨12,rfl⟩,by decide,by decide⟩
  known := ⟨D.types,D.impls,fun _ _ => id,fun _ _ => id,0,Nat.zero_le _⟩
  environment := []
  locals := [.bool]
  result := .scalar .bool

private def token : Token := ⟨[], fun _ => entire⟩

private def Z : Scene D S where
  target := rfl
  tables := ⟨fun _ => ⟨true,false,[]⟩, fun _ => some 0, 1, 1, [2], [4], 10, 0⟩
  types _ :=
    {
      concrete := .scalar .bool
      resource := fun _ _ => emp
      own := fun _ _ v => given (v = .bool true) emp
      place := fun _ _ _ => never
      pinned := fun _ _ _ => never
      shared := fun _ _ _ _ => emp
      room := fun _ => emp
      niche_readable := fun _ _ => emp
    }
  typing :=
    {
      frame := frame
      fold := partial_fold
      thread := ⟨0,0,[],.whole,none,[],⟨.unbounded,.unbounded⟩⟩
      carried := emp
      token := token
      returned := emp
      post := fun v => given (v = .bool true) emp
    }
  parameters _ := [100]
  fixed_atoms _ := 200
  token := token
  others := []
  frame _ _ := none
  stack := .in_function

private def types := Planting.Descriptions.undivided R

private theorem checked : Planting.Checked Z types :=
  Planting.undivided_checked Z
    (fun _ _ _ =>
      ⟨
        fun _ => Holders.forget,
        fun _ => .inl (fun _ _ _ _ => ⟨(),(),trivial,trivial,trivial⟩)
      ⟩)
    (fun _ _ _ => ⟨fun _ => Holders.forget,fun _ => .inl (fun _ => entails_refl _)⟩)

private def laws := Planting.holder_laws Z types loanRules checked

-- A small reference model exercises the recursive proof itself. A
-- ticket remembers the original token, and the address has no bytes.
section References
open Rattle.Checker.Planting Rattle.Typing.Holders

private def isRef (m : Model) : Assertion R :=
  given (∃ a x, m = mut_model a x) emp

private def protocol : Protocol R where
  parked _ z P := given (z.access.lifetime = []) P
  ticket _ a _ _ σ τ _ := given (a.lifetime = [] ∧ τ = σ) emp

private def referenceTypes : Descriptions R :=
  {
    types with
      kind := fun t => if t = 0 then .mut ⟨1,[]⟩ else .whole
      stored := fun _ _ _ _ => ⟨emp,fun _ => emp⟩
      protocol := fun _ _ _ => protocol
  }

private def refScene : Scene D S :=
  {
    Z with
      types :=
        fun t =>
          {
            Z.types t with
              own := fun _ m _ => if t = 0 then isRef m else emp
              place := fun _ m _ => if t = 0 then isRef m else emp
          }
  }

private def borrow (κ : Regions) (p : Pointer) : Borrowing R :=
  ⟨
    κ 0,
    isRef,
    fun _ _ => emp,
    in_memory (refScene.types 1) (fun _ => []) p,
    protocol.parked,
    protocol.ticket
  ⟩

-- In the singleton model a nonempty token would require an impossible
-- atom. Halving and restoring tools are therefore exact here.
private theorem half_tools (E : Atoms) (σ : Token)
    : tools S E (halved σ) = tools S E σ := by
  rcases σ with ⟨_|⟨a,as⟩,q⟩
  · rfl
  · apply assertion_eq <;> rintro _ _ ⟨_,_,_,⟨_,_,_,bad,_⟩,_⟩ <;> cases bad

private theorem borrows (κ : Regions) (p : Pointer) : AccessRules (borrow κ p) S where
  begin_borrow := by
    intro E σ _ _ m _ _
    apply pure_step
    rintro _ _ ⟨_,_,_,t,⟨a,x,rfl⟩,_⟩
    rw [← half_tools E σ] at t
    exact ⟨⟨a,[],0⟩,x,rfl,⟨σ,(fun _ h => nomatch h),fun _ => id⟩,
      (),(),trivial,⟨(),(),trivial,t,⟨rfl,rfl⟩,trivial⟩,trivial⟩
  unpark := by
    intro E σ _ _ z _ _ _
    apply pure_step
    rintro _ _ ⟨_,_,_,t,e,h⟩
    rw [← half_tools E σ] at t
    exact ⟨
      ⟨σ,(by rw [e]; exact fun _ h => nomatch h),fun _ => id⟩,
      (),(),
      trivial,
      ⟨(),(),trivial,t,⟨e,rfl⟩,trivial⟩,
      h
    ⟩
  close := by
    intro E σ s a L v x o _
    apply pure_step
    rintro _ _ ⟨_,_,_,⟨_,_,_,t,⟨_,eq⟩,_⟩,_,_,_,_,e⟩
    change o.token = σ at eq
    rw [half_tools,eq] at t
    exact ⟨(),(),trivial,t,(),(),trivial,⟨⟨_,_,rfl⟩,trivial⟩,e⟩
  park := by
    intro E F σ s a L v P o _ _ _
    apply pure_step
    rintro _ _ ⟨_,_,_,⟨_,_,_,t,⟨e,eq⟩,_⟩,h⟩
    change o.token = σ at eq
    rw [half_tools,eq] at t
    exact ⟨(),(),trivial,t,e,h⟩
  later := by
    intro _ z _ _ _ _
    exact ⟨current z (fun _ => .number 0),(),(),trivial,⟨⟨_,_,rfl⟩,trivial⟩,rfl,trivial⟩
  shorten := by
    intros
    apply pure_step
    rintro _ _ ⟨_,_,_,key,_⟩
    exact ⟨(),(),trivial,key,trivial⟩

-- Supply just the laws of the two entries. No depth, loan path, or
-- outlives case split is needed here, even for a stored reference.
private theorem refEntries : Entries refScene referenceTypes := by
  intro t
  refine {
    memory :=
      fun _ _ =>
        ⟨fun _ => forget, fun _ => .inl (fun _ _ _ _ => ⟨(),(),trivial,trivial,trivial⟩)⟩
    pinned := fun _ _ => ⟨fun _ => forget,fun _ => shares_nothing _⟩
    pins := by intro _ e; cases e
    projects := by intro _ e; cases e
    kind := ?_
  }
  cases t with
  | succ => trivial
  | zero =>
      constructor
      · intro κ p
        constructor
        · exact fun _ => shares_nothing _
        · intro m
          apply assertion_eq
          · exact fun _ _ h => ⟨p,(),(),trivial,trivial,h⟩
          · rintro _ _ ⟨_,_,_,_,_,h⟩
            exact h
        · exact fun _ => forget
        · intro _ _ _ _ _
          apply preserve
          rintro _ _ ⟨a,b,j,world,_,_,_,_,_,_,_,_,alive⟩
          exact ⟨a,b,j,world,(),(),trivial,⟨(),(),trivial,trivial,trivial⟩,alive⟩
      · exact fun κ v => borrows κ (pointer_of v)

private def refHolders := holders_of_entries refScene referenceTypes loanRules refEntries

example (ϝ : Lifetime) (depth : Nat) (κ : Regions) (p : Pointer)
    : Holder S ϝ (refHolders.planted ϝ depth 0 κ p).form :=
  (refHolders.planted ϝ depth 0 κ p).holder

end References

private def slot : Pointer := ⟨8,.no_provenance⟩
private def around := unscoped fun _ => slot
private def kind : Kind := ⟨0,[]⟩
private def branch : Checker.Case := ⟨[],[],clean⟩
private def binding : Binding := ⟨kind,false,[branch]⟩
private def state : State := ⟨[],[(0,binding)],[],[],0⟩

private def W : World S where
  atoms := id
  variables :=
    [(
      0,
      holding_for laws kind (lifetimes_of Z id []) (.in_value (.bool true))
        clean (fun _ => .number 1)
    )]
  Facts _ := True
  models _ _ := .number 1
  assigned := [(0,.scalar .bool,.bool true)]

private def holds : Holds laws state around W := by
  intro x h
  cases x with
  | zero =>
      exact ⟨⟨.bool true,branch,List.Mem.head [],fun _ => rfl,
        (fun _ h => nomatch h),clean,(fun _ h => nomatch h)⟩,
        clean,fun E => fits_refl E clean,⟨fun _ => ⟨id,id⟩⟩,rfl⟩
  | succ _ => contradiction

private def goal (_ : Ends) (m : Models) := m 0 = .number 1

private def view : Machine.View := fun _ => false

private theorem both {P Q : Assertion R} (p : P.holds view ()) (q : Q.holds view ())
    : (sep P Q).holds view () :=
  ⟨(),(),trivial,p,q⟩

private theorem possible
    : Possible S.logic
        (held (hypotheses Z.typing (context_of Z state around W []) [])) := by
  have note : IsNote 0 (fun _ => .number 1) :=
    ⟨[],fun _ => .number 1,fun _ => rfl,fun _ _ _ => rfl⟩
  have clean_guard : IsUnguarded clean := by
    constructor
    intro path seen
    clear seen
    induction path with
    | nil => exact ⟨rfl,trivial⟩
    | cons _ _ ih => exact ih
  have ready : (someA fun w => someA (everything logic w)).holds view () :=
    ⟨⟨[], Machine.empty_history, [], []⟩, 0, both (both trivial trivial) trivial⟩
  refine ⟨view, (), both ?_ (both trivial ready)⟩
  -- Tools, variables, operands, facts, thread, others and reserves.
  refine both (both trivial trivial) (both ?_ (both trivial (both ⟨trivial,trivial⟩
    (both trivial (both trivial (both trivial trivial))))))
  -- One local at rest, with a constant model and a note that reads no names.
  refine both (both ?_ ?_) trivial
  · exact ⟨.at_rest (.number 1), both ⟨clean_guard,rfl,trivial⟩ ⟨rfl,trivial⟩⟩
  · exact ⟨fun _ => .number 1, note,
      both ⟨rfl,trivial⟩ ⟨.number 1,both trivial ⟨rfl,trivial⟩⟩⟩

-- Same facts, loans and assignments, different code at the position.
example : Safe laws state around goal (.about (.to_return (.bool true)) .in_function) :=
  safe_return
    fun _ _ _ _ _ _ _ => ⟨(),(),trivial,trivial,(),(),trivial,trivial,rfl,trivial⟩

example
    : Safe laws state around goal
        (.about (.to_run (.return (.constant .bool 1))) .in_function) := by
  apply safe_iff.mpr
  intro _ _ _ _ _ _ _ _
  apply Triple.of_ret (a := Denotation.Flow.returning (.bool true))
  · rfl
  · exact fun _ _ _ =>
      ⟨⟨rfl,_,rfl⟩,(),(),trivial,trivial,(),(),trivial,trivial,rfl,trivial⟩

example : ¬ Safe laws state around goal (.about (.to_run .unreachable) .in_function) := by
  refine not_safe_unreachable (Goal := goal) (l := fun _ => some (.bool true))
    holds (fun _ _ => rfl) ?_ ?_ possible _
  · constructor
    intro x c h
    cases x with
    | zero =>
        change some (.scalar .bool) = some c at h
        cases h
        rfl
    | succ _ => contradiction
  · constructor
    intro x a h
    cases x with
    | zero =>
        change some (Concrete.scalar .bool, Value.bool true) = some a at h
        cases h
        exact ⟨rfl,rfl,_,rfl⟩
    | succ _ => contradiction

example : (lifetimes_of Z id [[0,1,2,3]] 0) = [100,200,3] := by rfl

example : ¬ Within moved_out clean :=
  fun h => by
    have bad := (h.at_path []).1 rfl
    contradiction

example : ¬ FlagsIn Z.tables [] 0 (1,true) :=
  fun h => by
    have bad := h rfl
    contradiction

-- In-memory bindings assign the pointer to the local. Dying regions
-- are excluded before computing how long the holder must be usable.
example : local_for Z true slot 0 (.bool true) = (.scalar .non_null, .ptr slot) := rfl

example
    : entered_positions {Z.tables with info := fun _ => ⟨true,false,[1,2,3,4]⟩}
        ⟨0,[[3],[4],[10],[1,2]]⟩
      = [1,4] :=
  rfl

-- An excluded drop flag has to be clear whenever the tied flag is set.
example
    : ¬ IsTied
          (FlagsIn Z.tables [(1,.scalar .bool,.bool true),(2,.scalar .bool,.bool true)] 0)
          clean ⟨1,[2],clean⟩ := by
  rintro (off | ⟨_,_,excluded⟩)
  · have bad := off rfl
    contradiction
  · have bad := excluded 2 (List.Mem.head []) rfl
    contradiction

private def atoms : Atoms := ⟨[(1,10)], [20], token, 1⟩

example : IsAmong atoms [] [20] := .expired 20 (List.Mem.head []) (fun _ => id)

example : IsSpare atoms [1] (spare_of 1 [1] atoms.live token) := by
  apply IsSpare.current_spare _ rfl
  intro k hk
  simp only [List.mem_singleton] at hk
  subst k
  exact ⟨10,List.Mem.head []⟩

example
    : ¬ Fits atoms (with_marks {marks clean with exact := ⟨false,some [1]⟩} clean)
          atoms clean :=
  fun fits => by
    have bad := (fits.at_path []).guard
    contradiction

-- One guard can mention a key repeatedly but consumes only one share of it.
example : (tally [[1,1],[1,2],[2]]).of_key 1 = 2 := rfl

example : ¬ (reserves S 1 [] token (tally [[],[],[]])).holds view () := by
  rintro ⟨⟨left,eq⟩,_⟩
  change left + 3 = 2 at eq
  omega

end Tests.Safe
