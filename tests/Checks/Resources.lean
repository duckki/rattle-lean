-- Local: Lean regression checks for Rattle resources.
import Rattle

namespace Tests.Resources
open Rattle Rattle.Assertions Rattle.Typing Rattle.Checker Rattle.Language
  Rattle.Ownership
open Rattle.Sep.Statements Rattle.Triples

private def scratchTypes : List Ty :=
  [.non_null,.non_null,.usize,.int .u32,.unit,.raw_pointer,.non_null,.non_null]

private def D : Declarations :=
  ⟨
    x86_64,
    ⟨8⟩,
    fun _ => none,
    fun _ => none,
    0,
    fun _ => none
  ⟩

private def claims : State.RunClaims where
  static_pointer _ := none
  fold := partial_fold
  is_free _ := false
  Allowed events := events = []
  system_calls _ := none
  may_hang _ := false
  sets_back _ := false
  Final how _ := how = .with_result (.bool true)
  joins_all := false
  retires_main := false

-- No client atoms and no external calls.
private def contracts : State.Contracts Empty where
  Ghost _ := Empty
  fold _ z := nomatch z
  pre _ _ z := nomatch z
  post _ _ z := nomatch z

private def S := Stored.setting (C := Empty) Empty.elim D claims contracts
private def token : Token := ⟨[], fun _ => entire⟩

private def frame : Frame D where
  valid := ⟨⟨3,rfl⟩,⟨4,rfl⟩,⟨3,rfl⟩,⟨12,rfl⟩,by decide,by decide⟩
  known := ⟨D.types,D.impls,fun _ _ => id,fun _ _ => id,0,Nat.zero_le _⟩
  environment := []
  locals := [.non_null,.bool,.bool] ++ scratchTypes
  result := .scalar .bool

private def pointer : Pointer := ⟨8,.to_block 0⟩

private def sceneWith (P : Model → Value → State.Pred Empty)
    (Q : Value → State.Pred Empty)
    : Scene D S where
  target := rfl
  tables := ⟨fun _ => ⟨true,false,[]⟩, fun _ => none, 0, 0, [], [], 1, 0⟩
  types _ :=
    {
      concrete := .scalar .non_null
      resource := fun _ _ => never
      own := fun _ => P
      place := fun _ _ _ => never
      pinned := fun _ _ _ => never
      shared := fun _ _ _ _ => emp
      room := fun p => someA fun xs => State.bytes_at Empty .whole p 8 xs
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
      post := Q
    }
  parameters _ := []
  fixed_atoms := id
  token := token
  others := []
  frame _ _ := none
  stack := .in_function

private def rulesFor (P : Model → Value → State.Pred Empty) (Q : Value → State.Pred Empty)
    : HolderLaws (sceneWith P Q) :=
  whole_laws (sceneWith P Q) (fun _ => rfl)
    (fun _ _ _ => ⟨fun _ _ _ h => False.elim h,fun _ _ _ _ h => False.elim h⟩)
    (fun _ _ _ => ⟨fun _ _ _ _ => trivial,fun _ _ _ _ h => False.elim h⟩)

private def nonNull (m : Model) (v : Value) : State.Pred Empty :=
  given (m = .number 8 ∧ v = .ptr pointer) emp

private def returnsTrue (v : Value) : State.Pred Empty := given (v = .bool true) emp

private def Z := sceneWith nonNull returnsTrue
private def laws := rulesFor nonNull returnsTrue

private def around := unscoped fun _ => pointer
private def kind : Kind := ⟨0,[]⟩
private def branch : Checker.Case := ⟨[],[],clean⟩
private def state : Checker.State := ⟨[],[(0,⟨kind,false,[branch]⟩)],[],[],0⟩
private def goal (_ : Ends) (_ : Models) := True

private def world {A : Scene D S} (rules : HolderLaws A) (v : Value := .ptr pointer)
    : Checker.World S where
  atoms := id
  variables :=
    [(
      0,
      holding_for rules kind (lifetimes_of A id []) (.in_value v)
        clean (fun _ => .number 8)
    )]
  Facts _ := True
  models _ _ := .number 8
  assigned := [(0,(A.types 0).concrete,v)]

private def W := world laws

private def binding {A : Scene D S} (rules : HolderLaws A) (v : Value := .ptr pointer)
    : Holds rules state around (world rules v) := by
  intro x h
  cases x with
  | zero => exact ⟨⟨v,branch,List.Mem.head [],fun _ => rfl,
      (fun _ h => nomatch h),clean,(fun _ h => nomatch h)⟩,
    clean,fun E => fits_refl E clean,⟨fun _ => ⟨id,id⟩⟩,rfl⟩
  | succ _ => contradiction

private def holds : Holds laws state around W := binding laws

private def locals : Denotation.Locals :=
  fun i => if i = 0 then some (.ptr pointer) else none

private theorem scratch_layout {F : Frame D} {c : Concrete} {j base : Nat}
    (h : local_type F (j + base) = some c)
    (tail : F.locals.drop base = scratchTypes)
    : HasLayout D c := by
  unfold local_type at h
  rw [Nat.add_comm, ← List.getElem?_drop, tail] at h
  match j with
  | 0 | 1 | 6 | 7 => change some (.scalar .non_null) = some c at h; cases h; rfl
  | 2 => change some (.scalar (.int .u64)) = some c at h; cases h; rfl
  | 3 => change some (.scalar (.int .u32)) = some c at h; cases h; rfl
  | 4 => change some (.scalar .unit) = some c at h; cases h; rfl
  | 5 => change some (.scalar .raw_pointer) = some c at h; cases h; rfl
  | _ + 8 => contradiction

private theorem started : Started frame := by
  constructor
  intro x c h
  match x with
  | 0 => change some (.scalar .non_null) = some c at h; cases h; rfl
  | 1 | 2 => change some (.scalar .bool) = some c at h; cases h; rfl
  | _ + 3 => exact scratch_layout h rfl

private theorem known : Knows D W.assigned locals := by
  constructor
  intro x a h
  cases x with
  | zero =>
      change some (Concrete.scalar .non_null, Value.ptr pointer) = some a at h
      cases h
      exact ⟨rfl,rfl,_,rfl⟩
  | succ _ => contradiction

private def pre := held (hypotheses Z.typing (context_of Z state around W []) [])

-- The holding's final-value note is backed by an actual loan slot.
private def note : State.Formula Empty :=
  .some_model fun m => .both .truth (.observed fun _ => Model.number 8 = m)

private theorem stored
    : (Stored.mean Empty.elim note).holds State.Fresh.view (State.space Empty).unit :=
  ⟨
    .number 8,
    _,
    _,(State.space Empty).right_unit _,
    trivial,
    [],
    ⟨trivial,fun _ _ => rfl⟩,
    trivial
  ⟩

private theorem prepare (own : Model → Value → State.Pred Empty)
    (post : Value → State.Pred Empty)
    : let A := sceneWith own post
      let U := world (rulesFor own post)
      Entails (own (.number 8) (.ptr pointer) ∗ Stored.lender_for 0 [] note)
        (held (hypotheses A.typing (context_of A state around U []) [])) := by
  rintro A U v r ⟨a,b,j,haveOwn,key⟩
  let R := State.space Empty
  let unit := R.unit
  have both {P Q : Assertion R} (hp : P.holds v unit) (hq : Q.holds v unit) :
      (sep P Q).holds v unit := ⟨_,_,R.right_unit _,hp,hq⟩
  have right {r} {P Q : Assertion R} (hp : P.holds v unit) (hq : Q.holds v r) :
      (sep P Q).holds v r := ⟨_,_,R.comm (R.right_unit _),hp,hq⟩
  have left {r} {P Q : Assertion R} (hp : P.holds v r) (hq : Q.holds v unit) :
      (sep P Q).holds v r := ⟨_,_,R.right_unit _,hp,hq⟩
  have eq : (observed Empty fun _ => Model.number 8 = .number 8).holds v unit :=
    ⟨[],⟨trivial,fun _ _ => rfl⟩,trivial⟩
  have clean_guard : IsUnguarded clean := by
    constructor
    intro path h
    clear h
    induction path with
    | nil => exact ⟨rfl,trivial⟩
    | cons _ _ ih => exact ih
  refine right (both trivial trivial)
    (left ?_
      (both trivial
        (both ⟨[],⟨trivial,fun _ _ => trivial⟩,trivial⟩
          (both trivial (both trivial (both trivial trivial))))))
  refine left ⟨a,b,j,?_,?_⟩ trivial
  · exact ⟨.at_rest (.number 8),left ⟨clean_guard,haveOwn⟩ eq⟩
  · exact ⟨fun _ => .number 8,⟨[],fun _ => .number 8,fun _ => rfl,fun _ _ _ => rfl⟩,
      right eq ⟨note,rfl,key⟩⟩

private theorem ready
    : PossibleAt S.logic State.Fresh.initial 0 State.Fresh.view pre := by
  apply State.Fresh.possible_with_lender (fun _ => rfl) rfl rfl stored
  let R := State.space Empty
  exact prepare nonNull returnsTrue _ _ ⟨_,_,R.comm (R.right_unit _),⟨⟨rfl,rfl⟩,trivial⟩,
    State.Fresh.lender_ready note⟩

example
    : Safe laws state around goal
        (.about (.to_run (.return (.constant .bool 1))) .in_function) := by
  apply safe_iff.mpr
  intro _ _ _ _ _ _ _ _
  apply Triple.of_ret (a := Denotation.Flow.returning (.bool true))
  · rfl
  · intro _ r _
    let R := State.space Empty
    exact ⟨⟨rfl,_,rfl⟩,R.unit,r,R.comm (R.right_unit _),trivial,
      R.unit,r,R.comm (R.right_unit _),trivial,rfl,trivial⟩

example : ¬ Safe laws state around goal (.about (.to_run .unreachable) .in_function) :=
  not_safe_unreachable (Goal := goal) holds (fun _ _ => trivial) started known
    ready.possible _

-- The pointer has the right type, but no block exists at this entry.
private def load : Statement := .assign 2 (.load (.deref (.copy 0) .bool))

example : ¬ Safe laws state around goal (.about (.to_run load) .in_function) := by
  intro h
  exact h.request_defined (r := .plain (.load pointer 1 1)) (ended := [])
    holds (fun _ _ => trivial) started known trivial ready rfl () rfl

end Tests.Resources
