-- Local: Lean regression checks for Rattle resources.
import Rattle
import Rust.Proofs
import Rust.Translation.Projection.Paths
import Rust.Translation.Projection.Borrow
import Checks.RustStorage
import Checks.RustCompatibility

open Rust.Translation.Projection (localBlock ordered paths walk)

namespace Tests.Resources
open Rattle Rattle.Assertions Rattle.Typing Rattle.Checker Rattle.Language
  Rattle.Ownership
open Rattle.Sep.Statements Rattle.Triples
open Tests.Rust (scratchTypes boolRefTerms)

private def D : Declarations :=
  ⟨
    x86_64,
    ⟨8⟩,
    fun i =>
      if i = 2 then
        some (Rust.Translation.tupleDef 2)
      else if i = 50 then
        some Rust.Translation.optionDef
      else
        none,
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

private def world {U : Setting (State.space Empty)} {A : Scene D U} (rules : HolderLaws A)
    (v : Value := .ptr pointer)
    : Checker.World U where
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

private def binding {U : Setting (State.space Empty)} {A : Scene D U}
    (rules : HolderLaws A) (v : Value := .ptr pointer)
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

namespace Linked
open Rattle.Denotation Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places Rust.References

private def claims := {Tests.Resources.claims with Final _ _ := True}

-- An internal function invokes a foreign one. Both have the signature fn() -> bool.
private def fn : Language.Function :=
  ⟨⟨0,[]⟩,[],.bool,[.bool],.call 0 (.function 1 []) [] ⨾ .return (.copy 0) ⨾ .skip⟩

private def p : Program where
  declarations := D
  functions i := if i = 0 then some fn else none
  statics := []
  system_calls := claims.system_calls
  foreign _ _ _ := Trees.pure (.bool true)

private def api : Rust.Boundary.Interface :=
  fun callee sig => (callee = ⟨0,[]⟩ ∨ callee = ⟨1,[]⟩) ∧ sig = ⟨[],.scalar .bool,none,[]⟩

private def args : RegisterTypes :=
  {
    Rust.References.RegisterTypes.empty with
      calls := fun c ps t => c = ⟨1,[]⟩ ∧ ps = [] ∧ t = .scalar .bool
  }

private def src : Source where
  accesses _ i := if i = 0 then some ([(0,⟨[],.write⟩),(0,⟨[],.move⟩)],[]) else none
  permissions _ _ := ⟨True,True⟩
  reference _ := none
  outlivesResult _ := False

private theorem borrow : Rust.BorrowSafe src fn := by
  refine ⟨single [.write 0 [],.read 0 [] true],single_checks ?_ ?_ ?_⟩
  · refine ⟨(· = 0),rfl,?_⟩
    rintro _ rfl
    refine ⟨_,[],rfl,rfl,by simp,?_,by simp,rfl,?_⟩
    · intro i u h
      simp [Step.events] at h
      rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
    · intro _ h; contradiction
  · exact ⟨⟨rfl,trivial⟩,⟨rfl,trivial⟩,trivial⟩
  · intro i hi
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    simp [uses,onLocal,Step.events,readMode,fn,src,AcceptsFrom,fromEntry,
      afterInitialization, Places.Accepts,Places.Typed,Authorized,Places.Allowed,
      Accessible,available, CanRead,CanWrite]

private abbrev setting := Rust.Boundary.setting (C := Empty) Empty.elim claims api p

private def base (me : Nat) : Scene D setting :=
  {
    Z with
      target := rfl,
      typing :=
        {
          Z.typing with
            frame := {frame with locals := [.bool]}
            thread := {Z.typing.thread with id := me}
        }
  }

private def rules (me : Nat) : HolderLaws (Rust.Boundary.scene (base me)) :=
  whole_laws _ (fun _ => rfl)
    (fun _ _ _ => ⟨fun _ _ _ h => False.elim h,fun _ _ _ _ h => False.elim h⟩)
    (fun _ _ _ => ⟨fun _ _ _ _ => trivial,fun _ _ _ _ h => False.elim h⟩)

private def empty : Checker.State := ⟨[],[],[],[],0⟩

private def start : Checker.World setting :=
  ⟨id,[],fun _ => True,fun _ _ => .number 0,[]⟩

private theorem local_entries
    : Rust.Boundary.InternalEntries (C := Empty) Empty.elim claims api p := by
  rintro callee vs result me ⟨params,payload,loans,⟨h,eq⟩,typed⟩ f found
  cases eq
  cases typed
  rcases h with rfl | rfl
  · cases found
    refine ⟨Rust.Boundary.typedReturn (base me),rules me,empty,around,goal,src,.registers args,
      ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,start,[],?_,?_,?_,?_,?_⟩⟩,?_,borrow,?_,?_⟩
    · intro _ h; contradiction
    · exact fun _ _ => trivial
    · exact ⟨fun _ _ h => by contradiction⟩
    · have facts : observed Empty (fun _ => True) = emp :=
        assertion_eq (fun _ _ _ => trivial) (fun _ _ _ => ⟨[],⟨trivial,fun _ _ => trivial⟩,trivial⟩)
      change Entails (emp ∗ State.obligations Empty me [])
        ((emp ∗ emp) ∗ emp ∗ emp ∗ observed Empty (fun _ => True) ∗
          State.obligations Empty me [] ∗ emp ∗ emp ∗ emp)
      rw [facts]
      simp
      exact entails_refl _
    · intro v hv view r own
      exact ⟨⟨hv,trivial⟩,Assertions.frame (entails_refl _) discard view r own⟩
    · refine .direct (events := [(0,⟨[],.write⟩),(0,⟨[],.move⟩)]) (table := [])
        ⟨rfl,by decide,by simp [args,Rust.References.RegisterTypes.empty],by simp [src],rfl⟩ rfl rfl ?_
      exact .call (callee := ⟨1,[]⟩) (params := []) (result := .scalar .bool)
        (reads := []) rfl (fun _ => rfl) (fun _ => rfl) ⟨rfl,rfl,rfl⟩ .nil rfl rfl
        (.ret (move := true) (by decide) rfl)
    · apply Rust.Boundary.InputsAt.valid
      exact .registers (P := fun _ _ => emp)
        ⟨⟨rfl,rfl,by simp [fn]⟩,by simp [args,Rust.References.RegisterTypes.empty],by simp [args,Rust.References.RegisterTypes.empty],
          rfl,by simp [args,Rust.References.NestedCells,Rust.References.RegisterTypes.empty]⟩
    · refine ⟨?_,by simp [Rust.Inputs.args,args,Rust.References.RegisterTypes.empty]⟩
      rintro _ _ _ ⟨rfl,rfl,rfl⟩
      exact ⟨none,⟨.inr rfl,rfl⟩,rfl⟩
  · contradiction

private theorem external
    : Rust.Boundary.ExternalContractsSound (C := Empty) Empty.elim claims api p := by
  rintro callee vs result me ⟨params,payload,loans,⟨h,eq⟩,typed⟩ foreign
  cases eq
  rcases h with rfl | rfl
  · contradiction
  · apply Triple.ret (a := Value.bool true)
    exact fun _ _ own => ⟨⟨⟨rfl,_,rfl⟩,trivial⟩,own⟩

-- No termination, initialization, body or external contract assumption remains.
theorem safe : Rust.NoFault p (.call ⟨0,[]⟩ [] (.scalar .bool)) :=
  Rust.Compatibility.linked_no_fault rfl local_entries external
    (Rust.Compatibility.start_main (payload := none) ⟨.inl rfl,rfl⟩ rfl rfl
      (fun _ => rfl) rfl (fun _ _ _ _ => trivial))

end Linked

section Transfers
open Rust.Borrow (Permissions Describes)
open Rust.Borrow.Places
open Rust.Transfers Rust.Coverage
open _root_.Rust.Compatibility (
  transfer_safe_of_borrow_safe reference_safe_of_borrow_safe type_soundness
)

private def unrestricted (_ : Local) (_ : Path) : Permissions := ⟨True, True⟩

private def records (f : Language.Function) (xs : Traces) : Describes Use :=
  fun b i ys => b = f.body ∧ ys = xs i

private theorem first_request (t : Code Denotation.Flow) (r : Denotation.Request)
    (h : t.raw.out.1 = .op (.inl (.on_world r)) (fun _ => ()))
    : ∃ next, Trees.root t = .op (.inl (.on_world r)) next := by
  unfold Trees.root
  generalize t.raw.out = p at *
  rcases p with ⟨node, k⟩
  change node = _ at h
  cases h
  exact ⟨_, rfl⟩

-- Instantiate generic identity at a non-null pointer. Transporting the
-- value requires no access to its referent. Reuse the realized world above.
private def generic : Frame D :=
  {
    frame with
      environment := [some (.scalar .non_null)]
      locals := [.generic 0, .generic 0] ++ scratchTypes
      result := .scalar .non_null
  }

private def scene : Scene D S :=
  {Z with typing := {Z.typing with frame := generic, post := fun _ => emp}}

private def rules : HolderLaws scene :=
  whole_laws scene (fun _ => rfl)
    (fun _ _ _ => ⟨fun _ _ _ h => False.elim h,fun _ _ _ _ h => False.elim h⟩)
    (fun _ _ _ => ⟨fun _ _ _ _ => trivial,fun _ _ _ _ h => False.elim h⟩)

private def fn (b : Body) : Language.Function := {Tests.Rust.identity with body := b}

private theorem entry (b : Body) : Entry rules state around goal (fn b) := by
  refine ⟨⟨rfl, rfl, ?_⟩, ?_⟩
  · intro i hi
    change i < 1 at hi
    have : i = 0 := by omega
    subst i
    exact ⟨rfl, rfl, fun _ => rfl⟩
  · intro _ _ _ _ _ _ _ r _
    let R := State.space Empty
    exact ⟨R.unit,r,R.comm (R.right_unit _),trivial,
      R.unit,r,R.comm (R.right_unit _),trivial,trivial⟩

private theorem realized (b : Body) : Realized rules state around goal (fn b) := by
  refine ⟨
    world rules,
    locals,
    [],
    ⟨binding rules⟩,
    fun _ _ => trivial,
    ?_,
    known,
    ?_,
    ready.possible
  ⟩
  · constructor
    intro i c h
    match i with
    | 0 | 1 => change some (.scalar .non_null) = some c at h; cases h; rfl
    | _ + 2 => exact scratch_layout h rfl
  · intro i hi
    change 1 ≤ i at hi
    simp [locals, Nat.ne_of_gt hi]

private def source := Tests.Rust.Translation.source (.Move ⟨1, #[]⟩)
private def translated := Tests.Rust.Translation.result source

private def identityUses : Traces :=
  before (some (0, ⟨[], .move⟩))
    (before (some (1, ⟨[], .write⟩)) (before (some (1, ⟨[], .move⟩)) (fun _ => [])))

private def identityEvents (src : Rust.MIR.Function) (i : Nat) :=
  if i < 2 then paths src none i else some [[]]

-- Check the typed input and actual access extraction together.
private def evidence (src : Rust.MIR.Function) : Describes Use :=
  fun b i xs =>
    (Tests.Rust.Translation.result src).map (·.body) = some b
    ∧ identityEvents src i = some [xs]

private def describes := evidence source

private theorem lowering : translated = some Tests.Rust.identity := by decide +kernel

private theorem projected (i : Nat) (_bound : i < 10) (ys : List Use)
    : describes Tests.Rust.identity.body i ys ↔ ys = identityUses i := by
  have reads : identityEvents source i = some [identityUses i] := by
    match i with
    | 0 | 1 | _ + 2 => rfl
  change translated.map (·.body) = some Tests.Rust.identity.body ∧ identityEvents source i = some [ys] ↔ _
  simp [lowering, reads, eq_comm]

private def immutable (_ : Local) (_ : Path) : Permissions := ⟨False, False⟩

private theorem checked : Covered translated describes immutable := by
  refine ⟨_, lowering, ?_⟩
  intro i hi
  refine ⟨⟨_, (projected i hi _).mpr rfl⟩, ?_⟩
  intro ys hy
  rw [(projected i hi _).mp hy]
  match i with
  | 0 | 1 => exact ⟨⟨trivial, by simp⟩, initial_allowed _, trivial⟩
  | _ + 2 => trivial

private theorem identity_typed
    : TypedTransfers generic Tests.Rust.identity.body identityUses :=
  .assign (c := .scalar .non_null) rfl (.read rfl (.inr rfl))
    (.ret (.read rfl (.inr rfl)))

-- The comparison driver instantiates both sides with freshly emitted MIR.
def VerifiedIdentity (src : Rust.MIR.Function) (f : Language.Function) :=
  Tests.Rust.Translation.result src = some f
  ∧ Covered (some f) (evidence src) immutable
  ∧ Realized rules state around goal f
  ∧ Safe rules state around goal (.about .to_go_on (.before_body f.body .in_function))

theorem identity_safe
    : VerifiedIdentity (Tests.Rust.Translation.source (.Move ⟨1, #[]⟩))
        Tests.Rust.identity := by
  have coverage := checked
  rw [lowering] at coverage
  exact ⟨lowering, coverage, realized _, transfer_safety (entry _) identity_typed
    (fun i hi => (projected i hi _).mpr rfl) coverage⟩

namespace OrderedIdentity
open Rust.Borrow.Flow

-- The same trusted translation fixes the source graph and the linked function.
private def identitySource :=
  Rust.Translation.borrowSource #[source] 0 immutable (fun _ => False)

private def steps : List Step := [.read 0 [] true,.write 1 [],.read 1 [] true]

private theorem graph
    : identitySource.accesses Tests.Rust.identity 0
      = some (steps.flatMap Step.source,[]) := by decide +kernel

private theorem borrowSafe : Rust.BorrowSafe identitySource Tests.Rust.identity := by
  refine ⟨single steps,single_checks ?_ ?_ ?_⟩
  · refine ⟨fun i => i = 0,rfl,?_⟩
    rintro _ rfl
    refine ⟨steps,[],rfl,graph,by simp,?_,?_,by decide +kernel,?_⟩
    · intro i u h
      simp [steps,Step.events] at h
      rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
    · simp [steps]
    · intro _ h
      contradiction
  · exact ⟨⟨rfl,trivial⟩,⟨rfl,trivial⟩,⟨rfl,trivial⟩,trivial⟩
  · intro i hi
    match i with
    | 0 | 1 => exact ⟨⟨trivial,by simp⟩,initial_allowed _,trivial⟩
    | _ + 2 => trivial

example
    : Safe rules state around goal
        (.about .to_go_on (.before_body Tests.Rust.identity.body .in_function)) := by
  refine type_soundness _ _ .values (.transfers identity_typed ?_)
    (.values (entry _)) trivial borrowSafe (by intro _ _ h; cases h)
  refine ⟨_,.stop graph,?_⟩
  intro i _
  match i with
  | 0 | 1 | _ + 2 => rfl

end OrderedIdentity

-- Fix the safe body and permissions. Copying then moving is allowed,
-- but moving twice would reuse the parameter without a write.
private def twice : Body := .assign 1 (.operand (.copy 0)) ⨾ .return (.copy 0) ⨾ .skip

private def usesTwice (first : Rust.Borrow.Access) : Traces :=
  before (some (0, ⟨[], first⟩))
    (before (some (1, ⟨[], .write⟩)) (before (some (0, ⟨[], .move⟩)) (fun _ => [])))

private def twiceSource (first : Rust.Borrow.Access) : Rust.Borrow.Flow.Source where
  accesses _ _ := some ([(0,⟨[],first⟩),(1,⟨[],.write⟩),(0,⟨[],.move⟩)],[])
  permissions := unrestricted
  reference _ := none
  outlivesResult _ := False

theorem double_move
    : Safe rules state around goal (.about .to_go_on (.before_body twice .in_function))
      ∧ Rust.BorrowSafe (twiceSource .copy) (fn twice)
      ∧ ¬ Rust.BorrowSafe (twiceSource .move) (fn twice)
      ∧ ¬ Covered (some (fn twice)) (records (fn twice) (usesTwice .move)) unrestricted
      ∧ ¬ Covered (some (fn twice)) (records (fn twice) (usesTwice .copy)) immutable := by
  have moved : TypedTransfers generic twice (usesTwice .move) :=
    .assign (c := .scalar .non_null) rfl (.read rfl (.inr rfl)) (.ret (.read rfl (.inr rfl)))
  have safe :=
    (transfer_initialization (entry twice) moved (realized twice)).mpr
      (by
        intro i _
        match i with
        | 0 | 1 | _ + 2 => rfl)
  have copied : TypedTransfers generic twice (usesTwice .copy) :=
    .assign (c := .scalar .non_null) rfl (.read rfl (.inl rfl)) (.ret (.read rfl (.inr rfl)))
  have shape (first : Rust.Borrow.Access) (mode : ReadMode first) :
      ValueBody (twiceSource first) (fn twice) := by
    refine ⟨rfl,fun _ => True,trivial,fun _ _ => ⟨_,_,rfl,rfl,by simp,?_⟩⟩
    rcases mode with rfl|rfl <;>
      simp [ValueEvent,inputPath,Rust.Borrow.Flow.dereferences,twiceSource,Rust.Borrow.Flow.Source.contains,fn,twice,
        local_types,Tests.Rust.identity]
  refine ⟨safe,?_,?_,?_,?_⟩
  · apply Rust.Compatibility.borrow_safe_of_transfer_safe (entry twice).toFrameMatches
      (realized twice) copied (shape _ (.inl rfl)) safe
    intro raw walk i _
    cases walk with
    | edge row mem _ => cases row; contradiction
    | stop row =>
        cases row
        have same
            : onLocal i [(0,⟨[],.copy⟩),(1,⟨[],.write⟩),(0,⟨[],.move⟩)]
              = usesTwice .copy i := by
          match i with
          | 0 | 1 | _ + 2 => rfl
        rw [same]
        refine ⟨List.prefix_refl _,?_⟩
        match i with
        | 0 | 1 | _ + 2 =>
            simp [usesTwice,Rust.Transfers.before,Permitted,fromEntry,afterInitialization,
              NoReuse, fn,Tests.Rust.identity,twiceSource,unrestricted,
              Rust.Borrow.Places.Typed,Rust.Borrow.Authorized]
  · intro ok
    have valid := (Rust.Borrow.Flow.value_characterization _ _ (shape _ (.inr rfl))).mp
      ok _ (.stop rfl) 0 (by decide)
    have noReuse := ((access_conditions moved 0 (unrestricted 0) true).mp
      ((trace_characterization _ _ _).mpr valid)).2.2
    exact (noReuse.2.1 [] (by simp)).1 (List.prefix_refl _)
  · intro h
    have extra := (transfer_equivalence (entry twice) moved
      (fun _ _ _ => and_iff_right rfl) (realized twice)).mp h
    exact ((extra.2 0 (by decide)).2.2.1 [] (by simp)).1 (List.prefix_refl _)
  · intro h
    have extra := (transfer_equivalence (entry twice) copied
      (fun _ _ _ => and_iff_right rfl) (realized twice)).mp h
    exact ((extra.2 0 (by decide)).1 ⟨[], .copy⟩ (.head _)).1

-- A first read cannot initialize its own destination. The failure of
-- Safe here follows from the reverse implication and an actual start.
private def selfRead : Body := .assign 1 (.operand (.copy 1)) ⨾ .return (.copy 1) ⨾ .skip

private def usesSelf : Traces :=
  before (some (1, ⟨[], .copy⟩))
    (before (some (1, ⟨[], .write⟩)) (before (some (1, ⟨[], .move⟩)) (fun _ => [])))

example
    : ¬ Safe rules state around goal
          (.about .to_go_on (.before_body selfRead .in_function)) := by
  intro safe
  have typed : TypedTransfers generic selfRead usesSelf :=
    .assign (c := .scalar .non_null) rfl (.read rfl (.inl rfl)) (.ret (.read rfl (.inr rfl)))
  have init := (transfer_initialization (entry selfRead) typed (realized selfRead)).mp safe
  exact Bool.noConfusion (init 1 (by decide))

-- Both Boolean functions start with an empty heap. The stack permissions
-- must come from the allocations inside the body.
section Stack
private abbrev localFn := Tests.Rust.Storage.fn
private abbrev localFrame := {frame with locals := local_types localFn}

private def stackScene (F : Frame D) : Scene D S :=
  let base := sceneWith (fun _ _ => emp) (fun _ => emp)
  {
    base with
      types := fun i => {base.types i with concrete := .scalar .bool}
      typing := {base.typing with frame := F}
  }

private def stackRules (F : Frame D) : HolderLaws (stackScene F) :=
  whole_laws _ (fun _ => rfl)
    (fun _ _ _ => ⟨fun _ _ _ h => False.elim h,fun _ _ _ _ h => False.elim h⟩)
    (fun _ _ _ => ⟨fun _ _ _ _ => trivial,fun _ _ _ _ h => False.elim h⟩)

private theorem stackEntry {F : Frame D} {f : Language.Function}
    (locals : F.locals = local_types f) (arity : f.parameters.length = 1)
    (arg : local_type F 0 = some (.scalar .bool))
    (result : Denotation.concrete (context_for F) f.result = some F.result)
    : Entry (stackRules F) state around goal f := by
  refine ⟨⟨locals,result,?_⟩,?_⟩
  · intro i hi
    rw [arity] at hi
    obtain rfl : i = 0 := by omega
    exact ⟨rfl,rfl,fun _ => arg⟩
  intro _ _ _ _ _ _ _ r _
  let R := State.space Empty
  exact ⟨R.unit,r,R.comm (R.right_unit _),trivial,
    R.unit,r,R.comm (R.right_unit _),trivial,trivial⟩

private theorem stackPossible (F : Frame D) (bit : Bool)
    : let W := world (stackRules F) (.bool bit)
      PossibleAt S.logic State.Fresh.initial 0 State.Fresh.view
        (held
          (hypotheses (stackScene F).typing (context_of (stackScene F) state around W [])
            [])) := by
  intro W
  apply State.Fresh.possible_with_lender (fun _ => rfl) rfl rfl stored
  let R := State.space Empty
  exact prepare (fun _ _ => emp) (fun _ => emp) _ _
    ⟨_,_,R.comm (R.right_unit _),trivial,State.Fresh.lender_ready note⟩

private theorem stackRealized {F : Frame D} {f : Language.Function}
    (arity : f.parameters.length = 1) (start : Started F)
    : Realized (stackRules F) state around goal f := by
  let l : Denotation.Locals := fun i => if i = 0 then some (.bool true) else none
  refine ⟨_,l,[],⟨binding (stackRules F) (.bool true)⟩,fun _ _ => trivial,start,?_,?_,
    (stackPossible F true).possible⟩
  · constructor
    intro i a h
    cases i with
    | zero =>
        change some (Concrete.scalar .bool, Value.bool true) = some a at h
        cases h
        exact ⟨rfl,rfl,_,rfl⟩
    | succ _ => contradiction
  · intro i hi
    rw [arity] at hi
    simp [l,Nat.ne_of_gt hi]

theorem safe_stack
    : Realized (stackRules localFrame) state around goal localFn
      ∧ Safe (stackRules localFrame) state around goal
          (.about .to_go_on (.before_body localFn.body .in_function)) := by
  refine ⟨
    stackRealized rfl ?_,
    Tests.Rust.Storage.verified.2.2.2 (stackEntry rfl rfl rfl rfl)
  ⟩
  constructor
  intro i c h
  match i with
  | 0 | 1 | 4 => change some (.scalar .bool) = some c at h; cases h; rfl
  | 2 | 3 => change some (.scalar .non_null) = some c at h; cases h; rfl
  | _ + 5 => exact scratch_layout h rfl

namespace Structural
open Tests.Rust.Compatibility

private def outcome := Concrete.instance_of 50 (to_args [.scalar .bool])

private def F : Frame D :=
  {
    frame with
      environment := [some (.scalar (.int .u32)),some (.scalar .bool),some outcome]
      locals := local_types Identity.fn
      result := outcome
  }

private theorem startedIdentity : Started F := by
  constructor
  intro i c h
  match i with
  | 0 | 2 | 3 | 4 => change some (.scalar .bool) = some c at h; cases h; rfl
  | 1 => change some (.scalar (.int .u32)) = some c at h; cases h; rfl
  | 5 | 6 => change some outcome = some c at h; cases h; rfl
  | 7 | 8 => change some (.scalar .non_null) = some c at h; cases h; rfl
  | _ + 9 => exact scratch_layout h rfl

private theorem wraps (v : Value) (h : HasType D (.scalar .bool) v)
    : HasType D outcome (Rust.Storage.success outcome v) := by
  obtain ⟨_,_,enc⟩ := h
  cases v <;> try contradiction
  case bool b => cases b <;> exact ⟨rfl,_,rfl⟩

-- Both source modes go through the structural embedding and its lowering.
-- Witness a possible checker world independently of the entry safety proof.
def VerifiedTransfer (src : Rust.MIR.Function) (move : Bool) :=
  ∃ f,
    Rust.Translation.embeddedFunction #[src] Identity.env 0 = some f
    ∧ instantiate D f.generics [] = some F.environment
    ∧ Rust.BorrowSafe (Identity.source src move) f
    ∧ Realized (stackRules F) state around goal f
    ∧ Safe (stackRules F) state around goal
        (.about .to_go_on (.before_body f.body .in_function))

theorem safe_transfer (split move : Bool)
    : VerifiedTransfer (Identity.program split move) move := by
  refine ⟨_,Identity.lowered_program split move,rfl,⟨_,Identity.checked_program split move⟩,
    stackRealized rfl startedIdentity,?_⟩
  exact Identity.safe_program split move (stackEntry rfl rfl rfl rfl) wraps

theorem safe_identity (move : Bool) : VerifiedTransfer (Identity.input move) move :=
  safe_transfer false move

-- Change just the generic identity's operand mode. Keep the source
-- permissions (no Copy bound), the interface and the checker world fixed.
private def copied := Tests.Rust.Translation.source (.Copy ⟨1,#[]⟩)

theorem erased_operand_mode
    : Rust.Translation.embeddedFunction #[Identity.input true] Identity.env 0
        = some Identity.fn
      ∧ Rust.Translation.embeddedFunction #[copied] Identity.env 0 = some Identity.fn
      ∧ Realized (stackRules F) state around goal Identity.fn
      ∧ Safe (stackRules F) state around goal
          (.about .to_go_on (.before_body Identity.fn.body .in_function))
      ∧ Rust.BorrowSafe (Identity.source (Identity.input true) true) Identity.fn
      ∧ ¬ Rust.BorrowSafe (Identity.source copied true) Identity.fn := by
  refine ⟨
    Identity.lowered true,
    by decide +kernel,
    stackRealized rfl startedIdentity,
    Identity.safe true (stackEntry rfl rfl rfl rfl) wraps,
    ⟨_,Identity.checked true⟩,?_
  ⟩
  intro safe
  let events : List Event := [(0,⟨[],.copy⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)]
  have row : (Identity.source copied true).accesses Identity.fn 0 = some (events,[]) := by
    decide +kernel
  have allowed := Rust.Borrow.Flow.function_permissions
    (traces := fun i => onLocal i events) ⟨_,.stop row,fun _ _ => rfl⟩ safe
    (i := 0) (by decide)
  exact Bool.noConfusion (allowed ⟨[],.copy⟩ (.head _)).1

end Structural

namespace Terminator
open Rust.Borrow.Flow _root_.Rust.Translation

-- Local: A synthetic runtime MIR pair isolates the control-flow obligation.
-- Both functions discard a Boolean. Only one returns to the caller.
private def input (fault : Bool) : Rust.MIR.Function :=
  let term : Miri.MIR.TerminatorKind := if fault then .Unreachable else .Return
  ⟨
    "discard",
    0,
    #[.unit,.bool],
    ⟨.Runtime .Optimized,1,none,#[0,1],#[⟨#[],⟨⟨⟨0⟩,0⟩,term⟩,false⟩]⟩,
    #[]
  ⟩

private def output (fault : Bool) : Language.Function :=
  ⟨
    ⟨0,[.type_term .unit,.type_term .bool]⟩,[.bool],
    .unit,
    .unit :: scratchTypes,
    (if fault then .unreachable else .return (.constant .unit 0)) ⨾ .skip
  ⟩

private def F : Frame D :=
  {
    frame with
      environment := [some (.scalar .unit),some (.scalar .bool)]
      locals := local_types (output false)
      result := .scalar .unit
  }

private def facts (_ : Nat) : BorrowEvidence where
  permissions := immutable
  outlives _ := False

private def src (fault : Bool) := (facts 0).source #[input fault] 0

private theorem row (fault : Bool)
    : (src fault).accesses (output fault) 0 = some ([],[]) := by
  cases fault <;> decide +kernel

private theorem common (fault : Bool)
    : Checks (src fault) (output fault) (single []) := by
  apply single_checks
  · refine ⟨(· = 0),rfl,?_⟩
    rintro _ rfl
    refine ⟨[],[],rfl,row fault,by simp,by simp,by simp,?_,?_⟩
    · cases fault <;> decide +kernel
    · intro _ contains
      cases fault <;> contradiction
  · trivial
  · intro i _
    cases i <;> trivial

-- The entry is inhabited, the frame matches and every typed return is
-- acceptable. The very same annotated graph checks in both cases.
theorem same_graph (fault : Bool)
    : Rust.Structural.runtime (input fault).body = true
      ∧ linkedFunction #[input fault] 0 = some (output fault)
      ∧ instantiate D (output fault).generics [] = some F.environment
      ∧ Entry (stackRules F) state around goal (output fault)
      ∧ Realized (stackRules F) state around goal (output fault)
      ∧ Checks (src fault) (output fault) (single [])
      ∧ (Safe (stackRules F) state around goal
            (.about .to_go_on (.before_body (output fault).body .in_function))
          ↔ fault = false) := by
  have start : Started F := by
    constructor
    intro i c h
    match i with
    | 0 => change some (.scalar .bool) = some c at h; cases h; rfl
    | 1 => change some (.scalar .unit) = some c at h; cases h; rfl
    | _ + 2 => exact scratch_layout h rfl
  have init : Entry (stackRules F) state around goal (output fault) :=
    stackEntry rfl rfl rfl rfl
  have possible : Realized (stackRules F) state around goal (output fault) :=
    stackRealized rfl start
  refine ⟨?_,?_,rfl,init,possible,common fault,?_⟩
  · cases fault <;> decide +kernel
  · cases fault <;> decide +kernel
  cases fault
  · refine iff_of_true ?_ rfl
    refine transfer_safe_of_borrow_safe init
      (.ret (.constant (v := .unit) rfl ⟨rfl,_,rfl⟩)) ?_ ⟨_,common false⟩
    exact ⟨_,.stop (row false),fun _ _ => rfl⟩
  · refine iff_of_false ?_ (by decide)
    intro safe
    obtain ⟨W,l,ended,⟨hw⟩,hg,started,known,_,pre⟩ := possible
    exact (safe_iff.mp safe W hw hg ended started l known trivial).no_immediate_fault pre rfl

-- Only the static witness travels to the open dispatch lowering.
theorem open_coverage (fault : Bool) (env : Nat → Rust.Structural.Interface)
    : OpenCrateCoverage #[input fault] env facts := by
  intro i hi
  obtain rfl : i = 0 := by simpa using hi
  obtain ⟨runtime,linked,_⟩ := same_graph fault
  obtain ⟨f,lowered,arity,_⟩ := embedded_frame #[input fault] env 0 _ rfl runtime
  refine ⟨f,lowered,single [],?_⟩
  have checked := common fault
  unfold src at checked
  rw [linked] at checked
  rw [BorrowEvidence.openSource,lowered]
  apply (witness_compatibility _ _ _ _ _ _ arity checked).mpr
  refine ⟨(· = 0),rfl,?_⟩
  rintro _ rfl
  exact ⟨[],[],rfl,by simp,by simp⟩

end Terminator
end Stack

section References
open Rust.References

private def readSource : Rust.MIR.Function :=
  let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
  let assign : Miri.MIR.Statement :=
    ⟨info, .Assign ⟨0,#[]⟩ (.Use (.Copy ⟨1,#[.Deref]⟩) .Yes)⟩
  ⟨
    "read_bool",
    0,
    #[.bool,.ref .Not 0],
    ⟨.Runtime .Optimized,1,none,#[0,1],#[⟨#[assign],⟨info,.Return⟩,false⟩]⟩,
    #[]
  ⟩

private def deref : Language.Function :=
  ⟨
    ⟨0, boolRefTerms⟩,
    [.non_null],
    .bool,
    [.bool,.bool] ++ scratchTypes,
    load ⨾ .assign 1 (.operand (.copy 2)) ⨾ .return (.copy 1) ⨾ .skip
  ⟩

private theorem readLowering : Tests.Rust.Translation.result readSource = some deref := by
  decide +kernel

private def readOnly (_ : Local) (_ : Path) : Permissions := ⟨True, False⟩

-- Rust MIR supplies the argument and return slot. The extra Boolean
-- temporary is written by the load and then copied into the return slot.
private def readEvents (src : Rust.MIR.Function) : Nat → Option (List (List Use))
  | 0 => paths src none 0
  | 1 => paths src none 1
  | 2 => some [[⟨[], .write⟩, ⟨[], .copy⟩]]
  | _ => some [[]]

private def readEvidence (src : Rust.MIR.Function) : Describes Use :=
  fun b i xs =>
    (Tests.Rust.Translation.result src).map (·.body) = some b
    ∧ readEvents src i = some [xs]

private def readTraces : Traces :=
  before (some (0, ⟨[.behind], .copy⟩))
    (before (some (2, ⟨[], .write⟩))
      (before (some (2, ⟨[], .copy⟩))
        (before (some (1, ⟨[], .write⟩)) (before (some (1, ⟨[], .move⟩)) (fun _ => [])))))

private theorem readUses (i : Nat) (_h : i < 11) (xs : List Use)
    : readEvidence readSource deref.body i xs ↔ xs = readTraces i := by
  have events : readEvents readSource i = some [readTraces i] := by
    match i with
    | 0 | 1 | 2 | _ + 3 => rfl
  unfold readEvidence
  rw [readLowering, events]
  simp [eq_comm]

private theorem readCovered
    : Covered (some deref) (readEvidence readSource) readOnly := by
  refine ⟨deref,rfl,?_⟩
  intro i h
  refine ⟨⟨_, (readUses i h _).mpr rfl⟩, ?_⟩
  intro xs hx
  rw [(readUses i h _).mp hx]
  match i with
  | 0 | 1 | 2 => exact ⟨⟨trivial, by simp⟩, initial_allowed _, trivial⟩
  | _ + 3 => trivial

-- The function-wide projection records the Rust slots. The load temporary
-- belongs to the emitted code alone and has no source event.
private def readFlow (src : Rust.MIR.Function) :=
  Rust.Translation.borrowSource #[src] 0 readOnly (fun _ => False)

open Rust.Borrow.Flow in
private def readSteps : List Step := [.read 0 [.behind] false,.write 1 [],.read 1 [] true]

open Rust.Borrow.Flow in
private theorem readChecked : Checks (readFlow readSource) deref (single readSteps) := by
  refine single_checks ?_ ?_ ?_
  · refine ⟨(· = 0), rfl, ?_⟩
    rintro _ rfl
    refine ⟨readSteps, [], rfl, by decide +kernel, by simp, ?_, by simp [readSteps], rfl, ?_⟩
    · intro i u h
      simp [readSteps, Step.events] at h
      rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
    · intro _ h
      contradiction
  · refine ⟨⟨rfl, ?_, trivial⟩, ⟨rfl,trivial⟩, ⟨rfl,trivial⟩, trivial⟩
    exact ⟨⟨some (.input (0,[])),[],true⟩, false, rfl, ⟨rfl, by simp⟩, rfl, fun h => h⟩
  · intro i hi
    obtain ⟨_,eq,all⟩ := readCovered
    cases eq
    match i with
    | 0 | 1 => exact (all _ hi).2 _ ((readUses _ hi _).mpr rfl)
    | _ + 2 => trivial

private theorem load_request
    : ∃ k,
        Trees.root
          (code_at frame locals .to_go_on
            (.before_body deref.body (Stack.in_function (R := State.space Empty))))
        = .op (.inl (.on_world (.plain (.load pointer 1 1)))) k :=
  first_request _ _ rfl

-- Even the actual trace of this accepted function cannot supply bytes
-- when the only type invariant is that the pointer is non-null.
private def rawLaws := rulesFor nonNull (fun _ => emp)

private theorem dangling_load
    : ¬ Safe rawLaws state around goal
          (.about .to_go_on (.before_body deref.body .in_function)) := by
  intro safe
  obtain ⟨_,request⟩ := load_request
  exact safe.request_defined (ended := []) (binding rawLaws) (fun _ _ => trivial)
    started known trivial ready request () rfl

-- Keep the same frame, argument and access trace. Give the argument
-- the ownership interpretation of a readable reference to a bool.
private def owned (exclusive : Bool) (_ : Model) :=
  Referent Empty D (.scalar .bool) exclusive

private def byRef := owned false
private def reader := sceneWith byRef (fun _ => emp)
private def readLaws := rulesFor byRef (fun _ => emp)

private theorem readRef : Reference reader state 0 (.scalar .bool) := by
  refine ⟨rfl, ?_, fun _ _ h => by contradiction, fun _ _ _ => entails_refl _⟩
  intro c h
  change c ∈ [branch] at h
  obtain rfl := List.mem_singleton.mp h
  change IsFree clean
  constructor
  intro path seen
  clear seen
  induction path with
  | nil => exact ⟨rfl,rfl,rfl,rfl,trivial⟩
  | cons _ _ ih => exact ih

private theorem readTyped
    : Rust.WellTyped frame (readFlow readSource) deref
        (.reference 0 false [(0,.scalar .bool)]) := by
  refine .direct (events := [(0,⟨[.behind],.copy⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)])
    (.single (by decide) rfl rfl ?_ rfl) (by decide +kernel) rfl ?_
  · intro i hi _
    change i < 1 at hi
    omega
  refine .load (.base (ty := .bool) (c := .scalar .bool) rfl) rfl (.head _) rfl rfl rfl
    rfl rfl ?_
  exact .ret (move := true) (by decide) rfl

-- A well-typed load and an accepted borrow graph still need the reference
-- interpretation. A non-null pointer alone cannot satisfy the input judgment.
theorem non_null_insufficient
    : ¬ Rust.ValidInputs rawLaws state around goal deref
          (.reference 0 false [(0,.scalar .bool)]) := by
  intro valid
  exact dangling_load
    (type_soundness _ _ _ readTyped valid .reference ⟨_,readChecked⟩
      (by intro _ _ h; cases h))

private theorem read_safe
    : Safe readLaws state around goal
        (.about .to_go_on (.before_body deref.body .in_function)) := by
  have input : ReferenceInput reader state around deref 0
      (Readable Empty D (.scalar .bool)) false [(0,.scalar .bool)] := by
    refine ⟨⟨rfl,rfl,?_⟩,readRef,.whole,?_⟩
    · intro i hi
      change i < 1 at hi
      obtain rfl : i = 0 := by omega
      exact ⟨rfl,rfl,fun _ => rfl⟩
    · intro _ _ _ _ bank _
      let R := State.space Empty
      exact ⟨R.unit,bank,R.comm (R.right_unit _),trivial,
        R.unit,bank,R.comm (R.right_unit _),trivial,trivial⟩
  exact type_soundness _ _ _ readTyped (.reference input) .reference ⟨_,readChecked⟩
    (by intro _ _ h; cases h)

private def preOf (P : Value → State.Pred Empty) :=
  let A := sceneWith (fun _ => P) (fun _ => emp)
  let laws := rulesFor (fun _ => P) (fun _ => emp)
  held (hypotheses A.typing (context_of A state around (world laws) []) [])

private def preFor (exclusive : Bool) := preOf (owned exclusive (.number 8))
private def readPre := preFor false

example : ¬ PossibleAt S.logic State.Fresh.initial 0 State.Fresh.view readPre := by
  intro h
  obtain ⟨_, request⟩ := load_request
  exact read_safe.request_defined (ended := []) (binding readLaws) (fun _ _ => trivial)
    started known trivial h request () rfl

-- A zero-byte read requires alignment alone, even without block provenance.
example (p : Pointer) (a : Nat) (aligned : p.address % a = 0) (c : Claim)
    : Entails emp (Triples.performs S.logic c (.plain (.load p 0 a)) (fun _ => emp)) := by
  have step := Rust.References.Read.load (L := S.logic) (m := claims) (size := 0) (q := .whole)
    (xs := fun _ => .uninit) (F := emp) (c := c) (K := fun _ => emp) rfl aligned discard
  rw [sep_emp] at step
  exact step

-- The loader grants a half share of an immutable true or a whole share
-- of a mutable false. Keep the lender and all machine resources in scope.
open Rattle.Sep.Adequate Rattle.Denotation
private def flag (writable : Bool) : Static :=
  ⟨0,[],.bool,.scalar_constant .bool (if writable then 0 else 1),writable⟩

private def withStatic (item : Static) : Program :=
  ⟨D,fun _ => some deref,[item],fun _ => none,no_foreign_code⟩

private def program (writable : Bool) := withStatic (flag writable)

private def placement (writable : Bool)
    : Machine.Placement (program writable).declarations.target :=
  ⟨
    fun _ => 8,
    fun _ => 0,
    fun _ _ => ⟨0,Nat.zero_lt_succ _⟩,
    fun _ _ => ⟨0,Nat.zero_lt_succ _⟩
  ⟩

private theorem reference_from_static (exclusive : Bool)
    : Entails
        (statics_bytes Empty (program exclusive) (placement exclusive)
          (program exclusive).statics)
        (owned exclusive (.number 8) (.ptr pointer)) := by
  apply discard.then'
  rintro v r ⟨⟨env,l,xs,terms,layout,encoded,_⟩,p,addr,bytes⟩
  change some pointer = some p at addr
  obtain rfl := Option.some.inj addr
  change some [] = some env at terms
  obtain rfl := Option.some.inj terms
  change some (bool_layout x86_64) = some l at layout
  obtain rfl := Option.some.inj layout
  cases exclusive
  · change some (number_bytes x86_64.endianness 1 1 .no_provenance) = some xs at encoded
    obtain rfl := Option.some.inj encoded
    exact ⟨pointer,.half .whole,number_bytes x86_64.endianness 1 1 .no_provenance,
      ⟨rfl,rfl,.bool true,rfl,⟨rfl,_,rfl⟩⟩,bytes⟩
  · change some (number_bytes x86_64.endianness 1 0 .no_provenance) = some xs at encoded
    obtain rfl := Option.some.inj encoded
    exact ⟨pointer,.whole,number_bytes x86_64.endianness 1 0 .no_provenance,
      ⟨rfl,rfl,.bool false,rfl,⟨rfl,_,rfl⟩⟩,bytes⟩

private def client := State.Fresh.client Empty.elim claims
private def key := Stored.lender_for 0 [] note

private theorem ghosts : Valid (machine_fresh Empty ∗ client ∗ key) := by
  let bank : State.Fresh.Bank Empty := fun t i j k =>
    match t with
    | .phases => if i = 2 then .part Ghost.full (.closed State.Fresh.view)
                 else State.Fresh.client_bank note .phases i j k
    | t => State.Fresh.client_bank note t i j k
  apply machine_possible (r := bank)
  · refine ⟨_,_,(State.space Empty).comm ?_, State.Fresh.client_ready Empty.elim stored,
      State.Fresh.lender_ready note⟩
    intro t i j k
    cases t <;> try exact .right _
    · match i with
      | 0 | 1 | _ + 3 => exact .right _
      | 2 => exact .left _
    · cases i
      · exact .entries _
      · exact .right _
  · intro t h i j k
    cases t <;> first | rfl | contradiction

private theorem loaded (exclusive : Bool)
    : ∃ mem,
        Machine.initial_memory (program exclusive) (placement exclusive) = .done mem := by
  cases exclusive <;> exact ⟨_,rfl⟩

private theorem possible_static {item : Static} {mem : Memory.Memory}
    {P : Value → State.Pred Empty}
    (ok : Machine.initial_memory (withStatic item) (placement true) = .done mem)
    (grant
      : Entails (statics_bytes Empty (withStatic item) (placement true) [item])
          (P (.ptr pointer)))
    : PossibleAt S.logic (initial mem) 0 State.Fresh.view (preOf P) := by
  have init := ghosts.update (Endowment.state_initial (interpret := Empty.elim)
    (D := D) (contracts := contracts) (m := claims) ok (by intros; contradiction) rfl 0 0)
  let L := S.logic
  let w := initial mem
  have possible : Valid ((statics_bytes Empty (withStatic item) (placement true) [item] ∗ key)
      ∗ L.mint ∗ everything L w 0) := by
    change Valid ((statics_bytes Empty (withStatic item) (placement true) [item] ∗ key) ∗
      L.mint ∗ (Stored.world Empty.elim claims emp ∗ Stored.law_slots Empty.elim claims)
      ∗ L.machine_state w 0)
    rw [← State.Fresh.with_ledger]
    unfold endowment client at init
    let extra := reserve Empty 1 ∗ first_log Empty ∗
      (State.obligations Empty 0 [] ∗ State.var Empty .locals 0 (.half .whole) []) ∗ setback_bound Empty ∗
      first_credits Empty 0 ∗ first_share Empty claims
    apply Valid.drop (P := extra)
    apply Valid.permute _ init
    unfold extra w L S
    ac_rfl
  have enough := (Assertions.frame grant (entails_refl key)).then'
    (prepare (fun _ => P) (fun _ => emp))
  exact possible.map enough

private theorem possible_at_ref (exclusive : Bool) {mem : Memory.Memory}
    (ok : Machine.initial_memory (program exclusive) (placement exclusive) = .done mem)
    : PossibleAt S.logic (initial mem) 0 State.Fresh.view (preFor exclusive) :=
  possible_static (item := flag exclusive) ok (reference_from_static exclusive)

private theorem possible_ref (exclusive : Bool)
    : Possible S.logic (preFor exclusive) := by
  obtain ⟨mem,ok⟩ := loaded exclusive
  exact (possible_at_ref exclusive ok).possible

private theorem readable_entry : Realized readLaws state around goal deref := by
  refine ⟨
    _,
    locals,[],
    ⟨binding readLaws⟩,
    fun _ _ => trivial,
    started,
    known,?_,
    possible_ref false
  ⟩
  intro i h
  change 1 ≤ i at h
  simp [locals, Nat.ne_of_gt h]

namespace StackForward
open Tests.Rust.Compatibility.External
open _root_.Rust.Storage

-- Use an Option-like report for a call that can return its argument or unwind.
private def ptr := Concrete.scalar .non_null
private def status := Concrete.instance_of 50 (to_args [ptr])

private def external : State.Contracts Empty where
  Ghost i := {v : Value // i = .call ⟨41,[]⟩ [v] status}
  fold _ _ := ⟨false,none,some .no_calls,false⟩
  pre _ _ z := Readable Empty D (.scalar .bool) z.val
  post _ _ z w :=
    given (w = outcome status (some z.val) ∨ w = outcome status none)
      (Readable Empty D (.scalar .bool) z.val)

private def setting := Stored.setting (C := Empty) Empty.elim D claims external

private def F : Frame D :=
  {
    frame with
      environment :=
        [
          some (.scalar (.int .u32)),
          some ptr,
          some (.instance_of 50 (to_args [.scalar (.int .u32)])),
          some status
        ]
      locals :=
        [
          .non_null,
          .int .u32,
          .non_null,
          .generic 3,
          .non_null,
          .non_null,
          .generic 3,
          .generic 3,
          .non_null,
          .non_null
        ]
        ++ scratchTypes
      result := status
  }

private def caller : Scene D setting :=
  {reader with target := rfl, typing := {reader.typing with frame := F}}

private def rules : HolderLaws caller :=
  whole_laws _ (fun _ => rfl)
    (fun _ _ _ => ⟨fun _ _ _ h => False.elim h,fun _ _ _ _ h => False.elim h⟩)
    (fun _ _ _ => ⟨fun _ _ _ _ => trivial,fun _ _ _ _ h => False.elim h⟩)

private theorem starts : Started F := by
  constructor
  intro i c h
  match i with
  | 0 | 2 | 4 | 5 | 8 | 9 => change some ptr = some c at h; cases h; rfl
  | 1 => change some (.scalar (.int .u32)) = some c at h; cases h; rfl
  | 3 | 6 | 7 => change some status = some c at h; cases h; rfl
  | _ + 10 => exact scratch_layout h rfl

private theorem possible : Realized rules state around goal lowered := by
  refine ⟨_,locals,[],⟨binding rules⟩,fun _ _ => trivial,starts,known,?_,possible_ref false⟩
  intro i h
  rw [Tests.Rust.Compatibility.External.parameters] at h
  simp [locals,Nat.ne_of_gt h]

private theorem wraps (v : Value) (h : HasType D ptr v)
    : HasType D status (success status v) := by
  obtain ⟨_,bytes,enc⟩ := h
  refine ⟨rfl,overwrite (range 0 8) bytes (fun _ => .uninit),?_⟩
  change (((layout_for D ptr).encode 0 v >>= fun b => some (overwrite (range 0 8) b
    (fun _ => .uninit))) >>= fun bs => some bs) = _
  rw [enc]
  rfl

private theorem input
    : ReferenceInput caller state around lowered 0
        (Readable Empty D (.scalar .bool)) false [(0,.scalar .bool)] := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,?_,.whole,?_⟩
  · rw [show lowered.result = .generic 3 by decide +kernel]; rfl
  · intro i hi
    rw [Tests.Rust.Compatibility.External.parameters] at hi
    obtain rfl : i = 0 := by omega
    exact ⟨rfl,rfl,fun _ => rfl⟩
  · exact ⟨rfl,readRef.2,fun _ _ h => by contradiction,fun _ _ _ => entails_refl _⟩
  · intro _ _ _ _ bank _
    let R := State.space Empty
    exact ⟨R.unit,bank,R.comm (R.right_unit _),trivial,
      R.unit,bank,R.comm (R.right_unit _),trivial,trivial⟩

private theorem calls : Rust.SoundCalls caller (.registers (signature status)) := by
  refine ⟨fun _ _ _ h => False.elim h,?_,.empty rfl (fun _ => rfl)⟩
  intro site mem base vs types pointer
  obtain rfl := List.mem_singleton.mp mem
  change ArgumentTypes D [ptr] vs at types
  cases types with
  | @cons _ v _ _ hv more =>
      cases more
      let p := base 0
      have same : v = .ptr p := Option.some.inj (pointer 0 0 (.head _))
      subst v
      let cell := Readable Empty D (.scalar .bool) (.ptr p)
      simp only [List.map,lent,cells,Rust.Inputs.args,signature,sep_emp]
      refine ⟨⟨.ptr p,rfl⟩,emp,⟨fun _ => rfl,.inl trivial⟩,?_,?_,?_⟩
      · exact entails_refl _
      · intro bad; contradiction
      intro w
      change Entails (given (w = outcome status (some (.ptr p)) ∨ w = outcome status none) cell ∗ emp)
        (given (HasType D status w ∧ (ResultRule.reportAlias ptr 0).Holds D status [.ptr p] w)
          (cell ∗ emp))
      rw [sep_emp,sep_emp]
      rintro view bank ⟨rfl | rfl,kept⟩
      · exact ⟨⟨wraps _ hv,some _,rfl,by rintro a eq; cases eq; exact ⟨hv,rfl⟩⟩,kept⟩
      · exact ⟨⟨⟨rfl,_,rfl⟩,none,rfl,by intro a eq; contradiction⟩,kept⟩

-- A different root cannot supply this call's readable argument.
example (callee params result)
    : ¬ CallSite (signature status) [.root 1] callee params result := by
  intro site
  cases site with
  | plain h => contradiction
  | cell h _ src =>
      obtain rfl := List.mem_singleton.mp h
      have bad := (src 0 0 (.head _)).2
      simp at bad

-- Keep the frame and input fixed while removing all external contracts.
private def noCallsScene : Scene D S :=
  {reader with typing := {reader.typing with frame := F}}

example : ¬ Rust.SoundCalls noCallsScene (.registers (signature status)) := by
  intro ok
  obtain ⟨z,_⟩ := ok.2.1 ⟨⟨41,[]⟩,[ptr],status,[(0,0)]⟩ (.head _)
    (fun _ => pointer) [.ptr pointer] (.cons ⟨rfl,_,rfl⟩ .nil)
    (by rintro n i h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h); rfl)
  exact Empty.elim z

def Verified (src : Rust.MIR.Function) : Prop :=
  Rust.Translation.embeddedFunction #[src] interface 0 = some lowered
  ∧ instantiate D lowered.generics [] = some F.environment
  ∧ Realized rules state around goal lowered
  ∧ Rust.BorrowSafe
      ((Tests.Rust.Compatibility.External.evidence 0).openSource #[src] interface 0)
      lowered
  ∧ Safe rules state around goal
      (.about .to_go_on (.before_body lowered.body .in_function))

theorem verified : Verified (Tests.Rust.Routes.Call.forward 21) :=
  ⟨found,by decide +kernel,possible,forward_entry input wraps calls⟩

end StackForward

-- A real checker world forces Setup to inspect the first instruction
-- for any graph. A direct load has no dispatch prologue.
private theorem no_read_setup (count : Nat) (g : Graph Rust.Borrow.Flow.Step)
    : ¬ Rust.Compatibility.ResourcesFor readLaws state around goal
          (readFlow readSource) deref count g := by
  intro resources
  obtain ⟨W, l, ended, ⟨hw⟩, hg, start, knows, _⟩ := readable_entry
  have setup := resources W hw hg ended start l knows
  cases setup

def VerifiedRead (src : Rust.MIR.Function) :=
  Tests.Rust.Translation.result src = some deref
  ∧ Covered (some deref) (readEvidence src) readOnly
  ∧ Rust.BorrowSafe (readFlow src) deref
  ∧ ¬ Safe rawLaws state around goal
        (.about .to_go_on (.before_body deref.body .in_function))
  ∧ Realized readLaws state around goal deref
  ∧ Safe readLaws state around goal
      (.about .to_go_on (.before_body deref.body .in_function))
  ∧ ∀ count g,
      ¬ Rust.Compatibility.ResourcesFor readLaws state around goal (readFlow src) deref
          count g

theorem verified_read : VerifiedRead readSource :=
  ⟨
    readLowering,
    readCovered,
    ⟨_,readChecked⟩,
    dangling_load,
    readable_entry,
    read_safe,
    no_read_setup
  ⟩

-- Fresh compiler outputs instantiate both the read-through and the
-- return-a-reference cases. Only the load temporaries lack Rust slots.
private def borrowRead : Rust.MIR.Function :=
  let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
  let borrow : Miri.MIR.Statement :=
    ⟨info, .Assign ⟨2,#[]⟩ (.Ref .Erased .Shared ⟨1,#[.Deref]⟩)⟩
  let get :=
    fun i j =>
      Miri.MIR.Statement.mk info (.Assign ⟨j,#[]⟩ (.Use (.Copy ⟨i,#[.Deref]⟩) .Yes))
  ⟨
    "borrow_read",
    0,
    #[.bool,.ref .Mut 0,.ref .Not 0],
    ⟨
      .Runtime .Optimized,
      1,
      none,
      #[0,1,2,0],
      #[⟨#[borrow,get 2 3,get 1 0],⟨info,.Return⟩,false⟩]
    ⟩,
    #[]
  ⟩

private def asShared : Rust.MIR.Function :=
  let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
  let borrow : Miri.MIR.Statement :=
    ⟨info, .Assign ⟨0,#[]⟩ (.Ref .Erased .Shared ⟨1,#[.Deref]⟩)⟩
  ⟨
    "as_shared",
    0,
    #[.bool,.ref .Not 0,.ref .Mut 0],
    ⟨.Runtime .Optimized,1,none,#[1,2],#[⟨#[borrow],⟨info,.Return⟩,false⟩]⟩,
    #[]
  ⟩

private def child : Rvalue := .address_of (.deref (.copy 0) .bool)

private def twoLoads : Language.Function :=
  ⟨
    ⟨0,boolRefTerms⟩,[.non_null],
    .bool,[.bool,.non_null,.bool,.bool,.bool] ++ scratchTypes,
    .assign 2 child
    ⨾ .assign 4 (.load (.deref (.copy 2) .bool))
    ⨾ .assign 3 (.operand (.copy 4))
    ⨾ .assign 5 (.load (.deref (.copy 0) .bool))
    ⨾ .assign 1 (.operand (.copy 5))
    ⨾ .return (.copy 1)
    ⨾ .skip
  ⟩

private def returnChild : Language.Function :=
  ⟨
    ⟨0,boolRefTerms⟩,[.non_null],
    .non_null,
    .non_null :: scratchTypes,
    .assign 1 child ⨾ .return (.copy 1) ⨾ .skip
  ⟩

private structure Contract where
  own : Value → State.Pred Empty
  possible : Possible S.logic (preOf own)

private def boolRef (exclusive : Bool) : Contract :=
  ⟨owned exclusive (.number 8),possible_ref exclusive⟩

private def withFrame (F : Frame D) (post : Value → State.Pred Empty) (arg : Contract)
    : Scene D S :=
  {
    sceneWith (fun _ => arg.own) post with
      typing := {reader.typing with frame := F, post := post}
  }

private def refLaws (F : Frame D) (post : Value → State.Pred Empty) (arg : Contract)
    : HolderLaws (withFrame F post arg) :=
  whole_laws _ (fun _ => rfl)
    (fun _ _ _ => ⟨fun _ _ _ h => False.elim h,fun _ _ _ _ h => False.elim h⟩)
    (fun _ _ _ => ⟨fun _ _ _ _ => trivial,fun _ _ _ _ h => False.elim h⟩)

private theorem realizedRef {A : Contract} {F : Frame D}
    {post : Value → State.Pred Empty} {f : Language.Function}
    (count : f.parameters.length = 1) (ok : Started F)
    : Realized (refLaws F post A) state around goal f := by
  refine ⟨_,locals,[],⟨binding (refLaws F post A)⟩,fun _ _ => trivial,
    ok,known,?_,A.possible⟩
  intro i h
  rw [count] at h
  simp [locals,Nat.ne_of_gt h]

private def refPerms (i : Local) (path : Path) : Permissions :=
  ⟨i ≠ 0 ∨ Side.behind ∈ path, i = 0 ∧ Side.behind ∈ path⟩

private abbrev Track := Rust.MIR.Function → Local → Option (List (List Use))
private def direct : Track := fun src => paths src none

private def events (track : Track) (src : Rust.MIR.Function) (f : Language.Function)
    (i : Local)
    : Option (List (List Use)) :=
  if i < src.body.locals.size then
    track src i
  else if i + scratchTypes.length < (local_types f).length then
    some [[⟨[],.write⟩,⟨[],.copy⟩]]
  else
    some [[]]

private def refEvidence (track : Track) (src : Rust.MIR.Function) : Describes Use :=
  fun b i xs =>
    ∃ f,
      Tests.Rust.Translation.result src = some f
      ∧ f.body = b
      ∧ events track src f i = some [xs]

private def twoTraces : Traces :=
  before (some (0,⟨[.behind], .share 1⟩))
    (before (some (2,⟨[],.write⟩))
      (before (some (2,⟨[.behind],.copy⟩))
        (before (some (4,⟨[],.write⟩))
          (before (some (4,⟨[],.copy⟩))
            (before (some (3,⟨[],.write⟩))
              (before (some (0,⟨[.behind],.copy⟩))
                (before (some (5,⟨[],.write⟩))
                  (before (some (5,⟨[],.copy⟩))
                    (before (some (1,⟨[],.write⟩))
                      (before (some (1,⟨[],.move⟩)) (fun _ => [])))))))))))

private def childTraces : Traces :=
  before (some (0,⟨[.behind], .share 1⟩))
    (before (some (1,⟨[],.write⟩)) (before (some (1,⟨[],.move⟩)) (fun _ => [])))

private def twoFrame := {frame with locals := local_types twoLoads}

private def childFrame :=
  {frame with locals := local_types returnChild, result := .scalar .non_null}

-- Return two disjoint shares at the address in the result. A caller
-- can keep one and pass the other to the reader of the shared child.
private def sharedPost (r : Value) : State.Pred Empty :=
  Readable Empty D (.scalar .bool) r ∗ Readable Empty D (.scalar .bool) r

private theorem twoBody {exclusive : Bool}
    : Through (withFrame twoFrame (fun _ => emp) (boolRef exclusive)) (.scalar .bool)
        exclusive [0] twoLoads.body twoTraces := by
  refine .project (i := 0) (j := 2) (k := 1) (.head _) (.inl rfl)
    (.base (ty := .bool) rfl) .base rfl ?_
  refine .read (i := 2) (j := 4) (.head _) (.base (ty := .bool) rfl) .whole rfl rfl ?_
  refine .assign (d := .scalar .bool) (j := 3) rfl (.read rfl (.inl rfl)) ?_
  refine .read (i := 0) (start := 0) (j := 5) (by decide) (.base (ty := .bool) rfl) .whole
    rfl rfl ?_
  refine .finish (.assign (c := .scalar .bool) rfl (.read rfl (.inl rfl))
    (.ret (.read rfl (.inr rfl)))) ?_
  intro _ _ _ _ bank _
  let R := State.space Empty
  exact ⟨R.unit,bank,R.comm (R.right_unit _),trivial,
    R.unit,bank,R.comm (R.right_unit _),trivial,trivial⟩

private theorem childBody {exclusive : Bool}
    : Through (withFrame childFrame sharedPost (boolRef exclusive)) (.scalar .bool)
        exclusive [0] returnChild.body childTraces := by
  refine .project (i := 0) (j := 1) (k := 1) (.head _) (.inl rfl) (.base (ty := .bool) rfl) .base rfl ?_
  refine .returnRef (i := 1) (off := 0) (.head _) (.inr rfl) rfl ?_
  intro r _ u bank haveRef
  let R := State.space Empty
  exact ⟨R.unit,bank,R.comm (R.right_unit _),trivial,
    R.unit,bank,R.comm (R.right_unit _),trivial,
    share_readable u bank (as_readable (exclusive := exclusive) u bank (discard _ _ haveRef))⟩

def VerifiedThrough (src : Rust.MIR.Function) (f : Language.Function) (F : Frame D)
    (post : Value → State.Pred Empty) (A : Contract)
    (track : Track := direct) :=
  Tests.Rust.Translation.result src = some f
  ∧ Covered (some f) (refEvidence track src) refPerms
  ∧ Realized (refLaws F post A) state around goal f
  ∧ Safe (refLaws F post A) state around goal
      (.about .to_go_on (.before_body f.body .in_function))

private theorem verifyThrough {track : Track} {A : Contract} {src : Rust.MIR.Function}
    {f : Language.Function} {F : Frame D} {post : Value → State.Pred Empty} {xs : Traces}
    (lowered : Tests.Rust.Translation.result src = some f)
    (same : F.locals = local_types f) (arg : f.parameters.length = 1)
    (ty : local_type F 0 = some (.scalar .non_null))
    (out : concrete (context_for F) f.result = some F.result) (ok : Started F)
    (body : Using (withFrame F post A) A.own [0] f.body xs)
    (trace : ∀ i, i < (local_types f).length → events track src f i = some [xs i])
    (allowed
      : ∀ i,
          i < (local_types f).length → AcceptsFrom (refPerms i) (decide (i < 1)) (xs i))
    : VerifiedThrough src f F post A track := by
  have follows (i : Nat) (hi : i < (local_types f).length) (ys : List Use) :
      refEvidence track src f.body i ys ↔ ys = xs i := by
    simp [refEvidence,lowered,trace i hi,eq_comm]
  have coverage : Covered (some f) (refEvidence track src) refPerms := by
    refine ⟨f,rfl,?_⟩
    intro i hi
    refine ⟨⟨_,(follows i hi _).mpr rfl⟩,?_⟩
    intro ys hy
    rw [(follows i hi _).mp hy,arg]
    exact allowed i hi
  refine ⟨lowered,coverage,realizedRef arg ok,?_⟩
  refine projected_safety ?_ (i := 0) (by rw [arg]; decide) ty ?_ body
    (fun i hi => (follows i hi _).mpr rfl) coverage
  · refine ⟨same,out,?_⟩
    intro i hi
    rw [arg] at hi
    obtain rfl : i = 0 := by omega
    exact ⟨rfl,rfl,fun _ => ty⟩
  · exact ⟨rfl, readRef.free, fun _ _ h => by contradiction, fun _ _ _ => entails_refl _⟩

def VerifiedReborrows (reads child : Rust.MIR.Function) :=
  ∀ exclusive,
    VerifiedThrough reads twoLoads twoFrame (fun _ => emp) (boolRef exclusive)
    ∧ VerifiedThrough child returnChild childFrame sharedPost (boolRef exclusive)

theorem verified_reborrows : VerifiedReborrows borrowRead asShared := by
  intro exclusive
  constructor
  · refine verifyThrough (by decide +kernel) rfl rfl rfl rfl ?_ twoBody ?_ ?_
    · constructor
      intro i c h
      match i with
      | 0 | 2 => change some (.scalar .non_null) = some c at h; cases h; rfl
      | 1 | 3 | 4 | 5 => change some (.scalar .bool) = some c at h; cases h; rfl
      | _ + 6 => exact scratch_layout h rfl
    · intro i h
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
    · intro i h
      by_cases active : i < 6
      case neg =>
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt active)
        rw [Nat.add_comm]
        trivial
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨⟨trivial,by simp⟩,initial_allowed _,⟨.inr (.head _),by simp⟩,?_,trivial⟩
        have h : ∀ q, Rust.Borrow.CanRead
            (advance (fun _ => Rust.Borrow.available) ⟨[.behind],.share 1⟩ q) := by
          intro q
          simp only [Rust.Borrow.Places.advance]
          split <;> exact ⟨rfl,rfl⟩
        exact ⟨fun p _ _ => h p, fun _ => h _⟩
      · exact ⟨⟨trivial, by simp⟩, initial_allowed _, trivial⟩
      · exact ⟨⟨.inl (by decide),by simp⟩,initial_allowed _,trivial⟩
      · trivial
      · exact ⟨⟨.inl (by decide),by simp⟩,initial_allowed _,trivial⟩
      · exact ⟨⟨.inl (by decide),by simp⟩,initial_allowed _,trivial⟩
  · refine verifyThrough (by decide +kernel) rfl rfl rfl rfl ?_ childBody ?_ ?_
    · constructor
      intro i c h
      match i with
      | 0 | 1 => change some (.scalar .non_null) = some c at h; cases h; rfl
      | _ + 2 => exact scratch_layout h rfl
    · intro i h
      match i with
      | 0 | 1 | _ + 2 => rfl
    · intro i h
      by_cases active : i < 2
      case neg =>
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt active)
        rw [Nat.add_comm]
        trivial
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> exact ⟨⟨trivial,by simp⟩,initial_allowed _,trivial⟩

private def storeSource : Rust.MIR.Function :=
  let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
  let put : Miri.MIR.Statement :=
    ⟨
      info,
      .Assign ⟨1,#[.Deref]⟩ (.Use (.Constant ⟨⟨0⟩,none,.Val (.Scalar (.Int 1 1)) 0⟩) .Yes)
    ⟩
  let get : Miri.MIR.Statement := ⟨info,.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨1,#[.Deref]⟩) .Yes)⟩
  ⟨
    "store_read",
    0,
    #[.bool,.ref .Mut 0],
    ⟨.Runtime .Optimized,1,none,#[0,1],#[⟨#[put,get],⟨info,.Return⟩,false⟩]⟩,
    #[]
  ⟩

private def storeFn : Language.Function :=
  ⟨
    ⟨0,boolRefTerms⟩,[.non_null],
    .bool,[.bool,.bool,.bool] ++ scratchTypes,
    .assign 2 (.operand (.constant .bool 1))
    ⨾ .store (.deref (.copy 0) .bool) (.copy 2)
    ⨾ .assign 3 (.load (.deref (.copy 0) .bool))
    ⨾ .assign 1 (.operand (.copy 3))
    ⨾ .return (.copy 1)
    ⨾ .skip
  ⟩

private def storeFrame := {frame with locals := local_types storeFn}

private def writeReadTraces (dst src : Path) : Traces :=
  before (some (2,⟨[],.write⟩))
    (before (some (2,⟨[],.copy⟩))
      (before (some (0,⟨dst,.write⟩))
        (before (some (0,⟨src,.copy⟩))
          (before (some (3,⟨[],.write⟩))
            (before (some (3,⟨[],.copy⟩))
              (before (some (1,⟨[],.write⟩))
                (before (some (1,⟨[],.move⟩)) (fun _ => []))))))))

private def storeTraces := writeReadTraces [.behind] [.behind]

private def storePost (_ : Value) := someA (Writable Empty D (.scalar .bool))

example (v : Value)
    : Entails (Writable Empty D (.scalar .bool) v ∗ Readable Empty D (.scalar .bool) v)
        never :=
  writable_exclusive (Nat.zero_lt_succ _)

private theorem storeBody
    : Through (withFrame storeFrame storePost (boolRef true)) (.scalar .bool) true
        [0] storeFn.body storeTraces := by
  refine .assign (d := .scalar .bool) (j := 2) (event := none) rfl
    (.constant (v := .bool true) rfl ⟨rfl,_,rfl⟩) ?_
  refine .store (i := 0) (src := .copy 2) (.head _) (.base (ty := .bool) rfl) .whole rfl
    Rust.References.Write.bool_storable (.read rfl (.inl rfl)) ?_
  refine .read (i := 0) (j := 3) (.head _) (.base (ty := .bool) rfl) .whole rfl rfl ?_
  refine .finish (.assign (c := .scalar .bool) rfl (.read rfl (.inl rfl))
    (.ret (.read rfl (.inr rfl)))) ?_
  intro r _ _ u bank h
  let R := State.space Empty
  exact ⟨R.unit,bank,R.comm (R.right_unit _),trivial,
    R.unit,bank,R.comm (R.right_unit _),trivial,r,discard u bank h⟩

private theorem storeStarted : Started storeFrame := by
  constructor
  intro i c h
  match i with
  | 0 => change some (.scalar .non_null) = some c at h; cases h; rfl
  | 1 | 2 | 3 => change some (.scalar .bool) = some c at h; cases h; rfl
  | _ + 4 => exact scratch_layout h rfl

private def put : Request :=
  .plain (.store pointer 1 1 (number_bytes x86_64.endianness 1 1 .no_provenance))

private def storeCode : Code Flow :=
  code_at storeFrame locals .to_go_on
    (.before_body storeFn.body (Stack.in_function (R := State.space Empty)))

-- Follow the actual request continuations in the populated machine.
private def StoreRun :=
  ∃ mem before next out after,
  ∃ k : Unit → Code Flow,
    Machine.initial_memory (program true) (placement true) = .done mem
    ∧ PossibleAt S.logic (initial mem) 0 State.Fresh.view (preFor true)
    ∧ Memory.load_bytes mem pointer 1 1 = .done before
    ∧ (bool_layout x86_64).decode before = some (.bool false)
    ∧ Trees.root storeCode = .op (.inl (.on_world put)) k
    ∧ Machine.perform D.target 0 put () (initial mem) = .done ((),next)
    ∧ Machine.perform D.target 0 (.plain (.load pointer 1 1)) () next = .done (after,out)
    ∧ Rust.References.Read.Responds (k ()) (.plain (.load pointer 1 1)) after
        (.returning (.bool true))

private theorem store_run : StoreRun := by
  let ctx := context_for storeFrame
  let tys := storeFrame.locals
  let ps := Statement.store (.deref (.copy 0) .bool) (.copy 2)
  let rest := Body.seq (.assign 3 (.load (.deref (.copy 0) .bool)))
    (.assign 1 (.operand (.copy 3)) ⨾ .return (.copy 1) ⨾ .skip)
  let l := Denotation.update locals 2 (.bool true)
  let done := fun x : Flow => (Trees.pure x : Code Flow)
  have start : storeCode = ((run_statement ctx tys ps l >>= and_then (run_body ctx tys rest)) >>= done) := by
    change ((run_statement ctx tys (.assign 2 (.operand (.constant .bool 1))) locals >>=
      and_then (run_body ctx tys (.seq ps rest))) >>= done) = _
    rw [Rust.Proofs.bind_return
      (t := run_statement ctx tys (.assign 2 (.operand (.constant .bool 1))) locals)
      (a := Flow.normally l) rfl]
    rfl
  have writes : Rust.References.Read.Responds (run_statement ctx tys ps l) put () (.normally l) :=
    ⟨_,rfl,rfl⟩
  obtain ⟨k,store,ok⟩ := writes
  rw [StoreRun,start]
  refine ⟨_,_,_,_,_,_,rfl,possible_at_ref true rfl,rfl,rfl,
    Rust.Proofs.bind_operation (Rust.Proofs.bind_operation store _) _,rfl,rfl,?_⟩
  rw [Rust.Proofs.bind_return ok]
  exact ⟨_,rfl,rfl⟩

-- An ordinary read share admits an immutable static where this exact
-- store faults. Keep the same body, access trace and return contract.
private theorem read_only_store
    : ¬ Safe (refLaws storeFrame storePost (boolRef false)) state around goal
          (.about .to_go_on (.before_body storeFn.body .in_function)) := by
  intro safe
  have step : ∃ k, Trees.root storeCode = .op (.inl (.on_world put)) k :=
    first_request _ _ rfl
  obtain ⟨_,request⟩ := step
  have fault : ∃ mem, Machine.initial_memory (program false) (placement false) = .done mem ∧
      Machine.perform D.target 0 put () (initial mem) = .undefined := ⟨_,rfl,rfl⟩
  obtain ⟨mem,ok,bad⟩ := fault
  exact safe.request_defined (ended := []) (binding (refLaws storeFrame storePost (boolRef false)))
    (fun _ _ => trivial) storeStarted known trivial (possible_at_ref false ok) request () bad

def VerifiedStore (src : Rust.MIR.Function) :=
  VerifiedThrough src storeFn storeFrame storePost (boolRef true)
  ∧ StoreRun
  ∧ ¬ Safe (refLaws storeFrame storePost (boolRef false)) state around goal
        (.about .to_go_on (.before_body storeFn.body .in_function))

private theorem writeReadAllowed (dst src : Path) (i : Nat) (_h : i < 12)
    : AcceptsFrom (refPerms i) (decide (i < 1))
        (writeReadTraces (.behind :: dst) (.behind :: src) i) := by
  by_cases active : i < 4
  case neg =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt active)
    rw [Nat.add_comm]
    trivial
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · refine ⟨⟨⟨rfl,.head _⟩,by simp⟩,initial_allowed _,⟨.inr (.head _),by simp⟩,?_,trivial⟩
    have reset : advance (fun _ => Rust.Borrow.available) ⟨.behind :: dst,.write⟩ =
        fun _ => Rust.Borrow.available := by
      funext p
      simp [Rust.Borrow.Places.advance]
    rw [reset]
    exact initial_allowed _
  · exact ⟨⟨trivial,by simp⟩,initial_allowed _,trivial⟩
  · exact ⟨⟨.inl (by decide),by simp⟩,initial_allowed _,trivial⟩
  · exact ⟨⟨.inl (by decide),by simp⟩,initial_allowed _,trivial⟩

theorem verified_store : VerifiedStore storeSource := by
  refine ⟨
    verifyThrough (by decide +kernel) rfl rfl rfl rfl storeStarted storeBody ?_ ?_,
    store_run,
    read_only_store
  ⟩
  · intro i h
    match i with
    | 0 | 1 | 2 | 3 | _ + 4 => rfl
  · exact writeReadAllowed [] []

-- Both fields live in one tuple allocation. Only the selected byte is
-- handed to the store. The sibling remains available to the load.
private def pairTy : Concrete := .instance_of 2 (to_args [.scalar .bool,.scalar .bool])

private def pairTerms : List Term :=
  [.type_term .bool,.named_term 2 [0,0],.type_term .non_null]

private def pairEnv : Environment :=
  [some (.scalar .bool),some pairTy,some (.scalar .non_null)]

private def pairShape := (shape_of D pairTy).getD (array_shape unit_layout 0)
private def parts := pairShape.variants[0]?.getD []

private def pairOwn : Value → State.Pred Empty
  | .ptr p =>
      Writable Empty D (.scalar .bool) (.ptr p)
      ∗ Writable Empty D (.scalar .bool) (.ptr (offset_by p 1))
  | _ => never

private def firstPair : Static :=
  ⟨
    0,
    pairTerms,
    .generic 1,
    .aggregate_constant (.generic 1) 0
      (.next_constant (.scalar_constant .bool 1)
        (.next_constant (.scalar_constant .bool 0) .no_constants)),
    true
  ⟩

private theorem pairStatic
    : Entails
        (statics_bytes Empty (withStatic firstPair) (placement true) [firstPair])
        (pairOwn (.ptr pointer)) := by
  apply discard.then'
  rintro u r ⟨⟨env,l,xs,terms,layout,encoded,_⟩,p,addr,bytes⟩
  change some pointer = some p at addr
  obtain rfl := Option.some.inj addr
  change some pairEnv = some env at terms
  obtain rfl := Option.some.inj terms
  change some (layout_for D pairTy) = some l at layout
  obtain rfl := Option.some.inj layout
  let data := (initial_bytes (withStatic firstPair) (placement true) firstPair
    ⟨D,pairEnv⟩ (layout_for D pairTy)).getD (fun _ => .uninit)
  change some data = some xs at encoded
  obtain rfl := Option.some.inj encoded
  change (State.bytes_at Empty .whole pointer (1+1) data).holds u r at bytes
  rw [bytes_append] at bytes
  obtain ⟨a,b,j,x,y⟩ := bytes
  exact ⟨a,b,j,⟨pointer,.whole,data,⟨rfl,rfl,.bool true,rfl,⟨rfl,_,rfl⟩⟩,x⟩,
    ⟨offset_by pointer 1,.whole,from_offset 1 data,⟨rfl,rfl,.bool false,rfl,⟨rfl,_,rfl⟩⟩,y⟩⟩

private def pairRef : Contract :=
  ⟨pairOwn,(possible_static (item := firstPair) rfl pairStatic).possible⟩

private def fieldSource : Rust.MIR.Function :=
  let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
  let put : Miri.MIR.Statement :=
    ⟨
      info,
      .Assign ⟨1,#[.Deref,.Field 1 0]⟩
        (.Use (.Constant ⟨⟨0⟩,none,.Val (.Scalar (.Int 1 1)) 0⟩) .Yes)
    ⟩
  let get : Miri.MIR.Statement :=
    ⟨info,.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨1,#[.Deref,.Field 0 0]⟩) .Yes)⟩
  ⟨
    "field_write",
    0,
    #[.bool,.aggregate (.tuple 2) [0,0],.ref .Mut 1],
    ⟨.Runtime .Optimized,1,none,#[0,2],#[⟨#[put,get],⟨info,.Return⟩,false⟩]⟩,
    #[]
  ⟩

private def memberPlace (i : Nat) := Place.field_of (.deref (.copy 0) (.generic 1)) 0 i

private def fieldFn : Language.Function :=
  ⟨
    ⟨0,pairTerms⟩,[.non_null],
    .bool,[.bool,.bool,.bool] ++ scratchTypes,
    .assign 2 (.operand (.constant .bool 1))
    ⨾ .store (memberPlace 1) (.copy 2)
    ⨾ .assign 3 (.load (memberPlace 0))
    ⨾ .assign 1 (.operand (.copy 3))
    ⨾ .return (.copy 1)
    ⨾ .skip
  ⟩

private def fieldFrame := {storeFrame with environment := pairEnv}
private def fieldsPost (_ : Value) := someA pairOwn
private def fieldTraces := writeReadTraces (.behind :: field 1) (.behind :: field 0)

private theorem memberProjection (n : Nat) (h : n < 2)
    : Projection fieldFrame 0 (memberPlace n) (.behind :: field n) (.scalar .bool) n := by
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl
  · exact .fieldOf (shape := pairShape) (fields := parts) (part := ⟨0,bool_layout x86_64⟩)
      (types := [.scalar .bool,.scalar .bool]) (.base (c := pairTy) rfl) rfl rfl rfl rfl rfl rfl
  · exact .fieldOf (shape := pairShape) (fields := parts) (part := ⟨1,bool_layout x86_64⟩)
      (types := [.scalar .bool,.scalar .bool]) (.base (c := pairTy) rfl) rfl rfl rfl rfl rfl rfl

private theorem fieldsBody
    : Using (withFrame fieldFrame fieldsPost pairRef) pairOwn [0] fieldFn.body
        fieldTraces := by
  refine .assign (d := .scalar .bool) (j := 2) (event := none) rfl
    (.constant (v := .bool true) rfl ⟨rfl,_,rfl⟩) ?_
  refine .store (i := 0) (src := .copy 2) (.head _) (memberProjection 1 (by decide))
    (fun p => ⟨_,sep_comm _ _⟩) rfl Rust.References.Write.bool_storable
    (.read rfl (.inl rfl)) ?_
  refine .read (i := 0) (j := 3) (exclusive := true) (.head _)
    (memberProjection 0 (by decide)) (fun p => ⟨_,rfl⟩) rfl rfl ?_
  refine .finish (.assign (c := .scalar .bool) rfl (.read rfl (.inl rfl))
    (.ret (.read rfl (.inr rfl)))) ?_
  intro r _ _ u bank h
  let R := State.space Empty
  exact ⟨R.unit,bank,R.comm (R.right_unit _),trivial,
    R.unit,bank,R.comm (R.right_unit _),trivial,r,discard u bank h⟩

-- The crate wrapper also checks declaration IDs using a hash map.
def VerifiedFields (src : Rust.MIR.Function) :=
  VerifiedThrough src fieldFn fieldFrame fieldsPost pairRef

theorem verified_fields : VerifiedFields fieldSource := by
  refine verifyThrough (by decide +kernel) rfl rfl rfl rfl ?_ fieldsBody ?_ ?_
  · constructor
    intro i c h
    match i with
    | 0 => change some (.scalar .non_null) = some c at h; cases h; rfl
    | 1 | 2 | 3 => change some (.scalar .bool) = some c at h; cases h; rfl
    | _ + 4 => exact scratch_layout h rfl
  · intro i h
    match i with
    | 0 | 1 | 2 | 3 | _ + 4 => rfl
  · exact writeReadAllowed (field 1) (field 0)

private def afterLastUse : Track :=
  fun src i => do
    let es ← ordered src
    let full ← firstBorrow es
    return [onLocal i full]

private def lastSource (late : Bool) : Rust.MIR.Function :=
  let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
  let take : Miri.MIR.Statement :=
    ⟨info,.Assign ⟨2,#[]⟩ (.Ref .Erased .Shared ⟨1,#[.Deref]⟩)⟩
  let put : Miri.MIR.Statement :=
    ⟨
      info,
      .Assign ⟨1,#[.Deref]⟩ (.Use (.Constant ⟨⟨0⟩,none,.Val (.Scalar (.Int 1 1)) 0⟩) .Yes)
    ⟩
  let get : Miri.MIR.Statement := ⟨info,.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨2,#[.Deref]⟩) .Yes)⟩
  let code := if late then #[take,put,get] else #[take,get,put]
  ⟨
    "last_child",
    0,
    #[.bool,.ref .Mut 0,.ref .Not 0],
    ⟨.Runtime .Optimized,1,none,#[0,1,2],#[⟨code,⟨info,.Return⟩,false⟩]⟩,
    #[]
  ⟩

-- Per-local traces alone cannot distinguish the two orders.
example (i : Local)
    : paths (lastSource true) none i = paths (lastSource false) none i := by
  match i with
  | 0 | 1 | 2 => decide +kernel
  | i + 3 =>
      have outside (late : Bool) : localBlock (lastSource late) none (i + 3) 0 = none := by
        have beyond : i + 3 ≥ (lastSource late).body.locals.size := by
          change i + 3 ≥ 3
          exact Nat.le_add_left 3 i
        simp [localBlock,beyond,guard]
      change walk (localBlock (lastSource true) none (i + 3)) 2 0 = walk (localBlock (lastSource false) none (i + 3)) 2 0
      rw [walk,walk,outside,outside]
      rfl

example : firstBorrow [(0,⟨[.behind],.share 1⟩),(2,⟨[],.write⟩),(2,⟨[],.copy⟩)] = none :=
  rfl

private def lastFn : Language.Function :=
  ⟨
    ⟨0,boolRefTerms⟩,[.non_null],
    .bool,[.bool,.non_null,.bool,.bool] ++ scratchTypes,
    .assign 2 child
    ⨾ .assign 3 (.load (.deref (.copy 2) .bool))
    ⨾ .assign 1 (.operand (.copy 3))
    ⨾ .assign 4 (.operand (.constant .bool 1))
    ⨾ .store (.deref (.copy 0) .bool) (.copy 4)
    ⨾ .return (.copy 1)
    ⨾ .skip
  ⟩

private def lastFrame := {frame with locals := local_types lastFn}

private def lastTraces : Traces :=
  before (some (0,⟨[.behind],.share 1⟩))
    (before (some (2,⟨[],.write⟩))
      (before (some (2,⟨[.behind],.copy⟩))
        (before (some (3,⟨[],.write⟩))
          (before (some (0,release 1))
            (before (some (3,⟨[],.copy⟩))
              (before (some (1,⟨[],.write⟩))
                (before (some (4,⟨[],.write⟩))
                  (before (some (4,⟨[],.copy⟩))
                    (before (some (0,⟨[.behind],.write⟩))
                      (before (some (1,⟨[],.move⟩)) (fun _ => [])))))))))))

private theorem lastBody
    : Through (withFrame lastFrame storePost (boolRef true)) (.scalar .bool) true
        [0] lastFn.body lastTraces := by
  refine .project (i := 0) (j := 2) (k := 1) (.head _) (.inl rfl)
    (.base (ty := .bool) rfl) .base rfl ?_
  refine .read (i := 2) (j := 3) (.head _) (.base (ty := .bool) rfl) .whole rfl rfl ?_
  refine .endLoan (i := 0) (k := 1) ?_
  refine .assign (d := .scalar .bool) (j := 1) rfl (.read rfl (.inl rfl)) ?_
  refine .assign (d := .scalar .bool) (j := 4) (event := none) rfl
    (.constant (v := .bool true) rfl ⟨rfl,_,rfl⟩) ?_
  refine .store (i := 0) (start := 0) (src := .copy 4) (by decide)
    (.base (ty := .bool) rfl) .whole rfl Rust.References.Write.bool_storable
    (.read rfl (.inl rfl)) ?_
  refine .finish (.ret (.read rfl (.inr rfl))) ?_
  intro r _ _ u bank h
  let R := State.space Empty
  exact ⟨R.unit,bank,R.comm (R.right_unit _),trivial,
    R.unit,bank,R.comm (R.right_unit _),trivial,r,discard u bank h⟩

def VerifiedLastUse (src : Rust.MIR.Function) :=
  VerifiedThrough src lastFn lastFrame storePost (boolRef true) afterLastUse

private theorem lastStarted : Started lastFrame := by
  constructor
  intro i c h
  match i with
  | 0 | 2 => change some (.scalar .non_null) = some c at h; cases h; rfl
  | 1 | 3 | 4 => change some (.scalar .bool) = some c at h; cases h; rfl
  | _ + 5 => exact scratch_layout h rfl

theorem verified_last_use : VerifiedLastUse (lastSource false) := by
  refine verifyThrough (by decide +kernel) rfl rfl rfl rfl lastStarted lastBody ?_ ?_
  · intro i h
    match i with
    | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl
  · intro i h
    by_cases active : i < 5
    case neg =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt active)
      rw [Nat.add_comm]
      trivial
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · refine ⟨⟨trivial,by simp⟩,initial_allowed _,⟨trivial,by simp [release]⟩,trivial,
        ⟨⟨rfl,.head _⟩,by simp⟩,?_,trivial⟩
      have ended : advance (advance (fun _ => Rust.Borrow.available) ⟨[.behind],.share 1⟩)
          (release 1) = fun _ => Rust.Borrow.available := by
        funext p
        simp only [Rust.Borrow.Places.advance,release]
        split <;> rfl
      rw [ended]
      exact initial_allowed _
    · exact ⟨⟨trivial,by simp⟩,initial_allowed _,trivial⟩
    all_goals exact ⟨⟨.inl (by decide),by simp⟩,initial_allowed _,trivial⟩

-- A write placed before the child read would still see the shared loan.
private theorem overlap_rejected
    : ¬ ∃ xs,
          afterLastUse (lastSource true) 0 = some [xs]
          ∧ AcceptsFrom (refPerms 0) true xs := by
  rintro ⟨xs,h,ok⟩
  change some [[⟨[.behind],.share 1⟩,⟨[.behind],.write⟩,release 1]] = some [xs] at h
  cases h
  have clear := (ok.2.2.2.1.2 [] (by simp)).2
  simp [Rust.Borrow.Places.advance] at clear

-- Synthetic MIR for the rejected ordering. No release is moved earlier.
-- The parent owns the bytes throughout this independent machine proof.
private def lateFn : Language.Function :=
  {
    lastFn with
      body :=
        (.assign 2 child
          ⨾ .assign 3 (.operand (.constant .bool 1))
          ⨾ .store (.deref (.copy 0) .bool) (.copy 3)
          ⨾ .assign 4 (.load (.deref (.copy 2) .bool))
          ⨾ .assign 1 (.operand (.copy 4))
          ⨾ .return (.copy 1)
          ⨾ .skip)
  }

private def lateTraces : Traces :=
  before (some (0,⟨[.behind],.share 1⟩))
    (before (some (2,⟨[],.write⟩))
      (before (some (3,⟨[],.write⟩))
        (before (some (3,⟨[],.copy⟩))
          (before (some (0,⟨[.behind],.write⟩))
            (before (some (2,⟨[.behind],.copy⟩))
              (before (some (4,⟨[],.write⟩))
                (before (some (0,release 1))
                  (before (some (4,⟨[],.copy⟩))
                    (before (some (1,⟨[],.write⟩))
                      (before (some (1,⟨[],.move⟩)) (fun _ => [])))))))))))

private theorem lateBody
    : Through (withFrame lastFrame storePost (boolRef true)) (.scalar .bool) true
        [0] lateFn.body lateTraces := by
  refine .project (i := 0) (j := 2) (k := 1) (.head _) (.inl rfl)
    (.base (ty := .bool) rfl) .base rfl ?_
  refine .assign (d := .scalar .bool) (j := 3) (event := none) rfl
    (.constant (v := .bool true) rfl ⟨rfl,_,rfl⟩) ?_
  refine .store (i := 0) (start := 0) (src := .copy 3) (by decide)
    (.base (ty := .bool) rfl) .whole rfl Rust.References.Write.bool_storable
    (.read rfl (.inl rfl)) ?_
  refine .read (i := 2) (j := 4) (.head _) (.base (ty := .bool) rfl) .whole rfl rfl ?_
  refine .endLoan (i := 0) (k := 1) ?_
  refine .finish (.assign (c := .scalar .bool) rfl (.read rfl (.inl rfl))
    (.ret (.read rfl (.inr rfl)))) ?_
  intro r _ _ u bank h
  let R := State.space Empty
  exact ⟨R.unit,bank,R.comm (R.right_unit _),trivial,
    R.unit,bank,R.comm (R.right_unit _),trivial,r,discard u bank h⟩

private def Separation (src : Rust.MIR.Function) (f : Language.Function)
    (F : Frame D) (post : Value → State.Pred Empty) (A : Contract) (xs : Traces) :=
  Tests.Rust.Translation.result src = some f
  ∧ (∀ i, i < (local_types f).length → events afterLastUse src f i = some [xs i])
  ∧ Realized (refLaws F post A) state around goal f
  ∧ Safe (refLaws F post A) state around goal
      (.about .to_go_on (.before_body f.body .in_function))
  ∧ ¬ Covered (some f) (refEvidence afterLastUse src) refPerms

private theorem separate {src : Rust.MIR.Function} {f : Language.Function}
    {F : Frame D} {post : Value → State.Pred Empty} {A : Contract} {xs : Traces}
    (code : Tests.Rust.Translation.result src = some f) (same : F.locals = local_types f)
    (arg : f.parameters.length = 1) (ty : local_type F 0 = some (.scalar .non_null))
    (out : concrete (context_for F) f.result = some F.result) (ok : Started F)
    (body : Using (withFrame F post A) A.own [0] f.body xs)
    (reject : ¬ ∃ ys, afterLastUse src 0 = some [ys] ∧ AcceptsFrom (refPerms 0) true ys)
    (orig : 0 < src.body.locals.size) (count : 0 < (local_types f).length)
    (evidence
      : ∀ i,
          i < (local_types f).length
          → events afterLastUse src f i = some [xs i]
            ∧ (fromEntry (decide (i < 1)) (xs i)).isSome = true)
    : Separation src f F post A xs := by
  refine ⟨code,fun i hi => (evidence i hi).1,realizedRef arg ok,?_,?_⟩
  · refine initialized_safety ?_ (i := 0) (by rw [arg]; decide) ty ?_ body ?_
    · refine ⟨same,out,?_⟩
      intro i hi
      rw [arg] at hi
      obtain rfl : i = 0 := by omega
      exact ⟨rfl,rfl,fun _ => ty⟩
    · exact ⟨rfl,readRef.free,fun _ _ h => by contradiction,fun _ _ _ => entails_refl _⟩
    · intro i hi
      change i < F.locals.length at hi
      rw [same] at hi
      rw [arg]
      exact (evidence i hi).2
  · rintro ⟨g,eq,covered⟩
    cases eq
    obtain ⟨⟨ys,h⟩,allowed⟩ := covered 0 count
    apply reject
    have seen : afterLastUse src 0 = some [ys] := by
      simpa [refEvidence,code,events,orig] using h
    refine ⟨ys,seen,?_⟩
    simpa [arg] using allowed ys h

theorem safe_with_live_loan
    : Separation (lastSource true) lateFn lastFrame
        storePost (boolRef true) lateTraces := by
  refine separate (by decide +kernel) rfl rfl rfl rfl lastStarted lateBody
    overlap_rejected (by decide) (by decide) ?_
  intro i hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => exact ⟨rfl,rfl⟩

namespace OrderedChild
open Rust.Borrow.Flow

private def fromMIR (late : Bool) :=
  Rust.Translation.borrowSource #[lastSource late] 0 refPerms (fun _ => False)

private def take : Loan := ⟨0,2,1,[.behind],false⟩

private def steps : List Step :=
  [
    .borrow take,
    .read 2 [.behind] false,
    -- Expiry falls between the load and the lowered result assignment.
    .finish 0 1,
    .write 1 [],
    .write 0 [.behind],
    .read 1 [] true
  ]

private theorem owner (e : Rust.Borrow.Flow.Environment)
    (same : e.origins 0 = some ⟨some (.input (0,[])),[],true⟩)
    : Via (fromMIR false) e 0 true :=
  ⟨⟨some (.input (0,[])),[],true⟩,true,same,⟨rfl,by simp⟩,rfl,fun _ => rfl⟩

private theorem checked : Checks (fromMIR false) lastFn (single steps) := by
  have graph : (fromMIR false).accesses lastFn 0 = some (steps.flatMap Step.source,[]) := by
    decide +kernel
  refine single_checks ?_ ?_ ?_
  · refine ⟨fun i => i = 0,rfl,?_⟩
    rintro _ rfl
    refine ⟨steps,[],rfl,graph,by simp,?_,?_,rfl,?_⟩
    · intro i u h
      simp [steps,Step.events,take,Loan.issue,Loan.bindChild,release] at h
      rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
    · simp [steps]
    · intro _ h; contradiction
  · refine ⟨⟨rfl,by decide,rfl,⟨?_,trivial⟩,trivial⟩,
      ⟨rfl,?_,trivial⟩,⟨take,false,rfl,rfl,by decide⟩,⟨rfl,trivial⟩,
      ⟨rfl,owner _ rfl,trivial⟩,⟨rfl,trivial⟩,trivial⟩
    · exact ⟨⟨some (.input (0,[])),[],true⟩,true,rfl,⟨rfl,by simp⟩,rfl,fun _ => rfl⟩
    · refine ⟨⟨some (.input (0,[])),[1],true⟩,false,rfl,⟨rfl,?_⟩,rfl,fun h => h⟩
      intro k hk
      obtain rfl := List.mem_singleton.mp hk
      exact ⟨take,rfl⟩
  · intro i hi
    obtain ⟨_,eq,cov⟩ := verified_last_use.2.1
    cases eq
    match i with
    | 0 | 1 | 2 =>
        apply (cov _ hi).2
        exact ⟨lastFn,verified_last_use.1,rfl,rfl⟩
    | _ + 3 => trivial

theorem read_first : Rust.BorrowSafe (fromMIR false) lastFn := ⟨_,checked⟩

-- The same typing rules admit both orders, independently of where a
-- borrow proof can end the loan. Only one order admits a borrow graph.
private theorem typed (late : Bool)
    : Rust.WellTyped lastFrame (fromMIR late) (if late then lateFn else lastFn)
        (.reference 0 true [(0,.scalar .bool)]) := by
  let load : List Rust.Borrow.Places.Event :=
    [(2,⟨[.behind],.copy⟩),(1,⟨[],.write⟩)]
  let store : List Rust.Borrow.Places.Event := [(0,⟨[.behind],.write⟩)]
  let row : List Rust.Borrow.Places.Event :=
    [(0,⟨[.behind],.share 1⟩),(2,⟨[],.write⟩)] ++
      (if late then store ++ load else load ++ store) ++ [(1,⟨[],.move⟩)]
  refine .direct (events := row) ?_ (by cases late <;> decide +kernel)
    (by cases late <;> rfl) ?_
  · cases late <;> refine .single (by decide) rfl rfl ?_ rfl <;>
      intro i hi _ <;> change i < 1 at hi <;> omega
  cases late <;> refine .borrow (m := false) (.base (ty := .bool) (c := .scalar .bool) rfl) rfl
    (.head _) rfl rfl ?_
  · refine .load (.base (ty := .bool) (c := .scalar .bool) rfl) rfl (.head _) rfl rfl rfl rfl rfl ?_
    refine .store (reads := []) (.base (ty := .bool) (c := .scalar .bool) rfl) rfl
      (.head _) rfl Rust.References.Write.bool_storable
      (.constant (v := .bool true) rfl ⟨rfl,_,rfl⟩) rfl rfl ?_
    exact .ret (move := true) (by decide) rfl
  · refine .store (reads := []) (.base (ty := .bool) (c := .scalar .bool) rfl) rfl
      (.head _) rfl Rust.References.Write.bool_storable
      (.constant (v := .bool true) rfl ⟨rfl,_,rfl⟩) rfl rfl ?_
    refine .load (.base (ty := .bool) (c := .scalar .bool) rfl) rfl (.head _) rfl rfl rfl rfl rfl ?_
    exact .ret (move := true) (by decide) rfl

-- Here the checked row supplies both the child pointer and the permission to
-- write. No scratch register or per-operation separation proof is in the row.
theorem read_first_safe
    : Safe (refLaws lastFrame storePost (boolRef true)) state around goal
        (.about .to_go_on (.before_body lastFn.body .in_function)) := by
  have input : ReferenceInput (withFrame lastFrame storePost (boolRef true)) state around
      lastFn 0 (Writable Empty D (.scalar .bool)) true [(0,.scalar .bool)] := by
    refine ⟨⟨rfl,rfl,?_⟩,
      ⟨rfl,readRef.free,fun _ _ h => by contradiction,fun _ _ _ => entails_refl _⟩,.whole,?_⟩
    · intro i hi
      change i < 1 at hi
      obtain rfl : i = 0 := by omega
      exact ⟨rfl,rfl,fun _ => rfl⟩
    · intro r _ _ u bank h
      let R := State.space Empty
      exact ⟨R.unit,bank,R.comm (R.right_unit _),trivial,
        R.unit,bank,R.comm (R.right_unit _),trivial,r,discard u bank h⟩
  exact type_soundness _ _ _ (typed false) (.reference input) .reference read_first
    (by intro _ _ h; cases h)

-- This exclusion quantifies over every graph, including any proposal to
-- release the loan immediately before the write.
theorem write_first : ¬ Rust.BorrowSafe (fromMIR true) lateFn := by
  apply write_before_read _ _ 0 2 1 [.behind] [] [(1,⟨[],.write⟩),(1,⟨[],.move⟩)] []
    (by decide) rfl
  decide +kernel

example
    : Rust.WellTyped lastFrame (fromMIR true) lateFn
        (.reference 0 true [(0,.scalar .bool)])
      ∧ Realized (refLaws lastFrame storePost (boolRef true)) state around goal lateFn
      ∧ Safe (refLaws lastFrame storePost (boolRef true)) state around goal
          (.about .to_go_on (.before_body lateFn.body .in_function))
      ∧ ¬ Rust.BorrowSafe (fromMIR true) lateFn :=
  ⟨typed true,safe_with_live_loan.2.2.1,safe_with_live_loan.2.2.2.1,write_first⟩

end OrderedChild

-- A mutable field borrow followed by a shared reborrow. The shared
-- read and the store through the owner refer to byte 1 of the same pair.
private def nestedSource (late : Bool) : Rust.MIR.Function :=
  let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
  let field : Miri.MIR.Place := ⟨1,#[.Deref,.Field 1 0]⟩
  let take : Miri.MIR.Statement :=
    ⟨info,.Assign ⟨2,#[]⟩ (.Ref .Erased (.Mut .Default) field)⟩
  let share : Miri.MIR.Statement :=
    ⟨info,.Assign ⟨3,#[]⟩ (.Ref .Erased .Shared ⟨2,#[.Deref]⟩)⟩
  let get : Miri.MIR.Statement := ⟨info,.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨3,#[.Deref]⟩) .Yes)⟩
  let put : Miri.MIR.Statement :=
    ⟨info,.Assign field (.Use (.Constant ⟨⟨0⟩,none,.Val (.Scalar (.Int 1 1)) 0⟩) .Yes)⟩
  let code := if late then #[take,share,put,get] else #[take,share,get,put]
  ⟨
    "nested_field",
    0,
    #[.bool,.aggregate (.tuple 2) [0,0],.ref .Mut 1,.ref .Mut 0,.ref .Not 0],
    ⟨.Runtime .Optimized,1,none,#[0,2,3,4],#[⟨code,⟨info,.Return⟩,false⟩]⟩,
    #[]
  ⟩

private def nestedFn (late : Bool) : Language.Function :=
  let read :=
    fun i (rest : Body) =>
      .assign i (.load (.deref (.copy 3) .bool)) ⨾ .assign 1 (.operand (.copy i)) ⨾ rest
  let write :=
    fun i (rest : Body) =>
      .assign i (.operand (.constant .bool 1)) ⨾ .store (memberPlace 1) (.copy i) ⨾ rest
  let done : Body := .return (.copy 1) ⨾ .skip
  ⟨
    ⟨0,pairTerms⟩,[.non_null],
    .bool,[.bool,.non_null,.non_null,.bool,.bool] ++ scratchTypes,
    .assign 2 (.address_of (memberPlace 1))
    ⨾ .assign 3 (.address_of (.deref (.copy 2) .bool))
    ⨾ (if late then write 4 (read 5 done) else read 4 (write 5 done))
  ⟩

#guard Tests.Rust.Translation.result (nestedSource false) == some (nestedFn false)
#guard Tests.Rust.Translation.result (nestedSource true) == some (nestedFn true)

private def nestedFrame := {fieldFrame with locals := local_types (nestedFn false)}

private def boundedPair : Value → State.Pred Empty
  | .ptr p =>
      pairOwn (.ptr p) ∗ given (HasType D (.scalar .non_null) (.ptr (offset_by p 1))) emp
  | _ => never

private def boundedRef : Contract := by
  refine ⟨boundedPair,(possible_static (P := boundedPair) (item := firstPair) rfl ?_).possible⟩
  intro view bank heap
  exact ⟨bank,(State.space Empty).unit,(State.space Empty).right_unit _,pairStatic _ _ heap,
    ⟨rfl,_,rfl⟩,trivial⟩

private theorem addressFits : FitsOffset D boundedPair 1 := by
  intro p _
  exact Rust.References.Read.right

private theorem secondField : Part D boundedPair (.scalar .bool) 1 true := by
  intro p
  simp only [boundedPair,pairOwn]
  rw [sep_comm (Writable _ _ _ (.ptr p)),sep_assoc]
  exact ⟨_,rfl⟩

private def nestedTraces (late : Bool) : Traces :=
  let read :=
    fun i =>
      ([
          (3,⟨[.behind],.copy⟩),(i,⟨[],.write⟩),(2,release 2),(0,release 1),
          (i,⟨[],.copy⟩),(1,⟨[],.write⟩)
        ]
        : List Rust.Borrow.Places.Event)
  let write :=
    fun i =>
      ([(i,⟨[],.write⟩),(i,⟨[],.copy⟩),(0,⟨.behind :: field 1,.write⟩)]
        : List Rust.Borrow.Places.Event)
  let uses : List Rust.Borrow.Places.Event :=
    [
      (0,⟨.behind :: field 1,.lend 1⟩),(2,⟨[],.write⟩),
      (2,⟨[.behind],.share 2⟩),(3,⟨[],.write⟩)
    ]
    ++ (if late then write 4 ++ read 5 else read 4 ++ write 5)
    ++ [(1,⟨[],.move⟩)]
  uses.foldr (fun e t => before (some e) t) (fun _ => [])

private theorem nestedBody (late : Bool)
    : Using (withFrame nestedFrame fieldsPost boundedRef) boundedPair [0]
        (nestedFn late).body (nestedTraces late) := by
  have post : ∀ (r result : Value), HasType D nestedFrame.result result →
      Entails (boundedPair r ∗ (withFrame nestedFrame fieldsPost boundedRef).typing.carried)
        ((activation S (withFrame nestedFrame fieldsPost boundedRef).typing).post result) := by
    intro r _ _ u bank h
    let R := State.space Empty
    refine ⟨R.unit,bank,R.comm (R.right_unit _),trivial,
      R.unit,bank,R.comm (R.right_unit _),trivial,r,?_⟩
    have own : (boundedPair r).holds u bank := discard _ _ h
    cases r <;> first | exact discard _ _ own | contradiction
  have loc : Projection nestedFrame 0 (memberPlace 1) (.behind :: field 1) (.scalar .bool) 1 :=
    .fieldOf (shape := pairShape) (fields := parts) (part := ⟨1,bool_layout x86_64⟩)
      (types := [.scalar .bool,.scalar .bool]) (.base (c := pairTy) rfl) rfl rfl rfl rfl rfl rfl
  refine .project (i := 0) (j := 2) (k := 1) (.head _) (.inr rfl) loc addressFits rfl ?_
  refine .project (i := 2) (j := 3) (k := 2) (.head _) (.inl rfl)
    (.base (ty := .bool) rfl) addressFits rfl ?_
  cases late
  · refine .read (i := 3) (j := 4) (.head _) (.base (ty := .bool) rfl) secondField rfl rfl ?_
    refine .endLoan (i := 2) (k := 2) (.endLoan (i := 0) (k := 1) ?_)
    refine .assign (d := .scalar .bool) (j := 1) rfl (.read rfl (.inl rfl)) ?_
    refine .assign (d := .scalar .bool) (j := 5) (event := none) rfl
      (.constant (v := .bool true) rfl ⟨rfl,_,rfl⟩) ?_
    refine .store (i := 0) (start := 0) (src := .copy 5) (by decide) loc secondField rfl
      Rust.References.Write.bool_storable (.read rfl (.inl rfl)) ?_
    refine .finish (.ret (.read rfl (.inr rfl))) ?_
    exact post
  · refine .assign (d := .scalar .bool) (j := 4) (event := none) rfl
      (.constant (v := .bool true) rfl ⟨rfl,_,rfl⟩) ?_
    refine .store (i := 0) (start := 0) (src := .copy 4) (by decide) loc secondField rfl
      Rust.References.Write.bool_storable (.read rfl (.inl rfl)) ?_
    refine .read (i := 3) (start := 1) (j := 5) (by decide) (.base (ty := .bool) rfl)
      secondField rfl rfl ?_
    refine .endLoan (i := 2) (k := 2) (.endLoan (i := 0) (k := 1) ?_)
    refine .finish (.assign (c := .scalar .bool) rfl (.read rfl (.inl rfl))
      (.ret (.read rfl (.inr rfl)))) post

def VerifiedNested (src : Rust.MIR.Function) :=
  VerifiedThrough src (nestedFn false) nestedFrame fieldsPost boundedRef afterLastUse

private theorem nestedStarted : Started nestedFrame := by
  constructor
  intro i c h
  match i with
  | 0 | 2 | 3 => change some (.scalar .non_null) = some c at h; cases h; rfl
  | 1 | 4 | 5 => change some (.scalar .bool) = some c at h; cases h; rfl
  | _ + 6 => exact scratch_layout h rfl

private theorem nestedAllowed (i : Nat)
    : AcceptsFrom (refPerms i) (decide (i < 1)) (nestedTraces false i) := by
  by_cases active : i < 6
  case neg =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt active)
    rw [Nat.add_comm]
    trivial
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨⟨⟨rfl,.head _⟩,by simp⟩,initial_allowed _,⟨trivial,by simp [release]⟩,trivial,
      ⟨⟨rfl,.head _⟩,by simp⟩,?_,trivial⟩
    have ended : advance (advance (fun _ => Rust.Borrow.available)
        ⟨.behind :: field 1,.lend 1⟩) (release 1) = fun _ => Rust.Borrow.available := by
      funext p
      simp only [Rust.Borrow.Places.advance,release]
      split <;> try split
      all_goals rfl
    rw [ended]
    exact initial_allowed _
  · exact ⟨⟨trivial,by simp⟩,initial_allowed _,trivial⟩
  · exact ⟨⟨trivial,by simp⟩,initial_allowed _,⟨trivial,by simp [release]⟩,trivial,trivial⟩
  all_goals exact ⟨⟨.inl (by decide),by simp⟩,initial_allowed _,trivial⟩

theorem verified_nested : VerifiedNested (nestedSource false) := by
  refine verifyThrough (by decide +kernel) rfl rfl rfl rfl nestedStarted
    (nestedBody false) ?_ (fun i _ => nestedAllowed i)
  intro i h
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

namespace OrderedNested
open Rust.Borrow.Flow _root_.Rust.Compatibility

-- The two loans cross a real dispatch edge. The second arm must recover
-- byte 1 through the grandchild before it can overwrite the owner's field.
private def splitSource : Rust.MIR.Function :=
  let src := nestedSource false
  let b := src.body.basicBlocks[0]'(by decide)
  let take :=
    {
      b with
        statements := b.statements.extract 0 2,
        terminator := {b.terminator with kind := .Goto 1 #[]}
    }
  let field : Miri.MIR.Place := ⟨1,#[.Deref,.Field 1 0]⟩
  let put : Miri.MIR.Statement := ⟨⟨⟨0⟩,0⟩,.Assign field (.Use (.Copy ⟨0,#[]⟩) .Yes)⟩
  let use := {b with statements := #[b.statements[2]'(by decide),put]}
  {src with body := {src.body with basicBlocks := #[take,use]}}

private def arms : Arms :=
  let take : Body :=
    .assign 2 (.address_of (memberPlace 1))
    ⨾ .assign 3 (.address_of (.deref (.copy 2) .bool))
    ⨾ toBlock 4 1
    ⨾ .skip
  let use : Body :=
    .assign 5 (.load (.deref (.copy 3) .bool))
    ⨾ .assign 1 (.operand (.copy 5))
    ⨾ .assign 6 (.operand (.copy 1))
    ⨾ .store (memberPlace 1) (.copy 6)
    ⨾ .return (.copy 1)
    ⨾ .skip
  .arm [0] take (.arm [1] use (.otherwise (.unreachable ⨾ .skip)))

private def target : Language.Function :=
  ⟨
    ⟨0,pairTerms ++ [.type_term (.int .u32)]⟩,[.non_null],
    .bool,
    [.bool,.non_null,.non_null,.int .u32,.bool,.bool] ++ scratchTypes,
    toBlock 4 0 ⨾ .loop (dispatch 4 arms) ⨾ .skip
  ⟩

#guard Tests.Rust.Translation.result splitSource == some target

private def F :=
  {
    fieldFrame with
      locals := local_types target,
      environment := pairEnv ++ [some (Concrete.scalar (.int .u32))]
  }

private def src :=
  Rust.Translation.borrowSource #[splitSource] 0 refPerms (fun _ => False)

private def outer : Loan := ⟨0,2,1,.behind :: field 1,true⟩
private def inner : Loan := ⟨2,3,2,[.behind],false⟩
private def borrows : List Step := [.borrow outer,.borrow inner]

private def accesses : List Step :=
  [
    .read 3 [.behind] false,
    .write 1 [],
    .finish 2 2,
    .finish 0 1,
    .read 1 [] false,
    .write 0 (.behind :: field 1),
    .read 1 [] true
  ]

private def graph : Graph Step
  | 0 => some (borrows,[1])
  | 1 => some (accesses,[])
  | _ => none

private theorem checked : Checks src target graph := by
  refine linear_checks (xs := borrows ++ accesses) ?_ ?_ ?_ ?_
  · refine ⟨(· < 2),by decide,?_⟩
    intro j hj
    match j with
    | 0 =>
        refine ⟨
          borrows,[1],
          rfl,
          by decide +kernel,
          by simp,?_,
          by simp [borrows],
          rfl,
          by simp
        ⟩
        intro i u h
        simp [borrows,Step.events,outer,inner,Loan.issue,Loan.bindChild] at h
        rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
    | 1 =>
        refine ⟨accesses,[],rfl,by decide +kernel,by simp,?_,by simp [accesses],rfl,?_⟩
        · intro i u h
          simp [accesses,Step.events,release] at h
          rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
        · intro _ h; contradiction
    | _ + 2 => omega
  · refine ⟨⟨rfl,by decide,rfl,⟨?_,trivial⟩,trivial⟩,
      ⟨rfl,by decide,rfl,⟨?_,trivial⟩,trivial⟩,⟨rfl,?_,trivial⟩,⟨rfl,trivial⟩,
      ⟨inner,false,rfl,rfl,by decide⟩,⟨outer,false,rfl,rfl,by decide⟩,⟨rfl,trivial⟩,⟨rfl,?_,trivial⟩,⟨rfl,trivial⟩,trivial⟩
    · exact ⟨⟨some (.input (0,[])),[],true⟩,true,rfl,⟨rfl,by simp⟩,rfl,fun _ => rfl⟩
    · refine ⟨⟨some (.input (0,[])),[1],true⟩,true,rfl,⟨rfl,?_⟩,rfl,fun _ => rfl⟩
      intro k hk
      obtain rfl := List.mem_singleton.mp hk
      exact ⟨outer,rfl⟩
    · refine ⟨⟨some (.input (0,[])),[2,1],true⟩,false,rfl,⟨rfl,?_⟩,rfl,id⟩
      intro k hk
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl | rfl
      · exact ⟨inner,rfl⟩
      · exact ⟨outer,rfl⟩
    · exact ⟨⟨some (.input (0,[])),[],true⟩,true,rfl,⟨rfl,by simp⟩,rfl,fun _ => rfl⟩
  · intro i _
    match i with
    | 0 => exact nestedAllowed 0
    | 2 => exact nestedAllowed 2
    | 3 => exact nestedAllowed 3
    | 1 =>
        exact ⟨
          ⟨.inl (by decide),by simp⟩,
          initial_allowed _,
          ⟨trivial,by simp⟩,
          initial_allowed _,
          trivial
        ⟩
    | _ + 4 => trivial
  · intro ys h
    cases h with
    | stop get sub => cases get; exact sub.trans (List.prefix_append _ _)
    | edge get mem tail =>
        cases get
        cases List.mem_singleton.mp mem
        cases tail with
        | stop get sub =>
            cases get
            obtain ⟨rest,eq⟩ := sub
            exact ⟨rest,by rw [List.append_assoc,eq]⟩
        | edge get mem => cases get; contradiction

private def fields : List (Nat × Concrete) := [(0,.scalar .bool),(1,.scalar .bool)]

private theorem input
    : ReferenceInput (withFrame F fieldsPost boundedRef) state around
        target 0 boundedPair true fields := by
  refine ⟨
    ⟨rfl,rfl,?_⟩,
    ⟨rfl,readRef.free,fun _ _ h => by contradiction,fun _ _ _ => entails_refl _⟩,
    ⟨?_,?_⟩,?_
  ⟩
  · intro i hi
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact ⟨rfl,rfl,fun _ => rfl⟩
  · intro p
    simp only [fields,boundedPair,pairOwn,cells,sep_emp]
    exact ⟨_,rfl⟩
  · intro d t h
    simp [fields] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .base
    exact addressFits
  · intro r _ _ u bank h
    let R := State.space Empty
    refine ⟨R.unit,bank,R.comm (R.right_unit _),trivial,
      R.unit,bank,R.comm (R.right_unit _),trivial,r,?_⟩
    have own : (boundedPair r).holds u bank := discard _ _ h
    cases r <;> first | exact discard _ _ own | contradiction

private def offsets : Nat → Locations
  | 0 => initialLocations
  | _ => focus (focus initialLocations 2 (0,1)) 3 (0,1)

-- No annotated steps occur in the type derivation or rank proof.
private def first : List Rust.Borrow.Places.Event :=
  [
    (0,⟨.behind :: field 1,.lend 1⟩),(2,⟨[],.write⟩),(2,⟨[.behind],.share 2⟩),(
      3,
      ⟨[],.write⟩
    )
  ]

private def second : List Rust.Borrow.Places.Event :=
  [
    (3,⟨[.behind],.copy⟩),(1,⟨[],.write⟩),(1,⟨[],.copy⟩),
    (0,⟨.behind :: field 1,.write⟩),(1,⟨[],.move⟩)
  ]

private theorem firstRow : src.accesses target 0 = some (first,[1]) := by decide +kernel
private theorem secondRow : src.accesses target 1 = some (second,[]) := by decide +kernel

private theorem typed : Rust.WellTyped F src target (.reference 0 true fields) := by
  refine .dispatch (count := 2) (pc := 4) (arms := arms)
    (offsets := fun j => Eq (offsets j)) (.single (by decide) rfl rfl ?_ rfl) rfl
    (by decide) rfl rfl rfl rfl ?_
  · intro i hi _
    change i < 1 at hi
    omega
  have loc : Projection F 0 (memberPlace 1) (.behind :: field 1) (.scalar .bool) 1 :=
    .fieldOf (shape := pairShape) (fields := parts) (part := ⟨1,bool_layout x86_64⟩)
      (types := [.scalar .bool,.scalar .bool]) (.base (c := pairTy) rfl) rfl rfl rfl rfl rfl rfl
  rintro j _ xs next _ bound _ row rfl
  change j < 2 at bound
  match j with
  | 0 =>
      cases Option.some.inj (firstRow.symm.trans row)
      refine ⟨
        [],
        rfl,
        .ordinary <| .borrow (m := true) loc rfl (.tail _ (.head _)) rfl rfl ?_
      ⟩
      refine .borrow (m := false) (.base (ty := .bool) (c := .scalar .bool) rfl) rfl
        (.tail _ (.head _)) rfl rfl ?_
      exact .jump rfl rfl (by decide) ⟨rfl,1,by simp,rfl,by decide,rfl⟩
  | 1 =>
      cases Option.some.inj (secondRow.symm.trans row)
      refine ⟨
        [],
        rfl,
        .ordinary
        <| .load (.base (ty := .bool) (c := .scalar .bool) rfl) rfl (.tail _ (.head _))
            rfl rfl rfl rfl rfl ?_
      ⟩
      refine .store (reads := [(1,⟨[],.copy⟩)]) loc rfl (.tail _ (.head _)) rfl
        Rust.References.Write.bool_storable (.register (move := false) (by decide) rfl)
        rfl rfl ?_
      exact .ret (move := true) (by decide) rfl
  | _ + 2 => omega

private theorem progress
    : Rust.DispatchProgress (withFrame F fieldsPost boundedRef) src target := by
  intro _ _ _
  refine .inl ⟨fun j => 1 - j,?_⟩
  have labels {j prior} (reach : Reaches (src.accesses target) j prior)
      : j = 0 ∨ j = 1 := by
    induction reach with
    | entry => exact .inl rfl
    | edge _ row mem ih =>
        rcases ih with rfl | rfl
        · cases Option.some.inj (firstRow.symm.trans row)
          exact .inr (List.mem_singleton.mp mem)
        cases Option.some.inj (secondRow.symm.trans row)
        contradiction
  intro j prior xs next reach row k mem
  rcases labels reach with rfl | rfl
  · cases Option.some.inj (firstRow.symm.trans row)
    cases List.mem_singleton.mp mem
    decide
  cases Option.some.inj (secondRow.symm.trans row)
  contradiction

theorem compatible
    : Realized (refLaws F fieldsPost boundedRef) state around goal target
      ∧ Rust.BorrowSafe src target
      ∧ Safe (refLaws F fieldsPost boundedRef) state around goal
          (.about .to_go_on (.before_body target.body .in_function)) := by
  refine ⟨
    realizedRef rfl ?_,
    ⟨graph,checked⟩,
    type_soundness _ _ _ typed (.reference input) .reference ⟨graph,checked⟩ progress
  ⟩
  constructor
  intro i c h
  match i with
  | 0 | 2 | 3 => change some (.scalar .non_null) = some c at h; cases h; rfl
  | 1 | 5 | 6 => change some (.scalar .bool) = some c at h; cases h; rfl
  | 4 => change some (.scalar (.int .u32)) = some c at h; cases h; rfl
  | _ + 7 => exact scratch_layout h rfl

end OrderedNested

-- Ending the mutable loan at the last explicit use of y would
-- incorrectly accept this ordering. The shared loan still depends on y.
theorem nested_conflict
    : ¬ ∃ xs,
          afterLastUse (nestedSource true) 0 = some [xs]
          ∧ AcceptsFrom (refPerms 0) true xs := by
  rintro ⟨xs,h,ok⟩
  change some [[⟨.behind :: field 1,.lend 1⟩,⟨.behind :: field 1,.write⟩,release 1]] = some [xs] at h
  cases h
  have clear := (ok.2.2.2.1.2 [] (by simp)).1
  simp [Rust.Borrow.Places.advance] at clear

theorem safe_with_nested_loan
    : Separation (nestedSource true) (nestedFn true) nestedFrame fieldsPost
        boundedRef (nestedTraces true) := by
  refine separate (by decide +kernel) rfl rfl rfl rfl nestedStarted (nestedBody true)
    nested_conflict (by decide) (by decide) ?_
  intro i hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => exact ⟨rfl,rfl⟩

-- A returned shared field permits reading that field and keeps the
-- untouched sibling writable. Neither loan ends in the callee.
private def returningSource : Rust.MIR.Function :=
  let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
  let take : Miri.MIR.Statement :=
    ⟨info,.Assign ⟨2,#[]⟩ (.Ref .Erased (.Mut .Default) ⟨1,#[.Deref,.Field 1 0]⟩)⟩
  let share : Miri.MIR.Statement :=
    ⟨info,.Assign ⟨0,#[]⟩ (.Ref .Erased .Shared ⟨2,#[.Deref]⟩)⟩
  ⟨
    "return_field",
    0,
    #[.bool,.ref .Not 0,.aggregate (.tuple 2) [0,0],.ref .Mut 2,.ref .Mut 0],
    ⟨.Runtime .Optimized,1,none,#[1,3,4],#[⟨#[take,share],⟨info,.Return⟩,false⟩]⟩,
    #[]
  ⟩

-- Here the shared reference precedes the tuple in rustc's type table.
private def returnedPlace := Place.field_of (.deref (.copy 0) (.generic 2)) 0 1

private def returningFn : Language.Function :=
  ⟨
    ⟨0,boolRefTerms ++ [.named_term 2 [0,0]]⟩,[.non_null],
    .non_null,[.non_null,.non_null] ++ scratchTypes,
    .assign 2 (.address_of returnedPlace)
    ⨾ .assign 1 (.address_of (.deref (.copy 2) .bool))
    ⨾ .return (.copy 1)
    ⨾ .skip
  ⟩

#guard Tests.Rust.Translation.result returningSource == some returningFn

private def returningFrame :=
  {
    childFrame with
      environment := [some (.scalar .bool),some (.scalar .non_null),some pairTy]
      locals := local_types returningFn
  }

private def returnedField (r : Value) : State.Pred Empty :=
  someA
    fun p =>
      given (r = .ptr (offset_by p 1))
        (Writable Empty D (.scalar .bool) (.ptr p) ∗ sharedPost r)

private def returningTraces : Traces :=
  before (some (0,⟨.behind :: field 1,.lend 1⟩))
    (before (some (2,⟨[],.write⟩))
      (before (some (2,⟨[.behind],.share 2⟩))
        (before (some (1,⟨[],.write⟩)) (before (some (1,⟨[],.move⟩)) (fun _ => [])))))

private theorem returningBody
    : Using (withFrame returningFrame returnedField boundedRef) boundedPair [0]
        returningFn.body returningTraces := by
  have loc : Projection returningFrame 0 returnedPlace (.behind :: field 1) (.scalar .bool) 1 :=
    .fieldOf (shape := pairShape) (fields := parts) (part := ⟨1,bool_layout x86_64⟩)
      (types := [.scalar .bool,.scalar .bool]) (.base (c := pairTy) rfl) rfl rfl rfl rfl rfl rfl
  refine .project (i := 0) (j := 2) (k := 1) (.head _) (.inr rfl) loc addressFits rfl ?_
  refine .project (i := 2) (j := 1) (k := 2) (.head _) (.inl rfl)
    (.base (ty := .bool) rfl) addressFits rfl ?_
  refine .returnRef (i := 1) (off := 1) (.head _) (.inr rfl) rfl ?_
  intro p _ u bank h
  let R := State.space Empty
  have pair : (boundedPair (.ptr p)).holds u bank := discard _ _ h
  have full : (pairOwn (.ptr p)).holds u bank := discard _ _ pair
  obtain ⟨x,y,j,left,right⟩ := full
  exact ⟨R.unit,bank,R.comm (R.right_unit _),trivial,
    R.unit,bank,R.comm (R.right_unit _),trivial,p,rfl,x,y,j,left,
    share_readable u y (as_readable (exclusive := true) u y right)⟩

def VerifiedReturnField (src : Rust.MIR.Function) :=
  VerifiedThrough src returningFn returningFrame returnedField boundedRef

theorem verified_return_field : VerifiedReturnField returningSource := by
  refine verifyThrough (by decide +kernel) rfl rfl rfl rfl ?_ returningBody ?_ ?_
  · constructor
    intro i c h
    match i with
    | 0 | 1 | 2 => change some (.scalar .non_null) = some c at h; cases h; rfl
    | _ + 3 => exact scratch_layout h rfl
  · intro i hi
    match i with
    | 0 | 1 | 2 | _ + 3 => rfl
  · intro i hi
    by_cases active : i < 3
    case neg =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt active)
      rw [Nat.add_comm]
      trivial
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact ⟨⟨⟨rfl,.head _⟩,by simp⟩,initial_allowed _,trivial⟩
    all_goals exact ⟨⟨trivial,by simp⟩,initial_allowed _,trivial⟩

namespace OrderedField
open Rust.Borrow.Flow
private def fieldSourceGraph :=
  Rust.Translation.borrowSource #[returningSource] 0 refPerms (fun i => i = 0)

private def outerLoan : Loan := ⟨0,2,1,.behind :: field 1,true⟩
private def innerLoan : Loan := ⟨2,1,2,[.behind],false⟩
private def steps : List Step := [.borrow outerLoan,.borrow innerLoan,.giveBack 1]

private theorem graph
    : fieldSourceGraph.accesses returningFn 0 = some (steps.flatMap Step.source,[]) := by
  decide +kernel

private theorem live
    : Follows fieldSourceGraph returningFn (initial fieldSourceGraph returningFn)
        steps := by
  refine ⟨
    ⟨rfl,by decide,rfl,⟨?_,trivial⟩,trivial⟩,
    ⟨rfl,by decide,rfl,⟨?_,trivial⟩,trivial⟩,
    ⟨rfl,?_⟩,
    trivial
  ⟩
  · exact ⟨⟨some (.input (0,[])),[],true⟩,true,rfl,⟨rfl,by simp⟩,rfl,fun _ => rfl⟩
  · refine ⟨⟨some (.input (0,[])),[1],true⟩,true,rfl,⟨rfl,?_⟩,rfl,fun _ => rfl⟩
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact ⟨outerLoan,rfl⟩
  · intro p m found
    cases p
    case cons => contradiction
    refine ⟨⟨some (.input (0,[])),[2,1],true⟩,.input (0,[]),rfl,⟨rfl,?_⟩,rfl,by decide,rfl,trivial⟩
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨innerLoan,rfl⟩
    · exact ⟨outerLoan,rfl⟩

private theorem fieldSafe : Rust.BorrowSafe fieldSourceGraph returningFn := by
  refine ⟨single steps,single_checks ?_ live ?_⟩
  · refine ⟨fun i => i = 0,rfl,?_⟩
    rintro _ rfl
    refine ⟨steps,[],rfl,graph,by simp,?_,?_,rfl,fun _ _ => rfl⟩
    · intro i u h
      simp [steps,Step.events,outerLoan,innerLoan,Loan.issue,Loan.bindChild] at h
      rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
    · simp [steps]
  · intro i _
    match i with
    | 0 => exact ⟨⟨⟨rfl,.head _⟩,by intro h; contradiction⟩,initial_allowed _,trivial⟩
    | 1 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | 2 => exact ⟨⟨trivial,by intro h; contradiction⟩,initial_allowed _,trivial⟩
    | _ + 3 => trivial

-- The reference escapes via two owners. Releasing the outer loan first
-- invalidates the inner reference even though its own key remains live.
example
    : ¬ Follows fieldSourceGraph returningFn (initial fieldSourceGraph returningFn)
          [.borrow outerLoan,.borrow innerLoan,.finish 0 1,.giveBack 1] := by
  intro h
  obtain ⟨o,root,found,ready,_⟩ := h.2.2.2.1.2 [] false rfl
  exact expiry fieldSourceGraph
    (update (update (initial fieldSourceGraph returningFn) (.borrow outerLoan))
      (.borrow innerLoan))
    1 1 ⟨some (.input (0,[])),[2,1],true⟩ rfl (by simp) false
    ⟨o,false,found,ready,rfl,fun h => h⟩

private theorem checkedField
    : Safe (refLaws returningFrame returnedField boundedRef) state around goal
        (.about .to_go_on (.before_body returningFn.body .in_function)) := by
  refine reference_safe_of_borrow_safe ?_ (i := 0) (by decide) rfl ?_ returningBody ?_
    fieldSafe
  · refine ⟨rfl,rfl,?_⟩
    intro i hi
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact ⟨rfl,rfl,fun _ => rfl⟩
  · exact ⟨rfl,readRef.free,fun _ _ h => by contradiction,fun _ _ _ => entails_refl _⟩
  · refine ⟨_,.stop graph,?_⟩
    intro i _
    match i with
    | 0 | 1 | 2 | _ + 3 => rfl

-- Fix the same lowered function, access order, and ownership contract.
-- Changing the signature to forbid escape rules out every annotation.
private def forbidden := {fieldSourceGraph with outlivesResult := fun _ => False}

example
    : Rust.BorrowSafe fieldSourceGraph returningFn
      ∧ ¬ Rust.BorrowSafe forbidden returningFn
      ∧ Safe (refLaws returningFrame returnedField boundedRef) state around goal
          (.about .to_go_on (.before_body returningFn.body .in_function)) := by
  refine ⟨fieldSafe,?_,checkedField⟩
  intro allowed
  rcases result_lifetime _ _ allowed (.here graph rfl) rfl with ⟨_,_,bad⟩|⟨_,_,seen⟩
  · exact bad
  obtain ⟨b,prior,table,n,r,path,found,mem,_⟩ := seen
  have only
      : ∀ i xs,
          Rust.Borrow.Flow.Reaches (forbidden.accesses returningFn) i xs → i = 0 := by
    intro i xs h
    induction h with
    | entry => rfl
    | edge _ row step ih =>
        subst_vars
        have empty : forbidden.accesses returningFn 0 = some (steps.flatMap Step.source,[]) := graph
        rw [empty] at row
        cases row
        contradiction
  obtain rfl := only b prior path
  change some [] = some table at found
  cases found
  contradiction

end OrderedField

end References
end Transfers

section
open Rust.Borrow.Flow Rust.Borrow.Places

-- Two intermediate rows ending in returns, with independent states on each edge.
private theorem splitPaths {src : Source} {f : Language.Function}
    (start yes no : List Step)
    (first : src.accesses f 0 = some (start.flatMap Step.source,[1,2]))
    (good : src.accesses f 1 = some (yes.flatMap Step.source,[]))
    (bad : src.accesses f 2 = some (no.flatMap Step.source,[]))
    (plain : ∀ i, src.routes i = some [] ∧ src.contains f.parameters.length [] = false)
    (bounds
      : ∀ i u,
          (i,u) ∈ (start ++ yes ++ no).flatMap Step.events → i < (local_types f).length)
    (shape : ∀ xs ∈ [start,yes,no], routing xs 0 = [] ∧ ∀ i, Step.giveBack i ∉ xs)
    (initial : ValidBlock src f (Rust.Borrow.Flow.entry src f) start)
    (left : ValidBlock src f ((Rust.Borrow.Flow.entry src f).after start) yes)
    (right : ValidBlock src f ((Rust.Borrow.Flow.entry src f).after start) no)
    : Rust.BorrowSafe src f := by
  let g : Graph Step := fun
    | 0 => some (start,[1,2])
    | 1 => some (yes,[])
    | 2 => some (no,[])
    | _ => none
  let live := fun i : Nat => i = 0 ∨ i = 1 ∨ i = 2
  let p := Rust.Borrow.Flow.entry src f
  apply borrow_safe_iff_certified.mpr
  refine ⟨
    g,
    ⟨live,.inl rfl,?_⟩,
    fun i q => live i ∧ q = (if i = 0 then p else p.after start),
    ⟨.inl rfl,rfl⟩,?_
  ⟩
  · rintro _ (rfl|rfl|rfl)
    · refine ⟨_,_,rfl,first,by simp [live],?_,?_,?_,by simp⟩
      · exact fun i u h => bounds i u (by simp [h])
      · exact fun i h => False.elim ((shape _ (.head _)).2 i h)
      · rw [(shape _ (.head _)).1]; exact (plain _).1
    · obtain ⟨eq,none⟩ := shape yes (by simp)
      refine ⟨_,_,rfl,good,by simp,fun i u h => bounds i u (by simp [h]),
        fun i h => False.elim (none i h),by rw [eq]; exact (plain _).1,?_⟩
      simp [(plain 1).2]
    · obtain ⟨eq,none⟩ := shape no (by simp)
      refine ⟨_,_,rfl,bad,by simp,fun i u h => bounds i u (by simp [h]),
        fun i h => False.elim (none i h),by rw [eq]; exact (plain _).1,?_⟩
      simp [(plain 2).2]
  rintro _ _ ⟨(rfl|rfl|rfl),rfl⟩
  · exact ⟨_,_,rfl,initial,by simp [live,p]⟩
  · exact ⟨_,_,rfl,left,by simp⟩
  · exact ⟨_,_,rfl,right,by simp⟩

end

namespace CheckedIndex
open Rust.References Rust.Transfers Rust.Borrow.Flow Rust.Borrow.Places

private def args := RegisterTypes.one 0 true [(0,.scalar .bool),(1,.scalar .bool)]
private def array : Place := .deref (.copy 0) (.array .bool 2)
private def element : Place := .element_of array (.copy 1)

private def F :=
  { frame with locals := [.non_null,.int .u64,.bool,.bool,.bool,.int .u32] }

private theorem cells
    : ArrayCells F args initialLocations [0,1] 0 array [] (.scalar .bool) := by
  refine ⟨2,0,array_shape (bool_layout x86_64) 2,elements (bool_layout x86_64) 0 2,
    [.scalar .bool,.scalar .bool],.base rfl,rfl,rfl,rfl,rfl,?_⟩
  intro n hit
  match n with
  | 0 => exact ⟨by decide,⟨0,bool_layout x86_64⟩,rfl,rfl,.head _⟩
  | 1 => exact ⟨by decide,⟨1,bool_layout x86_64⟩,rfl,rfl,.tail _ (.head _)⟩
  | _ + 2 => contradiction

-- A switch accepting index two cannot license a third byte.
example : ¬ ArrayCells F args initialLocations [0,1,2] 0 array [] (.scalar .bool) := by
  rintro ⟨n,_,_,_,_,proj,_,_,_,_,parts⟩
  cases proj with
  | base eq =>
      change some (Concrete.array_of (.scalar .bool) 2) = some _ at eq
      cases eq
      exact Nat.lt_irrefl 2 (parts 2 rfl).1

private def read : Body :=
  .assign 3 (.load element) ⨾ .assign 2 (.operand (.copy 3)) ⨾ .return (.copy 2) ⨾ .skip

private def fallback : Body := .return (.copy 2) ⨾ .skip
private def guardBody := dispatch 1 (.arm [0,1] read (.otherwise fallback))

private def target : Language.Function :=
  ⟨
    ⟨0,[]⟩,[.non_null,.int .u64,.bool],
    .bool,[.bool,.bool,.int .u32],
    toBlock 5 0 ⨾ .loop (dispatch 5 (.otherwise guardBody)) ⨾ .skip
  ⟩

private def src : Source where
  permissions _ _ := ⟨True,True⟩
  reference i := if i = 0 then some true else none
  outlivesResult _ := False
  accesses _ i :=
    match i with
    | 0 => some ([(1,⟨[],.copy⟩)],[1,2])
    | 1 =>
        some
          (
            [
              (1,⟨[],.copy⟩),(0,⟨[.behind,.left],.copy⟩),
              (2,⟨[],.write⟩),(2,⟨[],.move⟩)
            ],[]
          )
    | 2 => some ([(2,⟨[],.move⟩)],[])
    | _ => none

theorem typed : Rust.WellTyped F src target (.registers args) := by
  refine .dispatch (count := 1) (pc := 5) (arms := .otherwise guardBody)
    (offsets := fun _ => Eq initialLocations)
    (.single (by decide) rfl rfl ?_ rfl) rfl (by decide) rfl rfl rfl rfl ?_
  · intro i _ h
    simpa [src] using h
  rintro j _ _ _ _ bound _ row rfl
  change j < 1 at bound
  obtain rfl : j = 0 := by omega
  cases row
  refine ⟨[],rfl,?_⟩
  refine .indexed (keys := [0,1]) (hit := read) (miss := fallback)
    (access :=
      [
        .inl (1,⟨[],.copy⟩),
        .inl (0,⟨[.behind,.left],.copy⟩),
        .inl (2,⟨[],.write⟩),
        .inl (2,⟨[],.move⟩)
      ])
    (fallback := [.inl (2,⟨[],.move⟩)]) (yes := []) (no := [])
    (by decide) rfl ⟨1,by simp,by decide,_,[],rfl,rfl,rfl⟩
    ⟨2,by simp,by decide,_,[],rfl,rfl,rfl⟩ ?_ (.ret (move := true) (by decide) rfl)
  exact .load cells rfl rfl rfl rfl rfl (.ret (move := true) (by decide) rfl)

example
    : Indexed F target src args (fun _ _ _ => False) initialLocations 1 [0,1]
        [
          .inl (2,⟨[],.copy⟩),
          .inl (1,⟨[],.copy⟩),
          .inl (0,⟨[.behind,.left],.write⟩),
          .inl (2,⟨[],.move⟩)
        ] (.store element (.copy 2) ⨾ fallback) :=
  .store (reads := [(2,⟨[],.copy⟩)]) cells rfl Write.bool_storable
    (.register (move := false) (by decide) rfl) (.ret (move := true) (by decide) rfl)

theorem borrow : Rust.BorrowSafe src target := by
  apply splitPaths [.read 1 [] false]
    [.read 1 [] false,.read 0 [.behind,.left] false,.write 2 [],.read 2 [] true]
    [.read 2 [] true] rfl rfl rfl
  · intro i; exact ⟨rfl,rfl⟩
  · simp [target,Step.events,or_imp,forall_and] <;> decide
  · simp [routing]
  all_goals constructor
  · exact ⟨⟨rfl,trivial⟩,trivial⟩
  case left.left =>
    refine ⟨⟨rfl,trivial⟩,⟨rfl,?_,trivial⟩,⟨rfl,trivial⟩,⟨rfl,trivial⟩,trivial⟩
    exact ⟨⟨some (.input (0,[])),[],true⟩,true,rfl,⟨rfl,by simp⟩,rfl,fun _ => rfl⟩
  case right.left => exact ⟨⟨rfl,trivial⟩,trivial⟩
  all_goals
    intro i _
    match i with
    | 0 | 1 | 2 =>
        simp [uses,onLocal,Step.events,readMode,src,target,Rust.Borrow.Flow.entry,
          atEntry,CheckAt,Accepts,Rust.Borrow.Places.Typed,Rust.Borrow.Authorized,
          Rust.Borrow.Places.Allowed,Accessible,Rust.Borrow.available,Rust.Borrow.CanRead,
          Rust.Borrow.CanWrite,Rust.Borrow.Places.advance,Point.after,afterUse]
    | _ + 3 => trivial

end CheckedIndex

namespace Cleanup
open Rust.References Rust.Transfers Rust.Borrow.Flow Rust.Borrow.Places

private def status := Concrete.instance_of 50 (to_args [.scalar .bool])

private def args : RegisterTypes where
  roots := []
  fields _ := []
  cap _ := false
  calls c ps r := c = ⟨9,[]⟩ ∧ ps = [.scalar .bool] ∧ r = status
  returns _ := .report (.scalar .bool)

private def invoke :=
  callReport 2 3 1 (.function 9 []) [.copy 0]
    (.return (.copy 1) ⨾ .skip) (.return (.copy 0) ⨾ .skip)

private def arms : Arms := .otherwise invoke

private def target : Language.Function :=
  ⟨
    ⟨0,[]⟩,[.bool],
    .bool,[.bool,.generic 0,.int .u32,.int .u32],
    toBlock 4 0 ⨾ .loop (dispatch 4 arms) ⨾ .skip
  ⟩

private def F := {frame with environment := [some status], locals := local_types target}

private def src : Source where
  permissions _ _ := ⟨True,True⟩
  reference _ := none
  outlivesResult _ := False
  accesses _ i :=
    match i with
    | 0 => some ([],[1,2])
    | 1 => some ([(0,⟨[],.copy⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)],[])
    | 2 => some ([(0,⟨[],.copy⟩),(0,⟨[],.move⟩)],[])
    | _ => none

theorem typed : Rust.WellTyped F src target (.registers args) := by
  refine .dispatch (count := 1) (pc := 4) (arms := arms)
    (offsets := fun _ => Eq initialLocations)
    ⟨rfl,by decide,by simp [args],by simp [src],rfl⟩ rfl (by decide) rfl rfl rfl rfl ?_
  rintro j _ _ _ _ bound _ row rfl
  change j < 1 at bound
  obtain rfl : j = 0 := by omega
  cases row
  refine ⟨[],rfl,?_⟩
  refine .report (callee := ⟨9,[]⟩) (params := [.scalar .bool]) (status := status)
    (payload := .scalar .bool) (reads := [(0,⟨[],.copy⟩)])
    (success := [.inl (1,⟨[],.move⟩)]) (panic := [.inl (0,⟨[],.move⟩)]) (yes := [])
    (no := []) rfl (fun _ => rfl) (fun _ => rfl) ⟨rfl,rfl,rfl⟩ rfl
    (.cons (.register (move := false) (by decide) rfl) .nil) rfl rfl rfl rfl (by decide)
    rfl rfl ⟨1,by simp,by decide,_,[],rfl,rfl,rfl⟩ ⟨2,by simp,by decide,_,[],rfl,rfl,rfl⟩
    (.ret (move := true) (by decide) rfl) (.ret (move := true) (by decide) rfl)

example
    : ¬ OnEdge src target 1 [2]
          [.inl (0,⟨[],.copy⟩),.inl (1,⟨[],.write⟩), .inl (1,⟨[],.move⟩)] [] := by
  rintro ⟨k,mem,_,_,_,row,table,h⟩
  obtain rfl := List.mem_singleton.mp mem
  cases row
  cases table
  contradiction

-- Both the initial call and each outcome satisfy the borrow judgment.
-- The cleanup path has no write to local 1 and reads only the argument.
theorem borrow : Rust.BorrowSafe src target := by
  apply splitPaths [] [.read 0 [] false,.write 1 [],.read 1 [] true]
    [.read 0 [] false,.read 0 [] true] rfl rfl rfl
  · intro i
    simp [src,Source.contains]
  · simp [target,Step.events,or_imp,forall_and] <;> decide
  · simp [routing]
  · exact ⟨trivial,by intro i _; cases i <;> trivial⟩
  all_goals constructor
  · exact ⟨⟨rfl,trivial⟩,⟨rfl,trivial⟩,⟨rfl,trivial⟩,trivial⟩
  case right.left => exact ⟨⟨rfl,trivial⟩,⟨rfl,trivial⟩,trivial⟩
  all_goals
    intro i _
    match i with
    | 0 | 1 =>
        simp [uses,onLocal,Step.events,readMode,src,target,Rust.Borrow.Flow.entry,
          atEntry,CheckAt,AcceptsFrom,fromEntry,afterInitialization,Accepts,
          Rust.Borrow.Places.Typed,Rust.Borrow.Authorized,Rust.Borrow.Places.Allowed,
          Accessible,Rust.Borrow.available,Rust.Borrow.CanRead,Rust.Borrow.CanWrite,Point.after,Rust.Borrow.Places.advance]
    | _ + 2 => trivial

end Cleanup
end Tests.Resources
