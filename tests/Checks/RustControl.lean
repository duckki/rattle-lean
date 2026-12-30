-- Local: Regression proofs for the Rust adaptation of Rattle.
import Checks.RustTranslation
import Rust.Translation.Projection.Paths
import Rust.Proofs

open Rust.Translation.Projection (localBlock)

namespace Tests.Rust.Control

open Rattle Rattle.Language Rattle.Denotation Rattle.Triples Rattle.Assertions
open Rattle.Sep.Statements Rattle.Typing Rattle.Checker Rattle.Ownership
open Rust.Proofs Rust.Transfers

variable {R : Resources.{0}} {L : Logic R} {c : Claim} {P : Assertion R}
  {D : Declarations} {F : Frame D} {l : Locals}
  {S : Setting R} {Z : Scene D S} {laws : HolderLaws Z}
  {s : Checker.State} {around : Around} {goal : Ends → Models → Prop}

private def pc (n : Nat) := Value.int .u32 (.pos n)

private def returned (F : Frame D) (P : Assertion R) (r : Flow) :=
  given (∃ v, HasType D F.result v ∧ r = .returning v) P

private def jump (n : Nat) : Body := toBlock 2 n ⨾ .skip
private def finish : Body := .return (.copy 1) ⨾ .skip
private def copyArg : Body := .assign 1 (.operand (.copy 0)) ⨾ finish
private def fallback := Arms.otherwise (.unreachable ⨾ .skip)

private def graph (arms : Arms) : Language.Function :=
  ⟨
    ⟨0,[.type_term .bool,.type_term (.int .u32)]⟩,[.bool],
    .bool,[.bool,.int .u32] ++ scratchTypes,
    toBlock 2 0 ⨾ .loop (dispatch 2 arms) ⨾ .skip
  ⟩

private def test : Body := .cond (.copy 0) (jump 1) (jump 2) ⨾ .skip

private def repeatArms :=
  Arms.arm [0] (jump 1) (.arm [1] test (.arm [2] copyArg fallback))

def repeatIf := graph repeatArms

private theorem start {arms : Arms} {T : Flow → Assertion R}
    (locals : F.locals = local_types (graph arms))
    (loop
      : Triple L c P
          (run_statement (context_for F) F.locals (.loop (dispatch 2 arms))
            (Denotation.update l 2 (pc 0)))
          T)
    : Triple L c P (run_body (context_for F) F.locals (graph arms).body l) T := by
  have first : (run_statement (context_for F) F.locals (toBlock 2 0) l).raw.out.1 =
      .ret (.normally (Denotation.update l 2 (pc 0))) := by rw [locals]; rfl
  unfold graph
  rw [run_body]
  change Triple _ _ _ (run_statement _ _ _ _ >>= _) _
  rw [bind_return first,and_then]
  exact trailing_skip (F := F) rfl loop

private theorem argument {arms : Arms} (locals : F.locals = local_types (graph arms))
    (ready : Ready F (parameters (graph arms)) l)
    : ∃ b, l 0 = some (.bool b) := by
  have slot : local_type F 0 = some (.scalar .bool) := by rw [local_type,locals]; rfl
  obtain ⟨v,read,_,_,enc⟩ := ready 0 _ slot rfl
  cases v <;> first | exact ⟨_,read⟩ | contradiction

section Repeat
open Rust.Borrow.Places Rust.Coverage
open Rust.Borrow.Flow (
  Allowed AllowedAt Analysis Analyzed May Source Step
  CompatibleStorage jointStep_iff retiring
)

private def labelsOfLoop (b : Nat) := b = 0 ∨ b = 1 ∨ b = 2

def repeatSource : Source where
  accesses _ b :=
    match b with
    | 0 => some ([],[1])
    | 1 => some ([(0,⟨[],.copy⟩)],[2,1])
    | 2 => some ([(0,⟨[],.copy⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)],[])
    | _ => none
  permissions _ _ := ⟨True,False⟩
  reference _ := none
  outlivesResult _ := False
  returnsAt b := b == 2

private def annotations : Graph Step
  | 0 => some ([],[1])
  | 1 => some ([.read 0 [] false],[2,1])
  | 2 => some ([.read 0 [] false,.write 1 [],.read 1 [] true],[])
  | _ => none

-- The argument remains initialized at the loop header. The only move
-- occurs in the return arm, which has no successors.
theorem repeat_analyzed : Analyzed repeatSource repeatIf := by
  let info : Analysis :=
    ⟨fun b _ => labelsOfLoop b,fun _ i => May.entry (decide (i < 1))⟩
  have scalarStep {env : Rust.Borrow.Flow.Environment} {x : Step}
      (access : AllowedAt repeatSource repeatIf.parameters.length env x)
      (cleanup : retiring repeatSource x = true) : Allowed repeatSource repeatIf env x :=
    jointStep_iff.mpr ⟨access,by simp [CompatibleStorage,repeatSource],fun _ => cleanup⟩
  refine ⟨annotations,info,⟨labelsOfLoop,.inl rfl,?_⟩,.inl rfl,?_,?_⟩
  · rintro _ (rfl|rfl|rfl)
    all_goals refine ⟨_,_,rfl,rfl,?_,?_,?_,rfl,?_⟩
    all_goals simp [labelsOfLoop,Step.events,repeatSource,Source.contains,or_imp,forall_and] <;> decide
  · intro i _
    exact ⟨id,id,fun _ _ => id⟩
  · rintro _ ⟨_,rfl|rfl|rfl⟩
    all_goals
      refine ⟨_,_,rfl,?_,?_⟩
      · intro env _
        constructor
        · repeat' first | exact trivial | refine ⟨scalarStep ⟨rfl,trivial⟩ rfl,?_⟩
        · simp [info,labelsOfLoop]
      · intro i _
        match i with
        | 0 | 1 | _ + 2 =>
          simp [info,May.entry,May.Valid,May.Permits,May.Includes,May.transfer,
            Rust.Borrow.Flow.uses,Step.events,onLocal,repeatSource,Rust.Borrow.Places.Typed,
            Rust.Borrow.Authorized,MarksPlace,Rust.Borrow.Flow.readMode]

private theorem repeat_rows (locals : F.locals = local_types repeatIf)
    (result : F.result = .scalar .bool)
    : DispatchRows F repeatSource repeatIf 2 repeatArms labelsOfLoop := by
  have slot : local_type F 2 = some (.scalar (.int .u32)) := by rw [local_type,locals]; rfl
  have arg : local_type F 0 = some (.scalar .bool) := by rw [local_type,locals]; rfl
  have ret : local_type F 1 = some F.result := by rw [local_type,locals,result]; rfl
  refine ⟨.inl rfl,?_⟩
  rintro _ (rfl|rfl|rfl)
  · exact ⟨jump 1,⟨slot,pc 0,0,rfl,⟨rfl,_,rfl⟩,rfl,rfl⟩,
      .jump ⟨_,_,rfl,fun _ _ _ => rfl,by decide,.inr (.inl rfl)⟩⟩
  · refine ⟨test,⟨slot,pc 1,1,rfl,⟨rfl,_,rfl⟩,rfl,rfl⟩,
      .branch (.read arg (.inl rfl)) (.jump ⟨_,_,rfl,?_,by decide,.inr (.inl rfl)⟩)
        (.jump ⟨_,_,rfl,?_,by decide,.inr (.inr rfl)⟩)⟩
    all_goals rintro (_|i) _ _ <;> rfl
  · rw [result] at ret
    refine ⟨copyArg,⟨slot,pc 2,2,rfl,⟨rfl,_,rfl⟩,rfl,rfl⟩,
      .finish (.assign ret (.read arg (.inl rfl))
        (.ret (.read (by rw [result]; exact ret) (.inr rfl)))) ⟨_,_,rfl,?_,rfl⟩⟩
    rintro (_|_|i) _ _ <;> rfl

theorem repeat_safe (entry : Entry laws s around goal repeatIf)
    (partialClaim : ¬ IsTotal Z.typing.fold)
    (ledger : Z.typing.carried = S.logic.obligations Z.typing.thread.id [])
    : Safe laws s around goal
        (.about .to_go_on (.before_body repeatIf.body .in_function)) :=
  Rust.Compatibility.analysis_dispatch entry rfl
    (repeat_rows entry.locals (Option.some.inj entry.result.symm)) partialClaim ledger
    repeat_analyzed

-- The register theorem also covers a conditional back edge with no
-- reference parameters. Both targets are justified by the source row.
open Rust.References
private def scalarArgs : RegisterTypes :=
  { roots := [], cap := fun _ => false, fields := fun _ => [] }

private theorem repeat_typed (locals : F.locals = local_types repeatIf)
    (result : F.result = .scalar .bool)
    : Rust.WellTyped F repeatSource repeatIf (.registers scalarArgs) := by
  have pc : local_type F 2 = some (.scalar (.int .u32)) := by rw [local_type,locals]; rfl
  have arg : local_type F 0 = some (.scalar .bool) := by rw [local_type,locals]; rfl
  have ret : local_type F 1 = some (.scalar .bool) := by rw [local_type,locals]; rfl
  have read : TypedOperand F repeatIf (.scalar .bool) (.copy 0) [(0,⟨[],.copy⟩)] :=
    .register (move := false) (by decide) arg
  refine .dispatch (pc := 2) (arms := repeatArms) (count := 3)
    (offsets := fun _ => Eq initialLocations)
    ⟨rfl,by decide,by simp [scalarArgs],by simp [repeatSource],rfl⟩
    rfl (by decide) rfl rfl pc rfl ?_
  rintro j _ xs next _ bound _ row rfl
  change j < 3 at bound
  match j with
  | 0 =>
      cases row
      exact ⟨
        [],
        rfl,
        .ordinary <| .jump pc rfl (by decide) ⟨rfl,1,by decide,rfl,by decide,rfl⟩
      ⟩
  | 1 =>
      cases row
      refine ⟨[],rfl,.ordinary <| .branch (reads := [(0,⟨[],.copy⟩)]) read ?_ ?_⟩
      · exact .jump pc rfl (by decide) ⟨rfl,1,by decide,rfl,by decide,rfl⟩
      · exact .jump pc rfl (by decide) ⟨rfl,2,by decide,rfl,by decide,rfl⟩
  | 2 =>
      cases row
      refine ⟨[],rfl,.ordinary <| .assign (reads := [(0,⟨[],.copy⟩)]) read ret rfl ?_⟩
      exact .ret (move := true) (by decide) (result.symm ▸ ret)
  | _ + 3 => omega

-- The 1 → 1 back edge cannot be ranked. Keep an arbitrary postcondition
-- while using the ordinary memory-safety claim.
theorem repeat_partial {C : Type} {interpret : C → Triples.State.Pred C}
    {m : Triples.State.RunClaims} {contracts : Triples.State.Contracts C}
    {base : Scene D (Stored.setting interpret D m contracts)}
    {rules : HolderLaws (Rust.partialScene base)}
    (entry : FrameMatches (Rust.partialScene base) s around repeatIf)
    (post
      : ∀ w,
          HasType D base.typing.frame.result w
          → Entails (Rust.partialScene base).typing.carried
              ((activation (Stored.setting interpret D m contracts) base.typing).post w))
    : Safe rules s around goal
        (.about .to_go_on (.before_body repeatIf.body .in_function)) := by
  refine Rust.Compatibility.safety_compatibility (Z := base) (laws := {rules with}) _ _ _
    (repeat_typed entry.locals (Option.some.inj entry.result.symm))
    (.registers (P := fun _ _ => emp)
      ⟨⟨entry,by simp [scalarArgs],by simp [scalarArgs],rfl,by simp [NestedCells,scalarArgs]⟩,?_⟩)
    ⟨fun _ _ _ h => False.elim h, (fun _ h => nomatch h), .empty rfl (fun _ => rfl)⟩
    (Rust.Borrow.Flow.analyzed_iff.mp repeat_analyzed)
  intro base' w ty
  rw [show bundle (fun _ _ => emp) base' scalarArgs.roots = emp by rfl,emp_sep]
  exact post w ty

end Repeat

def echo : Language.Function :=
  ⟨⟨0,[.type_term .bool]⟩,[.bool],.bool,.bool :: scratchTypes,copyArg⟩

private def send := Statement.call 1 (.function 18 []) [.copy 0]
private def callArms := Arms.arm [0] (send ⨾ jump 1) (.arm [1] finish fallback)
def forward := graph callArms

private abbrev invokeEcho (b : Bool) :=
  Invocation.call ⟨18,[]⟩ [.bool b] (.scalar .bool)

def leaf : Fold := ⟨false,none,some .no_calls,false⟩
def caller : Fold := ⟨false,none,some (.above_both .no_calls .no_calls),false⟩

structure EchoRow (L : Logic R) (me : Nat) (b : Bool) where
  z : L.Ghost (invokeEcho b)
  fold : L.fold _ z = leaf
  pre : L.pre me _ z = emp
  post : ∀ v, L.post me _ z v = (given (v = Value.bool b) emp)

-- The selected row is satisfied by the lowered callee for both values.
theorem echo_contract {me : Nat} {b : Bool} (row : EchoRow L me b)
    (ctx : Denotation.Context)
    : Triple L ⟨me,L.fold _ row.z⟩ (L.pre me _ row.z)
        (run_function ctx echo [.bool b]) (L.post me _ row.z) := by
  apply Triple.of_ret (a := .bool b)
  · cases b <;> rfl
  · erw [row.post]
    exact fun _ _ _ => ⟨rfl,trivial⟩

private def progress (x : Locals) : Nat :=
  match x 2 with
  | some (.int .u32 (.pos 0)) => 1
  | _ => 0

private theorem forward_body (locals : F.locals = local_types forward)
    (result : F.result = .scalar .bool) (ready : Ready F (parameters forward) l)
    (fold : c.fold = caller) (rows : ∀ b, EchoRow L c.thread b)
    : Triple L c P (run_body (context_for F) F.locals forward.body l) (returned F P) := by
  obtain ⟨b,arg⟩ := argument locals ready
  let J := fun x : Locals => given
    ((x 2 = some (pc 0) ∧ x 0 = some (.bool b)) ∨
     (x 2 = some (pc 1) ∧ x 1 = some (.bool b))) P
  apply start locals
  apply consequence (P := J (Denotation.update l 2 (pc 0))) _
    (loop_wf (J := J) (measure progress).wf _) (fun _ => entails_refl _)
  · exact fun _ _ h => ⟨.inl ⟨rfl,arg⟩,h⟩
  intro x
  apply Rust.Proofs.with_fact
  rintro (⟨atPC,input⟩|⟨atPC,output⟩)
  · apply dispatch_step atPC (k := 0) rfl
    change Triple _ _ _ (run_body _ _ (send ⨾ jump 1) _) _
    rw [run_body]
    let row := rows b
    have dest : local_type F 1 = some (.scalar .bool) := by rw [local_type,locals]; rfl
    have args : Language.traverse (Denotation.read (context_for F) x) [.copy 0]
        = some [.bool b] := by simp [Language.traverse,Denotation.read,input,Language.bind]
    let y := Denotation.update x 1 (.bool b)
    have sent : Triple L c P (run_statement (context_for F) F.locals send x)
        (fun r => given (r = .normally y) P) := by
      apply call_statement (carry := P) (callee := ⟨18,[]⟩) rfl rfl args dest row.z
      · erw [fold,row.fold]
        exact ⟨id,.inl ⟨.first_below,id⟩⟩
      · erw [row.pre,emp_sep]
        exact entails_refl _
      · erw [row.fold]
        intro bad
        contradiction
      · intro v
        erw [row.post]
        rintro _ _ ⟨a,d,j,⟨rfl,_⟩,p⟩
        exact ⟨⟨rfl,_,rfl⟩,rfl,P.mono (fun _ => id) (R.comm j) p⟩
    apply bind_when sent
    rintro _ rfl
    let z := Denotation.update y 2 (pc 1)
    apply Triple.of_ret (a := .normally z)
    · rw [locals]; rfl
    · have dec : progress z < progress x := by
        unfold progress
        rw [atPC]
        exact Nat.zero_lt_one
      exact fun _ _ p => ⟨dec,.inr ⟨rfl,rfl⟩,p⟩
  · apply dispatch_step atPC (k := 1) rfl
    change Triple _ _ _ (run_body _ _ finish _) _
    apply Triple.of_ret (a := .returning (.bool b))
    · simp only [finish,run_body,run_statement,late_method,is_some,reserving,
        Denotation.read,output]
      rfl
    · have typed : HasType D F.result (.bool b) := by rw [result]; exact ⟨rfl,_,rfl⟩
      exact fun _ _ h => ⟨⟨_,typed,rfl⟩,h⟩

theorem forward_safe (entry : Entry laws s around goal forward)
    (fold : Z.typing.fold = caller) (rows : ∀ b, EchoRow S.logic Z.typing.thread.id b)
    : Safe laws s around goal
        (.about .to_go_on (.before_body forward.body .in_function)) := by
  apply safe_body entry
  intro W hw hg ended l ready P
  exact forward_body entry.locals (Option.some.inj entry.result.symm) ready fold rows

open Rattle.Triples.State

-- An actual family of rows, indexed by the invocation. No row is
-- provided for the wrong function, signature or argument.
def contracts (C : Type) : Contracts C where
  Ghost i := {b : Bool // i = invokeEcho b}
  fold _ _ := leaf
  pre _ _ _ := emp
  post _ _ z v := given (v = .bool z.val) emp

def rows {C : Type} (interpret : C → Pred C) (D : Declarations) (m : RunClaims) (me : Nat)
    (b : Bool)
    : EchoRow (Stored.setting interpret D m (contracts C)).logic me b :=
  ⟨⟨b,rfl⟩,rfl,rfl,fun _ => rfl⟩

-- The static proof uses the block table, including the self-edge.
-- The Boolean selects the call fixture or the loop fixture.
open Rust.Borrow (Permissions Describes available Authorized CanRead CanWrite)
open Rust.Borrow.Places

private def labels (call : Bool) := if call then [0,1] else [0,1,2]

private def block (call : Bool) (i bb : Nat) : List Use × List Nat :=
  let next :=
    if call then
      (if bb == 0 then [1] else [])
    else if bb == 0 then
      [1]
    else if bb == 1 then
      [2,1]
    else
      []
  let uses : List Use :=
    match i with
    | 0 => if (call && bb == 0) || (!call && bb != 0) then [⟨[],.copy⟩] else []
    | 1 =>
        if call then
          (if bb == 0 then [⟨[],.write⟩] else [⟨[],.move⟩])
        else if bb == 2 then
          [⟨[],.write⟩,⟨[],.move⟩]
        else
          []
    | _ => [⟨[],.write⟩,⟨[],.copy⟩]
  (uses,next)

def table (src : Rust.MIR.Function) (call : Bool) :=
  [0,1,2].map (fun i => (labels call).map (localBlock src (some 2) i))
  = [0,1,2].map (fun i => (labels call).map (some ∘ block call i))

private def inv (call : Bool) (i bb : Nat) (s : Option Rust.Borrow.Places.State) :=
  bb ∈ labels call ∧ s = atEntry (i == 0 || (bb != 0 && (i == 2 || call)))

def perms (i : Local) : Path → Permissions := fun _ => ⟨True,i = 2⟩

def events (src : Rust.MIR.Function) (call : Bool) : Describes Use :=
  fun b i xs =>
    b = (if call then forward else repeatIf).body
    ∧ if i < 3 then PrefixOf (localBlock src (some 2) i) 0 xs else xs = []

theorem covered (src : Rust.MIR.Function) (call : Bool) (seen : table src call)
    : Rust.Coverage.Covered (some (if call then forward else repeatIf))
        (events src call) perms := by
  refine ⟨_,rfl,?_⟩
  intro i hi
  by_cases h : i < 3
  case neg =>
    simp only [BorrowSafe,Rust.Borrow.OnLocal,events,ite_eq_right h,true_and]
    refine ⟨⟨_,rfl⟩,?_⟩
    rintro _ rfl
    cases decide (i < (if call then forward else repeatIf).parameters.length) <;> trivial
  have bound : i ∈ [0,1,2] := by
    simp; omega
  have data := List.map_inj_left.mp (List.map_inj_left.mp seen i bound)
  have initial : decide (i < (if call then forward else repeatIf).parameters.length) =
      (i == 0) := by
    apply Bool.eq_iff_iff.mpr
    cases call <;> change decide (i < 1) = true ↔ _ <;> simp
  rw [initial]
  simp only [BorrowSafe,Rust.Borrow.OnLocal,events,ite_eq_left h,true_and]
  apply loop_coverage _ _ _ (inv call i)
  constructor
  · cases call <;> exact ⟨.head _,by simp⟩
  rintro bb _ ⟨valid,rfl⟩
  refine ⟨_,_,data bb valid,?_⟩
  simp [labels] at valid
  simp at bound
  cases call <;> simp at valid <;>
    rcases bound with rfl|rfl|rfl <;> rcases valid with rfl|rfl|rfl <;>
    simp [inv,labels,atEntry,CheckAt,AcceptsFrom,fromEntry,afterInitialization,
      Option.elim,Accepts,Rust.Borrow.Places.Typed,perms,Authorized,Allowed,Accessible,
      afterUse,Rust.Borrow.Places.advance,available,CanRead,CanWrite] <;> rfl

-- A single traversal can move the argument. The second traversal
-- would reuse it, so no invariant can certify this back edge.
private def moves : Blocks := fun _ => some ([⟨[],.move⟩],[0])

example : ¬ ∃ cert, Invariant moves (perms 0) true cert := by
  rintro ⟨cert,ok⟩
  have twice : PrefixOf moves 0 [⟨[],.move⟩,⟨[],.move⟩] :=
    .edge (α := Use) (j := 0) (xs := [⟨[],.move⟩]) (rest := [⟨[],.move⟩]) rfl
      (.head _) (.stop rfl (List.prefix_refl _))
  have valid := (loop_coverage _ _ _ cert ok).2 _ twice
  have init := (valid.2.2.2.1.2 []).1
  contradiction

-- Even a reachable successor with no recorded accesses requires a block.
example
    : ¬ ∃ cert,
          Invariant (fun i => if i = 0 then some ([],[1]) else none)
            (perms 0) false cert := by
  rintro ⟨cert,start,step⟩
  obtain ⟨xs,next,block,_,edges⟩ := step _ _ start
  cases block
  obtain ⟨_,_,missing,_⟩ := step 1 _ (edges 1 (.head _))
  contradiction

end Tests.Rust.Control
