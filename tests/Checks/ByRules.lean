-- The check body from rattle/logic/typing/tests/src/ByRules.antt.
-- Reference: rattle/logic/typing/src/Rules/Control.antt
-- Reference: rattle/logic/typing/src/Rules/Operators/Chars.antt
-- Reference: rattle/logic/typing/src/Rules/Places.antt
-- The check body returns 3, and the only permitted user panic has a false input.
import Rattle

namespace Tests.ByRules
open Rattle Rattle.Language Rattle.Assertions Rattle.Ownership Rattle.Triples
  Rattle.Sep.Statements Rattle.Typing Rattle.Typing.Rules

variable {D : Declarations} {R : Resources.{0}} {S : Setting R}

def checkBody : Body :=
  .seq
    (.cond (.copy 0)
      (.seq (.«return» (.constant (.int .u8) 3)) .skip)
      (.seq (.abort .user_abort) .skip))
    .skip

def result (m : Model) (_ : Ends) := m = .number 3

def input (S : Setting R) (τ : Token) (ok : Bool) : Context S :=
  ⟨τ,[],[],[⟨Scalar .bool,.bool ok,fun _ => .number (cond ok 1 0)⟩],fun _ => True,[],[],0⟩

def locals (ok : Bool) : Assigned := [(0,.scalar .bool,.bool ok)]

-- All contexts of this shape, including the total non-panicking case.
theorem check (laws : Holders.Rules S) (merge : Combines S)
    (possible : ∀ P, Entails (S.observed P) (given (∃ π, P π) emp))
    (X : Typing D R) (ok : Bool) (vs : Variables S)
    (ty : X.frame.result = .scalar (.int .u8))
    (post : X.post = fresult S (Scalar (.int .u8)) result)
    (thread : X.carried = X.returned)
    (may : ok = false → X.fold.may_abort = true)
    : Past X (with_variables vs (input S X.token ok)) (locals ok)
        (.before_body checkBody .in_function) := by
  refine by_branch (Γ := with_variables vs (input S X.token ok)) (A := locals ok) (src := .copy 0) laws (r := .bool ok) (v := fun _ => .number (cond ok 1 0)) rfl rfl ?_ ?_
  · apply by_constant laws (.int .u8) (.int .u8 (.pos 3))
    apply leave_function (r := .int .u8 (.pos 3))
    · rw [ty]; rfl
    · exact by_result (T := Scalar (.int .u8)) (v := fun _ => .number 3)
        laws merge result ⟨rfl,rfl⟩ (congrFun post _) thread (fun _ _ => rfl)
  · apply by_abort possible
    intro π facts
    apply may
    cases ok
    · rfl
    · cases facts.2

-- Store a Boolean in a local, open and end a lifetime with the holder
-- present, then use the cursor to copy or move the argument back out.
theorem via_local (B : Holders.LoanRules S) (world : S.logic.world = S.world)
    (promise : ∀ scope, PromisesModel S scope) (copy : Bool)
    (split : Splits S) (fresh : NewAtom S) (merge : Combines S) (expire : Expires S)
    {X : Typing D R} {g : Assigned × Position R} (ok : Bool)
    (next
      : ∀ h : Holding S,
          h.loans = (if copy then clean else moved_out)
          → Derivation X (with_variables [(0,h)] (input S X.token ok)) g)
    : Derivation X (input S X.token ok) g := by
  let cell : Cell R := ⟨fun m => Scalar .bool m (.bool ok),emp,fun _ _ => emp⟩
  let H : Bare S [] := ⟨cell,leaf_form S cell,
    Holders.leaf B cell (fun _ => Holders.forget) (fun _ => .inl fun _ => entails_refl _)⟩
  let v : Later := fun _ => .number (cond ok 1 0)
  let h := held_by H clean v
  let Γ := input S X.token ok
  let Δ := with_variable 0 h (with_operands [] Γ)
  apply Rules.define (Γ := Γ) (T := Scalar .bool) (r := .bool ok) (rest := []) (v := v)
    B.toRules world (promise _) 0 H rfl rfl
  change Derivation X Δ g
  apply by_begin split fresh 7 rfl
  intro a
  apply by_end merge expire 7 rfl
  change Derivation X Δ g
  apply at_variable (h := h) B.toRules (promise _) 0
    (if copy then .to_read else .to_change) rfl
  have done (purpose : Purpose) (L : Loans) (status : L = (if copy then clean else moved_out)) :
      Reached X (with_operand (Scalar .bool) (.bool ok) v Δ) purpose
        (from_variable purpose 0 h Δ.variables) (held_by H L v) g := by
    apply leave B.toRules world rfl
    cases purpose <;> exact next (held_by H L v) status
  cases copy
  · exact take_local B.toRules world promise rfl rfl rfl (fun _ e => nomatch e) (done .to_change moved_out rfl)
  · have copies (m : Model) : Entails (cell.full m) (cell.full m ∗ cell.full m) :=
      fun _ r h => ⟨r,_,R.right_unit _,h,h.choose,trivial⟩
    exact read_local B.toRules world promise rfl copies rfl (fun _ e => nomatch e) (done .to_read clean rfl)

-- Start with the caller's token and the thread resources alone. The
-- proof supplies the operand, facts and reserves, then opens and retires
-- a lifetime before executing the very same MIR body.
theorem run_check {C : Type} (interpret : C → State.Pred C) (m : State.RunClaims)
    (contracts : State.Contracts C) (X : Typing D (State.space C)) (ok : Bool)
    (ty : X.frame.result = .scalar (.int .u8))
    (post
      : X.post
        = fresult (Stored.setting interpret D m contracts) (Scalar (.int .u8)) result)
    (thread : X.carried = X.returned)
    (may : ok = false → X.fold.may_abort = true)
    : let S := Stored.setting interpret D m contracts
      Executes S.logic (activation S X) (alive S X.token ∗ X.carried) (locals ok)
        (.about .to_go_on (.before_body checkBody .in_function)) := by
  let S := Stored.setting interpret D m contracts
  let Γ := input S X.token ok
  have laws := (Holders.Stored.loan_rules interpret D m contracts).toRules
  have run : Past X Γ (locals ok) (.before_body checkBody .in_function) := by
    apply via_local (Holders.Stored.loan_rules interpret D m contracts) rfl
      Holders.Stored.promise_model true Holders.Stored.atom_split Holders.Stored.new_atom
      Holders.Stored.combine_atoms Holders.Stored.expire_atom ok
    intro h _
    exact check laws Holders.Stored.combine_atoms observed_possible X ok [(0,h)] ty post thread may
  apply (from_settled (run.executes [])).weaken
  have scalar : Entails emp (operands S Γ.operands) := by
    change Entails emp (valued S (fun m => Scalar .bool m (.bool ok)) _ ∗ emp)
    rw [sep_emp]
    apply Entails.then' _ (Holders.valued_at laws _ (scalar_model (.bool ok)))
    exact fun _ _ _ => ⟨rfl,trivial⟩
  have facts : Entails emp (S.observed Γ.Facts) := laws.always (fun _ => trivial)
  have split := starting_tools (S := S) Holders.Stored.atom_split X.token
  rw [sep_emp] at split
  have entry := (frame split (entails_refl X.carried)).then'
    ((Holders.add_right scalar).then' (Holders.add_right facts))
  apply entry.then'
  apply Holders.same
  change _ = (alive S (halved X.token) ∗ emp) ∗ emp ∗ operands S Γ.operands ∗
    S.observed Γ.Facts ∗ X.carried ∗ emp ∗ alive S (halved X.token) ∗ emp
  simp only [emp_sep,sep_emp]
  ac_rfl

example : may_end forever [] = false := rfl
example : may_end 7 [[2,7]] = false := rfl
example : may_begin 7 [(7,3)] [] = false := rfl
example : may_begin 7 [] [[7]] = false := rfl
example : now_live (3,42) [(5,1),(2,3)] = [(5,1),(3,42),(2,3)] := rfl
example : now_ended 7 [(7,1),(3,5),(7,8)] [9] = [1,8,9] := rfl
example : same_guards [[1],[2],[2]] [[2],[1],[2]] = true := rfl
example : same_guards [[1],[2],[2]] [[1],[2]] = false := rfl
example : same_guards [[1,2]] [[2,1]] = false := rfl

example {X : Typing D R} {Γ : Context S} {s : Stack R}
    (dest : local_type X.frame 1 = some (.scalar .bool))
    (next : Past X Γ [(1,.scalar .bool,.bool true)] s)
    : Before X Γ [] (.assign 1 (.operand (.constant .bool 1))) s :=
  by_assign dest (Computes.operand (X := activation S X) (src := .constant .bool 1) rfl)
    next

-- A u32 tag with two listed arms and a default. The default cannot
-- be discharged by the proof for an unreachable branch if case 1 exists.
def arms : Arms :=
  .arm [0] (.seq .unreachable .skip)
    (.arm [2] (.seq .unreachable .skip) (.otherwise .skip))

example : not_listed (all_keys arms) 0 3 = [1] := rfl
example : chosen_arm 1 arms = .skip := rfl

example (laws : Holders.Rules S)
    (possible : ∀ P, Entails (S.observed P) (given (∃ π, P π) emp))
    {X : Typing D R} {Γ : Context S} {s : Stack R} {A : Assigned}
    (v : Later) (tag : Value)
    (top : IsOnTop Γ Tag tag (tag_of v) [])
    (code : local_value A 0 = some (.scalar (.int .u32),tag))
    (known : Shows Γ fun π => v π = .pair (.number 1) (.number 0))
    (next
      : Past X (with_fact (fun π => IsOfVariants [0,0,0] [1] (v π)) (with_operands [] Γ))
          A (.before_body .skip s))
    : Before X Γ A (.switch (.copy 0) arms) s := by
  apply Rules.«by_cases» laws [0,0,0] v top code
  · intro π f
    rw [known π f]
    exact ⟨by decide,rfl⟩
  refine ⟨by_unreachable possible ?_,by_unreachable possible ?_,next⟩
  all_goals
    rintro π ⟨f,eq⟩
    rw [known π f] at eq
    simp [IsOfVariants,IsOfVariant] at eq

-- Local examples exercising the cuts from typing/src/Rules/Control.antt.
private def meeting (Γ : Context S) : Meeting S :=
  ⟨Unit,fun _ => [],fun _ => Γ,fun _ => 0⟩

private theorem drop_locals (Γ : Context S) : Weakens Γ (with_variables [] Γ) :=
  ⟨rfl,trivial,fun _ => id⟩

-- Both arms arrive, dropping any local holdings at the join. The symbolic
-- Boolean survives since neither branch assigns to its local.
theorem join_flags (laws : Holders.Rules S) (world : S.logic.world = S.world)
    (promise : PromisesModel S outermost) (X : Typing D R) (Γ : Context S)
    (ok : Bool) (s : Stack R) (next : Past X (with_variables [] Γ) (locals ok) s)
    : Before X Γ (locals ok) (.cond (.copy 0) .skip .skip) s := by
  let M := meeting (with_variables [] Γ)
  apply by_join M
  · apply by_flag_test (A := locals ok) (Γ := Γ) (src := .copy 0) (r := .bool ok) rfl
    all_goals
      intro _
      exact by_arrive laws world promise M () rfl (drop_locals Γ)
  · intro _
    exact next

-- Exit depth one leaves the loop and the surrounding block. The first
-- alternative of MayLoop does not consume an empty-ledger assumption.
theorem loop_exit (laws : Holders.Rules S) (world : S.logic.world = S.world)
    (promise : PromisesModel S outermost) (X : Typing D R) (Γ : Context S)
    (next
      : Past X (with_variables [] Γ) (locals true) (.before_body checkBody .in_function))
    : Before X Γ (locals true) (.loop (.seq (.exit 1) .skip))
        (.in_block (.before_body checkBody .in_function)) := by
  refine by_loop laws world promise True (.inl trivial) (meeting (with_variables [] Γ))
    () rfl (drop_locals Γ) ?_
  intro _
  exact next

-- A nondecreasing back edge needs a partial claim and an empty ledger.
theorem loop_forever (laws : Holders.Rules S) (world : S.logic.world = S.world)
    (promise : PromisesModel S outermost)
    (possible : ∀ P, Entails (S.observed P) (given (∃ π, P π) emp))
    (X : Typing D R) (Γ : Context S) (part : ¬ IsTotal X.fold)
    (empty : Entails X.carried (free S.logic X.thread.id X.carried))
    : Before X Γ [] (.loop .skip) .in_function := by
  let M := meeting (with_variables [] Γ)
  refine by_loop laws world promise False (.inr ⟨part,empty⟩) M () rfl (drop_locals Γ) ?_
  intro y
  exact by_continue laws world promise possible M () rfl (drop_locals (with_variables [] Γ))
    (fun _ _ h => h.elim)

example : ¬ HasValues (locals true) (locals false) := by
  intro e
  change [some (Concrete.scalar .bool,Value.bool true)] = [some (Concrete.scalar .bool,Value.bool false)] at e
  cases e

example
    : untouched_by (.loop (.seq (.assign 0 (.operand (.copy 1))) .skip)) (locals true)
      = [] :=
  rfl

example
    : IsChar 0xd7ff
      ∧ ¬ IsChar 0xd800
      ∧ ¬ IsChar 0xdfff
      ∧ IsChar 0xe000
      ∧ IsChar 0x10ffff
      ∧ ¬ IsChar 0x110000 := by unfold IsChar; omega

-- A byte can always become a character, even with other pending operands.
example (laws : Holders.Rules S) (Γ : Context S) (r : Value) (v : Later)
    (possible : ∀ P, Entails (S.observed P) (given (∃ π, P π) emp))
    (X : Typing D R) (A : Assigned) (p : Position R) (source : Operand)
    (code : operand_in X.frame A source = some (.scalar (.int .u8),r))
    (next : Derivation X (with_operand Character r v Γ) (A,p))
    : Derivation X (with_operand (Scalar (.int .u8)) r v Γ) (A,p) := by
  apply knowing_a_byte Γ r laws v source code
  let Δ := with_fact (fun π => number_of (v π) < 256) Γ
  apply number_as_char Δ r laws possible (.int .u8) v Γ.Facts _ next
  intro π facts
  refine ⟨?_,facts.1⟩
  have bound := facts.2
  unfold IsChar
  omega

-- Navigate the second field of a three-field holding. Rebuilding both
-- pairs on a read must preserve the original value, including its siblings.
theorem read_second (laws : Holders.Rules S) (world : S.logic.world = S.world)
    (promise : ∀ scope, PromisesModel S scope) (split : ∀ scope, SplitsModel S scope)
    {X : Typing D R} {g : Assigned × Position R}
    (Γ : Context S) (a b c : Bare S []) (v : Later)
    (T : Model → Value → Assertion R) (r : Value)
    (shape : b.cell.full = fun m => T m r)
    (copies : ∀ m, Entails (b.cell.full m) (b.cell.full m ∗ b.cell.full m))
    (next
      : Derivation X
          (with_operand T r (fun π => Holders.field_model 1 (v π))
            (with_variable 0
              (held_by (by_fields laws a (by_fields laws b c))
                (with_below .right (with_below .left clean clean) clean) v)
              Γ)) g)
    : Derivation X
        (with_variable 0 (held_by (by_fields laws a (by_fields laws b c)) clean v) Γ)
        g := by
  let tail := by_fields laws b c
  let root := by_fields laws a tail
  refine at_stated (K := clean) laws (promise _) 0 .to_read root clean v rfl rfl ?_
  refine later_fields (a := a) (b := tail) (L := clean) (v := v)
    laws world promise split ⟨rfl,rfl,rfl⟩ ?_
  refine this_field (a := b) (b := c) (L := clean) (v := fun π => right_of (v π))
    laws world promise split ⟨rfl,rfl,rfl⟩ ?_
  refine read_local (T := T) (r := r) laws world promise shape copies rfl
    (fun _ e => nomatch e) ?_
  exact leave laws world rfl next

-- Even a read needs evidence for which variant the shell contains.
-- After visiting a field, the returned loans must be installed in that
-- variant, and the observation must recover the whole original model.
theorem read_variant (B : Holders.LoanRules S) (world : S.logic.world = S.world)
    (possible : ∀ P, Entails (S.observed P) (given (∃ π, P π) emp))
    (promise : ∀ scope, PromisesModel S scope) (split : ∀ scope, SplitsModel S scope)
    {X : Typing D R} {g : Assigned × Position R}
    (Γ : Context S) (v : Later) (C : Cell R) (rem : Nat → Holders.Shell R)
    (valid : Model → Ends → Prop) (a b : Nat → Bare S [])
    (law
      : Holders.IsPart (Holders.variant_part 2 rem valid) S C
          (fun i => (by_fields B.toRules (a i) (b i)).cell))
    (known : Shows Γ (fun π => IsAtVariant 2 1 (v π)))
    (T : Model → Value → Assertion R) (r : Value)
    (shape : (a 1).cell.full = fun m => T m r)
    (copies : ∀ m, Entails ((a 1).cell.full m) ((a 1).cell.full m ∗ (a 1).cell.full m))
    (next
      : Derivation X
          (with_operand T r (fun π => left_of (right_of (v π)))
            (with_variable 0
              (held_by (by_part B (fun i => by_fields B.toRules (a i) (b i)) law)
                (with_variant 1 (with_below .left clean clean) clean) v)
              Γ))
          g)
    : Derivation X
        (with_variable 0
          (held_by (by_part B (fun i => by_fields B.toRules (a i) (b i)) law) clean v) Γ)
        g := by
  let fields := fun i => by_fields B.toRules (a i) (b i)
  refine at_stated (K := clean) B.toRules (promise _) 0 .to_read
    (by_part B fields law) clean v rfl rfl ?_
  refine in_fields (L := clean) (v := v) B world possible promise split fields law 1
    ⟨rfl,rfl,rfl⟩ trivial known ?_
  refine this_field (a := a 1) (b := b 1) (L := clean) (v := fun π => right_of (v π))
    B.toRules world promise split ⟨rfl,rfl,rfl⟩ ?_
  refine read_local (T := T) (r := r) B.toRules world promise shape copies rfl
    (fun _ e => nomatch e) ?_
  exact leave B.toRules world rfl next

end Tests.ByRules
