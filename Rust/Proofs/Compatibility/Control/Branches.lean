-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rust.Proofs.Compatibility.Control.Spec
public import Rust.Proofs.Compatibility.Transfers.Safety
public import Rust.Proofs.Compatibility.Bind

@[expose] public section
namespace Rust.Transfers
open Rust.Coverage
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements Rattle.Triples
  Rattle.Assertions
open Rattle.Checker Rattle.Ownership Rattle.Typing
open Rust.Borrow Rust.Borrow.Places

variable {D : Declarations} {F : Frame D} {pc : Local} {arms : Arms}
  {b : Body} {xs : List Traces} {init : Local → Bool} {l : Locals}

private def run (F : Frame D) (b : Body) (l : Locals) :=
  run_body (context_for F) F.locals b l

private inductive Finishes (F : Frame D) (pc : Local) (arms : Arms) : Flow → Prop where
  | done {v} : HasType D F.result v → Finishes F pc arms (.returning v)
  | next {l r}
    : (run F (dispatch pc arms) l).raw.out.1 = .ret r → Finishes F pc arms r
      → Finishes F pc arms (.normally l)

private theorem exists_path (h : Routes F pc arms b xs) : ∃ x, x ∈ xs := by
  induction h with
  | finish => exact ⟨_,.head _⟩
  | assign _ _ _ ih | jump _ _ ih =>
      obtain ⟨x,hx⟩ := ih
      exact ⟨_,List.mem_map_of_mem hx⟩
  | branch _ _ _ _ ih =>
      obtain ⟨x,hx⟩ := ih
      exact ⟨_,List.mem_map_of_mem (List.mem_append_left _ hx)⟩

private theorem trailing_skip (F : Frame D) (r : Flow)
    : (and_then (run_body (context_for F) F.locals .skip) r).raw.out.1 = .ret r := by
  cases r <;> rfl

theorem select_block (F : Frame D) (arms : Arms) (bits : Nat) (l : Locals)
    : run_arms (context_for F) F.locals arms bits l
      = run_body (context_for F) F.locals (blockAt bits arms) l := by
  cases arms with
  | otherwise => rw [run_arms,blockAt]
  | arm keys b rest =>
      rw [run_arms,blockAt,select_block F rest]
      cases is_some (Language.find (eqb bits) keys) <;> rfl

private theorem followed {n : Nat} (target : TargetBlock F pc arms n b)
    (ready : Ready F init l) (ok : ∀ x ∈ dispatchTraces pc xs, Initialized F init x)
    : ∃ new,
        (run_statement (context_for F) F.locals (toBlock pc n) l).raw.out.1
          = .ret (.normally new)
        ∧ Ready F (set init pc) new
        ∧ (∀ x ∈ xs, Initialized F (set init pc) x)
        ∧ ∀ r,
            (run F b new).raw.out.1 = .ret r
            → (run F (dispatch pc arms) new).raw.out.1 = .ret r := by
  obtain ⟨v,k,number,typed,bits,select⟩ := target.number
  let new := Denotation.update l pc v
  have ready' : Ready F (set init pc) new := write_ready target.slot typed ready
  have value : new pc = some v := by simp [new,Denotation.update,eqb]
  have readPC : Input F (.scalar (.int .u32)) (.operand (.copy pc)) (some (pc,⟨[],.copy⟩)) :=
    .read target.slot (.inl rfl)
  refine ⟨new,?_,ready',?_,?_⟩
  · simp only [toBlock,run_statement,evaluate,Denotation.read,number]
    rw [Proofs.bind_return (a := v) rfl]
    simp only [finish_with,write_ok target.slot typed,Language.bind]
    rfl
  · intro y hy
    exact (eval_operand readPC ready' (on_write.mp (ok _ (List.mem_map_of_mem hy)))).1
  · intro r out
    unfold run dispatch
    rw [run_body]
    simp only [late_method,is_some,reserving,run_statement,Denotation.read,value,
      Language.bind,bits]
    rw [Proofs.bind_return (a := k) rfl, select_block, select]
    unfold run at out
    rw [Proofs.bind_return out]
    exact trailing_skip F r

private theorem execute (h : Routes F pc arms b xs)
    (ready : Ready F init l) (ok : ∀ x ∈ xs, Initialized F init x)
    : ∃ r, (run F b l).raw.out.1 = .ret r ∧ Finishes F pc arms r := by
  induction h generalizing init l with
  | finish tail =>
      obtain ⟨v,has,ret⟩ := run_transfers tail ready (ok _ (.head _))
      exact ⟨_,ret,.done has⟩
  | @assign i c rv event b xs dest source body ih =>
      have runOne (x) (hx : x ∈ xs) := run_assign (xs := x) dest source ready
        (ok _ (List.mem_map_of_mem hx))
      obtain ⟨x,hx⟩ := exists_path body
      obtain ⟨_,v,typed,step⟩ := runOne x hx
      obtain ⟨r,ret,done⟩ :=
        ih (write_ready dest typed ready) (fun y hy => (runOne y hy).1)
      refine ⟨r,?_,done⟩
      have early : late_method (.assign i rv) = none := by cases source <;> rfl
      unfold run
      rw [run_body,early]
      simp only [is_some,reserving,Proofs.bind_return step,and_then]
      exact ret
  | @branch src event yes no left right test y n ihy ihn =>
      have runTest (x) (hx : x ∈ right ++ left) := eval_operand (xs := x) test ready
        (ok _ (List.mem_map_of_mem hx))
      obtain ⟨x,hx⟩ := exists_path n
      obtain ⟨_,v,typed,read⟩ := runTest x (List.mem_append_left _ hx)
      obtain ⟨bit,rfl⟩ : ∃ bit, v = .bool bit := by
        obtain ⟨_,_,enc⟩ := typed
        cases v <;> first | exact ⟨_,rfl⟩ | contradiction
      have selected : ∃ r, (run F (if bit then yes else no) l).raw.out.1 = .ret r ∧
          Finishes F pc arms r := by
        cases bit
        · exact ihn ready (fun _ h => (runTest _ (List.mem_append_left _ h)).1)
        · exact ihy ready (fun _ h => (runTest _ (List.mem_append_right _ h)).1)
      obtain ⟨r,out,done⟩ := selected
      refine ⟨r,?_,done⟩
      unfold run at *
      rw [run_body]
      simp only [late_method,is_some,reserving,run_statement,read,Language.bind,as_bool]
      rw [Proofs.bind_return (a := bit) rfl]
      cases bit <;> simp only [Bool.cond_true,Bool.cond_false,↓reduceIte,Bool.false_eq_true] at out ⊢ <;>
        rw [Proofs.bind_return out] <;> exact trailing_skip F r
  | jump target _ ih =>
      obtain ⟨new,step,ready',ok',pick⟩ := followed target ready ok
      obtain ⟨r,out,done⟩ := ih ready' ok'
      refine ⟨_,?_,.next (pick r out) done⟩
      unfold run
      rw [run_body]
      change (run_statement _ _ _ _ >>= _).raw.out.1 = _
      rw [Proofs.bind_return step]
      rfl

open Rattle.Trees
variable {R : Resources.{0}} {L : Logic R} {P : Assertion R}
  {Q : Flow → Assertion R} {claim : Claim}

private def iteration (F : Frame D) (pc : Local) (arms : Arms) (l : Locals)
    : Code (Locals ⊕ Flow) :=
  run F (dispatch pc arms) l >>= fun r => Trees.pure (after_iteration r)

private def resumeLoop (F : Frame D) (pc : Local) (arms : Arms) : Flow → Code Flow
  | .normally l => iterate (iteration F pc arms) l
  | other => Trees.pure other

private theorem iterations {r : Flow} (h : Finishes F pc arms r)
    (post : ∀ v, HasType D F.result v → Entails P (Q (.returning v)))
    : Triple L claim P (resumeLoop F pc arms r) Q := by
  induction h with
  | done typed => exact Triple.ret (post _ typed)
  | @next l r step more ih =>
      let body := iteration F pc arms
      have one : body l = Trees.pure (after_iteration r) := Proofs.bind_return step
      have rootStep : root (iterate body l) =
          map_children (generate (grow_iterate body))
            (graft (Sum.elim (fun a => .choose (.fin 0) fun _ => body a) .ret) id
              (.ret (after_iteration r))) := by
        rw [iterate, Proofs.generated,one,grow_iterate]
        rfl
      cases more with
      | done typed =>
          change Triple _ _ _ (iterate body l) _
          rw [← Proofs.rebuild (iterate body l),rootStep]
          exact Triple.ret (post _ typed)
      | next again tail =>
          constructor
          apply Leads.by_way_of _ ih.leads
          apply Leads.by_step
          rintro _ u bank ⟨rfl,pre⟩
          change (tree_rule L claim _ (iterate body l)).holds u bank
          rw [tree_rule,rootStep]
          exact fun _ => ⟨rfl,pre⟩

private theorem graph {rest : List Traces} {selected : Body}
    (target : TargetBlock F pc arms 0 selected) (routes : Routes F pc arms selected rest)
    (ready : Ready F init l)
    (ok : ∀ x ∈ dispatchTraces pc rest, Initialized F init x)
    : Triple L claim P
        (run F (toBlock pc 0 ⨾ .loop (dispatch pc arms) ⨾ .skip) l)
        (fun flow => given (∃ v, HasType D F.result v ∧ flow = .returning v) P) := by
  obtain ⟨new,step,ready',ok',pick⟩ := followed target ready ok
  obtain ⟨r,out,done⟩ := execute routes ready' ok'
  have finite := Finishes.next (pick r out) done
  unfold run
  rw [run_body]
  change Triple _ _ _ (run_statement _ _ _ _ >>= _) _
  rw [Proofs.bind_return step,and_then,run_body]
  simp only [late_method,is_some,reserving]
  let Q := fun flow => given (∃ v, HasType D F.result v ∧ flow = Flow.returning v) P
  have d : Triple L claim P (resumeLoop F pc arms (.normally new)) Q :=
    iterations finite (fun v typed _ _ held => ⟨⟨v,typed,rfl⟩,held⟩)
  apply Proofs.bind_when d
  rintro _ ⟨v,typed,rfl⟩
  exact Triple.ret (fun _ _ held => ⟨⟨v,typed,rfl⟩,held⟩)

variable {S : Setting R} {Z : Scene D S} {laws : HolderLaws Z} {s : Checker.State}
  {around : Around} {goal : Ends → Models → Prop} {f : Language.Function}
  {desc : Describes Use} {perms : Local → Path → Permissions}

/-- Covering both arms initializes every operand on the selected path.
    The finite unfolding discharges the actual dispatch loop, even for
    a total claim. -/
theorem branch_of_initialized (entry : Entry laws s around goal f)
    (code : f.body = (toBlock pc 0 ⨾ .loop (dispatch pc arms) ⨾ .skip))
    (routes : Routes Z.typing.frame pc arms (toBlock pc 0 ⨾ .skip) xs)
    (ok : ∀ x ∈ xs, Initialized Z.typing.frame (parameters f) x)
    : Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function)) := by
  apply safe_iff.mpr
  intro W hw hg ended _ l knows _
  have ready := at_entry entry.toFrameMatches hw knows
  cases routes with
  | jump target more =>
      rw [code]
      apply Proofs.bind_when (graph target more ready ok)
      rintro _ ⟨v,typed,rfl⟩
      exact Triple.ret (fun view r h => ⟨typed,entry.post W hw hg ended v typed view r h⟩)
  | finish tail =>
      cases tail with
      | assign _ _ rest => cases rest
  | assign _ _ rest =>
      cases rest with
      | finish tail => cases tail

theorem branch_safety
    : Entry laws s around goal f
      → f.body = (toBlock pc 0 ⨾ .loop (dispatch pc arms) ⨾ .skip)
      → Routes Z.typing.frame pc arms (toBlock pc 0 ⨾ .skip) xs
      → (∀ x ∈ xs, ∀ i, i < (local_types f).length → desc f.body i (x i))
      → Covered (some f) desc perms
      → Safe laws s around goal
          (.about .to_go_on (.before_body f.body .in_function)) := by
  intro entry code routes seen covered
  have ok := fun x hx => covered_init entry.locals (seen x hx) covered
  exact branch_of_initialized entry code routes ok

end Rust.Transfers
