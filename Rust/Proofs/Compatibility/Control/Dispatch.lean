-- Local: From source dataflow to the Rattle dispatch loop, including back edges.
module

public import Rust.Proofs.BorrowSafety.Dataflow
public import Rust.Proofs.BorrowSafety.Initialization
public import Rust.Proofs.Compatibility.Control.Loops

@[expose] public section
namespace Rust.Transfers
open Rattle Rattle.Assertions Rattle.Language Rattle.Denotation Rattle.Triples
  Rattle.Sep.Statements Rattle.Typing Rattle.Checker Rattle.Ownership
open Rust.Borrow.Places Rust.Proofs Rust.Coverage
open Rust.Borrow.Flow (Source Walk Analyzed analyzed_iff function_initialization)

variable {D : Declarations} {F : Frame D} {pc : Local} {arms : Arms} {n : Nat}
  {init : Local → Bool} {l : Locals} {b : Body} {out : Exit} {live : Nat → Prop}
  {src : Source} {f : Language.Function} {R : Resources.{0}}
  {L : Logic R} {c : Claim} {P : Assertion R}

private def suffix (xs : Traces) (raw : List Borrow.Places.Event) : Traces :=
  fun i => xs i ++ onLocal i raw

private theorem extend (e : Option (Local × Use)) (xs : Traces)
    (raw : List Borrow.Places.Event)
    : suffix (before e xs) raw = before e (suffix xs raw) := by
  cases e with
  | none => rfl
  | some pair =>
      funext i
      simp only [suffix,before]
      split <;> rfl

-- Every finite continuation must have its first reads initialized.
-- Stopping at the current block is allowed even on a non-returning path.
private def Allows (F : Frame D) (src : Source) (f : Language.Function)
    (live : Nat → Prop) (init : Local → Bool) (out : Exit) :=
  ∀ xs dst,
    out xs dst
    → Initialized F init xs
      ∧ ∀ j,
          dst = some j
          → live j
            ∧ ∀ rest, Walk (src.accesses f) j rest → Initialized F init (suffix xs rest)

private theorem exists_exit (seg : Segment F pc b out) : ∃ xs dst, out xs dst := by
  induction seg with
  | finish _ h | jump h => exact ⟨_,_,h⟩
  | assign _ _ _ ih | branch _ _ _ ih _ =>
      obtain ⟨_,_,ok⟩ := ih
      exact ⟨_,_,ok⟩

private def AtBlock (F : Frame D) (src : Source) (f : Language.Function) (pc : Local)
    (arms : Arms) (live : Nat → Prop) (l : Locals) :=
  ∃ n v k b init,
    live n
    ∧ l pc = some v
    ∧ as_bits v = some k
    ∧ blockAt k arms = b
    ∧ TargetBlock F pc arms n b
    ∧ Ready F init l
    ∧ init pc = true
    ∧ ∀ raw, Walk (src.accesses f) n raw → Initialized F init (fun i => onLocal i raw)

private theorem enter (rows : DispatchRows F src f pc arms live) (hn : live n)
    (ready : Ready F init l)
    (ok
      : ∀ raw, Walk (src.accesses f) n raw → Initialized F init (fun i => onLocal i raw))
    : ∃ new,
        (run_statement (context_for F) F.locals (toBlock pc n) l).raw.out.1
          = .ret (.normally new)
        ∧ AtBlock F src f pc arms live new := by
  obtain ⟨block,target,_⟩ := rows.2 n hn
  obtain ⟨v,k,num,typed,bits,select⟩ := target.number
  refine ⟨Denotation.update l pc v,?_,n,v,k,block,set init pc,hn,?_,bits,select,target,
    write_ready target.slot typed ready,?_,?_⟩
  · simp only [toBlock,run_statement,evaluate,Denotation.read,num]
    rw [bind_return (a := v) rfl]
    simp only [finish_with,write_ok target.slot typed,Language.bind]
    rfl
  · simp [Denotation.update,eqb]
  · simp [set]
  · intro raw walk i hi
    by_cases e : i = pc
    · simp [set,e,fromEntry]
    · simpa [set,e] using ok raw walk i hi

private def returned (F : Frame D) (P : Assertion R) (r : Flow) :=
  given (∃ v, HasType D F.result v ∧ r = .returning v) P

private def invariant (F : Frame D) (src : Source) (f : Language.Function)
    (pc : Local) (arms : Arms) (live : Nat → Prop) (P : Assertion R) (l : Locals) :=
  given (AtBlock F src f pc arms live l) P

private theorem segment_step (rows : DispatchRows F src f pc arms live)
    (empty : Entails P (free L c.thread P)) (seg : Segment F pc b out)
    (ready : Ready F init l) (ok : Allows F src f live init out)
    : Triple L c P (run_body (context_for F) F.locals b l)
        (fun r =>
          Sum.elim (fun y => free L c.thread (invariant F src f pc arms live P y))
            (returned F P) (after_iteration r)) := by
  induction seg generalizing init l with
  | finish body leaf =>
      obtain ⟨v,typed,ret⟩ := run_transfers body ready (ok _ _ leaf).1
      exact Triple.of_ret ret (fun _ _ h => ⟨⟨v,typed,rfl⟩,h⟩)
  | @jump n out arc =>
      obtain ⟨hn,continuations⟩ := (ok _ _ arc).2 n rfl
      obtain ⟨y,step,atY⟩ := enter rows hn ready continuations
      apply trailing_skip rfl
      apply Triple.of_ret step
      apply empty.then'
      apply under_free
      exact fun _ _ h => ⟨atY,h⟩
  | @assign i ty rv event b out dest source tail ih =>
      obtain ⟨xs,dst,path⟩ := exists_exit tail
      obtain ⟨_,v,typed,step⟩ := run_assign dest source ready (ok _ _ path).1
      have early : late_method (.assign i rv) = none := by cases source <;> rfl
      rw [run_body,early]
      simp only [is_some,reserving,bind_return step,and_then]
      apply ih (write_ready dest typed ready)
      intro ys d h
      obtain ⟨valid,next⟩ := ok _ _ h
      refine ⟨(run_assign dest source ready valid).1,?_⟩
      intro j eq
      obtain ⟨liveJ,future⟩ := next j eq
      refine ⟨liveJ,?_⟩
      intro raw walk
      have more := future raw walk
      rw [extend,extend] at more
      exact (run_assign dest source ready more).1
  | @branch arg event yes no out test y _ ihy ihn =>
      obtain ⟨xs,dst,path⟩ := exists_exit y
      obtain ⟨_,v,typed,read⟩ := eval_operand test ready (ok _ _ path).1
      obtain ⟨bit,rfl⟩ : ∃ bit, v = .bool bit := by
        obtain ⟨_,_,enc⟩ := typed
        cases v <;> first | exact ⟨_,rfl⟩ | contradiction
      have rest : Allows F src f live init (fun xs => out (before event xs)) := by
        intro ys d h
        obtain ⟨valid,next⟩ := ok _ _ h
        refine ⟨(eval_operand test ready valid).1,?_⟩
        intro j eq
        obtain ⟨liveJ,future⟩ := next j eq
        refine ⟨liveJ,?_⟩
        intro raw walk
        have more := future raw walk
        rw [extend] at more
        exact (eval_operand test ready more).1
      apply trailing_skip rfl
      simp only [run_statement,read,Language.bind,as_bool]
      rw [bind_return (a := bit) rfl]
      cases bit
      · exact ihn ready rest
      · exact ihy ready rest

private theorem target_unique {b' : Body} (a : TargetBlock F pc arms n b)
    (a' : TargetBlock F pc arms n b')
    : b = b' := by
  obtain ⟨_,_,val,_,bits,rfl⟩ := a.number
  obtain ⟨_,_,val',_,bits',rfl⟩ := a'.number
  cases Option.some.inj (val.symm.trans val')
  cases Option.some.inj (bits.symm.trans bits')
  rfl

private theorem cycle (rows : DispatchRows F src f pc arms live)
    (partialClaim : ¬ IsTotal c.fold) (empty : Entails P (free L c.thread P))
    (ready : Ready F init l)
    (ok
      : ∀ raw, Walk (src.accesses f) 0 raw → Initialized F init (fun i => onLocal i raw))
    : Triple L c P
        (run_body (context_for F) F.locals
          (toBlock pc 0 ⨾ .loop (dispatch pc arms) ⨾ .skip) l)
        (returned F P) := by
  obtain ⟨new,step,entered⟩ := enter rows rows.1 ready ok
  rw [run_body]
  change Triple _ _ _ (run_statement _ _ _ _ >>= _) _
  rw [bind_return step,and_then]
  apply trailing_skip (F := F) rfl
  let J := invariant F src f pc arms live P
  apply consequence (P := J new) _ (loop_partial (J := J) partialClaim _) (fun _ => entails_refl _)
  · exact fun _ _ h => ⟨entered,h⟩
  intro x
  apply Rust.Proofs.with_fact
  rintro ⟨n,v,k,b,init',hn,slot,bits,pick,target,ready',pcSet,future⟩
  obtain ⟨_,target',seg⟩ := rows.2 n hn
  cases target_unique target target'
  apply dispatch_step slot bits
  rw [pick]
  apply segment_step rows empty seg ready'
  rintro xs exit ⟨raw,next,row,same,edge⟩
  constructor
  · intro i hi
    by_cases h : i = pc
    · simp [h,pcSet,fromEntry]
    · rw [same i hi h]
      exact future raw (.stop row) i hi
  · rintro j rfl
    refine ⟨edge.2,?_⟩
    intro rest walk i hi
    by_cases h : i = pc
    · simp [h,pcSet,fromEntry]
    · have good := future (raw ++ rest) (.edge row edge.1 walk) i hi
      simp only [suffix,same i hi h,onLocal,List.filter_append,List.map_append] at good ⊢
      exact good

/-- Partial correctness allows back edges if the thread has an empty
    ledger. Each live block is described once, including the loop header. -/
theorem _root_.Rust.Compatibility.analysis_dispatch
    {S : Setting R} {Z : Scene D S} {laws : HolderLaws Z} {s around goal}
    : Entry laws s around goal f
      → f.body = (toBlock pc 0 ⨾ .loop (dispatch pc arms) ⨾ .skip)
      → DispatchRows Z.typing.frame src f pc arms live
      → (¬ Rattle.Triples.IsTotal Z.typing.fold)
      → Z.typing.carried = S.logic.obligations Z.typing.thread.id []
      → Analyzed src f
      → Safe laws s around goal
          (.about .to_go_on (.before_body f.body .in_function)) := by
  intro entry code rows partialClaim ledger checked
  apply safe_body entry
  intro W hw hg ended l ready P
  rw [code]
  apply cycle rows partialClaim
    (carried_free (Γ := Checker.context_of Z s around W []) (ended := ended) ledger) ready
  intro raw walk
  rw [Initialized,entry.locals]
  exact function_initialization src f (fun i => onLocal i raw)
    ⟨raw,walk,fun _ _ => rfl⟩ (analyzed_iff.mp checked)

end Rust.Transfers
