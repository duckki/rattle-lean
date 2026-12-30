-- Local: Regression proofs for the Rust adaptation of Rattle.
import Checks.RustTranslation
import Rust.Proofs
import Rust.Translation.Projection.Paths

open Rust.Translation.Projection (paths)

namespace Tests.Rust.Storage
open Rattle Rattle.Language Rattle.Denotation Rattle.Triples Rattle.Trees
open Rust.Proofs Rust.References.Read Rust.Coverage

private def source : Rust.MIR.Function :=
  let info : Miri.MIR.SourceInfo := ⟨⟨0⟩,0⟩
  let take : Miri.MIR.Statement := ⟨info,.Assign ⟨2,#[]⟩ (.Ref .Erased .Shared ⟨1,#[]⟩)⟩
  let get : Miri.MIR.Statement := ⟨info,.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨2,#[.Deref]⟩) .Yes)⟩
  ⟨
    "local",
    0,
    #[.bool,.ref .Not 0],
    ⟨.Runtime .Optimized,1,none,#[0,0,1],#[⟨#[take,get],⟨info,.Return⟩,false⟩]⟩,
    #[]
  ⟩

private def slot := Place.deref (.copy 3) .bool
private def get := Statement.assign 4 (.load (.deref (.copy 2) .bool))
private def take := Statement.assign 2 (.address_of slot)
private def put := Statement.store slot (.copy 0)
private def tail : Body := .assign 1 (.operand (.copy 4)) ⨾ .return (.copy 1) ⨾ .skip
private def inner : Body := put ⨾ take ⨾ get ⨾ tail

def fn : Language.Function :=
  ⟨
    ⟨0,boolRefTerms⟩,[.bool],
    .bool,[.bool,.non_null,.non_null,.bool] ++ scratchTypes,
    .with_storage 3 .bool inner ⨾ .skip
  ⟩

private def F
    : Sep.Statements.Frame ⟨x86_64,⟨1⟩,fun _ => none,fun _ => none,0,fun _ => none⟩ where
  valid := ⟨⟨3,rfl⟩,⟨4,rfl⟩,⟨3,rfl⟩,⟨12,rfl⟩,by decide,by decide⟩
  known := ⟨fun _ => none,fun _ => none,fun _ _ => id,fun _ _ => id,0,Nat.zero_le _⟩
  environment := []
  locals := local_types fn
  result := .scalar .bool

private def ctx := Sep.Statements.context_for F

private def data (b : Bool) :=
  number_bytes x86_64.endianness 1 (cond b 1 0) .no_provenance

private def answer (b : Bool) := overwrite (range 0 1) (data b) (fun _ => Byte.uninit)
private def input (b : Bool) : Locals := fun i => if i = 0 then some (.bool b) else none
private def enter (p : Pointer) (b : Bool) := Denotation.update (input b) 3 (.ptr p)
private def bindRef (p : Pointer) (b : Bool) := Denotation.update (enter p b) 2 (.ptr p)

-- Observe the actual request and resume its continuation with the machine's answer.
private def Next {A : Type} (t : Code A) (req : Request) (ans : RequestAnswer req)
    (u : Code A) :=
  ∃ k : RequestAnswer req → Code A, root t = .op (.inl (.on_world req)) k ∧ k ans = u

private theorem Next.bind {A B : Type} {t u : Code A} {req : Request}
    {ans : RequestAnswer req} (h : Next t req ans u) (k : A → Code B)
    : Next (t >>= k) req ans (u >>= k) := by
  obtain ⟨_,op,rfl⟩ := h
  exact ⟨_,bind_operation op k,rfl⟩

private theorem response {A B : Type} {t : Code A} {req : Request}
    {ans : RequestAnswer req} {a : A} (h : Responds t req ans a) (k : A → Code B)
    : Next (t >>= k) req ans (k a) := by
  obtain ⟨_,op,ret⟩ := h
  exact ⟨_,bind_operation op k,bind_return ret⟩

private def begin : Request := .plain (.allocate_stack 1 1)
private def save (p : Pointer) (b : Bool) : Request := .plain (.store p 1 1 (data b))
private def fetch (p : Pointer) : Request := .plain (.load p 1 1)
private def release (p : Pointer) : Request := .plain (.free_stack p 1)

private def finish (p : Pointer) (flow : Flow) : Code Flow :=
  run_action (end_storage ctx .bool (.ptr p)) >>= fun _ => Trees.pure flow

private def done := and_then (run_body ctx F.locals .skip)

private theorem ptrOK {p : Pointer} (pos : 0 < p.address)
    (fits : p.address < address_space x86_64)
    : Sep.Statements.HasType ctx.declarations (.scalar .non_null) (.ptr p) := by
  refine ⟨rfl,number_bytes x86_64.endianness 8 p.address p.provenance,?_⟩
  change only_if (leb 1 p.address && ltb p.address (address_space x86_64)) _ = _
  simp [only_if,leb,ltb,fits]
  exact ⟨pos,rfl⟩

private theorem take_step (b : Bool) (p : Pointer)
    (valid : Sep.Statements.HasType ctx.declarations (.scalar .non_null) (.ptr p))
    : (run_statement ctx F.locals take (enter p b)).raw.out.1
      = .ret (.normally (bindRef p b)) := by
  have write : Denotation.write ctx F.locals (enter p b) 2 (.ptr p) = some (bindRef p b) :=
    Rust.Transfers.write_ok (F := F) (i := 2) rfl valid
  change (Trees.pure (.ptr p) >>= finish_with ctx F.locals (enter p b) 2).raw.out.1 = _
  rw [bind_return (a := Value.ptr p) rfl,finish_with,write]
  rfl

private theorem body (b : Bool) (p : Pointer)
    (valid : Sep.Statements.HasType ctx.declarations (.scalar .non_null) (.ptr p))
    : ∃ t u v,
        Next (run_body ctx F.locals fn.body (input b)) begin p t
        ∧ Next t (save p b) () u
        ∧ Next u (fetch p) (answer b) v
        ∧ Responds v (release p) () (.returning (.bool b)) := by
  let first := run_body ctx F.locals inner (enter p b)
  let second := run_body ctx F.locals (take ⨾ get ⨾ tail) (enter p b)
  let third := run_body ctx F.locals tail (Denotation.update (bindRef p b) 4 (.bool b))
  let wrap := fun t : Code Flow => (t >>= finish p) >>= done
  refine ⟨wrap first,wrap second,wrap third,?_,?_,?_,?_⟩
  · have alloc : Responds (run_action (begin_storage ctx .bool)) begin p (.ptr p) :=
      ⟨_,rfl,rfl⟩
    have write : Denotation.write ctx F.locals (input b) 3 (.ptr p) = some (enter p b) :=
      Rust.Transfers.write_ok (F := F) (i := 3) rfl valid
    let k := fun x => or_fault (Denotation.write ctx F.locals (input b) 3 x) >>= fun l =>
      run_body ctx F.locals inner l >>= fun flow =>
        run_action (end_storage ctx .bool x) >>= fun _ => Trees.pure flow
    have step := (response alloc k).bind done
    have eq : k (.ptr p) = first >>= finish p := by
      dsimp only [k]
      rw [write,bind_return (a := enter p b) rfl]
      rfl
    rw [eq] at step
    exact step
  · have store : Responds (run_statement ctx F.locals put (enter p b))
        (save p b) () (.normally (enter p b)) := by
      cases b <;> exact ⟨_,rfl,rfl⟩
    exact ((response store (and_then (run_body ctx F.locals (take ⨾ get ⨾ tail)))).bind
      (finish p)).bind done
  · have init := take_step b p valid
    have load : Responds (run_statement ctx F.locals get (bindRef p b)) (fetch p) (answer b)
        (.normally (Denotation.update (bindRef p b) 4 (.bool b))) := by
      cases b <;> exact ⟨_,rfl,rfl⟩
    have eq : second = run_body ctx F.locals (get ⨾ tail) (bindRef p b) := by
      unfold second
      rw [run_body]
      change (run_statement _ _ _ _ >>= _) = _
      rw [bind_return init]
      rfl
    rw [eq]
    exact ((response load (and_then (run_body ctx F.locals tail))).bind (finish p)).bind done
  · have ret : third.raw.out.1 = .ret (.returning (.bool b)) := by cases b <;> rfl
    have free : Responds (finish p (.returning (.bool b))) (release p) ()
        (.returning (.bool b)) := ⟨_,rfl,rfl⟩
    unfold wrap
    rw [bind_return ret]
    exact free.bind rfl

open Rattle.Assertions Rattle.Sep.Statements Rattle.Triples.State Rust.References

-- The separation proof for the actual body between allocation and
-- release. It keeps the allocation token and any additional resources.
theorem inner_triple {C : Type} {L : Logic (space C)} {m : RunClaims} {claim : Claim}
    {carry : Pred C} (machine : L.machine_state = machine_state C m)
    (b : Bool) (p : Pointer)
    (valid : HasType ctx.declarations (.scalar .non_null) (.ptr p))
    : let keep := allocation C .stack p 1 ∗ carry
      let slot := StorageFor C ctx.declarations (.scalar .bool) p
      Triple L claim (slot ∗ keep) (run_body ctx F.locals inner (enter p b))
        (fun r =>
          given (∃ v, HasType ctx.declarations (.scalar .bool) v ∧ r = .returning v)
            (Writable C ctx.declarations (.scalar .bool) (.ptr p) ∗ keep)) := by
  intro keep memory
  have dest : Located F (enter p b) slot p (.scalar .bool) := ⟨fun _ => rfl, fun _ => rfl⟩
  have src : Located F (bindRef p b) (.deref (.copy 2) .bool) p (.scalar .bool) :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  have write := Rust.References.Write.initialize_slot (pre := memory) (carry := keep) (claim := claim)
    (src := .copy 0) (x := .bool b) machine dest rfl Rust.References.Write.bool_storable rfl
    ⟨rfl,_,rfl⟩ (entails_refl _)
  have read := Rust.References.Read.load_statement (j := 4) (exclusive := true) (carry := keep)
    (claim := claim) machine src rfl rfl
  unfold inner
  rw [run_body]
  apply bind_when write
  rintro _ rfl
  rw [and_then,run_body]
  change Triple _ _ _ (run_statement _ _ _ _ >>= _) _
  rw [bind_return (take_step b p valid),and_then,run_body]
  apply bind_when read
  rintro _ ⟨v,typed,rfl⟩
  apply Triple.of_ret (a := Flow.returning v)
  · obtain ⟨_,_,enc⟩ := typed
    cases v <;> first | rfl | contradiction
  exact fun _ _ h => ⟨⟨v,typed,rfl⟩,h⟩

-- No fixed address or initial heap is assumed. The same pointer and bytes
-- occur in the request continuations and the four machine transitions.
private def Runs :=
  ∀ (b : Bool) (me : Nat) (w : Machine.World) (addr : Nat),
    Rust.Storage.Seen me w
    → let code := run_body ctx F.locals fn.body (input b)
      let alloc := Machine.perform x86_64 me begin addr w
      ((∃ k, root code = .op (.inl (.on_world begin)) k) ∧ alloc = .impossible)
      ∨ ∃ p t u v allocated written loaded freed block,
          Next code begin p t
          ∧ alloc = .done (p,allocated)
          ∧ p = Memory.pointer_into w.memory.length addr
          ∧ Next t (save p b) () u
          ∧ Machine.perform x86_64 me (save p b) () allocated = .done ((),written)
          ∧ Next u (fetch p) (answer b) v
          ∧ Machine.perform x86_64 me (fetch p) () written = .done (answer b,loaded)
          ∧ Responds v (release p) () (.returning (.bool b))
          ∧ Machine.perform x86_64 me (release p) () loaded = .done ((),freed)
          ∧ freed.memory = w.memory ++ [block]
          ∧ block.live = false
          ∧ Machine.perform x86_64 me (fetch p) () freed = .undefined

private theorem runs : Runs := by
  intro b me w addr seen code alloc
  rcases Rust.Storage.stack_round_trip x86_64 me w addr 1 1 (data b) seen with
    bad | ⟨p,a,s,l,f,block,first,id,pos,fits,_,second,third,fourth,_,mem,dead,stale⟩
  · obtain ⟨_,_,_,⟨k,head,_⟩,_⟩ := body b (Memory.pointer_into 0 8)
      ⟨rfl,_,rfl⟩
    exact .inl ⟨⟨k,head⟩,bad⟩
  subst p
  obtain ⟨t,u,v,h₁,h₂,h₃,h₄⟩ := body b (Memory.pointer_into w.memory.length addr)
    (ptrOK pos (Nat.lt_of_succ_lt fits))
  exact .inr
    ⟨
      _,
      t,
      u,
      v,
      a,
      s,
      l,
      f,
      block,
      h₁,
      first,
      rfl,
      h₂,
      second,
      h₃,
      third,
      h₄,
      fourth,
      mem,
      dead,
      stale (by decide)
    ⟩

-- At least one placement really executes. No proof by ruling out every allocation.
example
    : ∃ p w,
        Machine.perform x86_64 0 begin (8 : Nat) ⟨[],Machine.empty_history,[],[]⟩
        = .done (p,w) :=
  ⟨_,_,rfl⟩

open Rust.Borrow Rust.Borrow.Places Rattle.Typing

-- The source owns x and r. The stack address and load temporary arise in lowering.
private def uses (src : Rust.MIR.Function) (i : Local) : Option (List (List Use)) :=
  match i with
  | 3 => some [[⟨[],.write⟩,⟨[.behind],.write⟩,⟨[.behind],.share 1⟩]]
  | 4 => some [[⟨[],.write⟩,⟨[],.copy⟩]]
  | _ + 5 => some [[]]
  | _ => paths src none i

private def perms (i : Local) (path : Path) : Permissions :=
  ⟨True,i = 3 ∧ Side.behind ∈ path⟩

private def evidence (src : Rust.MIR.Function) : Describes Use :=
  fun b i xs =>
    (Tests.Rust.Translation.result src).map (·.body) = some b ∧ uses src i = some [xs]

private theorem covered
    : Tests.Rust.Translation.result source = some fn
      ∧ Covered (some fn) (evidence source) perms := by
  have code : Tests.Rust.Translation.result source = some fn := by decide +kernel
  refine ⟨code,fn,rfl,?_⟩
  intro i hi
  by_cases active : i < 5
  case neg =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt active)
    rw [Nat.add_comm]
    refine ⟨⟨[],by simp [code],rfl⟩,?_⟩
    rintro xs ⟨_,e⟩
    change some [[]] = some [xs] at e
    cases e
    trivial
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  let trace : Local → List Use
    | 0 => [⟨[],.share 1⟩]
    | 1 => [⟨[],.write⟩,⟨[],.move⟩]
    | 2 => [⟨[],.write⟩,⟨[.behind],.copy⟩]
    | 3 => [⟨[],.write⟩,⟨[.behind],.write⟩,⟨[.behind],.share 1⟩]
    | _ => [⟨[],.write⟩,⟨[],.copy⟩]
  have check : uses source i = some [trace i] := by
    rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨⟨trace i,by simp [evidence,code,check]⟩,?_⟩
  rintro xs ⟨_,eq⟩
  rw [check] at eq
  cases eq
  rcases this with rfl | rfl | rfl | rfl | rfl
  <;> simp [trace,fn,AcceptsFrom,fromEntry,afterInitialization,Option.elim,Places.Accepts,
        Places.Typed, Authorized,perms,Allowed,Accessible,Rust.Borrow.Places.advance,
        available,CanRead,CanWrite]

open Rattle.Checker Rattle.Ownership Rust.Transfers

-- The emitted store reads the input parameter. The original trace for
-- that parameter records the borrow. Every other trace agrees exactly.
private def emitted : Traces :=
  before (some (3,⟨[],.write⟩))
    (before (some (0,⟨[],.copy⟩))
      (before (some (3,⟨[.behind],.write⟩))
        (before (some (3,⟨[.behind],.share 1⟩))
          (before (some (2,⟨[],.write⟩))
            (before (some (2,⟨[.behind],.copy⟩))
              (before (some (4,⟨[],.write⟩))
                (before (some (4,⟨[],.copy⟩))
                  (before (some (1,⟨[],.write⟩))
                    (before (some (1,⟨[],.move⟩)) (fun _ => []))))))))))

private theorem scope {D : Declarations} {fr : Frame D}
    (locals : fr.locals = local_types fn)
    (result : concrete (context_for fr) fn.result = some fr.result)
    : Rust.Storage.Scoped fr fn.body emitted := by
  have ptr (i) (hi : i = 2 ∨ i = 3) : local_type fr i = some (.scalar .non_null) := by
    unfold local_type
    rw [locals]
    rcases hi with rfl | rfl <;> rfl
  have flag (i) (hi : i = 0 ∨ i = 1 ∨ i = 4) : local_type fr i = some (.scalar .bool) := by
    unfold local_type
    rw [locals]
    rcases hi with rfl | rfl | rfl <;> rfl
  refine .spill (i := 3) (ty := .bool) (c := .scalar .bool)
    (ptr 3 (by decide)) rfl rfl Rust.References.Write.bool_storable
    (.read (flag 0 (by decide)) (.inl rfl)) ?_
  refine .project (i := 3) (j := 2) (k := 1) (.head _) (.inl rfl)
    (.base (ty := .bool) rfl) rfl (ptr 2 (by decide)) ?_
  refine .read (i := 2) (j := 4) (.head _) (.base (ty := .bool) rfl) ⟨rfl,rfl,rfl⟩
    rfl (flag 4 (by decide)) ?_
  have ret : local_type fr 1 = some fr.result := (flag 1 (by decide)).trans result
  exact .finish
    (.assign (flag 1 (by decide)) (.read (flag 4 (by decide)) (.inl rfl))
      (.ret (.read ret (.inr rfl))))
    (fun _ _ _ => trivial)

def Verified (src : Rust.MIR.Function) :=
  Tests.Rust.Translation.result src = some fn
  ∧ Covered (some fn) (evidence src) perms
  ∧ Runs
  ∧ ∀ {C : Type} {D : Declarations} {interpret : C → Pred C} {m : RunClaims}
      {contracts : Contracts C} {Z : Scene D (Stored.setting interpret D m contracts)}
      {laws : HolderLaws Z} {s : Checker.State} {around : Around}
      {goal : Ends → Models → Prop},
      Entry laws s around goal fn
      → Safe laws s around goal (.about .to_go_on (.before_body fn.body .in_function))

open Rust.Borrow.Flow

private def projected := Rust.Translation.borrowSource #[source] 0 perms (fun _ => False)
private def child : Loan := ⟨0,2,1,[],false⟩

private def steps : List Step :=
  [.borrow child,.read 2 [.behind] false,.write 1 [],.read 1 [] true]

private theorem row : projected.accesses fn 0 = some (steps.flatMap Step.source,[]) := by
  decide +kernel

theorem borrow : Rust.BorrowSafe projected fn := by
  refine ⟨single steps,single_checks ?_ ?_ ?_⟩
  · refine ⟨(· = 0),rfl,?_⟩
    rintro _ rfl
    refine ⟨steps,[],rfl,row,by simp,?_,by simp [steps],rfl,?_⟩
    · intro i u h
      simp [steps,Step.events,child,Loan.issue,Loan.bindChild] at h
      rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
    · intro _ h; contradiction
  · refine ⟨⟨rfl,by decide,rfl,trivial,trivial⟩,⟨rfl,?_,trivial⟩,⟨rfl,trivial⟩,
      ⟨rfl,trivial⟩,trivial⟩
    refine ⟨⟨none,[1],true⟩,false,rfl,⟨rfl,?_⟩,rfl,id⟩
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact ⟨child,rfl⟩
  · intro i hi
    obtain ⟨code,_,eq,cov⟩ := covered
    cases eq
    match i with
    | 0 | 1 | 2 =>
        apply (cov _ hi).2
        exact ⟨by simp [code],rfl⟩
    | _ + 3 => trivial

private theorem path : Rust.Storage.StackPath projected fn emitted := by
  refine ⟨_,.stop row,?_⟩
  intro i lower _
  change 1 ≤ i at lower
  match i with
  | 1 | 2 | _ + 5 => exact .inl rfl
  | 3 | 4 => exact .inr ⟨rfl,_,rfl⟩

theorem verified : Verified source := by
  obtain ⟨code,cov⟩ := covered
  refine ⟨code,cov,runs,?_⟩
  intro C D interpret m contracts Z laws s around goal entry
  exact Rust.Compatibility.type_soundness _ _ .values
    (.spill (scope entry.locals entry.result) path) (.values entry) trivial borrow
    (by intro _ _ h; cases h)

end Tests.Rust.Storage

namespace Tests.Rust.Storage.Pair
open Rattle Rattle.Language Rattle.Denotation Rattle.Triples Rattle.Triples.State
open Rattle.Assertions Rattle.Sep.Statements Rattle.Checker Rattle.Typing Rattle.Ownership
open Rust.Transfers Rust.References Rust.Proofs

private def place (i : Local) := Place.deref (.copy i) .bool

private def reads : Body :=
  .assign 3 (.address_of (place 6))
  ⨾ .assign 4 (.address_of (place 7))
  ⨾ .assign 8 (.load (place 3))
  ⨾ .assign 5 (.operand (.copy 8))
  ⨾ .assign 9 (.load (place 4))
  ⨾ .assign 2 (.operand (.copy 9))
  ⨾ .return (.copy 2)
  ⨾ .skip

def two : Language.Function :=
  ⟨
    ⟨0,boolRefTerms⟩,[.bool,.bool],
    .bool,
    [.bool,.non_null,.non_null,.bool,.non_null,.non_null,.bool,.bool] ++ scratchTypes,
    .with_storage 6 .bool
      (.with_storage 7 .bool
          (.store (place 6) (.copy 0) ⨾ .store (place 7) (.copy 1) ⨾ reads)
        ⨾ .skip)
    ⨾ .skip
  ⟩

variable {D : Declarations} {fr : Frame D} {C : Type} {m : RunClaims}
  {L : Logic (space C)} {c : Claim} {P : Pred C} {l : Locals}

private theorem rotate (a b d e : Pred C) : a ∗ b ∗ d ∗ e = d ∗ a ∗ b ∗ e := by ac_rfl
private theorem swap (a b d : Pred C) : a ∗ b ∗ d = b ∗ a ∗ d := by ac_rfl

private theorem both (machine : L.machine_state = machine_state C m)
    (target : L.target = D.target) (locals : fr.locals = local_types two)
    (result : fr.result = .scalar .bool) (ready : Ready fr (parameters two) l)
    : Triple L c P (run_body (context_for fr) fr.locals two.body l)
        (fun r => given (∃ v, HasType D fr.result v ∧ r = .returning v) P) := by
  have ptr (i) (hi : i ∈ [3,4,6,7]) : local_type fr i = some (.scalar .non_null) := by
    rw [local_type,locals]
    simp at hi
    rcases hi with rfl|rfl|rfl|rfl <;> rfl
  have flag (i) (hi : i ∈ [0,1,8,9]) : local_type fr i = some (.scalar .bool) := by
    rw [local_type,locals]
    simp at hi
    rcases hi with rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨a,first,ha⟩ := ready 0 _ (flag 0 (by decide)) rfl
  obtain ⟨b,second,hb⟩ := ready 1 _ (flag 1 (by decide)) rfl
  -- Rattle enters both slots before initializing either parameter.
  unfold two
  apply trailing_skip rfl
  apply Rust.Storage.with_storage (c := .scalar .bool) machine target (ptr 6 (by decide))
    rfl rfl
  intro p hp kp
  have typeP := Rust.Storage.address_type (D := D) (p := p) hp.1
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hp.2)
  apply trailing_skip rfl
  apply Rust.Storage.with_storage (c := .scalar .bool) machine target (ptr 7 (by decide))
    rfl rfl
  intro q hq kq
  have typeQ := Rust.Storage.address_type (D := D) (p := q) hq.1
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hq.2)
  let outer := Denotation.update l 6 (.ptr p)
  let inner := Denotation.update outer 7 (.ptr q)
  let wp := Writable C D (.scalar .bool) (.ptr p)
  let wq := Writable C D (.scalar .bool) (.ptr q)
  let sq := StorageFor C D (.scalar .bool) q
  have hereP : Located fr inner (place 6) p (.scalar .bool) := ⟨fun _ => rfl,fun _ => rfl⟩
  have hereQ : Located fr inner (place 7) q (.scalar .bool) := ⟨fun _ => rfl,fun _ => rfl⟩
  rw [rotate sq kq (StorageFor C D (.scalar .bool) p),run_body]
  apply bind_when
    (Rust.References.Write.initialize_slot (src := .copy 0) machine hereP rfl
      Rust.References.Write.bool_storable first ha (entails_refl _))
  rintro _ rfl
  rw [← rotate sq kq wp,and_then,run_body]
  apply bind_when
    (Rust.References.Write.initialize_slot (src := .copy 1) machine hereQ rfl
      Rust.References.Write.bool_storable second hb (entails_refl _))
  rintro _ rfl
  rw [and_then]
  let x := Denotation.update inner 3 (.ptr p)
  let y := Denotation.update x 4 (.ptr q)
  have atP : Located fr inner (place 6) p (.scalar .bool) := ⟨fun _ => rfl,fun _ => rfl⟩
  have atQ : Located fr x (place 7) q (.scalar .bool) := ⟨fun _ => rfl,fun _ => rfl⟩
  have srcP : Located fr y (place 3) p (.scalar .bool) := ⟨fun _ => rfl,fun _ => rfl⟩
  unfold reads
  rw [run_body]
  change Triple _ _ _ (run_statement _ _ _ _ >>= _) _
  rw [bind_return (borrow_statement atP typeP (ptr 3 (by decide))),and_then,run_body]
  change Triple _ _ _ (run_statement _ _ _ _ >>= _) _
  rw [bind_return (borrow_statement atQ typeQ (ptr 4 (by decide))),and_then,run_body]
  rw [rotate wq kq wp]
  apply bind_when
    (Rust.References.Read.load_statement (exclusive := true) machine srcP rfl
      (flag 8 (by decide)))
  rintro _ ⟨v,hv,rfl⟩
  let z := Denotation.update (Denotation.update y 8 v) 5 v
  have step : (run_statement (context_for fr) fr.locals (.assign 5 (.operand (.copy 8)))
      (Denotation.update y 8 v)).raw.out.1 = .ret (.normally z) := by
    rw [locals]
    obtain ⟨_,_,enc⟩ := hv
    cases v <;> first | rfl | contradiction
  rw [and_then,run_body]
  change Triple _ _ _ (run_statement _ _ _ _ >>= _) _
  rw [bind_return step,and_then,run_body]
  have srcQ : Located fr z (place 4) q (.scalar .bool) := ⟨fun _ => rfl,fun _ => rfl⟩
  rw [swap wp wq]
  apply bind_when
    (Rust.References.Read.load_statement (exclusive := true) machine srcQ rfl
      (flag 9 (by decide)))
  rintro _ ⟨w,hw,rfl⟩
  apply Triple.of_ret (a := .returning w)
  · rw [locals]
    obtain ⟨_,_,enc⟩ := hw
    cases w <;> first | rfl | contradiction
  · rw [swap wp kq]
    have release (r : Pointer) :
        Entails (Writable C D (.scalar .bool) (.ptr r)) (StorageFor C D (.scalar .bool) r) := by
      rintro _ _ ⟨_,_,bytes,⟨eq,align,_⟩,owned⟩
      cases eq
      exact ⟨align,bytes,owned⟩
    apply frame (release q)
    apply frame (entails_refl _)
    apply frame (release p)
    apply frame (entails_refl _)
    exact fun _ _ h => ⟨⟨w,result.symm ▸ hw,rfl⟩,h⟩

theorem two_safe {interpret : C → Pred C} {contracts : Contracts C}
    {Z : Scene D (Stored.setting interpret D m contracts)}
    {laws : HolderLaws Z} {s : Checker.State} {around : Around}
    {goal : Ends → Models → Prop} (entry : Entry laws s around goal two)
    : Safe laws s around goal
        (.about .to_go_on (.before_body two.body .in_function)) := by
  apply safe_body entry
  intro W hw hg ended l ready P
  exact both (m := m) rfl rfl entry.locals (Option.some.inj entry.result.symm) ready

open Rust.Borrow (Permissions Describes Authorized available CanRead CanWrite)
open Rust.Borrow.Places

-- Source parameters, return slot, references and the discarded read.
-- Two stack pointers and two load temporaries precede unused scratch locals.
private def table : Local → List Use
  | 0 => [⟨[],.share 1⟩]
  | 1 => [⟨[],.share 2⟩]
  | 2 => [⟨[],.write⟩,⟨[],.move⟩]
  | 3 | 4 => [⟨[],.write⟩,⟨[.behind],.copy⟩]
  | 5 => [⟨[],.write⟩]
  | 6 => [⟨[],.write⟩,⟨[.behind],.write⟩,⟨[.behind],.share 1⟩]
  | 7 => [⟨[],.write⟩,⟨[.behind],.write⟩,⟨[.behind],.share 2⟩]
  | 8 | 9 => [⟨[],.write⟩,⟨[],.copy⟩]
  | _ => []

def sourceAccess (src : Rust.MIR.Function) :=
  (List.range 6).map (paths src none) = (List.range 6).map (fun i => some [table i])

def evidence (src : Rust.MIR.Function) : Describes Use :=
  fun b i xs =>
    (Tests.Rust.Translation.result src).map (·.body) = some b
    ∧ (if i < 6 then paths src none i else some [table i]) = some [xs]

def permissions (i : Local) (q : Path) : Permissions :=
  ⟨True,(i = 6 ∨ i = 7) ∧ Side.behind ∈ q⟩

theorem covered (src : Rust.MIR.Function)
    (code : Tests.Rust.Translation.result src = some two) (source : sourceAccess src)
    : Rust.Coverage.Covered (some two) (evidence src) permissions := by
  refine ⟨two,rfl,?_⟩
  intro i hi
  have emitted : (if i < 6 then paths src none i else some [table i]) = some [table i] := by
    split
    next h => exact List.map_inj_left.mp source _ (List.mem_range.mpr h)
    rfl
  simp only [BorrowSafe,Rust.Borrow.OnLocal,evidence,code,emitted,Option.map_some,
    Option.some.injEq,true_and,List.cons.injEq,and_true]
  refine ⟨⟨_,rfl⟩,?_⟩
  rintro _ rfl
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp [two,table,AcceptsFrom,fromEntry,afterInitialization,Option.elim,Accepts,
        Rust.Borrow.Places.Typed,permissions,Authorized,Allowed,Accessible,Rust.Borrow.Places.advance,available,
        CanRead,CanWrite]
  | _ + 10 => trivial

end Tests.Rust.Storage.Pair

namespace Tests.Rust.Scoped
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places Rust.Coverage
open _root_.Rust.Translation Miri.MIR
set_option maxHeartbeats 3500000

private def info : SourceInfo := ⟨⟨0⟩,0⟩

-- The stale version reuses the same local number for a new allocation.
-- Merely forming its address is allowed. Inspecting it needs a new write.
def mir (stale : Bool) : Rust.MIR.Function :=
  let slot : Place := ⟨2,#[]⟩
  let start : Statement := ⟨info,.StorageLive 2⟩
  let finish : Statement := ⟨info,.StorageDead 2⟩
  let put : Statement := ⟨info,.Assign slot (.Use (.Copy ⟨1,#[]⟩) .Yes)⟩
  let get : Statement := ⟨info,.Assign ⟨0,#[]⟩ (.Use (.Move slot) .Yes)⟩
  let reuse := if stale then #[finish,start] else #[]
  let before : BasicBlock :=
    ⟨#[start,⟨info,.PlaceMention slot⟩,put],⟨info,.Goto 1 #[]⟩,false⟩
  let after : BasicBlock :=
    ⟨reuse ++ #[⟨info,.FakeRead (.ForLet none) slot⟩,get,finish],⟨info,.Return⟩,false⟩
  ⟨"use_slot",0,#[.bool],⟨.Runtime .Optimized,1,none,#[0,0,0],#[before,after]⟩,#[]⟩

-- Only the parameter has Copy permission. The temporary can be inspected,
-- moved and released even with neither Copy nor mutation permission.
def facts (_ : Nat) : BorrowEvidence where
  permissions i _ := ⟨i = 0,False⟩
  outlives _ := False

private def src (stale : Bool) := (facts 0).source #[mir stale] 0

private def fn (stale : Bool) :=
  {
    (linkedFunction #[mir stale] 0).get (by cases stale <;> decide +kernel) with
      parameters := [.bool]
  }

private def first : List Event := [(0,⟨[],.copy⟩),(2,⟨[],.write⟩)]

private def last : List Event :=
  [(2,⟨[],.inspect⟩),(2,⟨[],.move⟩),(1,⟨[],.write⟩),(2,⟨[],.deinit⟩),(1,⟨[],.move⟩)]

private theorem start (stale : Bool)
    : (src stale).accesses (fn stale) 0 = some (first,[1]) := by
  cases stale <;> decide +kernel

private theorem done : (src false).accesses (fn false) 1 = some (last,[]) := by
  decide +kernel

private theorem values : ValueBody (src false) (fn false) := by
  refine ⟨rfl,fun b => b = 0 ∨ b = 1,.inl rfl,?_⟩
  rintro _ (rfl|rfl)
  · refine ⟨_,_,start false,by decide +kernel,by simp,?_⟩
    intro e h
    simp [first] at h
    rcases h with rfl|rfl <;> refine ⟨by decide +kernel,rfl,rfl,?_⟩ <;> simp
  · refine ⟨_,_,done,by decide +kernel,by simp,?_⟩
    intro e h
    simp [last] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> refine ⟨by decide +kernel,rfl,rfl,?_⟩ <;> simp

theorem covered : LinkedCrateCoverage #[mir false] facts := by
  refine ⟨by decide +kernel,?_⟩
  intro i hi
  obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  refine ⟨fn false,by decide +kernel,(value_characterization _ _ values).mpr ?_⟩
  intro xs walk j _
  have shape : xs = first ∨ xs = first ++ last := by
    cases walk with
    | stop row => rw [start] at row; cases row; exact .inl rfl
    | edge row step rest =>
        rw [start] at row
        cases row
        obtain rfl := List.mem_singleton.mp step
        cases rest with
        | stop row => rw [done] at row; cases row; exact .inr rfl
        | edge row step => rw [done] at row; cases row; contradiction
  apply (trace_characterization _ _ _).mp
  rcases shape with rfl|rfl
  · match j with
    | 0 => exact ⟨⟨rfl,by intro h; contradiction⟩,initial_allowed _,trivial⟩
    | 1 | 2 | _ + 3 => trivial
  · match j with
    | 0 => exact ⟨⟨rfl,by intro h; contradiction⟩,initial_allowed _,trivial⟩
    | 1 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | 2 =>
        exact ⟨
          ⟨trivial,by intro h; contradiction⟩,
          initial_allowed _,
          ⟨trivial,fun _ => List.not_mem_nil⟩,
          initial_allowed _,
          ⟨trivial,by intro h; contradiction⟩,
          ⟨
            by simp [Accessible],
            by intro t _; simp [CanWrite,advance]; split <;> simp [available]
          ⟩,
          trivial
        ⟩
    | _ + 3 => trivial

theorem stale_rejected : ¬ LinkedCrateCoverage #[mir true] facts := by
  intro coverage
  obtain ⟨f,linked,safe⟩ := coverage.2 0 (by decide)
  have same : f = fn true := Option.some.inj (linked.symm.trans (by decide +kernel))
  subst f
  let xs := first ++ (2,⟨[],.deinit⟩) :: last
  have walk : Walk ((src true).accesses (fn true)) 0 xs :=
    .edge (start true) (.head _) (.stop (next := []) (by decide +kernel))
  have path : SourcePath (src true) (fn true) (fun i => onLocal i xs) :=
    ⟨xs,walk,fun _ _ => rfl⟩
  have bad := after_storage _ _ _ path safe 2 (by decide +kernel)
    [⟨[],.write⟩] [⟨[],.inspect⟩,⟨[],.move⟩,⟨[],.deinit⟩] ⟨[],.inspect⟩ [⟨[],.move⟩] rfl rfl
  contradiction

example (p : Path → Permissions) (k : Rattle.Typing.Key)
    : ¬ Places.Accepts p (fun _ => available) [⟨[.left],.share k⟩,⟨[],.deinit⟩] := by
  intro h
  have bad := (h.2.2.2.1.2 [.left] (by decide)).2
  simp [advance] at bad

end Tests.Rust.Scoped

namespace Tests.Rust.ThreadLocal
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places Rust.Coverage
open _root_.Rust.Translation Miri.MIR
set_option maxHeartbeats 3000000

private def info : SourceInfo := ⟨⟨0⟩,0⟩

def flag : Rust.MIR.Function :=
  let take : Statement := ⟨info,.Assign ⟨1,#[]⟩ (.ThreadLocalRef 0)⟩
  let load : Statement := ⟨info,.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨1,#[.Deref]⟩) .Yes)⟩
  ⟨
    "read_flag",
    0,
    #[.bool,.ref .Not 0,.threadLocal 0 false 0 (.scalar 0)],
    ⟨.Runtime .Optimized,0,none,#[0,1],#[⟨#[take,load],⟨info,.Return⟩,false⟩]⟩,
    #[]
  ⟩

def facts (_ : Nat) : BorrowEvidence where
  permissions i p := ⟨i = 1 ∧ p = [.behind],False⟩
  outlives _ := False

private def steps : List Step :=
  [.route (Route.threadLocal 1),.read 1 [.behind] false,.write 0 [],.read 0 [] true]

theorem read_covered : LinkedCrateCoverage #[flag] facts := by
  refine ⟨by decide +kernel,?_⟩
  intro i hi
  obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  let f := {(linkedFunction #[flag] 0).get (by decide +kernel) with parameters := []}
  refine ⟨f,by decide +kernel,single steps,single_checks ?_ ?_ ?_⟩
  · refine ⟨fun i => i = 0,rfl,?_⟩
    rintro _ rfl
    refine ⟨steps,[],rfl,by decide +kernel,by simp,?_,by simp [steps],by decide +kernel,?_⟩
    · intro i u mem
      simp [steps,Step.events,Route.events,Route.threadLocal] at mem
      rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide +kernel
    · intro _ h; contradiction
  · let t : Origin := ⟨some .thread,[],true⟩
    refine ⟨?_,⟨rfl,⟨t,false,rfl,⟨rfl,by simp [t]⟩,rfl,id⟩,trivial⟩,⟨rfl,trivial⟩,⟨rfl,trivial⟩,trivial⟩
    refine ⟨by simp [Route.threadLocal],.inl (by decide),.inl (by decide),?_,
      by simp [Route.threadLocal],?_,by simp [Route.threadLocal]⟩
    · intro item mem
      change item ∈ [((1,[]),false)] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact rfl
    · intro dst mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨by decide,rfl,List.not_mem_nil,.inl List.not_mem_nil,(fun _ => ⟨by decide,by decide,rfl⟩),by decide⟩
  · intro i _
    match i with
    | 0 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | 1 => exact ⟨⟨⟨rfl,rfl⟩,by intro h; contradiction⟩,initial_allowed _,trivial⟩
    | _ + 2 => trivial

private def escape : Rust.MIR.Function :=
  let take : Statement := ⟨info,.Assign ⟨0,#[]⟩ (.ThreadLocalRef 0)⟩
  {
    flag with
      body :=
        {flag.body with locals := #[1],basicBlocks := #[⟨#[take],⟨info,.Return⟩,false⟩]}
  }

-- No choice of permissions, declared outlives facts or synthetic loan
-- ends turns this thread's copy into a process-wide static.
theorem cannot_escape (p : Nat → Path → Permissions) (bounds : Nat → Prop)
    : ∃ f,
        linkedFunction #[escape] 0 = some f
        ∧ ¬ Rust.BorrowSafe (borrowSource #[escape] 0 p bounds) f := by
  let f := {(linkedFunction #[escape] 0).get (by decide +kernel) with parameters := []}
  let src := borrowSource #[escape] 0 p bounds
  have row : src.accesses f 0 = some ([(0,⟨[],.write⟩),(0,⟨[],.move⟩)],[]) := by
    change ((facts 0).source #[escape] 0).accesses f 0 = _
    decide +kernel
  refine ⟨f,by decide +kernel,?_⟩
  intro safe
  obtain ⟨m,kind,b,prior,routes,n,r,atBlock,table,mem,static⟩ :=
    no_input_reference src f rfl (.here row rfl) rfl safe
  have only : ∀ j xs, Reaches (src.accesses f) j xs → j = 0 := by
    intro j xs reach
    induction reach with
    | entry => rfl
    | edge _ found step ih => rw [ih,row] at found; cases found; contradiction
  obtain rfl := only b prior atBlock
  have plan : src.routes 0 = some [(0,Route.threadLocal 0)] := rfl
  cases Option.some.inj (table.symm.trans plan)
  cases List.mem_singleton.mp mem
  cases m <;> exact static rfl

#guard (Rust.translate #[{flag with types := #[.bool,.ref .Not 0]}]).isOk == false
#guard
  (Rust.translate
    #[{flag with types := #[.bool,.ref .Not 0,.threadLocal 0 true 0 (.scalar 0)]}]).isOk
  == false
#guard
  (Rust.translate
    #[
      flag,
      {
        flag with
          name := "other",
          types := #[.int .u8,.ref .Not 0,.threadLocal 0 false 0 (.scalar 0)]
      }
    ]).isOk
  == false

#guard
  !(Rust.translate
      #[
        {flag with types := #[.bool,.ref .Not 0,.threadLocal 0 false 0 (.scalar 2)]}
      ]).isOk
#guard
  !(Rust.translate
      #[
        flag,
        {
          flag with
            name := "other",
            types := #[.bool,.ref .Not 0,.threadLocal 0 false 0 (.scalar 1)]
        }
      ]).isOk

end Tests.Rust.ThreadLocal
