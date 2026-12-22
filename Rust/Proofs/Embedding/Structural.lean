-- Local: Recover the runtime CFG from Rattle typed syntax, including
-- unreachable blocks, shared successors, cleanup paths and back edges.
module

public import Rust.Proofs.Embedding.Lowering

@[expose] public section
namespace Rust.Structural
open Rattle Miri.MIR Rust.Correctness Rust.Embedding
open Rust.TypedBody.Emit (seq arms site)

namespace Frame
variable (s : Frame)

theorem tmp_fresh (k : Key) : s.tmp k ≠ s.pc := by
  simp only [tmp,pc]
  omega

theorem tmp_injective {a b : Key} (ha : a ∈ s.keys) (hb : b ∈ s.keys)
    (eq : s.tmp a = s.tmp b)
    : a = b := by
  have h : s.keys.idxOf a = s.keys.idxOf b := Nat.add_left_cancel eq
  have ga := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
  have gb := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)
  rw [← ga,← gb]
  simp only [h]

theorem home_injective {i j : Nat} (hi : i < s.locals) (hj : j < s.locals)
    (eq : s.home i = s.home j)
    : i = j := by
  unfold home at eq
  omega

theorem data_has_no_control (op : Step) : readStep s.pc (s.step op) = [] := by
  cases op with
  | letValue k v =>
      cases v <;> simp [step,value,readStep,move,tmp_fresh]
      rename_i p consume
      cases consume <;> rfl
  | invoke k f xs => cases f <;> rfl
  | write => rfl

theorem read_control_prepend (xs : Data) (b : Typed.Body)
    : readControl s.pc (s.prepend xs b) = readControl s.pc b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change readControl _ (.seq _ (s.step x) (s.prepend xs b)) = _
      rw [readControl,data_has_no_control,List.nil_append,ih]

theorem jump_targets (i : Nat) : readControl s.pc (s.jump i) = [.jump i] := by
  simp [jump,seq,readControl,readStep]

theorem choice_targets (ts : List SwitchTarget) (d : Typed.Body)
    : readArms s.pc (s.choices ts d)
      = (ts.flatMap fun (.Case k j) => [Event.arm [k],Event.jump j])
        ++ [.otherwise]
        ++ readControl s.pc d := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      cases t with
      | Case k j =>
          change readArms _ (.arm [k] (s.jump j) (s.choices ts d)) = _
          rw [readArms,jump_targets,ih]
          simp

theorem select_targets (k : Key) (cs : Typed.Arms)
    : readControl s.pc (s.selectCases k cs) = .switch :: readArms s.pc cs := by
  unfold selectCases
  split <;> simp [seq,readControl,readStep]

theorem select_keys (k : Key) (cs : Typed.Arms)
    : switchKeys (s.selectCases k cs) = (rows cs).map Prod.fst := by
  unfold selectCases
  split <;> rfl

theorem panic_targets (u : UnwindAction)
    : readControl s.pc (s.finish (panic u)) = [onPanic u] := by
  cases u with
  | Cleanup i => exact s.jump_targets i
  | _ => rfl

theorem term_targets (e : Interface) (l : Location) (t : TerminatorKind)
    (valid : runtimeTerm t = true)
    : readControl s.pc (s.finish (terminator e l t).last) = runtimeEdges t := by
  cases t with
  | Goto j _ | FalseEdge j _ | FalseUnwind j _ => exact s.jump_targets j
  | SwitchInt a ts =>
      simp [terminator,finish,select_targets,choice_targets,jump_targets,
        runtimeEdges]
  | InlineAsm a =>
      simp [terminator,finish,select_targets,choice_targets,panic_targets,
        runtimeEdges, asmTargets,List.flatMap_map]
  | Assert a expected msg j u =>
      cases expected
      <;> simp [terminator,finish,seq,readControl,readStep,jump_targets,panic_targets,
            runtimeEdges]
  | Drop p j u replace async =>
      cases async with
      | some => contradiction
      | none =>
          simp [terminator,finish,seq,readControl,readStep,panic_targets,jump_targets,
            runtimeEdges]
  | Call fn xs dest next u src span =>
      cases next
      <;> simp [terminator,finish,seq,readControl,readStep,readArms,read_control_prepend,
            panic_targets, jump_targets,runtimeEdges]
  | Yield | CoroutineDrop => contradiction
  | _ => rfl

theorem block_targets (i : Nat) (b : BasicBlock)
    (valid : runtimeTerm b.terminator.kind = true)
    : readControl s.pc (s.block i b) = runtimeEdges b.terminator.kind := by
  unfold block
  rw [read_control_prepend]
  exact s.term_targets _ _ _ valid

theorem read_branches (bbs : List BasicBlock) (start : Nat)
    : rows (s.branches bbs start)
      = (bbs.zipIdx start).map fun (b,i) => (i,s.block i b) := by
  induction bbs generalizing start with
  | nil => rfl
  | cons b bs ih =>
      change rows (.arm [start] (s.block start b) (s.branches bs (start+1))) = _
      rw [rows,ih]
      rfl

theorem read_copy (is : List Nat) (rest : Typed.Body)
    : readDispatch (s.copyIn is rest) = readDispatch rest := by
  induction is with
  | nil => rfl
  | cons i is ih =>
      change readDispatch (.seq _ (.write _ _) (s.copyIn is rest)) = _
      rw [readDispatch,ih]

theorem read_function (bbs : List BasicBlock)
    : readRows (s.function bbs)
      = some (s.arity,(bbs.zipIdx.map fun (b,i) => (i,s.block i b))) := by
  simp [readRows,function,seq,read_copy,dispatch,readDispatch,read_branches,pc]

theorem read_graph (bbs : List BasicBlock)
    (valid : ∀ b ∈ bbs, runtimeTerm b.terminator.kind = true)
    : graph (s.function bbs)
      = some (bbs.zipIdx.map fun (bb,i) => (i,runtimeEdges bb.terminator.kind)) := by
  simp [graph,read_function,List.map_map,Function.comp_def]
  intro b i h
  have hb : b ∈ bbs := by
    rw [← List.zipIdx_map_fst 0 bbs]
    exact List.mem_map.mpr ⟨(b,i),h,rfl⟩
  exact s.block_targets i b (valid b hb)

theorem prepend_append (xs ys : Data) (rest : Typed.Body)
    : s.prepend (xs ++ ys) rest = s.prepend xs (s.prepend ys rest) := by
  simp [prepend]

theorem prepend_groups (groups : List Data) (rest : Typed.Body)
    : s.prepend groups.flatten rest = groups.foldr s.prepend rest := by
  induction groups with
  | nil => rfl
  | cons g gs ih => simp [prepend_append,ih]

end Frame

theorem preserves_blocks (e : Interface) (b : Body)
    : PreservesBlocks e b ((frame e b).function b.basicBlocks.toList) := by
  let s := frame e b
  refine ⟨_,s.read_function _,by simp,?_⟩
  intro i bb h
  simp only [List.getElem?_map,List.getElem?_zipIdx,Array.getElem?_toList,h,
    Option.map_some, Nat.zero_add]
  simp [Frame.block,row,Frame.prepend_append,Frame.prepend_groups]
  <;> rfl

theorem local_homes (e : Interface) (b : Body)
    : LocalHomes e b ((frame e b).function b.basicBlocks.toList) := by
  intro i t h
  have lt : i < (frame e b).locals := (Array.getElem?_eq_some_iff.mp h).choose
  have eq := (frame e b).home_at b.basicBlocks.toList i
  rw [Nat.min_eq_left (by omega : i ≤ (frame e b).locals - 1)] at eq
  have ty : (frame e b).localType i = e.ty t := by
    change e.ty (b.locals[i]?.getD 0) = _
    rw [h]; rfl
  rw [ty] at eq
  exact eq

namespace Frame
variable (s : Frame)

theorem last_prepend {rest : Typed.Body} {info} (xs : Data)
    (h : lastCall rest = some info)
    : lastCall (s.prepend xs rest) = some info := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
      change lastCall (.seq _ (s.step x) (s.prepend xs rest)) = _
      cases x with
      | letValue | write => exact ih
      | invoke k f vs =>
          cases f <;> rw [step,lastCall,ih] <;> rfl

theorem report_prepend {rest : Typed.Body} {v : Report} (xs : Data)
    (h : readReport rest = some v)
    : readReport (s.prepend xs rest) = some v := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
      change readReport (.seq _ (s.step x) (s.prepend xs rest)) = _
      rw [readReport,ih]
      rfl

theorem keys_prepend (xs : Data) (rest : Typed.Body)
    : switchKeys (s.prepend xs rest) = switchKeys rest := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change switchKeys (.seq _ (s.step x) (s.prepend xs rest)) = _
      cases x with
      | letValue | write => exact ih
      | invoke k f vs => cases f <;> exact ih

theorem choices_keys (ts : List SwitchTarget) (d : Typed.Body)
    : (rows (s.choices ts d)).map Prod.fst = ts.map fun (.Case k _) => k := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      cases t with
      | Case k j =>
          change k :: (rows (s.choices ts d)).map Prod.fst = k :: _
          rw [ih]

theorem arg_order (l : Location) (xs : List Operand) (n : Nat)
    : ((xs.zipIdx n).map (fun (_,i) => input l i)).map s.move
      = (List.range' n xs.length).map fun i => s.move (input l i) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
      rw [List.zipIdx_cons,List.map_cons,List.map_cons,ih,List.length_cons,
        List.range'_succ]
      rfl

theorem call_site (e : Interface) (l : Location) (fn : Operand)
    (xs : Array SpannedOperand) (rest : Typed.Body) (endCall : lastCall rest = none)
    : lastCall (s.prepend (call e l fn xs) rest)
      = some
          (
            s.tmp (status l),
            (match resolve e l fn with
              | some sym => sym.callee s.env.first
              | none => Typed.Callee.indirect (s.tmp (input l xs.size))),
            (List.range xs.size).map fun i => s.move (input l i)
          ) := by
  have h := s.arg_order l (xs.toList.map (·.operand)) 0
  rw [List.length_map,Array.length_toList,← List.range_eq_range'] at h
  unfold call
  cases resolve e l fn <;> simp only [prepend_append] <;> apply s.last_prepend <;> apply s.last_prepend <;>
    simp [prepend,step,lastCall,endCall,inputs,h,Option.or]

end Frame

theorem preserves_sites (e : Interface) (b : Body)
    : PreservesSites e b ((frame e b).function b.basicBlocks.toList) := by
  let s := frame e b
  intro i bb h
  refine ⟨s.block i bb,by simp [s,Frame.read_function,List.getElem?_zipIdx,h],?_⟩
  change (match bb.terminator.kind with
      | .Call fn xs .. | .TailCall fn xs _ => _
      | .SwitchInt .. => _
      | _ => True)
  unfold Frame.block row
  cases bb.terminator.kind with
  | Call fn xs p next u src span =>
      rw [Frame.prepend_append]
      apply s.last_prepend
      apply s.call_site
      cases next <;> rfl
  | TailCall fn xs span =>
      rw [Frame.prepend_append]
      apply s.last_prepend
      apply s.call_site
      rfl
  | SwitchInt a ts =>
      rw [Frame.keys_prepend]
      change switchKeys (s.selectCases _ _) = _
      rw [Frame.select_keys]
      exact s.choices_keys _ _
  | _ => trivial

theorem preserves_reports (e : Interface) (b : Body)
    : PreservesReports b ((frame e b).function b.basicBlocks.toList) := by
  let s := frame e b
  intro i bb h
  simp only [Frame.read_function,Option.bind_some,List.getElem?_map,List.getElem?_zipIdx,
    Array.getElem?_toList,h,Option.map_some,Nat.zero_add,Frame.block,row]
  cases bb.terminator.kind with
  | Return | UnwindResume =>
      rw [Frame.prepend_append]
      apply s.report_prepend
      simp [terminator, Frame.finish, seq, Frame.prepend, Frame.step, Frame.value,
        Frame.move, readReport,producer,Option.or]
  | TailCall fn xs span =>
      rw [Frame.prepend_append]
      apply s.report_prepend
      simp only [terminator,call,Frame.prepend_append]
      apply s.report_prepend
      apply s.report_prepend
      cases resolve (frame e b).env ⟨i,bb.statements.size⟩ fn
      <;> simp [Frame.finish,seq,Frame.prepend,Frame.step,Frame.move,readReport,producer,
            Option.or]
  | _ => trivial

theorem Frame.tmp_decl (s : Frame) (bbs : List BasicBlock) (k : Key) (h : k ∈ s.keys)
    : (s.function bbs).variables[s.tmp k]?
      = some (Frame.decl (s.env.tempType k) .in_local) := by
  have lt := List.idxOf_lt_length_iff.mpr h
  have hp : (s.params ++ [Frame.decl s.env.word .in_local]).length = s.arity + 1 := by
    simp [Frame.params]
  change s.vars[s.tmp k]? = _
  rw [Frame.vars,
    List.getElem?_append_left (by simp [Frame.temps,Frame.params,Frame.tmp]; omega),
    List.getElem?_append_left (by simp [Frame.temps,Frame.params,Frame.tmp]; omega),
    List.getElem?_append_right (by rw [hp]; exact Nat.le_add_right _ _),hp,Frame.tmp,
    Nat.add_sub_cancel_left,Frame.temps,List.getElem?_map,List.getElem?_eq_getElem lt,
    List.getElem_idxOf lt]
  rfl

private theorem operand_defines (e : Interface) (l : Location) (i : Nat) (v : Operand)
    : input l i ∈ (operand e l i v).flatMap Step.defined := by
  cases v with
  | Copy | Move | RuntimeChecks => simp [operand, Step.defined]
  | Constant c =>
      simp only [operand]
      split <;> simp [primitive,Step.defined]

private theorem call_defines (e : Interface) (l : Location) (f : Operand)
    (xs : Array SpannedOperand) (k : Nat) (hk : k < xs.size)
    : input l k ∈ (call e l f xs).flatMap Step.defined := by
  let vs := xs.toList.map (·.operand)
  have lt : k < vs.length := by simpa [vs] using hk
  have mem : (vs[k],k) ∈ vs.zipIdx :=
    List.mem_iff_getElem?.mpr ⟨k,by rw [List.getElem?_zipIdx,List.getElem?_eq_getElem lt];simp⟩
  simp only [call,List.flatMap_append,List.mem_append]
  refine Or.inl (Or.inr ?_)
  rw [operands,List.flatMap_assoc]
  exact List.mem_flatMap.mpr ⟨_,mem,operand_defines e l k vs[k]⟩

theorem call_slots (e : Interface) (b : Body)
    : CallSlots e b ((frame e b).function b.basicBlocks.toList) := by
  intro i bb got
  let l : Location := ⟨i,bb.statements.size⟩
  let s := frame e b
  have defined (k : Key) (h : k ∈ (terminator e l bb.terminator.kind).code.flatMap Step.defined) :
      k ∈ s.keys := by
    refine List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨(bb,i),?_,?_⟩)
    · exact List.mem_iff_getElem?.mpr ⟨i,by simp [List.getElem?_zipIdx,got]⟩
    simp only [Row.defined,row,List.flatMap_append,List.mem_append]
    exact Or.inl (Or.inr h)
  cases hk : bb.terminator.kind with
  | Call fn xs _ _ _ _ _ | TailCall fn xs _ =>
      rw [hk] at defined
      have mem (n : Nat) (hn : n < xs.size) : input l n ∈ s.keys :=
        defined _ (call_defines e l fn xs n hn)
      dsimp only
      intro k hk
      refine ⟨s.tmp_decl _ _ (mem k hk),?_⟩
      intro j hj eq
      have same := s.tmp_injective (mem k hk) (mem j hj) eq
      simpa [input] using same
  | _ => trivial

theorem local_symbol {first id : Nat} (h : id < first) (a : Typed.Arguments)
    : (Symbol.direct id a).callee first = .function id a := by
  simp [Symbol.callee,symbolId,h]

theorem symbol_injective (first i j : Nat) (eq : symbolId first i = symbolId first j)
    : i = j := by
  unfold symbolId at eq
  split at eq <;> split at eq <;> omega

private theorem terms_valid {b : Body} (h : runtime b = true)
    : ∀ bb ∈ b.basicBlocks.toList, runtimeTerm bb.terminator.kind = true := by
  simp only [runtime,Bool.and_eq_true,Array.all_eq_true] at h
  intro bb hb
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp (by simpa using hb : bb ∈ b.basicBlocks)
  have k := h.2 i hi
  simp only [runtimeBlock,Bool.and_eq_true] at k
  exact k.1.1.1

/-- A source-only phase and shape check, with no premise about successful
    translation, lowering, execution or borrow checking. -/
theorem structural_embedding
    : ∀ (e : Interface) (b : Miri.MIR.Body),
        runtime b = true
        → ∃ f m,
            embed e b = some f
            ∧ f.parameter_count = b.argumentCount
            ∧ f.table = e.table
            ∧ f.result = e.result
            ∧ LocalHomes e b f
            ∧ PreservesBlocks e b f
            ∧ PreservesSites e b f
            ∧ PreservesReports b f
            ∧ CallSlots e b f
            ∧ graph f = some (sourceGraph b)
            ∧ Typed.lower_function (TypedBody.languageItems e.first) f = some m := by
  intro e b h
  let s := frame e b
  obtain ⟨m,ok⟩ := s.lowers b.basicBlocks.toList
  exact ⟨
    s.function b.basicBlocks.toList,
    m,
    by simp [embed,h,s],
    rfl,
    rfl,
    rfl,
    local_homes e b,
    preserves_blocks e b,
    preserves_sites e b,
    preserves_reports e b,
    call_slots e b,
    s.read_graph _ (terms_valid h),
    ok
  ⟩

-- A left inverse for the executable control structure. The decoder only
-- traverses the target and is independent of the symbol environment.
theorem read_embedding (e : Interface) (b : Body) (h : runtime b = true)
    : (embed e b).bind graph = some (sourceGraph b) := by
  rw [embed,ite_eq_left h,Option.bind_some]
  exact (frame e b).read_graph _ (terms_valid h)

theorem independent_of_bindings (e e' : Interface) (b : Body)
    : (embed e b).bind graph = (embed e' b).bind graph := by
  by_cases h : runtime b = true
  · rw [read_embedding e b h, read_embedding e' b h]
  · simp [embed,h]

theorem reflects_graph {e e' : Interface} {b b' : Body} (h : runtime b = true)
    (h' : runtime b' = true) (same : embed e b = embed e' b')
    : sourceGraph b = sourceGraph b' := by
  apply Option.some.inj
  rw [← read_embedding e b h,← read_embedding e' b' h',same]

-- Full syntax cannot be recovered. Even two live, well-shaped loops
-- with different source spans produce the same typed body.
private def selfLoop (span : Nat) : Body :=
  ⟨.Runtime .Optimized,0,none,#[0], #[⟨#[],⟨⟨⟨span⟩,0⟩,.Goto 0 #[]⟩,false⟩]⟩

theorem erases_source_information
    : ∃ a b : Body,
        runtime a = true
        ∧ runtime b = true
        ∧ a ≠ b
        ∧ ∀ e : Interface, embed e a = embed e b := by
  have h (n : Nat) : runtime (selfLoop n) = true := by
    simp [runtime,selfLoop,runtimeBlock,runtimeTerm,localTerm,successors,
      Translation.Storage.successors]
  refine ⟨selfLoop 0,selfLoop 1,h _,h _,by decide,?_⟩
  intro e
  rw [embed,embed,ite_eq_left (h 0),ite_eq_left (h 1)]
  rfl

private theorem lower_items (first : Nat) (env : Nat → Interface) (xs : List (Body × Nat))
    : ∃ ms : List Language.Function,
        ms.length = xs.length
        ∧ (TypedBody.Module.mk first (xs.map (item first env))).lower = ms.map some := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons p ps ih =>
      obtain ⟨ms,len,ok⟩ := ih
      let e := { env p.2 with first }
      obtain ⟨m,h⟩ := (frame e p.1).lowers p.1.basicBlocks.toList
      refine ⟨m :: ms,by simp [len],?_⟩
      change Typed.lower_function (TypedBody.languageItems first) (item first env p).body ::
        (TypedBody.Module.mk first (ps.map (item first env))).lower = some m :: ms.map some
      rw [ok]
      exact congrArg (· :: ms.map some) h

theorem crate_embedding : CrateEmbedding := by
  intro c env valid
  obtain ⟨ms,len,ok⟩ := lower_items c.size env c.toList.zipIdx
  refine ⟨
    moduleOf c env,
    ms,
    by simp [embedCrate,Array.all_eq_true_iff_forall_mem.mpr valid],
    rfl,
    by simp [moduleOf],
    by simpa using len,
    ok,?_
  ⟩
  intro i src got
  have good := valid src (Array.mem_of_getElem? got)
  let e := { env i with first := c.size }
  refine ⟨
    item c.size env (src,i),
    by simp [moduleOf,List.getElem?_zipIdx,got],
    rfl,
    by simp [embed,good,item],
    local_homes e src,
    preserves_blocks e src,
    preserves_sites e src,
    preserves_reports e src,
    call_slots e src,?_
  ⟩
  exact (frame e src).read_graph _ (terms_valid good)

-- The production emitter also uses this dispatch when all pieces are at
-- one scope depth. The reference construction gives every block that
-- common depth by reserving its homes at entry.
open Rust.TypedBody.Emit in
def Frame.pieces (s : Frame) (bs : List BasicBlock) : List Piece :=
  bs.zipIdx.map fun (b,i) => ⟨i,[],false,s.block i b⟩

open Rust.TypedBody.Emit in
theorem dispatch_agrees (s : Frame) (bs : List BasicBlock)
    : dispatchScopes (s.pieces bs) s.pc 1 []
      = .ok (.loop (seq [.switch (.variable s.pc) (s.branches bs)])) := by
  have all : bs.zipIdx.filter (fun _ => true) = bs.zipIdx := List.filter_eq_self.mpr (by simp)
  have none : bs.zipIdx.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
  rw [dispatchScopes]
  simp [Frame.pieces,Frame.branches,List.filter_map,Function.comp_def,all,none]
  <;> rfl

end Rust.Structural
