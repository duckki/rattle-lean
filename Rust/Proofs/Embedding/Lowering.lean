-- Local: Totality of Rattle's actual typed-body lowering on the open construction.
module

public import Rust.Correctness.Embedding

@[expose] public section
namespace Rust.Structural.Frame
open Rattle Typed
open Miri.MIR (BasicBlock)
open Rust.TypedBody.Emit (site seq arms)

variable (s : Frame) (bbs : List BasicBlock)

def ctx : Typed.Lowering :=
  {lang := TypedBody.languageItems s.env.first, f := s.function bbs, convention := plain}

private abbrev Has {α : Type} (x : Option α) := ∃ v, x = some v

private theorem sized : s.vars.length = s.base + max 1 s.locals := by
  simp [vars,params,temps,homes,base,result]; omega

theorem home_at (i : Nat)
    : (s.ctx bbs).f.variables[s.home i]?
      = some (decl (s.localType (min i (s.locals - 1))) .on_stack) := by
  change s.vars[s.home i]? = _
  have len : (s.params ++ [decl s.env.word .in_local] ++ s.temps ++
      [decl s.env.result .in_local]).length = s.base := by
    simp [params,temps,base,result]; omega
  rw [vars,List.getElem?_append_right (by rw [len]; exact Nat.le_add_right _ _),len,home,
    Nat.add_sub_cancel_left,homes,List.getElem?_map,List.getElem?_range (by omega)]
  rfl

private theorem register {i : Nat} (lt : i < s.base)
    : ∃ t, (s.ctx bbs).f.variables[i]? = some (decl t .in_local) := by
  change ∃ t, s.vars[i]? = _
  have hp : s.params.length = s.arity := by simp [params]
  have ht : s.temps.length = s.keys.length := by simp [temps]
  unfold base result at lt
  rw [vars,
    List.getElem?_append_left
      (by simp only [List.length_append,List.length_singleton,hp,ht]; omega)]
  by_cases f : i < s.arity + 1 + s.keys.length
  · rw [List.getElem?_append_left (by simp [hp,ht]; omega)]
    by_cases g : i < s.arity + 1
    · rw [List.getElem?_append_left (by simp [hp,g])]
      by_cases h : i < s.arity
      · rw [List.getElem?_append_left (by omega),params,List.getElem?_map,
          List.getElem?_range h]
        exact ⟨_,rfl⟩
      · rw [List.getElem?_append_right (by omega),show i - s.params.length = 0 by omega]
        exact ⟨_,rfl⟩
    · rw [List.getElem?_append_right (by simp [hp]; omega),temps,List.getElem?_map,
          List.getElem?_eq_getElem (by simp [hp]; omega)]
      exact ⟨_,rfl⟩
  · rw [List.getElem?_append_right (by simp [hp,ht]; omega)]
    simp [hp,ht,show i - (s.arity + (s.keys.length + 1)) = 0 by omega]
    exact ⟨_,rfl⟩

private theorem pc_lt : s.pc < s.base := by unfold pc base result; omega
private theorem result_lt : s.result < s.base := Nat.lt_succ_self _

private theorem tmp_lt (k : Key) : s.tmp k < s.base := by
  have h : s.keys.idxOf k ≤ s.keys.length := List.idxOf_le_length
  unfold tmp base result
  omega

private theorem reg_type {i : Nat} (lt : i < s.base)
    : Has (type_of (s.ctx bbs).f (.variable i)) := by
  obtain ⟨t,h⟩ := s.register bbs lt
  exact ⟨t,by rw [type_of,h];rfl⟩

private theorem reg_loc {i : Nat} (lt : i < s.base)
    : (s.ctx bbs).locate (.variable i)
      = some (.skip,.in_variable ((s.ctx bbs).local_of i)) := by
  obtain ⟨t,h⟩ := s.register bbs lt
  rw [Lowering.locate,h]
  rfl

private theorem place_ty (q : Path) : Has (type_of (s.ctx bbs).f (s.place q)) := by
  cases q with
  | root i => rw [place,type_of,home_at]; exact ⟨_,rfl⟩
  | field p v => cases v <;> exact ⟨_,rfl⟩
  | _ => exact ⟨_,rfl⟩

private theorem memory (q : Path)
    : ∃ before p, (s.ctx bbs).locate (s.place q) = some (before,.in_memory p) := by
  induction q with
  | root i => rw [place,Lowering.locate,home_at]; exact ⟨_,_,rfl⟩
  | through k t =>
      obtain ⟨u,h⟩ := s.reg_type bbs (s.tmp_lt k)
      rw [place,Lowering.locate,h,s.reg_loc bbs (s.tmp_lt k)]
      exact ⟨_,_,rfl⟩
  | deref q t ih =>
      obtain ⟨u,h⟩ := s.place_ty bbs q
      obtain ⟨body,p,found⟩ := ih
      rw [place,Lowering.locate,h,found]
      exact ⟨_,_,rfl⟩
  | field q v i t ih =>
      obtain ⟨body,p,found⟩ := ih
      cases v <;> rw [place,Lowering.locate,found] <;> exact ⟨_,_,rfl⟩
  | element q k t ih =>
      obtain ⟨u,h⟩ := s.place_ty bbs q
      obtain ⟨body,p,found⟩ := ih
      rw [place,Lowering.locate,h,found]
      simp only [Option.bind_eq_bind,Option.bind_some]
      split <;> exact ⟨_,_,rfl⟩

private theorem rvalue (v : Value) (x t : Nat)
    : Has ((s.ctx bbs).lower_rvalue x t (s.value v)) := by
  cases v with
  | read p consume =>
      obtain ⟨b,q,h⟩ := s.memory bbs p
      cases consume <;> rw [value,Lowering.lower_rvalue,Lowering.with_place,h] <;> exact ⟨_,rfl⟩
  | payload k t =>
      rw [value,Lowering.lower_rvalue,Lowering.with_place,Lowering.locate,
          s.reg_loc bbs (s.tmp_lt k)]
      exact ⟨_,rfl⟩
  | borrow _ p | address p =>
      obtain ⟨b,q,h⟩ := s.memory bbs p
      rw [value,Lowering.lower_rvalue,Lowering.point_at,Lowering.with_place,h]
      exact ⟨_,rfl⟩
  | variant p =>
      obtain ⟨b,q,h⟩ := s.memory bbs p
      rw [value,Lowering.lower_rvalue,Lowering.with_place,h]
      exact ⟨_,rfl⟩
  | unary _ a | binary _ a _ =>
      obtain ⟨ty,h⟩ := s.reg_type bbs (s.tmp_lt a)
      rw [value,Lowering.lower_rvalue,Lowering.with_type,move,operand_type,h]
      exact ⟨_,rfl⟩
  | _ => exact ⟨_,rfl⟩

-- Direct symbol IDs avoid every intrinsic recognized by the actual adapter.
private theorem ordinary (base i : Nat)
    : (TypedBody.languageItems base).intrinsics (symbolId base i) = none := by
  have free : symbolId base i < base ∨ base + 31 ≤ symbolId base i := by
    unfold symbolId
    split <;> omega
  generalize symbolId base i = n at *
  simp only [TypedBody.languageItems,beq_iff_eq]
  repeat rw [ite_eq_right]
  all_goals change ¬(n : Nat) = _; omega

private theorem step_ok (op : Step) : Has ((s.ctx bbs).lower_statement (s.step op)) := by
  cases op with
  | letValue k v =>
      obtain ⟨t,h⟩ := s.reg_type bbs (s.tmp_lt k)
      rw [step,Lowering.lower_statement,h]
      exact s.rvalue bbs v _ t
  | write p x =>
      obtain ⟨b,q,h⟩ := s.memory bbs p
      rw [step,Lowering.lower_statement,Lowering.with_place,h]
      exact ⟨_,rfl⟩
  | invoke k target xs =>
      cases target with
      | inr => exact ⟨_,rfl⟩
      | inl sym =>
          cases sym with
          | direct id actual =>
              rw [step,Symbol.callee,Lowering.lower_statement,Lowering.lower_call]
              have h : (s.ctx bbs).lang.intrinsics (symbolId s.env.first id) = none := ordinary _ _
              rw [h]
              exact ⟨_,rfl⟩
          | method => exact ⟨_,rfl⟩
          | virtual => cases xs <;> exact ⟨_,rfl⟩

private theorem seq_ok {st : Typed.Statement} {b : Typed.Body}
    (hs : Has ((s.ctx bbs).lower_statement st)) (hb : Has ((s.ctx bbs).lower_body b))
    : Has ((s.ctx bbs).lower_body (.seq site st b)) := by
  obtain ⟨u,hu⟩ := hs
  obtain ⟨v,hv⟩ := hb
  rw [Lowering.lower_body,hu,hv]
  dsimp only
  split <;> exact ⟨_,rfl⟩

private theorem single_ok {st : Typed.Statement}
    (hs : Has ((s.ctx bbs).lower_statement st))
    : Has ((s.ctx bbs).lower_body (seq [st])) :=
  s.seq_ok bbs hs (b := .skip) ⟨_,rfl⟩

private theorem prepend_ok (xs : Data) {rest : Typed.Body}
    (ok : Has ((s.ctx bbs).lower_body rest))
    : Has ((s.ctx bbs).lower_body (s.prepend xs rest)) := by
  induction xs with
  | nil => exact ok
  | cons x xs ih => exact s.seq_ok bbs (s.step_ok bbs x) ih

private theorem switch_ok {i : Nat} {cs : Typed.Arms} (lt : i < s.base)
    (ok : Has ((s.ctx bbs).lower_arms cs))
    : Has ((s.ctx bbs).lower_body (seq [.switch (.variable i) cs])) := by
  obtain ⟨a,ha⟩ := ok
  obtain ⟨t,ht⟩ := s.reg_type bbs lt
  apply s.single_ok
  rw [Lowering.lower_statement,ha]
  change Has ((s.ctx bbs).switch_on (.variable i) a)
  rw [Lowering.switch_on,ht]
  split
  · exact ⟨_,rfl⟩
  · rw [Lowering.with_place,s.reg_loc bbs lt]
    exact ⟨_,rfl⟩

private theorem arms_ok (xs : List (Nat × Typed.Body)) (d : Typed.Body)
    (each : ∀ p ∈ xs, Has ((s.ctx bbs).lower_body p.2))
    (other : Has ((s.ctx bbs).lower_body d))
    : Has ((s.ctx bbs).lower_arms (arms xs d)) := by
  induction xs with
  | nil =>
      obtain ⟨_,h⟩ := other
      change Has ((s.ctx bbs).lower_arms (.otherwise d))
      rw [Lowering.lower_arms,h]
      exact ⟨_,rfl⟩
  | cons p ps ih =>
      obtain ⟨_,h⟩ := each p (by simp)
      obtain ⟨_,rest⟩ := ih (fun x hx => each x (List.mem_cons_of_mem _ hx))
      change Has ((s.ctx bbs).lower_arms (.arm [p.1] p.2 (arms ps d)))
      rw [Lowering.lower_arms,h,rest]
      exact ⟨_,rfl⟩

private theorem set_pc (j : Nat)
    : Has
        ((s.ctx bbs).lower_statement
          (.assign s.pc (.operand (.constant s.env.word j)))) := by
  obtain ⟨_,h⟩ := s.reg_type bbs s.pc_lt
  rw [Lowering.lower_statement,h]
  exact ⟨_,rfl⟩

private theorem jump_ok (j : Nat) : Has ((s.ctx bbs).lower_body (s.jump j)) :=
  s.single_ok bbs (s.set_pc bbs j)

private theorem finish_ok (last : End)
    : Has ((s.ctx bbs).lower_body (s.finish last)) := by
  induction last with
  | jump i => exact s.jump_ok bbs i
  | branch k y n hy hn =>
      obtain ⟨_,hy⟩ := hy
      obtain ⟨_,hn⟩ := hn
      rw [finish]
      apply s.single_ok
      rw [Lowering.lower_statement,hy,hn]
      exact ⟨_,rfl⟩
  | cases k ts d hd =>
      rw [finish]
      apply s.switch_ok bbs (s.tmp_lt k)
      apply s.arms_ok bbs _ _ _ hd
      intro p h
      obtain ⟨⟨key,j⟩,_,rfl⟩ := List.mem_map.mp h
      exact s.jump_ok bbs j
  | report k commit next u hu =>
      obtain ⟨_,hu⟩ := hu
      cases next with
      | some j =>
          obtain ⟨_,h⟩ := s.prepend_ok bbs commit (s.jump_ok bbs j)
          rw [finish]
          apply s.switch_ok bbs (s.tmp_lt k)
          rw [Lowering.lower_arms,Lowering.lower_arms,hu,h]
          exact ⟨_,rfl⟩
      | none =>
          obtain ⟨_,h⟩ := s.prepend_ok bbs commit (s.single_ok bbs (st := .unreachable) ⟨_,rfl⟩)
          rw [finish]
          apply s.switch_ok bbs (s.tmp_lt k)
          rw [Lowering.lower_arms,Lowering.lower_arms,hu,h]
          exact ⟨_,rfl⟩
  | resume =>
      obtain ⟨t,h⟩ := s.reg_type bbs s.result_lt
      refine s.seq_ok bbs (st := .assign s.result (.construct 0 [])) ?_
        (s.single_ok bbs (st := .return (.move s.result)) ⟨_,rfl⟩)
      rw [Lowering.lower_statement,h]
      exact ⟨_,rfl⟩
  | finish | abort | unreachable => rw [finish]; exact s.single_ok bbs ⟨_,rfl⟩

-- The pc is tested as a scalar. A non-scalar switch would inspect the
-- variant tag and yield a different control structure after lowering.
theorem scalar_dispatch (arms : Language.Arms)
    : (s.ctx bbs).switch_on (.variable s.pc) arms
      = some (single (.switch (.copy ((s.ctx bbs).local_of s.pc)) arms)) := by
  have hp : s.params.length = s.arity := by simp [params]
  have decl : (s.ctx bbs).f.variables[s.pc]? = some (decl s.env.word .in_local) := by
    change s.vars[s.arity]? = _
    rw [vars,List.getElem?_append_left (by simp [hp]),
      List.getElem?_append_left (by simp [hp]),
      List.getElem?_append_left (by simp [hp]),
      List.getElem?_append_right (by omega), hp,Nat.sub_self]
    rfl
  have word : (type_of (s.ctx bbs).f (.variable s.pc) >>= term_at (s.ctx bbs).f.table) =
      some (.scalar (.int .u32)) := by
    rw [type_of,decl]
    exact s.env.wordType
  rw [Lowering.switch_on,word]
  rfl

private theorem dispatch_ok : Has ((s.ctx bbs).lower_body (s.dispatch bbs)) := by
  have ha : Has ((s.ctx bbs).lower_arms (s.branches bbs)) := by
    apply s.arms_ok bbs _ _ _ (s.single_ok bbs (st := .unreachable) ⟨_,rfl⟩)
    intro p h
    obtain ⟨⟨bb,i⟩,_,rfl⟩ := List.mem_map.mp h
    exact s.prepend_ok bbs _ (s.finish_ok bbs _)
  have hs : Has ((s.ctx bbs).lower_body (seq [.switch (.variable s.pc) (s.branches bbs)])) := by
    obtain ⟨arms,h⟩ := ha
    apply s.single_ok
    rw [Lowering.lower_statement,h]
    exact ⟨_,s.scalar_dispatch bbs arms⟩
  obtain ⟨_,h⟩ := hs
  apply s.seq_ok bbs (s.set_pc bbs 0)
  apply s.single_ok
  rw [Lowering.lower_statement,h]
  exact ⟨_,rfl⟩

private theorem copy_ok (xs : List Nat)
    : Has ((s.ctx bbs).lower_body (s.copyIn xs (s.dispatch bbs))) := by
  induction xs with
  | nil => exact s.dispatch_ok bbs
  | cons i is ih =>
      refine s.seq_ok bbs (st := .write (.variable (s.home (i+1))) (.move i)) ?_ ih
      rw [Lowering.lower_statement,Lowering.with_place,Lowering.locate,home_at]
      exact ⟨_,rfl⟩

private theorem scope_ok (xs : List Nat) (bound : ∀ i ∈ xs, i < s.vars.length)
    (b : Language.Body)
    : Has ((s.ctx bbs).enter_all xs b) := by
  induction xs with
  | nil => exact ⟨_,rfl⟩
  | cons i is ih =>
      obtain ⟨u,hu⟩ := ih (fun k hk => bound k (List.mem_cons_of_mem _ hk))
      have lt := bound i (by simp)
      rw [sized] at lt
      rw [Lowering.enter_all,List.foldrM_cons]
      unfold Lowering.enter_all at hu
      rw [hu]
      change Has ((s.ctx bbs).enter i u)
      rw [Lowering.enter]
      by_cases hi : i < s.base
      · obtain ⟨_,h⟩ := s.register bbs hi
        rw [h]
        exact ⟨_,rfl⟩
      · have eq : i = s.home (i - s.base) := by
          unfold home
          omega
        rw [eq,s.home_at]
        exact ⟨_,rfl⟩

theorem lowers
    : ∃ m,
        lower_function (TypedBody.languageItems s.env.first) (s.function bbs)
        = some m := by
  obtain ⟨_,inner⟩ := s.copy_ok bbs (List.range s.arity)
  have h : Has ((s.ctx bbs).lower_body (s.function bbs).body) := by
    apply s.single_ok
    rw [Lowering.lower_statement,inner]
    have inRange : ∀ i ∈ s.scopeVars, i < s.vars.length :=
      fun i hi => List.mem_range.mp (List.mem_of_mem_drop hi)
    exact s.scope_ok bbs s.scopeVars inRange _
  obtain ⟨_,h⟩ := h
  unfold ctx at h
  unfold lower_function
  dsimp only
  rw [h]
  exact ⟨_,rfl⟩

end Rust.Structural.Frame

theorem Rust.Structural.lowering_erasures : Rust.Correctness.LoweringErasures := by
  intro c x t p a
  exact ⟨rfl,rfl,rfl⟩
