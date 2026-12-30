-- Local: derive stack typing from the source signature and the exact open lowering.
module

public import Rust.Proofs.Embedding.Lowering
public import Rust.Logic.Typing.Function
public import Rust.Proofs.Typing.Function

@[expose] public section
namespace Rust.Storage
open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Denotation Rattle.Typed
open Rust.References Rust.Borrow.Flow Rust.Borrow.Places
open Rust.Structural.Frame

variable {s : Structural.Frame} {bbs : List Miri.MIR.BasicBlock}
  {D : Declarations} {F : Frame D} {types : Nat → Concrete}
  {args : RegisterTypes} {start : Sources} {src : Source} {f : Language.Function}
  {count : Nat} {arms : Language.Arms}

private theorem logical_inj {i j : Nat} (eq : logical s i = logical s j) : i = j := by
  simpa only [logical,MIR.source_logical] using congrArg (MIR.sourceLocal s.arity) eq

private theorem in_register {i : Nat} {t : Typed.Ty}
    (frame : F.locals = (s.ctx bbs).local_types)
    (slot : s.vars[i]? = some (decl t .in_local))
    : local_type F i = concrete (context_for F) ((s.ctx bbs).mir_ty t) := by
  have lt := (List.getElem?_eq_some_iff.mp slot).choose
  rw [local_type,frame,Lowering.local_types,List.getElem?_append_left
    (by simp [ctx,function,lt]),List.getElem?_append_left (by simp [ctx,function,lt]),
    List.getElem?_map]
  change ((s.vars[i]?).map _).bind _ = _
  rw [slot]
  rfl

private theorem counter (frame : F.locals = (s.ctx bbs).local_types)
    : local_type F s.pc = some (.scalar (.int .u32)) := by
  have hp : s.params.length = s.arity := by simp [params]
  have slot : s.vars[s.pc]? = some (decl s.env.word .in_local) := by
    unfold pc
    rw [vars,List.getElem?_append_left (by simp [hp]),
      List.getElem?_append_left (by simp [hp]),List.getElem?_append_left (by simp [hp]),
      List.getElem?_append_right (by omega), hp,Nat.sub_self]
    rfl
  rw [in_register frame slot,word_ty]
  rfl

private theorem parameter (ok : Layouts s bbs F types) (arity : s.arity < s.locals)
    (frame : F.locals = (s.ctx bbs).local_types) {i : Nat} (hi : i < s.arity)
    : local_type F i = some (types (i + 1)) := by
  have hp : s.params.length = s.arity := by simp [params]
  have slot : s.vars[i]? = some (decl (s.localType (i+1)) .in_local) := by
    rw [vars,List.getElem?_append_left (by simp [hp]; omega),
      List.getElem?_append_left (by simp [hp]; omega),List.getElem?_append_left (by simp [hp]; omega),
      List.getElem?_append_left (by omega),params,List.getElem?_map,List.getElem?_range hi]
    rfl
  rw [in_register frame slot]
  simpa only [slotTy,Nat.min_eq_left (show i+1 ≤ s.locals-1 by omega)]
    using ok.resolve (i + 1) (by omega)

private theorem address (frame : F.locals = (s.ctx bbs).local_types) (i : Nat)
    : local_type F (s.home i) = some (.scalar .non_null) := by
  have slot := s.home_at bbs i
  have lt := (List.getElem?_eq_some_iff.mp slot).choose
  rw [local_type,frame,Lowering.local_types,List.getElem?_append_left
    (by simp only [List.length_append,List.length_map]; omega),
    List.getElem?_append_left (by simpa only [List.length_map] using lt),List.getElem?_map,slot]
  rfl

private theorem scopes_typed (ok : Layouts s bbs F types)
    (frame : F.locals = (s.ctx bbs).local_types) (arity : f.parameters.length = s.arity)
    {inner : Embedding.Dispatch} (xs seen : List Nat)
    (all : (seen ++ xs).Nodup) (bound : ∀ i ∈ seen ++ xs, i < s.locals)
    (next
      : StackProgram F args f src count start
          (((seen ++ xs).map (binding s types)).reverse) (fun _ => false) inner.body)
    : StackProgram F args f src count start ((seen.map (binding s types)).reverse)
        (fun _ => false) (s.scopes bbs xs inner).body := by
  induction xs generalizing seen with
  | nil => simpa [scopes] using next
  | cons i xs ih =>
      have hi := bound i (by simp)
      have fresh : i ∉ seen := by
        have dis := (List.nodup_append.mp all).2.2
        exact fun h => dis i h i (by simp) rfl
      refine .stack (i := logical s i) (c := types i) ?_ ?_ ?_ (address frame i)
        (ok.resolve i hi) (ok.layout i hi) rfl ?_
      · intro j a d h eq
        obtain ⟨k,hk,matchEq⟩ := List.mem_map.mp (List.mem_reverse.mp h)
        have same : logical s k = j := congrArg Prod.fst matchEq
        exact fresh ((logical_inj (eq.trans same.symm)) ▸ hk)
      · intro j a d h eq
        obtain ⟨k,hk,matchEq⟩ := List.mem_map.mp (List.mem_reverse.mp h)
        have same : s.home k = a := congrArg (fun x => x.2.1) matchEq
        have lt := bound k (by simp [hk])
        have sameHome : s.home k = s.home i := same.trans eq
        simp only [home,Nat.min_eq_left (show k ≤ s.locals-1 by omega),
          Nat.min_eq_left (show i ≤ s.locals-1 by omega),Nat.add_left_cancel_iff] at sameHome
        exact fresh (sameHome ▸ hk)
      · rw [arity]; unfold home base result; omega
      · simpa only [scopes,binding,List.map_append,List.map_singleton,List.reverse_append,
          List.reverse_singleton,List.singleton_append] using ih (seen ++ [i])
            (by simpa using all) (by simpa using bound) (by simpa using next)

private theorem spills_typed (ok : Layouts s bbs F types) (ha : s.arity < s.locals)
    (frame : F.locals = (s.ctx bbs).local_types) (arity : f.parameters.length = s.arity)
    (positive : 0 < count) (zero : src.arm 0 = 0)
    (rows : Rows F args f src count (bindings s types) s.pc arms start)
    (xs : List Nat) (init : Local → Bool)
    (covers : ∀ i, (init i = true ∨ i ∈ xs) ↔ i < s.arity)
    : StackProgram F args f src count start (bindings s types) init
        (s.spills bbs xs arms).body := by
  induction xs generalizing init with
  | nil =>
      refine .dispatch positive zero (counter frame) ?_ ?_ rows
      · intro i a d h eq
        obtain ⟨j,_,matchEq⟩ := List.mem_map.mp (List.mem_reverse.mp h)
        have same : s.home j = a := congrArg (fun x => x.2.1) matchEq
        have small := s.pc_lt
        have samePC : s.home j = s.pc := same.trans eq
        exact Nat.not_le_of_gt small (samePC ▸ (Nat.le_add_right s.base (min j (s.locals-1)) : s.base ≤ s.home j))
      · intro i _ _ _
        rw [arity]
        apply Bool.eq_iff_iff.mpr
        simpa using covers i
  | cons i xs ih =>
      have hi : i < s.arity := (covers i).mp (.inr (by simp))
      have bound : i+1 < s.locals := by omega
      refine .spill (i := i) (c := types (i + 1)) ?_ (by omega) (parameter ok ha frame hi)
        (ok.resolve _ bound) (ok.layout _ bound) (ok.spill _ hi) ?_
      · apply List.mem_reverse.mpr
        exact List.mem_map.mpr ⟨i+1,List.mem_range.mpr bound,by simp [binding,logical,MIR.logicalLocal]; omega⟩
      · apply ih
        intro j
        by_cases eq : j = i
        · subst j; simp [hi]
        simpa [eq] using covers j

/-- All stack scopes and argument copies in the open embedding are typed.
    The remaining code obligation concerns only reachable source rows. -/
theorem Layouts.program (ok : Layouts s bbs F types) (ha : s.arity < s.locals)
    (frame : F.locals = (s.ctx bbs).local_types) (arity : f.parameters.length = s.arity)
    (shape : f.body = (s.plan bbs arms).body)
    (positive : 0 < count) (zero : src.arm 0 = 0)
    (rows : Rows F args f src count (bindings s types) s.pc arms start)
    : StackProgram F args f src count start [] (fun _ => false) f.body := by
  have enough : 1 ≤ s.locals := Nat.zero_lt_of_lt ha
  rw [shape,plan,Nat.max_eq_right enough]
  exact scopes_typed ok frame arity (List.range s.locals) [] List.nodup_range
    (fun i h => List.mem_range.mp h)
    (spills_typed ok ha frame arity positive zero rows (List.range s.arity)
      (fun _ => false) (by simp))

private theorem spill_body (s : Structural.Frame) (blocks : List Miri.MIR.BasicBlock)
    (xs : List Nat) (arms : Language.Arms)
    : dispatchBody (s.spills blocks xs arms).body
      = (Embedding.Dispatch.start s.pc arms).body := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem scope_body (s : Structural.Frame) (blocks : List Miri.MIR.BasicBlock)
    (xs : List Nat) (inner : Embedding.Dispatch)
    : dispatchBody (s.scopes blocks xs inner).body = dispatchBody inner.body := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Recover the unique arm table from a canonical frame without unfolding
    the entire embedding in each client. -/
theorem plan_inj {other : Language.Arms}
    (eq : (s.plan bbs arms).body = (s.plan bbs other).body)
    : arms = other := by
  have core := congrArg dispatchBody eq
  rw [plan,plan,scope_body,scope_body,spill_body,spill_body] at core
  simp [Embedding.Dispatch.body] at core
  exact core

end Rust.Storage

namespace Rust
open Rattle Rattle.Language Rattle.Sep.Statements
open Storage Borrow.Flow

/-- Rebuild the complete derivation including the prologue generated by Rattle. -/
theorem FrameTyping.wellTyped {D : Declarations} {F : Frame D}
    {env : Structural.Interface} {b : Miri.MIR.Body} {arms : Arms} {src : Source}
    {f : Language.Function} {inputs : Inputs}
    (typed
      : FrameTyping F (Structural.frame env b) b.basicBlocks.toList arms src f inputs)
    (runtime : Structural.runtime b = true)
    (locals : F.locals = ((Structural.frame env b).ctx b.basicBlocks.toList).local_types)
    (arity : f.parameters.length = b.argumentCount)
    (shape : f.body = ((Structural.frame env b).plan b.basicBlocks.toList arms).body)
    : WellTyped F src f inputs := by
  simp only [Structural.runtime,Bool.and_eq_true,decide_eq_true_eq] at runtime
  have size : b.argumentCount < b.locals.size := runtime.1.1.1.2
  have positive : 0 < b.basicBlocks.toList.length := by
    rw [Array.length_toList]
    by_cases lt : 0 < b.basicBlocks.size
    · exact lt
    have first := runtime.1.1.2
    rw [Array.getElem?_eq_none (by omega)] at first
    contradiction
  obtain ⟨zero,types,layouts,matched,rows⟩ := typed
  exact .stack matched (layouts.program size locals arity shape positive zero rows)

end Rust
