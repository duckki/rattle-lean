-- Local: Regression proofs for the Rust adaptation of Rattle.
import Checks.RustJudgmentScan
import Checks.RustTranslation
import Checks.RustEntry

open Rust.Translation.Projection (paths)

namespace Tests.Rust.Coverage

open Rust.Borrow (Permissions)
open Rust.Borrow.Places
open _root_.Rust.Coverage

example : scalarSpill (.float .binary32) := by decide +kernel
example : scalarSpill (.float .binary64) := by decide +kernel
example : scalarSpill (.maybe_nan .binary32) = false := by decide +kernel

section
open Rattle.Language

private def decls := Linked.declarations ⟨none,⟨8⟩,none,[],[],[]⟩
private def boolNiche (tag : Nat) : Shape :=
  ⟨1,1,true,[[],[⟨0,bool_layout decls.target⟩]],⟨0,1⟩,[some tag,none],some 1,no_niche⟩

-- The other variant may use byte 2, but neither valid Boolean byte.
example : selects decls (boolNiche 2) 1 1 (.scalar .bool) 0 := by decide +kernel
example : !selects decls (boolNiche 1) 1 1 (.scalar .bool) 0 := by decide +kernel
example : !selects decls (boolNiche 0) 1 1 (.scalar .bool) 0 := by decide +kernel
example : !selects decls (boolNiche 2) 1 1 (.scalar .bool) 1 := by decide +kernel

end

section
open Rust.Storage.Linear

private def stagedReads := ((start 2).readAt 0 [.behind] 2).readAt 1 [] 3

example : stagedReads.consumed [.copy 2] = [(2,0,[.behind])] ∧
    stagedReads.waiting [.copy 2] = [(3,1,[])] ∧
    stagedReads.waiting [] = stagedReads.pending := by decide +kernel

example : (Linear.operandUse true false (1,[.left]) (1,⟨[.left,.behind],.lend 2⟩)).isSome ∧
    (Linear.operandUse false false (1,[.left]) (1,⟨[.left,.behind],.lend 2⟩)).isNone ∧
    (Linear.operandUse true false (1,[.left]) (1,⟨[.left],.lend 2⟩)).isNone := by decide +kernel

private def borrowed := (start 1).point 2 ⟨0,0,.deref (.copy 0) .unit⟩

example : ((borrowed.put 1).alias 2).isSome ∧
    ((borrowed.put 0).alias 2).isNone ∧ ((borrowed.put 2).alias 2).isNone ∧
    ((borrowed.readAt 0 [] 2).alias 2).isNone := by decide +kernel

private def pair := borrowed.put 3 (borrowed.resultLinks
  (.assign 3 (.construct .unit 1 [.constant .unit 0,.copy 2])))
private def saved := pair.put 4 (pair.resultLinks (.assign 4 (.operand (.copy 3))))
private def getField (q : Rust.Storage.Linear.State) (tag field : Nat) :=
  (q.put 5 (q.resultLinks (.assign 5 (.extract (.copy 4) tag field)))).alias 5

-- The equality follows a matching variant and index across register
-- copies. Overwriting the base kills it even inside a copied product.
example : (getField saved 1 1).isSome ∧
    (getField saved 0 1).isNone ∧ (getField saved 1 0).isNone ∧
    (getField (saved.put 2) 1 1).isSome ∧
    (getField (saved.put 0) 1 1).isNone ∧
    (getField (saved.put 4) 1 1).isNone := by decide +kernel

private def coversTags (q : Rust.Storage.Linear.State) :=
  (Linear.selected (P := fun _ _ => True)
    (fun _ b => match b with | .skip => some ⟨trivial⟩ | _ => none)
    q 0 (.arm [0,1] .skip (.otherwise (.seq .unreachable .skip)))).isSome

-- The default arm fails unless all possible inputs select a checked case.
example : coversTags ((start 1).note 0 (some (indices 2))) ∧
    !coversTags ((start 1).note 0 (some (indices 3))) ∧
    !coversTags (start 1) ∧
    !coversTags (((start 1).note 0 (some (indices 2))).put 0) := by decide +kernel
end

-- Checked against fresh output from rustc in make rust-check.
def discard : Rust.MIR.Function :=
  ⟨
    "discard",
    1,
    #[.unit, .param 0],
    ⟨
      .Runtime .Optimized,
      1,
      none,
      #[0, 1],
      #[
        ⟨#[], ⟨⟨⟨0⟩, 0⟩, .Drop ⟨1, #[]⟩ 1 .Continue false none⟩, false⟩,
        ⟨#[], ⟨⟨⟨0⟩, 0⟩, .Return⟩, false⟩
      ]
    ⟩,
    #[]
  ⟩

-- A whole type parameter has its own drop witness. An aggregate needs
-- synthesized glue, even when its fields have the same parameter type.
theorem generic_drop : (Translation.result discard).isSome = true := by decide +kernel

def discardPair : Rust.MIR.Function :=
  {
    discard with
      name := "discard_pair"
      types := #[.unit,.param 0,.aggregate (.tuple 2) [1,1]]
      body := {discard.body with locals := #[0,2]}
  }

theorem pair_drop : (Translation.result discardPair).isSome = true := by decide +kernel
section Drop
open Rust.Borrow.Flow _root_.Rust.Translation

def dropSource (mir : Rust.MIR.Function) :=
  borrowSource #[mir] 0 (fun _ _ => ⟨False,False⟩) (fun _ => False)

private def blocks : Graph Step
  | 0 => some ([.read 0 [] true],[1])
  | 1 => some ([],[])
  | _ => none

-- The source consumes the tuple once. The generated glue is responsible
-- for the calls on its fields. Neither requires Copy or a mutable binding.
theorem discard_pair_safe
    : ∃ f,
        Translation.result discardPair = some f
        ∧ Rust.BorrowSafe (dropSource discardPair) f := by
  let f := (Translation.result discardPair).get pair_drop
  have arity : f.parameters.length = 1 := by decide +kernel
  refine ⟨
    f,(Option.some_get pair_drop).symm,
    blocks,
    linear_checks (xs := [.read 0 [] true]) ?_ ?_ ?_ ?_
  ⟩
  · refine ⟨fun i => i = 0 ∨ i = 1,.inl rfl,?_⟩
    rintro _ (rfl | rfl)
    · refine ⟨[.read 0 [] true],[1],rfl,by decide +kernel,by simp,?_,by simp,rfl,by simp⟩
      intro i u h
      simp [Step.events] at h
      rw [h.1]
      decide +kernel
    · exact ⟨[],[],rfl,by decide +kernel,by simp,by simp,by simp,rfl,by rw [arity]; intro _ h; contradiction⟩
  · exact ⟨⟨rfl,trivial⟩,trivial⟩
  · intro i _
    rw [arity]
    match i with
    | 0 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | _ + 1 => trivial
  · intro xs path
    cases path with
    | stop get sub => cases get; exact sub
    | edge get mem rest =>
        cases get
        obtain rfl := List.mem_singleton.mp mem
        cases rest with
        | stop get sub =>
            cases get
            obtain rfl := List.prefix_nil.mp sub
            exact List.prefix_refl _
        | edge get mem => cases get; contradiction

end Drop

-- The Copy bound on pair<T> justifies any number of copies of the
-- argument itself. It gives no permission to copy through a reference.
def copyPermissions (i : Nat) (q : Path) : Permissions := ⟨i = 0 ∧ q = [],False⟩

private theorem copies_clear {xs : List Use} (copies : ∀ u ∈ xs, u.action = .copy)
    : ¬ Conflict xs := by
  rintro ⟨pre,u,rest,rfl,q,_,bad⟩
  have read := copies u (by simp)
  have prior {a} (h : Outstanding pre q a) : a = .copy := by
    obtain ⟨before,v,gap,rfl,mark,_⟩ := h
    simpa [copies v (by simp)] using mark.1.symm
  rcases bad with ⟨_,m | ⟨_,l⟩⟩ | ⟨w,_⟩
  · cases prior m
  · cases prior l
  · simp [WritesPlace,read] at w

theorem copy_coverage {accepted : Rust.MIR.Function → Prop}
    (shape : ∀ src, accepted src → Entry.shape src = some (1,2 + 8,none))
    (reads
      : ∀ src,
          accepted src
          → ∃ traces,
              paths src none 0 = some traces
              ∧ traces ≠ []
              ∧ ∀ xs ∈ traces, ∀ u ∈ xs, u = ⟨[],.copy⟩)
    (ret : ∀ src, accepted src → paths src none 1 = some [[⟨[],.write⟩,⟨[],.move⟩]])
    : PerLocalCoverage accepted (fun src => (Entry.lowered src).map Prod.fst)
        (fun src => Entry.evidence src (fun _ => id)) (fun _ => copyPermissions) := by
  apply per_local_coverage_of_traces
  · intro src ok
    obtain ⟨_,code,_⟩ := Option.map_eq_some_iff.mp (shape src ok)
    simp [code]
  intro src f ok lowered i bound
  obtain ⟨⟨g,pc⟩,code,eq⟩ := Option.map_eq_some_iff.mp (shape src ok)
  simp at eq
  obtain ⟨args,count,rfl⟩ := eq
  simp [code] at lowered
  subst f
  rw [args]
  simp only [Entry.evidence_at code count]
  by_cases active : i < 2
  case neg =>
    simp only [ite_eq_right active]
    refine ⟨⟨_,rfl⟩,?_⟩
    rintro _ rfl
    exact (trace_characterization _ _ _).mp (by cases decide (i < 1) <;> trivial)
  simp only [ite_eq_left active]
  obtain ⟨traces,raw,ne,copies⟩ := reads src ok
  have cases2 : i = 0 ∨ i = 1 := by omega
  rcases cases2 with rfl|rfl
  · simp [raw]
    refine ⟨List.exists_mem_of_ne_nil _ ne,?_⟩
    intro xs hx
    refine ⟨xs,rfl,?_,copies_clear (fun u hu => by rw [copies xs hx u hu])⟩
    intro u hu
    simp [Typed,copies xs hx u hu,Rust.Borrow.Authorized,copyPermissions]
  · simp [ret src ok]
    exact (trace_characterization _ false _).mp
      ⟨⟨trivial,by simp⟩,initial_allowed _,trivial⟩

-- Even a successful translation can fail with a fixed correspondence.
-- On split, using the optimized Copy operand literally would require a
-- mutable reference to implement Copy. The source supplies a move instead.
theorem raw_copy_refutes (src : Rust.MIR.Function)
    (size : Entry.shape src = some (1,4 + 8,none))
    (raw : paths src none 2 = some [[⟨[],.write⟩,⟨[],.copy⟩]])
    : ¬ Covered ((Entry.lowered src).map Prod.fst)
          (Entry.evidence src (fun _ => id)) Places.splitPermissions := by
  obtain ⟨⟨f,pc⟩,code,eq⟩ := Option.map_eq_some_iff.mp size
  simp at eq
  obtain ⟨args,count,rfl⟩ := eq
  rintro ⟨g,lower,locals⟩
  simp [code] at lower
  subst g
  have check := (locals 2 (by rw [count]; decide)).2
    [⟨[],.write⟩,⟨[],.copy⟩] ((Entry.evidence_at code count _ _ _).mpr (by simp [raw]))
  rw [args] at check
  exact check.1.1

-- The write is below the shared place, across a projection.
private def shared : Use := ⟨[.behind],.share 1⟩
private def write : Use := ⟨.behind :: field 0,.write⟩

example (p : Path → Permissions) : ¬ AcceptsFrom p true [shared,write] := by
  intro ok
  obtain ⟨ys,eq,_,clear⟩ := (trace_characterization _ _ _).mp ok
  cases eq
  apply clear
  refine ⟨[shared], write, [], rfl, write.path, .head _, .inr ?_⟩
  exact ⟨
    ⟨[],by simp,by simp⟩,
    1,
    .inr ⟨[],shared,[],rfl,⟨rfl,List.prefix_append shared.path (field 0)⟩,by simp⟩
  ⟩

end Tests.Rust.Coverage
