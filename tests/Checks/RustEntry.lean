-- Local: Regression proofs for the Rust adaptation of Rattle.
import Checks.RustPlaces
import Checks.Rust

open Rust.Coverage (Traces)
open Rust.Translation.Projection (paths)

namespace Tests.Rust.Entry
open Rust.Borrow (Permissions Describes available CanRead CanWrite Authorized)
open Rust.Borrow.Places
open Rattle.Typing

private def imm : Path → Permissions := fun _ => ⟨True, False⟩

-- Fresh storage and a moved-out value both have Rattle's moved_out marks.
-- Only the former gives an immutable binding its first assignment.
example : AcceptsFrom imm false [release 1, ⟨[], .write⟩, ⟨[], .copy⟩] :=
  ⟨⟨trivial, by simp⟩, initial_allowed _, trivial⟩

example : ¬ AcceptsFrom imm false [⟨[], .copy⟩] := fun h => h

example : ¬ AcceptsFrom imm false [⟨field 0, .write⟩] := fun h => h

example : ¬ AcceptsFrom imm false [⟨[], .write⟩, ⟨[], .write⟩] :=
  fun h => h.1.1

example : ¬ AcceptsFrom imm false [⟨[], .write⟩, ⟨[], .move⟩, ⟨[], .write⟩] :=
  fun h => h.2.2.1.1

-- Failure on one arm is enough. A different arm's write cannot initialize
-- a binding on this arm.
example (body : Rattle.Language.Body)
    : ¬ BorrowSafe (fun _ _ xs => xs = [⟨[], .write⟩, ⟨[], .copy⟩] ∨ xs = [⟨[], .copy⟩])
          body 0 imm false :=
  fun h => h.2 _ (.inr rfl)

-- Refusing a cycle or an unsupported arm must not silently remove that
-- path from the source description, even when another arm returns.
private def fork (other : Miri.MIR.TerminatorKind) : Rust.MIR.Function :=
  let info : Miri.MIR.SourceInfo := ⟨⟨0⟩, 0⟩
  let block (t : Miri.MIR.TerminatorKind) : Miri.MIR.BasicBlock := ⟨#[], ⟨info, t⟩, false⟩
  let test := block (.SwitchInt (.Copy ⟨1, #[]⟩) ⟨#[.Case 0 1], 2⟩)
  ⟨
    "fork",
    0,
    #[.unit, .bool],
    ⟨.Runtime .Optimized, 1, none, #[0, 1], #[test, block .Return, block other]⟩,
    #[]
  ⟩

example : paths (fork .Return) (some 2) 0 = some [[⟨[], .copy⟩], [⟨[], .copy⟩]] := by rfl
example : paths (fork .Return) (some 2) 1 = some [[], []] := by rfl
example : paths (fork .Return) (some 2) 3 = none := by rfl
example : paths (fork (.Goto 0 #[])) (some 2) 0 = none := by rfl
example : paths (fork (.Goto 4 #[])) (some 2) 0 = none := by rfl

example : paths (fork .Unreachable) (some 2) 0 = some [[⟨[], .copy⟩], [⟨[], .copy⟩]] := by
  rfl

-- Retain the actual dispatch register alongside the function it belongs to.
def lowered (src : Rust.MIR.Function) :=
  (Rust.TypedBody.translateWithBodies #[src]).toOption.bind
    fun (mir,m) => do
      return ((← mir.functions.head?).item, (← m.items.head?).pc)

def shape (src : Rust.MIR.Function) :=
  (lowered src).map
    fun (f, pc) =>
      (f.parameters.length, (Rattle.Language.local_types f).length, pc)

-- "restore" is source evidence for a particular fixture. Always check
-- every emitted trace against the expected raw MIR before applying it.
abbrev Restore := Nat → List Use → List Use

def evidence (src : Rust.MIR.Function) (restore : Restore) : Describes Use :=
  fun body i xs =>
    ∃ f pc,
      lowered src = some (f, pc)
      ∧ f.body = body
      ∧ if i + scratchTypes.length < (Rattle.Language.local_types f).length then
          ∃ traces, paths src pc i = some traces ∧ xs ∈ traces.map (restore i)
        else
          xs = []

-- Only the source locals and PC are used in these fixtures. The final
-- eight locals are still covered, with the empty access trace.
theorem evidence_at {src : Rust.MIR.Function} {f : Rattle.Language.Function}
    {pc : Option Nat} {n : Nat} (code : lowered src = some (f,pc))
    (size : (Rattle.Language.local_types f).length = n + 8) (restore : Restore) (i : Nat)
    (xs : List Use)
    : evidence src restore f.body i xs
      ↔ if i < n then
          ∃ ts, paths src pc i = some ts ∧ xs ∈ ts.map (restore i)
        else
          xs = [] := by
  constructor
  · rintro ⟨g,p,e,_,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (code.symm.trans e))
    simpa [size,scratchTypes] using h
  · intro h
    exact ⟨f,pc,code,rfl,by simpa [size,scratchTypes] using h⟩

private theorem covered (src : Rust.MIR.Function) {args count pc : Nat}
    (table : Nat → List (List Use)) (restore : Restore) (p : Nat → Path → Permissions)
    (size : shape src = some (args, count + 8, some pc))
    (events
      : (List.range count).map (paths src (some pc))
        = (List.range count).map (fun i => some (table i)))
    (safe
      : ∀ i,
          i < count
          → (∃ xs, xs ∈ table i)
            ∧ ∀ xs ∈ table i, AcceptsFrom (p i) (decide (i < args)) (restore i xs))
    : Rust.Coverage.Covered ((lowered src).map Prod.fst) (evidence src restore) p := by
  obtain ⟨⟨f, pc'⟩, code, h⟩ := Option.map_eq_some_iff.mp size
  simp at h
  obtain ⟨params, n, rfl⟩ := h
  refine ⟨f, by simp [code], ?_⟩
  intro i bound
  rw [params]
  simp only [BorrowSafe, Rust.Borrow.OnLocal, evidence_at code n]
  by_cases used : i < count
  · simp only [ite_eq_left used]
    have projected := List.map_inj_left.mp events i (List.mem_range.mpr used)
    obtain ⟨⟨xs, hx⟩, ok⟩ := safe i used
    refine ⟨⟨_, table i, projected, List.mem_map_of_mem hx⟩, ?_⟩
    rintro ys ⟨ts, hs, hy⟩
    rw [projected] at hs
    rw [← Option.some.inj hs] at hy
    exact List.forall_mem_map.mpr ok ys hy
  · simp only [ite_eq_right used]
    refine ⟨⟨[],rfl⟩,?_⟩
    rintro _ rfl
    cases decide (i < args) <;> trivial

-- choose<T: Copy>(c, a, b) tests c and initializes answer on both arms.
-- The first trace takes the zero case. The second takes the default.
def chooseUses : Nat → List (List Use)
  | 0 => [[⟨[], .copy⟩], [⟨[], .copy⟩]]
  | 1 => [[], [⟨[], .copy⟩]]
  | 2 => [[⟨[], .copy⟩], []]
  | 3 => List.replicate 2 [⟨[], .write⟩, ⟨[], .move⟩]
  | 4 => List.replicate 2 [⟨[], .write⟩, ⟨[], .copy⟩]
  | _ => List.replicate 2 (List.replicate 3 [⟨[], .write⟩, ⟨[], .copy⟩]).flatten

-- Only the dispatch register can be assigned more than once.
def choosePermissions (i : Nat) : Path → Permissions := fun _ => ⟨True, i = 5⟩

private theorem choose_ok (i : Nat) (small : i < 6)
    : (∃ xs, xs ∈ chooseUses i)
      ∧ ∀ xs ∈ chooseUses i, AcceptsFrom (choosePermissions i) (decide (i < 3)) xs := by
  have pos : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases pos with rfl | rfl | rfl | rfl | rfl | rfl
  <;> simp [chooseUses, List.replicate, AcceptsFrom, fromEntry, afterInitialization,
        Option.elim, Accepts, Typed, Authorized, choosePermissions, Allowed, Accessible,
        advance, available, CanRead, CanWrite]

theorem choose_covered (src : Rust.MIR.Function)
    (size : shape src = some (3, 6 + 8, some 5))
    (events
      : (List.range 6).map (paths src (some 5))
        = (List.range 6).map (fun i => some (chooseUses i)))
    : Rust.Coverage.Covered ((lowered src).map Prod.fst) (evidence src (fun _ => id))
        choosePermissions :=
  covered src chooseUses _ _ size events choose_ok

-- The first two fields may be lent at the join. The common continuation
-- can still reborrow the third one. Keys count statements across blocks.
open Tests.Rust.Places (pairRef first second)

def third : Path := .behind :: field 2
def left : List Use := [⟨second, .lend 3⟩]
def right : List Use := [⟨first, .lend 1⟩]
def suffixAt (q : Path) : List Use := [⟨q, .lend 6⟩]
def selected : List (List Use) := [left ++ suffixAt third, right ++ suffixAt third]

def joined : State :=
  join (left.foldl advance (fun _ => available))
    (right.foldl advance (fun _ => available))

theorem selected_ok
    : Accepts pairRef (fun _ => available) (left ++ suffixAt third)
      ∧ Accepts pairRef (fun _ => available) (right ++ suffixAt third) := by
  rw [branch_join]
  refine ⟨
    ⟨⟨by simp [Authorized, pairRef, second], by simp⟩, initial_allowed _, trivial⟩,
    ⟨⟨by simp [Authorized, pairRef, first], by simp⟩, initial_allowed _, trivial⟩,
    ?_
  ⟩
  rw [join_continuation]
  simp only [left, right, List.foldl_cons, List.foldl_nil]
  constructor <;> exact ⟨⟨by simp [Authorized, pairRef, third], by simp⟩,
    allowed_apart _ _ (by decide) (by decide), trivial⟩

-- Reusing the first field fails even though it is available on the left.
example : ¬ Accepts pairRef joined (suffixAt first) := by
  intro h
  have bad := ((join_continuation _ _ _ _).mp h).2.2.1.2 []
  simp [right, advance, CanWrite] at bad

-- In select the last use of each &mut temporary transfers ownership.
-- Rustc has rendered three of those uses as copies. This restoration is
-- specific to this source expression, never a rule for arbitrary copies.
def restoreSelect (i : Nat) (xs : List Use) : List Use :=
  match i, xs with
  | 3, [⟨[], .write⟩, ⟨[], .copy⟩]
  | 5, [⟨[], .write⟩, ⟨[], .copy⟩]
  | 7, [⟨[], .write⟩, ⟨[], .copy⟩] => [⟨[], .write⟩, ⟨[], .move⟩]
  | _, _ => xs

def selectUses : Nat → List (List Use)
  | 0 => selected
  | 1 => List.replicate 2 [⟨[], .copy⟩]
  | 2 | 6 => List.replicate 2 [⟨[], .write⟩, ⟨[], .move⟩]
  | 3 | 7 => List.replicate 2 [⟨[], .write⟩, ⟨[], .copy⟩]
  | 4 => [[], [⟨[], .write⟩, ⟨[], .move⟩]]
  | 5 => [[⟨[], .write⟩, ⟨[], .copy⟩], []]
  | _ => chooseUses 5

def selectPermissions (i : Nat) : Path → Permissions :=
  if i = 0 then pairRef else fun _ => ⟨i = 1 ∨ i = 8, i = 8⟩

theorem select_covered (src : Rust.MIR.Function)
    (size : shape src = some (2, 9 + 8, some 8))
    (events
      : (List.range 9).map (paths src (some 8))
        = (List.range 9).map (fun i => some (selectUses i)))
    : Rust.Coverage.Covered ((lowered src).map Prod.fst) (evidence src restoreSelect)
        selectPermissions := by
  apply covered src selectUses _ _ size events
  intro i small
  have pos : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases pos with rfl | others
  · refine ⟨⟨_, List.mem_cons_self⟩, ?_⟩
    intro xs hx
    simp [selectUses, selected] at hx
    rcases hx with rfl | rfl
    · exact selected_ok.1
    · exact selected_ok.2
  rcases others with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [selectUses, restoreSelect, chooseUses, List.replicate, AcceptsFrom, fromEntry,
      afterInitialization, Option.elim, Accepts, Typed, Authorized, selectPermissions,
      Allowed, Accessible, advance, available, CanRead, CanWrite]

section Control
open Rattle Rattle.Checker Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rattle.Ownership Rattle.Assertions Rust.Transfers

private def take (n : Nat) : Body :=
  .assign 4 (.operand (.copy n)) ⨾ Expected.jump 5 3 ⨾ .skip

private def forkBody : Body :=
  .cond (.copy 0) (Expected.jump 5 1 ⨾ .skip) (Expected.jump 5 2 ⨾ .skip) ⨾ .skip

private def continuation : Body :=
  .assign 3 (.operand (.copy 4)) ⨾ .return (.copy 3) ⨾ .skip

private def arms : Arms :=
  .arm [0] forkBody
    (.arm [1] (take 1)
      (.arm [2] (take 2) (.arm [3] continuation (.otherwise (.unreachable ⨾ .skip)))))

private def chooseFn : Language.Function :=
  ⟨
    ⟨1,[.type_term .bool,.type_term (.int .u32)]⟩,[.bool,.generic 0,.generic 0],
    .generic 0,[.generic 0,.generic 0,.int .u32] ++ scratchTypes,
    Expected.cfg 5 [forkBody,take 1,take 2,continuation]
  ⟩

private def finishTrace : Traces :=
  before (some (4,⟨[],.copy⟩))
    (before (some (3,⟨[],.write⟩)) (before (some (3,⟨[],.move⟩)) (fun _ => [])))

private def takeTraces (i : Nat) :=
  dispatchTraces 5
    ((dispatchTraces 5 [finishTrace]).map
      fun x =>
        before (some (i,⟨[],.copy⟩)) (before (some (4,⟨[],.write⟩)) x))

private def both :=
  dispatchTraces 5 ((takeTraces 2 ++ takeTraces 1).map (before (some (0,⟨[],.copy⟩))))

variable {D : Declarations} {R : Resources.{0}} {S : Setting R} {Z : Scene D S}
  {laws : HolderLaws Z} {s : Checker.State} {around : Around}
  {goal : Ends → Models → Prop}

private theorem chooseRoutes (entry : Entry laws s around goal chooseFn)
    : Routes Z.typing.frame 5 arms (toBlock 5 0 ⨾ .skip) both := by
  let F := Z.typing.frame
  have slot : local_type F 5 = some (.scalar (.int .u32)) := by
    unfold local_type F
    rw [entry.locals]
    rfl
  have flag : local_type F 0 = some (.scalar .bool) := by
    unfold local_type F
    rw [entry.locals]
    rfl
  have generic (i : Nat) (h : i ∈ [1,2,3,4]) : local_type F i = some F.result := by
    unfold local_type F
    rw [entry.locals]
    simp at h
    rcases h with rfl | rfl | rfl | rfl <;> exact entry.result
  have finish : Routes F 5 arms continuation [finishTrace] :=
    .finish (.assign (generic 3 (by decide)) (.read (generic 4 (by decide)) (.inl rfl))
      (.ret (.read (generic 3 (by decide)) (.inr rfl))))
  have last : TargetBlock F 5 arms 3 continuation :=
    ⟨slot,.int .u32 (.pos 3),3,rfl,⟨rfl,_,rfl⟩,rfl,rfl⟩
  have arm (i) (h : i = 1 ∨ i = 2) :
      Routes F 5 arms (toBlock 5 i ⨾ .skip) (takeTraces i) := by
    have target : TargetBlock F 5 arms i (take i) := by
      rcases h with rfl | rfl
      · exact ⟨slot,.int .u32 (.pos 1),1,rfl,⟨rfl,_,rfl⟩,rfl,rfl⟩
      · exact ⟨slot,.int .u32 (.pos 2),2,rfl,⟨rfl,_,rfl⟩,rfl,rfl⟩
    exact .jump target (.assign (generic 4 (by decide))
      (.read (generic i (by rcases h with rfl | rfl <;> decide)) (.inl rfl)) (.jump last finish))
  have first : TargetBlock F 5 arms 0 forkBody :=
    ⟨slot,.int .u32 (.pos 0),0,rfl,⟨rfl,_,rfl⟩,rfl,rfl⟩
  exact .jump first
    (.branch (.read flag (.inl rfl)) (arm 1 (.inl rfl)) (arm 2 (.inr rfl)))

def VerifiedChoose (src : Rust.MIR.Function) :=
  lowered src = some (chooseFn,some 5)
  ∧ ∀ {D : Declarations} {R : Resources.{0}} {S : Setting R} {Z : Scene D S}
      {laws : HolderLaws Z} {s : Checker.State} {around : Around}
      {goal : Ends → Models → Prop},
      Entry laws s around goal chooseFn
      → Safe laws s around goal
          (.about .to_go_on (.before_body chooseFn.body .in_function))

theorem verified_choose (src : Rust.MIR.Function)
    (code : lowered src = some (chooseFn,some 5))
    (events
      : (List.range 6).map (paths src (some 5))
        = (List.range 6).map (fun i => some (chooseUses i)))
    : VerifiedChoose src := by
  refine ⟨code,?_⟩
  intro D R S Z laws s around goal entry
  have size : shape src = some (3,6 + 8,some 5) := by unfold shape; rw [code]; rfl
  have cov := choose_covered src size events
  rw [code] at cov
  refine branch_safety entry rfl (chooseRoutes entry) ?_ cov
  intro x hx i hi
  rw [evidence_at (n := 6) code rfl]
  split
  next active =>
    have table := List.map_inj_left.mp events i (List.mem_range.mpr active)
    refine ⟨_,table,?_⟩
    have exactPaths : both.map (fun t => t i) = chooseUses i := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [← exactPaths]
    exact List.mem_map_of_mem (List.mem_map_of_mem hx)
  next inactive =>
    have quiet : both.map (fun t => t i) = [[],[]] := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt inactive)
      rw [Nat.add_comm]
      rfl
    have mem := List.mem_map_of_mem (f := fun t : Traces => t i) hx
    simpa [quiet] using mem

end Control
end Tests.Rust.Entry
