-- Local: Discharge value-flow obligations over the actual projected graph.
module

public import Rust.Proofs.Coverage.Values
public import Rust.Proofs.BorrowSafety.Places
public import Rust.Logic.Typing.Function
public import Rust.Proofs.Compatibility.Transfers.Moves
public import Rust.Proofs.Typing.Function

@[expose] public section
namespace Rust.Coverage
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow
open Rattle.Language (Function local_types)
open Rust.Transfers

/-- Select a walk by successor indices. Stopping at any block boundary is
    allowed, exactly as in Walk. Missing rows and out-of-range choices fail. -/
def follow (rows : Graph Event) (b : Nat) : List Nat → Option (List Event)
  | [] => (rows b).map Prod.fst
  | k :: ks => do
      let (xs,next) ← rows b
      let j ← next[k]?
      return xs ++ (← follow rows j ks)

theorem follow_walk {rows : Graph Event} {b : Nat} {ks : List Nat} {xs}
    (ok : follow rows b ks = some xs)
    : Walk rows b xs := by
  induction ks generalizing b xs with
  | nil =>
      obtain ⟨⟨ys,next⟩,row,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact .stop row
  | cons k ks ih =>
      cases h : rows b with
      | none => simp [follow,h] at ok
      | some row =>
          obtain ⟨ys,next⟩ := row
          cases j : next[k]? with
          | none => simp [follow,h,j] at ok
          | some dest =>
              cases e : follow rows dest ks <;> simp [follow,h,j,e] at ok
              subst xs
              exact .edge h (List.mem_of_getElem? j) (ih e)

variable {s : Source} {f : Function}

/-- A transfer derivation and a computed source walk suffice for typing.
    Each access, including to compiler temporaries, must match in order. -/
theorem typedWalk {D} {F : Rattle.Sep.Statements.Frame D} {traces : Traces}
    (ks : List Nat) (body : TypedTransfers F f.body traces)
    (same
      : (follow (s.accesses f) 0 ks).any
          fun raw =>
            (List.range (local_types f).length).all (fun i => onLocal i raw == traces i))
    : Rust.WellTyped F s f .values := by
  cases h : follow (s.accesses f) 0 ks with
  | none => simp [h] at same
  | some xs =>
      refine .transfers body ⟨xs,follow_walk h,?_⟩
      simpa [h,List.all_eq_true] using same

/-- Check a postcondition at every finite block boundary. Running out of
    fuel leaves an obligation, so a cycle cannot pass by truncation. -/
def allPaths (rows : Graph Event) (P : List Event → Prop) : Nat → Nat → List Event → Prop
  | 0,_,_ => False
  | n + 1,b,prior =>
      (rows b).elim False
        fun (xs,next) =>
          P (prior ++ xs) ∧ ∀ j ∈ next, allPaths rows P n j (prior ++ xs)

theorem allPaths_walk {rows : Graph Event} {P : List Event → Prop}
    {n b prior xs} (ok : allPaths rows P n b prior) (walk : Walk rows b xs)
    : P (prior ++ xs) := by
  induction walk generalizing n prior with
  | stop row =>
      cases n <;> simp [allPaths,row] at ok
      exact ok.1
  | edge row mem _ ih =>
      cases n <;> simp only [allPaths,row,Option.elim] at ok
      rw [← List.append_assoc]
      exact ih (ok.2 _ mem)

def accepts (s : Source) (f : Function) (xs : List Event) :=
  ∀ i ∈ List.range (local_types f).length,
    AcceptsFrom (s.permissions i) (decide (i < f.parameters.length)) (onLocal i xs)

theorem borrowPaths (fuel : Nat) (shape : ValueGraph s f)
    (ok : allPaths (s.accesses f) (accepts s f) fuel 0 [])
    : Rust.BorrowSafe s f := by
  apply (graph_characterization s f shape).mpr
  intro xs walk i lt
  exact (trace_characterization _ _ _).mp
    (allPaths_walk ok walk i (List.mem_range.mpr lt))

/-- A single bad walk rules out every placement of loan ends for a value body. -/
theorem rejectWalk (ks : List Nat) (i : Nat) (shape : ValueGraph s f)
    (bound : i < (local_types f).length)
    (bad
      : (follow (s.accesses f) 0 ks).elim False
          fun xs =>
            ¬ AcceptsFrom (s.permissions i) (decide (i < f.parameters.length))
                (onLocal i xs))
    : ¬ Rust.BorrowSafe s f := by
  cases h : follow (s.accesses f) 0 ks with
  | none => simp [h] at bad
  | some xs =>
      rw [h] at bad
      exact fun safe => bad ((trace_characterization _ _ _).mpr
        ((graph_characterization s f shape).mp safe xs (follow_walk h) i bound))

/-- The live set is a finite over-approximation. Dead rows may be omitted. -/
def valueRows (s : Source) (f : Function) (live : List Nat) : Bool :=
  live.contains 0
  && live.all
      fun b =>
        (s.accesses f b).any
          fun (xs,next) =>
            s.routes b == some []
            && next.all live.contains
            && decide (next = [] ∧ s.returnsAt b = true → s.contains f.parameters.length [] = false)
            && xs.all
                fun e =>
                  decide
                    (e.1 < (local_types f).length
                      ∧ s.contains e.1 e.2.path = false
                      ∧ inputPath s f e.1 (e.2.action == .write) [] e.2.path = true
                      ∧ (e.2.action = .copy
                          ∨ (e.2.action = .move ∧ e.2.path.contains .behind = false)
                          ∨ e.2.action = .write
                          ∨ e.2.action = .inspect
                          ∨ e.2 = ⟨[],.deinit⟩))

theorem valueRows_sound (live : List Nat) (ok : valueRows s f live) : ValueGraph s f := by
  simp only [valueRows,Bool.and_eq_true,List.contains_iff_mem,
    List.all_eq_true] at ok
  refine ⟨(· ∈ live),ok.1,?_⟩
  intro i hi
  have row := ok.2 i hi
  cases h : s.accesses f i with
  | none => simp [h] at row
  | some pair =>
      obtain ⟨xs,next⟩ := pair
      refine ⟨xs,next,rfl,?_⟩
      simp only [h,Option.any,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
        List.contains_iff_mem,decide_eq_true_eq] at row
      exact ⟨row.1.1.1,row.1.1.2,row.2,row.1.2⟩

structure AccessMode where
  copyable : Bool
  writable : Bool
  exclusive : Rattle.Typing.Key → Bool := fun _ => false
  take : Bool := false

instance : Coe (Bool × Bool) AccessMode where
  coe x := {copyable := x.1, writable := x.2}

abbrev Modes := Nat → Path → AccessMode

def AccessMode.lend (mode : AccessMode) (k : Rattle.Typing.Key) :=
  mode.writable || mode.exclusive k

def permissions (p : Modes) (i : Nat) (q : Path) : Permissions :=
  ⟨(p i q).copyable = true,⟨(p i q).writable = true, fun k => (p i q).lend k = true,
    fun _ h => by simp [AccessMode.lend,h],(p i q).take⟩⟩

def noReuse (moved : List Path) : List Use → Bool
  | [] => true
  | ⟨[],.write⟩ :: xs => noReuse [] xs
  | ⟨p,.copy⟩ :: xs =>
      moved.all (fun q => decide (¬ q <+: p ∧ ¬ p <+: q)) && noReuse moved xs
  | ⟨p,.move⟩ :: xs =>
      moved.all (fun q => decide (¬ q <+: p ∧ ¬ p <+: q)) && noReuse (p :: moved) xs
  | _ => false

theorem noReuse_iff (moved : List Path) (xs : List Use)
    : noReuse moved xs = true ↔ NoReuse moved xs := by
  induction xs generalizing moved with
  | nil => simp [noReuse,NoReuse]
  | cons u xs ih =>
      obtain ⟨p,a⟩ := u
      cases a <;> cases p <;> simp [noReuse,NoReuse,List.all_eq_true,ih]

def transferUses (xs : List Use) : Bool :=
  xs.all fun u => decide (u.action = .copy ∨ u.action = .move ∨ u = ⟨[],.write⟩)

def checkUses (p : Modes) (i : Nat) (init : Bool) (xs : List Use) : Bool :=
  (fromEntry init xs).isSome
  && noReuse [] xs
  && ((fromEntry init xs).getD xs).all
      fun u =>
        match u.action with
        | .copy => (p i u.path).1
        | .move => decide (Rattle.Typing.Side.behind ∉ u.path) || ((p i u.path).take && (p i u.path).writable)
        | .write | .destroy => (p i u.path).writable
        | .lend k | .retain k => (p i u.path).lend k
        | _ => true

theorem checkUses_iff (p : Modes) (i : Nat) (init : Bool) (xs : List Use)
    (shape : transferUses xs)
    : checkUses p i init xs = true ↔ AcceptsFrom (permissions p i) init xs := by
  simp [transferUses] at shape
  have valid : ∀ u ∈ xs, Transfer u := by simpa [Transfer,ReadMode,or_assoc] using shape
  rw [transfer_conditions xs valid,checkUses,Bool.and_eq_true,Bool.and_eq_true,
    noReuse_iff,List.all_eq_true,Permitted,and_right_comm]
  simp only [and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  apply forall_congr'
  rintro ⟨q,a⟩
  cases a <;> simp [Typed,Authorized,permissions]

/-- Reads and writes preserve availability at every path when the local
    starts initialized and no intervening move or loan occurs. -/
def stableUses (p : Modes) (i : Nat) (xs : List Use) : Bool :=
  xs.all
    fun u =>
      match u.action with
      | .inspect => true
      | .copy => (p i u.path).1
      | .write => (p i u.path).2
      | _ => false

theorem stableUses_sound (p : Modes) (i : Nat) (xs : List Use) (ok : stableUses p i xs)
    : Places.Accepts (permissions p i) (fun _ => available) xs := by
  induction xs with
  | nil => trivial
  | cons u xs ih =>
      obtain ⟨q,a⟩ := u
      simp only [stableUses,List.all_cons,Bool.and_eq_true] at ok
      refine ⟨?_,initial_allowed _,?_⟩
      · cases a <;> simp_all [Typed,Authorized,permissions]
      · have same : advance (fun _ => available) ⟨q,a⟩ = fun _ => available := by
          funext k
          cases a <;> simp_all [advance]
        rw [same]
        exact ih ok.2

def localCheck (p : Modes) (i : Nat) (init : Bool) (xs : List Use) :=
  (transferUses xs && checkUses p i init xs) || (fromEntry init xs).any (stableUses p i)

theorem localCheck_sound {p : Modes} {i : Nat} {init : Bool} {xs : List Use}
    (ok : localCheck p i init xs)
    : AcceptsFrom (permissions p i) init xs := by
  simp only [localCheck,Bool.or_eq_true,Bool.and_eq_true] at ok
  rcases ok with ⟨shape,h⟩ | h
  · exact (checkUses_iff _ _ _ _ shape).mp h
  · unfold AcceptsFrom
    cases e : fromEntry init xs with
    | none => simp [e] at h
    | some ys =>
        rw [e] at h
        exact stableUses_sound p i ys h

def checkPaths (rows : Graph Event) (p : Modes) (arity slots : Nat)
    : Nat → Nat → List Event → Bool
  | 0,_,_ => false
  | n + 1,b,prior =>
      (rows b).any
        fun (xs,next) =>
          let raw := prior ++ xs
          (List.range slots).all
            (fun i =>
              let ys := onLocal i raw
              localCheck p i (decide (i < arity)) ys)
          && next.all fun j => checkPaths rows p arity slots n j raw

theorem checkPaths_sound (p : Modes) (perms : s.permissions = permissions p) {n b prior}
    (ok
      : checkPaths (s.accesses f) p f.parameters.length (local_types f).length n b prior)
    : allPaths (s.accesses f) (accepts s f) n b prior := by
  induction n generalizing b prior with
  | zero => simp [checkPaths] at ok
  | succ n ih =>
      cases h : s.accesses f b with
      | none => simp [checkPaths,h] at ok
      | some pair =>
          obtain ⟨xs,next⟩ := pair
          simp only [checkPaths,h,Option.any,Bool.and_eq_true,List.all_eq_true] at ok
          simp only [allPaths,h,Option.elim]
          refine ⟨?_,fun j mem => ih (ok.2 j mem)⟩
          intro i mem
          rw [perms]
          exact localCheck_sound (ok.1 i mem)

theorem checkedPaths (live : List Nat) (fuel : Nat) (p : Modes)
    (perms : s.permissions = permissions p) (shape : valueRows s f live)
    (ok
      : checkPaths (s.accesses f) p f.parameters.length (local_types f).length fuel 0 [])
    : Rust.BorrowSafe s f :=
  borrowPaths fuel (valueRows_sound live shape) (checkPaths_sound p perms ok)

/-- A negative certificate needs an actual path and a failed necessary
    condition. Unsupported events and exhausted fuel never imply rejection. -/
theorem rejectedPath (live ks : List Nat) (i : Nat) (p : Modes)
    (perms : s.permissions = permissions p) (shape : valueRows s f live)
    (bound : i < (local_types f).length)
    (fail
      : (follow (s.accesses f) 0 ks).any
          fun xs =>
            let ys := onLocal i xs
            transferUses ys && !checkUses p i (decide (i < f.parameters.length)) ys)
    : ¬ Rust.BorrowSafe s f := by
  apply rejectWalk ks i (valueRows_sound live shape) bound
  cases h : follow (s.accesses f) 0 ks with
  | none => simp [h] at fail
  | some xs =>
      simp only [h,Option.any,Bool.and_eq_true,Bool.not_eq_true'] at fail
      simp only [Option.elim,perms,← checkUses_iff _ _ _ _ fail.1,fail.2]
      decide

end Rust.Coverage

macro "rust_reject" live:term:arg ks:term:arg i:term:arg modes:term:arg : tactic =>
  `(tactic| exact Rust.Coverage.rejectedPath $live $ks $i $modes rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel))
