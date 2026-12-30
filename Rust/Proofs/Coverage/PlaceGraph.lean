-- Local: Finite observations of partial moves and loans at graph joins.
module

public import Rust.Proofs.Coverage.PlaceChecks
public import Rust.Proofs.BorrowSafety.Join
public import Rust.Logic.BorrowSafety.Regions

@[expose] public section
namespace Rust.Coverage.FlowCheck
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow
open Rattle.Language (Local)
open Rattle.Typing (Side)

deriving instance DecidableEq for Facts

/-- A proposed set of future place users at each program point.
    The search tree is untrusted. Its lookup function determines the
    invariant, including the empty mask at missing entries. -/
inductive Future where
  | empty
  | node (pc mask : Nat) (left right : Future)

def Future.get (pc : Nat) : Future → Nat
  | .empty => 0
  | .node j mask left right =>
    if pc == j then mask else if pc < j then left.get pc else right.get pc

/-- The local check consults a bucket of paths instead of comparing
    the event with every other local. At joins each demanded local
    must agree on all its named paths. -/
structure Names where
  slots : List Slot
  select : Local → List Slot
  mem : ∀ i p, (i,p) ∈ select i ↔ (i,p) ∈ slots
  live : List (Nat × List Local) := []
  future : Option Future := none

namespace Names

/-- With no proposal, every place must agree at a join. -/
def watches (names : Names) (pc : Nat) (i : Local) : Bool :=
  match names.future with
  | none => true
  | some tree => (tree.get pc).testBit i

/-- Every event (including a write or a loan end) demands its local.
    Propagate the entire demand of each successor, even on back edges. -/
def sufficient (names : Names) (pc : Nat) (es : List Event) (next : List Nat) : Bool :=
  match names.future with
  | none => true
  | some tree =>
    let current := tree.get pc
    es.all (fun e => current.testBit e.1) &&
    next.all fun j => let need := tree.get j; (current &&& need) == need

theorem unused {names : Names} {pc es next i}
    (ok : names.sufficient pc es next) (dead : ¬ names.watches pc i) :
    onLocal i es = [] ∧ ∀ j ∈ next, ¬ names.watches j i := by
  cases h : names.future with
  | none => simp [watches,h] at dead
  | some tree =>
    simp only [sufficient,h,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
    simp only [watches,h] at dead ⊢
    constructor
    · have empty : es.filter (fun e => e.1 == i) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e hit eq
        exact dead (beq_iff_eq.mp eq ▸ ok.1 e hit)
      simp [onLocal,empty]
    · intro j edge used
      have eq := congrArg (fun x : Nat => x.testBit i) (ok.2 j edge)
      simp [used,dead] at eq

inductive Buckets where
  | leaf (slots : List Slot)
  | split (bit : Nat) (left right : Buckets)

/-- Count a path at joins only when lookup of its local reaches the
    leaf that advertises it. This applies to arbitrary supplied trees.
    Every event still has to find its path in the selected leaf. -/
def Buckets.slots : Buckets → List Slot
  | .leaf xs => xs
  | .split bit left right =>
    left.slots.filter (fun x => !x.1.testBit bit) ++
      right.slots.filter (fun x => x.1.testBit bit)

def Buckets.select (i : Local) : Buckets → List Slot
  | .leaf xs => xs
  | .split bit left right => if i.testBit bit then right.select i else left.select i

def divide (bit : Nat) : Nat → List Slot → Buckets
  | 0,xs => .leaf xs.eraseDups
  | _+1,[] => .leaf []
  | depth+1,x :: xs =>
    let items := x :: xs
    .split bit (divide (bit+1) depth (items.filter fun p => !p.1.testBit bit))
      (divide (bit+1) depth (items.filter fun p => p.1.testBit bit))

theorem Buckets.mem (tree : Buckets) (i : Local) (p : Path) :
    (i,p) ∈ tree.select i ↔ (i,p) ∈ tree.slots := by
  induction tree with
  | leaf => rfl
  | split bit left right l r =>
    cases h : i.testBit bit <;> simp [select,slots,h,l,r]

def ofBuckets (tree : Buckets) : Names :=
  ⟨tree.slots,fun i => tree.select i,tree.mem,[],none⟩

theorem divide_select (bit depth : Nat) (xs : List Slot) (i : Local) (p : Path) :
    (i,p) ∈ (divide bit depth xs).select i ↔ (i,p) ∈ xs := by
  induction depth generalizing bit xs with
  | zero => simp [divide,Buckets.select]
  | succ n ih =>
    cases xs with
    | nil => simp [divide,Buckets.select]
    | cons x xs =>
      simp only [divide,Buckets.select]
      cases h : i.testBit bit <;>
        simp only [Bool.false_eq_true,ite_false,ite_true,ih,List.mem_filter,h] <;> simp

theorem divide_slots (bit depth : Nat) (xs : List Slot) (s : Slot) :
    s ∈ (divide bit depth xs).slots ↔ s ∈ xs :=
  ((divide bit depth xs).mem s.1 s.2).symm.trans (divide_select bit depth xs s.1 s.2)

/-- The depth affects search time only. Colliding keys are compared
    inside their leaf, including keys above the chosen bit width. -/
def index (xs : List Slot) (depth := 10) : Names :=
  ofBuckets (divide 0 depth xs)

end Names

abbrev Store := Local → Option State

def observe (st : Store) (slot : Slot) := (st slot.1).map (· slot.2)

/-- Agreement on one local covers all of its paths. Different locals
    can use different witnesses at a join. -/
def Agree (names : Names) (i : Local) (st expected : Store) :=
  ∀ q, (i,q) ∈ names.slots → observe st (i,q) = observe expected (i,q)

def same (names : Names) (i : Local) (st expected : Store) :=
  (names.select i).all fun (j,q) =>
    i != j || decide (observe st (i,q) = observe expected (i,q))

theorem same_sound {names i st expected} (h : same names i st expected) :
    Agree names i st expected := by
  intro q mem
  simpa using List.all_eq_true.mp h (i,q) ((names.mem _ _).mpr mem)

theorem Agree.trans {names i a b c} (u : Agree names i a b) (v : Agree names i b c) :
    Agree names i a c := fun k m => (u k m).trans (v k m)

/-- All earlier path names have been accounted for. The history is only
    used in the proof. The graph check stores observations, not a bound
    on the number of iterations. -/
def Named (names : Names) (st : Store) :=
  ∀ i s, st i = some s → ∃ prior : List Use,
    prior.foldl advance (fun _ => available) = s ∧ ∀ u ∈ prior, (i,u.path) ∈ names.slots

def entry (arity : Nat) : Store := fun i => atEntry (decide (i < arity))

theorem entry_named (names arity) : Named names (entry arity) := by
  intro i s h
  simp [entry,atEntry] at h
  exact ⟨[],h.2,by simp⟩

def put (st : Store) (e : Event) : Store := fun i =>
  if i = e.1 then afterUse (st i) e.2 else st i

theorem Named.after {names st e} (h : Named names st) (mem : (e.1,e.2.path) ∈ names.slots) :
    Named names (put st e) := by
  intro i s eq
  by_cases id : i = e.1
  · subst i
    simp only [put,ite_true] at eq
    cases old : st e.1 with
    | some a =>
      obtain ⟨xs,rfl,seen⟩ := h _ _ old
      rw [old,afterUse] at eq
      exact ⟨xs ++ [e.2],by simpa using Option.some.inj eq,by
        intro u hu
        rcases List.mem_append.mp hu with hx | hx
        · exact seen u hx
        · exact (List.mem_singleton.mp hx).symm ▸ mem⟩
    | none =>
      rw [old] at eq
      refine ⟨[],?_,by simp⟩
      generalize e.2 = u at eq
      obtain ⟨p,a⟩ := u
      cases a <;> cases p <;> simp [afterUse] at eq
      exact eq
  · exact h i s (by simpa [put,id] using eq)

theorem Agree.after {names i st expected} (h : Agree names i st expected) (e : Event) :
    Agree names i (put st e) (put expected e) := by
  intro path mem
  have eq := h path mem
  simp only [observe,put] at eq ⊢
  split
  · cases x : st i <;> cases y : expected i <;> simp [x,y] at eq
    · rfl
    · generalize e.2 = u
      obtain ⟨p,a⟩ := u
      cases a <;> simp [afterUse,advance,eq]
  · exact eq

local instance (u : Use) (q : Path) : Decidable (ReadsPlace u q) := by
  unfold ReadsPlace
  cases u.action <;> infer_instance

local instance (a : Facts) : Decidable (CanRead a) := by unfold CanRead; infer_instance
local instance (a : Facts) : Decidable (CanWrite a) := by unfold CanWrite; infer_instance

def first : Use → Bool
  | ⟨[],.write⟩ | ⟨[],.deinit⟩ | ⟨_,.endLoan _⟩ => true
  | _ => false

def permits (names : Names) (p : Modes) (st : Store) (e : Event) :=
  (names.select e.1).contains (e.1,e.2.path) && match st e.1 with
  | none => first e.2
  | some s =>
    PlaceChecks.permission p e.1 e.2 && (names.select e.1).all fun (i,q) =>
      i != e.1 || decide ((ReadsPlace e.2 q → CanRead (s q)) ∧
        (PlaceChecks.writes e.2 q = true → CanWrite (s q)))

theorem permits_sound {names st expected p e} (seen : Named names st)
    (agree : Agree names e.1 st expected) (ok : permits names p expected e) :
    CheckAt (permissions p e.1) (st e.1) [e.2] ∧ Named names (put st e) := by
  obtain ⟨i,u⟩ := e
  simp only [permits,Bool.and_eq_true,List.contains_iff_mem] at ok
  rw [names.mem] at ok
  refine ⟨?_,seen.after ok.1⟩
  have eq := agree u.path ok.1
  simp only [observe] at eq
  change CheckAt (permissions p i) (st i) [u]
  cases x : st i <;> cases y : expected i <;> simp [x,y] at eq
  · have h : first u := by simpa only [y] using ok.2
    obtain ⟨path,a⟩ := u
    cases a <;> cases path <;>
      simp [first,CheckAt,AcceptsFrom,fromEntry,afterInitialization,Option.elim,Places.Accepts] at h ⊢
  · rename_i a b
    obtain ⟨prior,samePrior,known⟩ := seen i a x
    have h := ok.2
    simp only [y,Bool.and_eq_true,List.all_eq_true] at h
    refine ⟨PlaceChecks.permission_sound h.1, allowed_named prior u a samePrior ?_,trivial⟩
    intro q mem
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
    have hm : (i,v.path) ∈ names.slots := by
      rcases List.mem_cons.mp hv with rfl | hx
      · exact ok.1
      · exact known _ hx
    have atPath := agree v.path hm
    have val : a v.path = b v.path := by simpa [observe,x,y] using atPath
    have checked := h.2 (i,v.path) ((names.mem _ _).mpr hm)
    simp only [bne_self_eq_false,Bool.false_or,decide_eq_true_eq] at checked
    rw [val]
    exact ⟨checked.1,fun bad => checked.2 (PlaceChecks.writes_of_access bad)⟩

def run (names : Names) (p : Modes) : Store → List Event → Option Store
  | st,[] => some st
  | st,e :: es =>
    if permits names p st e then run names p (put st e) es else none

theorem put_local (st : Store) (e : Event) (i : Local) :
    (onLocal i [e]).foldl afterUse (st i) = put st e i := by
  by_cases h : i = e.1
  · simp [onLocal,put,h]
  · simp [onLocal,put,h,Ne.symm h]

theorem put_all (st : Store) (xs : List Event) (i : Local) :
    (onLocal i xs).foldl afterUse (st i) = xs.foldl put st i := by
  induction xs generalizing st with
  | nil => rfl
  | cons e xs ih =>
    have eq : onLocal i (e :: xs) = onLocal i [e] ++ onLocal i xs :=
      by simp only [onLocal,← List.map_append,← List.filter_append,List.singleton_append]
    rw [eq,List.foldl_append,put_local,List.foldl_cons,ih]

theorem run_sound {names i p st expected xs out}
    (seen : Named names st) (agree : Agree names i st expected) (ok : run names p expected xs = some out) :
    CheckAt (permissions p i) (st i) (onLocal i xs) ∧
    Named names (xs.foldl put st) ∧ Agree names i (xs.foldl put st) out := by
  induction xs generalizing st expected with
  | nil =>
    simp only [run,Option.some.injEq] at ok
    refine ⟨?_,seen,ok ▸ agree⟩
    cases st i <;> trivial
  | cons e xs ih =>
    rw [run] at ok
    split at ok <;> try contradiction
    rename_i yes
    have member : (e.1,e.2.path) ∈ names.slots := (names.mem _ _).mp
      (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp yes).1)
    obtain ⟨tail,done,next⟩ := ih (seen.after member) (agree.after e) ok
    refine ⟨?_,done,next⟩
    have eq : onLocal i (e :: xs) = onLocal i [e] ++ onLocal i xs :=
      by simp only [onLocal,← List.map_append,← List.filter_append,List.singleton_append]
    rw [eq,check_append,put_local]
    refine ⟨?_,tail⟩
    by_cases h : i = e.1
    · subst i
      simpa [onLocal] using (permits_sound seen agree yes).1
    · have z : onLocal i [e] = [] := by simp [onLocal,Ne.symm h]
      rw [z]
      cases st i <;> trivial

end Rust.Coverage.FlowCheck
