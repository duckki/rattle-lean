-- Local: Reflect initialization, partial moves and outstanding loan conflicts.
module

public import Rust.Proofs.Coverage.Automation
public import Rust.Proofs.Coverage.Local

@[expose] public section
namespace Rust.Coverage.PlaceChecks
open Rust.Borrow Rust.Borrow.Places Rattle.Typing

local instance (u : Use) (q : Path) : Decidable (ReadsPlace u q) := by
  unfold ReadsPlace
  cases u.action <;> infer_instance

local instance (s : Facts) : Decidable (CanRead s) := by
  unfold CanRead
  infer_instance

local instance (s : Facts) : Decidable (CanWrite s) := by
  unfold CanWrite
  infer_instance

def writes (u : Use) (q : Path) : Bool :=
  match u.action with
  | .move | .destroy | .lend _ | .retain _ => decide (u.path <+: q)
  | .write | .deinit => decide (u.path <+: q ∧ Side.behind ∉ q.drop u.path.length)
  | _ => false

theorem writes_of_access {u q} (h : WritesPlace u q) : writes u q := by
  obtain ⟨p,a⟩ := u
  cases a <;> simp [writes,WritesPlace] at h ⊢ <;> try assumption
  all_goals obtain ⟨tail,rfl,safe⟩ := h; simp [safe]

def permission (p : Modes) (i : Nat) (u : Use) : Bool :=
  match u.action with
  | .copy => (p i u.path).1
  | .move => decide (Side.behind ∉ u.path) || ((p i u.path).take && (p i u.path).writable)
  | .write | .destroy => (p i u.path).writable
  | .lend k | .retain k => (p i u.path).lend k
  | _ => true

theorem permission_sound {p i u} (ok : permission p i u) : Typed (permissions p i) u := by
  obtain ⟨path,a⟩ := u
  cases a <;> simp_all [permission,Typed,Authorized,permissions]

def check (p : Modes) (i : Nat) : List Use → State → List Use → Bool
  | _,_,[] => true
  | prior,s,u :: rest =>
    permission p i u &&
      (u :: prior).all (fun v => decide ((ReadsPlace u v.path → CanRead (s v.path)) ∧
        (writes u v.path = true → CanWrite (s v.path)))) &&
      check p i (prior ++ [u]) (advance s u) rest

theorem check_sound {p i prior s xs} (state : prior.foldl advance (fun _ => available) = s)
    (ok : check p i prior s xs) : Accepts (permissions p i) s xs := by
  induction xs generalizing prior s with
  | nil => trivial
  | cons u rest ih =>
    simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    refine ⟨permission_sound ok.1.1,allowed_named prior u s state ?_,ih ?_ ok.2⟩
    · intro q mem
      obtain ⟨v,h,rfl⟩ := List.mem_map.mp mem
      exact ⟨(ok.1.2 v h).1,fun w => (ok.1.2 v h).2 (writes_of_access w)⟩
    · simp [state]

def verify (p : Modes) (i : Nat) (init : Bool) (xs : List Use) : Bool :=
  (fromEntry init xs).any (check p i [] (fun _ => available))

theorem sound {p i init xs} (ok : verify p i init xs) :
    AcceptsFrom (permissions p i) init xs := by
  simp only [verify,Option.any_eq_true] at ok
  obtain ⟨ys,entry,pass⟩ := ok
  rw [AcceptsFrom,entry]
  exact check_sound rfl pass

/-- Filtering by the local number keeps exactly the ordered uses at any
    local retained by the filter. -/
theorem onLocal_filter {i : Nat} {select : Nat → Bool} (keep : select i)
    (xs : List Event) : onLocal i (xs.filter fun e => select e.1) = onLocal i xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    unfold onLocal at *
    by_cases eq : e.1 = i
    · simp [eq,keep,ih,-List.filter_filter]
    cases test : select e.1 <;> simp [test,eq,ih,-List.filter_filter]

/-- Split the event stream by local number. At a leaf only that local's
    ordered uses remain. Whole unused intervals need no individual checks. -/
def partition (p : Modes) (arity : Nat) : Nat → Nat → Nat → List Event → Bool
  | 0,_,_,_ => false
  | fuel + 1,lo,count,xs =>
    if xs.isEmpty then true
    else if count ≤ 1 then verify p lo (decide (lo < arity)) (onLocal lo xs)
    else
      let left := count / 2
      let cut := lo + left
      partition p arity fuel lo left (xs.filter fun e => decide (e.1 < cut)) &&
      partition p arity fuel cut (count - left) (xs.filter fun e => decide (cut ≤ e.1))

theorem partition_sound {p arity fuel lo count xs}
    (ok : partition p arity fuel lo count xs)
    (i : Nat) (low : lo ≤ i) (high : i < lo + count) :
    AcceptsFrom (permissions p i) (decide (i < arity)) (onLocal i xs) := by
  induction fuel generalizing lo count xs with
  | zero => contradiction
  | succ fuel ih =>
    unfold partition at ok
    split at ok
    · rename_i empty
      cases List.isEmpty_iff.mp empty
      cases decide (i < arity) <;> trivial
    split at ok
    · have same : i = lo := by omega
      subst i
      exact sound ok
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    by_cases below : i < lo + count / 2
    · have pass := ih left low below
      rwa [onLocal_filter (i := i) (select := fun j => decide (j < lo + count / 2))
        (by simpa using below)] at pass
    · have pass := ih right (by omega) (by omega)
      rwa [onLocal_filter (i := i) (select := fun j => decide (lo + count / 2 ≤ j))
        (by simpa using Nat.le_of_not_gt below)] at pass

end Rust.Coverage.PlaceChecks
