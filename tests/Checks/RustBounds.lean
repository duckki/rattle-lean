-- Local: Shared proofs for linear access graphs with optional bounds checks.
import Rust.Proofs.BorrowSafety.Function

namespace Tests.Rust.Bounds
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places
open Rattle.Language (Function local_types)

private def blocks (xs ys : List Step) : Graph Step
  | 0 => some (xs,[1])
  | 1 => some (ys,[])
  | _ => none

theorem indexed {s : Source} {f : Function} {xs ys : List Step}
    (first : s.accesses f 0 = some (xs.flatMap Step.source,[1]))
    (last : s.accesses f 1 = some (ys.flatMap Step.source,[]))
    (routes : s.routes 0 = some (routing xs 0))
    (endRoutes : s.routes 1 = some (routing ys 0))
    (bound : ((xs ++ ys).flatMap Step.events).all (fun e => e.1 < (local_types f).length))
    (noReturn : ∀ i, Step.giveBack i ∉ xs)
    (ends : ∀ i, Step.giveBack i ∈ ys → ys.getLast? = some (.giveBack i))
    (exit
      : s.contains f.parameters.length []
        → ys.getLast? = some (.giveBack f.parameters.length))
    (flow : Follows s f (Flow.initial s f) (xs ++ ys))
    (access
      : ∀ i,
          i < (local_types f).length
          → AcceptsFrom (s.permissions i) (decide (i < f.parameters.length))
              (uses (xs ++ ys) i))
    : Rust.BorrowSafe s f := by
  refine ⟨blocks xs ys,linear_checks (xs := xs ++ ys) ?_ flow access ?_⟩
  · rw [List.flatMap_append] at bound
    refine ⟨fun i => i = 0 ∨ i = 1,.inl rfl,?_⟩
    rintro _ (rfl|rfl)
    · refine ⟨_,_,rfl,first,by simp,?_,fun i h => (noReturn i h).elim,routes,by simp⟩
      intro i u mem
      exact of_decide_eq_true (List.all_eq_true.mp bound (i,u) (List.mem_append_left _ mem))
    · refine ⟨_,_,rfl,last,by simp,?_,fun i h => ⟨rfl,ends i h⟩,endRoutes,fun _ => exit⟩
      intro i u mem
      exact of_decide_eq_true (List.all_eq_true.mp bound (i,u) (List.mem_append_right _ mem))
  · intro zs path
    cases path with
    | stop row sub => cases row; exact sub.trans (List.prefix_append _ _)
    | edge row mem rest =>
        cases row
        obtain rfl := List.mem_singleton.mp mem
        cases rest with
        | stop row sub => cases row; exact (List.prefix_append_right_inj _).mpr sub
        | edge row mem => cases row; contradiction

-- All paths of these small functions are prefixes of the successful path.
-- The pattern's short branch skips the assignments and goes to an empty exit.
private def threeBlocks (a b c : List Step) (js ks : List Nat) : Graph Step
  | 0 => some (a,js)
  | 1 => some (b,ks)
  | 2 => some (c,[])
  | _ => none

theorem line {a b c : List Step} {js ks : List Nat} {s : Source} {f : Function}
    (edges : ∀ j ∈ js, j = 1 ∨ j = 2 ∧ c = [])
    (next : ∀ k ∈ ks, k = 2)
    (rows : Matches s f (threeBlocks a b c js ks))
    (flow : Follows s f (Flow.initial s f) (a ++ (b ++ c)))
    (perm
      : ∀ i,
          i < (local_types f).length
          → AcceptsFrom (s.permissions i) (decide (i < f.parameters.length))
              (uses (a ++ (b ++ c)) i))
    : Rust.BorrowSafe s f := by
  refine ⟨_,linear_checks rows flow perm ?_⟩
  intro zs path
  cases path with
  | stop row sub => cases row; exact sub.trans (List.prefix_append _ _)
  | edge row mem tail =>
      cases row
      apply (List.prefix_append_right_inj _).mpr
      rcases edges _ mem with rfl|⟨rfl,rfl⟩
      · cases tail with
        | stop row sub => cases row; exact sub.trans (List.prefix_append _ _)
        | edge row mem tail =>
            cases row
            obtain rfl := next _ mem
            cases tail with
            | stop row sub => cases row; exact (List.prefix_append_right_inj _).mpr sub
            | edge row mem => cases row; contradiction
      · cases tail with
        | stop row sub => cases row; exact sub.trans (by simp)
        | edge row mem => cases row; contradiction

end Tests.Rust.Bounds
