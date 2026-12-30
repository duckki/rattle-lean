-- Local: Source offsets recover exactly the checked transfers under arbitrary loan ends.
module

public import Rust.Logic.Typing.References.Actions

@[expose] public section
namespace Rust.References
open Rust.Borrow.Flow Rust.Borrow.Places

def visibleActions : Step → List Action
  | .route r => [.inr r]
  | e => e.source.map .inl

private theorem lower_bound {xs : List Step} {n i r tail}
    (h : routing xs n = (i,r) :: tail)
    : n ≤ i := by
  induction xs generalizing n with
  | nil => contradiction
  | cons e xs ih =>
      cases e with
      | route => simp [routing] at h; omega
      | _ => exact Nat.le_trans (Nat.le_add_right n _) (ih h)

private theorem plain_before (n : Nat) (pre : List Event) (xs : List Step)
    : actions n (pre ++ xs.flatMap Step.source) (routing xs (n + pre.length))
      = pre.map Sum.inl
        ++ actions (n + pre.length) (xs.flatMap Step.source)
            (routing xs (n + pre.length)) := by
  cases h : routing xs (n + pre.length) with
  | nil => simp [actions]
  | cons pair rest =>
      obtain ⟨i,r⟩ := pair
      have bound := lower_bound h
      have diff : i - n = pre.length + (i - (n + pre.length)) := by omega
      rw [actions,actions,diff,Nat.add_assoc,List.take_length_add_append,
        List.drop_length_add_append,List.map_append,List.append_assoc]

/-- Typing can inspect the unannotated projection alone. Every matching
    graph yields precisely those actions, including their ordering. -/
theorem actions_of_steps (xs : List Step) (n : Nat)
    : actions n (xs.flatMap Step.source) (routing xs n) = xs.flatMap visibleActions := by
  induction xs generalizing n with
  | nil => rfl
  | cons e xs ih =>
      rw [List.flatMap_cons,List.flatMap_cons]
      cases e with
      | route r =>
          simp [routing,actions,Step.source,Step.events,visibleActions,ih]
      | _ =>
          exact (plain_before n _ xs).trans (by rw [ih]; rfl)

end Rust.References
