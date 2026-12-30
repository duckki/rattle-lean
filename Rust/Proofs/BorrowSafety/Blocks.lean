-- Local: Inductive block invariants and reachable states for annotated borrow graphs.
module

public import Rust.Logic.BorrowSafety.Analysis.Reachability
public import Rust.Proofs.BorrowSafety.Function

@[expose] public section
namespace Rust.Borrow.Flow
open Places
open Rattle.Language (Function)

variable {src : Source} {f : Function} {g : Graph Step}

theorem Point.after_append (s : Point) (xs ys : List Step)
    : (s.after xs).after ys = s.after (xs ++ ys) := by
  simp [Point.after,uses,onLocal]

theorem valid_append (src : Source) (f : Function) (s : Point) (xs ys : List Step)
    : ValidBlock src f s (xs ++ ys)
      ↔ ValidBlock src f s xs ∧ ValidBlock src f (s.after xs) ys := by
  have split (i) : uses (xs ++ ys) i = uses xs i ++ uses ys i := by
    simp [uses,onLocal]
  simp only [ValidBlock,split,follows_append,check_append,Point.after,forall_and,
    and_assoc,and_left_comm]

theorem from_entry (src : Source) (f : Function) (g : Graph Step)
    : Checks src f g
      ↔ Matches src f g ∧ ∀ xs, PrefixOf g 0 xs → ValidBlock src f (entry src f) xs := by
  have beginAt (p : Path → Permissions) (b : Bool) (xs : List Use) :
      CheckAt p (atEntry b) xs ↔ AcceptsFrom p b xs := by cases b <;> rfl
  simp only [Checks,Coherent,ValidBlock,entry,beginAt,forall_and,and_assoc]

theorem block_characterization
    : ∀ src f g,
        Checks src f g ↔ Matches src f g ∧ ∃ inv, InductiveBlocks src f g inv := by
  intro src f g
  rw [from_entry]
  apply and_congr_right
  intro matched
  constructor
  · intro valid
    obtain ⟨live,start,closed⟩ := matched.complete
    -- A state is admissible when every continuation starting there is
    -- valid. The append law closes this predicate even for a back edge.
    let inv := fun b s => live b ∧ ∀ xs, PrefixOf g b xs → ValidBlock src f s xs
    refine ⟨inv,⟨start,valid⟩,?_⟩
    rintro b s ⟨hb,continuations⟩
    obtain ⟨xs,next,row,edges⟩ := closed b hb
    refine ⟨xs,next,row,continuations _ (.stop row (List.prefix_refl _)),?_⟩
    intro j hj
    refine ⟨edges j hj,?_⟩
    intro ys path
    exact ((valid_append _ _ _ _ _).mp (continuations _ (.edge row hj path))).2
  · rintro ⟨inv,start,closed⟩ xs path
    suffices ∀ b ys, PrefixOf g b ys → ∀ s, inv b s → ValidBlock src f s ys from
      this 0 xs path _ start
    intro b ys walk
    induction walk with
    | stop block front =>
        intro s hs
        obtain ⟨_,_,row,valid,_⟩ := closed _ _ hs
        cases Option.some.inj (row.symm.trans block)
        obtain ⟨tail,rfl⟩ := front
        exact ((valid_append _ _ _ _ _).mp valid).1
    | edge block edge _ ih =>
        intro s hs
        obtain ⟨_,_,row,valid,edges⟩ := closed _ _ hs
        cases Option.some.inj (row.symm.trans block)
        exact (valid_append _ _ _ _ _).mpr ⟨valid,ih _ (edges _ edge)⟩

theorem borrow_safe_iff_certified : Rust.BorrowSafe src f ↔ Certified src f :=
  exists_congr (block_characterization src f)

/-- Every reachable source block needs both a complete access projection
    and a route table, even if no local is ever used there. -/
theorem source_complete (h : Rust.BorrowSafe src f)
    : CompleteBlocks
        (fun b => do
          let _ ← src.routes b
          src.accesses f b) := by
  obtain ⟨_,⟨⟨live,start,closed⟩,_⟩,_⟩ := h
  refine ⟨live,start,?_⟩
  intro b hb
  obtain ⟨xs,next,_,row,edges,_,_,routes,_⟩ := closed b hb
  exact ⟨xs.flatMap Step.source,next,by simp [routes,row],edges⟩

/-- A checked graph supplies the row and the static facts needed at
    this visit, including when the same block was entered earlier. -/
theorem Checks.valid_at (checked : Checks src f g) {i p}
    (here : Arrives g (entry src f) i p)
    : ∃ xs next, g i = some (xs,next) ∧ ValidBlock src f p xs := by
  obtain ⟨_,inv,start,closed⟩ := (block_characterization _ _ _).mp checked
  have atPoint : inv i p := by
    induction here with
    | entry => exact start
    | edge _ edge mem ih =>
        obtain ⟨_,_,h,_,step⟩ := closed _ _ ih
        cases Option.some.inj (h.symm.trans edge)
        exact step _ mem
  obtain ⟨xs,next,row,valid,_⟩ := closed _ _ atPoint
  exact ⟨xs,next,row,valid⟩

/-- Check the actual state on each visit. No supplied invariant and no
    assumption about termination or a bound on the number of visits. -/
theorem reachable_blocks
    : ∀ src f g,
        Checks src f g
        ↔ Matches src f g
          ∧ ∀ i p,
              Arrives g (Borrow.Flow.entry src f) i p
              → ∀ xs next, g i = some (xs,next) → ValidBlock src f p xs := by
  intro src f g
  constructor
  · intro checked
    refine ⟨checked.1.1,?_⟩
    intro i p reach xs next row
    obtain ⟨_,_,h,ok⟩ := checked.valid_at reach
    cases Option.some.inj (h.symm.trans row)
    exact ok
  · rintro ⟨matched,valid⟩
    apply (block_characterization _ _ _).mpr
    obtain ⟨live,start,closed⟩ := matched.complete
    refine ⟨matched,fun i p => live i ∧ Arrives g (entry src f) i p,⟨start,.entry⟩,?_⟩
    rintro i p ⟨seen,arrival⟩
    obtain ⟨xs,next,h,edges⟩ := closed i seen
    exact ⟨xs,next,h,valid _ _ arrival _ _ h,fun j hj => ⟨edges j hj,.edge arrival h hj⟩⟩

theorem Destination.arrives {arm : Nat → Nat} {g : Graph Step} {start : Point}
    {n next p j q} (h : Destination arm g n next p j q)
    (reachable : ∀ i ∈ next, Arrives g start i p)
    : arm j < n ∧ Arrives g start j q := by
  induction h with
  | direct mem lt => exact ⟨lt,reachable _ mem⟩
  | via mem _ row _ ih => exact ih (fun _ hj => .edge (reachable _ mem) row hj)

end Rust.Borrow.Flow
