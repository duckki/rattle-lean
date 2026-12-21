-- Local: Soundness and completeness of block invariants for linked Rust programs.
module

public import Rust.Correctness.RustCoverage
public import Rust.Proofs.Function

@[expose] public section
namespace Rust.Borrow.Flow

open Rattle.Language (Function)
open Places Rust.Correctness Rust.Translation

variable {src : Source} {f : Function} {g : Graph Step}

theorem valid_append (src : Source) (f : Function) (s : Point) (xs ys : List Step)
    : ValidBlock src f s (xs ++ ys)
      ↔ ValidBlock src f s xs ∧ ValidBlock src f (s.after xs) ys := by
  have split (i) : Uses (xs ++ ys) i = Uses xs i ++ Uses ys i := by
    simp [Uses,onLocal]
  simp only [ValidBlock,split,follows_append,check_append,Point.after,forall_and,
    and_assoc,and_left_comm]

theorem from_entry (src : Source) (f : Function) (g : Graph Step)
    : Checks src f g
      ↔ Matches src f g ∧ ∀ xs, PrefixOf g 0 xs → ValidBlock src f (entry src f) xs := by
  have beginAt (p : Path → Permissions) (b : Bool) (xs : List Use) :
      checkAt p (atEntry b) xs ↔ AcceptsFrom p b xs := by cases b <;> rfl
  simp only [Checks,Coherent,ValidBlock,entry,beginAt,forall_and,and_assoc]

theorem block_characterization : BlockCharacterization := by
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

theorem universal_rust_coverage : UniversalRustCoverage := by
  intro Program accepted read facts
  constructor
  · intro covered
    constructor
    · intro p ok
      obtain ⟨_,h,_⟩ := covered p ok
      simp [h]
    · intro p crate ok readEq
      obtain ⟨_,h,linked,all⟩ := covered p ok
      cases Option.some.inj (h.symm.trans readEq)
      refine ⟨linked,?_⟩
      intro i bound
      obtain ⟨f,code,safe⟩ := all i bound
      exact ⟨f,code,borrow_safe_iff_certified.mp safe⟩
  · rintro ⟨total,certs⟩ p ok
    obtain ⟨crate,h⟩ := Option.isSome_iff_exists.mp (total p ok)
    obtain ⟨linked,all⟩ := certs p crate ok h
    refine ⟨crate,h,linked,?_⟩
    intro i bound
    obtain ⟨f,code,cert⟩ := all i bound
    exact ⟨f,code,borrow_safe_iff_certified.mpr cert⟩

variable {Program : Type} {accepted : Program → Prop} {read : Program → Option MIR.Crate}
  {facts : Program → Nat → BorrowEvidence} {p : Program} {crate : MIR.Crate}

theorem unreadable (ok : accepted p) (bad : read p = none)
    : ¬ RustCoverage accepted read facts := by
  intro h
  obtain ⟨_,eq,_⟩ := h p ok
  rw [bad] at eq
  contradiction

theorem unlowerable (ok : accepted p) (got : read p = some crate)
    (bad : (Rust.translate crate).isOk = false)
    : ¬ RustCoverage accepted read facts := by
  intro h
  have linked := ((universal_rust_coverage _ _ _).mp h).2 p crate ok got
  exact Bool.false_ne_true (bad.symm.trans linked.1)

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

end Rust.Borrow.Flow
