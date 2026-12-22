-- Local: Characterize linked crate coverage using block certificates and dataflow.
module

public import Rust.Correctness.Coverage
public import Rust.Proofs.BorrowSafety.Dataflow

@[expose] public section
namespace Rust.Coverage
open Rust.Borrow.Flow Rust.Correctness Rust.Translation

theorem coverage_criterion : CoverageCriterion := by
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

theorem analysis_coverage
    : ∀ {Program : Type} (accepted : Program → Prop)
        (read : Program → Option MIR.Crate) (facts : Program → Nat → BorrowEvidence),
        LinkedProgramCoverage accepted read facts
        ↔ ∀ p,
            accepted p
            → ∃ crate,
                read p = some crate
                ∧ (Rust.translate crate).isOk = true
                ∧ ∀ i,
                    i < crate.size
                    → ∃ f,
                        linkedFunction crate i = some f
                        ∧ Analyzed ((facts p i).source crate i) f := by
  intro Program accepted read facts
  simp only [LinkedProgramCoverage,LinkedCrateCoverage,analyzed_iff]

variable {Program : Type} {accepted : Program → Prop} {read : Program → Option MIR.Crate}
  {facts : Program → Nat → BorrowEvidence} {p : Program} {crate : MIR.Crate}

theorem unreadable (ok : accepted p) (bad : read p = none)
    : ¬ LinkedProgramCoverage accepted read facts := by
  intro h
  obtain ⟨_,eq,_⟩ := h p ok
  rw [bad] at eq
  contradiction

theorem unlowerable (ok : accepted p) (got : read p = some crate)
    (bad : (Rust.translate crate).isOk = false)
    : ¬ LinkedProgramCoverage accepted read facts := by
  intro h
  have linked := ((coverage_criterion _ _ _).mp h).2 p crate ok got
  exact Bool.false_ne_true (bad.symm.trans linked.1)

end Rust.Coverage
