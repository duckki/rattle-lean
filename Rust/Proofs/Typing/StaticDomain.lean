-- Local: Replay a supplied conflict among static instantiation requirements.
module

public import Rust.Logic.StaticDomain

@[expose] public section
namespace Rust.StaticDomain

/-- A sufficient test for an empty domain. An empty group or an
    unrelated provider conflict supplies no evidence. -/
def blocked (d : StaticDomain) :=
  d.conflicts.any fun group => !group.isEmpty && group.all d.required.contains

theorem blocked_sound {d : StaticDomain} (h : d.blocked) (facts : Nat → Prop)
    : ¬ d.Admits facts := by
  obtain ⟨group,declared,ok⟩ := List.any_eq_true.mp h
  obtain ⟨nonempty,subset⟩ := Bool.and_eq_true_iff.mp ok
  rintro ⟨required,consistent⟩
  exact consistent group declared nonempty fun i mem =>
    required i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i mem))

end Rust.StaticDomain
