-- Local: Lemmas for reference regions, origins and routed accesses.
module

public import Rust.Logic.BorrowSafety.Regions

@[expose] public section
namespace Rust.Borrow.Flow
open Rattle.Language (Local)
open Places

@[simp] theorem Root.group_combine (r : Root) (more : List Slot) :
    (r.combine more).group = r.group := by
  cases r <;> simp only [combine] <;> first | rfl | (split <;> rfl)

@[simp]
theorem Route.inputs_mk (args dest links requires inactive constants effect)
    : (Route.mk args dest links requires inactive constants effect).inputs
      = effect.toList ++ args :=
  rfl

theorem Route.writes_of_inputs_nil {r : Route} (h : r.inputs = [])
    : r.writesResult = true := by
  cases w : r.effectInput <;> simp_all [Route.inputs]

theorem Route.under_of_underResult {r : Route} {s : Slot} (h : r.underResult s)
    : Under r.dest s := by
  cases w : r.writesResult <;> simp_all

theorem Route.writes_of_underResult {r : Route} {s : Slot} (h : r.underResult s)
    : r.writesResult = true := by
  cases w : r.writesResult <;> simp_all

theorem Route.events_ne_nil (r : Route) : r.events ≠ [] := by
  cases effect : r.effectInput <;> simp [Route.events,Route.inputs,effect]

end Rust.Borrow.Flow
