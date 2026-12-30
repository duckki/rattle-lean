-- Local: Characterize and weaken origin requirements for stored values.
module

public import Rust.Logic.Typing.Storage.Origins

@[expose] public section
namespace Rust.Storage
open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Denotation
open Rust.References Rust.Transfers Rust.Borrow.Places Rust.Borrow.Flow

theorem hasTag_iff {v k path} : HasTag v k path ↔
    ∃ c fs, Linear.follow (some v) path = some (.aggregate c k fs) := by
  cases path <;> simp [HasTag,Linear.follow]

theorem Origin.observed {o : Origin} {base v} (h : o.Holds base v) :
    ∀ t ∈ o.observations, HasTag v t.2 t.1 := by
  cases o <;> simp [observations,Holds] at * <;> assumption

theorem Origin.tagged_iff {p k base v} :
    (Origin.tagged p k).Holds base v ↔ HasTag v k p := by
  simp [Holds]

theorem Origin.requires {o : Origin} {p k} (h : (p,k) ∈ o.observations) :
    o.Implies (.tagged p k) :=
  fun _ _ prior => tagged_iff.mpr (observed prior _ h)

theorem Origin.observe_valid {o : Origin} {base v p k}
    (h : o.Holds base v) (seen : HasTag v k p) : (o.observe p k).Holds base v := by
  intro t mem
  rcases List.mem_cons.mp mem with rfl | more
  · exact seen
  · exact observed h _ more

end Rust.Storage
