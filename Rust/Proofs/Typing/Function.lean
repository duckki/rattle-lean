-- Local: Derived function typing rules and the partial-claim case of cyclic traces.
module

public import Rust.Logic.Typing.Function

@[expose] public section
namespace Rust
open Borrow.Flow Borrow.Places Coverage References Transfers
open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Checker Rattle.Assertions
open Rattle.Typing (Setting)
open Rattle.Triples (IsTotal)
open Rattle.Ownership (Ends)
open Rattle.Triples.State (space)

variable {D : Declarations} {C : Type} {S : Setting (space C)} {Z : Scene D S}

theorem ReferenceParameters.toHolderParameters {F : Frame D} {src f args}
    (p : ReferenceParameters F src f args) : HolderParameters F src f args :=
  ⟨p.direct,p.distinct,fun i h =>
    ⟨(p.parameter i h).1,(p.parameter i h).2.1,.inl (p.parameter i h).2.2⟩,
    fun i hi ref => .inl (p.complete i hi ref)⟩

namespace WellTyped
variable {F : Frame D} {src : Source} {f : Language.Function}

theorem transfers {xs} (body : TypedTransfers F f.body xs) (path : SourcePath src f xs)
    : WellTyped F src f .values :=
  ⟨trivial,.transfers body path⟩

theorem spill {xs} (body : Storage.Scoped F f.body xs) (path : Storage.StackPath src f xs)
    : WellTyped F src f .values :=
  ⟨trivial,.spill body path⟩

theorem stack {inputs : Inputs} {count} (params : inputs.Matches F src f)
    (body
      : Storage.StackProgram F inputs.args f src count inputs.sources [] (fun _ => false)
          f.body)
    : WellTyped F src f inputs := by
  refine ⟨?_,.stack ?_ body⟩ <;> cases inputs <;> first | exact params | trivial | contradiction

theorem blocks {args layout} (params : ReferenceParameters F src f args)
    (entry : RegisterLayout.entry F src f layout)
    (rows
      : TypedBlocks src f (RegisterLayout.emitted src layout) id initialLocations
          (RegisterLayout.block F src f args layout))
    : WellTyped F src f (.registers args) :=
  ⟨params.toHolderParameters,.blocks params entry rows⟩

theorem loadCell {i off events} (bound : i < f.parameters.length)
    (ty : local_type F i = some (.scalar .non_null))
    (result : F.result = .scalar .non_null) (row : src.accesses f 0 = some (events,[]))
    (body : LoadCell F i off events f.body)
    : WellTyped F src f (.cell i off) :=
  ⟨⟨bound,ty,result⟩,.loadCell row body⟩

theorem exchange {effect : Exchange} (arity : f.parameters.length = 2)
    (left : local_type F 0 = some pointerType) (right : local_type F 1 = some pointerType)
    (result : F.result = effect.resultType) (body : ExchangeBody F src f effect)
    : WellTyped F src f (.exchange effect) :=
  ⟨⟨arity,left,right,result⟩,.exchange body⟩

theorem direct {args events table}
    (params : ReferenceParameters F src f args)
    (row : src.accesses f 0 = some (events,[])) (routes : src.routes 0 = some table)
    (ops
      : Operations F f src args (fun _ _ _ => False) initialLocations
          (actions 0 events table) f.body)
    : WellTyped F src f (.registers args) := by
  refine .blocks (layout := .straight) params (by simp [RegisterLayout.entry,row])
    ⟨fun _ state => state = initialLocations,rfl,?_⟩
  rintro j prior raw next (rfl : j = 0) _ h _ rfl
  cases Option.some.inj (row.symm.trans h)
  exact ⟨table,routes,rfl,ops⟩

theorem dispatch {args pc arms count} {offsets : Nat → Locations → Prop}
    : ReferenceParameters F src f args
      → f.body = (toBlock pc 0 ⨾ .loop (Transfers.dispatch pc arms) ⨾ .skip)
      → 0 < count
      → src.arm 0 = 0
      → offsets 0 initialLocations
      → local_type F pc = some (.scalar (.int .u32))
      → src.reference pc = none
      → (∀ j prior events next starts,
          src.arm j < count
          → Reaches (src.accesses f) j prior
          → src.accesses f j = some (events,next)
          → offsets j starts
          → ∃ table,
              src.routes j = some table
              ∧ Arm F f src args count pc offsets next
                  starts (actions 0 events table) (blockAt (src.arm j) arms))
      → WellTyped F src f (.registers args) := by
  intro params body positive first start slot plain rows
  refine .blocks (layout := .loop pc arms count) params
    ⟨body,positive,first,slot,plain⟩ ⟨offsets,start,?_⟩
  exact fun j prior events next bound visit row state ok =>
    rows j prior events next state bound visit row ok

end WellTyped

theorem InitialTrace.partialClaim {src : Source} {f : Language.Function} {cursor xs cycles}
    (trace : InitialTrace src f cursor xs cycles) (progress : DispatchProgress Z src f)
    (enabled : cycles = true) :
    ¬ IsTotal Z.typing.fold ∧ ∃ rest,
      Z.typing.carried = S.logic.obligations Z.typing.thread.id [] ∗ rest := by
  cases trace with
  | flat => contradiction
  | dispatch shape _ _ _ cycle => exact (progress _ _ shape).resolve_left (cycle enabled)

end Rust
