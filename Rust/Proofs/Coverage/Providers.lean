-- Local: Retain exactly the compiler bodies available to a projected caller.
module

public import Rust.Translation.Projection.Caller

@[expose] public section
namespace Rust.Translation
open Miri.MIR Borrow.Flow Projection

theorem BorrowInfo.consumeRoutes_inputs (e : BorrowInfo) (data : Option (MIR.Function × Families))
    (extra : Option (Slot → Place → Bool)) :
    (e.consumeRoutes data extra).indices = e.indices ∧
    (e.consumeRoutes data extra).callReborrows = e.callReborrows := by
  cases data with
  | none => exact ⟨rfl,rfl⟩
  | some p =>
    rcases p with ⟨src,fs⟩
    cases fs <;> cases extra <;> exact ⟨rfl,rfl⟩

end Rust.Translation

namespace Rust.Translation.Import
open Miri.MIR

def localDefinition (t : TypeRef) : Option DefId := do
  let fn ← t.function
  guard (fn.hasLocalBody?.getD false)
  return fn.definition

/-- Match in document order, even if an identity occurs more than once. -/
def OpenDocument.providers (doc : OpenDocument) (item : OpenItem) : OpenDocument :=
  let refs := item.types.filterMap localDefinition ++ item.types.filterMap closureDefinition
  {doc with bodies := doc.bodies.filter fun b => !b.dropBody && refs.contains b.definition}

theorem OpenDocument.providers_find (doc : OpenDocument) (item : OpenItem) (id : DefId)
    (mem : id ∈ item.types.filterMap localDefinition ++ item.types.filterMap closureDefinition) :
    (doc.providers item).bodies.find? (fun b => b.definition == id && !b.dropBody) =
      doc.bodies.find? (fun b => b.definition == id && !b.dropBody) := by
  simp only [providers,Array.find?_filter]
  congr 1
  funext b
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.and_eq_true,Array.contains_iff_mem,beq_iff_eq]
  constructor
  · exact fun h => h.2
  · rintro ⟨eq,kept⟩
    exact ⟨⟨kept,eq.symm ▸ mem⟩,eq,kept⟩

theorem OpenDocument.providers_closureBody (doc : OpenDocument) (item : OpenItem) (id : DefId) :
    (doc.providers item).closureBody item id = doc.closureBody item id := by
  unfold closureBody
  split
  · next h =>
      exact doc.providers_find item id (Array.mem_append.mpr (.inr (Array.contains_iff_mem.mp h)))
  · rfl

theorem OpenDocument.providers_localBody (doc : OpenDocument) (item : OpenItem) (i : TyId) :
    (doc.providers item).localBody item i = doc.localBody item i := by
  unfold localBody
  cases h : item.types[i]?.bind (·.function) with
  | none => rfl
  | some f =>
    cases present : f.hasLocalBody?.getD false with
    | false => simp [present,guard]; rfl
    | true =>
      obtain ⟨t,slot,ref⟩ := Option.bind_eq_some_iff.mp h
      have mem : f.definition ∈ item.types.filterMap localDefinition :=
        Array.mem_filterMap.mpr ⟨t,Array.mem_of_getElem? slot,by
          simp only [localDefinition,ref,Option.bind_eq_bind,Option.bind_some,present]
          rfl⟩
      simp only [Option.bind_eq_bind,Option.bind_some,present,
        doc.providers_find item f.definition (Array.mem_append.mpr (.inl mem))]

theorem OpenDocument.providers_info (doc : OpenDocument) (item : OpenItem) (m : Rust.MIR.Function)
    (e : BorrowInfo) :
    (doc.providers item).scopedEffects item m e = doc.scopedEffects item m e := by
  have base : (doc.providers item).scopedInput item m e = doc.scopedInput item m e := by
    simp only [scopedInput,borrowInfo,providers_localBody]
  simp only [scopedEffects,base]
  simp only [resolveEffects,scopedCall,capturedOrigin,sharedHint,
    providers_localBody,providers_closureBody]

/-- Sharing the input to final-use inference preserves the original
    call-site resolver, which normalizes after updating the move table. -/
theorem OpenDocument.scopedEffects_normalized (doc : OpenDocument) (item : OpenItem)
    (m : MIR.Function) (e : BorrowInfo) :
    doc.scopedEffects item m e =
      let facts := (doc.scopedInput item m e).consumeFinalUses m (some (finalValue item m))
      doc.resolveEffects item m facts (routeInput m facts.indices facts.callReborrows) := by
  unfold scopedEffects BorrowInfo.consumeFinalUses
  simp only [BorrowInfo.consumeRoutes_inputs]
end Rust.Translation.Import
