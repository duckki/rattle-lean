-- Local: Check reference parameters and typed register actions against the lowered body.
module

public import Rust.Proofs.Coverage.Transfers
public import Rust.Proofs.Compatibility.References.Scalars
public import Rust.Proofs.Compatibility.References.Store
public import Rust.Proofs.Typing.References.Operations

@[expose] public section
namespace Rust.Coverage
open Rattle.Language Rattle.Sep.Statements
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow Rust.References

variable {D : Declarations} {F : Frame D} {s : Source} {f : Rattle.Language.Function}
  {args : RegisterTypes}

def rootsMatch (frame : Frame D) (src : Source) (fn : Rattle.Language.Function)
    (params : RegisterTypes)
    : Bool :=
  decide (src.addressBindings = []) && decide
    (params.owners = [] ∧ params.roots.Nodup
      ∧ (∀ i ∈ params.roots,
          i < fn.parameters.length
          ∧ local_type frame i = some (.scalar .non_null)
          ∧ src.reference i = some (params.cap i))
      ∧ ∀ i ∈ List.range fn.parameters.length,
          (src.reference i).isSome → i ∈ params.roots)

theorem rootsMatch_sound (ok : rootsMatch F s f args)
    : ReferenceParameters F s f args := by
  simp only [rootsMatch,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨plain,ok⟩ := ok
  exact ⟨ok.1,ok.2.1,ok.2.2.1,fun i hi => ok.2.2.2 i (List.mem_range.mpr hi),plain⟩

def holdersMatch (frame : Frame D) (src : Source) (fn : Rattle.Language.Function)
    (params : RegisterTypes) : Bool :=
  decide (params.owners = [] ∧ params.roots.Nodup ∧ (∀ i ∈ params.roots,
    i < fn.parameters.length ∧ local_type frame i = some (.scalar .non_null) ∧
      (src.reference i = some (params.cap i) ∨
        (src.reference i = none ∧ params.cap i = true ∧ (src.ownedPath i).isSome = true ∧
          params.contents i 0 = src.ownedPath i))) ∧
    ∀ i ∈ List.range fn.parameters.length, (src.reference i).isSome →
      i ∈ params.roots ∨ carriesPointer frame i)

theorem holdersMatch_sound (ok : holdersMatch F s f args) : HolderParameters F s f args := by
  simp only [holdersMatch,decide_eq_true_eq] at ok
  exact ⟨ok.1,ok.2.1,ok.2.2.1,fun i hi => ok.2.2.2 i (List.mem_range.mpr hi)⟩

def constantOK (frame : Frame D) (c : Concrete) (ty : Ty) (n : Nat) :=
  checkInput (noFields D) frame c (.operand (.constant ty n)) none

theorem constantOK_sound {c ty n} (ok : constantOK F c ty n)
    : TypedOperand F f c (.constant ty n) [] := by
  have typed : Rust.Transfers.Input F c (.operand (.constant ty n)) none :=
    checkInput_sound (fields := noFields D) ok
  cases typed with
  | constant v h => exact .constant v h

def canStore : Concrete → Bool
  | .scalar .bool => true
  | .scalar (.int _) => true
  | _ => false

theorem canStore_sound {c} (ok : canStore c) : Storable D c := by
  unfold canStore at ok
  split at ok
  · exact Write.bool_storable
  · exact Write.RoundTrip.storable (Write.integer_roundtrip D.target _)
  · contradiction

/-- Walk the existing Operations rules. A load must account for both
    the typed scratch register and the assignment from it. -/
def checkRegisters (frame : Frame D) (src : Source) (fn : Rattle.Language.Function)
    (params : RegisterTypes) (starts : Locations)
    : List Action → Body → Bool
  | [],.seq (.return (.constant ty n)) .skip => constantOK frame frame.result ty n
  | .inl (i,⟨[.behind],.write⟩) :: rest,
    .seq (.assign t (.operand (.constant ty n)))
      (.seq (.store (.deref (.copy k) pointee) (.copy tmp)) tail) =>
      (Rattle.Denotation.concrete (context_for frame) pointee).any
        fun c =>
          (layout_of D c).isSome
          && canStore c
          && constantOK frame c ty n
          && decide
              (i = k
                ∧ t = tmp
                ∧ local_type frame k = some (.scalar .non_null)
                ∧ (params.cellsAt (starts k).1).any
                    (fun x => decide (x = ((starts k).2,c)))
                  = true
                ∧ local_type frame t = some c
                ∧ src.reference t = none)
          && checkRegisters frame src fn params starts rest tail
  | .inl (i,⟨[],.write⟩) :: rest, .seq (.assign dst (.operand (.constant ty n))) tail =>
      (local_type frame dst).any
        fun c =>
          decide (i = dst ∧ src.reference dst = none)
          && constantOK frame c ty n
          && checkRegisters frame src fn params starts rest tail
  | [.inl (i,⟨[],a⟩)],.seq (.return (.copy j)) .skip =>
      decide
        (i = j
          ∧ (a = .copy ∨ a = .move)
          ∧ j < (local_types fn).length
          ∧ local_type frame j = some frame.result)
  | .inr r :: rest, .seq (.assign j (.operand (.copy i))) tail =>
      (src.reference i).any
        fun m =>
          decide
            ((r = direct i j false ∨ r = direct i j true)
              ∧ i < (local_types fn).length
              ∧ local_type frame i = some (.scalar .non_null)
              ∧ local_type frame j = some (.scalar .non_null)
              ∧ src.reference j = some m)
          && checkRegisters frame src fn params (focus starts j (starts i)) rest tail
  | .inl (i,⟨[.behind],.copy⟩) :: .inl (j,⟨[],.write⟩) :: rest,
    .seq (.assign t (.load (.deref (.copy k) ty)))
      (.seq (.assign dst (.operand (.copy tmp))) tail) =>
      (Rattle.Denotation.concrete (context_for frame) ty).any
        fun c =>
          (layout_of D c).isSome
          && decide
              (i = k
                ∧ j = dst
                ∧ t = tmp
                ∧ local_type frame k = some (.scalar .non_null)
                ∧ (params.cellsAt (starts k).1).any
                    (fun x => decide (x = ((starts k).2,c)))
                  = true)
          && decide
              (local_type frame t = some c
                ∧ local_type frame dst = some c
                ∧ src.reference t = none
                ∧ src.reference dst = none)
          && checkRegisters frame src fn params starts rest tail
  | .inl (i,⟨[],a⟩) :: .inl (j,⟨[],.write⟩) :: rest,
    .seq (.assign dst (.operand (.copy k))) tail =>
      (local_type frame k).any
        fun c =>
          decide
            (i = k
              ∧ j = dst
              ∧ (a = .copy ∨ a = .move)
              ∧ k < (local_types fn).length
              ∧ local_type frame dst = some c
              ∧ src.reference dst = none)
          && checkRegisters frame src fn params starts rest tail
  | _,_ => false

theorem checkRegisters_sound {edge starts xs b}
    (ok : checkRegisters F s f args starts xs b)
    : Operations F f s args edge starts xs b := by
  unfold checkRegisters at ok
  split at ok
  · exact .returnOperand (constantOK_sound ok)
  · rename_i i rest t ty n k pointee tmp tail
    cases h : Rattle.Denotation.concrete (context_for F) pointee with
    | none => simp [h] at ok
    | some c =>
        simp only [h,Option.any,Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨⟨⟨⟨layout,store⟩,value⟩,rfl,rfl,ptr,member,tyT,plain⟩,more⟩ := ok
        have valid : HasLayout D c := by
          obtain ⟨l,eq⟩ := Option.isSome_iff_exists.mp layout
          simp [HasLayout,layout_for,eq]
        exact .store (.base h) ptr (by simpa [List.any_eq_true] using member)
          valid (canStore_sound store) (constantOK_sound value) tyT plain
          (checkRegisters_sound more)
  · rename_i i rest dst ty n tail
    cases h : local_type F dst with
    | none => simp [h] at ok
    | some c =>
        simp only [h,Option.any,Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨⟨⟨rfl,plain⟩,value⟩,more⟩ := ok
        exact .assign (constantOK_sound value) h plain (checkRegisters_sound more)
  · simp only [decide_eq_true_eq] at ok
    obtain ⟨rfl,(rfl|rfl),lt,ty⟩ := ok
    · exact .ret (move := false) lt ty
    · exact .ret (move := true) lt ty
  · rename_i r rest j i tail
    cases h : s.reference i with
    | none => simp [h] at ok
    | some m =>
        simp only [h,Option.any,Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨⟨(rfl|rfl),lt,src,dst,ref⟩,more⟩ := ok <;>
          exact .forward lt src dst h ref (checkRegisters_sound more)
  · rename_i i j rest t k ty dst tmp tail
    cases h : Rattle.Denotation.concrete (context_for F) ty with
    | none => simp [h] at ok
    | some c =>
        simp only [h,Option.any,Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨⟨⟨layout,rfl,rfl,rfl,ptr,member⟩,temp,out,st,sj⟩,more⟩ := ok
        have valid : HasLayout D c := by
          obtain ⟨l,eq⟩ := Option.isSome_iff_exists.mp layout
          simp [HasLayout,layout_for,eq]
        exact .load (.base h) ptr
          (by simpa [List.any_eq_true] using member) valid temp out st sj
          (checkRegisters_sound more)
  · rename_i i a j rest dst k tail
    cases h : local_type F k with
    | none => simp [h] at ok
    | some c =>
        simp only [h,Option.any,Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨⟨rfl,rfl,(rfl|rfl),lt,ty,ref⟩,more⟩ := ok
        · exact .assign (.register (move := false) lt h) ty ref
            (checkRegisters_sound more)
        · exact .assign (.register (move := true) lt h) ty ref (checkRegisters_sound more)
  · contradiction

theorem registeredFromMIR (roots : rootsMatch F s f args)
    (ok
      : (s.accesses f 0).any
          fun (events,next) =>
            next.isEmpty
            && (s.routes 0).any
                fun table =>
                  checkRegisters F s f args initialLocations (actions 0 events table)
                    f.body)
    : WellTyped F s f (.registers args) := by
  cases h : s.accesses f 0 with
  | none => simp [h] at ok
  | some pair =>
      obtain ⟨events,next⟩ := pair
      cases ht : s.routes 0 with
      | none => simp [h,ht] at ok
      | some table =>
          simp [h,ht] at ok
          obtain ⟨rfl,valid⟩ := ok
          exact .direct (rootsMatch_sound roots) h ht (checkRegisters_sound valid)

end Rust.Coverage

macro "rust_registers" : tactic =>
  `(tactic| exact Rust.Coverage.registeredFromMIR (by decide +kernel) (by decide +kernel))
