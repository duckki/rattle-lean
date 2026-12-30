-- Local: Recover typed cell reads and direct pointer returns from projected events.
module

public import Rust.Proofs.Coverage.Automation

@[expose] public section
namespace Rust.Coverage
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow Rust.References
open Rattle.Language Rattle.Sep.Statements

def cellRead : Path → Access → Bool
  | [.behind],.copy | [.behind,.behind],.share _ | [.behind,.behind],.lend _ => true
  | _,_ => false

theorem cellRead_sound {path mode} (ok : cellRead path mode) : CellRead path mode := by
  unfold cellRead at ok
  split at ok
  · exact .copy
  · exact .share _
  · exact .lend _
  · contradiction

variable {D : Declarations} {F : Frame D} {s : Source} {f : Function} {i : Nat}

def cellTail (frame : Frame D) (root : Nat) : List Event → Body → Bool
  | [(j,⟨[],.move⟩)],.seq (.return (.copy out)) .skip =>
      decide (j = root ∧ out = root)
  | [(j,⟨[.behind],mode⟩),(dst,⟨[],.write⟩),(k,⟨[],.move⟩)],
    .seq (.assign y (.address_of (.deref (.copy x) ty))) (.seq (.return (.copy out)) .skip) =>
      cellRead [.behind,.behind] mode &&
      (Rattle.Denotation.concrete (context_for frame) ty).isSome &&
      decide (j = root ∧ x = root ∧ k = dst ∧ y = dst ∧ out = dst ∧
        local_type frame dst = some (.scalar .non_null))
  | _,_ => false

theorem tail_sound {events code} (ok : cellTail F i events code) :
    CellReturn F i 0 events code := by
  unfold cellTail at ok
  split at ok
  · obtain ⟨rfl,rfl⟩ := of_decide_eq_true ok
    exact .direct
  · simp only [Bool.and_eq_true,decide_eq_true_eq,Option.isSome_iff_exists] at ok
    obtain ⟨⟨read,_,concrete⟩,rfl,rfl,rfl,rfl,rfl,dest⟩ := ok
    exact .address (cellRead_sound read) (.base concrete) dest
  · contradiction

def cellBody (frame : Frame D) (root : Nat) : List Event → Body → Bool
  | (i,⟨path,mode⟩) :: (j,⟨[],.write⟩) :: rest,
    .seq (.assign t (.load (.deref (.copy x) .non_null)))
      (.seq (.assign dst (.operand (.copy tmp))) tail) =>
      cellRead path mode && decide (i = root ∧ x = root ∧ tmp = t ∧ dst = j
        ∧ local_type frame t = some (.scalar .non_null)
        ∧ local_type frame j = some (.scalar .non_null)) && cellTail frame j rest tail
  | _,_ => false

def checkCell (frame : Frame D) (src : Source) (fn : Function) (root : Nat) :=
  decide (root < fn.parameters.length ∧ local_type frame root = some (.scalar .non_null)
    ∧ frame.result = .scalar .non_null) &&
  (src.accesses fn 0).any fun (events,next) => next.isEmpty && cellBody frame root events fn.body

theorem cell_sound (ok : checkCell F s f i) : WellTyped F s f (.cell i 0) := by
  unfold checkCell at ok
  cases h : s.accesses f 0 with
  | none => simp [h] at ok
  | some pair =>
    obtain ⟨events,next⟩ := pair
    simp only [h,Bool.and_eq_true,decide_eq_true_eq,Option.any,List.isEmpty_iff] at ok
    obtain ⟨⟨bound,ty,result⟩,rfl,body⟩ := ok
    refine .loadCell bound ty result h ?_
    generalize f.body = code at *
    unfold cellBody at body
    split at body
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at body
      obtain ⟨⟨read,rfl,rfl,rfl,rfl,scratch,dest⟩,tail⟩ := body
      exact .load (cellRead_sound read) scratch dest (tail_sound tail)
    · contradiction


def binding (frame : Frame D) (c : Concrete) (root dst : Nat) (ty : Ty)
    (x t y tmp : Nat) :=
  (layout_of D c).isSome && decide (
    Rattle.Denotation.concrete (context_for frame) ty = some c ∧
    x = root ∧ y = dst ∧ tmp = t ∧ local_type frame t = some c ∧ local_type frame dst = some c)

theorem binding_sound {c root dst ty x t y tmp tail}
    (ok : binding F c root dst ty x t y tmp) :
    LoadBind F root c dst tail
      (.assign t (.load (.deref (.copy x) ty)) ⨾ .assign y (.operand (.copy tmp)) ⨾ tail) := by
  simp only [binding,Bool.and_eq_true,decide_eq_true_eq,Option.isSome_iff_exists] at ok
  obtain ⟨⟨_,layout⟩,ty,rfl,rfl,rfl,scratch,dest⟩ := ok
  exact .read ty (by simp [HasLayout,layout_for,layout]) scratch dest

def indirectBody (frame : Frame D) (root : Nat) : List Event → Body → Bool
  | [(i,⟨[.behind],.copy⟩),(j,⟨[],.write⟩),(a,⟨[.behind],.copy⟩),
      (k,⟨[],.write⟩),(b,⟨[],.move⟩)],
    .seq (.assign t (.load (.deref (.copy x) ty)))
      (.seq (.assign y (.operand (.copy tmp)))
        (.seq (.assign u (.load (.deref (.copy z) ty')))
          (.seq (.assign w (.operand (.copy tmp'))) (.seq (.return (.copy out)) .skip)))) =>
    binding frame (.scalar .non_null) root j ty x t y tmp &&
    binding frame frame.result j k ty' z u w tmp' &&
    decide (i = root ∧ a = j ∧ b = k ∧ out = k)
  | _,_ => false

def checkIndirect (frame : Frame D) (src : Source) (fn : Function) (root : Nat) :=
  decide (root < fn.parameters.length ∧ local_type frame root = some (.scalar .non_null)) &&
  (src.accesses fn 0).any fun (events,next) =>
    next.isEmpty && indirectBody frame root events fn.body

theorem indirect_sound (ok : checkIndirect F s f i) : WellTyped F s f (.indirect i) := by
  unfold checkIndirect at ok
  cases h : s.accesses f 0 with
  | none => simp [h] at ok
  | some pair =>
    obtain ⟨events,next⟩ := pair
    simp only [h,Bool.and_eq_true,decide_eq_true_eq,Option.any,List.isEmpty_iff] at ok
    obtain ⟨entry,rfl,body⟩ := ok
    refine ⟨entry,.indirect h ?_⟩
    generalize f.body = code at *
    unfold indirectBody at body
    split at body
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at body
      obtain ⟨⟨first,second⟩,rfl,rfl,rfl,rfl⟩ := body
      exact .read (binding_sound first) (binding_sound second)
    · contradiction

end Rust.Coverage
