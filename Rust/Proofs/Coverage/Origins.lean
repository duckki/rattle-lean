-- Local: Proof-producing checks for reads, reborrows and simultaneous origin transfers.
module

public import Rust.Logic.BorrowSafety.Function

@[expose] public section
namespace Rust.Coverage.Origins
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow Rattle.Typing

def require (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

def each {α : Type} (P : α → Prop) (test : (x : α) → Option (PLift (P x))) :
    (xs : List α) → Option (PLift (∀ x ∈ xs, P x))
  | [] => some ⟨by simp⟩
  | x :: xs => do
    let head ← test x
    let tail ← each P test xs
    return ⟨List.forall_mem_cons.mpr ⟨head.down,tail.down⟩⟩

def ready (e : Environment) (o : Origin) : Option (PLift (Ready e o)) := do
  let valid ← require (o.valid = true)
  let keys ← each (fun k => ∃ a, e.active k = some ⟨a,false⟩) (fun k =>
    match e.active k with
    | some ⟨a,false⟩ => some ⟨a,rfl⟩
    | _ => none) o.keys
  return ⟨valid.down,keys.down⟩

def via (s : Source) (e : Environment) (slot : Slot) (exclusive : Bool) :
    Option (PLift (ViaSlot s e slot exclusive)) := do
  match h : e.lookup slot, t : s.accessKind slot with
  | some o, some m =>
    let ok ← ready e o
    let cap ← require (exclusive = true → m = true)
    return ⟨o,m,h,ok.down,t,cap.down⟩
  | _,_ => none

def through (s : Source) (e : Environment) (i : Nat) (exclusive : Bool) :
    (pre path : Path) → Option (PLift (Through s e i exclusive pre path))
  | _,[] => some ⟨trivial⟩
  | pre,.behind :: tail => do
    let pointer ← via s e (i,pre) exclusive
    let deep ← through s e i exclusive (pre ++ [.behind]) tail
    return ⟨pointer.down,deep.down⟩
  | pre,.left :: tail => through s e i exclusive (pre ++ [.left]) tail
  | pre,.right :: tail => through s e i exclusive (pre ++ [.right]) tail

def reachable (s : Source) (e : Environment) (i : Nat) (path : Path) (exclusive : Bool) :
    Option (PLift (Reachable s e i path exclusive)) := do
  let plain ← require (s.contains i path = false)
  let access ← through s e i exclusive [] path
  return ⟨plain.down,access.down⟩

def operand (s : Source) (e : Environment) (a : Input) (unread : List Slot := []) :
    Option (PLift (OperandOk s e a unread)) := do
  if h : s.contains a.slot.1 a.slot.2 then
    let access ← through s e a.slot.1 false [] a.slot.2
    let valid ← each (fun x : Slot × Bool =>
      (if e.inactive x.1 then s.conditional a.slot x.1 = true else ViaSlot s e x.1 false) ∧
      (a.move = false → Side.behind ∉ x.1.2.drop a.slot.2.length → x.2 = false)) (fun x => do
        let copied ← require
          (a.move = false → Side.behind ∉ x.1.2.drop a.slot.2.length → x.2 = false)
        if absent : e.inactive x.1 then
          let skip ← require (s.conditional a.slot x.1 = true)
          return ⟨by rw [ite_eq_left absent]; exact ⟨skip.down,copied.down⟩⟩
        else
          let pointer ← via s e x.1 false
          return ⟨by rw [ite_eq_right absent]; exact ⟨pointer.down,copied.down⟩⟩) (s.observed a.slot unread)
    return ⟨by rw [OperandOk,ite_eq_left h]; exact ⟨access.down,valid.down⟩⟩
  else
    let ok ← reachable s e a.slot.1 a.slot.2 false
    return ⟨by rw [OperandOk,ite_eq_right h]; exact ok.down⟩

/-- Named regions may be checked reflexively. An unknown relation remains
    an obligation, even if the corresponding reference is still live. -/
def satisfies (rs : Regions) (root : Option Root) (target : Option Nat) :
    Option (PLift (rs.Satisfies root target)) :=
  match target,root with
  | none,_ | some _,some .static | some _,some .fresh => some ⟨trivial⟩
  | some b,some (.input t) =>
    if h : rs.region t = some b then some ⟨b,h,.refl b⟩ else none
  | some b,some (.choices t rest) =>
    if h : ∀ p ∈ t :: rest, rs.region p = some b then
      some ⟨fun p mem => ⟨b,h p mem,.refl b⟩⟩
    else none
  | _,_ => none

def within (s : Source) (e : Environment) (slot : Slot) (root : Option Root) (dest : Option Nat)
    : Option (PLift (WithinRegion s e slot root dest)) := do
  let base ← satisfies s.regions root dest
  match h : e.lenders slot s.kind with
  | [] => return ⟨by rw [WithinRegion,h]; exact base.down⟩
  | a :: rest =>
    let all ← each (fun r => s.regions.Satisfies r dest)
      (fun r => satisfies s.regions r dest) (a :: rest)
    return ⟨by rw [WithinRegion,h]; exact ⟨base.down,trivial,all.down⟩⟩

def fits (s : Source) (e : Environment) (a : Loan) (path : Path) :
    Option (PLift (LoanFits s e a path)) := do
  match h : s.regions.region (a.child,path) with
  | none => return ⟨by rw [LoanFits,h]; trivial⟩
  | some n =>
    let ok ← within s (issue e a false path) (a.child,path) (originOf e a).root (some n)
    return ⟨by rw [LoanFits,h]; exact ok.down⟩

def borrow (s : Source) (e : Environment) (a : Loan) : Option (PLift (CanIssue s e a)) := do
  let noneAt ← require ((e.active a.key).isNone = true)
  let distinct ← require (a.owner ≠ a.child ∧ s.reference a.child = some a.mutable)
  let access ← through s e a.owner a.mutable [] a.path
  let bounds ← fits s e a []
  return ⟨Option.isNone_iff_eq_none.mp noneAt.down,distinct.down.1,distinct.down.2,
    access.down,bounds.down⟩

def borrowField (s : Source) (e : Environment) (a : Loan) (path : Path) :
    Option (PLift (CanIssueField s e a path)) := do
  let noneAt ← require ((e.active a.key).isNone = true)
  let ok ← require (Side.behind ∉ path ∧
    (a.owner ≠ a.child ∨ (¬ path <+: a.path) ∧ (¬ a.path <+: path)) ∧
    s.kind (a.child,path) = some a.mutable)
  let access ← through s e a.owner a.mutable [] a.path
  let bounds ← fits s e a path
  return ⟨Option.isNone_iff_eq_none.mp noneAt.down,ok.down.1,ok.down.2.1,ok.down.2.2,
    access.down,bounds.down⟩

end Rust.Coverage.Origins
