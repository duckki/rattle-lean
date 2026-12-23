-- Local: derive Rattle's checked slice address from spilled Rust inputs and a cell footprint.
module

public import Rust.Proofs.Compatibility.Storage.References
public import Rust.Proofs.Compatibility.References.Bounds

@[expose] public section
namespace Rust.Storage.SliceAccess
open Rattle Rattle.Language Rattle.Assertions Rattle.Denotation Rattle.Triples
open Rattle.Triples.State Rattle.Sep.Statements Rust.References Rust.Transfers Rust.Proofs
open Rust.Borrow.Places Rust.Compatibility

variable {C : Type} {D : Declarations} {F : Frame D} {L : Logic (space C)}
  {m : RunClaims} {claim : Claim} {args : RegisterTypes} {homes : Homes}
  {base : Local → Pointer} {slots : Slots C} {init : Local → Bool}
  {l : Locals} {carry : Pred C} {post : Flow → Pred C}
  {sources : Sources} {r : Local} {s : SliceAccess} {idx len : Origin} {c : Concrete}

theorem written (s : SliceAccess) (init : Local → Bool) (xs : List Borrow.Places.Event)
    : writes init ((s.index,⟨[],.copy⟩) :: (s.receiver,⟨[.behind,.left],.write⟩) :: xs)
      = writes init xs := by
  funext i
  by_cases a : s.index = i <;> by_cases b : s.receiver = i <;>
    simp [writes,onLocal,a,b,wholeWrite]

theorem Typed.initialized {xs : Rust.Coverage.Traces}
    (ok : s.Typed F args homes sources r c idx len)
    (valid : Initialized F init (before (some (s.receiver,⟨[.behind,.left],.write⟩)) xs))
    : init s.receiver = true ∧ Initialized F init xs := by
  have ready : init s.receiver = true := by
    specialize valid s.receiver ok.receiverSlot
    cases h : init s.receiver with
    | true => rfl
    | false => simp [before,fromEntry,h,afterInitialization] at valid
  exact ⟨ready,after_access valid (.inl ready)⟩

/-- Derive the selected address and separate its ownership. The bounds
    calculation only changes scratch registers and the original pointer
    provenance survives the offset calculation. -/
theorem Typed.locate {tail : Body} (ok : s.Typed F args homes sources r c idx len)
    (machine : L.machine_state = machine_state C m)
    (cells : Cells D args base slots carry) (inv : Installed D base homes slots l)
    (indexReady : init s.index = true) (receiverReady : init s.receiver = true)
    (next
      : ∀ p rest l',
          Installed D base homes slots l'
          → (∀ j, j ∉ s.scratch → l' j = l j)
          → Located F l' s.place p c
          → slots sources init = Referent C D c (args.cap r) (.ptr p) ∗ rest
          → Triple L claim (slots sources init)
              (run_body (context_for F) F.locals tail l') post)
    : Triple L claim (slots sources init)
        (run_body (context_for F) F.locals (s.prepare tail) l) post := by
  rw [prepare,run_body]
  apply bind_when (ok.indexRead.read machine inv indexReady rfl ok.posType)
  rintro _ ⟨v,hv,rfl⟩
  let l₁ := Denotation.update l s.position v
  have saved : Installed D base homes slots l₁ := inv.preserve (ok.keep _ (by simp [scratch]))
  rw [and_then,run_body]
  apply bind_when (ok.lengthRead.read machine saved receiverReady rfl ok.lenType)
  rintro _ ⟨w,hw,rfl⟩
  let l₂ := Denotation.update l₁ s.count w
  have saved' : Installed D base homes slots l₂ := saved.preserve (ok.keep _ (by simp [scratch]))
  rw [and_then,run_body]
  apply bind_when (ok.dataRead.read machine saved' receiverReady rfl ok.ptrType)
  rintro _ ⟨u,⟨ht,hu⟩,rfl⟩
  change u = .ptr (base r) at hu
  subst u
  let l₃ := Denotation.update l₂ s.cursor (.ptr (base r))
  obtain ⟨i,n,idxEq,lenEq,bound,member⟩ := ok.bounds base v w hv hw
  have small := word_bound (F := F) (n := n) (lenEq ▸ hw.1)
  have distinct := ok.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at distinct
  have length : l₃ s.count = some (usize_value (context_for F) n) := by
    simp [l₃,l₂,Denotation.update,eqb,distinct.2.1,lenEq]
  have position : l₃ s.position = some (usize_value (context_for F) i) := by
    simp [l₃,l₂,l₁,Denotation.update,eqb,distinct.1.1,distinct.1.2,idxEq]
  apply checkIndex_run small bound ok.lenType length position
  intro mid same
  have keep (j : Local) (fresh : j ∉ s.scratch) : mid j = l j := by
    simp [scratch] at fresh
    rw [same j fresh.2.1]
    simp [l₃,l₂,l₁,Denotation.update,eqb,fresh.1,fresh.2.1,fresh.2.2.1]
  have stored : Installed D base homes slots mid := by
    intro i a d h
    rw [show mid a = l a from keep a (fun mem => ok.keep _ mem _ _ _ h rfl)]
    exact inv _ _ _ h
  have cursor : mid s.cursor = some (.ptr (base r)) := by
    rw [same _ (Ne.symm distinct.2.1)]
    simp [l₃,Denotation.update,eqb]
  have get : mid s.position = some (usize_value (context_for F) i) :=
    (same _ distinct.1.1).trans position
  obtain ⟨P,frame,own,split⟩ := cells sources init
  obtain ⟨root,part⟩ := cell_member member
  obtain ⟨rest,cell⟩ := bundle_part (base := base) (own r root) root part
  have full : slots sources init = P r (.ptr (base r)) ∗
      (frame ∗ bundle P base (args.roots.erase r) ∗ carry) := by
    rw [split,bundle_erase root]
    ac_rfl
  rw [full]
  apply with_owned_fact ((own r root).fits _ _ part _ ht)
  intro fits
  have loc := locate_slice cursor get ok.resolve ok.layout fits
  have address := borrow_statement loc fits ok.addrType
  rw [← full,run_body]
  simp only [late_method,is_some,reserving,bind_return address,and_then]
  refine next (offset_by (base r) (i * (layout_for D c).size)) (frame ∗ rest ∗ carry) _
    (stored.preserve (ok.keep _ (by simp [scratch]))) ?_ ?_ ?_
  · intro j fresh
    have ne : j ≠ s.address := by intro eq; apply fresh; simp [scratch,eq]
    simp [Denotation.update,eqb,ne,keep _ fresh]
  · refine ⟨?_,fun _ => rfl⟩
    intro k
    simp [place,with_place,Denotation.read,Denotation.update,eqb,Language.bind,as_pointer,
      ok.resolve]
  · rw [split,cell]; ac_rfl

end Rust.Storage.SliceAccess
