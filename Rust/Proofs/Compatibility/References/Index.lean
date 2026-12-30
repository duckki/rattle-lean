-- Local: Relate the discriminant of a checked usize to the actual array offset.
module

public import Rust.Proofs.Compatibility.References.Operations
public import Rust.Logic.Typing.References.Dispatch

@[expose] public section
namespace Rust.References
open Rattle Rattle.Integers Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.Borrow.Places

variable {D : Declarations} {v : Value} {F : Frame D} {l : Locals}

/-- A switch uses integer bits, while element_of reads a nonnegative
    machine word. On a well-typed usize the two agree on both targets. -/
theorem usize_index (typed : HasType D (.scalar (.int (unsigned_word D.target))) v)
    : ∃ n, as_bits v = some n ∧ as_usize (context_for F) v = some n := by
  obtain ⟨_,bytes,enc⟩ := typed
  cases v with
  | int t x =>
      change only_if (eqb_IntTy t (unsigned_word D.target) && fits (unsigned_word D.target) x) _ = some _ at enc
      cases eq : eqb_IntTy t (unsigned_word D.target) <;>
        cases h : fits (unsigned_word D.target) x <;>
        simp [eq,h,only_if] at enc
      have widthEq : width t = width (unsigned_word D.target) := by
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp eq).1
      cases x with
      | negsuc n =>
          unfold unsigned_word at h
          generalize D.target.pointer_size = size at h ⊢; cases size <;> simp [fits,min_value,is_signed,leb_ℤ,positive_part,negative_part,leb] at h
      | pos n =>
          refine ⟨n,?_,?_⟩
          · have below : n < 2 ^ width (unsigned_word D.target) := by
              unfold unsigned_word at h ⊢
              generalize D.target.pointer_size = size at h ⊢; cases size <;>
                simp [fits,max_value,is_signed,width,leb_ℤ,positive_part,negative_part,leb] at h ⊢ <;> omega
            exact congrArg some (Nat.mod_eq_of_lt (by rw [widthEq]; exact below))
          · simp [as_usize,as_number,context_for,eq,only_if]
  | _ => contradiction

open Rattle.Assertions Rattle.Triples Rattle.Triples.State Rust.Proofs Rust.Transfers
open Rust.Borrow.Flow Rust.Compatibility

variable {C : Type} {src : Source} {args : RegisterTypes} {starts : Locations}
  {keys : List Nat} {i index n : Nat} {place : Place} {path : Path} {c : Concrete}
  {xs : List Action} {body : Body} {s : Point} {f : Language.Function}
  {base : Local → Pointer} {P : Local → Value → Pred C} {L : Logic (space C)}
  {m : RunClaims} {claim : Claim} {carry : Pred C} {post : Flow → Pred C}
  {edge : Locations → Local → Nat → Prop}

private theorem ArrayCells.locate (cells : ArrayCells F args starts keys i place path c)
    (ptr : l i = some (.ptr (offset_by (base (starts i).1) (starts i).2)))
    (get : l index = some v) (word : as_usize (context_for F) v = some n)
    (hit : is_some (Language.find (eqb n) keys) = true)
    : ∃ off,
        (off,c) ∈ args.cellsAt (starts i).1
        ∧ Located F l (.element_of place (.copy index))
            (offset_by (base (starts i).1) off) c := by
  obtain ⟨count,start,shape,fields,types,proj,layout,sh,fs,ts,parts⟩ := cells
  obtain ⟨_,part,field,ty,mem⟩ := parts n hit
  have root := proj.relative ptr
  refine ⟨_,mem,?_,root.align⟩
  intro k
  rw [with_place]
  simp only [Denotation.read,get,Language.bind,word,root.resolve,with_field,with_layout]
  change (match layout_of D (.array_of c count) with | some l => _ | none => _) = _
  unfold HasLayout at layout
  rw [layout]
  simp [context_for,sh,fs,ts,field,ty,offset_by,Nat.add_assoc]

theorem Indexed.run (op : Indexed F f src args edge starts index keys xs body)
    (machine : L.machine_state = machine_state C m)
    (own : ∀ i ∈ args.roots, Footprint D (P i) (args.cap i) (args.fields i))
    (typed : ∀ i ∈ args.roots, HasType D (.scalar .non_null) (.ptr (base i)))
    (calls : CallContracts D L claim args carry)
    (pending : Pending F src f args.cap base s starts l xs)
    (result
      : ∀ w,
          HasType D F.result w
          → Entails (bundle P base args.roots ∗ carry) (post (.returning w)))
    (jump : Continue F src args.cap base edge s (bundle P base args.roots ∗ carry) post)
    (bound : index < (local_types f).length)
    (idx : local_type F index = some (.scalar (.int (unsigned_word D.target))))
    (get : l index = some v) (word : as_usize (context_for F) v = some n)
    (hit : is_some (Language.find (eqb n) keys) = true)
    : Triple L claim (bundle P base args.roots ∗ carry)
        (run_body (context_for F) F.locals body l) post := by
  cases op with
  | @load i j t place path c xs tail cells layout tmp dest plain out ops =>
      obtain ⟨_,_,_,access⟩ := pending.register (mode := false) bound idx
      obtain ⟨ptr,write⟩ := access.load
      obtain ⟨off,mem,loc⟩ := cells.locate ptr get word hit
      obtain ⟨root,field⟩ := cell_member mem
      obtain ⟨rest,split⟩ := bundle_part (base := base) (own _ root) root field
      rw [run_body,split,sep_assoc]
      apply bind_when (Read.load_statement machine loc layout tmp)
      rintro _ ⟨a,ha,rfl⟩
      let l' := Denotation.update l t a
      have copy := assign_value (l := l') (rv := .operand (.copy t)) dest ha
        (by simp [evaluate,Denotation.read,l',Denotation.update,eqb]) (fun _ => rfl)
      change Triple _ _ _ (run_body _ _ (.assign j (.operand (.copy t)) ⨾ _) l') _
      rw [← sep_assoc,← split,run_body]
      simp only [late_method,is_some,reserving,bind_return copy,and_then]
      exact ops.run machine own typed calls
        ((write.scratch plain tmp ha).assign out dest ha) result jump
  | store cells layout storable input ops =>
      obtain ⟨a,value,ha,read⟩ := input.read pending
      obtain ⟨_,_,_,access⟩ := read.register (mode := false) bound idx
      obtain ⟨ptr,mutable,next⟩ := access.store
      obtain ⟨off,mem,loc⟩ := cells.locate ptr get word hit
      obtain ⟨root,field⟩ := cell_member mem
      obtain ⟨rest,split⟩ := bundle_part (base := base) (own _ root) root field
      rw [mutable] at split
      rw [run_body,split,sep_assoc]
      apply bind_when (Write.store_statement machine loc layout storable value ha)
      rintro _ rfl
      rw [← sep_assoc,← split]
      exact ops.run machine own typed calls next result jump

end Rust.References
