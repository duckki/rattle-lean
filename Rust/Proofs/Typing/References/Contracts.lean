-- Local: Lemmas for cell views, input contracts and call results.
module

public import Rust.Logic.Typing.References.Contracts

@[expose] public section
namespace Rust.Storage.Linear
open Rattle.Language

theorem Distance.bound {m : Distance} {d} (h : m.contains d) : m.minimum ≤ d := by
  cases m <;> simp_all [contains,minimum]

end Rust.Storage.Linear

namespace Rust.References

open Rattle Rattle.Language Rattle.Assertions Rattle.Triples.State Rattle.Ownership
open Rattle.Typing Rattle.Checker Rattle.Sep.Statements Rust.Transfers
open Rattle.Denotation (offset_by)

variable {C : Type} {D : Declarations} {S : Setting (space C)}

theorem ElementIndexing.covers_path {order : ElementIndexing} {lo hi j n : Nat}
    (ok : order.covers lo hi) (left : lo ≤ j) (right : j + hi < n) :
    order.path n j = [.behind,.right] := by
  cases order with
  | grouped | ends => contradiction
  | fromStart count | fromEnd count =>
    cases count with
    | none => contradiction
    | some k =>
      simp only [covers,decide_eq_true_eq] at ok
      simp only [path,slot,Option.any_some,decide_eq_true_eq]
      split <;> first | rfl | omega

theorem CellView.rootFact {cell : CellView} {v : Value}
    (observed : ∀ f ∈ cell.fields, ∃ w, Storage.Linear.follow (some v) f.1 = some w ∧ f.2.accept w)
    (fact : ValueFact) (eq : cell.fact = some fact) : fact.accept v := by
  have mem : ([],fact) ∈ cell.fields := by
    unfold CellView.fact at eq
    obtain ⟨_,_,h,_⟩ := List.lookup_eq_some_iff.mp eq
    simp [h]
  obtain ⟨w,h,ok⟩ := observed ([],fact) mem
  cases Option.some.inj h
  exact ok

theorem CellView.recordRoot {cell : CellView} {v : Value}
    (only : cell.fields = cell.fact.toList.map ([],·))
    (known : ∀ fact, cell.fact = some fact → fact.accept v) :
    ∀ f ∈ cell.fields, ∃ w, Storage.Linear.follow (some v) f.1 = some w ∧ f.2.accept w := by
  rw [only]
  cases h : cell.fact with
  | none => simp
  | some fact =>
    intro f mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨v,rfl,known _ h⟩

theorem CellView.plain_accept (D : Declarations) (t : Concrete) :
    (CellView.mk 0 t none [] []).accept D = HasType D t := by
  funext v
  simp [accept,options,Storage.Linear.admits]

open Rattle.Triples

theorem OperationContracts.empty {L : Logic (space C)} {claim} {args : RegisterTypes} {carry : Pred C}
    (none : args.primitives = []) (silent : ∀ op, args.effects op = false) :
    OperationContracts L claim args carry := by
  refine ⟨?_,?_⟩
  · intro op h
    rw [silent] at h
    contradiction
  intro rest op permitted
  rw [none] at permitted
  cases permitted <;> contradiction

end Rust.References
