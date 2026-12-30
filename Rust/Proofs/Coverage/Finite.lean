-- Local: Check a dispatch loop on a finite cover of an integer parameter.
module

public import Rust.Proofs.Coverage.Control

@[expose] public section
namespace Rust.Coverage.Control
open Rattle Rattle.Integers Rattle.Language Rattle.Sep.Statements Rattle.Denotation
open Rust.Storage Rust.Storage.Linear Rust.References Rust.Transfers Rust.Borrow.Flow

variable {D : Declarations} {F : Frame D} {s : Source} {f : Language.Function}
  {args : RegisterTypes} {count : Nat}

/-- Cut points are hints only. Splitting a list can neither omit nor invent
    a value, even if the proposed cut points repeat or arrive out of order. -/
def chunks : List Nat → List Nat → List (List Nat)
  | [],xs => [xs]
  | k :: ks,xs => xs.takeWhile (· < k) :: chunks ks (xs.dropWhile (· < k))

theorem chunks_flatten (ks xs : List Nat) : (chunks ks xs).flatten = xs := by
  induction ks generalizing xs with
  | nil => simp [chunks]
  | cons k ks ih =>
    simp only [chunks,List.flatten_cons,ih]
    exact List.takeWhile_append_dropWhile ..

def intervals (t : IntTy) (cuts : List Nat) : List (List Value) :=
  (chunks cuts (List.range (2 ^ width t))).map fun xs => xs.map fun n => .int t (.pos n)

theorem covers {t : IntTy} (unsigned : is_signed t = false) (cuts : List Nat)
    (v : Value) (typed : HasType D (.scalar (.int t)) v) :
    ∃ vs ∈ intervals t cuts, v ∈ vs := by
  obtain ⟨z,rfl⟩ := integer_input typed
  have fit := integer_typed_iff.mp typed
  cases z with
  | negsuc n =>
    simp [fits,min_value,unsigned,leb_ℤ,positive_part,negative_part,leb,Nat.ble_eq] at fit
  | pos n =>
    simp only [fits,Bool.and_eq_true] at fit
    have le := fit.2
    simp [max_value,unsigned,leb_ℤ,positive_part,negative_part,leb,Nat.ble_eq] at le
    have lt : n < 2 ^ width t := by
      have : 0 < 2 ^ width t := Nat.pow_pos (by decide)
      omega
    have member := List.mem_range.mpr lt
    rw [← chunks_flatten cuts (List.range (2 ^ width t))] at member
    obtain ⟨xs,hit,mem⟩ := List.mem_flatten.mp member
    exact ⟨_,List.mem_map.mpr ⟨xs,hit,rfl⟩,List.mem_map.mpr ⟨n,mem,rfl⟩⟩

def checkFinite (frame : Frame D) (s : Source) (f : Language.Function) {args : RegisterTypes}
    (calls : DirectCalls args) (count : Nat) (hints : Hints) (i : Local) (t : IntTy)
    (cuts : List Nat) : Bool :=
  holdersMatch frame s f args &&
    decide (i < f.parameters.length ∧ local_type frame i = some (.scalar (.int t)) ∧
      is_signed t = false ∧ width t ≤ 8) &&
    (intervals t cuts).all fun vs =>
      (prologue frame s f calls count {hints with domains := [(i,vs)]}
        (frame.locals.length * 2 + 2) [] ((start f.parameters.length).note i (some vs)) f.body).isSome

theorem finite_sound {calls : DirectCalls args} {hints i t cuts}
    (ok : checkFinite F s f calls count hints i t cuts) :
    WellTyped F s f (.registers args) := by
  simp only [checkFinite,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨roots,live,ty,unsigned,_⟩,parts⟩ := ok
  refine ⟨holdersMatch_sound roots,.dispatcher (count := count) .registers
    (.partition (intervals t cuts) (decide_eq_true live) ty (covers unsigned cuts) ?_)⟩
  intro vs mem
  obtain ⟨p,_⟩ := Option.isSome_iff_exists.mp (parts vs mem)
  exact p.down

end Rust.Coverage.Control
