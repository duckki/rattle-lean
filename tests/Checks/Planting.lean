-- Local: Lean regression checks for Rattle planting.
import Rattle.Logic.Checker.Planting

namespace Tests.Planting
open Rattle Rattle.Assertions Rattle.Checker Rattle.Checker.Planting
  Rattle.Language Rattle.Ownership Rattle.Typing Rattle.Typing.Holders

private def D : Declarations :=
  ⟨x86_64, ⟨1⟩, fun _ => none, fun _ => none, 0, fun _ => none⟩

private def p : Pointer := ⟨16,.no_provenance⟩
private def κ : Regions := fun i => [7 + i]

example : picked κ ⟨0,[2,1]⟩ 0 = [8] := rfl
example : picked κ ⟨0,[2,1]⟩ 2 = [] := rfl
example : field_pointer D (.array_of (.scalar .bool) 3) 0 2 p = ⟨18,.no_provenance⟩ := rfl

example : field_value 1 (.next_value .unit (.next_value (.ptr p) .no_values)) = .ptr p :=
  rfl

variable {R : Resources.{0}} {S : Setting R} (Z : Scene D S) (T : Descriptions R)
private def it : Scheme := ⟨1,[1]⟩

private def types (t : Descriptions R) : Descriptions R :=
  {
    t with
      kind :=
        fun i =>
          match i with
          | 0 => .mut it
          | 1 => .data [[it],[]]
          | 2 => .array it 2
          | 3 => .slice it
          | 4 => .dyn false
          | _ => .whole
      projects := fun i => if i = 5 then some it else none
      pins := fun i => if i = 1 then some (fun _ _ => true) else none
  }

private inductive Shape where
  | leaf
  | pin
  | pair
  | elements
  | object
  | part
  | ref

private def shape {c : Cell R} : Tree R c → Shape
  | .leaf _ => .leaf
  | .pin .. => .pin
  | .pair .. => .pair
  | .elements .. => .elements
  | .object .. => .object
  | .part .. => .part
  | .ref .. => .ref

-- The cutoff and the direction of the outlives check both matter.
example : shape (planted Z (types T) [7] 0 0 κ (.in_value (.ptr p))) = .leaf := rfl
example : shape (planted Z (types T) [8] 2 0 κ (.at_pointer p)) = .leaf := rfl
example : shape (planted Z (types T) [8,7] 1 0 κ (.in_value (.ptr p))) = .ref := rfl

example
    : planted Z (types T) [7] 2 0 κ (.at_pointer p)
      = plain _ (fun q => T.stored 0 κ p (.ptr q))
          (fun q => ⟨_, thin Z (types T) (whole Z) 0 κ it (.ptr q)⟩) :=
  rfl

example : shape (planted Z (types T) [] 1 1 κ (.in_value .unit)) = .part := rfl
example : shape (planted Z (types T) [] 1 2 κ (.in_value .unit)) = .leaf := rfl
example : shape (planted Z (types T) [] 1 2 κ (.at_pointer p)) = .part := rfl
example : shape (planted Z (types T) [7] 1 3 κ (.at_pointer p)) = .part := rfl
example : shape (planted Z (types T) [7] 1 4 κ (.in_value .unit)) = .part := rfl
example : shape (pinned_tree Z (types T) [7] 1 κ p) = .part := rfl
example : shape (local_tree Z (types T) [7] 5 κ (.ptr p)) = .ref := rfl
example : shape (local_tree Z (types T) [7] 5 κ .unit) = .leaf := rfl

example : shape (field_tree Z (types T) [7] κ it p true) = .pin := rfl
example : shape (field_tree Z (types T) [7] κ it p false) = .part := rfl
example : IsPresent dropped_in_place := ⟨rfl,rfl⟩

example : ¬ IsReadable dropped_in_place :=
  fun h => Bool.false_ne_true (without_here h).2.2.1.symm

example (E F : Atoms) : ¬ Fits E clean F dropped_in_place := by
  intro h
  cases (h.at_path []).guard

-- Both the local and stored wrappers descend exactly once. The object
-- then passes the loans unchanged to the hidden reference.
example
    : planted Z (types T) [7] 1 4 κ (.at_pointer p)
      = plain _ (T.stored 4 κ p) (fun v => ⟨_,object Z (types T) 4 κ false v⟩) :=
  rfl

example (v : Value)
    : planted Z (types T) [7] 1 4 κ (.in_value v)
      = plain _ (no_shell R) (fun _ => ⟨_,object Z (types T) 4 κ false v⟩) :=
  rfl

example (d : ObjectView R Hidden) (form : ∀ x q, Form (d.thin x q))
    (r : Value) (w : Words d.concrete r) (tag : Model) (v : Later)
    (E : Atoms) (s : Scope) (L : Loans)
    : (object_form d r S form).apart E s L (w,tag,v)
      = someA (fun x => d.table x tag w.table ∗ holding S (form x w.address) E s L v) :=
  rfl

example (d : ObjectView R Hidden) (m : Model) (u : Machine.View) (a : R.Carrier)
    : ¬ ((object_cell d .unit).full m).holds u a := by
  rintro ⟨⟨_,_,bad⟩,_⟩
  cases bad

example (d : ObjectView R Hidden) (noneListed : ∀ x, ¬ d.listed x)
    (r : Value) (m : Model) (u : Machine.View) (a : R.Carrier)
    : ¬ ((object_cell d r).full m).holds u a := by
  rintro ⟨_,x,_,_,_,_,_,_,⟨listed,_⟩,_⟩
  exact noneListed x listed

-- The tail of a product sits below the right edge.
example (x : Nat → Scheme → Packed R)
    : (fields [it,it] x).2 = .pair (x 0 it).2 (.pair (x 1 it).2 (.leaf (nil_cell R))) :=
  rfl

section Elements
variable {cell : Pointer → Cell R} (form : ∀ p, Form (cell p))
  (addr : Nat → Pointer) (E : Atoms) (s : Scope) (L : Loans) (v : Later)

-- The first and second element use the very same loan tree.
example
    : (elements_form S form 2 addr).apart E s L v
      = (holding S (form (addr 0)) E s (below .left L) (fun π => left_of (v π))
          ∗ ((holding S (form (addr 1)) E s (below .left L)
                  (fun π => left_of (right_of (v π)))
                ∗ ends_as S (fun π => right_of (right_of (v π))) (fun _ => nil))
              ∗ S.observed (fun π => IsPair (right_of (v π)))))
        ∗ S.observed (fun π => IsPair (v π)) :=
  rfl

example : (elements_form S form 0 addr).apart E s L v = ends_as S v (fun _ => nil) := rfl

-- Open the array then select the second element. The stored continuation
-- must accept any replacement with compatible loans.
example (B : Holders.Rules S) (h : ∀ q, Holder S [] (form q)) (σ : Token)
    (ok : IsPresent L)
    : Steps S E σ (holding S (elements_form S form 2 addr) E s L v)
        (holding S (form (addr 1)) E s (below .left L) (fun π => field_model 1 (v π))
          ∗ other_elements S form E s (below .left L) 2 addr 1 v
          ∗ S.observed (fun π => v π = with_field 1 (field_model 1 (v π)) (v π))) :=
  finish (enter_elements B form 2 addr E σ s L v ok)
    (one_element h B E s (below .left L) 2 addr 1 v (by decide))

example (B : LoanRules S) (each : ∀ q, Tree R (cell q)) (n : Nat)
    (h : ∀ q, Laws S [] (each q))
    : Certified S [] (elements_cell cell n addr) :=
  certify B [] (.elements each n addr) h

end Elements

-- At the cutoff the local is whole even if the type could open.
example : ((planters Z (types T) [7] 0).1 0 κ).lent = fun _ _ _ => emp := rfl
example : ((planters Z (types T) [8] 3).1 0 κ).lent = fun _ _ _ => emp := rfl
example : ((planters Z (types T) [7] 3).1 0 κ).lent = T.local_lent 0 κ := rfl
example : (local_plan Z (types T) [7] 5 κ (.ptr p)).1 = T.local_lent 5 κ (.ptr p) := rfl
example : (local_plan Z (types T) [7] 5 κ .unit).1 = fun _ _ => emp := rfl

-- The two-variant entry mentions its own type. The proof works at every
-- finite depth without a separate hypothesis about recursive fields.
example (B : Holders.Rules S) (h : Entries Z (types T)) (depth : Nat) (v : Value)
    : Laws S [7] (planted Z (types T) [7] (depth + 1) 1 κ (.in_value v)) :=
  planted_ok B h [7] (depth + 1) 1 κ (.in_value v)

private def tagOnly : Part R Nat :=
  ⟨id,fun _ => ⟨emp,fun _ => emp⟩,fun k _ => .number k,id,fun _ _ => True⟩

-- Forgetting a field on recombination cannot satisfy the new projection law.
example (C : Cell R) (children : Nat → Cell R) : ¬ IsPart tagOnly S C children := by
  intro law
  have bad : Model.number 0 = Model.number 1 := law.content_is 0 (.number 1)
  contradiction

end Tests.Planting
