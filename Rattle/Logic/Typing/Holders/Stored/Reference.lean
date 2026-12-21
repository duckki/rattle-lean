-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/types/src/Tracking.antt
-- Reference: rattle/logic/types/src/Rules/Inclusion.antt
-- Reference: rattle/logic/types/src/Stored/Inclusion.antt
-- Reference: rattle/logic/ownership/src/Stored/Setting.antt
-- Reference: rattle/logic/typing/src/Holders/Reference.antt
module

public import Rattle.Logic.Ownership.Observing
public import Rattle.Logic.Typing.Holders.Borrow
public import Rattle.Logic.Typing.Holders.Stored.Basic

@[expose] public section
namespace Rattle.Typing.Holders.Stored
open Rattle.Assertions Rattle.Triples.State Rattle.Ownership Rattle.Ownership.Stored
variable {C : Type} (interpret : C → Pred C) (D : Language.Declarations)
  (m : RunClaims) (contracts : Contracts C)

local notation "S" => setting interpret D m contracts
local notation "M" => stored_model interpret D m contracts

-- Two halves of the same note agree on the equation. The observations
-- must then agree on its value in at least one common valuation.
theorem tracks_agree (γ : Nat) (x y : Model)
    : Entails (tracks M S γ x ∗ tracks M S γ y) (given (x = y) emp) := by
  rintro u r ⟨a,b,j,⟨e,hx⟩,f,hy⟩
  have together := interchange (P := var C .notes γ (.half .whole) e)
    (Q := observed C (fun π => x = note_value π e))
    (X := var C .notes γ (.half .whole) f)
    (Y := observed C (fun π => y = note_value π f)) u r ⟨a,b,j,hx,hy⟩
  obtain ⟨_,c,_,⟨_,_,k,h,g⟩,facts⟩ := together
  obtain ⟨_,eq,_⟩ := (k Table.notes γ 0 0).sub (h γ 0 0) (g γ 0 0)
  simp only [Ghost.fragment,ite_true] at eq
  have same : e = f := by cases eq; rfl
  subst f
  have agree : (observed C (fun _ => x = y)).holds u c :=
    both (fun _ h g => h.trans g.symm) u c facts
  obtain ⟨⟨_,yes⟩,_⟩ := observed_possible _ u c agree
  exact ⟨yes,trivial⟩

theorem borrowed_at (it : ReferenceType (space C)) (γ : Nat) (x : Model)
    : Entails (fborrowed M S it.target γ ∗ tracks M S γ x)
        (it.target.full x ∗ tracks M S γ x ∗ tracks M S γ x) :=
  Holders.borrowed_at M S it γ x (fun y => tracks_agree interpret D m contracts γ y x)

-- Fractional inclusion witnesses are registry entries accompanied by
-- visibility. Duplicating them does not duplicate a live token.
theorem fraction_twice (κ : Lifetime) (Φ : Share → Formula C)
    : Entails (fractured_loan C κ Φ) (fractured_loan C κ Φ ∗ fractured_loan C κ Φ) := by
  rintro u r ⟨i,v,_,_,j,entry,seen⟩
  have copy := Ghost.twice (F := schema C) (i := Table.fractions) i (κ,Φ,v)
  obtain ⟨x,y,k,left,right⟩ := copy u r (discard u r ⟨_,_,j,entry,seen⟩)
  exact ⟨x,y,k,⟨i,v,x,_,(space C).right_unit x,left,seen⟩,
    i,v,y,_,(space C).right_unit y,right,seen⟩

theorem propped_twice (κ : Lifetime) (a : Nat)
    : Entails (propped C κ a) (propped C κ a ∗ propped C κ a) := by
  rintro u r ⟨α,q,h,t⟩
  obtain ⟨x,y,k,left,right⟩ :=
    fraction_twice (C := C) α (fun s => .alive a (share_of s q)) u r t
  exact ⟨x,y,k,⟨α,q,h,left⟩,α,q,h,right⟩

theorem included_twice (κ β : Lifetime)
    : Entails (included S κ β) (included S κ β ∗ included S κ β) := by
  have duplicate (reasons : List Nat) (α : Lifetime)
      : Entails (included_by S reasons α β)
          (included_by S reasons α β ∗ included_by S reasons α β) := by
    induction reasons generalizing α with
    | nil =>
        exact fun _ r h => ⟨r,_,(space C).right_unit _,h,h.choose,trivial⟩
    | cons a rest ih =>
        exact (frame (propped_twice α a) (ih (a :: α))).then' interchange
  rintro u r ⟨reasons,h⟩
  obtain ⟨a,b,j,h₁,h₂⟩ := duplicate reasons κ u r h
  exact ⟨a,b,j,⟨reasons,h₁⟩,reasons,h₂⟩

theorem way_out_lasts (it : ReferenceType (space C)) (σ : Token) (a : Access)
    (o : Opening σ a)
    : Entails (way_out M S it σ a o.token)
        (included S it.lifetime a.lifetime ∗ way_out M S it σ a o.token) :=
  Holders.way_out_lasts M S it σ a o (included_twice interpret D m contracts)

end Rattle.Typing.Holders.Stored
