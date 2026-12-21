-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From typing/src/Rules/Variables.antt and ownership/src/References.antt.
module

public import Rattle.Logic.Typing.Rules.Accesses

@[expose] public section
namespace Rattle.Ownership
open Rattle.Language

def block_model : Provenance → Model
  | .to_block id => .number (id + 1)
  | _ => .number 0

def pointer_model (p : Pointer) : Model :=
  .pair (.number p.address) (block_model p.provenance)

def scalar_model : Value → Model
  | .bool b => .number (cond b 1 0)
  | .int _ (.pos n) => .number n
  | .int ty n => .pair (.number 0) (.number (to_bits ty n))
  | .float _ bits | .maybe_nan _ (some bits) => .number bits
  | .maybe_nan _ none => .pair (.number 0) (.number 0)
  | .ptr p => pointer_model p
  | _ => .number 0

end Rattle.Ownership

namespace Rattle.Typing.Rules
open Rattle.Assertions Rattle.Language Rattle.Ownership Rattle.Sep.Statements
variable {D : Declarations} {R : Resources.{0}} {S : Setting R}
  {X : Typing D R} {Γ : Context S} {g : Assigned × Position R}
  {T U : Model → Value → Assertion R} {r : Value} {v : Later} {rest : List (Evaluated R)}

-- The interpreted ownership of a built-in scalar. The separate MIR
-- operand check establishes whether the value has the required type.
def Scalar (_ty : Ty) (m : Model) (r : Value) : Assertion R :=
  given (m = scalar_model r) emp

def IsOnTop (Γ : Context S) (T : Model → Value → Assertion R) (r : Value) (v : Later)
    (rest : List (Evaluated R)) :=
  Γ.operands = ⟨T,r,v⟩ :: rest

theorem pop (top : IsOnTop Γ T r v rest)
    : Entails (operands S Γ.operands)
        (valued S (fun m => T m r) v ∗ operands S rest) := by
  rw [top]
  exact entails_refl _

def with_variable (x : Nat) (h : Holding S) (Γ : Context S) :=
  with_variables ((x,h) :: all_but x Γ.variables) Γ

def storage_at (D : Declarations) (S : Setting R) (c : Concrete) (p : Pointer) :=
  ("storage", S.stack_allocation p (layout_for D c).size)

theorem knowing (laws : Holders.Rules S) (P : Ends → Prop) (shows : Shows Γ P)
    (next : Derivation X {Γ with Facts := P} g)
    : Derivation X Γ g :=
  going_on next
    fun _ =>
      frame (entails_refl _)
        (frame (entails_refl _)
          (frame (entails_refl _)
            (frame (Holders.observation laws shows) (entails_refl _))))

theorem by_unreachable
    (possible : ∀ P, Entails (S.observed P) (given (∃ π, P π) emp))
    (shows : Shows Γ (fun _ => False))
    : Derivation X Γ g := by
  constructor
  intro ended
  constructor
  apply refute
  have bad : Entails (S.observed Γ.Facts) never := by
    intro u b h
    obtain ⟨⟨π,f⟩,_⟩ := possible _ u b h
    exact shows π f
  have drop {P Q : Assertion R} : Entails (P ∗ Q) Q :=
    (Holders.same (sep_comm P Q)).then' discard
  exact drop.then' (drop.then' (drop.then' (discard.then' bad)))

theorem by_constant (laws : Holders.Rules S) (ty : Ty) (r : Value)
    (next : Derivation X (with_operand (Scalar ty) r (fun _ => scalar_model r) Γ) g)
    : Derivation X Γ g := by
  have fresh : Entails emp (valued S (fun m => Scalar ty m r) fun _ => scalar_model r) :=
    (show Entails emp (Scalar ty (scalar_model r) r) from fun _ _ _ => ⟨rfl,trivial⟩).then'
      (Holders.valued_at laws (fun m => Scalar ty m r) (scalar_model r))
  apply going_on next
  intro ended
  have push : Entails (operands S Γ.operands) (_ ∗ operands S Γ.operands) :=
    (Holders.same (emp_sep _).symm).then' (frame fresh (entails_refl _))
  exact frame (entails_refl _) (frame (entails_refl _) (frame push (entails_refl _)))

theorem by_coerce (top : IsOnTop Γ T r v rest)
    (subtype : ∀ m a, Entails (T m a) (U m a))
    (next : Derivation X (with_operand U r v (with_operands rest Γ)) g)
    : Derivation X Γ g := by
  have convert : Entails (valued S (fun m => T m r) v) (valued S (fun m => U m r) v) := by
    rintro u b ⟨m,h⟩
    exact ⟨m,frame (subtype m r) (entails_refl _) u b h⟩
  exact going_on next fun _ =>
    frame (entails_refl _) (frame (entails_refl _) (frame
      ((pop top).then' (frame convert (entails_refl _))) (entails_refl _)))

-- A local shape supplies a holder for the evaluated value's ownership.
-- Defining a local consumes the operand and replaces any previous holding.
theorem define {ϝ : Lifetime} (laws : Holders.Rules S)
    (world : S.logic.world = S.world) (promise : PromisesModel S outermost)
    (x : Nat) (H : Bare S ϝ) (top : IsOnTop Γ T r v rest)
    (shape : H.cell.full = fun m => T m r)
    (next : Derivation X (with_variable x (held_by H clean v) (with_operands rest Γ)) g)
    : Derivation X Γ g := by
  constructor
  intro ended
  let E := atoms_of Γ ended
  let σ := with_atoms Γ.live Γ.token
  let value := valued S (fun m => T m r) v
  let place := held_variable S E outermost (held_by H clean v)
  have store : Steps S E σ value place := by
    unfold value valued
    apply Holders.cases_step
    intro m
    have put := put_whole (E := E) (σ := σ) laws promise H v m
    rw [shape] at put
    exact put
  let tail := operands S rest ∗ S.observed Γ.Facts ∗ X.carried ∗ held Γ.others ∗
    reserves S Γ.most_guards Γ.live Γ.token (tally Γ.guards)
  constructor
  apply (next.it ended).it.update
  rw [world]
  have before : S.world ∗ held (hypotheses X Γ ended)
      = ((S.world ∗ tools S E σ) ∗ value) ∗ variables S E Γ.variables ∗ tail := by
    unfold IsOnTop at top
    simp only [hypotheses,besides_variables,held,top,operands,sep_emp,tail,E,σ,value]
    ac_rfl
  rw [before]
  apply Entails.then' (frame (entails_refl _) (frame (variable_dropped E x Γ.variables)
    (entails_refl tail)))
  apply upd_then (upd_frame store)
  apply preserve
  apply Holders.same
  simp only [with_variable,with_variables,with_operands,hypotheses,besides_variables,held,
    atoms_of,variables, sep_emp,tail,E,σ,place]
  ac_rfl

theorem by_assign {A : Assigned} {x : Nat} {rhs : Rvalue} {c : Concrete} {s : Stack R}
    (dest : local_type X.frame x = some c) (code : Computes X.frame A rhs c r)
    (next : Past X Γ ((x,(c,r)) :: A) s)
    : Before X Γ A (.assign x rhs) s :=
  ⟨fun ended =>
    ⟨assigning (X := activation S X) (A := A) (s := s) (P := held (hypotheses X Γ ended))
      dest code (next.executes ended)⟩⟩

end Rattle.Typing.Rules
