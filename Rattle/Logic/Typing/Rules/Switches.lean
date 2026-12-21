-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From typing/src/Rules/Switches.antt and sep/src/Statements/{Symbolic,Steps}.antt.
module

public import Rattle.Logic.Typing.Rules.Accesses
public import Rattle.Logic.Typing.Rules.Control

@[expose] public section
namespace Rattle.Typing.Rules
open Rattle.Assertions Rattle.Language Rattle.Ownership Rattle.Sep.Statements
variable {D : Declarations} {R : Resources.{0}} {S : Setting R}
  {X : Typing D R} {Γ : Context S} {A : Assigned} {s : Stack R}

def all_keys : Arms → List Nat
  | .otherwise _ => []
  | .arm keys _ rest => keys ++ all_keys rest

def ForEachArm (Listed : List Nat → Body → Prop) (Last : Body → Prop) : Arms → Prop
  | .otherwise b => Last b
  | .arm keys b rest => Listed keys b ∧ ForEachArm Listed Last rest

def chosen_arm (bits : Nat) : Arms → Body
  | .otherwise b => b
  | .arm keys b rest => if bits ∈ keys then b else chosen_arm bits rest

theorem for_chosen_arm (Listed : List Nat → Body → Prop) (Last Goal : Body → Prop)
    (bits : Nat) (arms : Arms) (proofs : ForEachArm Listed Last arms)
    (listed : ∀ keys b, bits ∈ keys → Listed keys b → Goal b)
    (other : ∀ b, bits ∉ all_keys arms → Last b → Goal b)
    : Goal (chosen_arm bits arms) := by
  cases arms with
  | otherwise b => exact other b (by simp [all_keys]) proofs
  | arm keys b rest =>
      rw [chosen_arm]
      split
      · exact listed keys b (by assumption) proofs.1
      · rename_i absent
        exact for_chosen_arm Listed Last Goal bits rest proofs.2 listed
          fun b h => other b (by simp [all_keys,absent,h])

abbrev variant_number := Builtin.variant_number

def IsSomeVariant (variants : List Nat) (m : Model) :=
  variant_number m < variants.length ∧ IsOfVariant variants (variant_number m) m

def IsOfVariants (variants : List Nat) : List Nat → Model → Prop
  | [], _ => False
  | [k], m => IsOfVariant variants k m
  | k :: next :: rest, m =>
      IsOfVariant variants k m ∨ IsOfVariants variants (next :: rest) m

theorem of_variants_iff (variants keys : List Nat) (m : Model)
    : IsOfVariants variants keys m ↔ ∃ k ∈ keys, IsOfVariant variants k m := by
  induction keys with
  | nil => simp [IsOfVariants]
  | cons a rest ih =>
      cases rest with
      | nil => simp [IsOfVariants]
      | cons b more =>
          rw [IsOfVariants,ih]; simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]

def each_case {A B C D : Type} (z : A ⊕ B) (f : A → C) (g : B → D) : C ⊕ D :=
  match z with
  | .inl a => .inl (f a)
  | .inr b => .inr (g b)

def not_listed (keys : List Nat) (start count : Nat) :=
  (List.range' start count).filter (fun k => !keys.contains k)

theorem is_other (keys : List Nat) (count k : Nat) (lt : k < count) (h : k ∉ keys)
    : k ∈ not_listed keys 0 count := by
  simp [not_listed,List.mem_range',h,lt]

def few_variants (variants : List Nat) := decide (variants.length ≤ 2 ^ 32)
def Tag : Model → Value → Assertion R := Scalar (.int .u32)
def tag_of (v : Later) : Later := fun π => .number (variant_number (v π))

def with_tag (variants : List Nat) (r : Value) (v : Later) (Γ : Context S) :=
  with_operand Tag r (tag_of v) (with_fact (fun π => IsSomeVariant variants (v π)) Γ)

private theorem selected (F : Frame D) (l : Denotation.Locals) (bits : Nat) (arms : Arms)
    : Denotation.run_arms (context_for F) F.locals arms bits l
      = Denotation.run_body (context_for F) F.locals (chosen_arm bits arms) l := by
  have found (keys : List Nat)
      : is_some (Language.find (eqb bits) keys) = true ↔ bits ∈ keys := by
    induction keys with
    | nil => simp [Language.find,is_some]
    | cons k rest ih =>
        by_cases eq : bits = k
        · subst k; simp [Language.find,is_some,eqb]
        · have ne : eqb bits k = false := by change (bits == k) = false; simp [eq]
          simp [Language.find,ne,eq,ih]
  cases arms with
  | otherwise => rfl
  | arm keys b rest =>
      rw [chosen_arm,Denotation.run_arms,selected F l bits rest]
      cases e : is_some (Language.find (eqb bits) keys) <;> simp [← found,e]

private theorem tag_bits {r : Value} (typed : HasType D (.scalar (.int .u32)) r)
    : ∃ k, Denotation.as_bits r = some k ∧ scalar_model r = .number k := by
  obtain ⟨_,bytes,enc⟩ := typed
  change (int_layout D.target .u32).encode 0 r = some bytes at enc
  cases r <;> try contradiction
  case int ty n =>
    have ok : (eqb_IntTy ty .u32 && fits .u32 n) = true := by
      simp [int_layout,only_if] at enc
      exact Bool.and_eq_true_iff.mpr enc.1
    obtain ⟨same,valid⟩ := Bool.and_eq_true_iff.mp ok
    have eq : ty = .u32 := by cases ty <;> first | rfl | contradiction
    subst ty
    refine ⟨to_bits .u32 n,rfl,?_⟩
    cases n with
    | pos k =>
        change (Nat.ble 0 k && Nat.ble k (2^32-1)) = true at valid
        have le := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp valid).2
        change Model.number k = .number (k % 2^32)
        rw [Nat.mod_eq_of_lt (by omega)]
    | negsuc k =>
        rw [fits] at valid
        have bad := (Bool.and_eq_true_iff.mp valid).1
        change Nat.ble (k+1) 0 = true at bad
        have := Nat.le_of_ble_eq_true bad
        omega

theorem «by_cases» (laws : Holders.Rules S) {x : Nat} {arms : Arms} {tag : Value}
    (variants : List Nat) (v : Later)
    (top : IsOnTop Γ Tag tag (tag_of v) [])
    (code : local_value A x = some (.scalar (.int .u32),tag))
    (valid : Shows Γ (fun π => IsSomeVariant variants (v π)))
    (proofs
      : let Arm :=
          fun keys b =>
            Past X
              (with_fact (fun π => IsOfVariants variants keys (v π)) (with_operands [] Γ))
              A (.before_body b s)
        ForEachArm Arm (Arm (not_listed (all_keys arms) 0 variants.length)) arms)
    : Before X Γ A (.switch (.copy x) arms) s := by
  constructor
  intro ended
  constructor
  constructor
  intro start l knows _
  obtain ⟨read,typed⟩ := knows.each x _ code
  obtain ⟨k,bits,model⟩ := tag_bits (D := D) (r := tag) typed
  let arm := fun keys b =>
    Past X (with_fact (fun π => IsOfVariants variants keys (v π)) (with_operands [] Γ))
      A (.before_body b s)
  let goal := fun b => Past X Γ A (.before_body b s)
  have take (keys : List Nat) (b : Body) (mem : k < variants.length → k ∈ keys)
      (next : arm keys b) : goal b := by
    apply scalar_fact laws top
    apply knowing (Γ := with_fact (fun π => tag_of v π = scalar_model tag) (with_operands [] Γ)) laws (fun π => Γ.Facts π ∧ IsOfVariants variants keys (v π)) _ next
    intro π facts
    have eq : variant_number (v π) = k := Model.number.inj (facts.2.trans model)
    have ok := valid π facts.1
    exact ⟨facts.1,(of_variants_iff _ _ _).mpr ⟨_,eq.symm ▸ mem (eq ▸ ok.1),ok.2⟩⟩
  have next := for_chosen_arm arm (arm (not_listed (all_keys arms) 0 variants.length))
    goal k arms proofs (fun keys b h => take keys b fun _ => h)
      (fun b h => take _ b fun lt => is_other _ _ _ lt h)
  have run := (from_settled (next.executes ended)).it start l knows trivial
  simp only [code_at,Denotation.run_statement,Denotation.read,read,Language.bind,bits,
    Denotation.or_fault,Triples.Bind.pure_bind,selected]
  exact run

end Rattle.Typing.Rules
