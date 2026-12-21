-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/compiler/body/specs/Erasure.antt

module

public import Rattle.Compiler.Body.Syntax
public import Rattle.Compiler.Body.Intrinsics

@[expose] public section
namespace Rattle.Typed

open Language (FunctionId ImplId TermIndex TraitId TypeId)

structure LangItems where
  drop : TraitId
  future : TraitId
  ref_slice : TypeId
  mut_slice : TypeId
  ref_dyn : TypeId
  mut_dyn : TypeId
  box_dyn : TypeId
  bare_pointers : List TypeId
  vectors : List TypeId
  own_method : ImplId → Nat → Option FunctionId
  intrinsics : FunctionId → Option Intrinsic
  free_dyn : FunctionId

def is_marker_parameter : Parameter → Bool
  | .marker_parameter _ => true
  | _ => false

def intern (term : Language.Term) (made : List Language.Term)
    : Nat × List Language.Term :=
  let position := made.idxOf term
  (position, if position < made.length then made else made ++ [term])

def is_marker (table : Table) (ty : Ty) : Bool :=
  table.parameters[ty]?.any is_marker_parameter
  || match term_at table ty with
      | some (.impl_marker ..) | some (.marker_part ..) | some (.built_in_marker ..) =>
          true
      | _ => false

def is_slice (lang : LangItems) (table : Table) (ty : Ty) : Bool :=
  match term_at table ty with
  | some (.named id _) => id == lang.ref_slice || id == lang.mut_slice
  | _ => false

def applied_to (table : Table) : Term → List Ty
  | .apply _ _ arguments => arguments.terms.filter (!is_marker table ·)
  | _ => []

-- A family's parts start with its arguments and the outer witness.
def hidden_parts (table : Table) (witness : Witness) : Nat :=
  match term_at table witness with
  | some t@(.apply ..) => (applied_to table t).length + 1
  | _ => 0

def erase_named (lang : LangItems) (id : TypeId) (args : List TermIndex)
    : Language.Term :=
  match args with
  | [lane,count] =>
      if lang.vectors.contains id then .simd_term lane count else .named_term id args
  | _ => .named_term id args

def erase_arguments (table : Table) (number_of : Ty → TermIndex) (args : Arguments)
    : List TermIndex :=
  (args.terms.filter (!is_marker table ·)).map number_of

def erase_term (lang : LangItems) (table : Table) (number_of : Ty → TermIndex)
    : Term → Language.Term
  | .scalar ty => .type_term ty
  | .reference .. | .function_type .. => .type_term .non_null
  | .pointer .. => .type_term .raw_pointer
  | .array elem count => .array_term (number_of elem) (number_of count)
  | .maybe_uninit ty => .type_term (.maybe_uninit (.generic (number_of ty)))
  | .named id args =>
      if lang.bare_pointers.contains id then
        .type_term .non_null
      else
        erase_named lang id (erase_arguments table number_of args)
  | .number n => .const_term n
  | .impl id args => .impl_term id (erase_arguments table number_of args)
  | .part w i | .apply w i _ => .part_term (number_of w) (i + hidden_parts table w)
  | .dyn_table id self witnesses => .impl_term id ((self :: witnesses).map number_of)
  | .dyn .. | .impl_marker .. | .marker_part .. | .built_in_marker .. => .type_term .unit

def parameters_before (table : Table) (ty : Ty) : Nat :=
  ((table.parameters.take ty).filter (!is_marker_parameter ·)).length

def number_by (table : Table) (positions : List Nat) (ty : Ty) : TermIndex :=
  let count := table.parameters.length
  parameters_before table ty
  + if ty < count then 0 else positions[ty - count]?.getD table.terms.length

def erase_next (lang : LangItems) (table : Table) (number_of : Ty → TermIndex)
    (term : Term) (made : List Language.Term)
    : Nat × List Language.Term :=
  let (pos, terms) := intern (erase_term lang table number_of term) made
  let family := parameters_before table table.parameters.length + pos
  match applied_to table term with
  | [] => (pos, terms)
  | own => intern (.apply_term family (own.map number_of)) terms

def erase_terms (lang : LangItems) (table : Table)
    : List Term → List Nat → List Language.Term → List Nat × List Language.Term
  | [], positions, made => (positions, made)
  | first :: rest, positions, made =>
      let (pos, terms) := erase_next lang table (number_by table positions) first made
      erase_terms lang table rest (positions ++ [pos]) terms

-- The full index map includes terms used only by the compiler. MIR gets just the prefix.
def term_index (lang : LangItems) (table : Table) : Ty → TermIndex :=
  number_by table (erase_terms lang table table.terms [] []).1

def erase_table (lang : LangItems) (table : Table) : Language.Generics :=
  ⟨
    parameters_before table table.parameters.length,
    (erase_terms lang table (table.terms.take table.in_mir) [] []).2
  ⟩

def erase_by (lang : LangItems) (table : Table) (index : Ty → TermIndex) (ty : Ty)
    : Language.Ty :=
  match (term_at table ty).map (erase_term lang table index) with
  | some (.type_term (.maybe_uninit _)) => .generic (index ty)
  | some (.type_term plain) => plain
  | _ => .generic (index ty)

def erase (lang : LangItems) (table : Table) : Ty → Language.Ty :=
  erase_by lang table (term_index lang table)

end Rattle.Typed
