-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/denotation/src/Expressions.antt

module

public import Rattle.Logic.Semantics.Denotation.Context
public import Rattle.Logic.Semantics.Denotation.Intrinsics
public import Rattle.Logic.Semantics.Denotation.Operations
public import Rattle.Logic.Semantics.Integers.Integer
public import Rattle.Logic.Semantics.Language.Floats
public import Rattle.Logic.Semantics.Language.Layout
public import Rattle.Logic.Semantics.Language.Layout.Shapes
public import Rattle.Logic.Semantics.Language.MemoryOp
public import Rattle.Logic.Semantics.Language.Operators
public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Target
public import Rattle.Logic.Semantics.Language.Types
public import Rattle.Logic.Semantics.Language.Value
public import Rattle.Logic.Semantics.Trees.Node

@[expose] public section
namespace Rattle.Denotation

open Builtin
open Request
open Rattle.Integers
open Rattle.Integers.ℤ
open Rattle.Language
open Rattle.Language.MemoryOp
open Rattle.Language.Rvalue
open Rattle.Language.Mode
open Rattle.Language.Operand
open Rattle.Language.Place
open Rattle.Language.GenericArg
open Rattle.Language.FunctionRef
open Rattle.Language.AbortKind
open Rattle.Language.IntTy
open Rattle.Language.Concrete
open Rattle.Language.Value
open Rattle.Language.Provenance
open Rattle.Language.Byte
open Rattle.Trees
open Rattle.Trees.Node
open Rattle.Trees.Arity

-- What operands, places and expressions mean.
-- The values of a function's locals.
abbrev Locals : Type := Local → Option Value

def update {A : Type} : (Local → Option A) → Local → A → Local → Option A
  | locals, target, a, «local» => cond (eqb «local» target) (some a) (locals «local»)

def offset_by : Pointer → Nat → Pointer
  | pointer, offset => { pointer with address := pointer.address + offset }

-- A pointer to a function or a table has any address but zero, and need not get the same one twice.
def nonzero_addresses : Target → Arity
  | target => Arity.fin (address_space target - 2)

def pointer_to : (provenance : (origin : Nat) → Provenance) → (choice : Nat) → Value
  | provenance, choice =>
      ptr ({ address := choice + 1, provenance := provenance (choice + 1) })

def as_witness : Value → Option Concrete
  | .ptr ⟨address, Provenance.to_table origin witness⟩ =>
      only_if (eqb address origin) witness
  | _ => none

def method_of
    : Declarations
      → (witness : Concrete)
        → TraitId → (index : Nat) → (more : List Concrete) → Option Callee
  | declarations, (Concrete.witness_of id arguments), trait, index, more => do
      let impl ← declarations.impls id
      let environment ← instantiate declarations impl.generics (from_args arguments)
      let entry ← impl.methods[index]?
      let own ← traverse (lookup environment) entry.2
      only_if (eqb impl.trait trait) ({ id := entry.1, generic_args := own ++ more })
  | _, _, _, _, _ => none

def load_from : Context → Ty → Pointer → Option Action
  | context, ty, pointer =>
      Language.bind (type_layout context ty)
        fun layout =>
          performs (on_memory (load pointer layout.size layout.align)) layout.decode

def holds_of {A : Type} : Option A → (A → Bool) → Bool
  | (some a), test => test a
  | none, _ => false

def impl_of : Declarations → (witness : Concrete) → Option Impl
  | declarations, (Concrete.witness_of id _) => declarations.impls id
  | _, _ => none

def argument_count : (witness : Concrete) → Nat
  | Concrete.witness_of _ arguments => List.length (from_args arguments)
  | _ => 0

-- A witness that lacks some of its impl's arguments has no methods.
def declares_method : (witness : Concrete) → TraitId → (index : Nat) → Impl → Bool
  | witness, trait, index, impl =>
      eqb impl.trait trait
      && ltb index (List.length impl.methods)
      && eqb (argument_count witness) impl.generics.parameter_count

-- Turns a `maybe_nan` into a `float`.
def with_bits : Value → Option Action
  | (maybe_nan format (some bits)) => gives (float format bits)
  | maybe_nan format none =>
      some
        (Node.choose Arity.ω fun choice => some (float format (some_nan format choice)))
  | _ => none

def gives_in : Mode → Value → Option Action
  | Mode.any_nan => with_bits
  | _ => gives

-- The alignment that an access through this place needs, given its type's.
def needed_align : Place → Nat → Nat
  | (Place.deref _ _), align => align
  | (Place.field_of place _ _), align => needed_align place align
  | (Place.element_of place _), align => needed_align place align
  | (Place.further place _), align => needed_align place align
  | (Place.unaligned _), _ => 1

def unless_too_deep : Bool → Option Action → Option Action
  | too_deep => cond too_deep (performs (abort AbortKind.type_overflow) Empty.elim)

-- A constant of a `maybe_uninit` type is uninitialized.
def scalar_value : Context → Ty → (bits : Nat) → Option Value
  | context, ty, bits => do
      let value ←
        Language.bind (B := Value) (concrete context ty)
          ((fun
            | scalar known_type => constant_value known_type bits
            | Concrete.maybe_uninit_of inner =>
                Language.bind (type_layout context ty)
                  fun layout =>
                    only_if (eqb bits 0) (any_bytes inner («repeat» layout.size uninit))
            | _ => none))
      only_if (has_type context value ty) value

def read (context : Context) (locals : Locals) : Operand → Option Value
  | copy «local» => locals «local»
  | constant ty bits => scalar_value context ty bits

def read_as (context : Context) (locals : Locals) : Ty → Operand → Option Value
  | ty, source =>
      Language.bind (read context locals source)
        fun value => only_if (has_type context value ty) value

def read_generic (context : Context) (locals : Locals) : GenericArg → Option Concrete
  | GenericArg.known index => lookup context.environment index
  | GenericArg.from_table source => Language.bind (read context locals source) as_witness
  | GenericArg.table_part source index =>
      Language.bind (Language.bind (read context locals source) as_witness)
        fun witness =>
          part_of context.declarations context.declarations.limits.max_type_depth witness
            index

def read_any (context : Context) (locals : Locals) : GenericArg → Option Concrete
  | source => do
      let witness ← read_generic context locals source
      let impl ← impl_of context.declarations witness
      only_if (eqb impl.trait context.declarations.any_trait) witness

def read_known (context : Context) (_locals : Locals) : GenericArg → Option Concrete
  | GenericArg.known index => lookup context.environment index
  | _ => none

def read_callee (context : Context) (locals : Locals) : FunctionRef → Option Callee
  | function id arguments => do
      let generic_args ← traverse (read_known context locals) arguments
      some ({ id := id, generic_args := generic_args })
  | method source trait index arguments => do
      let witness ← read_generic context locals source
      let more ← traverse (read_known context locals) arguments
      method_of context.declarations witness trait index more
  | FunctionRef.indirect source => Language.bind (read context locals source) as_callee
  | FunctionRef.indirect_c source =>
      Language.bind (read context locals source) as_c_callee

-- A witness declares this part or method, but it is too deep to have a value. Safe code can
-- build such a witness, so using one aborts.
def part_too_deep (context : Context) (locals : Locals) : GenericArg → Bool
  | GenericArg.table_part source index =>
      not (is_some (read_generic context locals (GenericArg.table_part source index)))
      && holds_of
          (Language.bind (read_generic context locals (GenericArg.from_table source))
            (impl_of context.declarations))
          fun impl => ltb index (List.length impl.parts)
  | _ => false

def callee_too_deep (context : Context) (locals : Locals) : FunctionRef → Bool
  | method source trait index _ =>
      part_too_deep context locals source
      || holds_of (read_generic context locals source)
          fun witness =>
            not (is_some (method_of context.declarations witness trait index []))
            && holds_of (impl_of context.declarations witness)
                (declares_method witness trait index)
  | _ => false

-- A C pointer is a bare code address, so no Rattle pointer can be made from it.
def read_pointee (context : Context) (locals : Locals) : FunctionRef → Option Callee
  | FunctionRef.indirect_c _ => none
  | target => read_callee context locals target

-- Naming a field reads nothing, not even the enum's tag.
def with_field (context : Context) (_locals : Locals)
    : (variant index : Nat)
      → (next : Pointer → Concrete → Option Action)
      → Pointer → Concrete → Option Action
  | variant, index, next, pointer, ty =>
      with_layout context ty
        fun _ => do
          let shape ← shape_of context.declarations ty
          let field ← Language.bind shape.variants[variant]? fun fields => fields[index]?
          let variants ← variants_of context.declarations ty
          let field_type ← Language.bind variants[variant]? fun types => types[index]?
          next (offset_by pointer field.offset) field_type

def with_place (context : Context) (locals : Locals)
    : Place → (next : Pointer → Concrete → Option Action) → Option Action
  | (Place.deref source ty), next => do
      let pointer ← Language.bind (read context locals source) as_pointer
      Language.bind (concrete context ty) (next pointer)
  | (Place.field_of place variant index), next =>
      with_place context locals place (with_field context locals variant index next)
  | (Place.further place source), next =>
      Language.bind (Language.bind (read context locals source) (as_word context))
        fun count =>
          with_place context locals place
            fun pointer ty =>
              with_layout context ty
                fun layout =>
                  next (moved_by context pointer (count *ℤ ℤ.pos layout.size)) ty
  | (Place.unaligned place), next => with_place context locals place next
  | (Place.element_of place source), next => do
      let index ← Language.bind (read context locals source) (as_usize context)
      with_place context locals place
        fun pointer =>
          (fun
            | Concrete.array_of element count =>
                with_field context locals 0 index next pointer
                  (Concrete.array_of element count)
            | Concrete.simd_of lane count =>
                with_field context locals 0 index next pointer
                  (Concrete.simd_of lane count)
            | _ => none)

def any_pointer (context : Context) (_locals : Locals)
    : (provenance : (origin : Nat) → Provenance) → Option Action
  | provenance =>
      some
        (Node.choose (nonzero_addresses context.declarations.target)
          fun choice => some (pointer_to provenance choice.1))

def cast_by (context : Context) (locals : Locals)
    : (Ty → Value → Option Value) → («from» to : Ty) → Operand → Option Value
  | convert, «from», to, source => do
      let value ← read_as context locals «from» source
      Language.bind (concrete context to)
        ((fun
          | scalar ty => convert ty value
          | _ => none))

def evaluate (context : Context) (locals : Locals) : Rvalue → Option Action
  | Rvalue.operand source => read context locals source >>= gives
  | Rvalue.unary operator ty source =>
      read_as context locals ty source
      >>= unary_value operator
      >>= gives_in (unary_mode operator)
  | Rvalue.binary operator ty left right => do
      let a ← read_as context locals ty left
      let b ← read context locals right
      binary_value operator a b >>= gives_in (binary_mode operator)
  | Rvalue.mul_add mode ty left right addend => do
      let a ← read_as context locals ty left
      let b ← read context locals right
      let c ← read context locals addend
      mul_add_value mode a b c >>= gives_in mode
  | Rvalue.cast «from» to source =>
      cast_by context locals cast_value «from» to source >>= gives
  | Rvalue.truncating_cast «from» to source =>
      cast_by context locals truncated_value «from» to source >>= gives
  | Rvalue.saturating_cast «from» to source =>
      cast_by context locals saturated_value «from» to source >>= gives
  | Rvalue.rounding_cast mode «from» to source =>
      cast_by context locals (rounded_value mode) «from» to source >>= gives_in mode
  | Rvalue.bit_cast «from» to source =>
      cast_by context locals reinterpreted_value «from» to source >>= gives
  | Rvalue.choose_bits format source =>
      read_as context locals (Ty.maybe_nan format) source >>= with_bits
  | Rvalue.construct ty variant sources => do
      let own ← concrete context ty
      let fields ← traverse (read context locals) sources
      gives (Value.aggregate own variant (to_values fields))
  | Rvalue.extract source variant index =>
      Language.bind (read context locals source)
        ((fun
          | Value.aggregate _ own fields =>
              cond (eqb own variant) ((from_values fields)[index]? >>= gives) none
          | _ => none))
  | Rvalue.variant_of source =>
      Language.bind (read context locals source)
        ((fun
          | Value.aggregate _ variant _ => gives (int IntTy.u32 (ℤ.pos variant))
          | _ => none))
  | Rvalue.load place =>
      with_place context locals place
        fun pointer ty =>
          with_layout context ty
            fun layout =>
              performs
                (on_memory (load pointer layout.size (needed_align place layout.align)))
                layout.decode
  | Rvalue.address_of place =>
      with_place context locals place fun pointer _ => gives (ptr pointer)
  -- This reads only the tag, at an alignment that both an integer and a pointer have.
  | Rvalue.variant_at place =>
      with_place context locals place
        fun pointer ty =>
          with_layout context ty
            fun _ => do
              let shape ← shape_of context.declarations ty
              let «at» := shape.tag
              let target := context.declarations.target
              let align := max 1 (min (int_align target «at».size) target.pointer_align)
              performs
                (on_memory
                  (load (offset_by pointer «at».start) «at».size
                    (needed_align place align)))
                fun bytes =>
                  Language.bind (read_variant shape target bytes)
                    fun variant => some (int IntTy.u32 (ℤ.pos variant))
  | Rvalue.size_of ty =>
      Language.bind (concrete context ty)
        fun own =>
          with_layout context own fun layout => gives (usize_value context layout.size)
  | Rvalue.align_of ty =>
      Language.bind (concrete context ty)
        fun own =>
          with_layout context own fun layout => gives (usize_value context layout.align)
  -- Unlike `size_of`, these fault on a type with no layout.
  | Rvalue.size_from source =>
      unless_too_deep (part_too_deep context locals source)
        (Language.bind
          (Language.bind (read_generic context locals source)
            (layout_of context.declarations))
          fun layout => gives (usize_value context layout.size))
  | Rvalue.align_from source =>
      unless_too_deep (part_too_deep context locals source)
        (Language.bind
          (Language.bind (read_generic context locals source)
            (layout_of context.declarations))
          fun layout => gives (usize_value context layout.align))
  | Rvalue.function_pointer target =>
      unless_too_deep (callee_too_deep context locals target) do
        let callee ← read_pointee context locals target;
        (any_pointer context locals) fun origin => Provenance.to_function origin callee
  | Rvalue.c_function_pointer id =>
      any_pointer context locals fun origin => Provenance.to_c_function origin id
  | table_pointer index => do
      let witness ← lookup context.environment index
      any_pointer context locals fun origin => Provenance.to_table origin witness
  | Rvalue.static_pointer id =>
      performs (on_memory (MemoryOp.find_static id)) fun pointer => some (ptr pointer)
  | Rvalue.thread_local_pointer id => do
      let item ←
        cond context.declarations.target.has_thread_locals
          (context.declarations.thread_locals id) none
      let environment ←
        instantiate context.declarations ({ parameter_count := 0, terms := item.terms })
          []
      let layout ← type_layout ({ context with environment := environment }) item.type
      performs (Builtin.on_world (Request.find_thread_local id layout.size layout.align))
        fun pointer => some (ptr pointer)
  | Rvalue.const_value index =>
      Language.bind (Language.bind (lookup context.environment index) as_const)
        fun n => gives (usize_value context n)
  | Rvalue.is_same left right =>
      unless_too_deep (part_too_deep context locals left)
        (Language.bind (read_any context locals left)
          fun a =>
            unless_too_deep (part_too_deep context locals right)
              (Language.bind (read_any context locals right)
                fun b => gives (Value.bool (same_type a b))))
  | Rvalue.intrinsic name sources =>
      cond (has_intrinsic context.declarations.target name)
        (traverse (read context locals) sources >>= intrinsic_action context name) none

def store_action (context : Context) (locals : Locals)
    : Place → Operand → (nans : Nat) → Option Action
  | place, source, nans =>
      with_place context locals place
        fun pointer ty =>
          with_layout context ty
            fun layout => do
              let bytes ← read context locals source >>= layout.encode nans
              performs
                (on_memory
                  (store pointer layout.size (needed_align place layout.align) bytes))
                fun _ => some unit

def begin_storage (context : Context) (ty : Ty) : Option Action :=
  Language.bind (concrete context ty)
    fun own =>
      with_layout context own
        fun layout =>
          performs (on_memory (MemoryOp.allocate_stack layout.size layout.align))
            fun pointer => some (ptr pointer)

def end_storage (context : Context) (ty : Ty) : Value → Option Action
  | value => do
      let layout ← type_layout context ty
      let pointer ← as_pointer value
      performs (on_memory (MemoryOp.free_stack pointer layout.size)) fun _ => some unit

end Rattle.Denotation
