-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/language/src/Syntax.antt

module

public import Rattle.Logic.Semantics.Ieee.Arithmetic
public import Rattle.Logic.Semantics.Ieee.Float
public import Rattle.Logic.Semantics.Integers.Integer

@[expose] public section
namespace Rattle.Language

open Rattle.Integers (ℤ)

-- The syntax of MIR, the language that source is lowered to, proved in and compiled from.
--
-- Expressions don't nest, and control flow is structured.
-- Each identifies an item in the whole program. The compiler uses the hash of the item's path.
abbrev FunctionId : Type := Nat

abbrev TypeId : Type := Nat

abbrev TraitId : Type := Nat

abbrev ImplId : Type := Nat

abbrev StaticId : Type := Nat

-- An item's generic parameters and terms are numbered from zero, with the parameters first.
abbrev TermIndex : Type := Nat

-- A function's parameters and variables are numbered from zero, with the parameters first.
abbrev Local : Type := Nat

inductive IntTy : Type where
  | u8 : IntTy
  | u16 : IntTy
  | u32 : IntTy
  | u64 : IntTy
  | u128 : IntTy
  | i8 : IntTy
  | i16 : IntTy
  | i32 : IntTy
  | i64 : IntTy
  | i128 : IntTy
deriving _root_.Repr, BEq, DecidableEq

open IntTy

-- A pointer's type doesn't say what it points to. References and function pointers are `non_null`.
inductive Ty : Type where
  | unit : Ty
  | bool : Ty
  | usize : Ty
  | isize : Ty
  | raw_pointer : Ty
  | non_null : Ty
  | int : IntTy → Ty
  | float : Ieee.Format → Ty  -- `f32` or `f64`, with every bit pattern
  | maybe_nan : Ieee.Format → Ty  -- that format's numbers, and one NaN that has no bits
  | array : Ty → (length : Nat) → Ty
  | simd
    : (lane : Ty)
      → (count : Nat)
      → Ty  -- a vector of scalars, whose count is a power of two
  | named : TypeId → Ty
  | maybe_uninit : Ty → Ty  -- any bytes, with that type's size and alignment
  | generic : TermIndex → Ty
deriving _root_.Repr, BEq, DecidableEq

open Ty

-- A type, a const argument, or a witness that a type meets a bound. A term's parts are earlier
-- terms, so a part that is used many times is still written once.
inductive Term : Type where
  | type_term : Ty → Term
  | named_term : TypeId → (arguments : List TermIndex) → Term
  | const_term : Nat → Term
  | array_term : (element length : TermIndex) → Term
  | simd_term : (lane count : TermIndex) → Term
  | impl_term : ImplId → (arguments : List TermIndex) → Term
  -- A witness's associated type, or the witness of one of its supertraits.
  | part_term : (witness : TermIndex) → (index : Nat) → Term
  -- A witness with more arguments. A generic associated type is a part that is applied like this.
  | apply_term : (witness : TermIndex) → (arguments : List TermIndex) → Term
deriving _root_.Repr, BEq, DecidableEq

open Term

structure Generics : Type where
  parameter_count : Nat
  terms : List Term
deriving _root_.Repr, BEq, DecidableEq

inductive Operand : Type where
  | copy : Local → Operand
  -- In two's complement, or a float's pattern. Zero also stands for `()`, `false` and an
  -- uninitialized `maybe_uninit`.
  | constant : Ty → (bits : Nat) → Operand
deriving _root_.Repr, BEq, DecidableEq

open Operand

-- A place is in memory. A local is just a value, and has no address.
inductive Place : Type where
  | deref : (pointer : Operand) → Ty → Place
  | field_of : Place → (variant index : Nat) → Place
  | element_of : Place → (index : Operand) → Place
  -- The place of the same type that is `count` of them further on, as in a slice. The count is a
  -- `usize` or an `isize`, and the address wraps.
  | further : Place → (count : Operand) → Place
  | unaligned : Place → Place  -- it and its parts may be at any address
deriving _root_.Repr, BEq, DecidableEq

open Place

-- A table is a witness as a run-time value. A `dyn` is a data pointer and a pointer to a table.
-- Code may call through a table, compare it or read a size from it. Passing it as a generic
-- argument faults, so only `with_witness` opens a `dyn`.
inductive GenericArg : Type where
  | known : TermIndex → GenericArg
  | from_table : (pointer : Operand) → GenericArg
  | table_part
    : (pointer : Operand) → (index : Nat) → GenericArg  -- its `Self`, or a supertrait
deriving _root_.Repr, BEq, DecidableEq

open GenericArg

inductive FunctionRef : Type where
  | function : FunctionId → List GenericArg → FunctionRef
  -- The trait fixes how the method is called, so a witness of any other faults.
  | method
    : (witness : GenericArg) → TraitId → (index : Nat) → List GenericArg → FunctionRef
  -- Rattle's function pointers and C's are called differently, so each faults on the other's.
  | indirect : (pointer : Operand) → FunctionRef
  | indirect_c : (pointer : Operand) → FunctionRef
deriving _root_.Repr, BEq, DecidableEq

open FunctionRef

-- What arithmetic does with an integer that is out of range, or with a NaN.
inductive Mode : Type where
  | strict : Mode  -- it faults, except that a `maybe_nan` has a NaN to give
  | wrapping : Mode  -- for integers
  | saturating : Mode  -- for integers
  | any_nan : Mode  -- for floats: the result is a `float`, and a NaN gets any NaN's bits
deriving _root_.Repr, BEq, DecidableEq

open Mode

inductive UnaryOp : Type where
  | neg : UnaryOp
  | not : UnaryOp
  | abs : Mode → UnaryOp  -- of a signed number. A float's takes `strict`, and keeps a NaN
  | leading_zeros : UnaryOp  -- these give the operand's own type
  | trailing_zeros : UnaryOp  -- these give the operand's own type
  | count_ones : UnaryOp  -- these give the operand's own type
  | swap_bytes : UnaryOp
  | reverse_bits : UnaryOp
  -- The rest are for floats. `canonical` gives a `float`, with one fixed NaN for every NaN.
  | is_nan : UnaryOp
  | canonical : UnaryOp
  | sqrt : Mode → UnaryOp
  | to_whole : Mode → Ieee.Rounding → UnaryOp
deriving _root_.Repr, BEq, DecidableEq

open UnaryOp

inductive BinaryOp : Type where
  | add : Mode → BinaryOp
  | sub : Mode → BinaryOp
  | mul : Mode → BinaryOp
  | div : Mode → BinaryOp
  | rem : Mode → BinaryOp
  | min : Mode → BinaryOp  -- a tie gives the first, and a NaN gives way to a number
  | max : Mode → BinaryOp  -- a tie gives the first, and a NaN gives way to a number
  | minimum : Mode → BinaryOp  -- of floats: a NaN wins, and -0 is below +0
  | maximum : Mode → BinaryOp  -- of floats: a NaN wins, and -0 is below +0
  | copy_sign : BinaryOp
  | bit_and : BinaryOp
  | bit_or : BinaryOp
  | bit_xor : BinaryOp
  | bit_nand : BinaryOp
  | shl : Mode → BinaryOp  -- `wrapping` takes the amount modulo the width
  | shr : Mode → BinaryOp  -- `wrapping` takes the amount modulo the width
  | rotate_left : BinaryOp
  | rotate_right : BinaryOp
  | bit_deposit : BinaryOp  -- the mask is second
  | bit_extract : BinaryOp  -- the mask is second
  | carryless_mul : BinaryOp
  | eq : BinaryOp  -- pointers compare by address
  | ne : BinaryOp  -- pointers compare by address
  | lt : BinaryOp  -- pointers compare by address
  | le : BinaryOp  -- pointers compare by address
  | gt : BinaryOp  -- pointers compare by address
  | ge : BinaryOp  -- pointers compare by address
  | three_way : BinaryOp  -- of integers or pointers: -1, 0 or 1, as an `i8`
deriving _root_.Repr, BEq, DecidableEq

open BinaryOp

-- Integer arithmetic with two results. `Operators.antt` has the operands.
inductive WideOp : Type where
  | overflowing_add : WideOp
  | overflowing_sub : WideOp
  | overflowing_mul : WideOp
  | widening_mul : WideOp
  | widening_carryless_mul : WideOp
deriving _root_.Repr, BEq, DecidableEq

open WideOp

-- As in C, each takes the pointer to write, a pointer to read or a `u8` to fill with, and a number
-- of bytes. `compare_bytes` reads both, and gives -1, 0 or 1 as an `i8`.
inductive BulkOp : Type where
  | copy_bytes : BulkOp
  | copy_nonoverlapping : BulkOp
  | fill_bytes : BulkOp
  | compare_bytes : BulkOp
deriving _root_.Repr, BEq, DecidableEq

open BulkOp

inductive Ordering : Type where
  | acquire_release : Ordering
  | seq_cst : Ordering
deriving _root_.Repr, BEq, DecidableEq

open Rattle.Language.Ordering

-- `Intrinsics.antt` has the operands and meaning of each.
inductive Intrinsic : Type where
  | wide : WideOp → (pair : Ty) → Intrinsic  -- gives a struct of two fields
  | funnel_shl : Intrinsic
  | funnel_shr : Intrinsic
  | select : Ty → Intrinsic
  | «repeat» : Ty → Intrinsic
  | black_box : Ty → Intrinsic
  | transmute : («from» to : Ty) → Intrinsic
  | prefetch : Intrinsic
  | spin_loop : Intrinsic
  | offset : Intrinsic
  | distance : Intrinsic
  | addr : Intrinsic
  | with_addr : Intrinsic
  | expose_provenance : Intrinsic
  | with_exposed_provenance : Intrinsic
  | map_pages : Intrinsic
  | unmap_pages : Intrinsic
  | remap_pages : Intrinsic
  | atomic_load : Ordering → Ty → Intrinsic
  | atomic_store : Ordering → Ty → Intrinsic
  | swap : Ordering → Ty → Intrinsic
  | compare_exchange : Ordering → Ty → Intrinsic
  | fetch : BinaryOp → Ordering → Ty → Intrinsic  -- one step or a loop, by target
  | fence : Intrinsic  -- always `seq_cst`
  | spawn : Intrinsic
  | wait : Intrinsic
  | wake : Intrinsic
  | system_call : (name : String) → Intrinsic  -- only a backend knows its number
deriving _root_.Repr, BEq, DecidableEq

open Intrinsic

-- An operator carries its first operand's type. The amount of a shift or a rotation may have
-- another, and the two kinds of float or of pointer can be mixed.
inductive Rvalue : Type where
  | operand : Operand → Rvalue
  | unary : UnaryOp → Ty → Operand → Rvalue
  | binary : BinaryOp → Ty → (left right : Operand) → Rvalue
  | mul_add : Mode → Ty → (a b c : Operand) → Rvalue  -- a * b + c, rounded once
  -- The first never changes the number. `Operators.antt` has the rules.
  | cast : («from» to : Ty) → Operand → Rvalue
  | truncating_cast : («from» to : Ty) → Operand → Rvalue
  | saturating_cast : («from» to : Ty) → Operand → Rvalue
  | bit_cast : («from» to : Ty) → Operand → Rvalue
  | rounding_cast : Mode → («from» to : Ty) → Operand → Rvalue
  -- From `maybe_nan` to `float`. The NaN gets any NaN's bits, chosen afresh at each use.
  | choose_bits : Ieee.Format → Operand → Rvalue
  -- Structs, enums, arrays and vectors as values. All but an enum have the one variant 0.
  | construct : Ty → (variant : Nat) → (fields : List Operand) → Rvalue
  | extract : Operand → (variant index : Nat) → Rvalue
  | variant_of : Operand → Rvalue
  | load : Place → Rvalue
  | address_of : Place → Rvalue
  | variant_at : Place → Rvalue
  | size_of : Ty → Rvalue
  | align_of : Ty → Rvalue
  | size_from : GenericArg → Rvalue
  | align_from : GenericArg → Rvalue
  | const_value : TermIndex → Rvalue
  -- Whether two witnesses of `Any` are the same. An `any::TypeId` is the table of one, since
  -- different source types, such as all references, can share a MIR type.
  | is_same : GenericArg → GenericArg → Rvalue
  | function_pointer : FunctionRef → Rvalue
  -- A bare code address, which has no room for generic arguments.
  | c_function_pointer : FunctionId → Rvalue
  | table_pointer : (witness : TermIndex) → Rvalue
  | static_pointer : StaticId → Rvalue
  | thread_local_pointer : StaticId → Rvalue
  | intrinsic : Intrinsic → List Operand → Rvalue
deriving _root_.Repr, BEq, DecidableEq

open Rvalue

-- Which lanes are active.
inductive Mask : Type where
  | true_lanes : Operand → Mask  -- of a vector of `bool`s, as a comparison gives
  | top_bits : Operand → Mask  -- of a vector of integers
  | set_bits : Operand → Mask  -- of an unsigned integer that has a bit for each lane
  | first_lanes : (count : Operand) → Mask
deriving _root_.Repr, BEq, DecidableEq

open Mask

-- `Vectors.antt` has the meanings. In `each_lane`, in `select` and as a fallback, a scalar stands
-- for itself in every lane.
inductive VectorOp : Type where
  | each_lane
    : Rvalue
      → VectorOp  -- a scalar copy, operator, cast, funnel shift or address intrinsic
  | all_ones_if
    : Rvalue → VectorOp  -- a test in each lane, as an integer of all ones or zero
  | lane_indices
    : VectorOp  -- the integers 0, 1, 2 and so on, which have to fit the lane type
  | select : Mask → (on_true on_false : Operand) → VectorOp
  | fold
    : BinaryOp → (start lanes : Operand) → VectorOp  -- from a scalar, and then lane 0 up
  -- Moving lanes. An index past the end faults, except in `swizzle`.
  | get_lane : (lanes index : Operand) → VectorOp
  | set_lane : (lanes index value : Operand) → VectorOp
  | shuffle
    : (first second : Operand)
      → (indices : List Nat)
      → VectorOp  -- into `first`, then `second`
  | shuffle_by : (first second indices : Operand) → VectorOp
  -- Each index picks an integer from the table, or from its own block of it. Past the end it is 0.
  | swizzle : (block : Option Nat) → (table indices : Operand) → VectorOp
  -- Conversions.
  | to_bools : Mask → VectorOp
  | to_bitmask
    : Operand → VectorOp  -- a `u64`, from up to 64 `bool`s or integers' top bits
  | from_array : Operand → VectorOp
  | to_array : Operand → VectorOp
  | reinterpret
    : Operand → VectorOp  -- as if stored, then loaded as another vector of its size
  -- Memory, from one pointer or from a vector of them. These go from lane 0 up, and touch only the
  -- lanes where the mask is true, so the others needn't exist.
  | masked_load : Mask → (pointer fallback : Operand) → VectorOp
  | gather : Mask → (pointer fallback : Operand) → VectorOp
  | masked_store : Mask → (pointer source : Operand) → VectorOp
  | scatter : Mask → (pointer source : Operand) → VectorOp
  -- Steps that processors have instructions for.
  | sha256_rounds : (state words : Operand) → VectorOp
  | sha256_schedule : (words : Operand) → VectorOp
deriving _root_.Repr, BEq, DecidableEq

open VectorOp

def works_on_lanes : Rvalue → Bool
  | Rvalue.operand _ => true
  | Rvalue.unary _ _ _ => true
  | Rvalue.binary _ _ _ _ => true
  | Rvalue.mul_add _ _ _ _ _ => true
  | Rvalue.cast _ _ _ => true
  | Rvalue.truncating_cast _ _ _ => true
  | Rvalue.saturating_cast _ _ _ => true
  | Rvalue.rounding_cast _ _ _ _ => true
  | Rvalue.bit_cast _ _ _ => true
  | Rvalue.choose_bits _ _ => true
  | Rvalue.intrinsic offset _ => true
  | Rvalue.intrinsic Intrinsic.addr _ => true
  | Rvalue.intrinsic Intrinsic.with_addr _ => true
  | Rvalue.intrinsic Intrinsic.expose_provenance _ => true
  | Rvalue.intrinsic Intrinsic.with_exposed_provenance _ => true
  | Rvalue.intrinsic Intrinsic.funnel_shl _ => true
  | Rvalue.intrinsic Intrinsic.funnel_shr _ => true
  | _ => false

-- The operators that an atomic can apply, none of which can fault.
def can_fetch : BinaryOp → Bool
  | BinaryOp.add wrapping => true
  | BinaryOp.sub wrapping => true
  | bit_and => true
  | bit_or => true
  | bit_xor => true
  | BinaryOp.bit_nand => true
  | BinaryOp.min strict => true
  | BinaryOp.max strict => true
  | _ => false

inductive AbortKind : Type where
  | user_abort : AbortKind
  | stack_overflow : AbortKind
  | heap_overflow : AbortKind
  -- A type has no layout, or a term has no value. Generic code is proved without ruling
  -- this out.
  | type_overflow : AbortKind
  | table_overflow : AbortKind  -- there is no room for a table that is built at run time
deriving _root_.Repr, BEq, DecidableEq

open AbortKind

mutual
  inductive Statement : Type where
    | assign : Local → Rvalue → Statement
    | store : Place → Operand → Statement
    | vector : (destination : Local) → VectorOp → Statement
    | bulk : (destination : Local) → BulkOp → List Operand → Statement
    | call : (destination : Local) → FunctionRef → (arguments : List Operand) → Statement
    -- Loads one of a witness's constants. A witness of another trait faults.
    | read_constant
      : (destination : Local)
        → (witness : GenericArg)
        → TraitId → (index : Nat) → Statement
    -- Runs a body with `pointer` set to fresh stack memory. A variable whose address is taken lives
    -- there.
    | with_storage : (pointer : Local) → Ty → Body → Statement
    -- Runs a body that has a table's witness as one more generic argument. So its variables can
    -- have types that a `dyn` hides. The witness, terms and variables are numbered on from those
    -- outside. A witness of another trait faults.
    | with_witness
      : (table : Operand) → TraitId → List Term → (variables : List Ty) → Body → Statement
    | cond : (condition : Operand) → (on_true on_false : Body) → Statement
    | switch : Operand → Arms → Statement
    | block : Body → Statement
    | loop : Body → Statement  -- repeats until something leaves it
    -- Jumps to the end of an enclosing block or the top of an enclosing loop, counting from 0 for
    -- the innermost.
    | exit : (depth : Nat) → Statement
    | «return» : Operand → Statement
    | label : Nat → Statement  -- does nothing, but a coroutine can be resumed here
    | abort : AbortKind → Statement
    | unreachable : Statement
  deriving _root_.Repr, BEq, DecidableEq

  inductive Body : Type where
    | skip : Body
    | seq : Statement → Body → Body
  deriving _root_.Repr, BEq, DecidableEq

  -- A switch takes the first arm whose keys include the integer's bits.
  inductive Arms : Type where
    | arm : (keys : List Nat) → Body → Arms → Arms
    | otherwise : Body → Arms
  deriving _root_.Repr, BEq, DecidableEq
end

open Statement Body Arms

scoped infixr:20 " ⨾ " => Body.seq

structure Function : Type where
  generics : Generics
  parameters : List Ty
  result : Ty
  variables : List Ty
  body : Body
deriving _root_.Repr, BEq, DecidableEq

def local_types : Function → List Ty
  | f => f.parameters ++ f.variables

-- What a type asks of its layout. A variant that a list leaves out gets the default.
structure Repr : Type where
  -- Each variant's field numbers, in their order in memory. The default is by number. So a new
  -- private field can go anywhere without renumbering the public ones.
  orders : List (List Nat)
  discriminants : List ℤ  -- what a tag in front holds. The default is the variant's index
  tag : Option IntTy  -- as `repr(u8)`: there is always a tag in front, of this size
  align : Nat  -- the least alignment
  -- For a struct of one integer, such as `NonZero`: the first and last valid value, read as unsigned.
  -- The rest are its niche. The last may be too large, which suits a `usize` on every target.
  valid : Option (Nat × Nat)
deriving _root_.Repr, BEq, DecidableEq

def default_repr : Repr :=
  { orders := [], discriminants := [], tag := none, align := 1, valid := none }

-- An enum lists the fields of each variant. A struct is an enum with one variant.
structure TypeDefinition : Type where
  generics : Generics
  variants : List (List Ty)
  repr : Repr
  hides_niche
    : Bool  -- for a cell, whose bytes can change while an enum around it is matched
deriving _root_.Repr, BEq, DecidableEq

-- A constant can't be computed from a generic parameter, so building a table runs no code.
inductive ImplConstant : Type where
  | in_static : StaticId → ImplConstant  -- a read-only one
  -- A constant of one of the impl's own witness parameters, as in `const N: u8 = T::N`.
  | forwarded : (parameter : TermIndex) → TraitId → (index : Nat) → ImplConstant
  | const_parameter : TermIndex → ImplConstant  -- as in `const N: usize = M`
deriving _root_.Repr, BEq, DecidableEq

open ImplConstant

-- A method is a function with its first generic arguments. A call supplies the rest.
structure Impl : Type where
  trait : TraitId
  generics : Generics
  parts
    : List TermIndex  -- `Self`, associated types and supertraits, in the trait's order
  constants : List ImplConstant
  methods : List (FunctionId × List TermIndex)
deriving _root_.Repr, BEq, DecidableEq

-- Each thread gets its own copy on first use, filled with zeros. It has no destructor.
structure ThreadLocal : Type where
  terms : List Term
  type : Ty
deriving _root_.Repr, BEq, DecidableEq

-- A value that the defining crate has already computed.
mutual
  inductive Constant : Type where
    | scalar_constant : Ty → (bits : Nat) → Constant
    | aggregate_constant : Ty → (variant : Nat) → Constants → Constant
    | repeat_constant : Ty → (count : Nat) → (element : Constant) → Constant
    | function_constant : FunctionId → List TermIndex → Constant
    | table_constant : (witness : TermIndex) → Constant
    | static_constant : StaticId → (offset : Nat) → Constant
  deriving _root_.Repr, BEq, DecidableEq

  inductive Constants : Type where
    | no_constants : Constants
    | next_constant : Constant → Constants → Constants
  deriving _root_.Repr, BEq, DecidableEq
end

open Constant Constants

-- Statics never overlap. So lowering may put several constants in one, but a linker can't merge
-- two. No static is generic.
structure Static : Type where
  id : StaticId
  terms : List Term
  type : Ty
  initial : Constant
  writable : Bool
deriving _root_.Repr, BEq, DecidableEq

end Rattle.Language
