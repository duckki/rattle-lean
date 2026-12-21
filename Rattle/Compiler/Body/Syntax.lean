-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/compiler/body/specs/Types.antt
-- Reference: rattle/compiler/body/specs/Syntax.antt

module

public import Rattle.Logic.Semantics.Language.Syntax

@[expose] public section
namespace Rattle.Typed

open Language (UnaryOp BinaryOp FunctionId TypeId ImplId StaticId TraitId)

-- An index into one item's table, which has its generic parameters and then its terms.
abbrev Ty := Nat

-- The same, for an entry that shows that a bound holds.
abbrev Witness := Nat

inductive Lifetime : Type where
  | «static» : Lifetime
  | declared : (index : Nat) → Lifetime  -- a lifetime parameter, written or elided
  | higher_ranked
    : (depth index : Nat) → Lifetime  -- by a `for<..>`, counting from 0 for the innermost
  | inferred : Lifetime  -- left to the borrow checker, afresh at each use of the type
  | inferred_together
    : Nat
      → Lifetime  -- the same, but shared within that use, as when an alias repeats a `'_`
deriving BEq, Repr

inductive Access : Type where
  | shared : Access
  | unique : Access
  | pinned : Access
  -- These own the value but not its memory. Nothing may be moved out of a pinned one.
  | owning : Access
  | owning_pinned : Access
deriving BEq, Repr

structure Arguments : Type where
  lifetimes : List Lifetime
  terms : List Ty  -- types, consts and witnesses
deriving BEq, Repr

-- `for<..> arguments[0]: Trait<..>`
structure Bound : Type where
  binds : Nat
  trait : TraitId
  lifetimes : List Lifetime
  arguments : List Ty
  bindings : List (Nat × Ty)  -- associated types, as in `Output = u8`
deriving BEq, Repr

inductive Term : Type where
  | scalar : Language.Ty → Term
  | reference : Lifetime → Access → Ty → Term
  | pointer : (is_mutable : Bool) → Ty → Term
  | function_type : (binds : Nat) → (parameters : List Ty) → (result : Ty) → Term
  | array : (element length : Ty) → Term
  | maybe_uninit : Ty → Term
  -- A struct or an enum. So are tuples, `!`, closures, coroutines, `&[T]` and `&dyn T`.
  | named : TypeId → Arguments → Term
  -- Only an argument of a library struct such as `RefDyn`. It names bounds, with `Drop` first and
  -- markers last, and has no size.
  | dyn : List Bound → Lifetime → Term  -- the bounds leave out `Self`
  -- MIR's terms for const arguments, witnesses and associated types.
  | number : Nat → Term
  | impl : ImplId → Arguments → Term
  | part : Witness → (index : Nat) → Term
  -- A generic associated type's family, which is this part of the witness, at these arguments.
  | apply : (outer : Witness) → (index : Nat) → Arguments → Term
  -- One table with these as its parts, for a `dyn` that has `Drop` or several traits.
  | dyn_table : ImplId → (self : Ty) → List Witness → Term
  -- Witnesses of `Copy`, `Send`, `Sync` and `Unpin`, which have no table at run time.
  | impl_marker : ImplId → Arguments → Term  -- a type's own crate derives these impls
  | marker_part
    : Witness
      → (index : Nat) → Term  -- it has a part's number, and that part is `()` in MIR
  | built_in_marker : TraitId → Ty → (parts : List Witness) → Term
deriving BEq, Repr

inductive Parameter : Type where
  | type_parameter : (name : String) → Parameter
  | const_parameter : (name : String) → Parameter
  | witness_parameter : Bound → Parameter
  | marker_parameter : Bound → Parameter
deriving BEq, Repr

inductive Outlives : Type where
  | lifetime_outlives : (longer shorter : Lifetime) → Outlives
  | type_outlives : Ty → Lifetime → Outlives
deriving Repr

structure Table : Type where
  lifetimes : List String
  parameters : List Parameter
  outlives : List Outlives
  terms : List Term  -- each erases to a term that mentions only earlier entries
  in_mir : Nat  -- how many of them MIR has. It needs none for a scalar local or a pointee
deriving Repr

inductive Variance : Type where
  | covariant : Variance
  | contravariant : Variance
  | invariant : Variance
deriving Repr

-- Parameters, `let`s and temporaries are numbered from zero, with the parameters first.
abbrev Variable := Nat

-- Each step has the type of the place that it leads to.
inductive Place : Type where
  | «variable» : Variable → Place
  | deref : Place → Ty → Place
  | field : Place → (index : Nat) → Ty → Place
  | payload : Place → (variant index : Nat) → Ty → Place  -- a field of a packed type
  | element : Place → (index : Variable) → Ty → Place  -- of an array or a slice
deriving Repr

-- An operand's variable lives in a local, as does a statement's destination.
inductive Operand : Type where
  | copy : Variable → Operand
  | move : Variable → Operand
  | constant : Ty → (bits : Nat) → Operand
deriving Repr

inductive Callee : Type where
  | function : FunctionId → Arguments → Callee
  -- These arguments are the method's own.
  | method : Witness → TraitId → (index : Nat) → Arguments → Callee
  -- Through the first argument's table, or a part of it, such as a supertrait's. That argument is a
  -- `RefDyn`, a `MutDyn`, or a `BoxDyn`, which the call frees.
  | dyn_method : (in_part : Option Nat) → TraitId → (index : Nat) → Arguments → Callee
  | indirect : Variable → Callee
deriving Repr

inductive Rvalue : Type where
  | operand : Operand → Rvalue
  | read : Place → Rvalue
  | take : Place → Rvalue
  | borrow : Access → Place → Rvalue  -- an `owning` borrow is a move
  | address : Place → Rvalue  -- `&raw`
  | variant_of : Place → Rvalue
  | const_value : Ty → Rvalue
  | borrow_static : StaticId → Rvalue
  | thread_local : StaticId → Rvalue
  | unary : UnaryOp → Operand → Rvalue
  | binary : BinaryOp → (left right : Operand) → Rvalue
  -- These give a value of the destination's type.
  | cast : Operand → Rvalue  -- between scalars, or among raw pointers and `usize`
  | construct : (variant : Nat) → (fields : List Operand) → Rvalue
  | «repeat» : Operand → (length : Ty) → Rvalue  -- `[value; length]`
  | to_slice : Operand → (length : Ty) → Rvalue
  | reborrow
    : Place → Rvalue  -- a slice's or a `dyn`'s two words, as `&*` and `&mut *` give them
  -- A library's `Table<T, dyn ..>`, from which it builds a pointer such as `Box<dyn ..>`.
  | to_table : Witness → (markers : List Witness) → Rvalue
  | to_pointer : Callee → Rvalue
deriving Repr

-- A step of the source that does nothing at run time.
inductive Note : Type where
  | prove : (clause : Nat) → Note
  | mention : Place → Note  -- `let _ = place`
  | ascribe : Place → Variance → Ty → Note  -- a type as its author wrote it
  | requires : Place → Witness → Note  -- a bound on its type, as a copy needs
  | ends : Variable → Note  -- no reference to it may be used after this, even by a drop
  | freeze
    : Variable → Place
      → Note  -- a guard can't change the place while the variable is in use
  -- A shared loan while the variable is in use, before a two-phase `&mut` as in `v.push(v.len())`.
  | reserves : Variable → Place → Note
  | might_exit
    : (depth : Nat) → Note  -- what a later arm may assume, however patterns are compiled
  | finds : Variable → Note  -- it is in a coroutine's frame, and is about to be used
deriving Repr

-- Where a statement came from, for errors and for the names of goals.
structure Site : Type where
  start : Nat
  length : Nat
  name : String  -- a label, or the variable that it tests or that its value goes to
deriving Repr

mutual
  inductive Statement : Type where
    | assign : (destination : Variable) → Rvalue → Statement
    | call : (destination : Variable) → Callee → List Operand → Statement
    | write : Place → Operand → Statement  -- doesn't drop the old value
    -- Drops the old value first. The place is borrowed or inside a full place.
    | replace : Place → Operand → Witness → Statement
    -- Takes apart a value of a packed type, so that each field can be moved or dropped on its own.
    | unpack : Place → (variant : Nat) → Statement
    | drop
      : Place → Witness → Statement  -- does nothing if the place is flagged and empty
    | scope
      : List Variable → Body
        → Statement  -- the variables start empty, and end with the body
    -- Control flow is MIR's. A scope doesn't count towards an `exit`'s depth.
    | branch : (condition : Operand) → (on_true on_false : Body) → Statement
    | switch : Place → Arms → Statement  -- on an enum's variant, or an integer in a local
    | block : Body → Statement
    | loop : Body → Statement
    | exit : (depth : Nat) → Statement
    | «return» : Operand → Statement
    | abort : Statement
    | unreachable : Statement
    -- Only kept variables survive polling. Dropping the coroutine runs on_cancel.
    -- States count from 1. Only lowering uses the local polled.
    | await
      : (destination future polled : Variable)
        → Witness
          → (state : Nat) → (kept : List Variable) → (on_cancel : Body) → Statement
    | note : Note → Statement
  deriving Repr

  -- A point is a statement's number, counting in the order that they are written.
  inductive Body : Type where
    | skip : Body
    | seq : Site → Statement → Body → Body
  deriving Repr

  inductive Arms : Type where
    | arm : (keys : List Nat) → Body → Arms → Arms
    | otherwise : Body → Arms
  deriving Repr

end

inductive Home : Type where
  | in_local : Home  -- it has no address
  | on_stack : Home
  | in_frame : Home  -- in a coroutine, across an `await`
deriving Repr

structure Declaration : Type where
  site : Site  -- a temporary's name is empty
  ty : Ty
  is_mutable : Bool
  is_pinned : Bool
  home : Home
deriving Repr

structure Function : Type where
  table : Table
  parameter_count : Nat
  result : Ty
  variables : List Declaration
  flagged : List Place  -- what may be full or empty where it is dropped
  must_move : List Place  -- what isn't `Copy` and is never dropped
  body : Body
deriving Repr

def term_at (table : Table) (ty : Ty) : Option Term :=
  let count := table.parameters.length
  if ty < count then none else table.terms[ty - count]?

def type_of (f : Function) : Place → Option Ty
  | .variable x => f.variables[x]?.map (·.ty)
  | .deref _ ty | .field _ _ ty | .payload _ _ _ ty | .element _ _ ty => some ty

def root_of : Place → Variable
  | .variable x => x
  | .deref p _ | .field p _ _ | .payload p _ _ _ | .element p _ _ => root_of p

def operand_type (f : Function) : Operand → Option Ty
  | .copy x | .move x => type_of f (.variable x)
  | .constant ty _ => some ty

end Rattle.Typed
