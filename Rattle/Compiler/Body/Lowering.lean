-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/compiler/body/specs/Lowering.antt

module

public import Rattle.Compiler.Body.Erasure
public import Rattle.Compiler.Body.Moves
public import Rattle.Logic.Semantics.Denotation.Coroutine

@[expose] public section
namespace Rattle.Typed

open Language (Local)

-- Plain and coroutine bodies have different calling conventions.
structure Convention where
  first_variable : Local
  frame_field : Variable → Option Language.Place
  on_note : Note → Option Language.Body
  on_return : Language.Operand → Language.Body
  on_await
    : Variable → Variable → Variable → Witness → Nat → List Variable
      → Option Language.Body

inductive Location where
  | in_variable (x : Local)
  | in_field (x : Local) (variant index : Nat)
  | in_memory (place : Language.Place)

def value_at : Location → Language.Rvalue
  | .in_variable x => .operand (.copy x)
  | .in_field x v i => .extract (.copy x) v i
  | .in_memory p => .load p

def single (st : Language.Statement) : Language.Body := .seq st .skip

def assign (x : Local) (value : Language.Rvalue) := single (.assign x value)

local infix:30 " ≔ " => assign
local infixr:20 " +++ " => Denotation.append

def in_order : List (Option Language.Body) → Option Language.Body
  | [] => some .skip
  | a :: rest => do return (← a) +++ (← in_order rest)

-- A literal address has no provenance.
def lower_cast : Language.Ty → Language.Ty → Language.Operand → Language.Rvalue
  | .raw_pointer, .raw_pointer, x => .operand x
  | .raw_pointer, _, x => .intrinsic .expose_provenance [x]
  | _, .raw_pointer, .constant _ bits => .operand (.constant .raw_pointer bits)
  | _, .raw_pointer, x => .intrinsic .with_exposed_provenance [x]
  | src, dest, x => .cast src dest x

def is_owning_borrow : Statement → Bool
  | .assign _ (.borrow .owning _) | .assign _ (.borrow .owning_pinned _) => true
  | _ => false

-- Cache the index map shared by all erasures in a function.
structure Lowering where
  lang : LangItems
  f : Function
  convention : Convention
  term : Ty → Language.TermIndex := term_index lang f.table

namespace Lowering

variable (c : Lowering)

def mir_ty := erase_by c.lang c.f.table c.term

def known (args : Arguments) : List Language.GenericArg :=
  (erase_arguments c.f.table c.term args).map Language.GenericArg.known

-- Variables, then flags, then the eight scratch locals.
def local_types : List Language.Ty :=
  c.f.variables.map
    (fun x =>
      match x.home with
      | .in_local => c.mir_ty x.ty
      | _ => .non_null)
  ++ c.f.flagged.map (fun _ => .bool)
  ++ [.non_null, .non_null, .usize, .int .u32, .unit, .raw_pointer, .non_null, .non_null]

def local_of (x : Variable) := c.convention.first_variable + x
def scratch (i : Nat) := c.local_of (c.f.variables.length + c.f.flagged.length + i)
def cursor_local := c.scratch 0
def table_local := c.scratch 1
def count_local := c.scratch 2
def tag_local := c.scratch 3
def unit_local := c.scratch 4
def raw_local := c.scratch 5

def lower_operand : Operand → Language.Operand
  | .copy x | .move x => .copy (c.local_of x)
  | .constant ty bits => .constant (c.mir_ty ty) bits

-- Places. Each comes with the statements that find it.
def behind (pointer : Local) (ty : Ty) : Location :=
  .in_memory (.deref (.copy pointer) (c.mir_ty ty))

def follow (pointer ty : Ty)
    : Language.Body × Location → Option (Language.Body × Location)
  | (before, .in_variable x) => some (before, c.behind x ty)
  | (before, source) =>
      let dest := if c.mir_ty pointer == .raw_pointer then c.raw_local else c.cursor_local
      some (before +++ dest ≔ value_at source, c.behind dest ty)

def select (v i : Nat) : Language.Body × Location → Option (Language.Body × Location)
  | (before, .in_variable x) => some (before, .in_field x v i)
  | (before, .in_memory whole) => some (before, .in_memory (.field_of whole v i))
  | _ => none

def in_array (index : Variable)
    : Language.Body × Location → Option (Language.Body × Location)
  | (before, .in_memory whole) =>
      some (before, .in_memory (.element_of whole (.copy (c.local_of index))))
  | _ => none

-- The strict subtractions fault unless index < length. The address itself wraps.
def in_slice (index : Variable) (ty : Ty) (slice : Language.Body × Location)
    : Option (Language.Body × Location) := do
  let (before, start) ← select 0 0 slice
  let (_, count) ← select 0 1 slice
  let subtract :=
    fun amount =>
      c.count_local ≔ .binary (.sub .strict) .usize (.copy c.count_local) amount
  let position := Language.Operand.copy (c.local_of index)
  return (
    before
    +++ c.count_local ≔ value_at count
    +++ c.cursor_local ≔ value_at start
    +++ subtract position
    +++ subtract (.constant .usize 1),
    .in_memory (.further (.deref (.copy c.cursor_local) (c.mir_ty ty)) position)
  )

-- Alternate scratch locals so no later step depends on an index.
def element_local (c : Lowering) : Place → Local
  | .variable _ => c.scratch 6
  | .element base _ _ =>
      if c.element_local base == c.scratch 6 then c.scratch 7 else c.scratch 6
  | .deref base _ | .field base _ _ | .payload base _ _ _ => c.element_local base

def by_address (dest : Local) (ty : Ty)
    : Language.Body × Location → Option (Language.Body × Location)
  | (before, .in_memory p) => some (before +++ dest ≔ .address_of p, c.behind dest ty)
  | _ => none

def locate (c : Lowering) : Place → Option (Language.Body × Location)
  | .variable x => do
      let it ← c.f.variables[x]?
      match it.home with
      | .in_local => return (.skip, .in_variable (c.local_of x))
      | _ => return (.skip, c.behind (c.local_of x) it.ty)
  | .deref base ty => do
      c.follow (← type_of c.f base) ty (← c.locate base)
  | .field base i _ => c.locate base >>= select 0 i
  | .payload base v i _ => c.locate base >>= select v i
  | .element base i ty => do
      let whole ← type_of c.f base
      let found ← c.locate base
      let elem ←
        if is_slice c.lang c.f.table whole then
          c.in_slice i ty found
        else
          c.in_array i found
      c.by_address (c.element_local base) ty elem

def with_place (p : Place) (act : Location → Option Language.Body)
    : Option Language.Body := do
  let (before, found) ← c.locate p
  return before +++ (← act found)

def load_into (x : Local) (source : Location) : Option Language.Body :=
  some (x ≔ value_at source)

def address_into (x : Local) : Location → Option Language.Body
  | .in_memory p => some (x ≔ .address_of p)
  | _ => none

def store (value : Language.Operand) : Location → Option Language.Body
  | .in_variable x => some (x ≔ .operand value)
  | .in_memory p => some (single (.store p value))
  | _ => none

def tag_into (dest : Local) : Location → Option Language.Body
  | .in_variable x => some (dest ≔ .variant_of (.copy x))
  | .in_memory p => some (dest ≔ .variant_at p)
  | _ => none

def switch_on (place : Place) (arms : Language.Arms) : Option Language.Body :=
  match type_of c.f place >>= term_at c.f.table with
  | some (.scalar _) => some (single (.switch (.copy (c.local_of (root_of place))) arms))
  | _ =>
      in_order
        [
          c.with_place place (tag_into c.tag_local),
          some (single (.switch (.copy c.tag_local) arms))
        ]

def point_at (dest : Local) (place : Place) := c.with_place place (address_into dest)

-- Values and calls
def method_ref (w : Witness) (trait : Language.TraitId) (index : Nat)
    (own : List Language.GenericArg)
    : Language.FunctionRef :=
  let direct : Option Language.FunctionRef := do
    let .impl id args ← term_at c.f.table w | none
    return .function (← c.lang.own_method id index) (c.known args ++ own)
  direct.getD (.method (.known (c.term w)) trait index own)

def function_ref : Callee → Language.FunctionRef
  | .function id args => .function id (c.known args)
  | .method w trait index args => c.method_ref w trait index (c.known args)
  | .dyn_method part trait index args =>
      let table := Language.Operand.copy c.table_local
      let witness : Language.GenericArg :=
        match part with
        | none => .from_table table
        | some n => .table_part table n
      .method witness trait index (c.known args)
  | .indirect x => .indirect (.copy (c.local_of x))

def plain_call (dest : Local) (callee : Callee) (xs : List Language.Operand) :=
  single (.call dest (c.function_ref callee) xs)

def lower_call (dest : Local) : Callee → List Language.Operand → Option Language.Body
  | callee@(.function id args), xs =>
      match c.lang.intrinsics id with
      | some it =>
          let ts := args.terms.filter (!is_marker c.f.table ·)
          expand c.lang.drop c.cursor_local dest it
            (ts.map fun ty => (c.mir_ty ty, c.term ty)) xs
      | none => some (c.plain_call dest callee xs)
  | callee@(.dyn_method ..), receiver :: others =>
      some
        (c.cursor_local ≔ .extract receiver 0 0
          +++ c.table_local ≔ .extract receiver 0 1
          +++ c.plain_call dest callee (.copy c.cursor_local :: others))
  | callee, xs => some (c.plain_call dest callee xs)

def with_type (a : Operand) (build : Language.Ty → Language.Operand → Language.Body)
    : Option Language.Body := do
  return build (c.mir_ty (← operand_type c.f a)) (c.lower_operand a)

def copy_words (dest : Local) (ty : Ty) (source : Language.Body × Location)
    : Option Language.Body := do
  let second := if is_slice c.lang c.f.table ty then c.count_local else c.table_local
  let (before,start) ← select 0 0 source
  let (_,rest) ← select 0 1 source
  return before
  +++ second ≔ value_at rest
  +++ c.cursor_local ≔ value_at start
  +++ dest ≔ .construct (c.mir_ty ty) 0 [.copy c.cursor_local, .copy second]

-- A method that takes self has emptied the box.
def free_receiver : Callee → List Operand → Language.Body
  | .dyn_method .., receiver :: _ =>
      match operand_type c.f receiver >>= term_at c.f.table with
      | some (.named id _) =>
          if id == c.lang.box_dyn then
            single
              (.call c.unit_local (.function c.lang.free_dyn [])
                [.copy c.cursor_local, .copy c.table_local])
          else
            .skip
      | _ => .skip
  | _, _ => .skip

def lower_rvalue (dest : Local) (ty : Ty) : Rvalue → Option Language.Body
  | .operand a => some (dest ≔ .operand (c.lower_operand a))
  | .read p | .take p => c.with_place p (load_into dest)
  | .borrow _ p | .address p => c.point_at dest p
  | .variant_of p => c.with_place p (tag_into dest)
  | .const_value it => some (dest ≔ .const_value (c.term it))
  | .borrow_static id => some (dest ≔ .static_pointer id)
  | .thread_local id => some (dest ≔ .thread_local_pointer id)
  | .unary op a => c.with_type a fun src x => dest ≔ .unary op src x
  | .binary op a b =>
      c.with_type a fun src x => dest ≔ .binary op src x (c.lower_operand b)
  | .cast a => c.with_type a fun src x => dest ≔ lower_cast src (c.mir_ty ty) x
  | .construct v fields =>
      some (dest ≔ .construct (c.mir_ty ty) v (fields.map c.lower_operand))
  | .repeat a _ => some (dest ≔ .intrinsic (.repeat (c.mir_ty ty)) [c.lower_operand a])
  | .to_slice a count =>
      some
        (c.count_local ≔ .const_value (c.term count)
          +++ dest ≔ .construct (c.mir_ty ty) 0 [c.lower_operand a, .copy c.count_local])
  | .reborrow p => c.locate p >>= c.copy_words dest ty
  | .to_table w _ => some (dest ≔ .table_pointer (c.term w))
  | .to_pointer callee => some (dest ≔ .function_pointer (c.function_ref callee))

-- Drop flags
def flags (test : Place → Bool) : List Variable :=
  (c.f.flagged.zipIdx c.f.variables.length).filterMap
    fun (p,x) =>
      if test p then some x else none

def flags_of (xs : List Variable) := c.flags fun p => xs.contains (root_of p)

def set_flags (bits : Nat) (xs : List Variable) : Option Language.Body :=
  in_order (xs.map fun x => some (c.local_of x ≔ .operand (.constant .bool bits)))

def start_flags : Option Language.Body :=
  let params := c.f.flagged.filter fun p => root_of p < c.f.parameter_count
  in_order
    (params.map
      fun p =>
        let full := is_within (same_place (.variable (root_of p))) p
        c.set_flags (if full then 1 else 0) (c.flags (same_place p)))

def if_full (p : Place) (body : Language.Body) : Option Language.Body :=
  match c.flags (same_place p) with
  | [] => some body
  | flag :: _ => some (single (.cond (.copy (c.local_of flag)) body .skip))

def call_drop (p : Place) (w : Witness) : Option Language.Body := do
  let before ← c.point_at c.cursor_local p
  return before
  +++ single (.call c.unit_local (c.method_ref w c.lang.drop 0 []) [.copy c.cursor_local])

-- Scopes
def enter (x : Variable) (body : Language.Body) : Option Language.Body := do
  let it ← c.f.variables[x]?
  match it.home with
  | .in_local => return body
  | .on_stack => return single (.with_storage (c.local_of x) (c.mir_ty it.ty) body)
  | .in_frame =>
      let slot ← c.convention.frame_field x
      return c.local_of x ≔ .address_of slot +++ body

def enter_all (xs : List Variable) (body : Language.Body) : Option Language.Body :=
  xs.foldrM c.enter body

mutual
  def lower_statement (c : Lowering) : Statement → Option Language.Body
    | .assign x value => do
        c.lower_rvalue (c.local_of x) (← type_of c.f (.variable x)) value
    | .call x callee xs =>
        in_order
          [
            c.lower_call (c.local_of x) callee (xs.map c.lower_operand),
            some (c.free_receiver callee xs)
          ]
    | .write p a => c.with_place p (store (c.lower_operand a))
    | .unpack _ _ => some .skip
    | .replace p a w => do
        let ty ← type_of c.f p
        in_order [c.call_drop p w, store (c.lower_operand a) (c.behind c.cursor_local ty)]
    | .drop p w => c.call_drop p w >>= c.if_full p
    | .scope xs body =>
        in_order [c.set_flags 0 (c.flags_of xs), c.lower_body body] >>= c.enter_all xs
    | .branch test yes no => do
        return single
          (.cond (c.lower_operand test) (← c.lower_body yes) (← c.lower_body no))
    | .switch p arms => c.lower_arms arms >>= c.switch_on p
    | .block body => do return single (.block (← c.lower_body body))
    | .loop body => do return single (.loop (← c.lower_body body))
    | .exit depth => some (single (.exit depth))
    | .return value => some (c.convention.on_return (c.lower_operand value))
    | .abort => some (single (.abort .user_abort))
    | .unreachable => some (single .unreachable)
    | .await x future polled w state kept _ =>
        c.convention.on_await x future polled w state kept
    | .note it => c.convention.on_note it

  def lower_body (c : Lowering) : Body → Option Language.Body
    | .skip => some .skip
    | .seq _ first rest =>
        let own := c.lower_statement first
        let clear := c.set_flags 0 (c.flags (empties first))
        -- Nothing may come between an owning borrow and its consuming call.
        let steps := if is_owning_borrow first then [clear, own] else [own, clear]
        in_order (steps ++ [c.set_flags 1 (c.flags (fills first)), c.lower_body rest])

  def lower_arms (c : Lowering) : Arms → Option Language.Arms
    | .otherwise body => do return .otherwise (← c.lower_body body)
    | .arm keys body rest => do
        return .arm keys (← c.lower_body body) (← c.lower_arms rest)
end

end Lowering

def plain : Convention where
  first_variable := 0
  frame_field := fun _ => none
  on_note := fun _ => some .skip
  on_return := fun value => single (.return value)
  on_await := fun _ _ _ _ _ _ => none

def lower_function (lang : LangItems) (f : Function) : Option Language.Function := do
  let c : Lowering := {lang, f, convention := plain}
  let body ← in_order [c.start_flags, c.lower_body f.body]
  let locals := c.local_types
  return {
    generics := erase_table lang f.table
    parameters := locals.take f.parameter_count
    result := c.mir_ty f.result
    variables := locals.drop f.parameter_count
    body
  }

end Rattle.Typed
