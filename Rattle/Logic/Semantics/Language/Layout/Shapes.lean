-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/language/src/Layout/Shapes.antt

module

public import Rattle.Logic.Semantics.Language.Bytes
public import Rattle.Logic.Semantics.Language.Layout.Scalars
public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Target
public import Rattle.Logic.Semantics.Language.Types
public import Rattle.Logic.Semantics.Language.Value

@[expose] public section
namespace Rattle.Language

open Value
open Values
open Provenance
open Byte

-- Where a struct's, enum's or array's parts lie, and how its values become bytes.
structure Field : Type where
  offset : Nat
  layout : Layout

def field_range : Field → Range
  | field => range field.offset field.layout.size

def field_niche : Field → Niche
  | field => moved_niche field.offset field.layout.niche

structure Shape : Type where
  size : Nat
  align : Nat
  inhabited : Bool
  variants : List (List Field)  -- each one's fields by number, wherever they lie
  tag : Range  -- the bytes that tell variants apart
  tags : List (Option Nat)  -- the number that each variant puts there, if any
  untagged : Option Nat  -- the variant that every other number stands for
  niche : Niche

-- Padding is uninitialized.
def encode_fields : (nans : Nat) → List Field → Values → Option Bytes
  | _, [], Values.no_values => some fun _ => uninit
  | nans, (field :: fields), (Values.next_value value values) => do
      let first ← field.layout.encode (nans / 256 ^ field.offset) value
      let rest ← encode_fields nans fields values
      some (overwrite (field_range field) first rest)
  | _, _, _ => none

def decode_fields : List Field → Bytes → Option Values
  | [], _ => some Values.no_values
  | (field :: fields), bytes => do
      let value ← field.layout.decode (from_offset field.offset bytes)
      let values ← decode_fields fields bytes
      some (Values.next_value value values)

def is_number : Nat → Option Nat → Bool
  | n, (some m) => eqb m n
  | _, none => false

def index_of_tag
    : Nat → (first : Nat) → List (Option Nat) → (otherwise : Option Nat) → Option Nat
  | _, _, [], otherwise => otherwise
  | n, index, (tag :: rest), otherwise =>
      cond (is_number n tag) (some index) (index_of_tag n (index + 1) rest otherwise)

def tag_of_variant (shape : Shape) : Nat → Option Nat
  | variant => bind shape.tags[variant]? fun tag => tag

def variant_of_tag (shape : Shape) : Nat → Option Nat
  | n => index_of_tag n 0 shape.tags shape.untagged

-- The variant that the tag's own bytes stand for.
def read_variant (shape : Shape) : Target → Bytes → Option Nat
  | target, bytes =>
      bind (read_number target.endianness shape.tag.size bytes) (variant_of_tag shape)

def with_tag (target : Target) (_ty : Concrete) (shape : Shape)
    : (variant : Nat) → Bytes → (tag : Option Nat) → Option Bytes
  | _, bytes, (some n) =>
      some
        (overwrite shape.tag
          (number_bytes target.endianness shape.tag.size n Provenance.no_provenance)
          bytes)
  | variant, bytes, none => only_if (is_number variant shape.untagged) bytes

def encode_variant (target : Target) (ty : Concrete) (shape : Shape)
    : (nans variant : Nat) → Values → Option Bytes
  | nans, variant, values => do
      let fields ← shape.variants[variant]?
      let bytes ← encode_fields nans fields values
      with_tag target ty shape variant bytes (tag_of_variant shape variant)

def decode_aggregate (target : Target) (ty : Concrete) (shape : Shape)
    : Bytes → Option Value
  | bytes => do
      let variant ← read_variant shape target (from_offset shape.tag.start bytes)
      let fields ← shape.variants[variant]?
      let values ← decode_fields fields bytes
      some (Value.aggregate ty variant values)

def aggregate_layout (target : Target) (ty : Concrete) (shape : Shape) : Layout :=
  {
    size := shape.size,
    align := shape.align,
    inhabited := shape.inhabited,
    niche := shape.niche,
    encode :=
      fun nans =>
        (fun
          | Value.aggregate own variant values =>
              cond (same_type own ty) (encode_variant target ty shape nans variant values)
                none
          | _ => none),
    decode := (decode_aggregate target ty shape)
  }

def elements : Layout → (start count : Nat) → List Field
  | _, _, 0 => []
  | layout, start, (Nat.succ count) =>
      { offset := start, layout := layout } :: elements layout (start + layout.size) count

-- Even an empty array has its element's alignment. Any other has its first element's niche.
def array_shape : (element : Layout) → (count : Nat) → Shape
  | element, count =>
      {
        size := count * element.size,
        align := element.align,
        inhabited := eqb count 0 || element.inhabited,
        variants := [elements element 0 count],
        tag := range 0 0,
        tags := [],
        untagged := some 0,
        niche :=
          (match count with
            | 0 => no_niche
            | Nat.succ _ => element.niche)
      }

def tags_differ : List (Option Nat) → Bool
  | [] => true
  | none :: rest => tags_differ rest
  | some n :: rest => not (any (is_number n) rest) && tags_differ rest

end Rattle.Language
