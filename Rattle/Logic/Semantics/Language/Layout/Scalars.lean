-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/language/src/Layout/Scalars.antt

module

public import Rattle.Logic.Semantics.Ieee.Bits
public import Rattle.Logic.Semantics.Ieee.Float
public import Rattle.Logic.Semantics.Language.Bytes
public import Rattle.Logic.Semantics.Language.Floats
public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Target
public import Rattle.Logic.Semantics.Language.Types
public import Rattle.Logic.Semantics.Language.Value

@[expose] public section
namespace Rattle.Language

open Rattle.Ieee
open Value
open Byte
open Provenance

-- What a layout is, and the layouts of the types that have no fields.
-- Numbers that some bytes of a valid value never hold, such as 2 to 255 for a `bool`.
structure Niche : Type where
  bytes : Range
  numbers : Range  -- it may run past the largest number, and then wraps around

def niche : (bytes numbers : Range) → Niche
  | bytes, numbers => { bytes := bytes, numbers := numbers }

def no_niche : Niche := niche (range 0 0) (range 0 0)

def in_niche : Niche → Nat → Bool
  | gap, n => in_range gap.numbers n || in_range gap.numbers (n + 256 ^ gap.bytes.size)

def moved_niche : (offset : Nat) → Niche → Niche
  | offset, gap => niche (range (offset + gap.bytes.start) gap.bytes.size) gap.numbers

structure Layout : Type where
  size : Nat
  align : Nat
  inhabited : Bool  -- false for an enum with no variants, and for what has to hold one
  niche : Niche
  -- `none` for a value of another type. A NaN with no bits gets them from its own bytes of `nans`.
  encode : (nans : Nat) → Value → Option Bytes
  decode : Bytes → Option Value  -- `none` for invalid bytes

def unit_layout : Layout :=
  {
    size := 0,
    align := 1,
    inhabited := true,
    niche := no_niche,
    encode :=
      fun _ =>
        (fun
          | unit => some fun _ => uninit
          | _ => none),
    decode := fun _ => some unit
  }

def bool_layout : Target → Layout
  | target =>
      {
        size := 1,
        align := 1,
        inhabited := true,
        niche := niche (range 0 1) (range 2 254),
        encode :=
          fun _ =>
            (fun
              | Value.bool b =>
                  some
                    (number_bytes target.endianness 1 (cond b 1 0)
                      Provenance.no_provenance)
              | _ => none),
        decode :=
          fun bytes =>
            bind (read_number target.endianness 1 bytes)
              fun n => only_if (ltb n 2) (Value.bool (eqb n 1))
      }

def int_layout : Target → IntTy → Layout
  | target, ty =>
      {
        size := width ty / 8,
        align := int_align target (width ty / 8),
        inhabited := true,
        niche := no_niche,
        encode :=
          fun _ =>
            (fun
              | int own n =>
                  only_if (eqb_IntTy own ty && fits ty n)
                    (number_bytes target.endianness (width ty / 8) (to_bits ty n)
                      Provenance.no_provenance)
              | _ => none),
        decode :=
          fun bytes =>
            bind (read_number target.endianness (width ty / 8) bytes)
              fun bits => some (int ty (from_bits ty bits))
      }

def pattern_bytes (target : Target) (format : Ieee.Format) : (bits : Nat) → Option Bytes
  | bits =>
      only_if (is_pattern format bits)
        (number_bytes target.endianness (float_size format) bits Provenance.no_provenance)

def read_pattern (target : Target) (format : Ieee.Format) : Bytes → Option Nat :=
  read_number target.endianness (float_size format)

-- A float has the size, alignment and byte order of its bits.
def float_layout (target : Target) (format : Ieee.Format) : Layout :=
  {
    int_layout target (bits_type format) with
      encode :=
        fun _ =>
          (fun
            | float own bits =>
                cond (eqb_Format own format) (pattern_bytes target format bits) none
            | _ => none),
      decode :=
        fun bytes =>
          bind (read_pattern target format bytes) fun bits => some (float format bits)
  }

-- Compiled code stores whichever NaN it has, and any NaN reads back as the one with no bits.
def maybe_nan_layout (target : Target) (format : Ieee.Format) : Layout :=
  {
    (float_layout target format) with
      encode :=
        fun nans =>
          (fun
            | maybe_nan own (some bits) =>
                cond (eqb_Format own format)
                  (cond (nan_bits format bits) none (pattern_bytes target format bits))
                  none
            | maybe_nan own none =>
                cond (eqb_Format own format)
                  (pattern_bytes target format (some_nan format nans)) none
            | _ => none),
      decode :=
        fun bytes =>
          bind (read_pattern target format bytes)
            fun bits => some (forget_nan format bits)
  }

-- A pointer's address is at least `lowest`.
def pointer_layout : Target → (lowest : Nat) → Layout
  | target, lowest =>
      let size := word_bytes target;
      {
        size := size,
        align := target.pointer_align,
        inhabited := true,
        niche := niche (range 0 size) (range 0 lowest),
        encode :=
          fun _ =>
            (fun
              | ptr p =>
                  only_if (leb lowest p.address && ltb p.address (256 ^ size))
                    (number_bytes target.endianness size p.address p.provenance)
              | _ => none),
        decode :=
          fun bytes =>
            bind (read_number target.endianness size bytes)
              fun address =>
                only_if (leb lowest address)
                  (ptr ({ address := address, provenance := read_provenance size bytes }))
      }

def scalar_layout : Target → Ty → Option Layout
  | _, Ty.unit => some unit_layout
  | target, Ty.bool => some (bool_layout target)
  | target, (Ty.int ty) => some (int_layout target ty)
  | target, (Ty.float format) => some (float_layout target format)
  | target, (Ty.maybe_nan format) => some (maybe_nan_layout target format)
  | target, Ty.raw_pointer => some (pointer_layout target 0)
  | target, Ty.non_null => some (pointer_layout target 1)
  | _, _ => none

def if_outside : Target → Niche → Bytes → Option Bytes
  | target, gap, bytes =>
      bind
        (read_number target.endianness gap.bytes.size (from_offset gap.bytes.start bytes))
        fun n => only_if (not (in_niche gap n)) bytes

-- The same layout, for only the values whose bytes are a number from `first` to `last`.
def restricted : Target → Option (Nat × Nat) → Layout → Layout
  | _, none, layout => layout
  | target, (some (first, last)), layout =>
      let count := 256 ^ layout.size;
      let past := min (last + 1) count;
      let gap :=
        niche (range 0 layout.size) (range (past % count) (count - (past - first)));
      {
        layout with
          niche := gap,
          encode :=
            fun nans value => bind (layout.encode nans value) (if_outside target gap),
          decode := fun bytes => bind (if_outside target gap bytes) layout.decode
      }

def is_byte : Byte → Bool
  | byte n _ => ltb n 256
  | _ => true

def maybe_uninit_layout : Concrete → (inner : Layout) → Layout
  | ty, inner =>
      {
        size := inner.size,
        align := inner.align,
        inhabited := true,
        niche := no_niche,
        encode :=
          fun _ =>
            (fun
              | any_bytes own list =>
                  cond (same_type own ty)
                    (only_if (eqb (List.length list) inner.size && all is_byte list)
                      (from_list list)) none
              | _ => none),
        decode := fun bytes => some (any_bytes ty (to_list inner.size bytes))
      }

end Rattle.Language
