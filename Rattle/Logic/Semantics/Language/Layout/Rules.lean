-- Modified by Anthropic, 2026-12-14
-- Ported from rattle/logic/semantics/language/src/Layout/Rules.antt

module

public import Rattle.Logic.Semantics.Integers.Integer
public import Rattle.Logic.Semantics.Language.Bytes
public import Rattle.Logic.Semantics.Language.Layout.Scalars
public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Target
public import Rattle.Logic.Semantics.Language.Value

@[expose] public section
namespace Rattle.Language

open Rattle.Integers
open Rattle.Integers.ℤ

-- How a shape is chosen. These rules pick tags and niches, but fields lie in the order that the
-- type gives.
def largest {A : Type} : (A → Nat) → List A → Nat
  | _, [] => 0
  | f, (first :: rest) => max (f first) (largest f rest)

-- The last item with the highest score.
def last_best {A : Type} : (score : A → Nat) → List A → Option A
  | _, [] => none
  | score, (first :: rest) =>
      (match (last_best score rest) with
        | some later => some (cond (ltb (score later) (score first)) first later)
        | none => some first)

def smallest {A : Type} : (A → Nat) → (at_most : Nat) → List A → Nat
  | _, at_most, [] => at_most
  | f, at_most, (first :: rest) => min (f first) (smallest f at_most rest)

-- ---- Fields
-- All that the rules know of a type.
structure Extent : Type where
  size : Nat
  align : Nat
  inhabited : Bool
  niche : Niche

structure Slot : Type where
  offset : Nat
  extent : Extent

def round_up : (n align : Nat) → Nat
  | n, align => n + (align - n % align) % align

def place_fields : (start : Nat) → List Extent → List Slot
  | _, [] => []
  | start, (extent :: rest) =>
      let offset := round_up start extent.align;
      { offset := offset, extent := extent } :: place_fields (offset + extent.size) rest

def fields_end : List Slot → Nat :=
  largest fun (field : Slot) => field.offset + field.extent.size

-- Where field `number` is, if these fields lie in this order from `start` on.
def offset_in : List Extent → (number start : Nat) → (order : List Nat) → Nat
  | _, _, start, [] => start
  | extents, number, start, (next :: rest) =>
      (match extents[next]? with
        | some extent =>
            let offset := round_up start extent.align;
            cond (eqb next number) offset
              (offset_in extents number (offset + extent.size) rest)
        | none => start)

def at_offsets : ((number : Nat) → Nat) → List Extent → List Slot
  | _, [] => []
  | offset, (extent :: rest) =>
      { offset := offset 0, extent := extent }
      :: at_offsets (fun number => offset (Nat.succ number)) rest

def place_in_order : (order : List Nat) → (start : Nat) → List Extent → List Slot
  | [], start, extents => place_fields start extents
  | order, start, extents =>
      at_offsets (fun number => offset_in extents number start order) extents

-- The largest niche. Of equals it is the first in memory, unless the last has more room before it
-- than the first has after it.
def best_niche : (size : Nat) → List Niche → Niche
  | size, niches =>
      let most := largest (fun (gap : Niche) => gap.numbers.size) niches;
      let equals :=
        without (fun (gap : Niche) => ltb gap.numbers.size (max 1 most)) niches;
      (match (last_best (fun (gap : Niche) => size - gap.bytes.start) equals) with
        | some first =>
            (match (last_best (fun (gap : Niche) => gap.bytes.start) equals) with
              | some last =>
                  cond
                    (ltb 0 first.bytes.start
                      && ltb (size - end_of first.bytes) last.bytes.start)
                    last first
              | none => first)
        | none => no_niche)

-- A variant, with the size, alignment and niche that it would have as a struct.
structure Case : Type where
  index : Nat
  discriminant : ℤ
  order : List Nat
  extents : List Extent
  size : Nat
  align : Nat
  niche : Niche

def case_of : Repr → (index : Nat) → List Extent → Case
  | repr, index, extents =>
      let order := List.getD repr.orders index [];
      let fields := place_in_order order 0 extents;
      let align :=
        max (max 1 repr.align) (largest (fun (extent : Extent) => extent.align) extents);
      let size := round_up (fields_end fields) align;
      {
        index := index,
        discriminant := List.getD repr.discriminants index (ℤ.pos index),
        order := order,
        extents := extents,
        size := size,
        align := align,
        niche :=
          best_niche size
            (List.map (fun (field : Slot) => moved_niche field.offset field.extent.niche)
              fields)
      }

def cases_from : Repr → (index : Nat) → List (List Extent) → List Case
  | _, _, [] => []
  | repr, index, (first :: rest) =>
      case_of repr index first :: cases_from repr (index + 1) rest

def in_memory : Case → List Extent
  | «case» =>
      (match (traverse (fun i => «case».extents[i]?) «case».order) with
        | some (first :: rest) => first :: rest
        | _ => «case».extents)

def has_no_values : Case → Bool
  | «case» => any (fun (extent : Extent) => not extent.inhabited) «case».extents

def takes_no_room : Extent → Bool
  | extent => eqb extent.size 0 && eqb extent.align 1

-- A variant with no values still needs its room, since a program may write some of its fields.
def present : List Case → List Case :=
  without fun («case» : Case) => has_no_values «case» && all takes_no_room «case».extents

-- ---- Tags
def fits_in : (size : Nat) → List ℤ → Bool
  | size, numbers =>
      let below_zero := largest negative_part numbers;
      let limit := cond (eqb below_zero 0) (256 ^ size) (256 ^ size / 2);
      leb below_zero limit && ltb (largest positive_part numbers) limit

-- The longest run of numbers that has none of these. Of equals it is the one after the greatest,
-- and otherwise the lowest.
def longest_gap : (count : Nat) → List Nat → Range
  | count, used =>
      let steps := fun («from» to : Nat) => (to + count - «from» - 1) % count;
      let free_after := fun (n : Nat) => smallest (steps n) count used;
      let greatest := largest (fun n => n) used;
      (match (last_best (fun (it : Nat × Nat) => it.2 * count + steps it.1 greatest)
                (List.map (β := Nat × Nat) (fun n => (n, free_after n)) used)) with
        | some (n, free) => range ((n + 1) % count) free
        | none => range 1 (count - 1))

-- Whether to take tags from a niche's end and not from its start. This keeps them near zero.
def takes_the_end : Niche → (wanted : Nat) → Bool
  | gap, wanted =>
      let count := 256 ^ gap.bytes.size;
      let first_valid := end_of gap.numbers % count;
      let last_valid := (gap.numbers.start + count - 1) % count;
      let from_zero := fun (n : Nat) => min (n % count) (count - n % count);
      let is_like_bool := eqb first_valid 0 && eqb last_valid 1;
      cond (eqb wanted 1 && not is_like_bool)
        (leb (from_zero (end_of gap.numbers - 1)) (from_zero gap.numbers.start))
        (leb first_valid last_valid
          && cond (ltb (first_valid + last_valid) count) (leb wanted first_valid)
              (ltb count (last_valid + wanted)))

-- ---- The three ways to lay out variants
structure Plan : Type where
  size : Nat
  align : Nat
  start : Case → Nat  -- where its fields begin
  tag : Range
  tag_of : Case → Option Nat
  untagged : Option Nat
  niche : Niche

def cases_align (_target : Target) (cases : List Case) : Nat :=
  max 1 (largest (fun («case» : Case) => «case».align) cases)

-- At most one variant is present, as in a struct.
def with_no_tag (target : Target) (cases : List Case) : Plan :=
  let only := (present cases)[0]?;
  {
    size :=
      round_up (largest (fun («case» : Case) => «case».size) cases)
        (cases_align target cases),
    align := (cases_align target cases),
    start := fun _ => 0,
    tag := range 0 0,
    tag_of := fun _ => none,
    untagged := bind only fun «case» => some «case».index,
    niche :=
      (match only with
        | some «case» => «case».niche
        | none => no_niche)
  }

def discriminants (_target : Target) (cases : List Case) : List ℤ :=
  List.map (fun («case» : Case) => «case».discriminant) (without has_no_values cases)

-- The fewest bytes that hold the discriminants, widened over any padding that would follow.
-- It stops at 8, so that code that builds a layout at run time needs only words.
def tag_size (target : Target) (cases : List Case) : Nat :=
  let first_field :=
    fun («case» : Case) =>
      find (fun (extent : Extent) => not (takes_no_room extent)) (in_memory «case»);
  let room :=
    smallest
      (fun «case» =>
        (match (first_field «case») with
          | some extent => extent.align
          | none => 32))
      32 cases;
  let narrowest :=
    smallest (fun size => size) 8
      (without (fun size => not (fits_in size (discriminants target cases))) [1, 2, 4]);
  cond (leb room 16 && eqb (int_align target room) room) (max narrowest (min room 8))
    narrowest

def with_tag_in_front (target : Target) (cases : List Case) : (size : Nat) → Plan
  | size =>
      let align := max (int_align target size) (cases_align target cases);
      let number := fun (discriminant : ℤ) => modulo discriminant (256 ^ size);
      let last_byte :=
        largest
          (fun («case» : Case) =>
            fields_end (place_in_order «case».order size «case».extents))
          cases;
      {
        size := round_up (max size last_byte) align,
        align := align,
        start := fun _ => size,
        tag := range 0 size,
        tag_of :=
          fun «case» => only_if (not (has_no_values «case»)) (number «case».discriminant),
        untagged := none,
        niche :=
          niche (range 0 size)
            (longest_gap (256 ^ size) (List.map number (discriminants target cases)))
      }

-- The tag is in the largest variant's niche, and every other variant goes before or after it.
def with_tag_in_niche (target : Target) (cases : List Case) : Option Plan :=
  bind (last_best (fun («case» : Case) => «case».size) cases)
    fun host =>
      let gap := host.niche;
      let is_host := fun («case» : Case) => eqb «case».index host.index;
      let guests :=
        List.map (fun («case» : Case) => «case».index) (without is_host (present cases));
      let lowest := smallest (fun n => n) (List.length cases) guests;
      let indices := range lowest (largest (fun n => n) guests + 1 - lowest);
      let left := gap.numbers.size - indices.size;
      let at_end := takes_the_end gap indices.size;
      let first_tag := gap.numbers.start + cond at_end left 0;
      let size := round_up host.size (cases_align target cases);
      let start :=
        fun («case» : Case) =>
          cond (is_host «case» || leb «case».size gap.bytes.start) 0
            (round_up (end_of gap.bytes) «case».align);
      only_if
        (leb indices.size gap.numbers.size
          && all (fun («case» : Case) => leb (start «case» + «case».size) size) cases)
        ({
          size := size,
          align := (cases_align target cases),
          start := start,
          tag := gap.bytes,
          tag_of :=
            fun «case» =>
              only_if (in_range indices «case».index && not (is_host «case»))
                ((first_tag + «case».index - lowest) % 256 ^ gap.bytes.size),
          untagged := some host.index,
          niche :=
            niche gap.bytes (range (gap.numbers.start + cond at_end 0 indices.size) left)
        })

-- The smaller plan, or else the one that leaves the larger niche.
def best_plan (target : Target) (cases : List Case) : Plan :=
  let plain := with_tag_in_front target cases (tag_size target cases);
  let is_better :=
    fun (other : Plan) =>
      ltb other.size plain.size
      || eqb other.size plain.size
          && ltb plain.niche.numbers.size other.niche.numbers.size;
  cond (leb (List.length (present cases)) 1) (with_no_tag target cases)
    ((match (with_tag_in_niche target cases) with
      | some other => cond (is_better other) other plain
      | none => plain))

structure Arrangement : Type where
  extent : Extent
  offsets : List (List Nat)  -- by variant, and then by field number
  tag : Range
  tags : List (Option Nat)
  untagged : Option Nat

def arrangement_of : Target → Repr → (variants : List (List Extent)) → Arrangement
  | target, repr, variants =>
      let cases := cases_from repr 0 variants;
      let plan : Plan :=
        (match repr.tag with
          | some ty => with_tag_in_front target cases (width ty / 8)
          | none => best_plan target cases);
      let offsets :=
        fun («case» : Case) =>
          List.map (fun (field : Slot) => field.offset)
            (place_in_order «case».order (plan.start «case») «case».extents);
      {
        extent :=
          {
            size := plan.size,
            align := plan.align,
            inhabited := not (all has_no_values cases),
            niche := plan.niche
          },
        offsets := List.map offsets cases,
        tag := plan.tag,
        tags := List.map plan.tag_of cases,
        untagged := plan.untagged
      }

end Rattle.Language
