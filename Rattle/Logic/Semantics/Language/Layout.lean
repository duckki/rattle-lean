-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/language/src/Layout.antt

module

public import Rattle.Logic.Semantics.Language.Layout.Rules
public import Rattle.Logic.Semantics.Language.Layout.Scalars
public import Rattle.Logic.Semantics.Language.Layout.Shapes
public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Target
public import Rattle.Logic.Semantics.Language.Types
public import Rattle.Logic.Semantics.Language.Value

@[expose] public section
namespace Rattle.Language

open Ty
open Concrete

-- How values are represented as bytes.
def extent_of : Layout → Extent
  | layout =>
      {
        size := layout.size,
        align := layout.align,
        inhabited := layout.inhabited,
        niche := layout.niche
      }

def shape_from : Arrangement → List (List Layout) → Shape
  | it, variants =>
      {
        size := it.extent.size,
        align := it.extent.align,
        inhabited := it.extent.inhabited,
        variants :=
          pair_up
            (pair_up (C := Field)
              fun offset layout => { offset := offset, layout := layout })
            it.offsets variants,
        tag := it.tag,
        tags := it.tags,
        untagged := it.untagged,
        niche := it.extent.niche
      }

def is_order : (fields : List Concrete) → (order : List Nat) → Bool
  | _, [] => true
  | fields, order =>
      eqb (List.length order) (List.length fields)
      && all_below (List.length fields) fun number => any (eqb number) order

def can_restrict
    : (variants : List (List Concrete))
      → (size : Nat)
      → (valid : Option (Nat × Nat))
      → Bool
  | _, _, none => true
  | [[scalar (Ty.int ty)]], size, (some (first, last)) =>
      eqb size (width ty / 8) && leb size 8 && leb first last && ltb first (256 ^ size)
  | _, _, _ => false

-- Whether a `repr` makes sense for these variants.
def is_supported : Target → Repr → List (List Concrete) → Shape → Bool
  | target, repr, variants, shape =>
      let tag_size : Nat :=
        (match repr.tag with
          | some ty => width ty / 8
          | none => 8);
      all (fun it => it) (pair_up is_order variants repr.orders)
      && leb tag_size 8
      && fits_in tag_size repr.discriminants
      && ltb 0 repr.align
      && eqb (max_align target % repr.align) 0
      && can_restrict variants shape.size repr.valid

def is_vector : (lane : Concrete) → (count : Nat) → Bool
  | (scalar unit), _ => false
  | (scalar _), count => ltb 0 count && eqb (Nat.land count (count - 1)) 0
  | _, _ => false

def if_small (declarations : Declarations) : Shape → Option Shape
  | shape => only_if (leb shape.size (max_type_size declarations.target)) shape

def arrange (declarations : Declarations)
    : Repr → List (List Concrete) → List (List Layout) → Option Shape
  | repr, types, variants =>
      let shape :=
        shape_from
          (arrangement_of declarations.target repr
            (List.map (List.map extent_of) variants))
          variants;
      only_if
        (tags_differ shape.tags && is_supported declarations.target repr types shape)
        shape

def shape_by (declarations : Declarations)
    : (field_layout : Concrete → Option Layout) → Concrete → Option Shape
  | field_layout, (Concrete.array_of element count) =>
      bind (field_layout element) fun layout => some (array_shape layout count)
  -- A vector lies in memory as an array does, but is aligned to its size.
  | field_layout, (Concrete.simd_of lane count) => do
      let layout ← bind (only_if (is_vector lane count) lane) field_layout
      some ({ (array_shape layout count) with align := count * layout.size })
  | field_layout, (Concrete.instance_of id arguments) => do
      let definition ← declarations.types id
      let variants ← variants_of declarations (Concrete.instance_of id arguments)
      bind (traverse (traverse field_layout) variants)
        (arrange declarations definition.repr variants)
  | _, _ => none

def composite_layout (declarations : Declarations)
    : (field_layout : Concrete → Option Layout) → Concrete → Option Layout
  | field_layout, ty =>
      bind (bind (shape_by declarations field_layout ty) (if_small declarations))
        fun shape => some (aggregate_layout declarations.target ty shape)

def layout_within (declarations : Declarations) : (depth : Nat) → Concrete → Option Layout
  | 0, _ => none
  | (Nat.succ _), (scalar ty) => scalar_layout declarations.target ty
  | (Nat.succ depth), (Concrete.maybe_uninit_of ty) =>
      bind (layout_within declarations depth ty)
        fun inner => some (maybe_uninit_layout ty inner)
  | (Nat.succ depth), (Concrete.instance_of id arguments) => do
      let definition ← declarations.types id
      let layout ←
        bind
          (composite_layout declarations
            (fun field => layout_within declarations depth field)
            (Concrete.instance_of id arguments))
          fun plain => some (restricted declarations.target definition.repr.valid plain)
      some ({ layout with niche := cond definition.hides_niche no_niche layout.niche })
  | (Nat.succ depth), ty =>
      composite_layout declarations (fun field => layout_within declarations depth field)
        ty

-- A type has no layout if it nests too deeply or is too large, if its `repr` isn't supported or
-- repeats a tag, or if it is a `simd` that fails `is_vector`.
def layout_of (declarations : Declarations) : Concrete → Option Layout :=
  layout_within declarations (Nat.succ declarations.limits.max_type_depth)

def shape_of (declarations : Declarations) : Concrete → Option Shape :=
  shape_by declarations (layout_within declarations declarations.limits.max_type_depth)

end Rattle.Language
