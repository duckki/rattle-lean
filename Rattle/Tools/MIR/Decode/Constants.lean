-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Decodes packed MIR according to rattle/compiler/mir/specs/Constants.antt.

module

public import Rattle.Tools.MIR.Decode.Meaning

@[expose] public section
namespace Rattle.Codec
open Language

-- The wire count is zero for an empty list without a payload, or the
-- element count plus one. An aggregate with wire count one holds raw bytes.
def constants (action : Parser Constant) : Parser (List Constant) := do
  let count ← u32
  if count == 0 then return []
  if count == 1 then
    return (← takeBytes (← word32)).data.toList.map
      fun b => .scalar_constant (.int .u8) b.toNat
  packedField (many (count - 1) action)

def getConstant : Nat → Parser Constant
  | 0 => failureAt "Constant nesting limit"
  | depth + 1 => do
      match ← byte with
      | 0 => return .scalar_constant (← getTy) (← wide)
      | 1 =>
          let ty ← getTy
          let variant ← u32
          let fields ← constants (getConstant depth)
          return .aggregate_constant ty variant
            (fields.foldr Constants.next_constant .no_constants)
      | 2 => return .function_constant (← word64) (← packed u32)
      | 3 => return .table_constant (← u32)
      | 4 => return .static_constant (← word64) (← word64)
      | 5 =>
          let ty ← getTy
          let count ← word64
          -- Shape.single requires one encoded element (wire count = 1 + 1).
          unless (← u32) == 2 do
            failureAt "expected one repeated constant"
          let element ← packedField (getConstant depth)
          return .repeat_constant ty count element
      | tag => failureAt s!"invalid Constant tag {tag}"

end Rattle.Codec
