-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Decodes packed MIR according to rattle/compiler/mir/specs/Bodies.antt.

module

public import Rattle.Tools.MIR.Decode.Meaning

@[expose] public section
namespace Rattle.Codec
open Language

-- compiler/mir/src/body.rt:45 (Statement)
def getStatement : Nat → Parser Statement
  | 0 => failureAt "Statement nesting limit"
  | depth + 1 => do
      let body : Parser Body := do
        return (← packed (getStatement depth)).foldr Body.seq .skip
      match ← byte with
      | 0 => return .assign (← u32) (← getRvalue)
      | 1 => return .store (← getPlace) (← getOperand)
      | 2 => return .vector (← u32) (← getVectorOp)
      | 3 => return .bulk (← u32) (← getBulkOp) (← packed getOperand)
      | 4 => return .call (← u32) (← getFunctionRef) (← packed getOperand)
      | 5 => return .read_constant (← u32) (← getGenericArg) (← word64) (← u32)
      | 6 => return .with_storage (← u32) (← getTy) (← body)
      | 7 =>
          return .with_witness (← getOperand) (← word64) (← packed getTerm)
            (← packed getTy) (← body)
      | 8 => return .cond (← getOperand) (← body) (← body)
      | 9 =>
          let source ← getOperand
          let arms ← packed (pair (packed wide) body)
          let fallback ← body
          return .switch source
            (arms.foldr (fun (keys, b) rest => .arm keys b rest) (.otherwise fallback))
      | 10 => return .block (← body)
      | 11 => return .loop (← body)
      | 12 => return .exit (← u32)
      | 13 => return .return (← getOperand)
      | 14 => return .label (← u32)
      | 15 => return .abort (← getAbortKind)
      | 16 => return .unreachable
      | tag => failureAt s!"invalid Statement tag {tag}"

def getBody (limit : Nat) : Parser Body := do
  return (← packed (getStatement limit)).foldr Body.seq .skip

end Rattle.Codec
