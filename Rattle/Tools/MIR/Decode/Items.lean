-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Decodes packed MIR according to rattle/compiler/mir/specs/Items.antt.

module

public import Rattle.Tools.MIR.Decode.Bodies
public import Rattle.Tools.MIR.Decode.Constants
public import Rattle.Logic.Semantics.Denotation.Coroutine

@[expose] public section
namespace Rattle.Codec
open Language

-- compiler/mir/src/item.rt:15 (Generics)
def getGenerics : Parser Generics := do
  return ⟨← u32, ← packed getTerm⟩

-- compiler/mir/src/item.rt:22 (Entry)
def getEntry : Parser (Language.Function → Language.Function) := do
  match ← byte with
  | 0 => return id
  | 1 =>
      let tag ← getPlace
      let localId ← u32
      let count ← u32
      return fun f => Denotation.resumed ⟨f, tag, localId, count⟩
  | tag => failureAt s!"invalid Entry tag {tag}"

-- Items.function_of applies the entry to the written function.
def getFunction (limit : Nat) : Parser Language.Function := do
  let generics ← getGenerics
  let parameters ← packed getTy
  let result ← getTy
  let variables ← packed getTy
  let enter ← getEntry
  return enter ⟨generics, parameters, result, variables, ← getBody limit⟩

-- compiler/mir/src/item.rt:41 (Repr)
def getRepresentation : Parser Language.Repr := do
  return ⟨
    ← packed (packed u32),
    ← packed signed64,
    ← optionalField getIntTy,
    ← word64,
    ← optionalField (pair word64 word64)
  ⟩

-- compiler/mir/src/item.rt:51 (TypeDefinition)
def getTypeDefinition : Parser TypeDefinition := do
  return ⟨← getGenerics, ← packed (packed getTy), ← getRepresentation, ← boolean⟩

-- compiler/mir/src/item.rt:60 (Method)
def getMethod : Parser (FunctionId × List TermIndex) := do
  return ⟨← word64, ← packed u32⟩

-- compiler/mir/src/item.rt:67 (ImplConstant)
def getImplConstant : Parser ImplConstant := do
  match ← byte with
  | 0 => return .in_static (← word64)
  | 1 => return .forwarded (← u32) (← word64) (← u32)
  | 2 => return .const_parameter (← u32)
  | tag => failureAt s!"invalid ImplConstant tag {tag}"

-- compiler/mir/src/item.rt:75 (Impl)
def getImpl : Parser Impl := do
  return ⟨
    ← word64,
    ← getGenerics,
    ← packed u32,
    ← packed getImplConstant,
    ← packed getMethod
  ⟩

-- compiler/mir/src/item.rt:84 (ThreadLocal)
def getThreadLocal : Parser ThreadLocal := do
  return ⟨← packed getTerm, ← getTy⟩

-- compiler/mir/src/item.rt:90 (Static)
def getStatic (limit : Nat) : Parser Static := do
  return ⟨← word64, ← packed getTerm, ← getTy, ← getConstant limit, ← boolean⟩

-- compiler/mir/src/item.rt:99 (Declaration)
inductive Declaration where
  | type_definition : TypeDefinition → Declaration
  | impl : Impl → Declaration
  | thread_local : ThreadLocal → Declaration
  | static : Static → Declaration
deriving _root_.Repr, BEq

def getDeclaration (limit : Nat) : Parser Declaration := do
  match ← byte with
  | 0 => return .type_definition (← getTypeDefinition)
  | 1 => return .impl (← getImpl)
  | 2 => return .thread_local (← getThreadLocal)
  | 3 => return .static (← getStatic limit)
  | tag => failureAt s!"invalid Declaration tag {tag}"

end Rattle.Codec
