-- Examples adapted from rattle/logic/semantics/machine/tests/src/{Programs,Vectors,Threads}.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Rattle
import Checks.Evaluation
import Checks.Lowering
import Checks.Safe
import Checks.ByRules
import Checks.Adequacy
import Checks.Planting
import Checks.Resources
import Checks.Rust
import Checks.RustAnTT
import Checks.RustBorrow
import Checks.RustPlaces
import Checks.RustRoutes
import Checks.RustComponents
import Checks.RustEntry
import Checks.RustEffects
import Checks.RustStorage
import Checks.RustControl
import Checks.RustEdges
import Checks.RustCoverage
import Checks.RustUniversal
import Checks.RustFresh
import Checks.RustFlags
import Checks.RustExclusiveTree
import Checks.RustStoreLoop
import Checks.RustEnclosures
import Checks.RustIndex
import Checks.RustExecution
import Checks.RustTranslation
import Checks.RustStructural
import Checks.RustCompatibility
import Logic.Semantics.Denotation.Clauses
import Logic.Semantics.Denotation.Digest
import Logic.Semantics.Denotation.Labels
import Logic.Semantics.Denotation.Lanes
import Logic.Semantics.Denotation.Tables
import Logic.Semantics.Denotation.Trees
import Logic.Semantics.Ieee.Hardware
import Logic.Semantics.Language.Enums
import Logic.Semantics.Language.Floats
import Logic.Semantics.Language.Layouts
import Logic.Semantics.Language.Operators
import Logic.Semantics.Language.Recorded
import Logic.Semantics.Machine.Bare
import Logic.Semantics.Machine.Build
import Logic.Semantics.Machine.Constants
import Logic.Semantics.Machine.Conventions
import Logic.Semantics.Machine.Coroutines
import Logic.Semantics.Machine.Deadlock
import Logic.Semantics.Machine.Enums
import Logic.Semantics.Machine.Fairness
import Logic.Semantics.Machine.Fetching
import Logic.Semantics.Machine.Floats
import Logic.Semantics.Machine.Generics
import Logic.Semantics.Machine.Intrinsics
import Logic.Semantics.Machine.Linux
import Logic.Semantics.Machine.Lists
import Logic.Semantics.Machine.Litmus
import Logic.Semantics.Machine.Overlapping
import Logic.Semantics.Machine.Parts
import Logic.Semantics.Machine.Pointers
import Logic.Semantics.Machine.Portability
import Logic.Semantics.Machine.Programs
import Logic.Semantics.Machine.Races
import Logic.Semantics.Machine.Remapping
import Logic.Semantics.Machine.SystemCalls
import Logic.Semantics.Machine.Threads
import Logic.Semantics.Machine.Vectors
import Logic.Semantics.Memory.Blocks
import Logic.Semantics.Trees.Asking

open Rattle Rattle.Language Rattle.Machine
open Tests.Machine.Programs

def expect (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"failed: {label}")

private def sequenceResult (x : Memory.Result Unit) (y : Memory.Result Nat) := x >> y

#guard
  match sequenceResult (.done ()) (.done 7) with
  | .done 7 => true
  | _ => false
#guard
  match sequenceResult .undefined (.done 7) with
  | .undefined => true
  | _ => false
#guard
  match sequenceResult .impossible (.done 7) with
  | .impossible => true
  | _ => false

def checkRun (mir : MIR) (entry : String) (expected : Outcome)
    (args : List Value := []) (schedule : Schedule := [])
    : IO Unit := do
  let actual ← IO.ofExcept (mir.interpret entry 256 args [] schedule)
  unless actual == (expected, []) do
    throw (IO.userError s!"{entry}: expected {repr expected}, got {repr actual}")

def vectorAdd (mode : Mode) : Language.Function :=
  let byte := Ty.int .u8
  let ty := Ty.simd byte 4
  let bytes := fun (xs : List Nat) => Rvalue.construct ty 0 (xs.map (.constant byte))
  fn [] ty [ty, ty, ty]
    (.assign 0 (bytes [1, 200, 3, 7])
      ⨾ .assign 1 (bytes [6, 100, 5, 8])
      ⨾ .vector 2 (.each_lane (.binary (.add mode) byte (.copy 0) (.copy 1)))
      ⨾ .return (.copy 2)
      ⨾ .skip)

-- The parent spawns thread 1, which publishes 42 on the mapped page.
def publication : MIR :=
  exampleMIR
    [
      fn [] long [.raw_pointer, .non_null, .bool, long]
        (.assign 0 (.intrinsic .map_pages [.constant .usize 4096])
          ⨾ .assign 1 (.function_pointer (.function 1 []))
          ⨾ .assign 2 (.intrinsic .spawn [.copy 1, .copy 0, .constant long 0])
          ⨾ .assign 3 (.intrinsic (.atomic_load .acquire_release long) [.copy 0])
          ⨾ .return (.copy 3)
          ⨾ .skip),
      fn [.raw_pointer] .unit [.unit]
        (.assign 1
            (.intrinsic (.atomic_store .acquire_release long)
              [.copy 0, .constant long 42])
          ⨾ .return (.copy 1)
          ⨾ .skip)
    ]

def checkExamples : IO Unit := do
  let fact := exampleMIR [factorial 0]
  checkRun fact "@main" (.returned (number 120)) [number 5]
  checkRun fact "@main" .faulted [number 21]
  let lanes := [7, 44, 8, 15].map (fun n => Value.int .u8 (.pos n))
  checkRun (exampleMIR [vectorAdd .wrapping]) "@main"
    (.returned (.aggregate (.simd_of (.scalar (.int .u8)) 4) 0 (to_values lanes)))
  checkRun (exampleMIR [vectorAdd .strict]) "@main" .faulted
  checkRun publication "@main" (.returned (number 0))
  checkRun publication "@main" (.returned (number 42)) [] [(0, 0), (1, 0)]
  expect "binary32 arithmetic"
    (binary_value (.add .strict) (.float .binary32 0x3f800000)
        (.float .binary32 0x3f800000)
      == some (.float .binary32 0x40000000))
  expect "strict NaN"
    (binary_value (.div .strict) (.float .binary64 0) (.float .binary64 0)).isNone
  expect "big endian"
    (read_number .big_endian 2 (digits 0x1234 .no_provenance) == some 0x3412)

-- Exercise the same stream with and without cached nodes.
def checkObservations : IO Unit := do
  let grow := fun n : Nat => (⟨n, fun _ => n + 1⟩ : AnTT.F Nat (fun _ => Unit) Nat)
  for depth in [0, 2, 10] do
    let mut tree := AnTT.M.wrap (AnTT.Cached.cache grow depth 0)
    for i in [:8] do
      let view := tree.out
      expect "tree observation" (view.1 == i)
      tree := view.2 ()

def checkReader : IO Unit := do
  -- Resume from a u32 tag at *local 0, using local 1 and two labels.
  let enter ← IO.ofExcept (Codec.parse ⟨#[1, 0, 0, 6, 2, 0, 1, 2]⟩ Codec.getEntry)
  let body : Body := .label 1 ⨾ .return (.constant long 7) ⨾ .skip
  let original := fn [.non_null] long [.int .u32] body
  let tag := Place.deref (.copy 0) (.int .u32)
  expect "resume entry" (enter original == Denotation.resumed ⟨original, tag, 1, 2⟩)
  -- Projections are applied in order, starting at the dereference.
  let place ←
    IO.ofExcept (Codec.parse ⟨#[0, 0, 6, 2, 3, 4, 0, 0, 0, 0, 1, 2, 3]⟩ Codec.getPlace)
  expect "projections" (place == .unaligned (.field_of tag 1 2))
  let bytes ←
    IO.ofExcept
      (Codec.parse ⟨#[1, 2, 0, 0, 0, 65, 66]⟩ (Codec.constants (Codec.getConstant 1)))
  expect "byte constants"
    (bytes == [.scalar_constant (.int .u8) 65, .scalar_constant (.int .u8) 66])

namespace DecoderTests

-- Frame each case with valid lengths and checksums so it reaches the packed reader.
def le (n width : Nat) : ByteArray :=
  ⟨(Array.range width).map fun i => (n >>> (8 * i)).toUInt8⟩

def sectionBytes (b : ByteArray) := b ++ le (Codec.checksum b).toNat 8
def sized (b : ByteArray) := le b.size 4 ++ b
def packed (count : Nat) (b : ByteArray) := le (count + 1) 1 ++ sized b

def item (id : Nat) (name : String) (b : ByteArray) :=
  le id 8 ++ le name.utf8ByteSize 1 ++ name.toUTF8 ++ sized b

def crate (payload : ByteArray) :=
  "rattle test mir\n".toUTF8
  ++ le 10 8
  ++ sectionBytes (le 0 2)
  ++ sectionBytes (le 128 4)
  ++ sectionBytes payload

def declaration (b : ByteArray) (id := 1) :=
  crate (⟨#[0, 1]⟩ ++ item id "A" b ++ ⟨#[0]⟩)

def checkFields : IO Unit := do
  let longZero : ByteArray := ⟨#[255, 0, 0, 0, 0]⟩
  let typeDecl :=
    fun (count : ByteArray) (flag : UInt8) =>
      ⟨#[0]⟩ ++ count ++ le 0 5 ++ le 1 8 ++ ⟨#[0, flag]⟩
  let plain := typeDecl ⟨#[0]⟩ 1
  let control ← IO.ofExcept (MIR.decode (declaration plain))
  let [⟨_, _, .type_definition t⟩] := control.declarations
  | throw (IO.userError "expected one type definition")
  expect "type fields" (t.hides_niche && t.generics.parameter_count == 0)
  for (label, bytes)
      in [
        ("nonzero Boolean", typeDecl ⟨#[0]⟩ 2),
        ("long packed u32", typeDecl longZero 1),
        ("unused item byte", plain ++ ⟨#[88]⟩)
      ] do
    expect label ((← IO.ofExcept (MIR.decode (declaration bytes))) == control)
  let parsed ← IO.ofExcept (Codec.parse (⟨#[0]⟩ ++ longZero) Codec.wide)
  expect "long u32 in wide" (parsed == 0)
  let signed ← IO.ofExcept (Codec.parse (⟨#[2]⟩ ++ le 4 8) Codec.signed64)
  expect "nonzero sign" (signed == .negsuc 4)
  expect "signed distance bound"
    (Codec.parse (⟨#[0]⟩ ++ le (2 ^ 63) 8) Codec.signed64).toOption.isNone
  expect "option tag"
    (Codec.parse ⟨#[2, 7]⟩ (Codec.optionalField Codec.byte)).toOption.isNone
  expect "canonical outer count"
    (MIR.decode (crate (longZero ++ ⟨#[0, 0]⟩))).toOption.isNone
  expect "canonical outer 255"
    ((← IO.ofExcept (Codec.parse ⟨#[255, 255, 0, 0, 0]⟩ Codec.compact)) == 255)
  expect "unused section byte" (MIR.decode (crate ⟨#[0, 0, 0, 88]⟩)).toOption.isNone
  -- A thread local has a packed term list followed by its type.
  let localDecl := fun (terms : ByteArray) => declaration (⟨#[2]⟩ ++ terms ++ ⟨#[0]⟩)
  let empty ← IO.ofExcept (MIR.decode (localDecl ⟨#[0]⟩))
  let padded ← IO.ofExcept (MIR.decode (localDecl (packed 0 ⟨#[88]⟩)))
  expect "unused list byte" (padded == empty)
  expect "term cannot borrow the type byte"
    (MIR.decode (localDecl (packed 1 ⟨#[0]⟩))).toOption.isNone
  expect "item cannot borrow the foreign count"
    (MIR.decode (declaration ⟨#[2, 0]⟩)).toOption.isNone

-- Hand-encoded bytes for two definitions evaluated with RattleStage0.translate_batch.
-- pub fn main() -> u8 { 7 }
-- pub static REPEAT: [u8; 3] = [65; 3];
def mainBytes : ByteArray :=
  let vars := packed 10 ⟨#[6, 0, 6, 0, 5, 5, 2, 6, 2, 0, 4, 5, 5]⟩
  let assigns := packed 2 ⟨#[0, 1, 0, 2, 6, 0, 0, 7, 0, 0, 0, 0, 1]⟩
  ⟨#[0]⟩
  ++ packed 1 ⟨#[0, 6, 0]⟩
  ++ ⟨#[0, 6, 0]⟩
  ++ vars
  ++ ⟨#[0]⟩
  ++ packed 2 (⟨#[10]⟩ ++ assigns ++ ⟨#[13, 0, 0]⟩)

def repeatDecl (raw : ByteArray) : ByteArray :=
  let terms := packed 3 (⟨#[0, 6, 0, 5]⟩ ++ le 3 8 ++ ⟨#[6, 0, 1]⟩)
  ⟨#[3]⟩ ++ le 18061 8 ++ terms ++ ⟨#[9, 2, 5, 9, 2]⟩ ++ le 3 8 ++ raw ++ ⟨#[1]⟩

def referenceCrate (valid : ByteArray) : ByteArray :=
  crate
    (⟨#[1]⟩
      ++ item 18060 "test::main" mainBytes
      ++ ⟨#[1]⟩
      ++ item 18061 "test::REPEAT" valid
      ++ ⟨#[0]⟩)

def checkRepeat : IO Unit := do
  let scalar : ByteArray := ⟨#[0, 6, 0, 0, 65]⟩
  let valid := repeatDecl (packed 1 scalar)
  let mir ← IO.ofExcept (MIR.decode (referenceCrate valid))
  let u8 := Ty.int .u8
  let expected : Language.Function :=
    ⟨
      ⟨0, [.type_term u8]⟩,
      [],
      u8,
      [
        u8,
        u8,
        .non_null,
        .non_null,
        .usize,
        .int .u32,
        .unit,
        .raw_pointer,
        .non_null,
        .non_null
      ],
      .block
        (.assign 1 (.operand (.constant u8 7)) ⨾ .assign 0 (.operand (.copy 1)) ⨾ .skip)
      ⨾ .return (.copy 0)
      ⨾ .skip
    ⟩
  let array : Static :=
    ⟨
      18061,
      [.type_term u8, .const_term 3, .array_term 0 1],
      .generic 2,
      .repeat_constant (.generic 2) 3 (.scalar_constant u8 65),
      true
    ⟩
  expect "reference function" (mir.functions == [⟨18060, "test::main", expected⟩])
  expect "reference static" (mir.declarations == [⟨18061, "test::REPEAT", .static array⟩])
  checkRun mir "test::main" (.returned (.int .u8 (.pos 7)))
  -- Long-form count of one element, with padding before the writable flag.
  let padded := repeatDecl (⟨#[255, 2, 0, 0, 0]⟩ ++ sized (scalar ++ ⟨#[0]⟩))
  let decoded ← IO.ofExcept (MIR.decode (declaration padded))
  expect "padded repeat" (decoded.program.statics == [array])
  let rawByte := packed 0 ⟨#[65]⟩
  let aggregate ←
    IO.ofExcept (Codec.parse (⟨#[1, 9, 2, 0]⟩ ++ rawByte) (Codec.getConstant 2))
  expect "one-byte aggregate"
    (aggregate
      == .aggregate_constant (.generic 2) 0
          (.next_constant (.scalar_constant u8 65) .no_constants))
  for (label, raw)
      in [
        ("repeat of a raw byte", rawByte),
        ("empty repeat", ⟨#[0]⟩),
        ("repeat of two constants", packed 2 (scalar ++ scalar)),
        ("truncated repeat element", packed 1 (scalar.extract 0 4))
      ] do
    expect label (MIR.decode (declaration (repeatDecl raw))).toOption.isNone
  let other ← IO.ofExcept (MIR.decode (declaration valid 2))
  let linked ← IO.ofExcept (mir.link other)
  checkRun linked "test::main" .faulted

end DecoderTests

def roundTrip (path : String) (deps : List String := [])
    (execution : Option (String × Nat) := none)
    : IO Unit := do
  let mut mir ← MIR.load path
  for dep in deps do
    mir ← IO.ofExcept (mir.link (← MIR.load dep))
  let expected ←
    execution.mapM fun (entry, fuel) => IO.ofExcept (mir.interpret entry fuel)
  IO.FS.withTempDir
    fun dir => do
      let file := dir / "Dump.lean"
      let mut check :=
        "\n#eval show IO Unit from do\n"
        ++ s!"  let mut original ← Rattle.MIR.load {reprStr path}\n"
        ++ s!"  for dep in ({reprStr deps} : List String) do\n"
        ++ "    original ← IO.ofExcept (original.link (← Rattle.MIR.load dep))\n"
        ++ "  unless RattleDump.mir == original do throw (IO.userError \"dump mismatch\")\n"
      if let some (entry, fuel) := execution then
        let some ending := expected | throw (IO.userError "missing expected result")
        check :=
          check
          ++ s!"  let ending ← IO.ofExcept (RattleDump.mir.interpret {reprStr entry} {fuel})\n"
          ++ s!"  unless ending == {reprStr ending} do throw (IO.userError \"execution mismatch\")\n"
      IO.FS.writeFile file (mir.dumpLean ++ check)
      let result ← IO.Process.output { cmd := "lean", args := #[file.toString] }
      unless result.exitCode == 0 do
        throw (IO.userError s!"checking {path}: {result.stdout}{result.stderr}")
  if let some ending := expected then IO.println (reprStr ending)

def main (args : List String) : IO Unit := do
  unless args.isEmpty do
    let entry :: fuel :: path :: deps := args
    | throw (IO.userError "usage: lake exe rattleTests ENTRY FUEL FILE [DEPENDENCY ...]")
    let some fuel := fuel.toNat? | throw (IO.userError "expected nonnegative fuel")
    roundTrip path deps (some (entry, fuel))
    return
  let demo ← MIR.load "tests/fixtures/demo.rtm"
  let whole ← MIR.load "tests/fixtures/whole.mir"
  let decls ← MIR.load "tests/fixtures/declarations.rtm"
  let seven := Outcome.returned (.int .u8 (.pos 7))
  checkRun demo "demo::main" seven
  let identity ←
    IO.ofExcept
      (demo.interpret "demo::identity" 64 [.int .u8 (.pos 7)] [.scalar (.int .u8)])
  expect "generic entry" (identity == (seven, []))
  expect "missing type argument" (demo.interpret "demo::identity").toOption.isNone
  checkRun demo "8" (.aborted .type_overflow)
  checkRun demo "demo::vector" .faulted
  expect "finite fuel" (demo.interpret "demo::recur" 50).toOption.isNone
  checkRun whole "@main" seven
  checkRun decls "demo::read" seven
  checkRun decls "demo::dispatch" seven
  checkRun decls "demo::wide" (.returned (.int .u128 (.pos (2 ^ 127))))
  let missing ← MIR.load "tests/fixtures/missing.rtm"
  let lib ← MIR.load "tests/fixtures/lib.rtm"
  checkRun missing "demo::main" .faulted
  checkRun (← IO.ofExcept (missing.link lib)) "demo::main" seven
  expect "duplicate id" (demo.link lib).toOption.isNone
  let bytes ← IO.FS.readBinFile "tests/fixtures/demo.rtm"
  expect "depth" (MIR.decode bytes 1).toOption.isNone
  expect "checksum"
    (MIR.decode (bytes.set! (bytes.size - 1) (bytes.data.back! ^^^ 1))).toOption.isNone
  expect "truncation" (MIR.decode (bytes.extract 0 (bytes.size - 2))).toOption.isNone
  expect "invalid statement"
    (MIR.decode (← IO.FS.readBinFile "tests/fixtures/malformed.rtm")).toOption.isNone
  checkExamples
  checkObservations
  expect "bounded array and vector layouts" Tests.Checks.Evaluation.layouts
  expect "M cache boundary" Tests.Checks.Evaluation.cacheBoundary
  checkReader
  DecoderTests.checkFields
  DecoderTests.checkRepeat
  for name in ["demo.rtm", "whole.mir", "declarations.rtm"] do
    roundTrip ("tests/fixtures/" ++ name)
  roundTrip "tests/fixtures/missing.rtm" ["tests/fixtures/lib.rtm"]
    (some ("demo::main", 64))
  IO.println "MIR loading, interpretation, and Lean round trips passed."
