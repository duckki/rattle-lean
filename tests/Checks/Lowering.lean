-- The erasure cases are adapted from rattle/compiler/body/tests/specs/Erased.antt.
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Rattle.Compiler.Body.Lowering

namespace Tests.Lowering

open Rattle.Typed
open scoped Rattle.Language

private def lang : LangItems :=
  ⟨104,107,105,106,108,109,110,[],[],fun _ _ => none,fun _ => none,111⟩

-- A table can have entries past the MIR prefix, including a forward pointee.
private def table : Table :=
  ⟨
    [],[],[],[
      .reference .inferred .shared 3,
      .named 7 ⟨[],[0]⟩,
      .scalar .bool,
      .named 7 ⟨[],[2]⟩
    ],
    2
  ⟩

#guard (erase_table lang table).terms == [.type_term .non_null, .named_term 7 [0]]
#guard erase lang table 2 == .bool
#guard term_index lang table 3 == 3
#guard term_index lang table 9 == 4

-- Marker arguments disappear. Families with arguments need a part and an application.
private def families : Table :=
  ⟨
    [],[
      .type_parameter "L",
      .type_parameter "T",
      .witness_parameter ⟨0,0,[],[0],[]⟩,
      .marker_parameter ⟨0,1,[],[1],[]⟩
    ],[],
    [
      .scalar (.int .u8),
      .apply 2 1 ⟨[],[4,11]⟩,
      .part 5 1,
      .apply 2 1 ⟨[],[1,3]⟩,
      .part 7 1,
      .apply 2 3 ⟨[.static],[]⟩,
      .part 9 1,
      .built_in_marker 1 4 []
    ],
    7
  ⟩

#guard
  erase_table lang families
  == ⟨
    3,
    [
      .type_term (.int .u8),
      .part_term 2 1,
      .apply_term 4 [3],
      .part_term 5 3,
      .apply_term 4 [1],
      .part_term 7 3,
      .part_term 2 3,
      .part_term 9 2
    ]
  ⟩
#guard [5,8,9].map (term_index lang families) == [5,8,9]

private def site : Site := ⟨0,0,""⟩
private def steps (xs : List Statement) : Body := xs.foldr (.seq site) .skip
private def whole : Place := .variable 0
private def field : Place := .payload whole 1 0 1

private def f : Rattle.Typed.Function where
  table := ⟨[],[],[],[.named 7 ⟨[],[]⟩,.scalar .bool,.reference .inferred .owning 1],3⟩
  parameter_count := 0
  result := 1
  variables := [⟨site,0,true,false,.on_stack⟩, ⟨site,2,true,false,.in_local⟩]
  flagged := [whole,field]
  must_move := []
  body :=
    steps
      [.scope [0,1]
        (steps
          [
            .write whole (.constant 0 0),
            .unpack whole 1,
            .assign 1 (.borrow .owning field),
            .call 1 (.function 42 ⟨[],[]⟩) [.move 1],
            .drop field 0
          ])]

private def flag (x bits : Nat) : Rattle.Language.Statement :=
  .assign x (.operand (.constant .bool bits))

private def slot : Rattle.Language.Place := .deref (.copy 0) (.generic 0)

-- Inspect the exact flag order. Unpacking fills a payload, and an owning
-- borrow clears it *before* taking its address. The later drop is conditional.
#guard
  (lower_function lang f).map (·.body)
  == some
      (.with_storage 0 (.generic 0)
          (flag 2 0
            ⨾ flag 3 0
            ⨾ .store slot (.constant (.generic 0) 0)
            ⨾ flag 2 1
            ⨾ flag 2 0
            ⨾ flag 3 1
            ⨾ flag 3 0
            ⨾ .assign 1 (.address_of (.field_of slot 1 0))
            ⨾ .call 1 (.function 42 []) [.copy 1]
            ⨾ .cond (.copy 3)
                (.assign 4 (.address_of (.field_of slot 1 0))
                  ⨾ .call 8 (.method (.known 0) lang.drop 0 []) [.copy 4]
                  ⨾ .skip)
                .skip
            ⨾ flag 3 0
            ⨾ .skip)
        ⨾ .skip)

#guard !same_place (.element whole 1 1) (.element whole 1 1)
#guard !is_within (same_place whole) field
#guard (lower_function lang {f with body := steps [.await 0 0 0 0 1 [] .skip]}).isNone
#guard
  (lower_function lang {f with body := steps [.assign 1 (.address (.variable 1))]}).isNone

-- A literal pointer has no provenance. A runtime address can recover exposed provenance.
#guard
  lower_cast .usize .raw_pointer (.constant .usize 123)
  == .operand (.constant .raw_pointer 123)
#guard
  lower_cast .usize .raw_pointer (.copy 0)
  == .intrinsic .with_exposed_provenance [.copy 0]
#guard lower_cast .raw_pointer .usize (.copy 0) == .intrinsic .expose_provenance [.copy 0]

-- A consuming dynamic call loads both words and frees the box after the call.
private def dyn : Lowering :=
  let t := {f.table with terms := [.named lang.box_dyn ⟨[],[]⟩], in_mir := 1}
  let receiver : Declaration := ⟨site,0,false,false,.in_local⟩
  {
    lang,
    f := {f with table := t, variables := [receiver,receiver], flagged := []},
    convention := plain
  }

#guard
  dyn.lower_statement (.call 1 (.dyn_method (some 3) 7 2 ⟨[],[]⟩) [.move 0])
  == some
      (.assign 2 (.extract (.copy 0) 0 0)
        ⨾ .assign 3 (.extract (.copy 0) 0 1)
        ⨾ .call 1 (.method (.table_part (.copy 3) 3) 7 2 []) [.copy 2]
        ⨾ .call 6 (.function lang.free_dyn []) [.copy 2,.copy 3]
        ⨾ .skip)

#guard (expand 0 0 1 (.atomic (.fetch (.add .wrapping) .seq_cst)) [(.bool,0)] []).isNone
#guard (expand 0 0 1 .truncating_cast [(.bool,0)] [.copy 0]).isNone
#guard
  vector_op .bool .bool [.copy 0,.copy 1,.constant .usize 2,.constant (.int .u64) 0x0102]
    .shuffle
  == some (.shuffle (.copy 0) (.copy 1) [2,1])
#guard (bytes_in [.constant (.int .u64) 0] 9).isNone

end Tests.Lowering
