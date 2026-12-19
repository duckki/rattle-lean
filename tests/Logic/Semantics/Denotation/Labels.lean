-- Ported from rattle/logic/semantics/denotation/tests/src/Labels.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Rattle

namespace Tests.Denotation.Labels
open Rattle.Language Rattle.Denotation
def here : Body := .label 1 ⨾ .exit 0 ⨾ .skip
def rest : Body := .exit 0 ⨾ .skip

-- case a_label_is_found_in_any_branch
#guard
  ([
      Statement.cond (.copy 0) here .skip,
      .cond (.copy 0) .skip here,
      .switch (.copy 0) (.arm [7] here (.otherwise .skip)),
      .switch (.copy 0) (.arm [7] .skip (.otherwise here))
    ].map
    fun s => from_label 1 (s ⨾ .skip))
  == [some rest, some rest, some rest, some rest]
-- case its_block_stays_around_it
#guard from_label 1 (.block here ⨾ .skip) == some (.block rest ⨾ .skip)
-- case a_missing_one_panics
#guard or_abort none == (.abort .user_abort ⨾ .skip)
end Tests.Denotation.Labels
