-- Ported from rattle/logic/semantics/denotation/tests/src/Tables.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Rattle

namespace Tests.Denotation.Tables
open Rattle.Language Rattle.Denotation

-- Which statements build tables.
-- case a_known_method_is_built_at_the_start
#guard is_some (late_method (.call 1 (.method (.known 0) 0 0 [.known 1]) [])) == false
-- case calling_a_dyn_builds_nothing
#guard
  is_some (late_method (.call 1 (.method (.from_table (.copy 0)) 0 0 []) [])) == false
-- case unless_the_method_is_generic
#guard
  is_some (late_method (.call 1 (.method (.from_table (.copy 0)) 0 0 [.known 1]) []))
  == true

end Tests.Denotation.Tables
