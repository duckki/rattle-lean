<!-- Local: Usage guide for the Rattle port and its local tools. -->
# Rattle semantics in Lean

This is a [Lean](https://lean-lang.org/) port of [Rattle](https://github.com/anthropics/rattle)'s
[semantics](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/semantics),
originally defined in [AnTT](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt).

`import Rattle` brings Rattle's MIR syntax, semantics, file reader, and
interpreter into Lean. The reader decodes MIR files into
`Rattle.Language.Function` values and declarations. The interpreter runs
the decoded MIR, and the included CLI can write the corresponding
definitions to a Lean source file.

`import Rattle.Compiler.Body.Lowering` adds the typed-body compiler
specification. `Rattle.Typed.lower_function` lowers a typed function to
ordinary MIR. See the [audit guide](rust.md#manual-audit) for the upstream
source mapping and the Rust adapter that uses it.

## Build and run

The project uses the version of Lean in `lean-toolchain` and has no external
Lake dependencies. Run from the repository root.

```sh
lake build
lake test
lake exe rattle list tests/fixtures/demo.rtm
lake exe rattle interpret demo::main 64 tests/fixtures/demo.rtm
lake exe rattle interpret @main 64 tests/fixtures/whole.mir
lake exe rattle dump Demo.lean tests/fixtures/demo.rtm
lake env lean Demo.lean
```

Both examples return the `u8` value 7. The number after the entry is the
runner's fuel. Use a qualified function name or decimal item ID for any file,
or `@main` for the designated entry of a whole program. The CLI passes no value
or generic arguments.

For a crate with dependencies, supply the other crate files after it.
`list`, `interpret` and `dump` all accept this form.

```sh
lake exe rattle interpret demo::main 64 tests/fixtures/missing.rtm tests/fixtures/lib.rtm
```

## Use from Lean

```lean
import Rattle

#eval show IO Unit from do
  let mir ← Rattle.MIR.load "tests/fixtures/demo.rtm"
  let (outcome, trace) ← IO.ofExcept (mir.interpret "demo::main" 64)
  IO.println (repr (outcome, trace))
  let result := mir.interpret "demo::identity" 64 [.int .u8 (.pos 7)] [.scalar (.int .u8)]
  IO.println (repr result)
```

* `MIR.decode` accepts a `ByteArray` and returns `Except String MIR`.
  `MIR.load` reads a file. Both default to a nesting limit of 512 for
  statements and constants. This is separate from the MIR type depth limit.
* `mir.link dependency` combines crates with matching compiler IDs and limits.
  Decoding and linking reject duplicate outer item IDs across functions and
  declarations. Duplicate static IDs embedded in distinct declarations cause
  a fault during machine initialization. `mir.program` builds a `Denotation.Program`.
* `mir.interpret entry fuel args generics schedule` returns an outcome and
  event trace. Fuel defaults to 2000 and each list defaults to empty. A
  machine fault or abort is an outcome. An unknown entry, exhausted fuel or
  impossible choice results in an error.
* `mir.dumpLean` writes the definitions as Lean source in a string.
  The generated module imports `Rattle` and contains `RattleDump.function_1`
  for item 1 in the demo, analogous definitions for other functions and
  declarations by numeric ID, and `RattleDump.mir` and `RattleDump.program`.
  Evaluating these definitions requires no MIR file.

## Source correspondence

The reference is [Rattle at 3237c14](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/semantics).
Each of the 54 non-proof modules under `rattle/logic/semantics/*/src` has a
[Lean counterpart](../Rattle/Logic/Semantics). The Lean directories use capitalized
names and omit upstream `src` and `specs` path components. Each port records
the original AnTT path in its header.

| Upstream file under `rattle/` | Lean import |
|---|---|
| `logic/semantics/language/src/Syntax.antt` | `Rattle.Logic.Semantics.Language.Syntax` |
| `logic/semantics/language/src/Layout/Rules.antt` | `Rattle.Logic.Semantics.Language.Layout.Rules` |
| `logic/semantics/machine/src/Machine.antt` | `Rattle.Logic.Semantics.Machine.Machine` |

Each library's `Lib.lean` re-exports its modules. The definitions keep their
short namespaces, such as `Rattle.Language` and `Rattle.Machine`.

The port follows the [x86 translation notes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/x86-model/x86/antt/README.md)
in reverse and the [x86 model's](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/x86-model)
separation of the runner from the definitions. It preserves constructor order
and uses Lean namespaces, tuple projections, list indexing and derived equality.
Some operators use Lean notation or instances. The signature sum `⊕` is
spelled `⊕ₛ`, and `Rattle.Memory.Result` supports `>>=` and sequencing with
`>>` when the first result carries `Unit`.
Logical claims use `Prop`. Steps stay in `Type` so
`Run` can inspect the moving thread and the writes it passed over.

[Native.lean](../Rattle/AnTT/Native.lean) supplies the native AnTT
primitives used here. [M.lean](../Rattle/AnTT/M.lean)
implements AnTT's `std.M` with coherent finite observations and a lazy prefix
for execution. A quotient identifies bisimilar trees, so changing the cache
depth leaves tree equality unchanged. The small proofs support this
representation. Equivalence with AnTT remains open.

The [safety judgment](rattle-safe.md) lives alongside the semantics.
It uses the existing execution trees to state what a proof must establish at
a MIR position. The interpreter has no dependency on safety evidence.

## File and execution scope

The Lean-specific [tools](../Rattle/Tools) depend on the semantics. The
semantics can be imported independently of the tools.

The [reader](../Rattle/Tools/MIR/File.lean) recognizes crate MIR from
`rattle mir` with empty link versions, and whole-program MIR from
`verdict --mir`. The outer format requires canonical compact numbers, valid
checksums and exact section lengths. The reader checks the framing of
optimizer hints and skips their contents.

The [MIR decoders](../Rattle/Tools/MIR/Decode) construct the semantic types
directly, including the resumption entry for coroutines. Inside packed MIR,
small `u32` values can use either width, any nonzero Boolean byte means true,
and option tags must be 0 or 1. The reader skips unused bytes within a
length-prefixed item or list. A repeat requires exactly one encoded constant.
Only aggregate fields can use the byte-string encoding for constants.

The [linker](../Rattle/Tools/MIR/Link.lean) resolves entries and builds the program.
The [dumper](../Rattle/Tools/MIR/Dump.lean) emits Lean definitions.

The [runner](../Rattle/Tools/Run.lean) follows the
executable choices of the machine's AnTT tests. It explores one execution.
A schedule is a list of `(thread ID, hint)` turns. After the last turn, thread
0 runs with hint 0. The [file adapter](../Rattle/Tools/Interpret.lean)
uses the x86-64 target and places statics consecutively at aligned addresses
because file IDs are 64-bit hashes. The default program has no foreign code
or system call handlers. Such calls fault. No host calls are made on behalf
of the program.

## Verifying the port

`lake test` checks the [observation laws of `AnTT.M`](../tests/Checks/M.lean),
[evaluation limits](../tests/Checks/Evaluation.lean),
[safety proofs](../tests/Checks/Safe.lean),
[typing rules for local moves, branches and returns](../tests/Checks/ByRules.lean),
[type-specific holders](../tests/Checks/Planting.lean),
[whole-program adequacy](../tests/Checks/Adequacy.lean),
[a memory fault with concrete ownership resources](../tests/Checks/Resources.lean),
[Rust lowering](../tests/Checks/RustExecution.lean) and a
[polymorphic Rust example](../tests/Checks/Rust.lean),
[semantic examples](../tests/Logic/Semantics) and
[MIR regression tests](../tests/Tests.lean) without a Rattle checkout.
It checks decoding, linking, interpretation and equality after compiling
dumped Lean source. The [binary fixtures](../tests/fixtures) are synthetic.

The [Logic audit](logic-audit.md) distinguishes the execution definitions
from the partial port of typing and the proof libraries. With the pinned
Rattle checkout, `make audit` inventories all of Logic, compares normalized
execution equations and checks selected safety and typing interfaces.
`make coverage` maps all 450 named upstream semantics test statements and
lists sampled and proof-only cases separately. With AnTT and a stage 0
named core module, `make verify` also checks the upstream semantics tests
and compares live results across all seven semantics libraries, loan trees,
typing rule conditions, the packed MIR reader and the reference frontend.
The semantic comparisons include [950 reproducible inputs](rattle-verification.md#replaying-generated-inputs)
for integer boundaries, floating-point rounding, memory and pointer
provenance, generic types and layouts, and concurrent execution.
The reader comparison checks 646 acceptance decisions and all 381
accepted values, covering 225 tags and 10 records.

On x86-64 Linux, `make compiler-check` uses the self-hosted Rattle compiler
to produce crate and whole-program MIR and check both Lean round trips.
This separate check still needs its first run with a real compiler.
See the [verification guide](rattle-verification.md) for setup, evidence and
limitations.

The port includes code from Rattle under [Apache 2.0](../LICENSE-Rattle).
See [NOTICE-Rattle](../NOTICE-Rattle).

## Formatting

Run `lake build` first so the formatter can load project imports. On first
use, [the launcher](../tools/FmtLauncher.lean) fetches leanfmt through
Reservoir and builds it with the project's Lean toolchain in `.lake/leanfmt`.

| Command | Files |
|---|---|
| `make fmt` | Format changed and new Lean files in place |
| `make fmt-check` | Check the same files without editing them |
| `lake exe fmt --check --all` | Check all tracked and non-ignored untracked Lean files |
| `lake exe fmt --check Rattle/Logic/Semantics/Language/MemoryOp.lean` | Check an explicit path |

By default, `lake exe fmt` selects `.lean` files changed in `origin/main...HEAD`,
staged or unstaged changes, and untracked files that Git does not ignore.
It formats each file once using its current working-tree contents and leaves
the Git index untouched. Add `--check` to report formatting issues without
editing files. Explicit paths override the default selection.
