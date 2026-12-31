<!-- Local: Design and verification of the Rust adaptation in this workspace. -->
# Rust through Rattle MIR

See the [Rust module layout](rust-layout.md) for directory roles and import boundaries.

The meaning of a translated Rust body is the
[Rattle denotation](../Rattle/Logic/Semantics/Denotation/Denotation.lean)
of its MIR. **Safety is a separate claim about that same MIR.**
[`Rust.translate`](../Rust/Translation/Link.lean) builds
[Rattle typed bodies](#using-rattles-typed-body-lowering), runs the Lean
port of Rattle's lowering specification and links the resulting functions
into a `Rattle.MIR`. Execution and the linked borrow proofs use this translation.

Translation determines which Rattle program runs. For example, the
[terminator emitter](../Rust/Translation/Emit/Terminators.lean) translates an
assertion into a branch. On failure, `onPanic` selects a cleanup block,
propagates the panic or aborts according to the unwind action. Rattle
then gives those instructions their meaning. Neither translation nor
execution consults `Rust.BorrowSafe`.

The [structural embedding theorem](rust-embedding.md) answers how much
runtime MIR Rattle typed bodies can express with open calls. Lean proves
graph recovery and successful Rattle lowering for an explicit construction.
The [semantic discrepancies](rust-embedding.md#semantic-discrepancies-and-remaining-obligations)
explain which claims still require a model of the linked operations.

The [safety compatibility theorem](rust-compatibility.md#type-soundness)
derives `Rattle.Checker.Safe` at entry to a lowered function from
`WellTyped`, `ValidInputs`, `SoundCalls` and `Rust.BorrowSafe` for that
function. The dispatch proof recovers the annotated graph from
`BorrowSafe`. For ordinary single-threaded Rust, partial correctness
with an empty obligation ledger requires no termination proof for loops.

Use `Rattle.Denotation.run_function` to reason about a body in a context.
For whole programs use `mir.program`, `Rattle.MIR.invocation` and
`Rattle.Machine.MayEnd`. The executable observer is `mir.interpret`.

## Rust MIR input

The [structural embedding](rust-embedding.md) accepts an array of lean-miri
bodies. Linking and borrow projection also need compiler information.
The [structured importer](#structured-mir-import) offers two paths.
Open capture gives Lean the bodies before choosing layouts or linking
calls. Linked capture builds a `Rust.MIR.Crate` for execution and borrow
projection. Python orchestrates the comparisons. The Rust exporter and
Lean importer work independently of the test harness.

```lean
import Rust

def embed (input : Rust.MIR.Crate) (env : Nat → Rust.Structural.Interface) :=
  Rust.Structural.embedCrate (input.map Rust.MIR.Function.body) env

def lower (input : Rust.MIR.Crate) : Except String Rattle.MIR :=
  Rust.translate input
```

Each [input function](../Rust/Translation/MIR.lean) pairs a `Miri.MIR.Body` with its
name, generic parameter count, type table and immutable promotions.
Types are in dependency order except for thin `Box`, reference and raw
pointer edges. The exporter reserves a slot for a recursive pointer and
the typed-body emitter fills in its pointee after constructing the table.
The [recursive list example](../tests/rust/open.rs) uses a shared reference
through `Option`. A promoted pointer contains a function-local allocation
ID. The linker gives each allocation a distinct read-only static.
For scalar arrays the [Lean wire](../tests/Checks/RustTranslation.lean)
accepts a byte offset to an aligned, in-bounds element. An indirect
constant loads that element. A shared reference or const raw pointer
retains the allocation's provenance. A bare address constant is a
64-bit raw pointer without provenance. The [exporter](../tools/mir-export/src/constants.rs)
supports a smaller set of constant pointers, including references to
promotions and local statics at offset zero.

Local zero holds the result. Types refer to table entries by index.
Function items identify resolved callees, including method witnesses.
The [Lean-only tests](../tests/Checks/RustTranslation.lean) construct
the body of a polymorphic identity function directly.

The body, places, operands, statements and terminators come from two
[pinned lean-miri syntax modules](../vendor/lean-miri/README.md). We use
only the data types and operator definitions. Rattle remains the sole
execution model. The converter receives Rust basic blocks and edges
directly, before any restructuring into a higher-level control flow graph.

The [exporter](../tools/mir-export/src/main.rs) reads runtime MIR after
rustc analysis. In linked documents a fixed array repeat carries its
length and a symbolic repeat refers to its const parameter in the type
table. Open documents use the compiler constant table for both forms.

The exporter reads `body.spread_arg` for the `rust-call` ABI. In rustc's
`rustc_const_eval/src/interpret/call.rs` the caller splits the tuple and
a callee with a spread local reconstructs it. Translated calls preserve
that tuple directly. A generic spread parameter requires a tuple at
instantiation. Closure bodies with individual argument locals still
receive the unpacked fields. This convention covers calls between
translated MIR bodies and makes no claim about a native ABI.

### Structured MIR import

Install the [pinned Rust release](../tests/rust/rust-toolchain) from the
repository root. Rust 1.100.1 supplies both native execution and the MIR
that Lean imports. The [build script](../tools/mir-export/build.rs) checks
the compiler commit and links against its sysroot. The Makefile sets
`RUSTC_BOOTSTRAP=mir_export` only when building the exporter because it
uses the unstable `rustc_private` interface. This leaves the default
toolchain and feature gates for the Rust fixtures unchanged.

```sh
rustup toolchain install "$(cat tests/rust/rust-toolchain)" --profile minimal --component rustc-dev --component llvm-tools
make rust-exporter
lake build Rust Rust.Tools.Import Rust.Translation.Projection.Extract
build/mir-export/debug/mir-export tests/rust/open.rs --open > build/open.json
build/mir-export/debug/mir-export tests/rust/core.rs identity twice > build/core.json
build/mir-export/debug/mir-export tests/rust/patterns.rs splat > build/patterns.json
```

With `--open`, rustc determines the crate name from the source declaration or
the input filename, just as in a regular compilation.

Save the following as `build/Example.lean` and run `lake env lean build/Example.lean`.
The [elaborators](../Rust/Tools/Import.lean) resolve paths relative to the
Lean source file. `rust_open%` runs `parseOpen` and reflects a validated
open document. For linked input, `rust_mir%` runs `decodeLinked` and
reflects the `LinkedDocument`, including source locations and binders.
`rust_crate%` also runs `LinkedDocument.toCrate` to check and resolve
references before reflecting the crate as Lean constructors.

```lean
import Rust
import Rust.Tools.Import
import Rust.Translation.Projection.Extract

def capture := rust_open% "open.json"
def bodies : Array Miri.MIR.Body := capture.mir
def borrowSites := capture.extractBorrow

def pair : Rust.MIR.Crate := rust_crate% "core.json" 1001
def arrays := rust_mir% "patterns.json"

#guard pair.map (·.name) == #["identity", "twice"]
#guard arrays.toCrate.isOk
#guard (Rust.translate pair).isOk
```

**Incremental Lake builds.** All three elaborators read JSON when Lean
elaborates the source file. Running `lake env lean build/Example.lean`
reads the current files each time. By itself, `lake build` can reuse a
compiled module after only the JSON changes.

For a library, declare each capture as an `input_file` in
`lakefile.toml` and add its target name to the library's `needs`.
For example, if `Capture.lean` in the package root uses
`rust_crate% "build/core.json" 1001`, use these settings.

```toml
[[input_file]]
name = "coreMir"
path = "build/core.json"

[[lean_lib]]
name = "Capture"
needs = ["coreMir"]
```

Lake resolves `path` from the package root. Regenerate the JSON before
running `lake build Capture`. Lake will recheck the module when the
capture changes. The input declaration does not run the exporter.

The [driver](../tools/mir-export/src/main.rs) uses `tcx.instance_mir` for
each selected item before generic substitution. With no roots it visits
local function, associated function, closure, synthetic coroutine body
and constructor MIR keys. Explicit roots are crate-relative paths in
the requested order. Both forms of `rust-mir-1` identify the compiler
commit and host target. The top-level fields distinguish the forms.

**Open capture** (`--open`, field `bodies`) keeps the runtime bodies of
the selected items and their coroutine drop bodies. A crate containing
only constants can have no such bodies. Unselected items, dependencies,
intrinsics and assembly can stay open. There is no need to select their
implementations or import models. The exporter rejects a request to mix
`--open` with link options.

The [compiler tables](../tools/mir-export/src/open.rs) give types and
constants body-local indices. Definition IDs pair the compiler crate
number and definition index in this session. Storage slots can identify
the same allocation across bodies. Type and argument displays are for
inspection only. They carry no executable representation. Since the
vendored `MirConst` has only `Val`, a symbolic or unevaluated constant
uses an indirect operand into a distinguished storage slot. The slot
records the type-system constant or the definition, arguments and
optional promotion index. The interface supplies the value and the
contents of allocations. No memory is fabricated for execution.

The [open decoder](../Rust/Translation/Import/Open.lean) checks indices,
body identities, drop ownership, source information, control edges and
`Rust.Structural.runtime`. The [import theorem](../Rust/Proofs/Embedding/Import.lean)
then applies to the entire array under any structural interface. See
[the scope of the theorem](rust-embedding.md) for what this proves.

For [borrow safety](rust-coverage.md#from-open-mir-to-borrowsafe),
`OpenDocument.extractBorrow` records place uses and transfer sites for
every statement and terminator. It keeps the compiler's copy and move
tags, index locals, and source sites. A call retains its operands,
destination, and return and unwind targets. These facts are available even
when type slots are opaque or generic. [Extraction](../Rust/Translation/Projection/Extract.lean)

`--open` also records an optional `shape` on each type. The resolved
[borrow projection](../Rust/Translation/Projection/Import.lean) reads
field and pointee indices, mutability and array lengths directly.
It checks indices and field counts and uses the compiler definition ID
for a function item. Supported shapes include scalars, references, raw
pointers, tuples, slices, arrays, function pointers, closure captures,
`Box`, `Option`, `Result` and instantiated structs and enums from the
current crate and its dependencies. Recursive fields can point back
into the same table. On a recursive path, the exporter leaves a repeated
declaration opaque if its generic arguments grow in size.

The caller can supply [generic arguments](rust-coverage.md#generic-arguments-and-library-fields)
for type parameters, `usize` array lengths and associated types. The
`associated` field identifies the associated declaration. A `hidden`
field identifies an allocator or marker payload that needs a separate
check for references. These inputs affect only the static projection.
Resolving borrow routes may also require call effects, origin evidence,
or borrow facts erased from runtime MIR.

`BorrowArgs.abstractTypes` keeps unresolved type parameters and associated
types as opaque loan families. A compiler `copyable` fact gives a
shared group for a `Copy` parameter. Otherwise the projection can move
a family as a whole and requires more information to inspect it. It also
retains unknown lengths for whole arrays whose elements carry no loan
components. Other array projections need a `usize` argument. [Borrow arguments](../Rust/Translation/Projection/Import.lean)

The [constant projection](../Rust/Translation/Projection/Routes.lean)
uses compiler evidence from `OpenItem.borrowInfo`. The open capture
retains the original operand and distinguishes the following cases.

* Immutable byte arrays and slices carry an extent. `staticRefs` pairs
  a storage slot with its shared reference type. `staticValues` covers
  evaluated products with unconditional shared components.
* `staticVariants` records the active tag at a path through a promoted
  or static value. The importer checks paths and tag ranges. A route
  assigns program lifetime to present shared origins and marks other
  variants inactive. Missing required tags block the route.
* `emptyMutRefs` identifies promoted mutable references to zero-length
  arrays. Only these promotions use a fresh exclusive origin.
* An unevaluated associated constant used only through whole shared
  borrows before destruction contributes a shared dependency on the
  closed constant. The projection assumes the constant is valid and
  independent of the caller's local loans. Moving the opaque owner or
  inspecting a field needs more evidence.

For a function-pointer call, `BorrowInfo.indirect` supplies a contract that
applies to every target that can reach that call site. The projection checks
the erased signature and evaluates the pointer before the arguments. The
unwind edge records only the applicable effects and does not write the
return destination. [Call projection](../Rust/Translation/Projection/Paths.lean)

Rustc's diagnostic and language items identify library calls whose effects
the projection already understands, including `mem::replace`, `mem::swap`
and `Pin::new_unchecked`. A `mem::drop` call can use the empty reference flow
contract when rustc establishes that the argument needs no destructor.
`OpenDocument.borrowInfo` also consults directly named local bodies present
in the capture. It follows whole arguments, a projected borrow, and the
field origins of straight-line constructors, including inactive variants.
It can also recognize a loan-free result across branches with no calls,
drops or writes through pointers. An explicit call contract takes precedence. [Call effects](../Rust/Translation/Projection/Import.lean)

The open exporter asks rustc to normalize projections and trait objects
before assigning type slots. A resolved associated type and its normalized
form share one slot. Unresolved projections keep their arguments distinct.
The projection
also recognizes `Box::new` and standard `Deref` and `DerefMut` calls on
`Box`, `Vec`, and `String`. The dereference summary borrows the whole
receiver and requires a single result reference with no nested loan
components. [Borrow routes](../Rust/Translation/Projection/Routes.lean)

When rustc marks a reservation as two-phase and the first use of its
temporary is a single whole argument, projection records the activation
at that call. It can follow a chain of unique normal continuations through
argument evaluation. Joins, branching evaluation and borrow distinctions
erased by optimization still require source evidence. [Activations](../Rust/Translation/Projection/Routes.lean)

At a [storage join](../Rust/Translation/Projection/Paths.lean), the projection
can use the slots live on every incoming edge. An ambiguous lifetime marker
or an access to a slot missing on one edge still blocks the projection.

`routePlanAt` separates local routes from a pending effect. Each
request gives the source block, direct function type slot if present,
input components and result paths. Instantiate `BorrowInfo.call` with
the block and compiler definition ID, or `BorrowInfo.indirect` with the
block for a function pointer. If the inferred constructor summary names
paths unavailable in the caller, the plan asks for an explicit contract.
Single-output inline assembly with one normal successor and no unwind
uses `BorrowInfo.assembly` keyed by block, even with scalar operands.
Recompute the rows with each contract because unwind effects can change
the graph. `routesAt` still fails on a pending effect. Invalid supplied
summaries and local route failures also fail the plan. A plan alone
establishes no borrow-safety judgment.
[Executable checks](../tests/rust/Open.lean.in) ·
[Corpus results and rustc comparison](rust-coverage.md#automated-projection-coverage)

An external function accepting two mutable reference cells can leave both
cells unchanged or swap their contents. The same caller produces identical
open captures against both implementations. Resolving its transfer requires
the effect of the linked callee. [Compiler comparison](../tools/check_rust_import.py)

An async closure has its own capture fields. The exporter reads those
fields separately from the coroutine frame of the future it constructs.
For local coroutines the projection uses rustc's frame layout to
distinguish captures, the state word and saved locals.
A saved local has one loan path across suspension variants. Constructing
a frame transfers its captures and leaves saved slots inactive. Pinning
and cancellation still require their own justification.

For [opaque or indirect payloads](rust-coverage.md#hidden-references-and-opaque-types),
the projection can track a whole family of loans without exposing its
fields. Compiler-marked opaque types use `borrowFamily`. The default
borrow view requires concrete arguments for unresolved parameters.

The exporter asks rustc to normalize array lengths in instantiated
fields. For [array repeats](rust-coverage.md#array-repeats), the optional
`repeatLengths` table records a value or const binder at the original
compiler constant index. Lean checks that the resolved length agrees
with the destination. The original MIR body and its indices remain
unchanged. The linked importer rejects projection-only type metadata.

[`OpenDocument.borrowView`](../Rust/Translation/Projection/Import.lean)
returns a `BorrowView`. Use its `functions` field for source analysis.
The view supplies no executable promotion data. A compiler definition ID
can coincide with the linked index of a different function, so the view
has no implicit conversion to `MIR.Crate`. For execution, start with a
linked capture.

**Linked capture** (fields `functions` and `helpers`) requires callees,
closure bodies and implementations. Linking resolves names after all
compiler sessions finish. A missing reference, duplicate name or
unsupported operation fails the capture before it writes a document to
stdout. Each template carries its [binder and bound data](../tools/mir-export/src/traits.rs),
a span table, scope count and a [function](../Rust/Translation/MIR.lean).
The function contains [typed blocks](../tools/mir-export/src/syntax.rs),
[local type indices](../tools/mir-export/src/types.rs) and promotions.
Function indices refer to the linked array. Requested Lean helper bodies
follow the compiler-supplied items. Nominal type IDs start after both
groups of functions. The caller chooses an external `Add`
trait ID, here `1001`, for a generic `Add<Self, Output = Self>` bound.
Executing an instantiation also requires an implementation witness.

The [linked exporter](../tools/mir-export/src/types.rs) identifies library
types through rustc language items and diagnostic items. For other
supported types it checks the defining crate identity and full module path
in the pinned standard library. Layouts, iterator adapters and receiver
models share that lookup. An unbound dependency defining its own
`Option<T>` keeps its nominal fields in open capture and fails linked
capture. Only the standard type selects the built-in option representation.

The [Lean codec](../Rust/Translation/Import/Codec.lean) derives the wire
constructors from the pinned syntax. Its shared decoder checks the schema,
compiler pin and nonempty target, and rejects unknown fields by round-tripping
the JSON value. The [linked importer](../Rust/Translation/Import/Linked.lean)
uses `LinkedDocument.toCrate` to check binder, type, witness, function,
allocation, scope and span references, runtime shape and cleanup edges.

Open captures keep rustc's non-null raw pointer pattern as optional type
metadata. The borrow projection uses the raw pointer's original paths.
Value emission uses Rattle's `non_null` scalar for the data word and keeps
any metadata word. Access to the pointee still requires a separate contract
or established local resources.

Linked import, open borrow projection and typed-body emission check type
argument counts with [`MIR.Aggregate.arity`](../Rust/Translation/MIR.lean).
For example, a `Range<T>` has two fields but takes just one type argument.
Translation performs further checks during lowering. These checks do not
establish Rust type correctness or ABI compatibility. The exporter, import,
library bindings and translation remain trusted. The kernel checks claims about the reflected data.

The source session defaults to a Rust 2021 library. Use `--edition=2024`
(or `2015`, `2018`, `2021`), `--crate-type=bin`, `--extern NAME=PATH`,
`-L PATH`, `--cfg NAME`, `-O`, `-Cinstrument-coverage`,
`-Coverflow-checks=yes|no` or `-Cpanic=abort|unwind` as needed. See
[linking](#linking-library-bodies) for `--bindings`, `--library` and `--model`. The comparison harness uses
`--erase-locations` for proofs that compare exact constructors with
handwritten fixtures. This sets spans and scope IDs to zero and removes
user type ascription indices. Normal export keeps these annotations.
Neither mode imports a borrow analysis.

`make rust-import-check` runs [open capture](../tests/rust/Open.lean.in)
on every Rust fixture, both comparison binaries and all the library models.
It checks that the generated typed bodies lower and reads back each control
graph with a test interface. It also computes borrow components for
each local using sample substitutions. Those samples exercise the
importer without checking trait bounds or borrow diagnostics.
The check also compiles a separate dependency
and verifies that the downstream document retains the callee's external
identity. A [Lean proof](../tests/rust/OpenBorrow.lean.in) checks the
effect of supplying and removing a reference-flow summary for that call.
The [instantiation tests](../tests/rust/OpenArguments.lean.in) check
generic fields, library types and missing or invalid substitutions.
The suite includes [linked examples](../tests/rust/Import.lean.in) and
[negative tests](../tools/check_rust_import.py) for compiler errors,
unresolved roots, invalid bindings and malformed documents.
The [identity regressions](../tools/check_rust_import.py) cover an unrelated
dependency type named `Option` and a call whose compiler ID coincides with
another function's linked index. Lean checks that the open view cannot be
passed directly to the translator and that linked execution calls the
intended function. The [borrow and typing regressions](rust-compatibility.md#tests-on-compiler-output)
use local Rust examples to check positive and negative judgments on
fresh MIR. The full `make rust-check` target includes these tests.

### Generic bodies and lean-miri's exporter

Upstream [`Miri.Input.ImportDocument`][miri-input] groups bodies with
instances, types, layouts, allocations and compiler queries. Each
[`Miri.Input.Body`][miri-body] contains a `Miri.MIR.Body` in its `mir`
field. A consumer could extract `document.bodies.map (·.mir)` for the
structural theorem, subject to the runtime check. Its interface would
still need to resolve the document's indices. This repository vendors
only the MIR syntax and operators.

The [pinned exporter][miri-export] collects concrete instances. Its
[`select_roots`][miri-roots] rejects polymorphic roots, and
[`resolved_mir_body_json`][miri-resolve] substitutes arguments and
normalizes the template. Even if root selection changed, the serializers
reject [free type parameters][miri-type] and
[constants awaiting substitution][miri-const].

The [structured exporter](#structured-mir-import) uses the same rustc
template query and a separate JSON format for polymorphic bodies.
Its decoder feeds the existing Rattle translation. The two JSON formats
are incompatible.

[miri-input]: https://github.com/proofs-rs/lean-miri/blob/c8daa2150f9c759efad29741c92e5c53f18e31fd/Miri/Input/Model.lean#L7-L33
[miri-body]: https://github.com/proofs-rs/lean-miri/blob/c8daa2150f9c759efad29741c92e5c53f18e31fd/Miri/Input/Model/Types.lean#L791-L815
[miri-export]: https://github.com/proofs-rs/lean-miri/blob/c8daa2150f9c759efad29741c92e5c53f18e31fd/exporter/README.md
[miri-roots]: https://github.com/proofs-rs/lean-miri/blob/c8daa2150f9c759efad29741c92e5c53f18e31fd/exporter/src/main.rs#L875-L922
[miri-resolve]: https://github.com/proofs-rs/lean-miri/blob/c8daa2150f9c759efad29741c92e5c53f18e31fd/exporter/src/main.rs#L2452-L2525
[miri-type]: https://github.com/proofs-rs/lean-miri/blob/c8daa2150f9c759efad29741c92e5c53f18e31fd/exporter/src/main.rs#L3140-L3142
[miri-const]: https://github.com/proofs-rs/lean-miri/blob/c8daa2150f9c759efad29741c92e5c53f18e31fd/exporter/src/main.rs#L5231-L5247

## Meaning and safety

Rattle's [typed body specification][body] gives elaboration, borrow checking
and lowering distinct jobs. Elaboration makes operations such as drops and
reborrows explicit. Given a fixed typed body, lowering reads no lifetimes
and runs no borrow analysis. A borrow checker bug could admit a bad body
without changing what that body does.

| Layer | Rattle | Rust in Lean today |
|---|---|---|
| Type checking and elaboration | Determine types, generic arguments and trait witnesses. Produce a typed body. | The exporter reads typed MIR, binders and selected implementations from rustc. The caller supplies external witnesses. |
| Borrow checking | Analyze moves, initialization, mutability, loans and lifetimes statically. | After source type checking, [rustc checks borrows on MIR][borrow]. The adapter reads no loan table or borrow checker verdict. |
| MIR semantics | Define calls, control flow, memory accesses and pointer provenance. | Run the translated functions with the same Rattle denotation and machine. |
| Typing logic | Prove contracts using [typing rules][typing] and a [derivation checker][checker]. | Lean defines [`Checker.Safe`](rattle-safe.md) for a given resource interpretation and scene. The Rust comparison uses the [loan judgments](../Rattle/Logic/Typing/Loans.lean) for local variables, fields and reborrows. |

The inputs differ. Rattle starts with an elaborated body. Our comparison
starts with runtime MIR after successful rustc analysis. Rustc's
[MIR pipeline][passes] builds MIR before borrow checking and transforms it
afterward. We depend on rustc and the adapter for the link to Rust source.
Once the Rattle MIR is fixed, its execution is independent of that history.

### What counts as evidence

Rattle treats a generated derivation as data. Its [checker][checker] verifies
each rule, reconstructs the MIR and requires it to match the function being
proved. The checker has a soundness proof from the typing rules. The author
must still discharge outstanding goals. This lets a proof use information
from the borrow checker without trusting its verdict as a theorem.

[Rust.NoFault](../Rust/Proofs/Adequacy.lean) states that no trace of a given
invocation can end in a fault. Proving it rules out faults on **every** execution of the
[machine][machine]. It permits panic aborts and divergence. Rust ownership
obligations that the translation erases need separate statements and proofs.

With `import Rust.Proofs`, [`Rust.Proofs.no_fault`](../Rust/Proofs/Adequacy.lean)
applies Rattle's adequacy theorem to the translated invocation. It needs
the [body contracts and initialization proof](rattle-safe.md#whole-program-adequacy) for that program. Neither
rustc acceptance nor the local loan equivalence supplies those proofs.
Running `mir.interpret` samples one execution. The
[polymorphic identity proof](#polymorphic-reasoning) establishes a result
for all well-typed inputs to one body.

The design goal is to support two ways to prove the same contract. A checked
derivation could justify ordinary safe code. A hand-written proof could
justify an unsafe operation directly, for example by proving that a pointer
refers to live, aligned, initialized storage with the required access rights.
Both proofs must cover the actual MIR. Neither adds runtime loan checks.
A proof about the translated MIR alone leaves source correspondence open.

### Comparing loan judgments

**Coverage** asks whether every safe Rust function accepted by rustc
translates and satisfies the borrow obligations with the chosen source evidence.
[`LinkedProgramCoverage`](#what-safe-rust-coverage-requires) uses the function-wide
predicate at every source index in the linked crate. Lean proves
[coverage from source diagnostics](rust-coverage.md), including
moves of recursive owners with mutable reference fields.
The [static reference example](#review-of-universal-coverage) illustrates
how a program with no input lifetimes can meet the obligations.
The `PerLocalCoverage` specification uses per-local descriptions.
**Equivalence** asks whether two specifications agree on the same evidence.
Lean proves the local equivalence below for the modeled accesses.

| Judgment | What it establishes |
|---|---|
| [rustc borrow checking][borrow] | The compiler's analysis accepts the MIR, including moves, initialization, mutability, loan conflicts and region constraints across control flow. |
| [`Rust.BorrowSafe`](../Rust/Logic/BorrowSafety/Function.lean) | One graph accounts for the ordered accesses and control flow of the function. Every finite prefix must respect reference origins, loan lifetimes and the per-local access conditions. |
| [`Places.BorrowSafe`](../Rust/Logic/BorrowSafety/Places.lean) | Every supplied access sequence for a local respects the source permissions and the Rust-style initialization and loan rules. |
| [`Places.LoanSafe`](../Rust/Correctness/Compatibility/Loans.lean) | The Rattle loan guards admit every sequence in that description, starting from `clean` for a parameter and `moved_out` for an empty local. This covers a fragment of the typing rules. |
| [`Rattle.Checker.Safe`](rattle-safe.md) | The [upstream judgment][invariant] requires a typing derivation at the given MIR position for every world satisfying the state and outstanding goals. Lean connects it to `BorrowSafe` for [local transfers](#when-borrowsafe-implies-checkersafe), [reborrows](#reborrowing-and-repeated-reads), [field accesses](#memory-access-through-product-fields) and [finite branches](#the-dispatch-loop). |
| [`Rust.NoFault`](../Rust/Proofs/Adequacy.lean) | No execution of the specified invocation ends in a machine fault. This is a separate execution property. |

The two local predicates require at least one described sequence. For a fixed
Rattle body, local and entry state, [`entry_characterization`](../Rust/Proofs/BorrowSafety/Places.lean)
gives the exact relationship

```text
Places.BorrowSafe  ↔  Places.LoanSafe  ∧  every described access has its source permissions
```

A copy needs `Copy`. An exclusive borrow or reassignment needs a mutable
place. A move cannot pass through a borrowed reference in this fragment.
Permissions attach to the **place**. An immutable binding of type
`&mut (u8, u8)` can still lend its referent mutably.
For an initialized place, `place_loan_equivalence` proves both directions given
these obligations. [`coverage_characterization`](../Rust/Proofs/BorrowSafety/Places.lean)
lifts the comparison to all locals of a translated function.

```lean
import Rust.Proofs

example : Rust.Correctness.FunctionCharacterization :=
  Rust.Borrow.Flow.function_characterization

example : Rust.Correctness.AnalysisCharacterization :=
  Rust.Borrow.Flow.analysis_characterization

example : Rust.Correctness.CoverageCriterion :=
  Rust.Coverage.coverage_criterion

example : Rust.Correctness.SourceCheckedImpliesOpenCoverage :=
  Rust.Coverage.open_coverage_of_source_checked
```

#### Function-wide borrow safety

[`Rust.BorrowSafe src f`](../Rust/Logic/BorrowSafety/Function.lean) asks whether
there is a consistent placement of loan ends for the Rattle function
`f`. The source description fixes the order of accesses, the control-flow
edges, the reference components of each local, permissions at each place
and which input lifetimes can reach the result. In the linked case the
[trusted adapter](../Rust/Translation/Projection/Borrow.lean) checks the function ID
and lowered body against the actual linked crate. For an open module the
[adapter](../Rust/Translation/Projection/OpenBorrow.lean) binds the evidence to the
lowering of the typed item at the original index. Both obtain the ordered
graph one block at a time, so a back edge needs no unrolling bound.
The client supplies permissions and lifetime bounds.

* The witness must cover block zero and every reachable successor. Erasing
  synthetic ends gives exactly the source events and successors in each
  reachable block. All events name declared locals. A missing block fails
  even if no local is read on that path.
* A borrow records its origin and every parent loan. Copies of
  shared references and moves of references carry this information.
  A reservation permits shared reads until the activation point. Activation
  changes the owner's shared loan to an exclusive one. An expired reference
  stays invalid if a loop reuses its key.
* Every finite prefix must justify the uses of references and the accesses
  to each local. A returned reference must still be usable and trace back
  to an allowed input, immutable static storage or a fresh allocation.
  Ending a parent loan before using a descendant violates this condition
  even if checking each local separately would pass.

The [characterization theorem](../Rust/Proofs/BorrowSafety/Function.lean) separates
these requirements. A witness must match the source and preserve reference
origins. Given that witness, the remaining conditions are exactly the
Rattle loan guards in [`Places.LoanSafe`](../Rust/Correctness/Compatibility/Loans.lean)
for each local plus the source permissions.
[`function_initialization` and `function_permissions`](../Rust/Proofs/BorrowSafety/Initialization.lean)
recover the initialization and permission requirements on the original
walk after erasing loan ends. The [two controlled comparisons](rust-compatibility.md#two-controlled-comparisons)
show why neither `Rust.BorrowSafe` nor `Checker.Safe` alone implies the other.

For a typed transfer body or the supported reference operations, the
[forward proofs](../Rust/Proofs/Compatibility/Dataflow.lean) use initialization to derive
`Checker.Safe`. The caller must also supply an entry contract, a
correspondence between the body and a source path, and the ownership
and layout facts for memory operations. [Kernel tests](../tests/Checks/Resources.lean)
apply both theorems to a generic identity function and a field reference
returned through two loans. Changing only the source lifetime bounds to
forbid escape rules out **every** witness for the latter function.
The same `Checker.Safe` proof still applies. This change of bounds is a
Lean comparison on a fixed body, independent of rustc acceptance.

#### Static dataflow and the two safety judgments

[Analysis.Valid](../Rust/Logic/BorrowSafety/Analysis/Dataflow.lean) gives local proof
obligations for a proposed analysis. At a block entry, a local can still
be fresh on one incoming edge and already assigned on another. Both facts
survive the join. Each path also carries possible moves and keyed loans.
An operation must be permitted for every incoming possibility. A write
clears covered moves and an end clears the corresponding loan. A move
never restores permission to initialize an immutable binding for the
first time. The reference environment keeps correlated origins together.

[Lean proves](../Rust/Proofs/BorrowSafety/Dataflow.lean) that the transfer distributes
over unions of incoming place states and that permission on a union is
equivalent to permission on each incoming state. The proof covers
arbitrary joins and back edges. It needs no bound on the number of loop
iterations. The following results use the same original source graph.

| Theorem | What it establishes |
|---|---|
| `analysis_characterization` | For fixed annotations, checking all finite prefixes is equivalent to matching the source and satisfying the entry, block and successor constraints. |
| `analyzed_iff` | Such an analysis exists for some annotations exactly when `Rust.BorrowSafe` holds. |
| `analysis_loans` | Equivalently, one coherent graph satisfies Rattle loan guards for each local and the source permissions. |
| [`analysis_transfers`](../Rust/Proofs/Compatibility/Dataflow.lean) | For a straight-line typed value path covering all source prefixes with a realizable entry contract, the analysis is equivalent to `Checker.Safe` together with permissions and absence of reuse after moves. |
| [`analysis_references`](../Rust/Proofs/Compatibility/Dataflow.lean) | A typed chain of loads, stores and reborrows with its ownership contract yields `Checker.Safe` when the actual operations agree with a source path. The proof may insert loan ends. |
| [`analysis_branches`](../Rust/Proofs/Compatibility/Dataflow.lean) and [`analysis_dispatch`](../Rust/Proofs/Compatibility/Control/Dispatch.lean) | Typed control flow preserves safety given the source correspondence and entry contract. The cyclic version uses the partial-correctness loop rule. |

[`analysis_coverage`](../Rust/Proofs/Coverage/LinkedCrate.lean) quantifies over
a supplied acceptance predicate, importer and source evidence. The proof
does not identify rustc's exit status with this analysis. In particular,
runtime MIR omits some facts about moves, binding permissions, regions and
loan ends. Acceptance by rustc alone does not supply those facts or a
Rattle ownership contract.

#### Reference fields, calls and region bounds

The [typed projection](../Rust/Translation/Projection/Routes.lean) uses
[component layouts](../Rust/Translation/Projection/Layout.lean) to track how
each assignment or call connects input slots to output slots. A slot
is a local and a field path. Every transfer has a fixed offset in its
block's source events. A proposed witness cannot exchange two tuple
fields by regrouping the same reads and writes. `reachable_route` proves
that every recorded transfer must be justified in the environment
reached by its exact preceding source events. This includes events
earlier in the same block and repeated visits to a loop body.

A transfer reads the old origins simultaneously, clears moved operands
and installs the result components. It checks each input's loans and
forbids copying or duplicating a mutable reference. A reference in a
product carries its origin and all ancestor loan keys. A
[nested reborrow](rust-coverage.md#nested-reborrows) through a mutable
reference also carries the lifetime bounds of its enclosing borrows
through temporaries and moves. Copying a shared reference out of a
cell does not tie the copy to that cell.
A fresh borrow may also bind a field of an initialized local directly.
`field_issue` proves that only that subtree is replaced and that ending
the new loan invalidates the field. Borrowing into the same local requires
disjoint paths. Writing through a dereference needs a store contract.
`field_expiry` invalidates every slot that depends on an ended loan.
`component_lifetime` shows that every unconditional returned reference
has a permitted input root satisfying its [region constraint](../Rust/Logic/BorrowSafety/Regions.lean)
or is shared with a reachable source of static references.
For a sum, `returned_origin` proves the corresponding disjunction. The
component has an escaping origin or is an inactive payload with no
origin at all. Expiring a loan cannot turn a present value into an absent one.
Named regions use the reflexive transitive closure of the declared
outlives relation. Unnamed temporaries still need live loans.

A [call summary](../Rust/Translation/Projection/Routes.lean) names
zero-based formal parameters and paths relative to each parameter.
`returns`, the returns in `views`, `statics` and `fresh` together must cover exactly the reference
paths of the destination. `installs` pairs a source slot with a slot
behind a receiver. Both can name individual fields or selected elements.
The projection rejects missing components, duplicate write targets and
attempts to overwrite a whole family as one pointer. It checks the shape
of the supplied contract. `CanRoute` separately checks the origins,
lifetime bounds and exclusive uses in the calling environment.

[Split and retained results](../tests/rust/Effects.lean.in) use a
`CallView` to describe each path borrowed from a single referent. The
paths account for **all** its returned and stored views. A mutable view
must be disjoint from every other view. A shared source cannot supply a
mutable view. A retained reference is installed in a receiver, which
either limits the returned reborrow's lifetime or is itself returned
with the updated component. The contract supplies the actual field
selection. Path separation alone does not establish its byte layout.

When an input-derived loan escapes through an assignment to a caller's
cell, `Regions.lasting` names the keys that may remain live. The store
checks the source region and every key in the loan chain.
[`no_early_finish`](../Rust/Proofs/BorrowSafety/Routes.lean) excludes
ending any such key in the body.

For correlated effects, [`projectCalls`](../Rust/Translation/Projection/Borrow.lean)
takes alternative summaries as whole rows. For example, storing one of
two arguments and returning the other has two outcomes.
[`every_branch`](../Rust/Proofs/BorrowSafety/Alternatives.lean) requires
every supplied outcome at every reachable visit. The client must supply
an exhaustive contract for the callee.

The [regression proofs](../tests/Checks/RustRoutes.lean) apply to
[fresh compiler output](../tests/rust/Borrow.lean.in).

* `split` moves two disjoint mutable references into a pair. The proof
  uses a transitive bound for the second field. Deleting the last edge
  rules out every loan-end witness. Expiring the first loan leaves the
  second field usable. The original moves are explicit inputs to
  `BorrowInfo.moved` at event offsets 4 and 5. Without them the raw
  optimized copies of mutable references preclude `BorrowSafe`.
* `forward_ref` calls `echo_ref` and returns its shared reference. A
  `CallSummary` maps the result to formal argument zero and constrains
  the input lifetime. The projection instantiates that summary at the
  actual operand. Missing summaries for reference-bearing direct calls
  prevent a witness. Checking that the callee implements its summary
  remains a separate obligation.

The [component proofs](../tests/Checks/RustComponents.lean) also check
fresh compiler output. `peel` returns the inner reference of a shared
pair of references. `deref_chain` requires a live reference at every
dereference and exclusivity at every level for a write. Borrowing a
reference binding with `&r` creates a loan on the local slot. Reborrowing
`&*r` can inherit its input lifetime. `ref_array` keeps the two element
origins distinct. `wrap_ref`, `no_ref` and `ok_ref` check both populated
and inactive payloads of `Option` and `Result`. A direct read through
an inactive payload fails even when the previous value had a live loan.

The function projection records reads of dynamic indices. By default,
it treats dynamic accesses to the same array or slice as overlapping.
[Stable indices](rust-coverage.md#distinguishing-slice-elements)
can select individual reference slots in arrays and slices. These can
be arguments or temporaries initialized from a checked literal.
It accounts for metadata reads and follows both normal and cleanup successors
of assertions and explicit drops. Constant patterns on reference arrays
select a specific component. A repeated reference is read once and linked
to every destination element. The [`first_safe` and `again_safe` proofs](../tests/Checks/RustComponents.lean)
check the two respective bodies from [`patterns.rs`](../tests/rust/patterns.rs). A standalone move checks live components
and clears all origins and absence markers under the consumed place.

The [dynamic index proof](../tests/Checks/RustIndex.lean) checks
[`ref_index`](../tests/rust/ref_index.rs), which returns `values[i]`
from an array of two shared references. The projection reads the index
and lists every possible source for the result. A representative can
stand for these alternatives only when they are present shared references
with equal loan dependencies, origin category, parameter and region. `alternative_escape`
proves the result bound for **every** listed source. Changing just the
second element's region prevents this choice of representative.

For distinct origins, set `BorrowEvidence.distinguishOrigins` to true.
The [static graph](../Rust/Logic/BorrowSafety/Analysis/Alternatives.lean) then branches
over every choice of one source per destination, retaining every operand
and lifetime constraint. Each visit to a loop makes a fresh choice. The
runtime body is unchanged. Independent selections can grow exponentially
and can include combinations excluded by a stronger callee contract.
The default compact representation still needs uniform alternatives.

[`origin_selection` and `all_selections`](../Rust/Proofs/BorrowSafety/Alternatives.lean)
prove that every possible link occurs and every complete selection is
checked at its original event offset. `different_origins` proves crate
coverage for the same indexing body with two different input regions.
`short_alternative` drops only the second outlives bound and rules out
every borrow witness. `untouched_input` prevents a witness from silently
changing the second origin before the index operation. The comparison
rechecks both claims on freshly emitted MIR. The two sets of bounds are
variations in the supplied static evidence. The Rust fixture itself
uses one lifetime for the whole array.

The [store loop](../tests/rust/ref_store.rs) assigns a shared reference
through `&mut &'a bool` and returns the slot's contents. Its
[block invariant](../tests/Checks/RustStoreLoop.lean) retains both possible
origins, the old value on immediate exit and the replacement after an
iteration. Every dereference must be exclusive for the store. The stored
reference must be independent of frame-local loans and outlive the
destination's named region. `store_lifetime` proves this condition.
On the first path to the store, the only preceding access copies the
loop condition. `copies_preserve_origins` proves that this cannot change
the origin of the replacement. Omitting the destination region or giving
the replacement a different region with no outlives edge rules out all
witnesses. Rustc diagnoses the short-lifetime source variant as E0621.

**Scope.** Dynamic selection can copy a bare shared reference from a
nonempty fixed array or a slice. The open and linked projections also
support [whole slice transfers and indexed dereferences](rust-coverage.md#slices-of-references).
Writing through a selected mutable reference requires a mutable slice.
[Distinguishing slice elements](rust-coverage.md#distinguishing-slice-elements)
lets a store update one reference and preserves the rest. A pattern can
also establish that the first and last elements are disjoint.
The [fixed-array and reborrow examples](../tests/rust/IndexSelection.lean.in)
cover all in-bounds positions for two stores and a mutable return from
a slice with distinct outer and element lifetimes.

For a store through a chain of `&mut *parent` reborrows, `StoreChain`
checks the original mutable bindings, live keys, component types and
destination regions at every hop. `store_writeback`
proves that the parent and child see the same origin and absence flag
after expiry. [`nested_safe`](../tests/Checks/RustStoreLoop.lean) checks
two such reborrows followed by a store and a read through the original
parent. Only the replacement's lifetime may escape. More general stores
through projected, moved or rebound parent pointers require alias evidence.
An open body with generic value types requires an explicit instantiation.
The projection does not infer region bounds, moves erased
by optimization, activation points or call summaries. Unwinding and
storage reuse require additional evidence. The component and call proofs
establish static borrow safety. Deriving `Checker.Safe` for those programs
still requires the corresponding body and ownership proofs.

#### When BorrowSafe implies Checker.Safe

For [register and stack operations](rust-compatibility.md#type-soundness),
the main [`SafetyCompatibility`](../Rust/Correctness/Compatibility.lean)
theorem uses partial correctness and an empty thread progress ledger.

```text
WellTyped ∧ BorrowSafe ∧ ValidInputs ∧ SoundCalls ⇒ Checker.Safe
```

[`WellTyped`](../Rust/Logic/Typing/Function.lean) relates the source accesses to the
lowered instructions independently of the placement of loan ends.
`ValidInputs` interprets the input types and return contract in Rattle.
`SoundCalls` supplies contracts for declared callees. It is vacuous when
the body declares no calls. The [combined example](../tests/Checks/RustTyping.lean)
uses two input references, a two-phase reborrow and a conditional call.
The [dispatch rules](../Rust/Logic/Typing/References/Dispatch.lean) also distinguish
success and cleanup paths and support switch-guarded array accesses.
[Reference forwarding](../Rust/Proofs/Compatibility/References/Routes.lean)
uses a callee contract identifying the returned argument.
[`partial_progress`](../Rust/Proofs/Compatibility/Typing.lean) handles
every dispatch loop in this scene. The general [`TypeSoundness`](../Rust/Correctness/Compatibility.lean)
theorem keeps `DispatchProgress` for other claims, including total
correctness.

A [signature-based interpretation](rust-compatibility.md#what-the-compiler-supplies)
derives `ValidInputs` and `SoundCalls` from parameter ownership and
declared signatures when only a typed result and the ledger are required.
Exact reference forwarding needs a stronger contract.
[Linking](rust-compatibility.md#linking-and-execution) discharges
local implementations through Rattle's function rule. Foreign
implementations must justify the contracts separately.

[Runtime entry soundness](rust-compatibility.md#runtime-entry-soundness)
covers the actual dispatch produced by every open runtime MIR lowering.
The [import theorem](../Rust/Proofs/Compatibility/RuntimeEntry.lean) obtains
a checked graph from `SourceChecked` at every original index.
[`FrameTyping`](../Rust/Logic/Typing/Function.lean) supplies the layout of each MIR
local and types the reachable arms. Lean derives the allocations and
parameter stores. The general import theorem takes valid inputs, callee
contracts and dispatch progress. The ordinary Rust instance supplies the
last premise uniformly. For operations outside the stack rules, a proof
can supply [instruction and invariant conditions](../Rust/Logic/Typing/Instructions/Entry.lean)
directly. Runtime shape and borrow safety alone permit an entry arm
that [immediately faults](../tests/Checks/RustCompatibility.lean).

The [stack proofs](rust-compatibility.md#stack-transfers-across-dispatch-arms)
cover whole-local copies and moves, pure computations, Boolean conditionals,
integer switches and calls with multiple arguments and separate cleanup
edges. The [compiler fixtures](../tests/rust/OpenBorrow.lean.in) prove
both judgments for an external call with an exclusive reference and for
a whole tuple containing two references. For [spilled reference parameters](rust-compatibility.md#spilled-reference-parameters),
the proof recovers the original pointer and uses the caller's ownership
of the projected fields. A [compiler example](../tests/rust/OpenFields.lean.in)
writes one tuple field and reads another. A callee may use the declared
cells of distinct reference arguments and must restore their shares on
both outcomes.
For [projections and reborrows across dispatch arms](rust-compatibility.md#references-across-dispatch-arms),
Lean derives the dispatch obligations for multiple reference parameters in registers.
For straight-line code, the same ownership argument derives entry safety
directly from the checked row and its typed instructions.
The following more specific results derive resource facts for particular
operations and identify which source restrictions Rattle safety omits.

For typed local assignments ending in a return, Lean proves the following
[comparison](../Rust/Proofs/Compatibility/Transfers/Safety.lean) at the entry to the
Rattle body. `Covered` checks `Places.BorrowSafe` on every declared local,
including the return slot and temporaries.

```text
Covered  ↔  Checker.Safe  ∧  source permissions  ∧  no reuse after a move
```

The proof uses [`Rust.Transfers.TypedTransfers`](../Rust/Logic/Typing/Transfers.lean)
to match an already lowered MIR body to per-local traces. It covers scalar constants, copies, moves
and field reads from single-variant products. Assignments replace whole
locals. The proof derives a field's type from Rattle's layout and encoder.
It evaluates the input before the write, even for `x = x`.

The checker frame must match the function, each parameter must have a
typed binding, and the resources at entry must suffice for the return
contract for **any** result of the declared type. Under these assumptions,
the [proofs](../Rust/Proofs/Compatibility/Transfers/Safety.lean) separate three claims.

* `transfer_safety` derives `Checker.Safe` from coverage. Source evidence
  may include extra traces if it includes the actual one.
* `transfer_initialization` characterizes `Checker.Safe` in this fragment.
  Each local must be a parameter or have been assigned before its first
  read. To prove necessity, one checker world must have a possible machine
  state with empty non-parameter locals. Otherwise the universal judgment
  could hold vacuously or extra values could hide an uninitialized read.
* `transfer_equivalence` also requires exact traces. Rattle leaves the
  representation of a moved value in its local. Rust additionally requires
  [disjointness from earlier moves](../Rust/Proofs/Compatibility/Transfers/Moves.lean) until the
  next assignment. Moving a field blocks its parent and descendants while
  leaving siblings available. Permissions govern copying and reassignment.

The [checker examples](../tests/Checks/Resources.lean) use a realized
world to prove safety of a translated generic identity at a non-null
pointer type. `make rust-check` checks the input against fresh rustc MIR.
The [product example](../tests/Checks/RustPlaces.lean) checks two field
moves against the computed tuple layout.

For the function-wide converse, [`borrow_safe_of_transfer_safe`](../Rust/Proofs/Compatibility/Dataflow.lean)
derives `BorrowSafe` from `Checker.Safe` and
[source permissions and no reuse after moves](rust-compatibility.md#what-safe-can-recover).
It assumes a matching frame, a possible entry and correspondence between
each projected walk and a prefix of the typed value transfers. This
direction needs no postcondition covering arbitrary well-typed results.

The reverse implication has a fundamental limit. Rattle can safely read
a local twice even when the source trace moves it twice or copies it
without permission. No stronger assumption on the initial memory can
recover which operand mode the source used.

#### Reading through a reference

The pinned compiler accepts this [Rust fixture](../tests/rust/borrow.rs).

```rust
fn read_bool(x: &bool) -> bool { *x }
```

After lowering, `x` is a non-null pointer. The body loads through it
into a temporary, copies
the temporary into the return slot and returns. The
[Lean test](../tests/Checks/Resources.lean) proves function-wide
`Rust.BorrowSafe` using the source events for the parameter and return
slot. It also proves `Covered` on all 11 locals, adding the write and copy
of the generated temporary and an empty trace for each unused scratch
local. The body begins with a load. Lean proves that the
[dispatch-specific resource premise](rust-compatibility.md#which-assumptions-are-necessary)
cannot hold for this body even with a readable reference.

The same MIR and access traces give two different results depending on
the argument's type interpretation.

| What the caller supplies | What Lean proves |
|---|---|
| A non-null pointer at address 8 with block ID 0 | The entry resources can coexist with an empty machine. The load faults there, refuting `Checker.Safe`. |
| A readable Boolean reference | `Checker.Safe` holds and the empty machine is impossible at that address. Rattle's loader supplies a possible start with a half share of a read-only Boolean static at address 8 in block 0. |

The dangling start violates the Rust reference contract. It shows why
access checks alone cannot justify a load. It gives no way to create
that reference in safe Rust.

[`verified_read`](../tests/Checks/Resources.lean) uses
[`type_soundness`](../Rust/Proofs/Compatibility/Typing.lean)
to prove safety with the readable holder. With the same typing and borrow
evidence, `non_null_insufficient` rules out `ValidInputs` for the bare
pointer by the dangling load. The same graph supplies the
borrow witness and the initialization facts used to justify the load
and return. A singleton footprint describes the Boolean at offset zero.

[`reference_safety`](../Rust/Proofs/Compatibility/References/Safety.lean) proves the
forward implication for one
leading plain load through a register parameter followed by typed local
transfers and a return. It uses Rattle's stored ownership resources.

* `Covered` and correspondence with the actual trace establish that the
  pointer is initialized at entry and later local reads are initialized.
* The [reference contract](../Rust/Logic/Typing/References/Types.lean) requires a
  holder free of moves and outstanding loans, usable for the current
  token's lifetime. Rejoining the holder recovers alignment, a share of
  the bytes and a typed value they decode to.
* The [load proof](../Rust/Proofs/Compatibility/References/Read.lean) derives live storage, bounds,
  provenance and visibility of conflicting writes for nonempty reads.
  It accounts for the new access in the history and preserves the byte
  share. Zero-byte loads require alignment alone. The machine records
  such an access only when the pointer carries a block ID.
* The recovered read permission and the resources carried by the thread
  must cover the return contract for any result of the declared type.

#### Reborrowing and repeated reads

[`through_safety`](../Rust/Proofs/Compatibility/References/Safety.lean) generalizes the
single-load theorem to finite sequences of local transfers, reborrows
of one referent, loan ends, plain reads and [stores](#stores-and-subsequent-reads).
It starts with a readable or writable parameter. A value binding supplies
its ownership predicate. For an addressable in-memory binding the holder
supplies the place predicate at the slot. Both cases must justify the bytes.

The [typing rules](../Rust/Logic/Typing/Storage/Stack.lean) track each register's
byte offset from the original address. Taking `&*x` or `&mut *x` preserves
the offset. Borrowing a field adds its declared offset. Overwriting a
register discards the earlier fact about that register. A loan end
changes the source trace alone. The [proof](../Rust/Proofs/Compatibility/References/Through.lean) uses the
same permission for successive reads and [sequences the actual Rattle
computations](../Rust/Proofs/Compatibility/Bind.lean). No runtime loan checks are added.

The [compiler comparison](../tests/rust/Borrow.lean.in) checks two cases
against fresh MIR. In `borrow_read`, the child and parent read the same
Boolean while the shared loan can remain live. In `as_shared`, the
returned pointer carries two disjoint read permissions. The
[share proof](../Rust/Proofs/Compatibility/References/Share.lean) halves the original byte,
address and access shares. The caller can retain one and supply the
other to the child. Both tests exhibit possible starts under the full
write contract of `&mut bool` and under the weaker read contract.

The split consumes the original permission. For any nonempty referent,
`writable_exclusive` rules out keeping full write permission alongside
a separate read share. Its proof uses the address token of just one
overlapping byte, even if the pointers have different provenance.

#### Stores and subsequent reads

The [store fixture](../tests/rust/borrow.rs) exercises both permissions.

```rust
fn store_read(x: &mut bool) -> bool { *x = true; *x }
```

The [Lean comparison](../tests/Checks/Resources.lean) keeps the lowered
body, access traces, source mutability and return contract fixed. Only
the resources promised by the argument type change.

| Entry contract | Result |
|---|---|
| `Readable` | A half share of a read-only static satisfies the contract. The first store faults in that world, refuting `Checker.Safe`. |
| `Writable` | Full ownership proves `Checker.Safe` and survives the store and load. A concrete run starts with a writable static containing `false`, performs the two requests and returns `true`. |

The counterexample concerns a weak interpretation of `&mut bool`.
The source checks authorize the write, and the caller must supply
storage that supports it. The [machine proof](../Rust/Proofs/Compatibility/References/Write.lean)
derives writability and visibility of every conflicting access from
full ownership of a nonempty range. It updates the bytes, invalidates
overlapping atomic messages and preserves resources outside the range.
An aligned zero-byte store needs no backing bytes.

The [typed store rule](../Rust/Proofs/Compatibility/References/Store.lean) requires `Storable`.
Every permitted encoding of a typed operand must succeed and leave bytes
that decode at the same type. Lean proves this for Booleans on either
byte order. This suffices to justify a later typed load. The specific
return value above follows from the concrete run.

#### Memory access through product fields

In [`field_write`](../tests/rust/borrow.rs), `x: &mut (bool, bool)` points
to one allocation. The function writes `x.1` and then reads `x.0`.
[`projected_safety`](../Rust/Proofs/Compatibility/References/Safety.lean) proves `Checker.Safe`
under an entry contract that supplies the two fields separately. The
[test](../tests/Checks/Resources.lean) derives that contract from Rattle's
loader for a single tuple static and recovers both fields at return.

* [`Projection`](../Rust/Logic/Typing/References/Types.lean) follows each field number
  through the declared type and its layout. The [address proof](../Rust/Proofs/Compatibility/References/Projection.lean)
  shows that Rattle's `with_place` computes the same offset and provenance.
* `Part` separates the selected field from the remaining resources. The
  load or store rule returns the field permission, so the proof can
  restore the original contract. `bytes_append` splits contiguous ranges.
* When a projected address is saved in a register, `FitsOffset` requires
  evidence that the resulting non-null pointer fits the target. In
  `nested_field` the loader supplies this fact for the second byte of
  the static. Loads and stores still require the field's byte permission.

[`Footprint.part`](../Rust/Proofs/Compatibility/References/Views.lean)
derives each `Part` from a single decomposition at entry. The
[two-block example](rust-compatibility.md#references-across-dispatch-arms)
uses that decomposition across a jump. It obtains the address of the
shared child from the checked loan origins and the typed projections,
then recovers the owner's write permission for the same field.

The projection rule composes for nested, single-variant products. A
contract must justify the field decomposition for the layout in use.
Enums and unions need further rules. A separate
[array proof](../Rust/Proofs/Compatibility/References/Index.lean)
uses a checked dynamic index to select an owned cell. For this fixture
the kernel reduces `Rust.translate` through linking and checks the exact
function used in the proof.

#### Last use across locals

Consider the two orders in [`last_child`](../tests/rust/borrow.rs) after
`let child = &*x`, with `x: &mut bool`.

| Order | Rust 1.100.1 | `BorrowSafe` on the owner | `Checker.Safe` with writable storage |
|---|---|---|---|
| Read through the child, then write through the parent | Accepts | Holds | Holds |
| Write through the parent, then read through the child | E0506 | Fails | Holds |

The [comparison](../tests/Checks/Resources.lean) proves that projecting
the raw accesses onto each local gives identical lists in both cases.
The [ordered extractor](../Rust/Translation/Projection/Paths.lean) therefore keeps
the order across locals until [`firstBorrow`](../Rust/Logic/BorrowSafety/LastUse.lean)
has inserted the loan end. The [last-use theorem](../Rust/Proofs/BorrowSafety/LastUse.lean)
proves that the end immediately follows the last child use, or the binding
of an unused child, and preserves all original events in order.

The [function-wide proof](../Rust/Proofs/BorrowSafety/Overlap.lean) goes further.
It rules out every placement of ends for the conflicting prefix when the
owner is a parameter and the child is a shared reference. If the loan is
still live at the write, the owner's loan guards reject it. If the loan
ends before the write, the child's reference is invalid at the read.
[`OrderedChild.read_first` and `OrderedChild.write_first`](../tests/Checks/Resources.lean)
check the two orders against `Rust.BorrowSafe`.

The rejected program has no accepted compiler output. The negative
test checks rustc's diagnostic and uses synthetic MIR for that order.
`safe_with_live_loan` proves an actual possible entry, `Checker.Safe` and
failure of all-local coverage for the same lowered body. The machine
proof uses initialization and full ownership of the byte. No shared
permission has been given to an independent caller. The Rust rule also
forbids using the parent to write while the shared child remains live.

#### Nested field reborrows

The [`nested_field` fixture](../tests/rust/borrow.rs) starts with
`let y = &mut x.1` and `let z = &*y`. The last explicit use of `y` is
the creation of `z`. Ending the loan of `x.1` there would allow a write
before the read through `z`. Instead, `chainTrace` inserts the shared
loan end on `y` first. This event counts as a use of `y` when finding
the end of the mutable loan on `x.1`.

[`nested_last_use`](../Rust/Proofs/BorrowSafety/LastUse.lean) states that removing
inferred ends recovers the original event sequence and that each parent
ends after the child's end or its own last use, whichever comes later.
The [proof](../Rust/Proofs/BorrowSafety/LastUse.lean) handles arbitrary depth.
[Tests](../tests/Checks/RustPlaces.lean) include a three-level chain,
an unused leaf, a later parent write, escaped aliases and key reuse.

Rust 1.100.1 preserves both loans in the accepted MIR. Lean derives
all-local coverage and `Checker.Safe` for that body. With the write
before the read, rustc reports E0506. As for `last_child`, the
[reversed synthetic body](../tests/Checks/Resources.lean) has a possible
entry and satisfies `Checker.Safe` under full ownership of the pair,
while `BorrowSafe` fails on the owner. The kernel checks body lowering
and the executable test checks the full crate translation.

#### Branches and returned references

[`orderedPaths`](../Rust/Translation/Projection/Paths.lean) keeps accesses to
different locals in evaluation order across branches and joins.
[`branchLoans`](../Rust/Logic/BorrowSafety/LastUse.lean) checks the initial
chain of consecutive reborrows separately on every path. Failure on
one path fails the whole inference. [Lean proves](../Rust/Proofs/BorrowSafety/LastUse.lean)
that erasing the inserted ends recovers the original list of paths in
order, including repeated paths.

In [`branch_child`](../tests/rust/borrow.rs), both arms start with
the same shared loan of `*x`. One arm reads the child and the other
writes through `x`. On the write path the child is unused, so its loan
ends immediately after its binding. On the read path the loan survives
the branch and ends after the load. Lean checks both paths on all 15
locals. A separate [`Checker.Safe` proof](../tests/Checks/RustEdges.lean)
opens the parameter's holder, uses its byte ownership for the selected
load or store, and rejoins at the return block. The compiler supplies
the four source locals. The test accounts for the dispatch register,
two extra temporaries and eight unused scratch locals.

A returned reference needs a different rule. [`returnedLoans`](../Rust/Logic/BorrowSafety/LastUse.lean)
recognizes a chain rooted in a reference parameter, with the last
borrow assigned to the return slot. [`returned_live`](../Rust/Proofs/BorrowSafety/LastUse.lean)
requires the exact original events, including the move out of that slot.
Each child is the next loan's owner or the result itself. Every key
remains in the appropriate shared or exclusive loan list and still
blocks a write at its owner's borrowed place. This describes the state at return. The caller's
subsequent use determines when those loans can end.

For `return_field(x: &mut (bool, bool)) -> &bool`, the
[resource proof](../tests/Checks/Resources.lean) starts from a possible
entry, proves all-local coverage and derives `Checker.Safe`. The result
points one byte past the base. The postcondition retains write permission
for field 0 and two disjoint read shares for field 1 at the returned
address. The [function judgment](#reference-fields-calls-and-region-bounds)
also checks aliases inside returned tuples. The resource proof here
covers the single returned field.

#### Fresh stack storage

For `fn local(x: bool) -> bool { let r = &x; *r }`, lowering uses
`with_storage`. The [fixture proof](../tests/Checks/RustStorage.lean)
follows the actual request continuations through allocation, the first
store, the load through `r` and the free on return. Every successful
placement returns the input Boolean. The proof also exhibits a successful
placement.

The [machine theorem](../Rust/Proofs/Compatibility/Storage/History.lean) works for arbitrary
block sizes, contents and initial heaps when the thread has seen all
earlier accesses. It covers all allocator choices. An impossible placement
stays impossible. A successful placement creates a fresh block ID and
preserves the previous blocks. After free, loading a nonempty range
through the old pointer is undefined.

The [stack request proofs](../Rust/Proofs/Compatibility/Storage/Stack.lean) derive visibility
from Rattle's machine invariant and ownership, without assuming that the
thread has seen all earlier accesses. Allocation splits off the live stack
token, the uninitialized bytes, the address permissions and the access
markers for fresh provenance. [`initialize_slot`](../Rust/Proofs/Compatibility/References/Store.lean)
establishes typed ownership. Release needs the matching token and every
byte, even if the slot was never initialized. It retires the block ID and
returns the addresses for reuse. Zero-sized blocks still need their token.

The [scope rule](../Rust/Proofs/Compatibility/Storage/Scope.lean) frees the slot on every flow
out of the body, including an early return. [`type_soundness`](../Rust/Proofs/Compatibility/Typing.lean)
derives `Checker.Safe` for [one spilled local](../Rust/Logic/Typing/Storage/Stack.lean)
initialized by a full store and used through a straight-line chain of
aliases at offset zero. The entry contract supplies typed parameters.
A source borrow of a parameter can lower to a copy into the slot.
[`StackPath`](../Rust/Logic/Typing/Storage/Stack.lean) matches the other locals to the
source walk. A new pointer or load temporary absent from the walk must
start with a write. The [concrete entry](../tests/Checks/Resources.lean) starts
with an empty heap. The result contract promises a typed value and gives
the caller no permission to dereference a pointer into the released slot.

In the [`two_locals` fixture](../tests/rust/borrow.rs), Rattle
allocates both stack slots before it stores either parameter.
The [proof](../tests/Checks/RustStorage.lean)
opens two [`with_storage` scopes](../Rust/Proofs/Compatibility/Storage/Scope.lean), then applies
`initialize_slot` to each store. It tracks both allocation tokens and both
sets of writable bytes through the alias reads. The slots are freed in
reverse allocation order. Lean derives `Checker.Safe` under the typed entry
contract and checks borrow coverage on all 18 locals. The machine proof covers lexical scopes. The
[static checks](#storage-boundaries-and-tail-calls) track explicit storage boundaries
separately.

#### Projections and reborrows

The [Rattle loan predicates](../Rattle/Logic/Typing/Loans.lean) come from
[`Loans.antt`][loans]. Each variable has a tree of marks. A product field
selects a subtree. A dereference follows the `behind` edge. Reborrowing
`&mut (*r).0` places a loan there and leaves the sibling field available.
An access needs the ancestors to be present. Reads and moves check the
entire selected subtree. A write stops at reference boundaries and can
initialize a moved-out field.

The Rust side stores initialization and active loans in a map indexed by
paths. The [proof](../Rust/Proofs/BorrowSafety/Places.lean) relates every path to the
corresponding tree marks and shows that each update preserves the relation.
[`split_borrow`](../Rust/Proofs/BorrowSafety/Places.lean) characterizes two consecutive
exclusive loans on mutable places of a clean local. They can coexist exactly
when neither path is a prefix of the other. Ending a loan clears its key
throughout the tree. These rules concern accesses through the owner. An
access through the newly issued reference belongs to another local.

The [whole-local proofs](../Rust/Proofs/BorrowSafety/WholeLocal.lean) also give a
one-way result from arbitrary initial loan trees and show that a live
loan excludes incompatible owner accesses until its end.

##### Wrapper reborrows

Rustc 1.100.1 has an experimental `Reborrow` rvalue. The
[Lean fixtures](../tests/rust/ScopeBodies.lean.in) include `as_shared`,
`as_exclusive` and `read_wrapped` based on examples compiled with the
`reborrow` feature. The stable test suite exercises them as MIR data.

The [executable translation](../Rust/Translation/Emit/Assignments.lean) follows
`rustc_const_eval/src/interpret/step.rs`. It copies a value for a mutable
reborrow. A shared coercion to a different ADT uses Rattle’s `reread`
intrinsic. The source and target must have the same size and the copied
bytes must decode as the target. The translator trusts rustc’s trait
selection and assumes compatible field layouts under Rattle’s layout
rules. The hand-written `paired` example exercises two reference fields
and verifies their order and provenance through a shared coercion.

The [borrow projection](../Rust/Translation/Projection/Reborrow.lean) can expand a
single thin reference between distinct whole locals. It borrows through
the original field into a fresh temporary and moves the new reference
into a constructor. These extra locals and statement positions exist
only in the static projection. The `paired` example executes but has no
such projection. `PhantomDeref` is symbolic in rustc's borrow analysis.

The [linked proof](../tests/Checks/RustRoutes.lean) establishes
`LinkedCrateCoverage` for `as_shared` with neither Copy nor mutation permission
on the owner. The returned field depends on the original input field and
on the new shared loan. For `as_exclusive`, the test checks the source
events and transfers for two successive unique reborrows.
[Execution](../tests/rust/Scopes.lean.in) passes a byte through both
functions and reads it through the shared result.

#### First assignments and control flow

At function entry only parameters have values. A local can remain unused
on a path. Its first access must otherwise assign the entire binding.
This permits delayed initialization of an immutable variable. The
[Rust rules](../Rust/Logic/BorrowSafety/Places.lean) allow this once per binding.
A move makes the place empty again without restoring the right to assign
an immutable variable. Rattle's loan guards see the same `moved_out` marks
in both situations. Source permissions distinguish them.

After initialization, the [join proof](../Rust/Proofs/BorrowSafety/Join.lean) shows that
checking a common sequence after merging loan facts is equivalent to checking
it separately on both incoming paths. A place is definitely initialized
only if both paths initialize it. A loan from either side remains possible.
For example, if a branch lends field 0 or field 1, the next statement may
lend field 2. Lending field 0 again conflicts on one incoming path.

The result assumes a **common continuation**, including the same loan ends.
It covers the Rust-style facts in this fragment. Rattle's full typing
contexts also carry lifetimes, guards and proof obligations. Branch
correlations such as two tests of the same boolean still need evidence
about which paths are feasible.

The [MIR path extractor](../Rust/Translation/Projection/Paths.lean) follows switches,
jumps, returns, assertions, drops and direct scalar calls. It checks that
normal edges preserve the cleanup flag and that unwind edges enter a
handler. A call with both a normal and a cleanup target splits after its
statements. Two extra graph nodes represent the edges. Both read the
arguments. Only the normal edge writes the destination. Both use the
original block and event offsets for source move facts. These graph
nodes introduce no Rattle dispatches.

The per-local projection rejects calls that could pass references. The
function-wide projection can use a [call summary](#reference-fields-calls-and-region-bounds).
It attaches result transfers to the normal edge. `returnsAt` identifies
actual MIR returns. An unwind resume, termination, unreachable block or
diverging call imposes no result-lifetime obligation. The per-local
enumerator includes the dispatch register and uses statement positions
for loan keys. Its output can grow exponentially. Cycles, missing targets
and unsupported reachable arms make enumeration fail. The function-wide
judgment reasons over graphs directly and includes cyclic control flow.

#### The dispatch loop

[`branch_safety`](../Rust/Proofs/Compatibility/Control/Branches.lean) derives `Checker.Safe`
for an acyclic graph of local transfers, jumps and Boolean branches.
The [typing relation](../Rust/Proofs/Compatibility/Control/Spec.lean) checks the encoded
target and selected switch arm at every jump, including the initial
dispatch. It includes the program counter's writes and reads in every
path. The proof derives operand initialization from coverage on those
paths and follows Rattle's actual loop iterations to a typed return.

The [`choose<T: Copy>` example](../tests/Checks/RustEntry.lean) checks both
paths against fresh MIR and proves safety for every instantiation satisfying
the entry contract. The two arms assign the same local before the join.
The [branching reborrow](#branches-and-returned-references) also combines
dispatch with memory effects.

#### Loops and calls

There are two independent invariants. The [static invariant](../Rust/Logic/BorrowSafety/Places.lean)
tracks a local's initialization, moves and outstanding loans at block
entry. [`loop_coverage`](../Rust/Proofs/BorrowSafety/Join.lean) proves that checking
each reachable block and every outgoing edge suffices for all finite
prefixes. This includes paths around a cycle any number of times,
even if the program never returns. Missing block evidence fails the
invariant. The proof keeps a never-initialized binding distinct from
a moved-out one across empty blocks and loan ends.

The converse holds too. [`invariant_characterization`](../Rust/Proofs/BorrowSafety/Join.lean)
proves that an invariant exists exactly when every reachable block has
a description and every finite prefix satisfies the trace conditions below.
At each live block the proof takes all states that admit every continuation
prefix. The separate [`CompleteBlocks`](../Rust/Logic/BorrowSafety/Places.lean)
condition matters because a missing successor has no prefixes to check.

The [execution rules](../Rust/Proofs/Compatibility/Control/Loops.lean) use Rattle's own
`iterate` tree and separation logic. Each iteration may perform effects.
`loop_wf` requires a decrease in a well-founded relation on every back
edge. `loop_partial` requires a non-total claim and the thread's empty
obligation ledger whenever execution goes around again. Neither rule
places a fuel bound on the loop. In [`repeat_if`](../tests/rust/borrow.rs),
`while c {}` can repeat forever. Lean proves `Checker.Safe` with the
empty ledger. There is no termination claim for `c = true`.

The [dispatch theorem](../Rust/Proofs/Compatibility/Control/Dispatch.lean) consumes a typed
[`Segment`](../Rust/Proofs/Compatibility/Control/Spec.lean) for each live switch arm.
A segment stops at the next jump or return. It can contain assignments
from constants, reads and field projections, and Boolean branches. Each
exit must match the source accesses and any successor must be live.
The proof initializes the generated program counter on each jump and
uses the source analysis to justify later reads. The theorem handles
cycles without enumerating paths or assuming an execution invariant.
[`repeat_analyzed`](../tests/Checks/RustControl.lean) supplies the block
facts for `repeat_if` and `repeat_safe` applies this rule.
The [fresh MIR checks](../tests/rust/Borrow.lean.in)
compare the source events, successors and lowered body with rustc's
output. Calls, memory operations and total correctness need separate rules.

[`call_statement`](../Rust/Proofs/Compatibility/Control/Calls.lean)
requires proofs of callee resolution, argument reads, the selected
contract's `CanCall` condition and the type of the returned value
before writing the destination. The call uses the
callee's precondition and preserves the caller's other resources. An
unmeasured call needs the empty ledger. In the [`forward` example](../tests/Checks/RustControl.lean),
the caller has a larger measure than `echo`. The proof checks the
callee's actual `run_function` against the selected Boolean contract and
derives `Checker.Safe` for the caller under that contract. The dispatch
rank decreases across the call's return edge. The [compiler test](../tests/rust/Borrow.lean.in)
checks the caller and callee against the linked translation of the freshly
captured crate, including the function ID used by the call.

For the structural embedding, [`call_report`](../Rust/Proofs/Compatibility/Control/Calls.lean)
also proves the tag switch and payload extraction from an outcome
contract. The [open caller example](rust-compatibility.md#calls-with-two-outcomes)
uses different ownership assertions for success and unwind.

#### What safe Rust coverage requires

[`LinkedProgramCoverage`](../Rust/Correctness/Coverage.lean) fixes a predicate
on original programs, an importer returning an optional MIR crate, and
source facts indexed by program and function. The importer can fail.
An accepted input that fails import refutes coverage. After import,
[`LinkedCrateCoverage`](../Rust/Correctness/Coverage.lean) requires successful
linking and `Rust.BorrowSafe` for every original function, including
uncalled functions. Lookup checks
the linked ID. A generated helper cannot stand in for a missing function.

With parameterized library calls, [`OpenCrateCoverage`](../Rust/Correctness/Coverage.lean)
checks each original function through the structural embedding for a given
external interface. [`OpenProgramCoverage`](../Rust/Proofs/Coverage/Diagnostics.lean)
requires every accepted program to import successfully and the imported
crate to satisfy `OpenCrateCoverage` for every external interface. See the
[conditions for reusing a linked proof](rust-compatibility.md#reusing-a-borrow-proof).
Both forms of coverage are relative to the supplied source facts. The
[rule audit](rust-coverage.md#audit-of-the-evidence-used-by-borrowsafe)
records which facts the projection recovers and which it takes as inputs.
The [source criterion](rust-coverage.md#what-lean-proves-for-all-source-checked-programs)
lets callers establish the borrow obligations before choosing a lowering.
It covers [conditional moves](../tests/Checks/RustFlags.lean) by tracking
the Boolean that guards an elaborated drop.

[`coverage_criterion`](../Rust/Proofs/Coverage/LinkedCrate.lean) proves that
coverage holds exactly when import succeeds on every accepted program,
the crate translates, and each source function has a matching graph
with an [inductive block invariant](../Rust/Logic/BorrowSafety/Analysis/Blocks.lean).
The invariant tracks the reference environment and every local together.
It must hold at entry, justify the accesses in each block and hold again
on every successor. It can distinguish multiple states at the same block.
`block_characterization` proves both directions for any graph. The proof
uses every finite prefix, without a fuel limit or an assumption of termination.

For [value operations](../Rust/Proofs/Coverage/Traces.lean) the caller can
omit the annotated graph entirely. The result and accessed places must
contain no references. Events can inspect, copy, move or write a declared
local or field without a dereference, or release a whole local. The source graph must describe all
reachable blocks with no reference transfers. Under these hypotheses,
[`value_characterization`](../Rust/Proofs/Coverage/Values.lean) reduces function-wide
borrow safety exactly to initialization, permissions and absence of
conflicting pairs on each local's raw traces. The forward proof shows
that no synthetic loan end can change those traces. The reverse proof
constructs one graph for the entire function. `value_coverage` lifts
this result to any family of accepted programs meeting the hypotheses.

##### Review of universal coverage

Rust 1.100.1 accepts [`drop_two`](../tests/rust/drop_two.rs) with unsafe
code forbidden. Both panic modes now satisfy the same crate judgment.

| Compiler setting | MIR when dropping `_b` | Lean proof |
|---|---|---|
| `-C panic=abort` | Normal control drops `_a` next. | [`abort_covered`](../tests/Checks/RustUniversal.lean) |
| `-C panic=unwind` | On panic a cleanup block drops `_a`, then resumes unwinding. | [`unwind_covered`](../tests/Checks/RustUniversal.lean) |

The proofs use no Copy or mutability permissions. Each maximal path
consumes each argument once. The proof also checks every shorter walk.
`make rust-check` regenerates both crates and checks equality with the
inputs to the proofs. This is a borrow result. Execution depends on the
[drop implementations](#panic-propagation-and-cleanup) supplied at instantiation.

**Immutable promotions have a separate lifetime origin.** Rust 1.100.1
accepts [this program](../tests/rust/promoted.rs).

```rust
pub fn static_ref() -> &'static bool { &true }
pub fn read() -> bool { *static_ref() }
```

The adapter links a read-only static. The [execution test](../tests/rust/TypedPromoted.lean.in)
reads `true` after the first function returns. The [kernel checks](../tests/Checks/RustUniversal.lean)
prove crate coverage for both functions in `promoted_covered`. Removing the
call summary makes coverage fail in `missing_summary`.

* `Root.input` identifies an incoming reference component. `Root.static`
  designates immutable storage that outlives every named region. A loan on
  a stack local has neither root. A route introducing a static must identify
  a shared destination with no competing source or absence marker.
* The [projection](../Rust/Translation/Projection/Routes.lean) recognizes a shared
  pointer to a known immutable promotion at offset zero. A literal slice
  also has to match the static array's element type and length. The tests
  derive `Analyzed` for the UTF-8 literal returned by `hello`. Calls may name
  independent static result paths in `CallSummary.statics`. Moves, copies
  and reborrows propagate origins. Expiring a parent still invalidates
  dependent loans, including loans on static data.
* [`no_input_reference`](../Rust/Proofs/BorrowSafety/Origins.lean) proves that a
  zero-argument function returning a reference needs a reachable source
  of the appropriate lifetime and mutability. A mutable result needs a
  fresh allocation. A shared result can also use an immutable promotion.
  Loan annotations cannot introduce this transfer. `static_summary`
  proves the live static origin on every returning path when no input can
  escape. `promoted_summary` applies it to the exact path the caller uses.
* `static_return` constructs a witness for a direct promotion and return.
  `byte_coverage` checks the family of one-function MIR crates for all
  256 promoted byte values. This finite family starts at the MIR interface.
  The compiler comparison also checks the generated inputs for 0 and 255.

**Fresh exclusive results.** Rust 1.100.1 accepts
[`Box::leak(Box::new(0))`](../tests/rust/fresh.rs) as a way to return
`&'static mut u8` without an input reference. The
[coverage proof](../tests/Checks/RustFresh.lean) consumes the box and
introduces a `Root.fresh` for its allocation. Any nested reference
components keep their original lifetime obligations. A copied box fails
projection. An external call can specify independent exclusive allocations
in `CallSummary.fresh`. Its implementation owes freshness and lifetime
proofs. An immutable promotion cannot satisfy this contract.

##### Thread-local storage

The [thread-local fixtures](../tests/rust/ScopeBodies.lean.in) supply an
[initializer tree](../Rust/Translation/Emit/Initializers.lean), definition
ID, type and mutability. The [linker](../Rust/Translation/Link.lean)
checks the constant and requires agreement across functions. It emits
one thread-local declaration per definition. For nonzero scalars, nonzero arrays and constructed aggregates,
a second private thread-local Boolean records whether the initial write
has occurred. A later store of zero leaves that Boolean set.
Rattle’s [memory operation](../Rattle/Logic/Semantics/Memory/ThreadLocals.lean)
allocates zero-filled storage on first access, reuses the same block on
the same thread, and releases it at thread exit.

A shared reference has origin `Root.thread`. It can be read and passed
across a tail call, but cannot supply a named region bound, a store
through an incoming reference, or a returned reference. The model is
conservative for shorter named lifetimes. The
[proofs](../tests/Checks/RustStorage.lean) establish coverage for reading
a thread-local Boolean and reject returning its address for all choices
of binding permissions and parameter outlives facts. Mutable access uses
a raw pointer and still needs a separate safety argument. The
[hand-authored runtime MIR](../tests/rust/ScopeBodies.lean.in) tests both zero and nonzero initializers
including lists, repeats, an enum nested in a tuple and a write of zero followed by a read in another function. This case exercises
the MIR operation directly. It does not model the standard library’s
lazy initialization or thread-local destructors.

##### Owners and borrowed payloads

[BoxBorrow](../tests/rust/BoxBorrow.lean.in) proves `LinkedCrateCoverage` for
the one-function crate extracted from `boxed` in [memory.rs](../tests/rust/memory.rs).
Rustc loads the heap value through a raw pointer temporary. The
[projection](../Rust/Translation/Projection/Layout.lean) accepts this pattern when
the temporary has a unique definition by `BoxDerefTransmute` and the
owner is an argument, a single allocation or a move into the binding at
entry. The projection checks for rebinding, address-taking and edges back
to entry. A [second check](../Rust/Translation/Projection/Box.lean)
can follow a box header load through compiler pointer checks when
every use has a unique path back to that load. This also handles the
`Box.0.0` pointer read in drop glue. The trace reads the temporary and
charges the access to the owner. Field zero represents the pointer.
The usual loan layout uses field one for the payload. If a box also
owns a loan-bearing allocator, field one tracks that allocator and
field two tracks the payload. These paths describe ownership
independently of the machine layout.

[`after_move`](../Rust/Proofs/BorrowSafety/Initialization.lean) applies to any function
satisfying `BorrowSafe` and any corresponding source path. After a move of
the entire local, the next value access, if any, must initialize the
entire local. This also applies when a `Drop` consumes the owner. The proof
accounts for intervening storage boundaries and all loan ends the witness
could insert between accesses.

[BoxLifetime](../tests/rust/BoxLifetime.lean.in) extracts `keep` from
[owned.rs](../tests/rust/owned.rs) as a one-function crate. The return
type is `Box<&mut u8>`. The allocation routes the reference from the
argument into the owned payload. The proof supplies the last-use move
that rustc emits as a copy. It proves coverage with the input lifetime
bound and rules out every witness when the bound is removed.
Forming `&raw const *p` transports a pointer value. Independent raw
dereferences retain the pointer crossing in the access path. An ordinary
raw pointer has no reference slot that could justify the access as a Rust
loan. A borrowed box whose header read can be bypassed still fails the
owner check.

[BoxChain](../tests/rust/BoxChain.lean.in) proves coverage for the
recursive list constructor `push`. The projection visits the finite
type graph to check that no payload contains a borrowed reference.
Reaching a cycle cannot hide a reference in another field. The example
also tests rejection when a field after the recursive edge contains a
reference.

[TreeBorrow](../tests/rust/TreeBorrow.lean.in) proves coverage for
`pack` in [tree.rs](../tests/rust/tree.rs). It moves a tree into a box.
The supported recursive shape has two variants, a shared reference to
a scalar and a nonempty product of boxed subtrees. Each
box summarizes its leaves with one shared origin. The transfer links
**every** possible source to that destination. `CanRoute` requires the
same loan dependencies, root parameter and region before choosing a
representative. The general [`first_route` theorem](../Rust/Proofs/BorrowSafety/Routes.lean)
recovers this obligation from any successful witness at the beginning
of the function. Changing only the last branch's region rules out every
witness in `conflicting_regions`. Recursive traversal by `sum` is an
execution test.

For [exclusive leaves](rust-coverage.md#moving-recursive-owners), each
boxed subtree owns a family of paths for each reference declaration. Moving a family
preserves every suffix and consumes its old binding. The
[Lean proofs](../tests/Checks/RustExclusiveTree.lean) cover the original
tree identity function, both constructors, packing into a new box and a
linked list with the reference field after the recursive edge. The
[whole transfer proof](rust-coverage.md#a-finite-proof-for-whole-transfers)
also covers mutually recursive enums and a list with two region bounds.

**Unrestricted coverage is still unproved.** Limits include
[raw access to an opaque recursive box payload](rust-coverage.md#scope),
the exporter's domain, arbitrary raw pointer aliases and
[pinning across calls](#post-transform-async-bodies). Source moves,
permissions, regions and call contracts still need justification.
Deriving Rattle's `Checker.Safe` additionally needs a resource proof.

##### Per-local coverage

[`PerLocalCoverage`](../Rust/Logic/BorrowSafety/Analysis/LocalCoverage.lean) fixes
lowering, source descriptions and permissions. Every accepted function
must translate and satisfy `Places.BorrowSafe` at every translated local,
including temporaries. This allows a separate description for each local.
Function-wide `Rust.BorrowSafe` requires a single graph that also accounts
for references moving between locals.

Rust 1.100.1 accepts both of these functions with unsafe code forbidden.

```rust
pub fn discard<T>(_value: T) {}
pub fn discard_pair<T>(_value: (T, T)) {}
```

Both bodies have a `Drop` terminator. For [`discard`](../tests/rust/discard.rs),
the adapter supplies a [drop witness parameter](#using-rattles-typed-body-lowering).
For [`discard_pair`](../tests/rust/discard_pair.rs), the adapter invokes
the same witness on the two fields in declaration order. The
[comparison driver](../tools/check_rust_mir.py) checks fresh MIR against
both Lean inputs. The kernel checks both translations and
[`discard_pair_safe`](../tests/Checks/RustCoverage.lean) proves
`Rust.BorrowSafe` for the tuple. The original MIR consumes one argument.
It needs neither a mutable binding nor a `Copy` bound. The separate
[execution tests](../tests/rust/TypedShapes.lean.in) distinguish the two
field orders by their observable outcomes. Compiler acceptance, the
structured MIR import and the supplied implementation of drop remain
external inputs.

[The per-local theorem](../Rust/Proofs/Coverage/Local.lean) fixes any acceptance
predicate, lowering, descriptions and permissions. `per_local_coverage_iff`
proves that `PerLocalCoverage` holds **if and only if** all three conditions hold.

1. Lowering succeeds on every accepted input.
2. Each translated local has at least one described trace.
3. On every such trace, the local starts initialized or follows the first
   assignment rule. Subsequent events have the required permissions and
   contain no [conflicting pair](../Rust/Logic/BorrowSafety/Analysis/Conflicts.lean).

The conflict test examines an earlier move or loan, the intervening
events that could clear it, and a later incompatible access. For example,
a shared loan of a pair blocks a write to a field until the loan ends.
[`trace_characterization`](../Rust/Proofs/Coverage/Local.lean) proves that
checking only places named by events up to the later access suffices,
even though the state specification ranges over all projection paths.

Use `per_local_coverage_of_traces` to prove the forward guarantee from total
lowering and `SourceTraces`. The [`copy_coverage` proof](../tests/Checks/RustCoverage.lean)
allows any number of copies from one `Copy` argument and an assignment
and move of the result. The [compiler test](../tests/rust/Borrow.lean.in)
instantiates it on `pair<T: Copy>`. For `split`, `raw_copy_refutes` proves
that taking the optimized copies of mutable references literally fails
coverage even though the function translates. Recording the original
moves gives a proof on the same body.

The compiler interface must still account for every relevant path and
access. The theorem checks the supplied descriptions and cannot establish
their fidelity to the source by itself.

The [assignment projection](../Rust/Translation/Projection/Access.lean) reads typed
MIR operands, product fields and reference dereferences. A normal
reference reborrow is a `Ref` on a place containing `Deref`. Statement
positions supply loan keys. Outside the [supported loan chains](#nested-field-reborrows),
the caller supplies loan ends. [Two-phase activation][two-phase] comes
from a unique first call use of a marked reservation or an explicit source fact.
The function-wide projection accepts `BorrowInfo.activations` pairs
of a one-based statement key and the activating call block. It checks
the mutable receiver and the call operand. The shared reservation spans
argument evaluation, then activation occurs once before the normal and
cleanup edges split. The [tests](../tests/Checks/RustRoutes.lean) cover
both explicit two-phase MIR and recovery from an erased borrow kind.
For the same linked caller, `Receiver.two_phase_safe` constructs one
witness through the call and `Receiver.immediate_rejected` rules out
every witness when the loan starts exclusively. The general theorem
[`read_during_exclusive`](../Rust/Proofs/BorrowSafety/Overlap.lean) covers an entry
loan, a read of that place into a different temporary and a transfer
that moves the loan's child. An early loan end makes the child invalid.
Keeping the loan live prevents the argument read.

`pending_loan` rules out using an alias carrying a reserved key.
When the first use cannot be recovered from the runtime body, the
compiler or caller supplies the activation point.
The runtime body always uses the original mutable borrow.

In the [`replace(x, *x)` fixture](../tests/rust/borrow.rs), Rust 1.100.1
erases the entire receiver temporary. Its optimized MIR first reads
`*x`, then passes `copy x` and the saved byte to `mem::replace`.
There is no reservation site to annotate. Since this is the last use of
`x`, the [isolated function proof](../tests/Checks/RustRoutes.lean)
can consume the mutable reference at the call. `Replace.covered`
establishes coverage with that source fact. `Replace.literal_copy`
refutes it if `copy x` is read literally. The comparison instantiates
both proofs on fresh compiler output. Neither proof reconstructs the
erased reservation from the optimized body.

The [`replace_counter` fixture](../tests/rust/typing.rs) redirects a
counter slot to a new counter with `std::mem::replace`. Its arguments
are `slot: &mut &'a mut u32` and `next: &'a mut u32`. The function
returns the old reference and leaves `next` in the slot.
The [Lean test](../tests/rust/Replace.lean.in) supplies both final moves
and the regions erased by rustc. The open call takes
[`CallSummary.replace`](../Rust/Translation/Projection/Routes.lean) at
the compiler's callee ID. The linked primitive produces the same route.

The result link reads the old origin behind `slot`. In the same step,
[`CanInstall`](../Rust/Logic/BorrowSafety/Routes.lean) checks that `next`
satisfies the cell's inner lifetime and has a single exclusive destination.
`CounterExchange.borrow_safe` proves `BorrowSafe` for the linked body.
The negative controls omit a required lifetime bound on either side,
copy the exclusive input or claim it as both the replacement and the
result. Rust 1.100.1 requires `'b: 'a` if only the incoming reference
changes to `'b`, and `'a: 'b` if only the result changes to `'b`.
Returning `next` after installing it produces E0499.
The [typing proof](rust-compatibility.md#replacing-a-reference)
checks the load and store separately from these static requirements.

For [reference-cell swaps](../tests/rust/Swap.lean.in), the linked
`mem::swap` contract exchanges two origins in one transfer. The borrow
projection restores two exclusive loans when the operands are copies of
mutable receivers. It can reuse adjacent pointer temporaries for a nested
swap. The original MIR still determines execution. The post-swap read
in `exchange_read` borrows through the left cell but returns a reference
rooted in the right input. Removing the second write leaves an exclusive
reference in two places and fails `CanRoute`. The corresponding
[entry proof](rust-compatibility.md#exchanging-references) for
`exchange_handles` tracks the exact pointers through both loads and stores.

For other calls, `BorrowInfo.callReborrows` names a block and an
argument whose implicit reborrow was erased to a copy of a mutable
reference. The [projection](../Rust/Translation/Projection/Reborrow.lean)
restores a temporary loan and moves the child into the call. It rejects
duplicate sites, absent arguments and operands of the wrong shape.
The [`revisit` proof](../tests/rust/Effects.lean.in) uses the same
receiver twice. It ends the first loan before the second call, which
reads the installed value and puts the original one back. Both loan
keys and event offsets refer to the expanded access graph. Execution
still uses the original typed body.

A per-local projection also rejects dynamic indices because
the index read may touch another local. The function-wide projection
records both accesses. A missing projection means the extractor lacks evidence. It says nothing about whether
rustc accepts the program.

The proofs start at function entry with no outstanding local loans.
General Rust support still needs original move and borrow information,
region bounds, storage reuse, general drop glue and proofs of contracts
linking reference arguments to returned aliases. The examples supply their own invariants
and resource contracts. An early loan end could hide a real conflict.

#### Observed differences with Rust 1.100.1

The [compiler fixtures](../tests/rust/borrow.rs) and
[Lean examples](../tests/Checks/RustPlaces.lean) isolate several differences.
The [branch proofs](../tests/Checks/RustEntry.lean) check every local
on both paths of `choose` and `select` against fresh compiler output.

| Case | What rustc does | What the comparison needs |
|---|---|---|
| `discard<T>` drops its argument | Accepts the empty body and emits `Drop`. | `Rust.translate` emits a call that requires a drop witness. |
| `discard_pair<T>` drops a tuple | Accepts the empty body and emits `Drop`. | The projection consumes one tuple and the generated glue calls the witness twice. |
| `peel` reads a nested reference | Accepts the read. A write through `&&mut bool` gives E0594. | [Every dereference](../tests/Checks/RustComponents.lean) on the write path needs exclusivity. |
| `ref_array`, `wrap_ref`, `no_ref` and `ok_ref` construct aggregates | Accepts the shared inputs and the empty variant. | Return checks cover every live element or payload. An inactive variant carries no reference. |
| `choose<T: Copy>` initializes an immutable binding in each arm | Accepts both assignments. Omitting one gives E0381. Assigning again after the join gives E0384. | Both paths establish initialization, including the return slot and dispatch register. Lean derives [`Checker.Safe`](#the-dispatch-loop). |
| `last_child` reads a child and then writes through its parent | Accepts that order. Reversing it gives E0506. | [Last use across locals](#last-use-across-locals) distinguishes the two orders. The machine can safely execute both with full byte ownership. |
| `nested_field` reborrows a mutable field as shared | Accepts the parent write after the shared read. Reversing them gives E0506. | The [outer loan](#nested-field-reborrows) remains live through the child's last use. Both orders satisfy `Checker.Safe` under the same ownership contract. |
| `branch_child` reads a child or writes through the owner | Accepts both arms. Reading the child after the write gives E0506. | [Path-specific ends](#branches-and-returned-references) keep the loan live only through the last child use on that path. |
| `as_shared` and `return_field` return reborrows | Accepts both. Returning a reference to a local Boolean gives E0515. | A returned loan must remain rooted in a reference input. Field projection changes the address covered by the returned permission. |
| `select` reborrows field 0 or 1, then field 2 | Accepts field 2. Substituting field 0 gives E0499. | The join retains both possible loans. The proof supplies source moves at three final uses of `&mut` temporaries that optimized MIR records as copies. |
| `split` returns two mutable field references | Accepts disjoint fields. Borrowing the same one twice gives E0499. Optimized MIR uses `copy` on both `&mut` temporaries. | The [coverage proof](../tests/rust/Borrow.lean.in) checks the emitted shape and uses source moves for the final uses. Reading optimized `copy` as a source `Copy` obligation would reject this safe function. |
| `forward_ref` calls `echo_ref` | Accepts the returned shared argument. | [The call proof](../tests/Checks/RustRoutes.lean) uses an instantiated lifetime bound and the argument-to-result mapping. |
| `swap_fields<T>` moves two fields | Accepts distinct fields without `T: Copy`. Reusing the moved field gives E0382. | The unaffected sibling stays available after a move. |
| Two successive `&mut *x` reborrows | Accepts the second after the first's last use. Overlap gives E0499. Both borrows disappear in the accepted runtime MIR. | The source supplies the loan end between reborrows. |
| `rebind` reassigns a reference with a live reborrow | Accepts a loan of the new referent. Skipping the reassignment gives E0499. | A shallow write to the binding replaces the path to its old referent. The original loan can remain live. |
| `replace(x, *x)` and `replace(&mut *x, *x)` | Accepts the implicit reborrow. The explicit borrow gives E0503. | The implicit borrow permits a read during reservation. The explicit borrow takes effect immediately. |
| `&mut pair.0` on an immutable owned tuple | Rejects with E0596. | The field passes the loan guard. `BorrowSafe` also requires mutability. |
| `conditional` tests the same boolean twice | Rejects with E0506. The analysis allows a path from a write to a later use of the shared reference. | Each feasible branch can satisfy the access rules with precise loan ends. A description including the conflicting path fails. A proof of the branch correlation would be a separate obligation. |

### Why the original MIR matters

In the [compiler fixture](../tests/rust/borrow.rs), `pair<T: Copy>(x: T)`
returns `(x, x)` using two copies. Without the bound, rustc rejects the
second use with E0382. The [Lean example](../tests/Checks/RustBorrow.lean)
constructs the double move explicitly because rustc emits no MIR for that
rejected function. The converter lowers both blocks to exactly the same
Rattle body. The theorem `cannot_reflect` proves that a predicate on the
body alone which accepts this result cannot enforce the move rule for
every possible source. Keeping access evidence separate preserves the
distinction without changing execution.

An execution theorem would instead relate Rattle's behavior to a Rust
memory model. The pinned lean-miri project has [allocations and
provenance][miri-memory] and [Tree Borrows][trees] for dynamic aliasing.
Its [status report][miri-status] describes partial coverage. This project
uses only its MIR syntax. A general implication from Rattle's absence of
machine faults to Rust memory safety would need additional ownership
invariants. Rattle's [guarantees][guarantees] explicitly mention freed
heap objects as a case where its logic rules out more than MIR execution.

[body]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/body/README.md
[typing]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/typing/README.md
[checker]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/checker/README.md
[invariant]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/checker/src/Invariant.antt#L179-L184
[two-phase]: https://rustc-dev-guide.rust-lang.org/borrow-check/two-phase-borrows.html
[loans]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/typing/src/Loans.antt
[guarantees]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/guarantees/README.md
[miri-memory]: https://github.com/proofs-rs/lean-miri/tree/c8daa2150f9c759efad29741c92e5c53f18e31fd/Miri/Memory
[trees]: https://github.com/proofs-rs/lean-miri/tree/c8daa2150f9c759efad29741c92e5c53f18e31fd/Miri/TreeBorrows
[miri-status]: https://github.com/proofs-rs/lean-miri/blob/c8daa2150f9c759efad29741c92e5c53f18e31fd/STATUS.md
[borrow]: https://rustc-dev-guide.rust-lang.org/borrow-check.html
[passes]: https://rustc-dev-guide.rust-lang.org/mir/passes.html
[machine]: ../Rattle/Logic/Semantics/Machine/Machine.lean

## Try it

Follow the [installation steps](#structured-mir-import) first. The
comparison drivers also need Python 3. Run the checks and export a
complete crate from the project root.

```sh
make rust-check
build/mir-export/debug/mir-export tests/rust/core.rs -Coverflow-checks=yes > build/full.json
```

Save this as `build/Explore.lean` and run `lake env lean build/Explore.lean`.

```lean
import Rust
import Rust.Tools.Import

def input : Rust.MIR.Crate := rust_crate% "full.json" 1001
#eval input.map (·.name)
#eval do
  let mir ← Rust.translate input
  mir.interpret "last_use" 3000 [.int .u8 (.pos 21)]
```

In [`last_use`](../tests/rust/core.rs), `choose` returns a mutable reference
to one of two fields. For 21 it picks the first. The caller increments 21
to 22 through the reference, halves that field through its owner, and adds
7 to return 18. The selected address flows through an ordinary call.
The machine executes a store through that address and then an update through
the owner. A safety proof must justify why the owner can be used again after
the last use of the mutable reference. There is no runtime end-of-loan step.

## Using Rattle's typed-body lowering

`Rust.translate` is an alias for `Rust.TypedBody.translate`. Use
`Rust.TypedBody.ofCrate` to inspect the input to lowering.
`Rust.TypedBody.translateWithBodies` returns the linked MIR and that same
typed module together. The [path proofs](../tests/Checks/RustEntry.lean)
read the dispatch register recorded for each function in the module.

```lean
import Rust

def typed (input : Rust.MIR.Crate) : Except String Rust.TypedBody.Module :=
  Rust.TypedBody.ofCrate input

def lowerViaBodies (input : Rust.MIR.Crate) : Except String Rattle.MIR :=
  Rust.translate input
```

| Stage | Result |
|---|---|
| [Rust adapter](../Rust/Translation/Emit/TypedBody.lean) · `ofCrate` | One [typed function][typed-syntax] per Rust runtime MIR body in source order, followed by internal unwind entries, specialized glue methods and closure adapters. |
| [Rattle lowering](../Rattle/Compiler/Body/Lowering.lean) · `Module.lower` | `Rattle.Typed.lower_function` maps each function to an optional `Rattle.Language.Function`. A failed lowering stays visible as `none`. |
| [Linking](../Rust/Translation/Link.lean) · `TypedBody.assemble` | Reject missing or failed functions, link the range helper, layouts, slice declarations, glue implementations and statics, then check IDs. |

For example, the typed body for `identity<T>` moves variable 0 into
variable 1 and returns a move of variable 1. Rattle lowers both moves to
`copy`. It reserves eight scratch locals even here. The
[identity proof](../tests/Checks/Rust.lean) specializes a lemma about
arbitrary scratch locals to the exact list emitted by Rattle. Coverage
proofs also include the scratch locals. An empty trace for a scratch
local is specific to a body that leaves it unused.

The [`nested` fixture](../tests/rust/core.rs) reads `pair.0.1`. Rattle can
extract one field directly from a local. A second selection on that field
fails in `select`. The adapter conservatively puts aggregates containing
other aggregates, arrays or slice references on the stack, even when
a particular use needs only one field.

For [`discard<T>`](../tests/rust/discard.rs), the adapter moves the
argument into a stack slot and emits `B.drop` with an additional
generic witness. Rattle takes the address of that slot and calls method
zero on the witness. This represents **drop glue**, including the case
where dropping a type does nothing. It does not require a Rust source
bound `T: Drop`. The [test implementation](../tests/rust/TypedDrop.lean.in)
reads the value through the pointer and aborts on one input, so removing
the call or releasing storage early would fail the test.

The caller supplies the witness implementation.
[`requirements`](../Rust/Translation/Emit/Signatures.lean) and
[`dropCode`](../Rust/Translation/Emit/Drops.lean) use the same ownership
edges. The former visits each reachable type once, even in a recursive
type graph. Each distinct generic parameter that may need dropping gets
one witness. The generated code visits fields in order, loops over array
elements and switches on the active enum tag. It can start at a projected
place. Primitive values and references need no calls. The [fixtures](../tests/rust/drop_shapes.rs)
exercise tuples, arrays, `Option` and `Result`.

For a direct generic call, `signatures` propagates requirements from
callee to caller before lowering any body. Each changing round adds at
least one function and type parameter pair. This gives a finite bound
even for recursive calls. In the fixture, `relay_again<T>` forwards a
witness via `relay_pair<T>` to `discard_pair<T>`. Only the last function
contains a MIR `Drop`. For a substitution such as `discard::<u8>` or
`discard::<(T,T)>`, the adapter generates an implementation in the
caller's generic context. It shares one pair of typed methods per
caller and substituted type. The [tests](../tests/rust/TypedPatterns.lean.in)
exercise a trivial destructor and both field positions in a pair.

### Panic propagation and cleanup

The [adapter](../Rust/Translation/Emit/Unwind.lean) identifies local calls
that can unwind into a handler and follows propagating calls transitively.
Each affected callee gets a second typed entry returning an ordinary
`Option<R>`. `Some` carries the normal result. `None` carries a panic.
Only a successful call writes its destination. Public entry points keep
their original IDs and result types. An uncaught panic at the boundary
becomes Rattle's `user_abort`. Rattle faults and aborts remain terminal.

A reified function can pass through multiple calls before reaching a
cleanup edge. Every translated `fn` pointer therefore targets the
`Option<R>` entry, including pointers supplied by an external caller.
Reification passes any required type and drop witnesses. The indirect
call inspects the result before writing its destination. For a closure
with no captures, a generated typed body supplies a borrowed empty
environment and forwards the arguments to its reporting entry. The
[cleanup tests](../tests/rust/TypedUnwind.lean.in) distinguish an early
abort from reaching the caller's destructor through both pointer forms.

A generic drop witness has two methods under the Rust adapter's convention.
Slot zero is ordinary Rattle glue taking a pointer and returning unit.
Slot one takes the same pointer and returns a Boolean indicating a Rust
panic. A caller uses the second method when a handler, another field or
an enclosing Rust call needs to observe the panic. Structural glue
continues through remaining fields after the first panic. A second panic
during cleanup aborts. An external witness must implement both methods
consistently wherever both are used. This convention is a trusted Rust
interface. Rattle's semantics and existing drop instruction are unchanged.

The [cleanup checks](../tests/rust/TypedUnwind.lean.in) deliberately fault
in a destructor to make a skipped call observable. They include a panic
propagating across two calls, an assertion with a handler and a call
without a normal successor. The [aggregate checks](../tests/rust/TypedShapes.lean.in)
distinguish continuing after one panic from aborting on a second.
The exporter identifies local destructors through the `Drop` language
item and rustc's ADT definitions. The adapter calls the translated
`drop(&mut self)` before visiting the fields. Its internal entry reports
panics so field cleanup and deallocation can run. The comparison exercises
a guard that mutates a borrowed counter on the stack, inside a box and
through a generic function.

For [`Watch<'a, T: Price>`](../tests/rust/dispatch.rs), the destructor
itself calls a trait method. `dropArgs` records the actual type arguments
and witnesses at each instantiation. Glue forwards them to the
destructor's internal entry, including any extra drop witnesses required
by its body. The field walk still uses the instantiated field types.
The compiler supplies the generic parameters and bounds on `Drop::Watch`.
[Bindings](../tests/rust/dispatch.json) give `Price` its external ID. Formatted panic
arguments, panic payloads, hooks, `catch_unwind`, external methods
without a required unwind contract and async drop remain unsupported.

### Manual audit

**Both translation and lowering are trusted.** A proof about the resulting
MIR applies to the Rust source only if both stages and the input data are
faithful. Review them independently. A comparison against upstream shares
the Rust adapter, so it cannot detect a shared translation error.

1. Compare rustc's runtime MIR with the [exporter](../tools/mir-export/src/main.rs),
   [decoder](../Rust/Translation/Import/Codec.lean), external bindings and
   [`Rust.TypedBody.ofCrate`](../Rust/Translation/Emit/TypedBody.lean).
   Use the [emitter guide](rust-layout.md#typed-body-emission) to trace each
   operation. Check each imported body against the library contract at
   its actual instantiation. Check that
   local implementations belong to the intended traits, including
   `Drop` and `Future`. Verify method order and receiver substitutions
   against the original Rust declarations. Check that saved fields
   match each suspension state. Check slot renumbering,
   generic and method binders, stack homes, evaluation order, and every
   edge of the dispatch loop. Check unsupported cleanup and drop forms
   return errors. Inspect [storage planning](../Rust/Translation/Emit/Storage.lean),
   [aggregate tags](../Rust/Translation/Emit/Types.lean) and
   [casts](../Rust/Translation/Emit/Assignments.lean). Review the
   [linker](../Rust/Translation/Link.lean) for ID allocation and
   declarations. The linker allocates IDs in increasing order. Comparing
   adjacent IDs across functions and declarations checks uniqueness in
   linear time and reduces in kernel proofs. The dump tool also runs Rattle's
   hash-map check, `MIR.checkIds`.
2. Compare the Lean port with the [pinned AnTT sources][typed-specs].
   Follow the table below. Cross-check [`languageItems`](../Rust/Translation/Emit/Types.lean)
   with the [reference configuration](../tools/verify/Typed.antt) and the linked
   declarations. The ID for `inputs` comes from `base/specs/Item.antt`.
3. Check the assumptions at the boundary. The adapter uses placeholder
   sites, inferred lifetimes, mutable unpinned declarations and empty
   `must_move` and `flagged` lists. It relies on rustc's explicit runtime
   control flow for conditional drops. It does not invoke Rattle's
   `known` admission check or supply evidence for `BorrowSafe` or
   `Checker.Safe`.

| AnTT file | Lean port | What to check |
|---|---|---|
| `Types.antt`, `Syntax.antt` | [Syntax](../Rattle/Compiler/Body/Syntax.lean) | Fields and constructor order for the types used by function lowering. A projected place records its resulting type. |
| `Erasure.antt` | [Erasure](../Rattle/Compiler/Body/Erasure.lean) | Remove marker arguments, intern erased terms in first-use order and offset associated parts. Lowering caches the full index map. Only the `in_mir` prefix contributes to MIR generics. |
| `Moves.antt` | [Moves](../Rattle/Compiler/Body/Moves.lean) | Check which subplaces change fullness on a write, take, unpack or owning borrow. Elements never match, and packed fields start empty. |
| `Intrinsics.antt` | [Intrinsics](../Rattle/Compiler/Body/Intrinsics.lean) | Check arity, modes, atomic restrictions and lane operations. The Lean byte reader checks capacity before allocating the list of shuffle indices. |
| [`Lowering.antt`][typed-lowering] | [Lowering](../Rattle/Compiler/Body/Lowering.lean) | Compare `locate`, `lower_rvalue`, `lower_statement` and `lower_body`. Check slice bounds, pointer provenance, flag order, method dispatch, drop calls, nested storage and the scratch locals. |

The port includes `Convention` and its hooks for frame storage, notes,
returns and suspension. `lower_function` uses `plain`, which rejects
frame storage and `await`. The [async example](#post-transform-async-bodies)
uses a state machine already emitted by rustc. Rattle coroutine construction
in `Coroutines.antt` remains separate work. The port supports more
operations than the Rust adapter currently emits.

### Running the checks

[`make rust-check`](#try-it) runs the proofs and execution checks with
the pinned Rust toolchain. The command works without AnTT or a Rattle
checkout. `make rust-typed-check` runs the same suite.

The suite runs 374 native comparisons in each overflow mode, lowers all 29
functions from [`borrow.rs`](../tests/rust/borrow.rs), runs
[selected cases](../tests/rust/TypedBorrow.lean.in) and exercises the
generic and aggregate drops above. It also checks [cleanup](../tests/rust/unwind.rs),
[array and slice patterns](../tests/rust/patterns.rs),
[scalar promotion](../tests/rust/promoted.rs), [memory and function pointers](../tests/rust/memory.rs),
[nominal types](../tests/rust/records.rs) and [polling](../tests/rust/async.rs).
A [second native driver](../tests/rust/CompareExtended.rs) compares 872
additional results with overflow checks enabled. These exercise library
calls, [inlined vector reads](#inlined-library-code), owned values, a
consuming closure, local trait implementations,
generic destructors, recursive trees, suspension, cancellation, floating
point, character conversion, strings, promoted arrays and pointer offsets.
The synthetic [runtime cases](../tests/rust/ScopeBodies.lean.in) and
[borrowed vector probe](../tests/rust/VectorProbe.lean.in) are Lean
fixtures. They test the adapter separately from rustc capture.
`lake test` also runs [focused lowering tests](../tests/Checks/Lowering.lean)
including the associated-type examples from upstream `Erased.antt`.

For a second check, use the [pinned checkout and AnTT setup](rattle-verification.md#running-the-checks).
The optional printer command uses `build/full.json` from [Try it](#try-it).

```sh
export RATTLE_ROOT=../rattle
export ANTT="$(command -v antt)"
make rust-typed-reference
python3 tools/verify/typed.py build/full.json --body > build/Bodies.antt
```

The [optional printer](../Rust/Tools/AnTT.lean) takes the typed module
from `Rust.TypedBody.ofCrate` and writes the functions as AnTT constructor
expressions. The [driver](../tools/verify/typed.py)
mounts the pinned modules in a temporary project, omitting unused child
module declarations in `Types.antt`. It checks the input with AnTT,
normalizes [`lower_function`][typed-lowering] and checks the imported MIR
against the AnTT constructor tokens and grouping. It compares the complete
Lean and AnTT results before linking, including code that never executes
in these fixtures. The comparison covers these inputs only. The separate
`make audit` covers the [Logic inventory](logic-audit.md), execution equations
and selected safety interfaces. It excludes the compiler port.

[typed-specs]: https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/body/specs
[typed-syntax]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/body/specs/Syntax.antt
[typed-lowering]: https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/body/specs/Lowering.antt

## Lowering rules

| rustc MIR | Rattle MIR |
|---|---|
| Arguments `_1` onward and result `_0` | Parameters from zero, then a local for the result |
| `move` and `copy` | Read the operand. Validity of later uses is a source obligation. |
| Borrow, dereference, projected write | `with_storage` for addressable locals, `address_of`, `load`, `store`, `field_of` |
| `Repeat` and constant patterns | Use the repeat intrinsic. Check the pattern bound and compute a from-end index from the array length or slice metadata. |
| Thread-local data | `thread_local` obtains the current thread’s block. Construct nonzero and aggregate values once per thread. |
| Promoted data | `borrow_static` refers to read-only data. Rust constructors, lists and repeats use Rattle aggregate and repeat constants. |
| `char`, byte strings and `&str` | Use a Unicode scalar in a `u32`, an immutable byte array or a slice of UTF-8 bytes. `str::len` reads the byte length and `as_bytes` preserves the shared origin. |
| `f32` and `f64` | Use Rattle's IEEE formats, comparisons and arithmetic. Integer conversions use rounding or saturation. A change of float width rounds through `maybe_nan` and chooses bits once. |
| Array or slice indexing | `element_of` for arrays. A slice carries a data pointer and a length. Indexing uses `further` after rustc's bounds check. |
| Array ranges and slice patterns | Check array endpoints or subtract the pattern width from the slice length. Offset the start pointer by the prefix size, including an empty range at the end. A fixed-size range supports reads, moves, stores, drops and further projections. The borrow projection conservatively covers the whole sequence. |
| Thin raw pointers | Address formation, reads and writes use ordinary Rattle places. Integer exposure and recovery use casts. A compiler address check uses `addr` without exposing provenance. Wrapping pointer methods use `offset` on signed byte counts. `with_addr` keeps the original provenance. |
| Raw slice pointers | Use a pair of a nullable data pointer and a `usize` length. A pointer to an array stays thin. Unsizing adds the array length, and casting to a thin pointer selects the data word. `PtrMetadata` and raw slice `len` can read the length without reading the data. |
| Three-way comparison | MIR `Cmp` and scalar `Ord::cmp` produce `Ordering`. Its Rattle layout uses a signed byte tag, mapping the logical variants to −1, 0 and 1. |
| Sized `Box<T>` | Allocate with `map_pages`, store the value, run payload glue and release with `unmap_pages` at its drop site. Allocation failure aborts. |
| Size and alignment | Use Rattle's layout for the type argument to `size_of` and `align_of`. The `_val` forms evaluate the shared reference once. Slices multiply the element size by their length and use the element alignment. Strings use byte slices. For trait objects use `size_from` and `align_from` on the table pointer. |
| Byte order | Integer and floating-point conversions to and from byte arrays use `reread` for native and little-endian order. Big-endian conversions swap the integer bits. Integer `to_be` and `from_be` also swap bytes. |
| Slice references and in-place destruction | `slice::from_raw_parts` and its mutable counterpart pair a data pointer with a length. `ptr::drop_in_place` runs ordinary MIR drop glue at the pointed-to place. A slice uses a forward loop over the live elements. The caller retains responsibility for the allocation. |
| Unaligned access | `read_unaligned` and `write_unaligned` use Rattle’s unaligned load and store. The destination of a write is overwritten without running its destructor. |
| Pointer differences | Subtract addresses without exposing provenance. For element counts divide by the element size, taking the panic edge on a zero size. Byte distances ignore metadata. |
| Bulk transfers | `copy`, `copy_nonoverlapping` and `write_bytes` multiply the element count by Rattle’s `size_of<T>` and call its byte operations. Only `copy` permits overlap. |
| Exchange and replacement | `mem::swap` and `mem::replace` load the old values before storing replacements. No destructor runs in between. Both support projection for payloads without references and for a single reference with no borrowed components of its own. A reference-cell swap exchanges both origins simultaneously. |
| Function pointers | Reify a safe or unsafe local function item with `to_pointer` and use an indirect call. Borrow projection reads the callee before the arguments for scalar signatures. The [unwind convention](#panic-propagation-and-cleanup) also applies to captureless closures and generic function items. |
| Tuples, named products, enums, `Option<T>`, `Result<T, E>` | Parametric type definitions, `construct`, `extract`, `variant_of` |
| Basic block edges | A fresh `u32` local selects a `switch` arm in a `loop`. Jumps assign the next block number. Straight-line bodies need no dispatch. |
| Checked arithmetic and `assert` | A `wide` intrinsic produces a value and overflow flag. A failed assertion follows its unwind action. |
| Diverging calls and `!` | Use an empty enum and omit the normal successor. A spurious successful return reaches `unreachable`. |
| Generic calls and trait methods | Rattle type terms, witness arguments and method slots |
| Synchronous `Drop` | Run any declared local destructor. Invoke the glue witness on a type parameter. Traverse product fields, iterate over array elements and select the active payload of a sum. |
| Capturing `Fn`, `FnMut` and `FnOnce` | Store captures as fields. Pass the shared, mutable or by-value receiver and pass the tuple intact for a spread local or unpack it for separate argument locals. |
| `?` on `Option` and `Result` | `Try::branch` inspects the active variant. `Continue` carries the success payload and `Break` carries the residual. `FromResidual` returns `None` or `Err`. Error conversion supports identity and integer widening. |
| Half-open integer ranges | `into_iter` passes the range through. [`Range::next`](../Rust/Translation/Emit/Range.lean) compares and updates the bounds in ordinary Rattle MIR and returns an `Option`. |
| Local `Iterator` implementations | The blanket `IntoIterator` conversion returns the same value. Call `next` directly or through an iterator witness. |
| Lazy iteration with a closure | `map`, `filter` and `filter_map` own the iterator and callback as a pair. Their `next` bodies call the underlying iterator witness and the linked closure. |
| Owning array iteration | Retain the array and two indices. `next` and `next_back` move one element out of the live interval. Drop the remaining interval from front to back. |
| Borrowed arrays and slices | `iter`, `iter_mut` and `into_iter` store the remaining slice. `next` and `next_back` return an optional reference, decreasing the count only when nonempty. |
| Integer `From` | An exact numeric cast |
| Selected integer methods | Overflowing, wrapping and saturating arithmetic, wrapping shifts, byte swaps, bit reversal and counts use Rattle operators. |

The [owning array cases](../tests/rust/iterators.rs) cover empty and
single-element iterators, generic lengths, zero-sized items and a
loop that breaks early. Taking both ends leaves only the middle for
the iterator's destructor. The returned elements have separate owners.
Counters and panics make extra or missing drops observable.

The [borrowed iterator tests](../tests/rust/memory.rs) exercise mutation, switching
ends, an empty array and an array of units. Advancing by one element
uses its Rattle size and preserves pointer provenance. For a zero-sized
element only the remaining count changes. This representation supports
the public operations above. Accessing private iterator fields would
require the actual standard library layout.

For `Iterator` and `IntoIterator` bounds on arrays, shared and mutable
slices and integer ranges, [small MIR bodies](../Rust/Translation/Emit/Iterators.lean)
give each built-in operation a function ID. Each body calls the same
operation used at a direct call site. The [iterator exporter](../tools/mir-export/src/iterators.rs)
selects the helper and its arguments from the compiler's receiver type.
The blanket conversion of an iterator to itself forwards its `Item`
and `Iterator` witness. The [native cases](../tests/rust/iterators.rs)
exercise both the blanket conversion and forwarding through a second
generic function. Iterator representations remain private to these
operations.

For the [lazy adapters](../Rust/Translation/Emit/Iterators.lean) the
exporter links the callback by its closure definition and supplies the
single-method `Iterator` interface. `map` and
`filter_map` move the item into the callback. `filter` borrows the item
and drops it on rejection or if the predicate unwinds. A rejected item
or a `None` from `filter_map` resumes the loop. The [test
cases](../tests/rust/iterators.rs) check a captured counter, an early
break before a potential panic, a predicate that can panic, and a
mapped iterator passed through a generic bound. These bodies model
forward iteration with linked closure bodies. They omit specialized
folds, reverse iteration and function items as callbacks.

The [forward iterator bodies](../tools/rust/iter.rs) link as ordinary
generic MIR. `zip` and `chain` call `into_iter` once on their second
argument. If the right iterator of a zip is exhausted, cleanup drops
the unmatched left item. `skip`, `take` and `enumerate` carry a counter.
`flatten` retains both the outer iterator and the current inner iterator.
`flat_map` uses the same state with a lazy `map` as the outer iterator.
Dropping the cursor early drops both remaining states. `nth`, `last`
and `count` use the forward `next` method. Select these bodies with
`--model iter`.

These models target the default forward behavior. They assume iterator
counts fit in `usize` and omit overrides of the consuming methods,
backward traversal through adapters and specialization. Code that
observes the order or number of side effects specific to a specialized
library implementation can differ. The [comparisons](../tests/rust/iterators.rs)
include unequal input lengths, early exit with unconsumed owned elements
and flattening a sequence of empty and nonempty ranges.

The exporter reads float constants as scalar bits at the compiler's
precision, preserving signed zero. Bit casts use `bit_cast`. Arithmetic
uses Rattle's `any_nan` mode, so a native observation does not establish
equality of every possible NaN payload. The adapter relies on rustc for
valid character construction and UTF-8 validity. It assigns immutable
storage by local allocation ID and makes no promise about rustc's
deduplication of identical literals.

### Linking library bodies

Use `--library` to compile additional Rust source files in separate
sessions. The [client](../tests/rust/client.rs) calls standard library
functions whose bodies live outside the crate.

```sh
build/mir-export/debug/mir-export tests/rust/client.rs --bindings tests/rust/client.json --library tests/rust/library.rs > build/client.json
```

The [imports table](../tests/rust/client.json) maps compiler definition
paths to linked function names. A string binding forwards type and const
arguments from the call. The `monomorphic` binding for `Ord::min` selects
a replacement specialized to `u8`. The [call exporter](../tools/mir-export/src/calls.rs)
rejects imports that shadow local callees. Each library uses the same
pinned compiler and default code generation settings. The exporter
resolves symbols across sessions and rejects duplicate or missing bodies.
Audit the signature and bounds of each replacement at every instantiation.
Linked bodies use the same translation, cleanup and drop handling.

The [explicitly linked bodies](../tests/rust/library.rs) model `Option` operations
`unwrap`, `unwrap_or`, `take` and `as_ref`, `Result` operations `ok` and
`unwrap_or`, and `swap`, `replace`, `min`, `checked_add` and consuming `drop`.
Their contracts and bounds remain trusted. The models for `swap` and
`replace` assume `Copy` and the client uses them only at `u8`. Native
comparisons use the actual standard library, including discarded values
with observable destructors and panic on `None`.

Use `--model option` for the [shared `Option` and `Result` bodies](../tools/rust/option.rs)
or `--model views` for those bodies and [additional operations](../tools/rust/views.rs).
These include `as_mut`, `ok_or`, `replace`, `err`, variant tests and
borrowed results. Discarded payloads and unused defaults have normal
MIR drop and cleanup edges. Explicit imports still take precedence.

For slices, `get` and `get_mut` accept a `usize` or a half-open
`Range<usize>`. A failed lookup returns `None`. Direct range indexing
on arrays and slices instead panics for invalid bounds. `first`, `last`
and their mutable variants preserve the original allocation. `split_at`
and `split_at_mut` check the split index before constructing two views,
including empty views at either end. `copy_from_slice` checks equal
lengths and relies on rustc's `Copy` bound and valid disjoint borrows.
The [native comparisons](../tests/rust/views.rs) check updates through
both views, out-of-bounds failures and moving owned fallback values.

Without an explicit binding, calls to `std::mem::drop::<T>` and
`core::mem::drop::<T>` share a [generic MIR body](../Rust/Translation/MIR.lean)
that drops its parameter and returns unit. The comparison builds
`drop_value<T>` afresh and checks definitional equality after renaming
the function. Ordinary direct-call translation supplies drop glue and
propagates panics, including for tuples, boxes and erased receivers.
The [explicit drop tests](../tests/rust/owned.rs) check both field
destructors through their effects on distinct counters.

#### Inlined library code

Compiling the [vector inspection function](../tests/rust/vector.rs) with
optimization lets rustc 1.100.1 inline length, capacity and indexing.
The exporter reads the resulting field types and local declarations.
The adapter translates the field accesses, assumption, bounds assertion
and slice indexing. The optimized function also uses
[crossing storage lifetimes](#storage-boundaries-and-tail-calls).

```sh
build/mir-export/debug/mir-export tests/rust/vector.rs -O -Coverflow-checks=yes > build/vector.json
```

The [Lean probe](../tests/rust/VectorProbe.lean.in) supplies a borrowed two-byte
buffer with logical lengths zero through two. It models only the fields
needed for these reads. It uses a raw pointer for the non-null wrapper,
a word for capacity and unit for the zero-sized fields. The native test
uses a real vector with the same contents. The nine comparisons include
three bounds panics. They exercise neither ownership of the allocation
nor vector construction, growth or destruction.

#### Owning vectors

For non-inlined calls on `Vec<T>`, `--model vec` links the
[generic Rust bodies](../tools/rust/vec.rs). The [model bindings](../tools/mir-export/src/models.rs)
select the linked functions and their representations. The collection
fixture also uses `--model iter`. The [string model](../tools/rust/string.rs)
includes the vector bodies and uses `--model string` alone. The exporter
appends complete model crates compiled with overflow checks off.

The model owns a data pointer, a length and a capacity. Growth moves the
initialized prefix with a nonoverlapping transfer. Insertion and removal
use overlapping copies. A pop transfers ownership of the former last item.
Truncation shortens the live prefix before running slice drop glue. The
vector destructor installs a guard that releases the backing mapping even
if an element destructor panics. Only allocation and release need Rattle
page operations. The other bodies use ordinary MIR.

The [comparisons](../tests/rust/collections.rs) include growth, reserve,
shrink, indexed mutation, borrowed iteration, append, zero-sized elements,
capacity overflow, nested vectors and generic destructors. The growth
policy is specific to this comparison. Empty and zero-sized storage gets
a one-byte mapping. Its address, allocator behavior and private layouts
are outside the comparison. Repeated elements use a bitwise copy only
for primitives whose `Clone` has that behavior.

For `Vec<T>::into_iter`, the allocation transfers to the iterator.
It owns the half-open interval of elements between its two cursors.
`next` and `next_back` move out a single element. `as_slice` returns
a borrow of the interval that is still live. Destruction runs the
remaining slice's glue before releasing the original allocation.
The same linked methods serve as witnesses when a generic function
consumes a vector or borrows it through `IntoIterator`.

`Iterator::collect::<Vec<T>>` uses a generic loop with the input
iterator's `Item = T` binding. It preserves order and handles cleanup
through the ordinary call and drop edges. Specialized allocation reuse,
size hints and the exact capacity after collection are outside this model.

#### Owned strings

The [string library](../tools/rust/string.rs) stores valid UTF-8 in a
modeled `Vec<u8>`. `push` encodes a Unicode scalar and `pop` decodes
the final scalar. Range indexing and truncation check byte boundaries.
Conversion to a byte vector transfers ownership of the same buffer.
[The comparisons](../tests/rust/strings.rs) cover all four scalar widths,
the largest Unicode scalar, cloning, concatenation and invalid boundaries.
This does not supply arbitrary formatting, parsing or Unicode library code.

### Uninitialized storage and explicit destruction

The [memory cases](../tests/rust/memory.rs) use `MaybeUninit<T>` on
the stack and in a box. The translator uses Rattle's `maybe_uninit` type
and `reread` intrinsic. `write` stores a value without loading the old
bytes. Reading through `assume_init` requires initialized bytes valid
for `T`. `ManuallyDrop<T>` has the representation of `T`. Neither
wrapper runs implicit payload glue. Explicit destruction uses the
same in-place glue as ordinary Rust drops.

Rust 1.100.1 expands `vec![a, b, c]` into a box of uninitialized array
storage, a write through the value arm of the union and a call to
`box_assume_init_into_vec_unsafe`. That projection uses the original
address. The [linked body](../tools/rust/vec.rs) transfers the pointer
to the vector and records its initialized length. The comparison assumes
rustc supplied the correct initialization sequence. A raw box ownership
round trip also requires the original mapping, layout and a single owner.

### Named types and memory

The [type exporter](../tools/mir-export/src/types.rs) reads struct fields
and enum variants in declaration order and instantiates each field type
using the compiler's generic arguments. See [`records.rs`](../tests/rust/records.rs)
for examples. The adapter checks constructor arity, payload types and
field projections.
The adapter represents each nominal type with a Rattle type definition
parameterized by all its instantiated fields in declaration order.

For an enum with an explicit integer representation, the exporter reads
the tag type and discriminants from rustc, including implicit successors.
Rattle supports integer tags up to eight bytes wide.
The adapter checks width, range and uniqueness, supplies
Rattle’s layout with those tags and converts `variant_of` back to the
declared integer for MIR `Discriminant`. Constructors, payload projections
and drop glue continue to use variant indices. [The driver](../tests/rust/CompareExtended.rs)
checks a negative tag, an implicit successor, a gap and a payload
variant with a 16-bit tag.

#### Storage boundaries and tail calls

The [runtime MIR checks](../tests/Checks/RustTranslation.lean) exercise
storage markers in the Lean wire. The [storage pass](../Rust/Translation/Emit/Storage.lean)
computes the live slots at every block entry. Each distinct
stack of lexical allocations has one dispatch loop. `StorageLive` enters a nested
typed scope and `StorageDead` exits the inner loop and frees the slot.
Returning releases all remaining scopes. Two arms can enter the same
scope, and each visit allocates fresh storage. Following rustc's
`StatementKind::StorageLive` specification, a repeated live marker
first releases the old allocation. The static projection records a
deinitialization at that same statement. A dead marker for an already
dead slot has no effect on either projection.
`PlaceMention` computes the address without a load. Reading the saved
pointer after the scope ends faults.

When incoming edges disagree on live slots or their physical order, the
executable translation gives each reachable pair of block and incoming
stack a distinct dispatch label. It reuses labels on back edges. Only
the first visit keeps the source block number. The [runtime cases](../tests/rust/ScopeBodies.lean.in)
exercise a loop with an optional allocation and a join reached with
opposite storage orders. This can increase code size. The static projection
still needs a unique entry state so each marker has a single effect.

For crossing lifetimes the pass first tries private frame storage for
locals whose addresses cannot escape. Each live marker resets the bytes
to Rattle's uninitialized value. When two observable lifetimes still
cross, the pass records the older slot at each out-of-order release.
Removing those slots leaves a nested sequence on every path. The
remaining observable locals keep ordinary lexical storage.

Each recorded slot uses Rattle's existing `map_pages` and `unmap_pages`
operations with the exact type size. A fresh mapping is reset with a
`maybe_uninit` constant before any source access. Dead markers, restarts,
returns, tail transfers and propagated panics release the mapping.
Cleanup blocks in that frame can still access live locals. The
[execution cases](../tests/rust/ScopeBodies.lean.in) exercise these boundaries,
including a stale pointer read in the caller's cleanup. The
[static projection](../Rust/Translation/Emit/Storage.lean) still requires
nested observable releases.

This choice preserves independent lifetimes in the translation. It can
change allocation kind, alignment, addresses and allocation traffic.
Refusal records `map_refused` and aborts. The comparison assumes successful
allocation, sufficient page alignment and programs that do not rely on
distinguishing page mappings from stack storage.

The [function-wide projection](../Rust/Translation/Projection/Paths.lean) checks
each access against the live stack, including index temporaries and
cleanup edges. `PlaceMention` reads the pointers and indices needed for
address formation. `FakeRead` inspects a value without consuming it or
requiring Copy. Both require live storage. `StorageDead` can release
even an uninitialized or moved-out local. It checks outstanding loans
and clears component origins and variant information. A reborrow of
an external pointee can survive the end of the reference slot itself.
[`storage_end` and `after_storage`](../Rust/Proofs/BorrowSafety/Initialization.lean) establish
the loan and initialization conditions for every witness. In the
[linked examples](../tests/Checks/RustStorage.lean), a non-consuming read
followed by a move and release succeeds. Reallocating the same local
before the read without initializing it makes coverage impossible.
Permissions still belong to a local number, so a second initialization
after reuse needs write permission. The older per-register projection
rejects explicit scopes because they introduce extra dispatches.

For concrete enum layouts the translator uses Rattle's `erase_table` and
`shape_of` with the linked type declarations and the interpreter's x86-64
target. A discriminant change writes just the bytes in `shape.tag`, even
when the tag occupies a niche in a field. Selecting the untagged variant
evaluates the place without reading or changing the payload. The
[runtime tests](../tests/rust/ScopeBodies.lean.in) exercise partially initialized
fields, a nonzero niche offset and signed tags.

When a by-value type or length parameter leaves the layout unknown at
`SetDiscriminant`, the translator uses Rattle’s integer tag at offset
zero. It selects the smallest of `u8`, `u16` and `u32` holding all variant
indices. Explicit source representations take precedence. A single
variant needs no tag. This choice applies to the declaration throughout
the crate, including concrete callers. It can change the layout of other
instantiations that would otherwise use a niche. The
[generic fixture](../tests/rust/ScopeBodies.lean.in) sets and reads the tag between
field writes, then returns the value to a caller using a reference
payload. Neither the tag write nor the read decodes that reference.
The [pattern tests](../tests/rust/TypedPatterns.lean.in) separately check
that moving a generic array range drops just its excluded elements.

For a tail call, the static graph uses an ordinary call and a shared
synthetic return. The [route projection](../Rust/Translation/Projection/Routes.lean)
also requires every present reference argument, including each nested
component, to survive release of the caller’s frame. This applies even
when a call summary mentions no references in its result.
[`tail_argument`](../Rust/Proofs/BorrowSafety/Origins.lean) proves the external origin
condition. [`local_tail`](../Rust/Proofs/BorrowSafety/Overlap.lean) rules out borrowing
a local at entry and passing that borrow directly to the tail call,
regardless of where loan ends are inserted. The [linked caller proofs](../tests/Checks/RustRoutes.lean)
contrast this with forwarding an incoming reference to the same callee.

When the caller has stack storage the executable body
saves the callee and arguments in registers, exits every storage scope,
then invokes the callee and returns its result or panic status. The tests
pass a loaded value and a pointer to the same slot. Only dereferencing
the latter in the callee faults. The lowering gives no bound on call
stack space. For `RuntimeChecks` the type table must
contain a boolean type and a single `checks` entry with the compiler's
UB, contract and overflow settings in that order. The exporter reads
these from the rustc session. The [synthetic cases](../tests/rust/ScopeBodies.lean.in)
supply their settings directly.

The typed adapter handles both nondiverging MIR intrinsics. A false
`Assume` reaches Rattle’s unreachable operation. `CopyNonOverlapping`
shares the library lowering. Pointer validity, alignment, in-bounds
offsets and Rust layout assumptions remain obligations of unsafe callers.
Signed and unsigned forms of `offset_from` and `byte_offset_from` assume
Rust's allocation and divisibility requirements. Byte offsets and
`with_addr` on wide raw pointers preserve the metadata word.
[The tests](../tests/rust/memory.rs) include negative distances,
zero-sized elements with a cleanup edge, a raw slice and unaligned
stores into initialized memory.
A successful translation of a raw transfer or unchecked assumption supplies
no borrow contract. Reinterpretation uses Rattle’s layout and validity
rules. Bytewise layout equivalence to rustc is outside this comparison.

For `?`, the adapter represents `ControlFlow<B,C>` with the existing
two-variant layout in the order `Continue(C)`, `Break(B)`. The static
projection maps each input component to that path. On an early return
it marks success fields inactive and preserves the error's origins.
The [pinned example](../tests/rust/memory.rs) combines an optional
borrow with a fallible integer conversion. Custom `Try` and user-defined
`From` implementations need their own bodies.

A named static has one allocation across all linked functions.
The [initializer translator](../Rust/Translation/Emit/Initializers.lean)
builds a closed Rattle type environment for each value. It validates
variant, arity and field types for nested tuples, structs, enums, arrays
and scalar leaves. Plain statics use Rattle constants. Thread-local values
use the same traversal to emit typed constructors on first access.
The [constant exporter](../tools/mir-export/src/constants.rs) reads
single-block initializers with local temporaries, copies, moves and
storage markers. A pointer to a local static resolves through the
compiler allocation table, including inside another initializer.
The [record tests](../tests/rust/records.rs) compare two such pointers
and read nested fields through them. Linking checks that the type, initializer and
write permission agree. The [memory tests](../tests/rust/memory.rs)
compare two addresses of the same array and read a mutable static after
a write in another function. These tests use one thread. External
statics, arbitrary interior relocations and full const evaluation require
additional compiler information.

The [memory example](../tests/rust/memory.rs) uses thin and wide pointers,
a provenance round trip, a function pointer and Rust heap ownership.
The allocator model uses Rattle's mapping operations and the payload
size, with a one-byte minimum for a zero-sized payload.
`BoxDerefTransmute` views the stored pointer as the payload address.
The [checks](../tests/rust/TypedMemory.lean.in) cover explicit scalar drop,
ordinary return and an overflow cleanup. This omits allocator-specific
behavior.

Unsizing a boxed array to `Box<[T]>` preserves the data pointer and
adds the array length. The [slice tests](../tests/rust/owned.rs) cover
mutation, generic elements with destructors, empty arrays and arrays of
units. Drop traverses the elements in order, retaining the first panic.
It unmaps the allocation using the length times the element size, with
the same one-byte minimum as allocation.

For [recursive enums](../tests/rust/owned.rs), the exporter reserves
a thin box entry before visiting its payload and resolves the deferred
edge when the payload type is available. Size and alignment checks for
these types use Rattle layouts. Dropping a `Chain::Link` calls a generated
method on its boxed tail. The same method handles the next link, so
translation does not depend on list depth. The exporter rejects cycles
that require expanding a layout before interning it, and bounds the
depth and size of the type table.

### Post-transform async bodies

The [first fixture](../tests/rust/async.rs) exercises a successful poll,
overflow and polling after completion. The [suspending fixture](../tests/rust/suspend.rs)
polls a local `Future` that returns `Pending` once. It either resumes to
`Ready` or is cancelled by dropping the outer future. With input 255 the
child's destructor overflows even on cancellation. This makes skipping
the destructor observable in the native comparison.

The adapter reads rustc's state machine and saved-local table. An ordinary
product contains the state word, captures and one optional slot
for each saved local. A field projection looks up the saved-local number
for its variant. Two variants that name the same local share storage.
The translation keeps distinct locals separate even when rustc can reuse
space. Initialization writes the complete `Some` before the tag changes.
State zero is unpolled, one is returned, two is panicked and states from
three onward identify the active suspended variant.

The `carry` example saves a scalar and a guard across two awaits. Each
state also holds a different child. Cancelling at either suspension
visits only that state's locals. Input 248 makes the guard panic on
drop. Normal completion and unwinding use rustc's explicit drops.
For unconditional drops with multiple destructors, the
[`cancelOrder` binding](../tests/rust/suspend.json) supplies a trusted
order for each suspended state. The exporter and Lean importer check
that each order permutes the state's saved locals. The order and the
assumption that those locals are initialized still need justification.

For drop flags and owned captures, `coroutineDrops` selects poll bodies
whose `body.coroutine_drop()` MIR the exporter must include. Both bodies
come from the same rustc session. The exporter gives each drop body a
`Drop::` name and preserves its runtime phase. The shim replaces
structural frame destruction and runs through the ordinary call and
unwind machinery. A binding cannot request both a shim and a manual
order for the same body. Audit the flags and saved fields as well as
the signatures. `cancel_guard` makes an optional guard's destructor panic
when present. `cancel_capture` checks ownership before and after the
first poll.

The `pin!` helper borrows a stack slot, and the supported `Pin` operations
pass its pointer. The task context remains opaque. These tests manually
poll the future. They supply no pinning proof, scheduler or wakeup model.

[PollBorrow](../tests/rust/PollBorrow.lean.in) proves `LinkedCrateCoverage` for
the generated poll body of `async fn empty()` in isolation. The proof
covers every finite path, including the silent loop after completion.
The projection tracks the exclusive task context through rustc's
`NonNull` casts. The last use of the pinned receiver's mutable reference
needs source move evidence because rustc emits a copy. The loan tree
places the state word after the captures, so reading or changing the
discriminant touches only that word. The executable frame stores the
word first.

[SuspendBorrow](../tests/rust/SuspendBorrow.lean.in) proves
`Rust.BorrowSafe` for the generated poll function of `wait` linked in
[suspend.rs](../tests/rust/suspend.rs). Its witness covers 22 blocks,
including normal and unwinding edges of fallible calls. The proof
checks the frame and task origins on initial entry and resumption.
It ends the loan of the saved child after polling or on unwind before
destruction. It covers every finite path by proving that one more
unfolding leaves the event lists unchanged at every reachable block.
The two self-loops add no events.

Rustc destroys the child in place on completion and in cleanup. The
[projection](../Rust/Translation/Projection/Paths.lean) recognizes this operation
only for a `Drop` of the saved field through a mutable frame pointer.
It checks the variant, field and saved type. The Rust access `destroy`
uses Rattle's existing `IsFree` guard and leaves the same uninitialized
mark as a move. The [flow judgment](../Rust/Logic/BorrowSafety/Steps.lean)
also requires a live exclusive input origin with no parent loans and
a payload with no borrowed components. The tests reject a regular
move through the pointer, a second destruction, an outstanding loan
of the child and a frame pointer obtained by reborrowing.

The theorem assumes the source moves and the child's call summary.
It concerns one poll body. Linking the whole fixture does not establish
borrow safety of the driver, the pinning invariant across separate calls
or the cancellation glue. Those paths have execution comparisons.

### Polymorphic reasoning

The generated `identity<T>` has one body with `.generic 0` as its parameter
and result type. The [Lean proof](../tests/Checks/Rust.lean) quantifies over
every context and every value that has this type. The root of the body's
interaction tree is a return of the same value. The
[comparison driver](../tests/rust/Compare.lean.in) applies this theorem to
the actual imported body. This proof concerns the body after entry checks.

The [trait exporter](../tools/mir-export/src/traits.rs) reads `generics_of`
and `clauses_of` before substitution. It erases lifetimes and keeps type
and const parameters in declaration order. Linked const binders support
integers, `bool` and `char`. A 128-bit integer occupies two 64-bit Rattle
const parameters in low-to-high order. The other scalar arguments occupy
one word each. The callee reconstructs the source bits, including the sign
bit of signed integers. Open capture keeps one compiler constant per
argument. The [generic fixture](../tests/rust/generic.rs) exercises these
conversions, captured arguments and a captureless closure used as a
function pointer. The [array examples](../tests/rust/patterns.rs) use
both symbolic repeats and concrete lengths. A const binder has a
parameter index and a type-table index, which can differ. Direct calls
pass the instantiated arguments and the required witnesses. Inherent
methods include the receiver's parameters followed by their own.

`Sized` and `Copy` require no runtime witness. For `twice<T>` the compiler
supplies the `Add<Self, Output = Self>` obligation. The wire reserves
trait ID zero for it. The importer replaces that sentinel with a caller
choice and checks its method slot. The [comparison](../tests/rust/Compare.lean.in)
supplies an implementation referring to the imported `add` function.
The caller must justify `Copy` and the relationship between a witness,
its receiver and the result type.

[Dispatch bindings](../tests/rust/dispatch.json) and
[iterator bindings](../tests/rust/iterators.json) assign external IDs to
local traits. The exporter obtains method and associated type order from
the trait declaration. For a parameter call it refers to the bound's
witness. `methodParams` records the positions of method-specific generic
arguments and bounds. For a concrete receiver, `Instance::try_resolve`
resolves direct method calls. `codegen_select_candidate` selects the
implementation for a dictionary, including a blanket implementation.
The exporter records its substitutions and recursively supplies the
required bounds. Dynamic receivers use a trait ID and virtual slot.

For a symbolic associated type, `associated` selects a slot in a witness.
Concrete associated types use `try_normalize_erasing_regions`. The
[`BorrowValue` example](../tests/rust/iterators.rs) also exercises a
generic associated type whose only additional parameter is a lifetime.
For that case the exporter instantiates the implementation's associated
type with erased regions. Type and const parameters on associated types
are outside the supported fragment.

The iterator interface reserves ID `1010` for `Iterator` with `next` and
`Item`, and `1012` for `IntoIterator`. An `IntoIterator` witness carries
the associated types and a witness for the returned iterator. A
`projectedBound` retrieves the latter in generic code. These compact
interfaces rely on the linked library models and rustc's type checking.
The wire is a runtime interface and cannot reconstruct arbitrary Rust
predicates, lifetime constraints or proof of coherence.

In [dispatch.rs](../tests/rust/dispatch.rs), `forward<U>` passes its
`Price` witness to `bump<T>`. The same body calls `change` through a
mutable receiver and `price` through a shared one for both `Sale` and
`Double`. Each Rattle implementation table has the ordinary methods in
order followed by the entries reporting panics. For a trait with `n`
methods, slot `n + i` reports a panic from slot `i` to the caller's
cleanup path. [DispatchBorrow](../tests/rust/DispatchBorrow.lean.in)
checks the independent borrow projection. Calls passing references
require summaries keyed by source block, trait ID and slot.

A coercion to `&dyn Price` or `&mut dyn Price` stores the data pointer
beside the `to_table` pointer for that same witness. A reborrow copies
both words. Rattle lowers `dyn_method` by extracting the first word as
the receiver and resolving the slot through the second. `dyn_bill`
selects `Sale` or `Double` at runtime and calls through a cleanup edge.
`dyn_forward` builds a table from a type parameter's bound. These cases
use a single local trait and borrowed methods. The layout describes
Rattle's table and does not expose the rustc vtable ABI.

For a trait used in `Box<dyn Trait>`, every implementation table adds
a drop witness immediately before `Self` and a release method at slot
`2 * n`. Generic callers forward the table unchanged. The release method
dispatches to the concrete panic-reporting drop glue and unmaps the data
using the concrete size, including the one-byte minimum. It then reports
any panic to the caller. The translator passes a two-word reborrow to
this method so Rattle's implicit free for by-value receivers cannot
release the allocation a second time. `owned_bill` exercises both
implementations and cleanup after a method panic. `owned_drop` observes
the destructor of a third implementation through a borrowed counter.
External tables for these traits must supply the release slot too.

For `size_of_val` and `align_of_val` on trait objects, Rattle reads
the concrete `Self` from part zero of the implementation table.
The argument's data pointer is never dereferenced. [The comparison](../tests/rust/dispatch.rs) chooses between
`Sale` and `Track` at runtime and observes the latter's destructor.
This reports Rattle's layout. Code that needs rustc's field order,
padding or niche layout still requires separate justification.

For a method taking `self: Box<Self>` the concrete Rust body receives the
allocation and owns its eventual release. The adapter dispatches using the
two words without Rattle's automatic free. The `redeem_once` example
observes the destructor through a counter and exercises cleanup on overflow.

The [pointer metadata case](../tests/rust/ScopeBodies.lean.in) splits a raw trait
object pointer with `PtrMetadata`, rebuilds it and dispatches a call.
`DynMetadata<dyn Trait>` carries the Rattle table pointer. Extraction
and reconstruction check the interface type. The programmer remains
responsible for supplying a valid data pointer for that concrete table.

The same implementation declaration serves different instantiations of
`Wrapper<T>`. Its witness carries the receiver's arguments, bound witnesses,
any drop witnesses that its methods use, and finally `Self`. The linker
selects the arguments required by each ordinary method and its unwind
entry. `wrapped` instantiates the bounded implementation through two levels
of wrappers. `charged` uses a shared and a consuming method with different
drop requirements. Only the latter has to destroy the wrapped value.

## Discrepancies and limits

| Issue | Treatment and consequence |
|---|---|
| Integer negation | Rattle's `neg` faults on `i8::MIN`. rustc emits a preceding assertion with overflow checks enabled. Without checks, the native result wraps. Lowering uses wrapping subtraction from zero and preserves any assertion. |
| Panic | Assertions, literal `core::panicking::panic` and `panic_fmt` with literal arguments can run [cleanup](#panic-propagation-and-cleanup). Only panic occurrence is observed at the boundary. Faults remain distinct. |
| References and moves | Shared and mutable references to sized data both become non-null pointers. Rattle checks memory accesses and allocation provenance. It does not recheck Rust aliasing, move paths, or lifetimes. Hand-written invalid MIR can therefore run. This translation cannot establish Rust safety or justify unsafe code. |
| Storage lifetime | Addressable locals default to function-wide storage. Nested storage lifetimes can span blocks, loops and cleanup edges. Programs depending on stack reuse or exact addresses are outside the comparison. |
| Layout and discriminants | Rattle chooses layouts. Enums with integer `repr` support explicit literal tags. Byte-for-byte Rust ABI compatibility, general constant evaluation and niche observations are outside the model. |
| Allocation and suspension | [Examples](../tests/Checks/RustExecution.lean) exercise explicit mapping and unmapping, and save and restore a local using Rattle's [coroutines](../Rattle/Logic/Semantics/Denotation/Coroutine.lean). The Rust adapter uses thin boxes, boxed slices, owned trait objects and [rustc's poll state machine](#post-transform-async-bodies). It omits allocator internals, pinning guarantees and waking. |

Linked execution supports a selected set of library definitions.
Closure calls and pointer adapters forward the parent substitutions
and required drop witnesses. A caller can bind an external trait such
as `std::ops::FnOnce` to a witness ID for a generic receiver. The caller
still owes an implementation for each instantiation. Remaining gaps
include general callable implementations, type- or const-parameterized
associated types, generic virtual methods, unboxed by-value virtual receivers, multi-trait objects,
unlinked adapters such as `peekable` and `scan`, unresolved library
calls, unmodeled assembly and some pointer arithmetic.
For example, [`format_values`](../tests/rust/open.rs) imports through
`--open` but its linked export fails on `std::iter::Scan`. The Lean adapter
also accepts hand-built inputs for operations unavailable through the
exporter.
The [runtime cases](../tests/rust/ScopeBodies.lean.in) include signed comparison,
a negative element offset, raw slice construction, nested ranges and an
empty range at the end of a slice. Forming a range subtracts both
excluded lengths with checked arithmetic. Indexing through that place
then uses the reduced length.
The comparison assumes 64-bit pointer-sized integers and little-endian
byte order. The [memory examples](../tests/rust/memory.rs) compare
conversions in both byte orders, including `f32` and `f64`. The
[polymorphic examples](../tests/rust/patterns.rs) query sizes and
alignments for generic arrays and slices, including arrays of units.

For `panic!("message")`, rustc 1.100.1 builds `fmt::Arguments` with
`from_str` and passes that value to `panic_fmt`. The adapter stores the
string slice in a one-field aggregate and reads the argument before
following the unwind edge. This models literal arguments only.
Formatting callbacks, panic hooks, private layouts and payload inspection
remain outside the comparison.

### Inline assembly

Rattle has no instruction set simulator. The [AArch64 fixtures](../tests/rust/ScopeBodies.lean.in)
supply lean-miri assembly terminators and trusted site-specific bindings
directly in Lean. An assembly binding records the site and the linked
body that models it. A changed site needs a new audit. The
[structured exporter](../tools/mir-export/src/assembly.rs) preserves
resolved registers, template pieces, operands, options, source spans
and successors. The [import check](../tests/rust/Open.lean.in) captures
a real [assembly site](../tests/rust/assembly.rs), verifies that an
unbound or mismatched site fails and executes it with its audited model.

The [Lean linker](../Rust/Translation/Emit/InlineAsm.lean) matches each binding
once. It calls the model with the `in` and `inout` inputs in MIR order,
preserving the unwind edge. On success, it writes the returned outputs
in operand order. Discarded outputs take no slot. With labels, a leading
`usize` selects the target in MIR order. An invalid index is unreachable.
Zero, one and multiple results use unit, the result itself and a tuple,
respectively. A site without successors requires a diverging model.
The ordinary translator sees the linked calls and control flow.

An audit must justify the architecture, instruction effects, memory
accesses, register clobbers, control flow and panic behavior of each
model. Static operands specialize the model. This check cannot establish
machine-code equivalence. The hand-built cases cover registers, labels,
constants and symbols. The model author must justify each specialization.

### Remaining MIR forms

The comparison uses runtime MIR after coroutine transformation. The
[lean-miri syntax](../vendor/lean-miri/Miri/MIR/Syntax.lean) also contains
forms outside this input. In rustc's `rustc_middle/src/mir/syntax.rs`,
`RuntimePhase::Initial` excludes `Yield` and `CoroutineDrop`. An async
drop edge likewise still requires drop elaboration. The interpreter's
`projection.rs` rejects `PhantomDeref` after borrow checking.
Inline assembly can survive into runtime MIR and requires a
[linked model](#inline-assembly). The Lean adapter names each of
these cases explicitly. It accepts `CoroutineClosure` captures as fields
of a closure environment. The resulting call still needs a linked body.

The following table lists limits of the
[typed-body adapter](rust-layout.md#typed-body-emission). Some malformed
inputs fail during translation. Others, such as a same-size requirement
for a generic transmute, can only be checked after instantiation.
The [unsafe lifetime binder fixtures](../tests/rust/ScopeBodies.lean.in)
preserve wrapping and unwrapping operations with lifetime names erased.
The typed adapter requires the same erased payload type. These examples
exercise the Lean adapter without enabling experimental Rust features.

The exporter can reject a body before import. A successfully translated body can
also lack the places, reference origins or call summaries needed by the
[borrow projection](../Rust/Translation/Projection/Routes.lean).

The [executable adapter](rust-layout.md#typed-body-emission) matches
each operand, projection, rvalue, statement and terminator constructor
explicitly. Extending those Lean types requires revisiting the matches.
The table distinguishes unsupported forms from
[storage choices](#storage-boundaries-and-tail-calls) that can affect observations.

| Part of MIR | Remaining limits |
|---|---|
| [Places and operands](../Rust/Translation/Emit/Places.lean) | `PhantomDeref` and representation-changing `OpaqueCast` or `UnwrapUnsafeBinder`. `RuntimeChecks` requires explicit session flags. An unsized slice range retains its pointer and length. Loading it by value still needs a sized result. |
| [Rvalues](../Rust/Translation/Emit/Assignments.lean) | `ThreadLocalRef` beyond [closed scalar and aggregate initializers](#thread-local-storage), representation-changing binder adjustments and [shared coercions](#wrapper-reborrows) between incompatible Rattle layouts. Ordinary reference reborrows use `Ref` on a dereferenced place. Pointer coercions, transmutes and aggregates have restricted cases. |
| [Statements](../Rust/Translation/Emit/Blocks.lean) | Crossing observable lifetimes can require page storage. Generic discriminant writes may force a fixed-width tag throughout the crate. The executable projection erases fake reads, type ascriptions, coverage, constant evaluation counters and drop hints. The static projection records fake reads as inspections. |
| [Terminators](../Rust/Translation/Emit/Terminators.lean) | `Yield`, `CoroutineDrop`, unbound `InlineAsm` and async drop. Calls still require a known target, body or supported intrinsic and the appropriate unwind behavior. |

This is a list of translation limits. For `FalseEdge` and
`FalseUnwind`, the executable body follows the real edge and the static
graph retains the imaginary successor as well. A rejection here provides no
evidence of a borrow error in the original program.

## Evidence

`lake test` checks the proofs, typed MIR translation and Rattle execution
examples without rustc. `make rust-check` instantiates the
[Lean examples](../tests/rust/Borrow.lean.in) on fresh MIR and checks the
[borrow diagnostics](#observed-differences-with-rust-11001) above.
It also builds the [native driver](../tests/rust/Compare.rs) and
fresh MIR with overflow checks both enabled and disabled. For each mode it
compares 374 return values or caught panics. These include all 256 inputs
to [`score`](../tests/rust/core.rs), mutation through a captured reference,
signed range boundaries, generic enum construction, bounds checks and
mutation through a returned reference. The [additional driver](../tests/rust/CompareExtended.rs)
brings the total to 1,620 observations across the two modes. Unexpected
faults and exhausted fuel fail the check.
These fixtures do not measure crate coverage or prove translation correctness.

[RefinedRust's Radium](https://gitlab.mpi-sws.org/lgaeher/refinedrust-dev/-/blob/e39cd5f1c2d6fde6ab8be70a847e0547a2fa9156/theories/refinedrust/radium/lang.v)
provided a comparison point for storage and cleanup. Rattle supplies the
execution semantics.
