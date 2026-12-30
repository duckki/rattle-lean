<!-- Local: Judgment evidence, external contracts and corpus replay results. -->
# Rust judgment checks

## Source evidence comparison

Run `make rust-judgment-validation` with the pinned corpus installed.
It checks accepted and rejected examples, builds the compatibility proofs,
scans the corpus, and replays the pinned risk sample. The final step joins
the results by capture and body index in `build/judgment-comparison.tsv`.
The file retains the original scan diagnostic and the explicit import names.

| Default scan on the 61 selected bodies | Bodies | Both proved in replay | Only typing | Only borrow | Neither |
| --- | ---: | ---: | ---: | ---: | ---: |
| Failed dependency resolution | 6 | 5 | 0 | 1 | 0 |
| Failed lowering | 10 | 0 | 0 | 7 | 3 |
| Reached judgments with an open check | 20 | 14 | 1 | 2 | 3 |
| Passed both checks | 25 | 25 | 0 | 0 | 0 |
| Total | 61 | 44 | 1 | 10 | 6 |

The default scan cannot lower 1173 without the generic drop argument.
Supplying it exposes a separate stack and loan problem. In contrast,
3791 lowers directly and needs a typed read through the loaded pointer.
The replay varies both evidence and proof search, so these counts alone
cannot attribute each improvement to one change.

Rust rejects the three [negative examples](../tests/rust/judgments.rs)
before optimized MIR export. The validation checks compiler diagnostics
E0382, E0381 and E0384 and separately proves the corresponding modeled
traces violate `BorrowSafe`. The correspondence is supplied by the test
author. See [the coverage discussion](rust-coverage.md#judgment-sample).

## Full corpus scan

Run `make rust-judgment-scan` with the pinned captures installed. The runner
checks the capture and body index of every row against `bodies.tsv` and
compares aggregate counts. Results are in `build/judgments-all.tsv`.

| Outcome | Bodies |
| --- | ---: |
| Missing external model | 3,075 |
| Lowering failed | 761 |
| Both checks passed | 1,793 |
| Typing alone passed | 249 |
| Borrow alone passed | 346 |
| Neither check passed after lowering | 803 |
| Total | 7,027 |

The executable scanner reached both checks for 3,191 bodies, including
617 with symbolic parameters. See the [run history](rattle-judgment-runs.md)
for stage totals, conditional uniform typing and assumptions. It links each
dependency closure on x86-64 and uses projected Copy evidence. It supplies no mutable binding
overrides, generic instantiations, result outlives facts or external call
contracts. This is stricter than the parameterized projection scan.
It tries bounded paths for up to five blocks and at most 16 rounds of
invariant inference. A cutoff can leave a proof open.

Lean checks `Scan.typing_sound` and `Scan.borrow_sound` for successful
checks in [the scan proof module](../Rust/Proofs/Coverage/Scan.lean).
The full scan evaluates their premises with Lean’s interpreter.
Run `make rust-corpus-proofs` to generate and kernel-check both proofs for
each paired success using the original imported body. Use
`make rust-corpus-proofs REPLAY_ARGS='--stage generic'` for just the
symbolic subset. Generated declarations are in `build/corpus-proofs`.
Each replay checks the import, contract witnesses, typing and borrow
premises together with `decide +kernel`. The individual theorems project
from this proof so the kernel can reuse the same computation. The
`projected` theorem equates the imported input with the data used by the
two judgments. Sealing that data after checking the equality prevents
each later proof from reducing the entire import again. Lean checks
declarations sequentially within each file. The default is two processes,
each taking four bodies per file. Use
`REPLAY_ARGS='--jobs 1 --batch-size 1'` to bound concurrency on large inputs.
For large inputs, add `--rattle` to import the emitted Rattle image and its
[caller declarations](../Rust/Tools/RattleImport.lean) as constructor data.
The Rust driver runs during elaboration. The kernel takes the entry from
the reflected image, reconstructs the source evidence and checks both
judgments with the same explicit contracts. In this mode the projection
equality starts at the Rattle image. It does not certify Rust lowering.
For a caller the elaborator reads the capture once and reflects the chosen
item with the bodies available to its direct calls. The [provider proof](../Rust/Proofs/Coverage/Providers.lean)
shows that this restriction preserves local lookup and scoped effects.
The original item index and external contracts stay explicit.

The elaborator can also propose a dispatch invariant and a
schedule of loan ends. The caller scan and [replay](../Rust/Proofs/Coverage/Replay.lean)
share a [backward liveness analysis](../Rust/Proofs/Coverage/Control.lean).
It removes register facts that are no longer needed at a join, including
when several sets of loans reach the same physical block.
The kernel checks the proposed invariant on entry and on every incoming
edge. It checks each scheduled row against its ordered accesses and
routes and verifies borrow safety on every path. A missing row, a wrong
loan end or an unsupported fact still invalidates the proof.

For a partitioned borrow graph, the [scheduler](../Rust/Proofs/Coverage/LoanContexts.lean)
can end a loan at the beginning of one successor copy and keep it live
on another edge. It never ends a loan by deleting its reference from
the comparison. The [graph proof](../Rust/Proofs/Coverage/FlowGraph.lean)
can compare incoming origins on just the locals needed later. It checks
the [proposed sets](../Rust/Proofs/Coverage/LiveSteps.lean) against each
row's reads and every successor, including back edges. It compares every
path, absence marker and lender bound for a live local. Active keys,
stored loans and the separate place checks always remain in force.
For writes through aliases, the comparison includes the receiving local,
its active owners and every installation input. For a choice of shared
references it includes all alternatives and their retained receivers.
The [transfer proof](../Rust/Proofs/Coverage/LiveTransfers.lean) shows
that the same alternatives survive on both sides, including their
individual lender bounds. The theorem covers every finite prefix in
the original environments.

Inside a dispatch row, a Rattle block or loop can have a finite
[structured derivation](../Rust/Logic/Typing/Storage/Linear.lean). Each
continuation receives the actual storage state and the unconsumed
accesses. Normal completion and exit zero resume after a block and
restart a loop. A deeper exit crosses one scope at a time. The
[execution proof](../Rust/Proofs/Compatibility/Control/Scopes.lean)
preserves the effects of the body, including the step at each back edge.
The checker needs a derivation for every reachable continuation.
Exhausting search fuel leaves the case open.

For example, dropping an array of owners can consume one source move.
When the internal loop index starts at zero, proof search can propose
the array's element paths in order. If the loop drops several fields
through an element temporary, search expands each element into the
same ordered list of field paths. The existing component rule checks
the resident value, the bounds and pairwise disjointness. Each iteration
must then check its computed address, operand and release call against
the remaining trace. The imported release contracts stay explicit.

For a large caller, `--source-rows` imports the Rattle entry and
[projected rows](../Rust/Proofs/Coverage/SourceRows.lean) directly.
The driver starts from row zero and exports each reachable point with
its ordered accesses, complete successor list, origin routes, dispatch
label and return marker. It fails on a missing projection. The rows and
the caller's site assumptions are input evidence in this mode. The
kernel checks the site assumptions against the scan, including an
empty list of effects. Lean checks both judgments against
the same rows, recomputes the source permissions and checks the
declared interfaces and lifetime bounds. It checks the schedule of
loan ends independently. The proof does not establish that the Rust
driver projected the rows correctly. Use `--rattle` alone to reconstruct
the rows in the kernel. The new option applies to path and graph proofs
and implies `--callers --rattle`.

For items with hidden types, the driver proposes three intermediate
tables. Lean checks instantiation of the type shapes, projection of
hidden families and the bounds for recursive layouts and repeats. Each
stage starts at the result verified by the preceding equality. The
[kernel reconstruction](../Rust/Tools/RattleImport.lean) proves that
the prepared input agrees with the same item projected directly.
[Pairing hidden markers with their entries](../Rust/Translation/Projection/Import.lean)
is proved equivalent to looking up each index, including entries beyond
the source table. No intermediate table is a new provider assumption.

Use `--indexed-graph` for a large cyclic loan proof. It selects batches
of six by default and accepts an explicit `--row-batch` size. The
[visit checker](../Rust/Proofs/Coverage/IndexedReplay.lean) can start a
batch anywhere in the proposed graph. It checks each distinct program
point against the source and requires all visits there to agree on the
schedule and successors. Every visit still checks its own incoming
state. The kernel verifies the history of each fresh successor, the
coverage of every join, and the equivalence of each memory checkpoint.
The [index builder](../Rust/Tools/IndexReplay.lean) can suggest lending
permissions to reuse. Each requires a proof for the exact owner, path
and loan key. The combined proof establishes the same `BorrowSafe`
judgment. This option leaves the choice of source evidence unchanged.

For large dispatchers, `--row-batch 16` splits the typing proof into
groups of at most 16 checks. The kernel proves each group separately
and verifies that the remaining list is empty. For scoped execution,
`--row-batch 1` checks the frame, entry holders and execution separately.
With source reconstruction enabled, [family replay](../Rust/Proofs/Coverage/FamilyRows.lean) also
checks each local's component layout separately, including locals that
contribute no entries. The kernel compares the normalized body,
reassembles the complete family table in the original order, and
checks equality with the ordinary projection. This keeps the source
comparison in the proof even for large bodies. The driver can materialize
a proposed invariant for each block once, including live registers, saved
fields, discriminants, loan reservations and alternative incoming origins.
The table includes the keys for guarded payloads. This lets a batch check
their availability without repeating the backward search for which
blocks need them. Each group uses the same proposals.
[Dispatcher replay](../Rust/Proofs/Coverage/Replay.lean)
rechecks the region profile and component layout, then checks the
entry and each reachable instruction against the original block. A
proposed bound must hold on every incoming edge, including loop back
edges. An edge cannot enter a disabled block or a block with no
admissible alternative. The combined proof uses the ordinary dispatcher
rule. A proposal contains no source events or instruction verdicts.

For parametric caller paths, the [symbolic checker](../Rust/Proofs/Coverage/SymbolicControl.lean)
can split the proof of `UniformCalls` across declarations. It checks
the proposed register table, entry state and every incoming transfer
under the same generic signatures. The table can include discriminants,
local origins, storage and loan reservations. Every reachable successor
must be enabled. The proof covers every admissible substitution and
checks the existence of an instance separately.

The [result checker](../Rust/Proofs/Coverage/SymbolicFields.lean)
uses the same dispatcher proof for `UniformResults`. It derives the
required publications from the caller and checks them on a concrete
instance independently of the proposed entry states. The provider must
satisfy those requests in every instance used by the caller. For both
proofs a failed proposal leaves the original whole-body check available.

This option implies `--callers --rattle`. It also batches the
[loan proof](../Rust/Proofs/Coverage/GraphReplay.lean) for both finite
paths and cyclic graphs. In a direct batch replay Lean first checks that
the proposed source function and loan evidence equal those reconstructed
from the original item. This includes the inferred slice indices and
receiver loans. The driver starts with empty move evidence. The kernel
compares the move function itself, including the shift for inserted
singleton definitions. Once that equality holds, every batch can reuse
the empty table without reconstructing the source at each access.
Nonempty move evidence still shifts by the length of the inserted
prefix. The theorem refers to the original caller.

The kernel also compares the normalized MIR body and its loan families
before reusing them in final-use analysis, call resolution and row checks.
The access and route checks compare both normalization results with the
actual configured caller. They can fail independently. Each row still
checks the ordered events, outgoing edges, arm, return marker and routes.
Flag and loan refinements run on that checked base graph. This cache does
not require `--source-rows`.

When a direct replay needs additional call
effects, the [importer](../Rust/Tools/RattleImport.lean) recomputes
the selected resolver's answers in batches. The kernel compares every
row, including rows with no effect. It checks that collecting the
answers gives the exact ordered table installed on the caller and
proves that using this table gives the same caller as direct resolution.
The proof still compares the explicit contracts with the scan.

A scoped call looks up the first successful answer for its source
block, including any outcome rows in order. The block number is
available before resolving the request. A scoped answer requires the
pending request to name the same block. During kernel replay this
allows checking one block without evaluating unrelated contracts.
The [lookup theorem](../Rust/Translation/Projection/Contracts.lean)
proves equality with the compact, ordered table used by the scanner.

By default the driver proposes a cache of source rows. Lean compares
each one with the original caller projection,
including the dispatch arm, return marker, ordered accesses, successors
and origin routes. A lookup outside the table uses the original
projection. The [cache equality theorem](../Rust/Proofs/Coverage/SourceRows.lean)
then lets both proofs reuse the rows while keeping the original source
in the judgments. On split graphs this comparison uses the original
row after any common edge restriction. Both judgments apply the same
flag analysis and loan partition to that verified projection. This
checks 90 source rows for the 267 copies in `1716:32`. Adding
`--source-rows` skips the comparison and takes the supplied rows of
the refined graph as evidence for both judgments.

The driver fills in default steps when the path search left a schedule
implicit. It proposes indices of previously visited states at joins. Periodically
it also supplies a sparse copy of the current loan state. Lean checks
the active loans, published references, origins, validity, inactive
fields and lender bounds over the union of the recorded and computed locations.
This catches omitted entries and invented ones. Only then may later
rows use the copy. Place histories remain derived from the original
events. Each row verifies the full successor list and each proposed
join. The last batch must exhaust the pending nodes and the suggestions.
The replay driver reserves a larger interpreter stack for large array
layouts. The `rattle_batches` command generates a separate theorem for
each group so the kernel can release its reduction cache between
groups. Each proof starts at an absolute offset in the original list.
A separate theorem checks that the list has no entries after the final
group. The composition lemma checks that adjacent groups meet at the
same offset. The dispatcher table and loan guide supply size estimates only.

The [borrow graph](../Rust/Proofs/Coverage/FlowGraph.lean) can justify
the origin environment and the place permissions with different
predecessors at the same row. Each witness follows the same scheduled
steps. All paths of a required local must match one place witness.
A [backward check](../Rust/Proofs/Coverage/LiveSteps.lean) permits
forgetting origins only when every successor agrees they are no longer
needed. Indirect writes include the destination and receiving fields.
Every comparison retains active loans, their owners and every published
reference. If a route has competing sources for a field or an installation
effect, the checker compares the full environments.

For places, the [replay guide](../Rust/Proofs/Coverage/GraphReplay.lean)
can propose a bit set of locals for each row. The
[checker](../Rust/Proofs/Coverage/PlaceGraph.lean) requires every event in
the scheduled row to name a local in that set, including writes and
loan ends. Each set must also contain all the sets of its successors.
Consequently a local absent at a join has an empty sequence of uses
along every continuation, including paths through loops. Only then
may its place states differ without another witness. Missing or sparse
schedules can fall back to comparing all places. These sets do not
change the separate checks on loan origins, bounds or active loans.

These modes write distinct files. The separate risk sample below can
supply additional source evidence.

[Product projections](../Rust/Proofs/Coverage/Products.lean) use the same
declared field index for the type and byte offset. A register extraction
retains the source path until its consumer reads the result. A nested
stack load also checks each component's alignment and extent and proves
that its decoder reads only those bytes. The proof reassembles the
enclosing allocation after the load.

Different paths can assign the same register from different calls.
The dispatcher can keep several maps of component origins at a join.
It checks the next arm for each map and requires every predecessor to
supply one of them. For calls with separate normal and unwind paths,
it follows the source write through the extra result row before
discarding registers that are no longer live.

A copy of a returned reference keeps the provider and the exact field
path when the original register is reassigned. A stack slot can preserve
that information through a checked store and reload. Both operations
forget equality with the old register. Access still requires the matching
published cell contract. The separate permission to initialize returned
storage requires the original owner and cannot be recovered from a
saved component.

A provider can also supply a pointer stored in a returned field.
The `slotTarget` entry records the provider, exact result path, target
type and permission. The provider must protect both the slot and its
target in every admissible instantiation. After reading the slot the
caller can reuse an input holder with matching type and permission if
the holder carries no additional input views or grants exclusive
access. A zero-displacement reborrow can carry that permission across
a loop edge. The source name of the owner stays attached to the
inspection and the borrow. When the caller copies an owner, the
original argument must still be live and point to that holder.
Pointers into a shared nested region do not establish this equality.

A store into a pointer slot requires exclusive access to its holder
and an exact match for the captured target. Each `inputReplacements`
entry identifies the argument, field path and byte offset where the
input provider must accept every well-typed pointer to this target.
The write proof re-establishes the provider's predicate after the
store. Replay recomputes the list, including when it is empty.

For a store to an initialized stack field, the proof may retain the
copied value's stable facts at the exact field path. The layout must
round-trip the written value at every substitution. The proof recovers
the field by decoding the updated parent and forgets all previous
facts about that home.

The checker tracks known integers inside products, even when the
register used to build the product is overwritten. It verifies the
proposed component on every incoming edge. For strict arithmetic on
known operands it uses the Rattle evaluator and checks the result
encoding. A failed evaluation supplies no proof.

An ordered comparison can relate two unsigned integers loaded from
private stack slots. The proof remembers the decoded values, checks
that later reads still refer to the same slots, and uses the selected
branch to justify a nonnegative subtraction. A write invalidates the
saved contents. Reusing a register also invalidates its old equality.
A jump can retain a comparison only with matching saved values at
the destination.

For strict division and remainder, Rattle requires a nonzero divisor
and a representable quotient. A positive divisor suffices. For signed
operands the [arithmetic proof](../Rust/Proofs/Coverage/Arithmetic.lean)
also allows negative divisors, provided the dividend differs from the
signed minimum or the divisor differs from −1. Equality tests can
exclude specific values. For example, after a check for the simultaneous
overflow pair, the normal branch can retain two alternatives, one
excluding the minimum and one excluding −1. The dispatcher checks the
actual Boolean operations and verifies each alternative against the
incoming state. Overwriting a register invalidates its prior exclusions.

For an unsigned comparison with a known operand, the checker intersects
each branch with the prior minimum. This can give an exact value. For
example, a length of at least one that is below two must equal one.
The checker follows the tested register or product component, drops
the fact at a reassignment, and checks every predecessor at a join.
An abort on the other branch still requires an explicit effect contract.
Floating-point comparisons check the operand formats. Pointer
comparisons inspect the addresses without reading either referent.

A slice cursor into a published array or an initialized stack home
needs a matching array type, a lower bound on length, an in-bounds
index and a fitting byte range. A stronger bound or an exact length
can discharge a weaker bound at a control-flow join. Each predecessor
must justify the same allocation root and accumulated displacement
for an address that survives reuse of the cursor register. The cursor
carries the pending source path through to the eventual access,
including any field projection.
The index can be read once by the arithmetic that checks the offset and
used again by the address calculation. A call, visible assignment or
memory operation clears that observation. Reading through the cursor
requires matching the computed byte offset against an actual array field
and checking the layout of the selected subobject. When the original
projection no longer identifies that field, the checker searches the
enclosing product and array layouts by byte offset and type. A store
also needs an update proof for each enclosing component and exclusive
access to a published cell. Active sum payloads still require tag evidence.

For a stack home, captured reference or published cell, a raw-pointer
temporary can retain a nonzero address through a byte displacement.
The check adds any earlier field offsets before comparing with the
allocation size. An address at the end may start an empty slice.
Reading it still needs a separate proof of the addressed cell.

A stack array and a published array can both back a shorter array
window. The proof checks the element type, displacement in strides,
element count and byte extent. A live stack alias keeps the allocation
in the block invariant even when the original register has no further
direct uses. Storing a slice header can retain its data pointer and
literal length together. Reloading either requires a checked component
path in the current contents of the slot. Replacing the slot invalidates
the saved facts.

Reborrowing an entire slice preserves the address and length, including
for an empty slice. The checker proves the data field is non-null and
the length is unsigned. The new header must use both fields of the same
live value, with zero byte displacement and zero reduction in length.
This case requires the loan of the whole referent. A loan of the
remaining interval still needs the indexing and extent evidence.

An extraction into a free temporary keeps the corresponding source read
pending until an instruction consumes it. Only then can a later computation
reuse the register as scratch space. A visible assignment ends that
permission. The payload of a successful reporting call can likewise
occupy a free temporary while a constructor wraps it for storage. The
checker leaves the field write pending and rejects any source event
that names that temporary. The unwind path receives no payload.

For nonempty fixed array subslices without embedded references, a
single shared or exclusive loan can cover several disjoint elements.
The checker matches their order and count to the byte displacement
from the original array and the result type. It checks the bounds and
each path through any enclosing pointer. The child holds one key
for the entire interval. A conflicting use of any element requires
ending the loan, which invalidates the child for the whole interval.
Arrays with a dynamic index keep the overlapping representation.

The [dispatcher checker](../Rust/Proofs/Coverage/Control.lean) can
propose omitting a successor by checking the same Rattle block with
fewer allowed destinations. The caller report lists each proposed
source row and successor in `omittedEdges`. The
[projection](../Rust/Proofs/Coverage/Callers.lean) keeps all events
and metadata and can only remove edges. The proposal leaves synthetic
call and unwind rows intact. Replay checks the entire program against
the resulting graph, including the entry, every reachable instruction
and every outgoing transfer. A branch that can still select a removed
destination fails this check. The borrow proof independently checks
the same graph. Its conclusion covers that graph. The typing proof
justifies using it for the Rattle caller.

A constant assignment to the dispatcher can propose a single successor
after ordinary straight-line statements. Apply the proposed restriction
before splitting on flags or outstanding loans. Every copy then sees
the same restriction. In `1716:32` this removes seven unreachable
cleanup edges. The caller still needs seven component lifetime bounds
and one loan that lasts through exit. A single graph can use both
sources of edge information. In `1716:23` the dispatcher proposes
six omissions and constant assignments add six others. The proof
checks their union with ten explicit store bounds and one lasting loan.

For `0014:0` a bounds test always fails. The Rattle block aborts before
the raw read, so the borrow proof requires no raw access permission.
For `0057:6` the array lengths determine 44 branches, leaving 353 of
397 rows reachable. This avoids combining independent loan choices
from impossible paths. Direct replay checks the projected rows.
With `--source-rows`, the supplied rows remain trusted.

[Field updates](../Rust/Proofs/Compatibility/Storage/Updates.lean)
require an initialized stack value. At each level the checker requires
one untagged variant, disjoint fields within the layout and a decoder
that reads only its own bytes for every sibling. The store replaces
the selected range and preserves all other bytes, including padding.
The proof uses the new field value and the unchanged sibling decodings
to reestablish the enclosing type.

An indexed address needs a proved `usize` value or a finite set of
possible values. In the latter case the checker verifies the rest of
the block separately for every index, including the same source trace.
For unsigned remainder by a positive constant, the checker can carry
the range from zero up to the divisor, exclusive, across a jump.
Each incoming edge must establish that range. The search currently
enumerates at most 64 residues. Definedness of the arithmetic operation
and the read of a visible index are checked separately.
The compatibility proof identifies `element_of` with the corresponding
field in the declared array layout. A temporary address
carries its base and offset until an operand, load, store or reborrow
consumes the pending source path. A store discharges the destination
separately from the reads of its source operand. A source that names an individual element must
match that index. A grouped array access still needs an in-bounds index.
For a field of an indexed element, the temporary keeps the indexed
prefix. Dereferencing that address returns to the element. Each further
field extends the pending path, and the final read or loan must match
the complete path. Loading a pointer value instead keeps its source
dereference in the path.

A sized `Box<T>` supplies a non-null data pointer, including when
constructing a two-word trait object. Drop elaboration can expose the
pointer under two wrapper fields. When both field declarations and the
raw pointer payload agree with the owner, the emitter reads the erased
pointer directly. The access trace records a header inspection. This
does not establish permission to read or release the payload.

For an unsized tail, the Rattle header carries both the data pointer
to the complete object and its metadata. A reborrow of the object
preserves both words. Access to the tail still requires a separate
offset check. Moving the header out of a box checks the source
wrapper, pointer and zero-sized marker. The caller must import the
release of the entire wrapped owner when the representation alone
cannot implement its drop. A by-value unsized local or the target of
an explicit drop may require a representation binder. Taking a
pointer alone does not introduce that binder.

A header read through another owner can cross the compiler's pointer
checks. The Rust projection checks the unique definition of the
outer pointer, the uninterrupted predecessor chain, the destination
register and the declared path to the inner box. Recovering this path
from Rust MIR is part of the trusted projection.

Rattle records the source of a pending field read through register
copies. When that read supplies the non-null pointer of another owner,
the checker retains the outer pointer, owner and nested payload path.
Every incoming edge must agree. Overwriting either base register
invalidates the name. A zero-offset field address keeps the nonzero
pointer value. Loading from that address still needs a storage contract.

For a stack owner, the outer pointer must be reloaded from the same
initialized home. An inspection of an inner header extends the pending
field path by its declared payload. The checker can then match address
formation against this name. Writing the home cancels the name, even
if the raw pointer register is unchanged. No inner cell read follows
from this address calculation alone.

A protected input can supply an owner header directly. For a copy of an
input pointer, the checker matches the holder in the copy's origin with
the holder of the pointer loaded from that input. It checks that both
registers are live, the source names the declared payload below the
dereference and the requested access has the required permission.
This also covers forming an address under a variant field. For example,
in capture 1243, bodies 5 and 7, the address uses a copy of the loaded
pointer. The match preserves the loan kind, identifier and field suffix.
A loan still needs the corresponding permission in `BorrowSafe`, and a
store through the resulting address requires a writable cell.

The symbolic checker starts with the payload path declared for the
header temporary.
It checks the load from the protected input and follows its pending read
through copies. A stack spill may carry these links when the layout
round-trips under every permitted substitution. A load through a reloaded
pointer preserves the dereference in the source path. Forming an address
uses the same payload path for the reservation and its activation at a
call. The pointer's nonzero address alone supplies no payload path or
permission to read the referent.

The emitter keeps the allocation result in a raw pointer until the null check succeeds. Converting a
non-null pointer to a raw pointer preserves its address and provenance.
A nonzero address can pass through a product, copies and extractions.
The checker verifies this fact at each incoming edge before using it
to recover the non-null type. No read or write permission follows
from a nonzero address alone.

For a `transmute` between untagged products, the checker compares the
sizes, field offsets and encodings in the Rattle layouts. It proves
that the destination decoder accepts the source bytes. A non-null
pointer may become a raw pointer while keeping its provenance. The
checker tracks the nonzero address through subsequent field extraction.
A wide reference can be reassembled only with its original length or
vtable and the loan on the owner's payload. An immediate activation
must use the same path and key and pass the assembled register to the
call. These checks establish no validity for an arbitrary raw address.

Transparent products can have trailing unit fields. Each retained
component has an old path with the very same Rattle value. A different
aggregate type loses the root link. When separate loads rebuild a wide
pointer, the address and metadata reads must name fields zero and one
of the same resident header. The constructor and both loads still
require their own typing proofs. A raw address inspection preserves
the metadata and must convert the non-null data component to a raw
pointer. Adjacent register copies can be evaluated in either order
for a pure scratch computation only if both are live, visible and
independent. A whole-place copy can also use the pending read of its source. Both
reads must still be consumed. A singleton aggregate
prediction fixes the values of fields of the actual variant, including
a projected overflow flag.

Rattle can calculate a raw pointer offset modulo the address width.
Typing this calculation with an unknown displacement yields a raw
value only. Reading or writing through that pointer still requires
a separate proof of access to the resulting location.

A provider can return writable storage before it contains a value.
For raw results the driver traces the destination of each direct call
to its conversion into an owner of uninitialized storage. All uses of
the same import must agree on the cell. The contract records the
writable cell, any required nonzero address and the allocation extent
separately. Replay checks all three declarations. Only the extent
justifies displacements up to and including one past the allocation.
A spill can carry the original publication to a subsequent load. A
source write must still identify a live owner and the exact projected
payload. Address arithmetic grants no access to memory, and the
permission supplies no initialized read.

A store through a zero-offset alias uses the same published allocation
as its base register. The checker verifies the saved owner and exact
cell type before the write. A complete store through the alias can
record the initialized value for a subsequent load.

A transmute from a transparent wrapper of a non-null pointer can
retain the nonzero address as a fact about the resulting raw pointer.
The proof checks the wrapper's layout and the non-null scalar encoder.
For wide pointers it retains the same fact at the data field.
This fact can justify converting the raw pointer back to a non-null
scalar or packing a wide pointer into a non-null wrapper. The wide
conversion checks the data field's nonzero fact and preserves the
metadata and other recorded components at their original byte offsets.
A published allocation can supply that fact when its storage contract
requires a nonzero address at the exact component being converted.
Each dereference still requires its own proof of access.

For a full-width conversion that changes the field boundaries, the
[byte view checker](../Rust/Proofs/Coverage/ByteViews.lean) checks two
properties separately. Every successful source encoding must initialize
each byte with a value below 256. Every such byte sequence must decode
to a well-typed destination value. Both sizes must agree. The checker
accepts integer and exact floating-point encodings, arrays and untagged
products whose fields cover the object without gaps. It sorts by the
actual field offsets and uses the target's byte order. This argument
cannot supply a pointer, a boolean or an unspecified NaN.

An initialized stack home additionally retains the
[byte invariant of Rattle encoders](../Rust/Proofs/Compatibility/References/Octets.lean).
Each initialized byte has magnitude below 256. Uninitialized padding
is still allowed. A successful decode of a plain numeric layout consumes
every byte of its range. Together the two facts justify reading an
aligned, in-bounds subrange at another plain numeric type. An update
uses the new encoding inside that interval and the old bytes outside,
then proves that the entire home still decodes. It discards saved
value facts. No component identity or reference origin follows from
a byte view. Imported storage keeps its original contract, which need
not supply the invariant. The [kernel tests](../tests/Checks/RustByteViews.lean)
exercise both directions and the alignment, padding and type exclusions.

The concrete and symbolic checkers use the same access rules for
address formation. Taking a reference requires a loan at the selected
path. Forming a raw pointer may use a stack home's address directly or
observe the pointer traversed on the way to a field. The checker matches
that observation to a prefix ending at the dereference and checks the
destination write separately. In particular, forming a raw address
through an exclusive reference inspects the pointer without duplicating
the reference. Passing an existing raw pointer through a direct
dereference and address operation copies its value. A metadata query
only inspects the header in either case. Gathering a slice header from
a stack argument requires a direct selection with exactly a non-null
pointer and a target-sized unsigned length. When two reads rebuild a
wide pointer, the proof accepts either extraction order. Both fields
must come from the same source through distinct scratch registers and
appear in declaration order with the original metadata type. An
inspection exposes the address as a raw pointer. A reborrow keeps the
non-null address and requires a loan on the referent. Each extraction
and the final construction still need a typing derivation. Both
checkers use the same field conversion rule. In a
single-variant product, an address may be exposed as raw. Recovering
a non-null address requires independent evidence for that exact field.
A generic proof checks the normalized types at every instantiation.
For a header transmutation, [fixedType](../Rust/Proofs/Coverage/Substitution.lean)
can resolve a named type whose arguments are themselves fixed, even
when other locals depend on generic parameters. Its proof identifies
the concrete type for every valid substitution. Both checkers then
use the [same layout proof](../Rust/Proofs/Coverage/Transmutation.lean)
to track a non-null leading word through this conversion.

A raw pointer can supply its address bits to an alignment check. Reading
the pointer representation requires an inspection of the same source
path or its erased pointer field at index zero. This gives no permission
to read the allocation. The integer checker proves that AND, OR, XOR
and NAND stay within the width of the declared result. It also handles
integer and Boolean complement and the Boolean operations defined by
Rattle. Wrapping shifts take a count of any integer type. The proof for
signed right shifts shows that division by a positive power of two
preserves the signed range. Strict shifts still need a bound on the count.

[Scalar conversion proofs](../Rust/Proofs/Coverage/Expressions.lean) resolve
the source and destination types in the current frame. A saturating
cast from an integer or an IEEE float to an integer always fits the
destination range, including for NaNs. The proof uses Rattle's conversion
and checks both endpoints of each integer type. The same operand
and type checks also apply to truncating integer and Boolean casts.
For a strict rounding cast to binary32 or binary64, the [conversion
proof](../Rust/Proofs/Coverage/Floating.lean) shows that every integer
produces encodable bits and never produces a NaN. The proof includes
overflow to infinity. A floating operand can be NaN, so the same rule
cannot justify a strict conversion of arbitrary floating inputs.

An assignment with internal choices must produce a defined, typed value
for every possible outcome. Only facts proved for every outcome carry
over to the continuation. [Floating arithmetic](../Rust/Proofs/Coverage/Floating.lean)
uses this rule for Rattle's `.any_nan` addition, subtraction, multiplication
and division on binary32 and binary64 operands. The [encoding bounds](../Rust/Proofs/Coverage/FloatBounds.lean)
cover the arithmetic result and every allowed NaN choice. They establish
representability in Rattle's semantics. Agreement of the arithmetic
with an independent IEEE specification is outside this check.

Checked addition, subtraction and multiplication return a wrapped integer
and an overflow flag. The checker verifies the declared result layout.
For a conditional, each feasible arm must account for the remaining
accesses together with the code after the branch. The [sequencing
proof](../Rust/Proofs/Compatibility/Control/Sequence.lean) preserves
operation responses and choices. Only normal completion enters the
common suffix. A Rattle abort has no normal successor. It can skip
writes in the normal continuation once all reads and pending accesses
have been checked. Its exact kind must appear in the effect interface,
and `SoundCalls` requires the enclosing claim to allow that effect.
Constant and layout queries must
produce a representable word in the selected target.

A conversion from a pointer to an integer can perform a memory operation.
The [primitive contract](../Rust/Logic/Typing/References/Contracts.lean) for
`exposeProvenance` requires the Rattle operation rule for exposing each
pointer, preserving the caller's carried resources and any disjoint frame.
The [instruction proof](../Rust/Proofs/Compatibility/Storage/Linear.lean)
checks the denotation and the type of the result for every response.
The address fits a target word because the input pointer is typed.
Reading the same bits with `addr` needs no such contract. Neither
operation grants access to the pointee or permission to recover a pointer
from an integer.

The caller report lists primitive requirements alongside the imports.
Replay recomputes the list from the Rattle body, including instructions
in nested branches. The proof remains conditional on `SoundCalls`.
The [call-only interface](../Rust/Logic/Typing/Boundary.lean) cannot discharge
a memory operation by declaring a function signature.

### Conditional result lifetimes

Among the 249 bodies passing only typing in the default scan, 173 also
satisfy the [transfer check](../Rust/Proofs/Coverage/ResultBounds.lean)
under an explicit lifetime premise. The checker collects input indices
from the links into the returned value and requires every such input to
outlive the result. It checks Copy permissions independently. The TSV
records the required indices in `detail` and leaves `borrow` false.

Run `make rust-corpus-proofs REPLAY_ARGS=--bounds` to replay these 173 pairs
(24 symbolic and 149 concrete). The generated borrow theorem quantifies
over every lifetime relation satisfying the listed bounds. Both judgments
are also checked with exactly those bounds. The links identify sufficient
premises. Establishing them from the original Rust signatures remains open.

### Compiler expectations and expired loans

The 7,027 bodies include all files that the pinned compiler accepted.
The original `cases.jsonl` labels 6,990 bodies `pass` and 34 bodies in
six files `known-bug`. It labels three more bodies `fail`, all from
`static/static-extern-type.rs`. That source uses a `build-pass` directive.
The [caller scan](../tools/check_caller_judgments.py) prints the paired
count for each group. These labels describe files. A helper can satisfy
both judgments even if another function in its file uses an expired
reference.

The joined scan covers 6,941 of the 6,990 `pass` bodies, 29 of the 34
`known-bug` bodies and all three `fail` bodies. An explicit requirement
in a paired row remains a premise of the kernel proof.

Three accepted `main` functions use a reference after its owner is
dropped. The scan requires each to reach typing and borrow checking
and leaves it in the unpaired count. Accepting any of these as
borrow-safe fails the regression check.

| Capture and body | Source in the pinned Rust UI tests | Rust issue |
| --- | --- | --- |
| `2261:6` | `implied-bounds/dyn-erasure-no-tait.rs` | #112905 |
| `2262:4` | `implied-bounds/dyn-erasure-tait.rs` | #112905 |
| `2278:4` | `implied-bounds/implied-bounds-on-trait-hierarchy-2.rs` | #84591 |

Run `make rust-expired-loans` to replay these three cases in Lean.
The [replay](../tests/rust/ExpiredLoans.lean.in) imports the emitted
Rattle caller with explicit effects, recomputes the source projection
and proposes the ordinary loan schedule. The [path checker](../Rust/Proofs/Coverage/Expired.lean)
finds an input invalidated by expiry, checks reachability from entry
and proves that the route violates the required origin condition.
This establishes `¬ Checks src f g` for that schedule. A proof of
`¬ BorrowSafe src f` would have to exclude every possible schedule.

## Caller interfaces

Run `make rust-caller-scan` to emit each caller independently and
`make rust-corpus-proofs REPLAY_ARGS=--callers` for the additional
proofs that need no result lifetime bounds. Use `REPLAY_ARGS='--callers --bounds'`
to replay caller proofs requiring explicit lifetime bounds.
The [emitter](../Rust/Translation/Projection/Caller.lean) gives each
imported compiler type slot its own Rattle identity. An unwind-reporting
entry returns an outcome. Each signature is read in the caller's type
environment after erasure. The image contains only the caller, its
type declarations and required dispatch tables. No imported implementation is emitted.

The [evidence exporter](../tools/project_judgment_evidence.py) replays
the pinned compiler and UI sources for the 1,734 accepted captures. It
checks every original JSON value for equality before using the additional
facts in `build/judgment-evidence/captures`. They record writable local
bindings, Copy evidence for nominal types, closures and coroutine closures,
the compiler identity of `ManuallyDrop`, sized opaque families, function
lifetime hints, and the principal trait and declared method count for
trait objects. An object with only auto traits
uses a marker with zero methods. A projection through a closure capture or enum variant
uses the field type at that exact path. Binding mutability stops at
dereferences. A write through references requires mutable access along
the full path. The borrow projection retains the opaque origin family
independently of the wide pointer representation.

For a reference or raw pointer to a struct with a dynamically sized
last field, the emitter follows the final field through nested structs
to determine the metadata word. A slice tail supplies a length and
a trait object tail supplies a table pointer. The data word retains
the nullability of the pointer. The emitter supplies no by-value
layout for the unsized struct.

An unsizing through nominal structs checks the name, arity and unchanged
prefix at each level. The original address still names the whole struct.
The final array supplies the length for a slice. For a trait object,
the [emitter](../Rust/Translation/Emit/Assignments.lean) requests a witness
for the concrete tail and its interface. Open witnesses remain table
requirements. An existing wide pointer can retain its two words when
the principal trait, method count, pointer kind and interned Rattle
type agree. A product surrounding this pointer must have exactly one
changing field apart from erased unit markers. This check establishes
no Rust auto-trait bound.

For a by-value product the same field condition also supports building
new metadata. The emitter evaluates the operand once, takes each
declared field exactly once, changes the selected field recursively
and rebuilds the product. This is part of the trusted translation. In
`1590:0` the field extraction is an intermediate operation in a longer
expression. The symbolic proof uses the same computation rule as for
other intermediate results, after checking the field and active variant.

A shared reference to a uniquely initialized owner can use its
concrete layout after unsizing. It retains the outer loan even when
that layout has no inner references. Ambiguous assignments, mutable
borrows of the owner or escapes of its address prevent this refinement.

A reborrow through a chain of one-field products can use the original
header. Each projection must select the sole declared field with its
exact type. For a reference-free slice the source loan covers the
whole referent, including all its elements. A shared reborrow that
carries nested references records the selected field first, then the
whole referent under the same key. Typing checks both header words,
the source, the key and the complete chain of field-zero selections.
Borrow safety requires the same enclosing lenders and exactly the
same reference components on both paths. The field supplies each
nested origin and the enclosing loan prevents conflicting writes.
For instance, `1761:1` retains the mutable reference inside a slice
and inside a trait-object wrapper. The erased loan table requires an
explicit unsizing for the latter. Exclusive access, an extra reference
in a sibling or a further dereference cannot use this shared rule.
A prefix field would require independent evidence of the tail offset. These representation
choices are part of the trusted Rust projection. The kernel checks
the resulting Rattle operations and loan events.

A binding may permit an exclusive loan without permitting reassignment.
The source supplies this permission for a specific loan key. For a
unique closure capture the projection checks the expanded statement
number, the binding and its mutable reference type. The loan must
still respect initialization and every live loan. The permission
does not justify another borrow, destruction or a write to the binding.

The [binding exporter](../tools/mir-export/src/bindings.rs) recovers
storage lifetimes for 491 immutable loop slots in 117 bodies. A
`renewedLocals` entry permits new whole-slot initializations. It gives
no field or dereference permission. The exporter excludes parameters
and the return slot. Only whole assignments and call destinations can
initialize a slot. A drop can consume a value. Other direct mutations,
including exclusive borrows, disqualify the slot.

The exporter checks every path from an initializer back to any
initializer of that slot, including itself. It can check for a fresh
`StorageLive` in the optimized body or recover this fact before
optimization. It collects the early facts after macro expansion because
analysis can consume a coroutine's early MIR. It runs the compiler's
full analysis before exporting the optimized bodies. To use an early
fact, it matches the declaration, type and complete sequence of
initializer source locations. Calls use the compiler's call span,
following inline scopes back to the caller. Duplicate locations
require a matching sequence of direct callee identities. Each match
must be unique in both bodies.

For a scalar or raw pointer introduced by inlining, the exporter also
checks whether one whole assignment dominates every read. Every path
back to the assignment must leave the defining inline call at a
terminator. The slot cannot be borrowed or addressed. Reading a pointer
to access its pointee is allowed. A slot with a debug binding must be
the unique raw representation of a renewed reference, with matching
name, source location, pointee type and mutability. These compiler
facts about slot reuse are trusted projection data. The borrow judgment
still checks the accesses, loans and lifetimes through each pointer.

Scalar replacement can also reuse a private integer temporary for a
field of a mutable local, such as the counter of a range iterator.
The exporter records the slot and original field path in
`mutableFragments`. It requires a unique pre-optimization declaration
with the same name, source information and type, a single debug view
of the optimized slot, a field-only path ending in the slot type,
and repeated whole-slot assignments. Taking the slot's address,
borrowing it or accessing subfields disqualifies it. The compiler
attests this correspondence. Lean checks the integer type, local
index and disjointness from the mutable and renewed tables before
granting writes to the whole slot.

The [permission projection](../Rust/Proofs/Coverage/Permissions.lean)
also recognizes the private registers appended by the [reborrow
expansion](../Rust/Translation/Projection/Reborrow.lean). A new iteration
can assign the register again. Its number must lie past the original
locals and within the checked expansion. The permission applies to the
whole register. Fields, dereferences and the original binding retain
their own checks.

The [caller projection](../Rust/Translation/Projection/Caller.lean) can
omit a temporary's physical storage boundaries. Each block must contain
only storage markers for that temporary or initialize it in full after
`StorageLive`, followed by whole-value copies and an optional final move.
The checker rejects uses of an incoming value, partial accesses, address
escapes, diagnostic reads and call destinations. Parameters, the return
slot and bodies with inline assembly are excluded. `privateValue_shape`
checks the allowed sequence of uses. This change to the emitted body is
part of the trusted Rust projection. The source loan check retains the
original storage and lifetime events.

The [open linker](../Rust/Translation/Projection/LinkOpen.lean) keeps
the original borrow projection when lowering transparent wrappers and
array repeats. It resolves the repeat's constant slot to the checked
length or binder for emission. For a concrete repeat, Lean checks the
element layout and total size once. A proof by induction supplies the
field count and order for every length. A nonempty array spill also
requires an element that decodes after a store.

For a `MaybeUninit` component the value is a list of bytes. The
[storage proof](../Rust/Proofs/Coverage/Spills.lean) checks that the inner
type has a layout, then proves that decoding the stored bytes recovers
the exact list, including provenance and uninitialized bytes. A field
load sees only the bytes inside its own layout. No claim about the validity
of an inner value follows. Both facts apply inside arrays and aggregates.

A fieldless enum literal is an integer in the imported MIR. The
[operand emitter](../Rust/Translation/Emit/Places.lean) decodes the
integer to a constructor index and emits a nullary Rattle constructor.
Ordinal tags require an in-range index. Declared tags require a unique
matching code at the declared width, with sign extension for a signed
representation. For fieldless enums with nonordinal codes and no
explicit integer representation, the [exporter](../tools/mir-export/src/types.rs)
projects the width and signedness of rustc's direct tag. Older captures
that recorded only the arities assume ordinal codes and need recapture
if the declarations used different values. Payloads and niche encodings
are outside this conversion.

A coroutine constructor uses the declared
frame and checks the capture types and saved slots. A zero-sized
constant uses the same [singleton construction](../Rust/Translation/Emit/Singletons.lean)
as a compiler-elided result. It can build products recursively and
materialize function items in value position. A variant needs a value
for each required field, including fields of nested products, sums and
nonempty arrays. The [constructor selection proof](../Rust/Proofs/Embedding/Singletons.lean)
shows that every variant with available fields must have the selected
tag and field list, under these two structural requirements on values.
An empty array needs no element. The search declines to infer emptiness
from a pointee, union, suspension slot or missing metadata. Construction
requires a single surviving tag with singleton fields. Direct calls still use the function
item's original identity. When normalized fields have distinct slots,
the emitter compares their nominal structure, array lengths and element
types. Boxes require identical pointee slots. Function pointers require
the same parameter and result slots. A subtype cast between shared
references can also use this comparison for their pointees. This check
retains the pointer kind and does not justify changes of mutability.

In optimized bodies, a zero-sized literal can also replace a parameter
that has no constructor or a union whose members are all fieldless
types with no constructors. The [argument projection](../Rust/Translation/Projection/Singletons.lean)
can recover a copy from an unused parameter of the exact same type
slot. Both projections include the read. The check excludes any earlier
or later use of the parameter, including storage boundaries, indices,
diagnostics and call outputs. It keeps a union opaque and does not
infer that the union itself is empty. The correspondence between the
original literal and this copy relies on the projected zero-size and
type metadata.

A compiler-elided result can also be a product containing empty markers.
The value projection restores their unit representation and checks the
same singleton criterion. The loan projection records the return-place
write and checks that every hidden component can be absent. It uses
the ordinary zero-sized assignment routes. A stored lender, a plain
unit return, or an explicit definition of the result prevents this step.
A nullary constructor of an empty marker has the same inactive paths
as its zero-sized constant. The check requires the declared marker,
variant zero and no operands or active union field. A wrapper must
still supply its own fields.

A used local can also have a [missing singleton definition](../Rust/Translation/Projection/Singletons.lean)
in optimized input. The caller preserves the original binding indices
and inserts the same constructors into both projections. It skips locals
with a definition, a storage boundary or an ambiguous value, and skips
functions containing assembly. Ordinary uses need one constructor at
entry, so a back edge to entry prevents that reconstruction.
For products containing erased markers, the singleton check uses their
unit representation only when the source projection can identify the
inactive fields. The inserted initializer keeps the original type and
provides no usable reference.

If the local appears only in whole, consuming drops, the caller inserts
its constructor at the start of each dropping block. Each visit to the
block supplies a new value. The [permission check](../Rust/Proofs/Coverage/Permissions.lean)
compares the original and projected blocks and checks the exact
constructor at every such site before allowing repeated whole-local
assignments. Projected field permissions stay unchanged. Global
statement keys shift by all preceding insertions and local event
offsets by the insertions in their own block. This reconstruction is
part of the trusted Rust projection.

The [union projection](../Rust/Translation/Projection/Unions.lean)
can represent a union with one declared member as a nominal Rattle
product. It checks the type slot and a fresh product name and requires
constructors to supply exactly that member at its declared type. An
empty or singleton member stays abstract so the union cannot justify
an unreachable block or an implicit initializer. This translation is
part of the driver's trusted representation of Rust values. The proof
checks Rattle instructions and makes no claim about the binary layout
chosen by rustc. The loan projection uses the original declaration,
assigning the sole field its own path and overlapping all views of a
multi-member union, including those with equal field types.

An output cell can use the same representation when exactly one
member carries data and the other members are unit. The driver requires
a direct write of that member and rejects other projections, unhandled
explicit extents and storage in a by-value local. It translates the
written member to field zero, matching the overlapping path in the
loan projection. The Rattle typing proof still needs storage for the
declared member type. A unit member provides no initialization fact.

The same nominal projection applies to a locally constructed union
when every constructor selects one declaration and every use respects
that selection. The driver checks projections in cleanup blocks, call
outputs and assertion diagnostics as well as ordinary operands. A field
read must use the original field zero. Other active indices can be
normalized only for whole-value transport. In that case a reference or
call may expose the whole value only if the selected representation
covers all alternatives. This includes the typed clone interface in
`4198:6`. Its result must obey the selected representation. Entry
parameters, raw pointers, layout observations and transmutations through
enclosing storage prevent the refinement. `4232:1` keeps all unions
local and projects the same initialized member throughout. This is
a restriction on the driver's abstraction, with no license to reinterpret
an arbitrary union value or to split its loan paths.

For closed unions, the projection driver also imports the compiler's
size and alignment. A selected member at offset zero can carry a
zero-length array as an alignment marker if the resulting size and
alignment agree with the imported extent. This matters for the natural
and packed versions of the same member table. The marker contributes
no initialized bytes. This layout information belongs to the trusted
projection, and the Rattle checker still checks all memory accesses.

A private value with changing active members can use a tagged product
when each projected use follows the matching definition in its block.
The projection checks moves, calls and storage boundaries. A local
with overlapping views can instead occupy a single carrier. The
constructor initializes the carrier, full-width conversions are Rattle
transmutes and partial accesses start at the same address. The loan
projection still treats the views as overlapping. The driver records
these places in `RegisterTypes.overlapping` from the access projection
before the carrier choice. On a stack read or update the checker uses
that name for the by-value suffix. It still checks the original field
address and byte interval. The name cannot absorb another local, a
pointer crossing or a pending base path. A fitting byte range
alone provides no proof of initialization or validity. An opaque field
of a by-value enclosing local can request an explicit representation
even when the compiler did not mark its own slot sized. Pointer targets
and unused declarations cannot justify this request.

An incoming union or an allocation-backed constant can also supply a
single scalar view when all reads select that same type. The projection
checks the compiler's extent, each member selection, all assignments,
and uses in diagnostics and call destinations. A conflicting view,
address use or whole-value escape blocks this inference. The constant
provider owes a value of the selected type. For copies through a shared
union path the checker requires a Copy declaration or structural proof
for every selected member. Copying the whole union needs separate evidence.

Across 46 additional pairs the value of a union or a sized opaque family
uses a type parameter. The `representations` column maps each such slot
to the corresponding binder in Rattle. Replay checks this mapping in
the kernel. The borrow projection retains the original family or union
and all its overlapping fields.

When a call can unwind, the source projection can put its operands and
result on separate success and unwind rows. The pending count includes
those rows as well as the original blocks. The scanner records the row
indices in `detail` and requires all these routes to resolve for a pair.

The separate run lowers 7,027 callers. One unpaired caller, `1746:0`,
still needs an effect for the transfer from an exclusive input. All
paired callers resolve their effect rows under the listed contracts.
The joined results contain 5,007 additional pairs.
Of these, 3,345 use direct imports, 1,679 use constant imports and 735 need
result lifetime bounds. Eight use `addressBinding` declarations and five
use `resultTags` to specify a family of possible result cells. These
groups overlap. The join checks
the original identities and counts each body once. See `build/judgments-callers.tsv` and `build/judgments-additional.tsv`.
The `imports` field records the Rattle ID, compiler definition, type slot,
name and reporting convention. Each generated namespace exposes
`requirements` with the full parameter and result types.

A `nullaryResult` request specifies the variant of a fieldless result
at a normal direct entry. The driver proposes it only after the weaker
contracts fail and the captured callee has a single return block that
constructs that value. The provider still owes the exact Rattle result
at every normal return. Replay recomputes and checks the requested pairs
of entries and variants. An exact result can supply a register value or
a tag at a stack destination. Dispatch checks the proposed tag on every
incoming edge before omitting a successor. In `2232:2`, this excludes
the branch that would move an inactive payload. Loan checking uses the
same reduced graph and requires every remaining transfer to be valid.

A `normalGuard` records the provider, block, argument index and variant.
The provider owes a postcondition on every normal return. The specified
argument must have had that variant at the call. For example, in
`2570:0`, returning normally from `Option::unwrap` requires `Some`.
A constructor seen in the source only suggests this contract. Rattle
typing checks the actual operand reads, signature and destination, and
must prove that the postcondition contradicts the incoming facts on
every path to the call. Only then may the caller omit the normal
successor. The loan projection keeps argument reads and call effects.
Replay checks the exact conditions against the caller. With
`--source-rows`, the projection of those effects and edges remains
an assumption.

For inline assembly, `assemblyBlock` replaces the compiler definition.
The type slot belongs to the emitted caller. Each site has a distinct
Rattle entry and replay checks the exact block and entry pairs. The
provider must implement the template, operands, options and clobbers of
that block in the original body. It must preserve framed storage and
reference origins and retain no references. The check accepts one scalar
register output, a single normal successor and no unwind route. The
result is conditional on this contract.

In 91 additional pairs, `exclusiveCell` records a mutable static.
The pointer literal must name the local storage slot that resolves to
the compiler allocation. The slot number and allocation ID can differ.
The imported address must point at an initialized cell of the declared
type in the caller's protected resources. The provider preserves the
whole share across calls. A store through a copy of that pointer must
restore the cell type. A shared result only permits reads. The proof
driver checks the identifiers and type slots in `recordedExclusive`.

For a returned thin mutable reference or box, `exclusiveResult` names
the cell type that the provider must publish with a full share. The
provider must restore the invariant with initialized storage at that
address and supply the extent of the cell. The caller checks the path
and layout of each write and restores the cell type. This contract
requires a non-reporting entry and matching source slots and cell types
at all its uses. Only then can the full share replace a read share for
that entry. When a pointer is reloaded into a new register, a store uses
the same source name as a read and still requires the full share.
A borrow through the same pointer can name the original owner and
its full payload path. The address still checks against the physical
pointer, and the loan and any later activation use the source name.
Overwriting the saved pointer invalidates its link. Replay compares
`recordedMutableResults` with the selected contracts. The `owners`
profile requests full shares for initialized boxes only after trying
read shares, including when other results require exclusive access.

Concrete and generic bodies use the same `Scan.publishedRules` table.
For a generic body the permission refers to the declared type slot.
The proof resolves that type and checks the location of each store
in every admissible instantiation. Two slots that happen to agree in
the sample instantiation remain distinct. In `1716:0` the caller reads
the first field through a shared result, then uses an exclusive result
of `DerefMut` to write that field or borrow another field mutably.
The proof also requires input zero to outlive the result.

A local assigned only the base of one mutable static can name its
payload at `field 1` for reads, writes and shared loans. This requires a
cell without reference components and a pointer local whose address
never escapes.
The typing proof follows the imported pointer across copies and keeps
the path while a computed address is pending. It checks the parent type
and the byte offsets for nested stores. For a single binding the
projection rules out subsequent writes through other raw pointers,
including cleanup edges and loops back to an earlier statement.

Multiple bindings may name overlapping external storage. The source
judgment records their payload paths in `Source.storageGroups`. During a
loan, `CompatibleStorage` forbids writes through another member of the
group. An active exclusive loan also forbids reads. A reservation still
permits shared reads. Ordinary place checks protect the loan's own
binding when it is the only member on that register. Reading the
pointer header does not read the payload.

The driver uses a group for a raw borrow only when it can trace every
raw dereference base to a stable, zero-offset static binding. It puts
all such payloads in one group, even for distinct allocation indices.
Loan search can propose an end before a conflicting use through another
binding. Replay checks the same active keys along each incoming edge,
including any later uses of children. In `4052:2` this allows a store
through a second binding after the first binding's loan ends. The
contract provider must still supply typed storage and protect it across
calls. Supplying access rows keeps the original group metadata.

In 556 additional pairs the caller requires a read share for imported
constants or pointers returned by direct calls. The emitter
retains the original destination type before erasing a pointer. It can
offer a shared return contract only when every use of the same entry
agrees on the cell type. The reporting entry has a distinct outcome type.
The `sharedCell` field names the pointee type slot and
`recordedCells` checks the list of entries and slots. Each such provider
must restore an invariant containing readable storage at the returned
address for the instantiated cell type. The provider also guarantees
representable non-null addresses through the end of that cell, including
the one-past address. This lets the caller take a field address. The
invariant is independent of the caller's stack contents. A load or tag
read can select a product field inside the published cell. The checker
matches the source dereference, field type and cumulative byte offset.
No write permission is supplied. This contract is selected only after
the ordinary caller check fails.

For an initialized payload returned through a thin owning pointer, the
provider can offer the same read share. The source supplies the payload
path. A raw copy preserves its address equality with the live owner
across blocks. A read through the copy must match both the source path
and the published cell, including any offset into the cell. Replacing
the owner invalidates this equality. This promise gives no release
permission and excludes uninitialized payloads.

In 108 additional pairs the caller needs a read share for a reference
inside a returned value. The `sharedFields` list pairs each sequence of
variant and field indices with a pointee slot. The kernel compares it
with `Scan.viewCells` in `recordedViews`. The provider must supply a share
for each listed reference present in the actual result. A reporting
entry prefixes the path with variant one, field zero, so a panic carries
no such obligation. The [execution proof](../Rust/Proofs/Compatibility/Storage/Linear.lean)
follows the actual constructor through copies, extractions and control
flow. It needs a live pointer before using the share. The checker tries
whole-result contracts first.

In 18 additional pairs the provider must offer a full share for a mutable
reference at a specific result path. The caller records paths and slots separately
in `exclusiveFields`. All uses of an entry must agree on the reporting
wrapper, paths, slots, types and permissions. Replay checks the full
shares against `recordedExclusiveFields`. An inactive variant carries no
obligation. On an active path a store needs the full share at that path
and must restore the cell type. A shared sibling retains read access only.
The driver tries the read-only contracts first.

A read from an enum needs no tag assumption when every constructor
supplies a field of the same type at the same position and byte offset.
The proof checks the field layout and decoding rule separately for
each constructor. This gives no permission to overwrite a payload or
to treat a particular constructor as active.

At a join the checker can keep a different base register for each
incoming field address. Each predecessor must supply a live base and
the matching publication. Overwriting the base invalidates the address
link. The proof checks every incoming alternative, including back edges.

Spilling a pointer into a stack slot can instead record its offset from
an explicitly published pointer. Each incoming path must supply its own
saved fields. Reloading a field requires the same publication and a
checked projection at the combined byte offset inside the original cell.
This evidence suffices for a read. It grants no ownership or write access.

A pointer displaced from an input holder can also survive a spill.
The saved observation identifies the parameter, the holder and the
displacement. A reload can recover a register-relative address only
when a live register still holds the base of that same holder. A pointer
obtained from a cell inside the holder can change independently and
does not qualify. A read or write through the restored address still
needs the corresponding permission and a valid field projection.

In 97 additional pairs a provider transfers writable storage on a normal return.
The `writableCell` field records the source type slot and the field
indices of the owned payload. The `recordedStorage` check compares
these with the imported declarations. For a boxed uninitialized value
the path enters the box payload and the value field of the wrapper.
For a reporting entry the pointer is in field zero of variant one.
The transfer applies only to that component. The success arm binds the
payload as its owner and the unwind arm gets no bytes.
The call must supply aligned bytes with a full write share at the
returned pointer. The caller keeps these bytes separate from its stack
and input cells across jumps and calls. A store must match the source
owner, field path and cell type and prove that the new value encodes.
The storage premise alone does not permit a load or deallocation.

For a generic caller, the rule records the symbolic cell type. Each
admissible substitution must resolve that type and provide a layout
and an encoding for stored values. The checker follows the pointer
from the allocation to the store, checking that the original owner is
still live and the type matches the store in every such substitution.
The concrete layout witness cannot equate distinct type parameters.
Cases `1378:0` and `2329:4` exercise these conditional proofs.

In 21 additional pairs the caller imports thread-local storage. A nullary
function supplies the address of the initialized object for the current
thread. Each definition has one stable address within that thread.
Replay checks the definition, mutability and type slots in `threadRequirements`.
The borrow route gives each shared component thread duration. A
component behind a pointer requires every enclosing pointer to come
from that same thread-bound result. In `4069:0` the caller copies an
inner reference out of thread-local storage and reads a byte through
it. The copy retains thread duration. The return check rejects an attempt
to export that origin as a program-lifetime reference.

Trait-object coercions can require an external implementation. For 177
additional pairs, the report records the receiver and interface slots,
trait, method count and implementation ID. The kernel compares these
entries with `tableRequirements`. An implementation must supply the
declared table for that receiver. A marker interface can have zero
methods. Dispatch separately checks its method slot. The [address
proof](../Rust/Proofs/Compatibility/Storage/Addresses.lean) covers every
nonzero address the Rattle semantics can choose for a function or table.

For 390 additional pairs the caller declares a drop witness. An
implementation table specifies the normal and unwind-reporting entries
with the receiver type as an argument. The kernel checks
`recordedDrops` against the imported slots and implementation IDs.
A [static method](../Rust/Logic/Typing/Storage/Linear/Operands.lean) call must resolve
through the actual environment, including the trait and slot. Each
callee must honor the chosen ABI and preserve the caller's framed
storage. This contract does not cover a destructor that needs ownership
of the slot's contents. No drop body is supplied by the checker.

The open caller also has a separate import for an allocator's owning
release. The driver moves the complete `Box` value into the Rattle call.
This move needs no stack allocation for the owner itself. Taking the
owner's address, updating one of its fields or using explicit storage
markers can still require a stack slot.
For a slice or trait object this includes the length or method table.
The `releaseOwner` and `element` slots identify the owner and its payload.
Replay checks the entry, both slots and the reporting flag against
`releaseRequirements`. A normal entry returns unit. A reporting entry
returns a Boolean that feeds the existing panic and cleanup branches.
The provider must destroy the payload, release exactly the owned
allocation on both exits and preserve the caller's framed resources.
The conditional proof covers the Rattle caller with that interface.

An owner may transfer an exclusive reference before deallocation.
The projection checks the original pointer, field path, destination
and release argument in the same Rattle arm. The transferred pointer
can supply a later load, including a reborrow for the return value.
The source retains these intervening events in order. No intervening
assignment may change the owner, its stack home, the original pointer,
the transferred pointer or the dispatch register. A move of the
allocation pointer and retirement of the owner then invalidate the
whole binding.
For each such release, `unreadReleases` records the source block and
import entry. Replay checks both numbers. At these sites the provider
must release the allocation without observing the transferred field
on either exit. The contract for any remaining live fields still
applies.

Proposals follow copies and stack reloads to find pointer slots in
the input footprint. For a load through an alias, typing proves the
location at the original holder and the sum of both offsets. A path
naming a by-value allocation applies to that allocation alone. A
reference removed from it has its own binding. The return loan must
still pass the escape check with its full lender chain.

This transfer can also start in a product field. The same source
path must lead to the allocation in both the payload move and the
header move. Replay retains a separate pointer read when the source
projection includes one. For a spilled argument, the release loads
the exact field from the parameter's stack home. The surrounding
product is retired after that header move. A reporting release must
check its result even when a panic simply aborts.

A second form of `unreadReleases` covers an owner with a boxed field
and reference fields elsewhere in the same product. Replay checks the
stack slot, physical field load, release argument, provider and exits.
Every reference component must be disjoint from the loaded field,
including its payload. The move consumes the whole owner. The release
provider must leave the sibling references unread on both exits.
The typed Rattle call and its reporting behavior remain in the proof.

A cleanup call may instead consume the owner through an exclusive
reference to its allocation header. `headerReleases` records every
such block and direct import entry. Replay recomputes the sites and
checks the provider identity, single receiver and Rattle arm through
the jump. For a reporting provider it checks both outgoing jumps and
the register receiving the normal result. The provider must use only
the header, release its allocation, retain no reference and leave all
payload fields unread on both exits.

An owner can carry an allocator that the pointer representation hides.
In `1669:4`, the three `allocatorDrop` sites pass the remaining owner
handle to a provider. The provider must drop only the allocator and
must preserve the handle's identity across the earlier payload release.
Releasing the payload a second time would violate this contract. Both
the value and loan projections consume the whole handle. The
[projection](../Rust/Translation/Projection/OwnerDrops.lean) requires
a final field drop with no replacement and a reference-free payload.

The checker requires the header to be initialized and grants exclusivity
only for that loan key. In a reporting call, the common row lends the
header and each outcome consumes the receiver. Only the normal edge
writes the unit result. If the payload contains references, the call
must have no other transfers or constraints. Its consuming route can
then mark the nested payload components unread. The receiver itself
must still be live. Once the loan ends, retirement on either edge
conflicts with any surviving payload loan and prevents a second use.

When the owner occupies one field, the projected event names that
field on both exits. The header loan extends its path by field zero.
Replay checks the separate read of any enclosing allocation pointer
and matches the physical field projection to the same owner and
receiver. A partial storage end needs a component of the register or
of the initialized stack home. For an allocation the home must still
contain the recorded publication, with the declared payload path and
a checked component of its type.

Retirement clears origins and lifetime bounds only under the retired
path. A loan of a disjoint sibling can remain live. A loan of an
ancestor or descendant blocks retirement, including additional paths
protected by a multipart loan. An external pointee can outlive the
reference slot itself. The checker rejects retirement through a
dereference.

A return through a mutable holder can instead reborrow a reference
stored in a field. The checker follows both dereferences. With no
named return region, the result requires an explicit outlives bound
for every input on which it depends, including enclosing lenders.
The linked driver emits the method dispatch or page unmapping itself,
and those operations still require independent verification.

A projected in-place drop may pass a pending pointer to the consumed
object or one of its fields. The rest of the receiver path cannot
cross another dereference. Borrow checking requires a writable path
rooted in an exclusive input and live reference components. It retires
the destroyed subtree and its lenders' views, keeping loan keys active
until their ends. The Rust driver recognizes declared captures and saved
fields of a coroutine frame, keeping the state word separate. The
suspension map selects an optional field after the captures. Its
`Some` payload has the same path in the Rattle projection, the
owner's footprint and the caller's inactive-field contract. For a
reference-free payload a destructive read can supply a single pending
operand. The load must name the consumed path exactly. The source
projection validates each product field and fixed array index below the
capture or saved slot. It cannot cross a second pointer, take the state
word or transfer a reference without checking its origin. A later use
of the consumed slot requires reinitialization.

For a drop followed by replacement through a mutable reference, the driver
requires the replacement marker and checks the destination on both
normal and cleanup edges. The same exclusive loan can cover destruction
and restoration when each successor immediately reloads the same pointer
from a fixed field. The projector checks types, a unique predecessor
for each successor and the absence of any other use of the temporary.
An escaping unwind, an intervening read of the old value or a store
to a different destination prevents this treatment.

A replacement can lower to a direct jump to the store. The caller
checker verifies the Rattle block, program counter and target, the
absence of a drop effect and the restoration checks on every returning
edge. The block can also form the exclusive pointer to a stack slot
before the jump. The remaining instructions may compute other values
and store them in independent stack slots. They cannot read memory,
use the old base or pointer, or overwrite either register. In both cases
the source projection omits the separate destruction event. It keeps
the other accesses and the lifetime obligations of the replacing writes. The report lists the block in
`discards`. When cleanup flags distinguish paths, the checker can
partition the refined graph by live loans before replay. If a different
component is transferred into caller storage, replay checks the exact
store bounds and retained loans on this same graph. For example,
`1746:0` needs both header release contracts and bounds on the
contents stored through the original receiver.

When Rattle reloads the pointer for the store, typing can match it to
an earlier live register whose link proves the same protected input
and byte offset. The original parameter must still be live and unchanged.
A hidden or pending register cannot stand in for that binding. The
erased drop of a loaded pointee additionally requires the exclusive
nested cell contract. The store must independently show that its
operand fits the declared type and its destination is writable.

For `discards=[…] graph` replay checks the listed drop arms against the
Rattle dispatcher, including the destination register and block number.
A direct jump to the declared successor may follow independent register
assignments or writes into local stack slots. The checker excludes
parameter spills and requires an address computed for a store to be
used by the next instruction. These computations retain their own
source events and cannot read or change the owner or program counter.
Each array write still requires its index and access proofs. The source
rows move the whole owned place. The move requires a live, initialized
value and excludes conflicting loans. Its consuming
route records the nested reference components the operation leaves
unread. Each must belong to the input and be a declared reference field.
The rule cannot skip the root or allow a copy, writeback or return value.

If a field transfer immediately precedes the jump, the checker requires
a private owner, a mutable reference field and a matching Rattle field
read. Only the register transfer can follow that read before the jump.
The access trace moves the field to its destination and deinitializes
the owner. This checks conflicting loans while permitting the field to
be uninitialized when the owner expires. A second read, replacement
drop, call or conditional excludes this case. Both checks describe the
emitted Rattle program only. They establish no property of a destructor
that the driver did not emit.

When the open export supplies a storage slot without an initializer,
the caller emits a nullary import for that access. The TSV records the
original constant and storage entry alongside the Rattle ID. Each
`constantRequirements` entry identifies the declared result type.
Providers must honor the exact slot, offset, slice metadata and provenance,
including consistency across uses. The proof checks the signature and
requires the call to restore the caller's resources. A call returning a
type with no encodable constructor cannot reach its continuation. The
[elimination proof](../Rust/Proofs/Compatibility/Storage/Linear.lean)
uses a contradiction from a typed return value. This does not justify
an arbitrary unreachable instruction.

The caller run starts from the [scoped projection profile](rust-coverage.md#measured-coverage-with-explicit-contracts).
This assumes the selected library, constructor and scope summaries hold on
the specified exits, including preservation of origins and exclusions on
retained references. The [typing proof](../Rust/Proofs/Coverage/Callers.lean)
checks the operand and destination types against the ABI. Compatibility
still requires the imported implementations to satisfy the call contracts.
The proof does not establish external behavior or validate the projected
source facts. Unresolved effects cannot supply a paired success.

Among the additional pairs, 1,200 use supplementary contracts at 2,058 sites,
including 728 with result transfers. The [conditional caller](../Rust/Translation/Projection/Obligations.lean)
lists extra assumptions in the `effects` column. Each applies to every
target at its block, including indirect or trait calls. The callee must
retain no borrowed input except through the specified returns and preserve
reference origins in reachable storage on both exits, with one explicit
exception for destructive extraction on normal return.

An `extract` contract transfers an entire optional payload from a consumed
exclusive receiver to the result. On normal return the provider must leave
the option empty and transfer each active reference at its exact relative
path. On unwind it must preserve the original origins. The checker requires
a single moved receiver, conditional payload components, a distinct result
and no other effects. Effect resolution uses the same expanded receiver
as the transfer. An opened recursive owner can expose one additional
layer on that receiver and on the result.

After extraction, the old payload bindings remain invalid when the loan
ends. For one exclusive reborrow of the entire referent, the checker can
preserve the parent pointer and its own lifetime bounds. Every component
behind it must be conditional. Only previously tracked cells become
absent. A replacement must establish fresh bindings for those cells.
A move out of a saved field retains its position in the transfer and
needs destructive-transfer permission, including for fields without
references. An in-place drop remains a separate destruction event.

A unique match of the declared result type and paths can identify a
whole argument or its referent. A direct transfer also requires identical access modes
and family keys at every component. For example, a shared borrow can
hide the exclusive family of its pointee even when the projected paths
agree. Across changes of container the resolver lists compatible
input components. When all candidate shared references lie behind a
single candidate borrow, the enclosing loan normally limits the
return. A holder with a single declared shared reference can instead
supply a copied reference of matching type or the references inside
a returned view. The provider must establish that those components
are independent of the transient borrow of the holder. A borrow of
the holder itself still limits the view. For independent candidates
with concrete reference types, a unique match for the declared result component proposes a
direct transfer. Overlapping union views and erased types cannot
disambiguate these choices. The provider must justify the transfer
and the absence of dependencies on the other arguments. Remaining
shared alternatives must agree under the flow rules or pass a separate
flow check for each possible selection. Exclusive sources cannot be
duplicated or selected ambiguously.

A [shared marker](../Rust/Translation/Projection/Import.lean) can represent
the lifetime carried by a raw pointer range. The projection requires a
copyable unit with a hidden `&T` and one matching `*const T` sibling in each record
that contains it. It checks the element type indices, the single variant
and the absence of standalone locals of that marker type. Emission keeps
the unit value. Only the borrow projection carries a shared origin there.
This structural match grants no right to dereference the pointer.

For a slice iterator the provider must link the marker to the source
slice. A provider returning a reference from the iterator must justify
the transfer from the marker, including independence from the short
borrow of the iterator. The caller checks both links. Returning the
iterator or a reference obtained from it can therefore require an input
lifetime bound. These obligations are visible in `effects` and
`outlivesResult`. With `--source-rows`, the driver also supplies the
projection of those links into the rows being checked.

A shared borrow of a product can also carry the lifetime of a hidden
reference through a zero-sized marker. The
[contract search](../Rust/Translation/Projection/Obligations.lean)
checks the single-variant field paths on both sides of the shared
borrow, the marker slot, and the declared type of its hidden payload.
Only a copyable unit marker hiding a matching shared reference can
supply this hint. The marker stays conditional in the borrow projection.
The `lenders` retry asks the provider of a view to justify each transfer behind it
independently of the holder. A provider forwarding an optional input
can also supply the payload through a captured holder. The contract
lists both sources. In `0061:1`, the return consequently needs
`outlivesResult=[0, 1]`. Neither transfer authorizes a raw pointer access.

The same retry can recognize a shared view into a nested product.
The declared referent type must occur at a unique matching prefix
of the input paths. The search follows product fields and shared
references, then matches the relative path and type of each result
component. In `1713:83` the outer view borrows a temporary guard.
The provider must preserve the two references stored inside the view
and their descendants independently of that borrow. An ambiguous
prefix supplies no such proposal. The type match alone proves no
transfer.

For a dynamic type test, a different declared payload slot can
suggest that an optional result is empty. The [library
adapter](../Rust/Translation/Projection/Contracts.lean) follows a shared
borrow to a unique conversion of the boxed payload to a trait object.
It checks the originating and requested type slots, which can still
differ after lifetime erasure. This comparison does not establish
inequality of runtime type identifiers. The provider of
`Any::downcast_ref` must justify the reported `inactive` components on
normal return. If `Option::map` consumes that binding directly on the
success edge, the retry can request the same guarantee for its own
result. A separate write or a different operand prevents this second
proposal. Both obligations appear in the reports for `2350:1` and
`2350:4`. The ordinary projection retains both sites' transfers.

When the signature has a single output lifetime and exactly one input
mentions it at the root of a reference, `returnLender` records the argument
number before erasure. The resolver can propose a shared view of a moved
exclusive input even if a different input has the same erased type as the
result. The provider must justify the view. A lifetime alone establishes
no pointer identity. For a local constructor that always omits a variant,
the ordinary check keeps its inactive components. If that check fails,
the `lenders` profile can request an explicit contract covering the
references of all possible active variants. With a shared input, the
same profile can require a transfer from the argument named by
`returnLender`, even if two arguments have the same erased type.

An optional input may have no lender on a path where the callee
returns a reference. When all visible writes to a local provider's
return register use shared reference constants with program-lifetime
evidence, the [resolver](../Rust/Translation/Projection/Obligations.lean)
can propose a static result. The site must have only shared inputs
without opaque families and a single shared output component.
The provider still owes independence from all inputs on every normal
return. The proposal appears in `effects.statics` and confers no
access on its own.

A [backward search](../Rust/Translation/Projection/Contracts.lean) can
follow the result of a local body through unique assignments to a
shared component behind a borrowed holder. A closure can supply the
same hint when all sites of the call type agree on its capture path.
The [site contract](../Rust/Translation/Projection/Obligations.lean)
requires the selected input field to have the declared reference
type of the result. The provider must justify that origin, including
the lifetime of any shared descendants, independently of the borrow
of the holder. This proposal cannot transfer an exclusive component.
Replay compares the recorded transfers and views with the ones used
by the proof. With `--source-rows`, their projection into the supplied
source rows remains trusted.

When a provider wraps an argument inside a result, its contract can
specify a single product field of the argument's declared type. Every
reference keeps its relative path, mutability, type and family key.
Inference rejects repeated candidate fields, overlapping destinations
and paths through pointers or alternative variants. For a newly created
coroutine, the contract can identify the captures and declare the saved
locals of later suspension states inactive. The provider must establish
this initial state. Replay checks the exact transfers and inactive paths.

An exclusive result can return a view of a field of a moved receiver.
The contract records the argument, result path and field projection.
The [inference](../Rust/Translation/Projection/Obligations.lean)
checks the suffix of each nested reference, including references
described by an opaque family. Even with one candidate receiver, a
nonempty common field projection requires an explicit view. Each nested
reference must remain in the corresponding cell behind the returned
pointer. A view through another pointer can be the only result of
its receiver. Every intermediate pointer must be live and exclusive.
A receiver local to the frame keeps its own loan keys and every key
on the path to the result. Expiry of any one invalidates the view.
The [origin proof](../Rust/Proofs/BorrowSafety/Function.lean) shows
that the root and validity flag stay unchanged. A receiver that can
escape must already cover the intermediate keys. The intermediate roots
must agree with it or refer to independent storage. Neither case permits
a separate transfer, a writeback, a thread-local pointer, or an
additional lender on the path.

For example, in capture 2709, body 0, the `as_mut` provider must return
an exclusive view through the receiver's first field, preserving the
nested reference components. The receiver and its field have different
local loans. Even though the result has the same type as the borrowed
product, the provider cannot move the exclusive field out of the product.
The caller checks the projected view and both loans.

Across the additional pairs, 45 sites require independent shared
storage valid for the program and 5 require fresh exclusive storage.
The provider must justify the duration and independence of each listed
component. A call that takes shared arguments can supply a fresh
exclusive holder containing only program-lifetime references. A call
taking opaque families by value can supply a shared result independent
of every input suffix. In either case the provider must return fully
initialized values. In `regions-mock-codegen.rs`, the caller proofs
for `h` and `g` use this contract. The allocator in that test returns
uninitialized storage. These conditional results do not establish
that the unsafe implementation satisfies the contract.

The [contract search](../Rust/Translation/Projection/Obligations.lean)
can require a consumed exclusive receiver to lend a view to the result.
For a split slice, ordinal paths name the pieces of a partition. The
provider must prove disjointness, including for a remaining subslice.
For several possible exclusive inputs a single projected write to the
return register of a local callee can suggest which field to use. The
argument must be consumed and the reference types must match. The
contract records the field explicitly. The projection alone does not
prove the callee preserves and returns that origin.

At 310 sites the provider must supply an independent exclusive
family at every suffix of the listed key. This includes opaque associated
types with no matching input family. Even if the call takes borrowed
arguments, this contract requires the result to be independent of them,
including any hidden lifetime dependencies. A provider that captures
one of those lifetimes does not satisfy it. A call consuming opaque owners can
also provide a new, independent family. This requires independence even
when multiple input families have the same type. The checker cannot
select an arbitrary source for a transfer. For an exclusive slice view
of an owner, the outer loan must stay live and the provider must
separately account for the entire distinct family of opaque elements.
A matching input family cannot supply this independent grant.

At 151 sites the contract marks components inactive. These include
markers, uninitialized saved fields and empty erased payloads.
For a marker the
contract must cover lifetime dependencies of any raw pointers in its
container.

An exclusive reference to an erased value can itself be live while
the payload carries no loans. In `1643:6`, the provider of
`DerefMut::deref_mut` must establish that the erased closure has no
borrowed captures. The proof requires a consumed receiver, a single
unconditional mutable field and a concrete referent with no borrowed
components. The reported view follows the field and its dereference.
The caller checks both loans and grants no independent family.

A view contract specifies which
exclusive input is reborrowed for each result. If all possible
lenders are behind a single exclusive receiver, the contract can limit
the view to that receiver. This requires the provider to keep the borrowed
data valid for the view. The checker still requires the reborrow and its
duration to be valid, and leaves a simultaneous exclusive transfer open.
These are assumptions about outcomes. The replay checks `recordedEffects` against `effectRequirements`
before proving the judgments on this projection. A client whose callee
changes a stored reference or returns another origin needs a different
contract and proof.

The caller projection can consume a final optimized copy of a
mutable reference, box or aggregate without Copy evidence. This includes
field operands, subtype coercions and an indexed element of an owned
array. For an unknown index the move consumes the entire selected
array. The route checker considers every possible source for the
returned reference. An address of the array or one of its elements
blocks this inference. An address of the pointee behind a typed
reference or raw pointer leaves the holder itself unexposed.
The projection checks the selected operand's
type and requires the entire binding to be dead afterwards. The
[final-use check](../Rust/Translation/Projection/Consumption.lean) rules
out exposed storage and other uses at that site and visits all successors,
including cleanup and back edges. The projected event and its origin
transfer must both use move mode. This supplies no additional Copy permission.

A wrapper may have a copyable machine representation and still carry
an exclusive capability, such as a pointer to a task context. The
projection checks for exclusive components by value and transfers
them on a final use, including a representation-preserving cast.
It excludes components reached through a dereference. A copy of a
shared pointer leaves its referent in place. This also applies when
the shared pointer is itself read through another pointer. The
[operand transfer check](../Rust/Logic/BorrowSafety/Routes.lean) requires
the same shared pointer at the destination and the same relative path
to each exclusive component behind it. It rejects detached components,
additional outputs for the same exclusive component and any write
through a shared receiver.

The caller projection also recognizes two consecutive exclusive field
borrows through identical chains of mutable pointer copies from one
exclusive argument. Each temporary has a single consumer and the
first result local has no exposed address. The check covers cleanup,
diagnostics and index uses. In the absence of explicit reborrow,
activation or lasting-loan hints, it reuses the first chain for both
borrows and puts no-ops at the old copy sites. Both the source and the
emitted code use this rewrite. Its fidelity to the original MIR needs
manual audit. The judgments still check overlap and the two loans' uses.

An optimized load of a mutable reference through a shared parent
can implement a shared reborrow. The [projection](../Rust/Translation/Projection/Caller.lean)
checks the source and destination types and every use of the temporary.
The permitted uses are shared borrows, reads through the temporary,
and forming the constant address of its direct referent. Forming the
address alone grants no permission to read or write raw storage.
If no shared reference type for the payload occurs in the input, the
projector adds it to the source metadata. Existing type indices and
the separate type table used to emit Rattle code stay unchanged.
Returning its value, reassigning it or using it for an exclusive access
prevents this inference. The Rattle load and pointer value are unchanged.
The projected source event borrows through one extra dereference. A
pointer loaded from a stack home can use the same rule when the load is
the only pending read and its source path matches exactly.

The [caller projection](../Rust/Translation/Projection/Caller.lean)
can also follow shared loans through local `*const` values. Every
definition of a tracked pointer must take the direct address of a
shared referent of the same type or copy or move another tracked
pointer. The referent must be thin and contain no borrow components.
A cast for an address check can only supply address bits. The projection
checks call destinations, diagnostic operands and storage boundaries.
It rejects raw parameters as sources, unknown definitions, writes
through a tracked address, and escapes of the raw value.

In capture 1122, body 0, the first address comes from a shared borrow
of one local. The program borrows through that address and then
assigns a different address to the same pointer. The projected copy
retains the original lender for the first borrow. This is a source
projection assumption. The Rattle checker sees the emitted address
instruction, and replay with `--source-rows` takes the supplied
projection as evidence.

An address taken through a shared view can be traced back to the live
reference. For a direct loan of a stack slot, the storage identity can
survive replacement of the value in the slot. The [projection](../Rust/Translation/Projection/Box.lean)
checks a single definition, dominance on all incoming paths, storage
boundaries and intervening changes to the selected headers. It keeps
the pointer read and charges the access to the recovered place. A
projected Box owner can itself depend on an outer Box. The projection
checks the type of each owner and retains both dependencies. A dynamic
array index can identify an owner when a single assignment supplies
a literal in range and the header capture and extraction are adjacent.
The lookup uses the literal for the type and preserves the read of
the original register. A shared temporary can supply a discriminant
read through a dereference if all its uses permit shared access.
These rewrites are part of the trusted Rust projection.

At control-flow joins, the loan scheduler can separate incoming paths
while any holder derived by a reborrow or a component transfer is
still needed. Backward demand only proposes copies of the graph. The
proof checks all incoming loans, active keys and proposed ends on
each copy, including paths that bypass a loan's creation.

Two private copies of the same exclusive field can supply a single
read-modify-write. The [receiver projection](../Rust/Translation/Projection/Caller.lean)
checks both definitions, all uses including diagnostic operands, and
the identical typed source before reusing one temporary. The actual
reads and final store still need permission through that reborrow.

A separate, conditional rule covers addresses supplied by storage
providers. An [address declaration](../Rust/Translation/Projection/AddressBindings.lean)
names a register or a component behind it, a shared or exclusive
permission and an optional input path. The provider must establish that
every initialized use designates this same storage, that the requested
access is compatible with other live storage, and that each declared
lifetime holds. The scan records these assumptions as `addressBinding`
entries. Replay checks the exact list, including the paths of all
borrowed components. Returning an input-derived loan requires the
corresponding result bound. Pointer casts and thin pointer wrappers
can carry a data provider into a new representation. A slice also
requires matching element and pointer types and a length of type
`usize`. Neither metadata nor an integer cast supplies provenance.
Fixed fields carry the provider of their own constructor operand. The
search follows the data operand through raw-pointer offsets, rebuilding
a raw pointer from its dereference, and moving an owning header. None
of these operations establishes bounds, alignment or exclusive access.
An offset still requires the caller's storage contract at the resulting
address and an independent typing proof of the pointer arithmetic.

A raw pointer can pass through a private mutable reference back to a
raw pointer of the same type. The reference must have a single use in
the immediately following assignment, with no use in another block,
a diagnostic or a call output. The new binding inherits the original
provider path. The reference still issues a checked loan. A thin
pointer cast whose temporary is used only to inspect address bits
reads the pointer header. A possible use of its pointee requires the
ordinary read.

A stable input pointer may also carry `borrowedInput` on its exclusive
address declaration. This contract supplies exclusive access to the
cell for the frame. The driver requires a reference-bearing overwrite,
an input bound on the same slot and no independent use of the pointer
value except to inspect its address. The Rattle ABI stays raw. The
loan projection tracks the full borrowed referent and checks the
transfer, store bound and supporting loans at each write. Replay
checks the marked inputs and recomputes their access rows from the
strengthened projection. The original call contracts remain explicit.

A binding without an input path normally permits only frame-local loans.
Three callers also require `throughResult` for specific provider cells.
The provider must support every permitted use of the result, including
its nested components. For a thread-local cell this limits use to the
lifetime of the current thread. A reference with ordinary thread duration
still fails the escape check in `4068:4`. The [component theorem](../Rust/Proofs/BorrowSafety/Origins.lean)
proves `LifetimeBound ∨ ProviderBound` for each unconditional reference.
The input and static lifetime corollaries require an empty list of
result providers.

The projector follows single definitions through inputs, copies,
fixed fields and loads. A call, constant or thread-local provider can
supply a frame-local cell. An address taken from a local loan cannot
use this inference. The checker rejects ambiguous declarations and
leaves typed reference origins and loan expiry intact. Potentially
aliased provider cells share a conflict group. Borrow permission does
not allow copying or overwriting a protected reference component
through the raw pointer. A typed read or write still needs a separate
storage footprint. For an address of a subobject, the checker composes
the field projections and checks the resulting offset and type against
the original allocation. A write requires exclusive access and a
writable subobject that restores the enclosing invariant.

The source projection treats a final unretagged copy of a mutable
reference through another mutable reference as a reborrow. The outer
reference may be an input or a temporary. The copied type must match
the result type and its referent must contain no further references.
This changes the projected access, leaving the Rattle load unchanged.

On return, the [lifetime check](../Rust/Proofs/Coverage/LoanSteps.lean)
also visits the enclosing lenders of a reborrow. A named result region
must be satisfied by each of them. When no region is named, the checker
adds every enclosing input to the caller's `outlivesResult` obligations.
An enclosing frame-local or thread-local reference cannot escape.

A write through an exclusive pointer also checks the lifetimes of the
references it stores. An input origin must outlive a named destination
region. For an unnamed destination, each input origin and each
retained input lender requires a bound to that exact destination.
A join contributes all possible components at both levels. A static
or fresh origin requires no input bound of its own. An unknown lender
blocks the store. Every loan it depends on must last until exit or
until the protected receiving field is destroyed. For an
exclusive reborrow of an input field the checker verifies the active
loan, the original owner and the mutability and region of each nested
reference. [Writeback](../Rust/Proofs/BorrowSafety/Routes.lean) replaces
the corresponding subtree of the parent at the borrowed path. Ending
the loan preserves both the new origins and the absence flags.

For a call that installs a reference, the
[transfer checker](../Rust/Proofs/Coverage/OriginTransfers.lean) checks
each write against the pre-call origins and the declared effects for
that exit. A consumed receiver must identify an input or the active
exclusive loan through which the write reaches its parent. Every
component needs a unique source. The source must outlive the target
region, including every alternative in a shared join, and its loans
must last until exit. Replacing a borrowed exclusive component also
requires filling the old cell. A separate result cannot duplicate an
exclusive value.

A declared split can supply several disjoint views. A retained reference
must stay in one cell. If the receiver is returned, its result must
carry the updated component at the corresponding path. Otherwise every
escaping view needs the receiver's lifetime bound as well. These checks
verify the use of the declared effects. The external implementation
still owes the call contract, including any unwind effects.

When a call consumes a single exclusive receiver and returns one
inline view, the provider may specify a proper subpath of the receiver.
The scan can propose this path from a local return expression and
checks the field and fixed-index types in the caller. The provider
still owes the exact projection. The borrow checker can then narrow
the original loan to that path under the same key. It checks the
owner, active child, strict prefix, initialization and lending permission
before allowing a sibling write. The synthetic retention step consumes
no source event and leaves all origin and lifetime dependencies in
place. A reservation, a split, a second dereference or a retained
receiver cannot justify that step.

A temporary of the same mutable reference type may instead receive
a reborrow. Its event names the pointee of the source place. Both the
concrete and symbolic operand checks require a non-null pointer and that
exact extra dereference. Loan conflicts and escapes are checked separately.
This inference excludes the return binding and preserves whole-binding
final transfers. A repeated mutable argument can also use a new temporary
at the call. The executable caller copies the pointer, including metadata
for a wide reference. The source graph lends the pointee and moves the
temporary. In this case a concrete wide pointer must have a non-null
address and a length or non-null metadata word.

The [caller projection](../Rust/Translation/Projection/Caller.lean)
also introduces a temporary when an aggregate copies a mutable
reference from a whole register and final use cannot be established.
The register must occur only once in that statement. The projection
lends the entire pointee and moves the temporary into the aggregate.
This rewrite belongs to the trusted source projection. It skips
existing loan or activation annotations and leaves blocks with explicit
move indices unchanged. Before allowing a loop to write that temporary
again, the [permission checker](../Rust/Proofs/Coverage/Permissions.lean)
checks its fresh index, the matching reference types, a single
definition and a single move in the same block. It rules out any other
use, including in a terminator. The permission covers only a whole
write to the temporary. The graph still checks the lender and the
captured reference across every loop edge.

A product can receive an exclusive reborrow in its only reference
component. The [source projection](../Rust/Translation/Projection/Routes.lean)
checks a whole-register copy or a tuple constructor with a single
register and constant siblings. The original route must transfer exactly
that component. The source inspects the lender, checks Copy permission
for a surrounding wrapper, lends the pointee at the statement key and
writes the entire destination. All later routes use the expanded event
offsets. The [loan check](../Rust/Logic/BorrowSafety/Steps.lean) requires
an unconditional component on each side, a live exclusive origin and
the destination field's region bound. Only the receiving field gains
the new origin. Reusing the lender too early or using an expired child
[fails replay](../tests/Checks/RustProductLoans.lean). The typing proof
replays the actual register computation and whole write. A final move
retains its original transfer.

For a two-phase borrow the typing checker records the key, source
place and register at reservation. It can consume the matching activation
immediately before a call that uses that register. Overwriting the
register clears the reservation. Losing the pointer's known base also
prevents activation. The origin and place checks still have to justify
the transition from a shared reservation to exclusive access.

The [loan scheduler](../Rust/Proofs/Coverage/LoanPaths.lean) can also
recover an activation when the reservation is in a predecessor block.
It tracks the original exclusive loan while applying shared permissions
until activation. The proof checks the activation event against the
original row and requires the same pending loan and child origin on
every incoming path. The [dispatch checker](../Rust/Proofs/Coverage/Control.lean)
works backwards from the call to propose reservations at block boundaries.
Each predecessor proves the same child register, physical base and
activation event, including its key and path. A branch that never
reserved the loan, or that overwrote the child, cannot justify the
activation. The concrete and generic typing proofs use the same edge
requirement.

Permission lookup follows the projected frame layout. The Rattle state
word is field zero and captures start at field one. Saved locals keep
their identity across suspension variants. The projection distinguishes
indexed elements from overlapping array and
slice paths. A discriminant or box-header inspection checks that the
place is readable. It neither transfers the payload's references nor
grants permission to duplicate the payload. For an inline enum field,
its discriminant has a separate path after the last variant. Reading
the tag still checks every enclosing prefix and can survive a move out
of a payload field. This path gives no access to that moved field.

For a slice reference, a metadata query can observe the stored header
while a loan on an element is live. The `header` event requires all
ancestors and the entire inline value to be readable. Its Rattle guard
checks for moves, breaks and exclusive loans up to the first
dereference below that value. It still checks the reference origins
and cannot revive an expired loan. The projection uses this event only
for a direct `FakeForPtrMetadata` access to a slice reference. A fake
read, copy or general inspection still checks the complete subtree.

A move through a reference needs explicit permission to leave that
field empty, in addition to write access. The Rust driver supplies
this permission for a whole by-value capture under a mutable frame
receiver. It excludes the state word, saved locals and nested fields.
The [origin check](../Rust/Proofs/Coverage/OriginTransfers.lean)
requires an exclusive input, exactly one dereference and live
exclusive reborrows. A transferred mutable component keeps its
relative path and has only one destination. The move invalidates
the old field and the bindings of its lenders. An active child can
still write back to the same input after the parent is invalidated
if its loan identifies the original input slot and the reference
components match. Expiring the child cannot revive the old binding.

A stack store can preserve the exact value of a field across an
immediate reload. The destination can be a whole allocation or a
writable field of an initialized product. The load can follow one
address calculation if the proof establishes that the address stays
within the allocation and the temporary leaves the source intact. The [layout proof](../Rust/Proofs/Compatibility/Storage/Products.lean)
relates decoding the standalone field to following its indices in the
stored value. Nested projections compose. The checker requires both
source accesses, the same allocation and a layout that round-trips.
For a pointer from a provider's result, the declared field and byte
offset can identify its logical payload on a later load, tag read or
store. Every incoming edge must establish the same pointer and field.
Overwriting either the home or the address register invalidates that
association. A load or tag read needs a read share for the active result
component. A store requires an exclusive share from the provider.

A compiler temporary can carry just the pointer bits of a box stored
in an aggregate. The [owner projection](../Rust/Translation/Projection/Box.lean)
checks the declaration of each fixed field, variant and array index
and follows the header extraction back to its owner. It keeps the
pointer checks and associates the payload access with the original
place. The projection traces both sides of assignments and the operands
of switches, assertions, drops and calls before replacing any header.
A call retains its original destination because the callee may change
the owner. A scalar check on the extracted header can stand alone if
no other use of the temporary survives. An intervening write to the base
or a surviving use of the temporary blocks the fold. Uses include
diagnostics and storage markers.
For a box in a protected input, the [caller](../Rust/Proofs/Coverage/Callers.lean)
can recover a payload path when the original root and byte offset
identify just one projected field. This still requires the caller
to supply the nested cell. A direct store uses the same source name
as a load while the original input remains live. The checker requires
an exclusive share for the write. A derived pointer still uses its
own binding. The arithmetic update in `0872:1` exercises both accesses.

### Projected input cells

Two callers record `fixedInputs` for reads through a known protected
location. Each requirement identifies the argument, path, offset,
publication and type. The provider must preserve that typed cell.
For slice arguments the checker can separate the region used for
indexed access from the header components. The length, scaling and
element permissions still have independent checks.

The [footprint checker](../Rust/Proofs/Coverage/Footprints.lean) resolves
a dereference and successive variant and field indices against both the
field types and offsets in the linked declarations. As in Rattle's
`with_field`, computing a field address reads no tag. For a projection
at byte offset zero the computed address is the original pointer,
including its provenance. A live, non-null register with no pending
access suffices to type that address. Accessing the payload still
requires a cell at that offset or a decoding proof for the enclosing
value. Repeated reads of the same field share one cell. Distinct
views of overlapping bytes can be requested from a shared holder.
For example, inspecting a tag and then reading a field requires read
shares with valid decodings for both the enclosing value and the field.
This is an explicit input contract, including when a field is used on
only one branch. Exclusive footprints require disjoint nonempty ranges.
The caller must provide a holder for each input reference, ownership
of the requested cells, and representable addresses for projections.
A borrow through a local stack home instead uses the checked bounds of
the allocation.

Both dispatchers and single-block bodies can receive
[aggregate arguments](../Rust/Logic/Typing/Storage/Components.lean) that contain
pointers. For a single block the checker requires a terminal source row
and consumes its entire event trace under the same initial bindings.
The [checker](../Rust/Proofs/Coverage/ParameterFields.lean)
assigns a separate holder to each declared component, verifies its
variant and field path and access mode, and checks the complete
argument list. Holder names are distinct from the parameter registers.
For each projection present in the supplied value, the input contract
identifies the exact pointer and its required extent. For example,
`Some(p)` binds the holder to `p`. The `None` case supplies no pointer
fact. Extracting a pointer into a register requires the projection
to succeed. The same condition applies after copying the aggregate,
saving it to a stack slot or reloading a field.

The caller still supplies the declared holder bundle, including the
requested storage shares for conditional components. Updates require
a full share. The dispatcher checks each edge, including back edges,
against the target block's requirements.

An input can restrict the integer values of individual cells. The
[holder contract](../Rust/Logic/Typing/Storage/Parameters.lean) must expose a
share of each cell whose bytes decode to a typed value in the declared
set. A load makes that set available to the register checker. Each
write requires exclusive storage and proves that the value encodes
and decodes back to that same value. It also reestablishes the input
invariant whenever execution can observe the cell again. Immediately
before an explicitly permitted abort, the store can leave a different
typed value. The abort proof works from any resulting storage and has
no continuation. A later read, jump or return still requires the
invariant.
The scan reports these conditions in `inputDomains` in the `detail`
column, with the parameter number, path, byte offset and allowed values.
For generic inputs the reported offset is the witness offset. The
[`structured` checker](../Rust/Proofs/Coverage/SymbolicFields.lean)
uses the same component paths and declared limits for every substitution.
It recalculates offsets, widths and separation for each layout. A
nonempty input domain must come from the declaration, independently of
which cases the function's switch handles.

For a shared or exclusive reference to an enum, the checker can split
the entry proof into a
[family of input layouts](../Rust/Logic/Typing/Function.lean). The caller opens
the argument holders once. The actual values and resources determine
a case in the family, independently of control flow. Each case checks
the entire body against the same source graph. Every case must satisfy
the same argument list and give its own proofs of the required call
contracts. The [boundary proof](../Rust/Proofs/Compatibility/Storage/Dispatch.lean)
reassembles the holders on return.

The scan records the argument, path and complete set of variant indices
in `inputVariants`. The [checker](../Rust/Proofs/Coverage/ParameterFields.lean)
checks every combination of tags at independent sites, including
unequal tags. A `tagPath` gives the variant and field indices leading
from a decoded cell to a nested enum. Proof search splits on enclosing
variants first. It keeps each case that lacks the field without assuming
anything about that field. For example, `2656:3` needs one case for
the first outer variant and three for the enum in the second. Each
load checks the full field path and the tag of every selected parent
against a single decode of the protected cell. A `pointerOffset`
identifies a read-only cell reached through a pointer at that byte offset
in the named holder. The holder's own tag and each pointed-to cell's
tag are independent. The same projection rule checks a read of the
whole cell or of one of its fields. If the number of active cases
exceeds 32, this search fails. A tag read requires a share of the
whole cell whose bytes decode to that variant. Copies of a pointer
continue to refer to the same protected cell. A field read can use that
cell's selected variant directly or through a saved address. The
[projection proof](../Rust/Proofs/Compatibility/Storage/Components.lean)
checks the interval and its decoding under the tag constraint and
restores the original bytes at the same share. The source event still
names the register being dereferenced. A write cannot use a view with
a fixed tag, even for an exclusive holder. This proof permits an
unreachable arm only when the checked input facts and instructions
exclude it.

A reference argument can itself be a component, with an empty path.
This lets the checker track its input holder when the body packs the
reference into a tuple and later extracts it in a different block.
The holder must still provide the requested cells, and a shared
holder cannot justify a write through the extracted reference.

When a component contains a pointer slot, the holder can protect
the slot and the cell it points to. The execution proof matches the
component's pointer to the holder's base address, then reads the slot
at its declared byte offset. The holder must expose the exact stored
pointer and a share of its referent from the same resources. The
checker excludes overlapping ordinary field views and requires an
exclusive referent for writes. The scan records these requirements
in `inputSlots`, including the argument, component path, offset,
referent type and access mode. Search also follows a loaded pointer
through product construction, copies and subsequent field extraction.
It uses the same link search as the control-flow checker. The proof
still checks the selected field and its access on every incoming edge.

A pointer slot can lead to another holder in the same input. The checker
follows the declared component path through loads and copies, and checks
the resulting pointer at every use and incoming edge. The provider must
expose the exact pointer to the next holder at the selected byte offset.
The intermediate slot has no overlapping whole-cell view. The scan lists
these links in `inputLinks`, with the parameter number, parent and child
paths, and the byte offset within the parent. A terminal referent
can use the whole-cell contract in `inputSlots`. If a shared child
needs distinct views, for example a tag and a payload of a sum, its
`inputLinks` entry lists the offsets, types and access modes of those
views. The holder must supply each read share and decoding proof even
when the byte ranges overlap. This applies on entry, including for
fields read on just one branch. Exclusive views remain disjoint.

The holder also supplies an address range from the base through the
end of each exposed field. The checker can form a field address within
that range. Reading or updating a cell still needs the corresponding
share. For an erased drop of a subobject, the checker requires an
exclusive root or a pointer captured from an exclusive holder.

A Rattle store can install a logical payload by constructing its
enclosing variant and immediately storing the result. The checker
requires exactly one field on that variant and no fields on the others.
It matches the payload path to the destination projection and checks
write permission for the entire stored value.

For instance, the driver can supply a non-poisoned coroutine frame. Its
state field can be initial (0), complete (1), or a suspended state
numbered from 3 in the source type. For the first exclusive receiver
the driver requests a live frame if the body has no normal return,
or if it writes a suspended state of that frame type and never writes
the complete state. This covers a poll that can return pending but
cannot produce a completed result. The scan uses these writes to
propose a precondition. The provider must establish this `inputDomains`
condition before entry. The emitted Rattle switch must cover the possible
states or have a safe default arm. An unreachable default cannot
establish the incoming state.

An exclusive holder can relate one selector to the active variants
of several disjoint fields. The scan lists the selector's allowed values
once in `inputDomains`. Each `inputGuards` entry names the argument and
path, the selector offset and the states that require a tag at a
payload offset. The offsets are witness offsets for a generic function.
In `1785:1` state 3 at offset 0 requires tag 1 at offset 8. In
`1716:18` states 6 through 9 require tag 1 at offset 329, and only
states 8 and 9 require it at offset 328. Earlier states leave both
tags unconstrained.
The provider must establish this implication on entry, including
resume paths that bypass the initial store.

`inputCaptures` describes pointers saved inside those payloads. Each
entry names the protected component, payload offset, projection trail,
pointer offset, target type and permission. For `2857:1`, a suspended
frame can supply a mutable `u32` pointer in the payload at offset 16
or 24. Its target must be available in the holder pool when that
projection exists. The field itself belongs to the guarded storage.
An absent projection supplies no pointer. A replacement consumes the
old snapshot, and a later reload must recover the facts established by
the new store. Replay checks the reported locations and permissions
against the reconstructed layout. The Rattle accesses determine the
target type.

`inputHeaders` records an additional contract for a protected
aggregate behind an input slot. The argument, slot path and offset
identify the holder. Two paths within the aggregate identify the data
pointer and unsigned length. The provider guarantees the minimum length
and supplies the stated element type and access permission for the
published storage. In particular, an exclusive element requires its own
writable resource even when the header itself stays immutable.
The search proposes these contracts from indexed operations and field
loads in the Rattle body. Replay reconstructs the layout and checks the
reported paths, type, minimum and permission, including the case in
which the reported list is empty. In `2584:1` the closure needs a
writable first `i32` element. The data pointer is four fields deep
under the slot at byte zero of argument 0. The length is field 1
of that same aggregate. The counter uses a separate writable slot
at byte 8.

A partial load must select the exact subobject by path, type and byte
offset. Both projections use the same protected value. A positive length
bound lets the checker retain the first element's address through a
transparent wrapper. Stack stores save the component facts with the
value. A later load can recover a non-null register from a raw pointer
field only with evidence for the saved value, such as that published
address. The load still uses the field's original layout.

The [field invariant](../Rust/Logic/Typing/Storage/Variants.lean) owns the
selector once and a separate exclusive share of each payload. Its
witness is the actual value of the selector. Each payload has a
distinct proof index and its own list of states requiring the tag.
For example, in `1716:23` the fields at offsets 32, 72 and 112 must
have tag 1 in states 4–6, 5–6 and 6 respectively. State 4 lets the
callee read the first payload. Reading the second or third requires
additional evidence. The driver derives these lists from the saved
fields for each suspension. They remain entry obligations.

The [holder split](../Rust/Logic/Typing/Storage/Parameters.lean) keeps these
shares separate from all fixed views. It checks that indices are
distinct and outside the frame's locals. Layout and bounds must hold
for each admissible type substitution. A selector read adds exactly
the tag facts promised for the selected state. A whole-field store
of the designated variant establishes that field's tag independently
of its siblings. A selector write checks every tag required by its
new value. At a join the checker can forget individual tag facts
while preserving every implication from the selector.

Each guarded payload can also retain stable component origins. A store
checks the source register, the tag and every recorded field. A later
load checks the payload's own index, the precise component trail and
the displacement within the protected bytes. The layout proof relates
these bytes to the decoded sum. Overwriting a field replaces only
that field's saved origins.

An address computation can suggest a missing guard when the Rattle
load uses a temporary pointer into a sum. It supplies no permission.
The [reader](../Rust/Proofs/Coverage/Linear.lean) recovers the field
trail through the temporary, checks the active tag and checks the
subarray against the declared element type, byte offset and extent.
The trace must account for each moved element in order. These checks
work for local storage and for an array held through an input pointer.

For example, `1716:35` and `1716:38` take subarrays during cleanup.
They require 30 and 28 component store bounds respectively. In
`1716:44` the receiver keeps fields at offsets 96, 136 and 176 active
in states 4–6, 5–6 and 6. State 7 requires the field at offset 32
instead. This case requires 27 store bounds. The larger graph for
`1716:14` has 3,626 scheduled rows after splitting on six flags and
outstanding loans. It requires 26 store bounds. All four require
loan 3 to remain live through exit and retain the reported imports.
On reduced graphs with flags, search can now visit up to ten times
the original row count, capped at 4,096. An incomplete search
leaves the case open.

In `1716:29`, the cleanup path tests a Boolean saved inside an option.
The [projection](../Rust/Translation/Projection/Flags.lean) numbers such
tests after the local indices, using the index of the first switch on
the slot. It retains all accesses and forgets a prediction on overlapping
changes unless every change is an exact write and the ordered stores
supply one Boolean constant per write. The last store then sets the
prediction. This covers repeated flag assignments during cleanup in
`1716:41`. A missing write, a loan or a changed parent loses the fact.
An unknown test normally keeps both exits. The dispatcher must prove
the saved value on every incoming edge and justify the selected exit
at the Rattle conditional. The scan keeps the original report if the
refined graph fails either judgment.

Some cleanup paths need an entry condition. In `1716:20` the flag
at byte offset 137 of argument 0, under two left projections and
component `[(1,0)]`, controls destruction of a temporary. When that
component exists on entry, the caller must exclude `true`. Neither
the enclosing tag nor the presence of the component follows from
this exclusion. The dispatcher must establish them before reading
the flag. A store can set a different value. Return requires the
ordinary guarded storage contract without the entry restriction.
This caller also requires six store bounds and one lasting loan.
The same entry restriction applies at offset 48 in the nested async
blocks `2708:6` and `2708:10`, without additional store bounds.

The scanner tries an initially clear field only after the ordinary
checks fail. The next two ranges of switch indices propose excluding
`true` or `false`, respectively. Before any known store, assignment
to a pointer register leaves the pointee untouched, and the proof
must still recover the same holder. An untracked overlapping write
invalidates the proposal. The `inputExclusions` table records the
argument, path, offset, component trail and excluded values. Replay
compares the entire table with the reconstructed Rattle input contract.
The proof is conditional on the caller supplying this storage. It
does not verify the Rust suspension invariant. With `--source-rows`,
projection fidelity also remains trusted.

A by-value pointer can supply an owned payload when the source
declares its path and the caller provides exclusive storage in the
input contract. The [holder check](../Rust/Logic/Typing/Function.lean) requires
the original non-null argument. This adds no reference to the origin
environment. When a separate raw pointer accesses the payload, the
checker verifies the copy's address equality, the read of the pointer
and the complete path of the access. Replacing the base invalidates
the equality. Each projected cell must belong to the input footprint.

The caller report lists `ownerFields` for by-value owners in
products, enum variants and the payloads of other owners. Each
declaration gives the argument number, the full path through variant
and field indices, and the relative path to its payload. Replay checks
the complete list against the source metadata. A declaration supplies
no storage by itself. To use a field, the entry contract must supply
the pointer at the matching Rattle product trail and an exclusive
holder for the requested payload. The proof opens a fixed view only
when that projection is present in the argument value. For example,
the empty variant in `3285:3` has no pointer to protect. The other
variant needs a view of the enum behind the pointer. An input spill
must retain the same field equality in every stack home. An old copy of the pointer alone
cannot justify a load after the field was overwritten. References
within the payload keep their distinct lifetime obligations.

A moved product can also supply a header from its new stack slot.
The entry holder still determines which payload it protects. A reload
records the new name and path only for a matching field. A write to
the new slot or replacement of the address register invalidates that
name. In `3480:5` separate fields move into new products or remain
accessible through references into the original product.

For an array inside an owner, a range move uses the type reached by
the source projection together with its path. Overlapping union views
cannot certify distinct elements. A single load can implement several
moves only when their exact paths agree with the byte displacement,
array length and stride. It grants no right to overwrite a range.

A loan through a reference to an owner can name the same payload
after a reload. The reference can live in a register or a stack slot.
The checker matches the current reference with the owner's home,
the exact byte offset, the selected variants and the original holder
at the corresponding field. It also checks the suffix of the loan
path. A write that invalidates either side rules out this derivation.
In `3365:2` the reference lives in a slot, while `3371:4` carries it
across branches in a register. Both need the original holder's
permission independently of this path check.

For an owner nested under another owner, each allocation has a
separate holder. The original parameter supplies the outer pointer.
A load through a chain of transparent headers requires a link at
byte offset zero at each step, anchored at that same parameter.
The `inputLinks` report records these links. Each step extends the
logical path by the declared payload path. In `0554:0` the chain ends
at an integer load. Search requests disjoint views of the last
allocation even if the caller never loads a further pointer from it.
The provider supplies the listed views at entry. Search allocates holder
identifiers above every register in the frame to avoid confusing a
later temporary with an unrelated holder. The provider for a release
after a transfer must leave the transferred field unread across the
entire chain, including on the cleanup edge.

A loop can visit a different allocation every time it follows a pointer.
For these inputs, `inputGraphs` lists a finite set of read requirements.
An entry with an argument and a path starts at that input holder.
Each key identifies a set of permitted views. Each view records a Rattle
type, the active tags at specific projections and the pointer fields
leading to other keys. Keys describe required views and can recur at
different addresses.

A returned pointer can also have a protected graph. Each `resultRead`
records the provider, the exact `resultPath` to a pointer field, and
its shared `targetType`. The [proposal](../Rust/Proofs/Coverage/ResultViews.lean)
follows unambiguous copies and field addresses between two dereferences.
For a shared result it enumerates
target variants independently for each requested field in each active
parent variant. A reload through the same edge must see the same
selection. A field in an inactive variant supplies no permission.

A `recursive` result read makes the edge lead back to the same read
contract. In `4054:0`, the two traversal directions use different
fields. For each direction the loaded target must have exactly the
root type. The provider owes a readable view at every reachable node,
and the dispatcher checks that each back edge restores its invariant.
This permits cycles and gives no write permission. For a raw pointer
loaded from a published slot, the report requests a shared view at
every use of that slot. The address test preserves the read contract.
In `3559:0` and `3562:0` this lets the dispatcher test a nested
optional value and then reload its payload. The proof checks the
pointer load, field offsets and incoming choices and remains conditional
on the provider's graph contract.

The provider must supply a relation closed under every listed pointer
read in the same resource pool. Each reachable value needs an actual
pointer, allocation bounds and a read share. The decoded value must have
the promised type and tags. Every outgoing field must lead to another
protected value. For instance, `1003:0` can repeatedly follow the pointer
in one variant and leave the loop in the other. The continuation is
checked for every alternative at each opening. A join can forget its
selection and keep the underlying graph requirement. It cannot use a
shifted address as the same pointer or convert a read share to a write
permission.

For repeated loads, alternatives can record a particular child view.
This lets `3387:1` use an earlier discriminant test when it reloads that
child through the same parent. The projection proof checks the active
variant and the byte offset, and restores the parent after the load.
The graph is an explicit premise of the typing proof. A non-null pointer
by itself supplies no information about its target.

When the provider has an `exclusiveResult`, a `resultRead` instead
requires the extent of the returned object and a full share of each
specified pointer slot. The checker resolves each ordinary product
path to a distinct byte offset. It requires the provider to protect
the target of every pointer stored there, including after a write.
The target has a shared read permission. The full share applies only
to the slot. In `0611:0` the caller replaces a boxed field through
an alias. The incoming box must independently provide a protected
target with precisely the required type and permission. The proof
restores the same slot predicate and charges the write to the alias.
The contract makes no other fields readable.

For a reference loaded from a field, the checker follows copies to
propose a type and access mode for the pointee. All observed accesses
through the field must agree on that type. The
[input contract](../Rust/Logic/Typing/References/Contracts.lean) gives two
decompositions of the holder resources. One exposes the slot containing
an exact pointer, including provenance. The other exposes a typed cell
at that pointer. The contract also requires representable, non-null
addresses through the end of the pointee, as for a published result.
An address formed through a copy checks the projection and the size
of the selected field against that extent. An ordinary read share suffices for loads, while a
store requires the whole share and a proof that the written bytes decode.
For a projected read through the pointer, the
[component proof](../Rust/Proofs/Compatibility/Storage/Components.lean)
splits out the selected bytes of the decoded product. It restores the
enclosing cell and its original share after the read. This also applies
to a tag read and to a field selected through a derived address.
When a computed address is pending, a tag observation must consume
that address and name its source place, including every subsequent
field. A pointer loaded from memory cannot discharge this requirement,
and any other pending access blocks the observation. The same condition
applies when the observation records a tag in a stack slot. In `2329:16`
the computed address selects an array element. A later access to its
payload must establish that same component path. The layout check
reconstructs the whole projection through derived pointers and checks
the offset and result type against the actual instruction.

A switch through a copy or extraction can use the original component's
value. The proof uses the equality at that component and intersects
the allowed values with the register's domain. Contradictory demands
from separate arms are checked within the respective arms. At a join,
a saved address may keep another stack slot initialized. The dispatcher
tracks those addresses transitively, checking every link on every
incoming edge.
The slot is excluded from the ordinary field requests. The execution
proof keeps these resources separate from the changing stack and checks
the link to the original field through each copy and at each join.
An input slot can also name the logical contents of a pointer. The
driver projects that name for a borrowed owner whose header stores its
data pointer. The name applies only while the original input is live
and the pointer is linked to the specified slot. A header loaded through
a temporary reference can name its payload when the projected contents
match the entire path from the reference through the header. Both the
reference and its backing allocation must remain live. This permits
taking the address at offset zero. Reading or writing through it still
requires separate evidence. An owner moved into a register can also
name its own payload. The pointer inspection records that register as
a dependency. Overwriting either the register or the pointer invalidates
the name, and every incoming edge must preserve it.

A temporary copy
can pass a pending read to another register of the same type. The
checker still requires the read at its original path before use.

The [execution proof](../Rust/Proofs/Compatibility/Storage/Linear.lean)
requires each input footprint to be accessed via its original pointer,
including its provenance. Taking a field address records its base and
byte offset. A load through the derived register checks the source path
at that register and the cumulative offset at the base. Stack reads
compose the two bounds, alignment and decoding proofs.

A pending operand distinguishes the address computed for a place from
a pointer read out of that place. Dereferencing the computed address
returns to the original place. Dereferencing the loaded value extends
the source path even if the checker recovers the exact same physical
allocation. Relaying the operand preserves that distinction. Overwriting
the register clears it. A pending store through a reloaded pointer
can name its source home when that home is still initialized, owns
its own name and contains that exact pointer at the root. The trace
retains the dereference, and only the matching pending read is removed.
The writer still establishes permission and checks the destination layout.

[Copies and product projections](../Rust/Proofs/Compatibility/Storage/Aliases.lean)
preserve an address through the matching variant and field at each
level. Replacing a whole stack cell requires offset zero in the
allocation and exactly its declared type. To replace a field through a
derived pointer the checker also verifies the recorded offset and the
field type at that address, then composes the update proofs for the
path to the pointer and the path through it.
The access trace names the pointer used by the store.
A write replaces the destination's information and removes every
equality that depends on its old value as a base register. The dispatcher can
retain derived addresses when every predecessor supplies a checked
alternative with its allocation anchor. A
temporary loaded from an input keeps the precise path until its operand
consumes the matching source event.
If the load writes directly to the named destination, it must account
for both the read and that destination's write at the load itself.
When a temporary is computed between loads and their uses, the checker
splits the pending reads by operand register. It carries unused reads to
the next statement. A visible write still requires all pending reads to
have been accounted for.

Stores through incoming references require an exclusive footprint at the
computed offset and a storage proof for the selected type. The source
operand must read a typed value, and the projected write must name the
same path. The execution proof restores the selected cell and preserves
the rest of the holder's resources. A shared footprint cannot justify
a store.

Loads and discriminant reads both check the source path.
The [tag proof](../Rust/Proofs/Compatibility/Storage/Tags.lean) separates
the exact bytes requested by `variant_at` and restores the cell and
its read share. With a typed enclosing value, decoding those bytes
selects the same variant as decoding the complete value, including
when a niche encodes the tag.

A caller can instead supply just the word at the tag displacement.
An integer or pointer view, including a checked product field, must
have the exact width and alignment. Every table entry and the fallback
must name an existing variant. This proves a range for the discriminant
without giving access to the payload. The checker requests a separate
word only when its bytes are disjoint from the other required fields.

A destructive transfer may include reads that decide how to consume
the object. The [segment rules](../Rust/Logic/Typing/Storage/Linear.lean)
check the transfer permission, require a path inside that object
without a further dereference, and keep the original event after the
observation. Each branch still has to account for the transfer. The
same rule covers a scalar loaded for a branch and a tag read immediately
before a switch. In `2237:3` and `2237:10`, the caller supplies a
state in `{0, 1, 3}` and the required field views. The separate tag word
and a word projected from an existing field both occur in these bodies.

For an initialized stack home or an active field of an exclusive input,
the checker can split the continuation over the possible tag values.
Each case records the selected variant, the sequence of product
fields leading to it, and the corresponding integer in the destination
register. The [component proof](../Rust/Proofs/Compatibility/Storage/Components.lean)
relates the standalone read to that component of the decoded value.
Two fields with the same type can have different variants. The checker
retains observations about both fields, in either order. A guard can
separate a payload read from the observation that selected its variant.
The dispatcher propagates a demand for the tag back through intervening
blocks, including observations of sibling fields. Propagation stops at
a conflicting demand, an observation of that component or a write to
the home. Every incoming edge must establish the exact path and variant.
This permits a payload read after a switch, including through a pointer
derived from that field.
The layout proof checks the variant, field index, byte range, alignment
and decoder. A store to the home or any of its fields drops all
observations about the home.

The [store proof](../Rust/Proofs/Compatibility/References/Niches.lean)
follows the tag bytes through nested fields. It checks each possible
inner variant. An explicit tag can determine the enclosing variant.
The default variant must supply a field whose decoded bytes select the
same enclosing variant. For instance, both 0 and 1 must select the
payload variant when a Boolean provides those bytes.

For floating-point storage the [scalar proof](../Rust/Proofs/Compatibility/References/Scalars.lean)
recovers the exact bits written, including NaN payloads. A `maybe_nan`
value still needs a choice of bits before this rule applies.

The entry check distinguishes a direct non-null pointer from a wide
pointer represented by a pair of data pointer and metadata. The latter
may be carried as a typed value without supplying a holder. It grants
no cells for loads or stores. Proofs that follow all reference origins
still require a holder for every source reference parameter.

### Observations of result fields

A `scalarResult` records a provider, a `resultPath` and a pure value
constraint. A word uses the target width. A pointer address in this
table denotes the pointer with that address and no provenance. The
constraint applies only when the selected component exists. A register
can use it in a later computation only with a live publication of that
component. This gives no permission to dereference the pointer.

For repeated elements the scanner can propose a length from the
literal count at every call to a single provider. If a unique iterator
returns that same vector type, the proposal constrains its successful
`Some` payload instead. Type agreement alone cannot justify that
constraint. The report must name the iterator and the entire path to
its length. The provider must guarantee that length on every such
result in the caller. Moving a payload through a stack slot preserves
the fact only at a checked component path with a round-trip encoding.
Replacing the slot invalidates the old facts.

An unsigned difference can retain an upper bound from its minuend.
This also works when the length check appears after the subtraction.
The proof follows the comparison back to the live register that held
the minuend and checks the selected edge before using the bound.

In `2524:0`, entry 7 must return a null pointer in field 0 of variant 1
whenever that variant is present. Entry 61 must supply the target word
size in bytes. Both are external assumptions. Replay checks the
observations against the report, then uses Rattle's address operation,
comparisons and Boolean operations to show that the guard aborts
before the null store. No condition on the command-line arguments is
needed. The proof covers the imported body with those checks present.

A `resultAlias` pair names a provider and the zero-based argument
whose value it must return on normal completion. A local forwarding
body can suggest this contract. The caller still requires the provider
to meet it. In `1025:2` the checker uses this equation at the actual
call, evaluates the subsequent checked arithmetic in Rattle and
checks all intermediate register values on incoming control-flow
edges. These values include the overflow flag. The loan checks
independently cover both possible elements of the array.

A write through an exclusive argument or result with a known variant
must re-establish the same decoded view. The checker follows saved
addresses back to their holder and verifies the displacement and
field type before applying that update.

### Discriminants in returned storage

An imported pointer or a pointer in a result field can expose a cell
whose value depends on a discriminant. The caller records `resultTags`
on the provider entry. Each item gives a path in the pointee and the
number of constructors there. The path to the pointer in the result
remains a separate part of the read or write contract. Replay checks
both paths against the proposed interface.

To find the provider, the search follows copies, matching constructors
and projections, and reloads from a home with a single whole store.
It tracks the trail inside the result separately from the trail inside
the pointee. These are hints. The typing proof still checks which
publications survive each store and incoming edge. In `3311:0` the
same caller needs these tags for returned values and a `resultRead`
for a constant. A fixed tag can rule out loads in other variants only
when the dispatcher proof excludes the corresponding branches.

The [result contract](../Rust/Logic/Typing/References/Contracts.lean)
requires the provider to supply a share of the stated extent with one
of the declared invariants on each successful return that contains
the pointer. Different calls can select different alternatives. For a
nested discriminant the search expands every active constructor and
skips an inactive field. It declines the whole proposal if more than
32 cases are needed. The caller checks its continuation under **every**
alternative. Replacing the pointer loses its association with the
original cell. A write needs a full share and must reestablish the same
invariant, including the discriminants of enclosing values.

A `stableTag` entry requires the provider to preserve one discriminant
across the successful calls covered by a single execution of the caller.
`throughSlot` places the obligation on the target of a protected pointer
slot. Otherwise it applies to the returned cell itself. Replay derives
the provider, path and variant count again from the caller. The
[family check](../Rust/Proofs/Coverage/RegionInputs.lean) checks all
combinations of the providers' choices, up to 32. It rejects the
proposal if even one combination fails. An observed tag gives no
permission to read an inactive field or to replace a protected value.

In `2629:2`, a pointer stored in a pair is reloaded after a tag test.
The caller checks both variants and the byte offset of the field it
uses. In `3407:0`, two providers each expose a pointer to a two-variant
value. Each provider must keep its own tag stable across the repeated
reads. The four combinations are independent. Matching the argument
places proposes this obligation. It gives no proof of provider behavior.

### Registers and stack slots across branches

The [linear judgment](../Rust/Logic/Typing/Storage/Linear.lean) also follows
finite paths through nested dispatchers whose stack slots change inside
a loop. The entry proof ties the program counter, row zero and its
successors to the function. An assignment can take a source edge only
after the current row and pending reads are exhausted. The selected
label must match a listed successor. Each branch starts its own copy
of the trace, and a normal return requires a terminal row. Internal
scope labels can carry the unfinished trace through allocation and exit.
A label may share its number with an unrelated synthetic outcome row.
Only a successor of the current row can advance the trace.

At a reported call, the next two rows are the normal and unwind
outcomes in that order. Both must consume the same argument reads.
Only the normal path writes the payload. The finite derivation looks
up both rows in the initial table and restricts each continuation to
its own successors. The fixed dispatcher uses its checked exit table
instead. Both dispatchers validate any erased cleanup events before
following a jump.

A dispatcher without allocations can use the same finite proof when
its incoming paths need different facts. The search rejects cycles,
missing rows and traversals above 512 visits before expanding the
paths. Two predecessors of a shared row count as two visits. These
limits affect search only. The ordinary loop invariant check remains
available for back edges.

An allocation checks the body with a fresh home and passes the exit
depth and remaining events back to its enclosing scope. The
[compatibility proof](../Rust/Proofs/Compatibility/Storage/Linear.lean)
restores the enclosing stack registers and weakens saved facts using
the same storage rule as a control-flow join. An address into the
released slot disappears from registers and saved fields. Other
components and constructor observations survive. The
[regressions](../tests/Checks/RustScopedDispatch.lean) exercise wrong
successors, pending events, excessive exit depths and reuse of a slot.
The four callers `2735:8`, `4012:0`, `4012:1` and `4073:0` also need the
fieldless enum conversion for an argument to the external failure call.

A live parameter register can hold a value assigned after entry.
For each parameter, the [dispatcher](../Rust/Proofs/Coverage/Control.lean)
proposes equality with its entry value only if the body never writes
the register through an assignment or call. A redefined register
still needs a typed value wherever it is live. Both the concrete and
symbolic proofs check these facts on entry and on every incoming edge.

For a Rattle function pointer, the [address proof](../Rust/Proofs/Compatibility/Storage/Addresses.lean)
checks that every permitted choice of address resolves to the declared
function. Copies and product fields can carry the target information.
At a join the proposed set must include every incoming target. An
indirect call reads the pointer first, then the arguments. Every
possible target needs a declared contract with the same parameter and
result types. The checker can use a discriminant test on the returned
value to type an extraction even when the result is a scratch register.

The [callback checker](../Rust/Proofs/Coverage/Callbacks.lean)
proposes a contract from the call operands and destination. It lists
`callbackEntries` at each `callbackDestination`. A direct result names
its `callbackResult` provider. A protected input names the
`callbackInput` parameter and component path. For a pointer loaded
from a product, `callbackField` gives
the field path within the referent and `offset` its byte displacement.
The proof checks the load against the actual layout. It can request
disjoint cells or keep several observations on one decoded aggregate.
For `1740:6`, the two variants put a callback at byte offset 8. Each
load requires the selected variant and its exact projection trail.
An exclusive holder permits a write to a sibling only if the updated
value preserves every observation. Replay checks disjoint byte ranges
and the active projections before and after the write.
The target set is an obligation on the protected cell or returned value.
It does not follow from a non-null pointer type. Its runtime address
must agree with its function provenance.

For a generic load from a returned cell, `callbackCells` names the
provider entries and `resultPath` identifies the component that
supplies the pointer. Each provider owes a shared view of a non-null
function pointer with the recorded target set at that exact path.
The symbolic checker rederives the load and call at every admissible
substitution. In `2478:0` the iterator yields references to functions
that accept a reference to the type parameter.

A function passed by value names its parameter with `callbackArgument`.
The entry contract requires that argument to denote one of the listed
targets. It grants no storage permission. The generic checker keeps the
signature in terms of the caller's type variables. In `0577:0`, both
operands of the comparison have type `T`. The caller must justify a
matching external contract at each admissible substitution. The target
name is distinct from the normal and reporting drop methods. Replay
checks the parameter, call destination and target list against the
proposed contract.

Both the concrete and generic checkers use the ordinary computation
rule for direct and indirect calls that report success or unwind. A scratch copy can consume the common
prefix of the outgoing traces only when every edge agrees on it.
The remaining operands must still agree on both edges. Only success
writes the payload. The continuation can retain a provider's storage
facts only for a statically named direct call.

A direct call can return an ordinary value while its source summary
also describes effects on unwind. For example, an interior write can
occur on either outcome. The [dispatcher](../Rust/Proofs/Coverage/Control.lean)
checks the physical arm against the normal trace. An alternative trace
can omit a suffix of writes only if that exit has no successor. Every
read and move must still agree. The [loan checker](../Rust/Proofs/Coverage/LoanPaths.lean)
checks both rows with their respective effects.

For a function pointer loaded from protected storage, `callbackCells`
lists the entries producing pointers to that cell. The pairs in
`resultPath` select a component by variant and field index. A missing
component creates no permission. For example, in `1451:2`, entry 8 must
protect the function pointer when the iterator returns an item.

All entries for one mutable allocation must preserve a common set of
allowed targets, including entries used only to write. In `4038:2`,
entry 54 returns the pointer used to store a function. Reads through
entries 51 and 60 must share the same invariant. The proof checks
each load or store at the exact offset of the protected view. A store
requires the full share and must restore the view's value restriction.
For functions this means every possible target of the stored pointer
must be in the cell's set. A read does not grant a write share.

When the caller takes addresses of functions with the required
signature, the scan offers those entries. Otherwise it allocates a
fresh external name above the caller's declared and imported entries.
For a protected result cell or a by-value argument, the scan includes
a fresh name even when the caller also installs a known function. This allows a distinct
initial value. The client must justify the binding and the call
contract for each possible target. This choice supplies no function
body. Repeated uses of one provider must agree on the signature.
Replay checks the recorded locations and entries, including for a
conditional result with lifetime bounds. The same register rules track observed values across copies,
overwrites and joins. A write through a view cannot assume it restores
a callable value just because it stores another pointer.

The [block checker](../Rust/Proofs/Coverage/Control.lean) uses whole-local
writes to propose a set of initialized names at each entry. It intersects
these sets at joins. Every reachable arm then needs a derivation against
the actual Rattle code. The entry, direct jumps, Boolean branches and
integer switch arms all have to establish the corresponding successor
invariant. A move with no drop instructions requires either a filled
home or a live, visible register. For a projected move, the checker
resolves each field in the owning product. For a move through a nested
enum it checks the tag at each enclosing field of the initialized home,
using the same projections as a physical load. A preceding address
read can name the dropped home only through a live pointer to that
allocation. An erased drop through a pointer needs a live, visible
non-null register with exclusive access
and a nonempty subobject path. The borrow proof checks writability at
that exact path. A storage end only requires a declared local, since
uninitialized storage can end as well. All three keep the ordered
access in the source trace and require an empty pending operand list.

An unreachable arm can close when a live register or a required input
cell has no encodable value. The [encoding proof](../Rust/Proofs/Coverage/Encoding.lean)
recovers the actual field values for any selected variant. It rules out
a sum when every variant contains an impossible field. This includes
nonempty arrays of an empty element type.

The driver considers empty-reference contracts only for bodies with an
unreachable instruction and no return, tail call or yield. It records the
argument and referent type indices in `emptyReferents`. It checks the
declaration and the Rattle checker verifies the lowered cell's type.
Replay checks the indices in `recordedEmptyReferents`. The compatibility
proof obtains a decoded value from the initialized storage contract,
which is impossible for this type. This rules out a valid entry for
such a reference. A raw pointer alone supplies no initialized cell.

Static instantiation requirements are a separate part of the Rattle
entry contract. A [static domain](../Rust/Logic/StaticDomain.lean) lists required
facts and groups that the provider declares mutually inconsistent.
`Inputs.qualified` uses the exact domain carried by the source and keeps
the ordinary entry underneath it. A valid call needs an interpretation
satisfying every required fact and obeying every conflict. The typing
rule checks the program for every such interpretation.

For declarations whose blocks all end in `Unreachable`, the Rust exporter
checks the declared predicates for an impossible set of global clauses
or a positive `Sized` constraint on an intrinsically unsized type.
`clauseConflict` records the original clauses and the conflicting indices.
The compiler supplies this fact. Lean checks the indices, the projected
domain, the frame and the separate borrow judgment. A nonempty conflict
contained in the requirements rules out every invocation by the
[static-domain soundness proof](../Rust/Proofs/Typing/StaticDomain.lean). These rows
are labeled `no-instantiation` and make no claim about executing the
unreachable instruction. Removing the conflict leaves the ordinary
entry and instruction obligations intact.

The dispatcher can also exclude an arm if the entry and every checked
transition lead to enabled arms. [Finite result sets](../Rust/Proofs/Coverage/Results.lean)
bound the variant indices decoded from a register or cell. The checker
propagates those values through copies and casts with Rattle's evaluator.
A switch checks all targets selected by possible bit patterns. Each
selected arm checks its own instructions and the common continuation
against the remaining source events. A tag read during destruction
leaves the move or destruction event for the selected arm. When a
destructor takes the address of a field of a moved value, the pending
operand must be inside that value without crossing another pointer.

One aggregate move can supply several physical operands. The
[typing rule](../Rust/Logic/Typing/Storage/Linear.lean) requires an initialized
value and checks that the moved subobjects exist, belong to the
consumed value and are pairwise disjoint. Omitting a field does not
authorize reading it. Every feasible continuation must still account
for the proposed moves in order. The [borrow check](../Rust/Logic/BorrowSafety/Function.lean)
retains the original whole move and checks its full permissions.

Discriminant reads in cleanup code can select fields of this move.
For an enum in a stack slot, the concrete checker uses the same
resident value and tag observations for every selected field.
Each field needs an exact projection at its byte offset, including
the trail through the active variant. In `3387:2` the two fields of
one variant are released separately on the normal and cleanup paths.
In `2237:2` and `2237:9` the selector supplies the outer variant of an
input field. Each nested switch checks the exact subobject of that
field before permitting the next projection. The saved slot key and
component path distinguish siblings with identical layouts. Replacing
a field invalidates its earlier observations.

The concrete and symbolic checkers share the same disjointness check.
Each proposed field needs a component proof for every permitted
instantiation. For a product with no tag access, the checker can
derive a component path from the declared field indices. Each step
uses the same field layout proof as an explicit read, with the parent
and child types checked in the substituted frame. A field used only
by address may have no corresponding register. For every such stack
projection through single-variant products, the instance must also
establish that the path names a component in the substituted layout.
This condition lets the same move rule handle loads, address-taking
destructors and tag reads. The component check alone grants no access.

An inactive field may have no physical drop. Before a
sibling access or a jump, the checker can discharge its pending move
using the cleanup rule for initialized storage. Aborting still requires
an explicit effect, with any remaining moves checked as cleanup.

For a generic stack home the declaration fixes the variant count.
For a tag nested in a product, the symbolic place also fixes the exact
sequence of fields. Each instantiation must justify the projection,
byte offset, tag layout and alignment.
The symbolic dispatcher passes the declared stack slots to the same
control-flow analysis as a concrete frame. A slot's payload can be
loaded at a successor only when every incoming edge establishes the
required variant.
For a register discriminant, the checker can exclude a variant after
proving that one of its fields has no encodable value. When the
input is unknown it checks every arm, including the default. The presence
of an `unreachable` instruction alone proves nothing.

The [dispatcher](../Rust/Logic/Typing/Storage/Control.lean) admits a finite
list of possible states for each block. Entry and every incoming edge,
including back edges, must establish one listed state. The block must
check for **every** listed state. An empty list therefore rules out
incoming transfers. A conditional can remember the tested Boolean in
its register or in an equal field of a product. Overwriting the owner
or the temporary breaks the equality. This lets a later test eliminate
a contradictory arm while keeping different predecessor facts separate.
The [search](../Rust/Proofs/Coverage/Control.lean) tries this for repeated
tests in distinct runtime arms when the body contains an unreachable
arm. Several proof rows for one arm can arise from different active
loans. They count as one test, and each row must still pass every
applicable check. If the work list exceeds its limit,
search falls back to facts common to the incoming paths. Both proposals
use the same edge checks.

A Rattle constructor with known operands gets its value from the
[ordinary evaluator](../Rust/Proofs/Coverage/Results.lean). A field
projection selects the requested variant and field from each possible
value. The copied field retains its finite set even if the parent
changes. A write to the copy clears the set. Search can discard a
branch only after checking every incoming edge against the remaining
rows. For local literal constructors, search tries to discard unreachable
rows on bodies of up to 64 blocks. In capture 3625, body 0, the two
literal fields determine the first switch without any extra contract
on the comparison constants.

For a small unsigned input, the [finite checker](../Rust/Proofs/Coverage/Finite.lean)
can verify the same dispatch loop on a cover of the input type. The
kernel checks that every encodable value occurs in a group. The proposed
cuts come from Rattle comparisons. Each group checks all enabled arms
and their transfers, including back edges. A binary expression can use
the possible results of both operands. A call with a recorded
`exactByte` postcondition makes that value available until the
register is overwritten. The provider must return the indicated value
on every normal invocation. A compiler constant label suggests the
postcondition and supplies no proof of the provider.

For example, the comparison chain in capture 2988, body 0, covers the
byte ranges 0–9, 10–99 and 100–255. Its six external constant providers
must return 0, 10, 100, 255, 99 and 9, respectively, in import order.
The omitted default arm is unreachable in each checked group.

An unsigned comparison `i < n` can also restrict an otherwise unknown
index. The [comparison proof](../Rust/Proofs/Coverage/Results.lean)
checks both outcomes. On the true edge the index belongs to `0..n`
(excluding `n`). On the false edge the index remains unrestricted.
The dispatcher can carry a finite set of values across several blocks
when every incoming edge establishes membership. Overwriting a register
discards its old bound. Search currently proposes sets of up to 64
values. If the length comes from an imported constant, the recorded
`exactUsize` contract requires that provider to return the indicated
machine word on every normal invocation. Its label only guides search.

The `inputWords` table records a different condition at function entry.
Each row names an argument, a sequence of variant and field pairs, and
the unsigned machine word required there. The entry value must contain
that exact component. A missing field or a different variant cannot
supply it. Search proposes zero for the length of a borrowed slice whose
element type is uninhabited, as in `0573:1`. Replay checks the recorded
proposal and the dispatcher verifies that the nonempty branch is
unreachable under this condition. The condition supplies no permission
to read through the data pointer. It remains an explicit requirement on
the caller.

The `inputLimits` table names an inclusive upper bound for the same
kind of argument component. Search recognizes comparisons in the
initial sequence of assumptions and replay checks the requested bound.
In `2735:6`, argument 1 at variant 0, field 1 must be at most
1,152,921,504,606,846,975. The caller owes this condition on entry.

A `protectedByte` instead requires a readable, stable byte at the
specified provider offset. The checker covers all 256 byte values.
The partition `byteCuts=[1]` in `3658:0` separates zero from all
positive bytes. In `3301:0`, six `constantTags` entries constrain
the variants returned by constant providers. The caller proof depends
on those providers honoring their recorded variants.

A conversion can also depend on an observation about a protected
input cell. The `nonzeroCells` table names the argument, reference
component and byte offset. For `1680:0`, the caller must supply a
raw pointer with a nonzero address in the selected field. The checker
uses the same field splitting as for callbacks. It checks that other
views are disjoint and requires every store to restore the condition.
Loading that field establishes a nonzero address. It grants no permission
to dereference it or release the allocation. The call that consumes
the converted pointer still needs its own contract.

The [transmutation checker](../Rust/Proofs/Coverage/Transmutation.lean)
can restrict the operand type when the instruction is partial.
The proof requires the restricted operand to encode to the same bytes
at the declared source type, including pointer provenance, and checks
the result decoder. A raw pointer can therefore become a non-null value
only when the operand checker can establish the stronger type.

The [lower-bound checker](../Rust/Proofs/Coverage/Ranges.lean)
records the source of a scalar projection through an intermediate
product copy. A successful unsigned comparison can then establish a
lower bound on that exact field. Replacing the source invalidates the
equality. The [dispatch analysis](../Rust/Proofs/Coverage/RangePlan.lean)
proposes facts common to incoming edges. The kernel validates them on
each edge. Subtracting a known word no greater than the lower bound
is defined in strict mode and leaves the old bound minus that word.
This covers both subtractions in an index check without fixing the
length of the input. Dereferencing a computed address also requires
a memory contract for the element.

For repeated comparisons on a stack product, the
[comparison checker](../Rust/Proofs/Coverage/Comparisons.lean) can split
the contents of an initialized home into cases. For an unsigned field
it considers each value below a cutoff and one class for all values at
or above the cutoff. For example, a false equality test against zero
establishes a lower bound of one. Search proposes cutoffs up to eight
for comparisons against machine-word constants.

The proof checks that the cases cover every typed value of the enclosing
product. It keeps the original bytes and permissions. The concrete and
generic checkers recover saved facts only through the corresponding
projection, including the exact field trail and byte offset. A row can
retain a subset of these facts if every incoming edge supplies them.
Writing the home discards the old facts. These checks justify excluding
an unreachable branch after reloading the same length in both
`match_vecs_cons` and `match_vecs_snoc`.

For a direct test of a Boolean loaded from a stack field, the concrete
checker splits the typed value into `false` and `true`. It can keep
separate combinations of field values at a join. For example, a later
test of one field can rule out the only predecessor on which another
field was false. The dispatcher still checks both outcomes of each
load against the alternatives offered at the next block. An update to
any field invalidates the saved facts about the home. The search counts
partial writes when deciding whether a single store can predict a
home's contents. After a test it requests only the observations about
registers still needed by the target block. A retained address can
keep an allocation or an unchanged input alive after a copy. Each
predecessor must establish the address and its base.

For generic bodies, a projected access through a stack address can
keep the base across blocks without fixing a byte layout. The
[generic checker](../Rust/Proofs/Coverage/Symbolic.lean) verifies the
stack alias at every incoming edge and resolves the actual field and
its displacement for each admitted type substitution.

The [region checker](../Rust/Proofs/Coverage/RegionInputs.lean) identifies
a data pointer and a length in one product. `regionInput` names an
argument holder and `regionResult` names a provider. Both include the
element type. An indexed Rattle address supplies it directly. For a
subslice passed on without local indexing, a multiplication by the
element size can propose a type for the same contract. An input holder must supply
these facts for the actual values when it opens. A provider must restore
the protected memory at every normal return. By default, for each
positive prefix within the advertised length, the contract supplies a
readable array and its address extent. With `elementAccess`, the contract
supplies a share at each in-bounds element address. The value `read`
permits reads and `exclusive` permits a store that restores the cell
type. A write through a copy or projection needs the same full share
as a direct write. The replay checks the permissions and identities of
the recorded inputs and providers. An empty region grants no access.

The `elementCases` count records the size of a family of read-only input contracts.
For each proposed position, the checker enumerates every possible
variant and checks the full product of the choices. It rejects a search
that would truncate the family. Each contract requires the given tags
on the protected decode at every matching in-bounds position. If a
position counted from the front coincides with one counted from the
end, the same decoded value must satisfy both observations. The checker
can reuse a tag only after proving an exact index or an exact distance
from the length of the same live header. The case split grants no
write access and cannot be carried unchanged to a shifted header.
In `3319:3` this lets repeated discriminant reads select a field of
the same slice element. Replay repeats the split on the Rattle body.

When an argument has a stack home, a reload can recover equality
with its original value. The proof checks the saved argument identity,
the live register and the exact field selected by the decoder. A
derived header can reuse the region contract without inheriting this
identity. A write to the slot invalidates its snapshot. A write to the
register invalidates equalities that depend on it. For `3372:4` the
length test reads the whole header and later address calculations
load its two words separately. The metadata calculation preserves the
pending source access through the data pointer.

For a slice inside a call result, `resultPath` records the variant and
field at each level. Both the data pointer and the length must descend
through that same path from one live publication. The proof composes
the projections with the paths in the region contract. In `3838:1`
the slice is field zero of the success variant. Neither the unwind case
nor a different result component supplies that slice. Replay checks the
recorded paths along with the access permissions.

A loan of the whole referent can cover a smaller interval. The checker
requires the new pointer and length to come from the same live header.
It checks the byte offset against the element stride and the number
of elements removed from the length. A loan limited to the remainder
of a pattern must additionally exclude all named positions. In
`3575:1` the recursive call receives the tail under a read-only
`regionInput` contract. The length comparison establishes that removing
the first element is safe.

The same caller may obtain an indexed region from one provider and
writable storage from another. The indexed contract takes precedence
at its own entry. All other entries retain their selected result rules.
For `3390:2` and `3391:2`, replay checks the writable cell from entry 7
and exclusive element access from entries 8 and 10. Removing the cell
or omitting an indexed provider invalidates replay.

A `regionHeader` identifies a pointer slot by the argument, component
path, and byte offset. Its referent is a read-only data and length
product. Each load from that exact address must recover the selected
length case and the region of the decoded data pointer from the same
input resources. In particular, the provider supplies a read share for
each in-bounds element of that value. A reloaded pointer with a different
holder, offset, or type cannot establish these facts.

The `lengthCutoff` in the report describes the partition used to check
the body. The proof covers every length below the cutoff separately and
all greater or equal lengths together. Different slots can have
different lengths. Search requires every combination and stops above
32 cases. For example, the three slice closures in capture 0780, bodies
15, 16 and 18, each check both the empty and nonempty cases. Body 19
also indexes the remainder after removing the first element. It checks
length zero, length one and lengths of at least two. Replay checks the
argument, path, offset and cutoff. The Rattle type of each
indexed address determines the required element type.

A `referenceSlot` names a provider of an immutable pointer slot. The
slot may be returned directly, in a component identified by
`resultPath`, or in each in-bounds element of an indexed region. Every
pointer decoded from the slot must have the stated address extent and
target permission in the same protected memory. The default is a read
share. An indexed reference always uses this default.

A result path lists each variant and field in order. For example,
`1637:0` reads the reference inside the iterator's `Some` arm. In
`4206:1` the slot is present on a normal return from a reporting call.
The provider owes the slot and target only when following the whole
path succeeds. The check at a load uses the live publication for that
exact entry and path. The surrounding aggregate and sibling components
gain no permission. Replay checks the selected paths separately from
the paths used for indexed regions.

Replay compares the target and enclosing cell types as well as the
register and provider numbers. A hint can select search passes and
candidate registers. The checker reconstructs the requested contracts
from the caller and verifies every actual use, including its index,
offset, permission and active variant.

When the result leads through more than one pointer, `readChain` lists
the Rattle type of each cell in load order, starting at the slot. For
example, `3338:2` projects the result of a reporting call and follows
two non-null pointers to an `i32`. The provider must protect each
reachable target in the same pool. A unique layout permits a read while
retaining the original publication. Multiple possible layouts still
require checking every alternative. The checker tracks copies, stops at
an overwrite and rejects incompatible requests at the same depth.

In `0554:1` a stored owner provides a three-cell chain. The caller keeps
the owner's home and projected payload path across copies. A release
must name that same payload, including its header when the trace borrows
the header. Ending the lifetime of a nested component requires a saved
publication, the declared owner path and a matching edge. This supplies
no write or destruction permission. Replay checks the full chain against
the types inferred from the caller.

For a direct publication, a field path may select the slot when the
declared layout puts a non-null pointer at byte zero. A subsequent
field load through that pointer still requires the type of the entire
target. In `4053:0` the two projections select a pointer in a static
record and then a field of its target. Replay checks the declared
provider, both layouts and the chain of copies between the loads.

A direct slot inside an owner can also name its target with
`ownerPayload`. The associated `targetExclusive` flag requests a full
target share when true. The slot itself remains read-only. The load
checks the provider, offset, target type and permission. Its source
name follows the reloaded stack field while that home still contains
the owner. Replacing the owner invalidates the link. An erased move
out of the target requires a full share and a checked component path.
Replay checks the provider entry, `targetLocal`, payload path and
permission against the inferred requirements. Rattle instructions
determine the target type. The `targetType` text is a display label.

A caller that also reads another field of the enclosing product needs
a separate read share at the address of the slot. The provider must
supply both views from the same protected memory. A full target share
alone never authorizes writes to the slot or the product. The report
records the provider and `parentLocal` for this additional read, with
`parentType` as a display label. Replay checks the register against
the Rattle accesses and resolves the type in the caller's frame.
In `0774:8`, `0774:9` and `0774:10`, the enclosing pointer is
stored before a branch and reloaded on several edges. Search can
propose a link across blocks. The proof checks it at the actual load
on every incoming path, including cleanup edges.

A `regionCell` names a header reached through a returned pointer. The
entry, `resultPath` of variant and field pairs, and byte `offset` select
the cell. To find the provider, the search follows copies, matching constructors
and projections, and reloads from a home with a single whole store.
It tracks the trail inside the result separately from the trail inside
the pointee. These are hints. The typing proof still checks which
publications survive each store and incoming edge. In `3311:0` the
same caller needs these tags for returned values and a `resultRead`
for a constant. A fixed tag can rule out loads in other variants only
when the dispatcher proof excludes the corresponding branches.

The [result contract](../Rust/Logic/Typing/References/Contracts.lean)
requires a read share there whenever that component is present. Every
value the cell can decode must have the specified Rattle type, meet
`minimumLength` and publish its own elements in the provider's protected
memory. The [execution proof](../Rust/Proofs/Compatibility/Storage/Linear.lean)
keeps those permissions in the same pool across loads. It accounts for
displacements already accumulated by the pointer. A missing component,
a different offset or a read share alone cannot authorize a store.

The lower bound is an explicit assumption. A constant index can suggest
it to proof search. It remains the provider's responsibility to establish
the bound on every permitted read. The entry for `3989:0` requires at
least one element, and `3325:1` requires at least two. For `2533:0` the
minimum is one on the success payload at `[(1, 0)]`. Replay recomputes
the requirements and checks the recorded locations and minima. The
Rattle load and indexed address determine the header and element types.
These are conditional caller proofs. Validating the actual static or
method implementation against this footprint remains separate.

A provider can also return a data pointer for a fixed number of
elements. The [caller search](../Rust/Proofs/Coverage/RegionInputs.lean)
uses the size of the declared array. The resulting `regionResult`
records `fixedCount` and the permission on each element. This replaces
the ordinary whole-array read share. Replay checks the count against
the reconstructed interface. For `3438:0`, provider 58 must protect
four readable `i32` elements. Building the slice requires a publication
of that pointer and an unsigned length field equal to four. The
resulting slice has no assumed equality to an entry argument. A
whole header can also be saved inside another value, as in `3287:0`.
The proof checks that the same publication survives the store, all
incoming edges and the reload.

A derived header can retain the element contract of a live region.
The [typing rule](../Rust/Logic/Typing/Storage/Linear.lean) requires the data
pointer displacement and the exact decrease in length to refer to the
same live source. Every view under that publication must support the
displacement in whole elements. The removed prefix must fit within the
total decrease. The [compatibility proof](../Rust/Proofs/Compatibility/Storage/Linear.lean)
then reads each retained element at its index in the original region.
An empty remainder offers no reads. Overwriting the source invalidates
unresolved equalities. Once justified, the new header carries its own
length bound and publication through register copies and control flow.

A comparison on a length can establish a lower bound even through a
copy or a reconstructed product. The [arithmetic
checker](../Rust/Proofs/Coverage/Ranges.lean) verifies the operands of
strict subtraction and tracks the distance from the measured field.
If the length is `n` and the distance is `d`, the subtraction requires
`d ≤ n`. Accessing element `n - d` also requires `0 < d`. Reloading
the same length and subtracting that index recovers `d`. The data and
length must come from the same live product. Replacing it invalidates
the saved equalities, including those copied through other registers.

When both operands are runtime values, a successful unsigned test
`i < n` establishes `1 ≤ n - i`. This justifies the two strict
subtractions in `n - i - 1` and an access at index `i`. The bound
does not fix the value of `n - i`. The false branch gets no such fact.
Taking an address inside the selected element must preserve the
source path through the element and the field. Its byte offset and
size must fit the supplied element. Subtracting another known word
from an exact position checks the sum of both decrements against the
original lower bound. A second length test can replace a fact about
the same register and component. Every incoming edge must still
establish the fact requested by its destination.

A tag observation can also justify extracting a payload from a sum.
The [register proof](../Rust/Proofs/Compatibility/Storage/Aliases.lean)
tracks the observed register through copies and integer casts that
preserve the bits of every possible input. Replacing the register
invalidates the observation. A switch can establish the selected variant
on an edge. Every predecessor of a block that relies on this fact must
establish the same variant. The checker then validates the field index,
type and layout and uses the corresponding variant path for the source
access. It also checks that the variant count fits the tag range, so
two declared indices cannot have the same 32-bit discriminant.

Constructing a sum establishes its tag directly. Copies preserve it.
A stack spill can retain an origin proved from the register facts if
the layout preserves it on a reload. This lets a discriminant test on
that slot rule out other variants. A read through an alias can establish
the same tag on the original home. The location proof checks the
allocation pointer, offset, enclosing layout and field trail. The
source access still names the alias and includes its dereference.
Every incoming path must establish the tag before a payload read or
write can use it. Writing the home clears the old tag.

When a reloaded sum becomes a field of another value, the stack
certificate can keep its variant bits at that field's exact path.
The [tag proof](../Rust/Proofs/Compatibility/Storage/Tags.lean) compares
those bits with the variant read from the same decoded component.
It cannot use a sibling's tag. An overwrite invalidates the observation.

For a non-null input pointer the dispatcher can retain the exact
input address across a prologue spill. This includes by-value owners
with a projected payload path. The input footprint lists the views
requested through later reloads. Search follows copies of the slot
address, including a dereference followed by taking the address again.
Every incoming edge must establish
the same origin while the input is live. The load checks the byte
projection and the original register before recovering a pointer alias.
Writing the home clears that identity. Reloading an address grants no
additional permission on its referent.

When a whole value is stored, the proof can retain a table of
component paths and the identities of their holders. The layout must
round-trip the original value. Each saved fact must hold independently
of mutable registers and any resources supplied by later calls.
For a stack address, the proof fixes the allocation pointer including
its provenance and protects its register on every path. Allocating a
new slot cannot give meaning to a previously recorded address.
Every incoming edge must establish the same facts for a live spill.
A store to the home clears them. Loading a field requires an exact
projection of its bytes, then recovers only the entries under that
field. An indexed read also checks the displacement against the array
layout. The check uses the original holder for each subsequent access.

For a sum stored on the stack the checker can retain both the component
links and the observed tags. A local constructor establishes its tag
from the encoded value. A later discriminant read can add a tag while
preserving the links. Each enclosing tag must match before an exact
payload projection can recover a link. A common read across constructors
has no such identity. The [location proof](../Rust/Proofs/Coverage/Linear.lean)
checks the source name, allocation and byte range for reads, writes and
discriminants. A write additionally requires a replacement proof.

The dispatcher proposes tags by following the alias at each use,
including copies inside a block. It retains the component path even
when a payload starts at offset zero. In `1713:83` the first and second
fields need different observations. Incoming edges must establish the
requested tags, and overwriting the home clears the old observations.

For example, the caller of `mut_head_tail` in `0902:1` stores the
returned option and later writes through the first component of the
active pair. Its proof requires the provider to supply a full share at
the specific return path in `exclusiveFields`. The caller check leaves
the provider's ability to supply that resource as an explicit assumption.

[Pointer loads](../Rust/Proofs/Coverage/Linear.lean) use a shared check
for the field selected by a byte offset. A saved address may reach a
whole stack slot or a field of the allocation identified by a caller
contract. If the original projection is unavailable, the checker can
recover a field of a single-variant product or an element of an array.
It verifies both the field type and the exact byte offset against the
parent layout. A stack load still needs an initialized home and an
external load still needs the corresponding read permission.

A unique store can suggest a slot invariant for later blocks. For
example, a stored array of function pointers can retain a different
callee for each index. At entry and on every edge, the checker requires
the proposed contents of each live slot to agree with the incoming
state. A predecessor that skips initialization cannot supply this fact.

A write to the active payload needs the selected variant even if the
field address was computed in a different block. The [replacement proof](../Rust/Proofs/Compatibility/Storage/Updates.lean)
checks that the selected field lies inside the parent and is separate
from its siblings. It composes the updates along a nested product path
and checks the actual byte range of the final write. A disjoint write
preserves the discriminant bytes. For an overlapping niche, the
[decoder proof](../Rust/Proofs/Compatibility/References/Niches.lean)
must recover the same tag from the updated fields. For example,
a valid non-null pointer rules out the null constructor.

The resulting `WritablePart` carries a postcondition on the decoded
parent. A guarded input uses this fact to retain the selected variant
while forgetting the old component origins for that payload. In
`1716:17` a write of 16 bytes at offset 80 overlaps the tag at
offset 88. The replacement itself proves that the constructor still
holds. The incoming dispatcher edges must establish that constructor
before the nested write.

For a call that reports a normal return or an unwind, the checker
follows both synthetic rows before rejoining the dispatcher. Each row
must contain the same operand reads. Only the normal row can write
the result. The [result proof](../Rust/Proofs/Coverage/Reports.lean)
derives the payload type from the linked layout and the callee's
declared return type.

The [compatibility proof](../Rust/Proofs/Compatibility/Storage/Control.lean)
tracks register values, addresses and owned stack cells separately. An
edge can forget a register or release the contents of a stack slot while
retaining its allocation and source name. Every predecessor must supply
all the initialized cells the target uses. The checker also proposes
pointer relationships from register definitions, following copies, product
fields and projections. Every edge must preserve each requested equality
and any live register that anchors it. An imported result keeps the identity
of the entry responsible for the read share. The proof reuses the borrow graph
to justify edges and the dispatch progress condition to justify
iteration. A bound on inference affects only proof search.

### Symbolic instantiation

For a pointer operand the checker accepts a non-null scalar or a
named header whose declaration has exactly the fields allowed by
the concrete operand rule. The [substitution proof](../Rust/Proofs/Coverage/Substitution.lean)
shows that every valid instantiation retains the declaration index.
A pending destructor operand must name a subobject of the consumed
place without crossing another pointer. An unknown parameter alone
cannot establish the pointer representation.

The `symbolic` diagnostic records callers checked by
[uniform typing](../Rust/Proofs/Coverage/Symbolic.lean). The checker
[substitutes](../Rust/Proofs/Coverage/Substitution.lean) the type arguments
from the linked declaration into each variant. For arrays and SIMD
vectors with a literal length in the term table, it repeats the symbolic
element type at that length. For the `repeat` intrinsic an array length
can instead be a constant parameter. The operand must have the element
type for every valid instantiation. The instantiated array layout proves
the size bound, even at length zero. To check that an instantiation exists,
the witness generator supplies a constant one for a parameter used as an
array length or SIMD lane count. Other ordinary parameters use a byte.
These values do not restrict the typing theorem.

The symbolic proof can follow a block or a bounded traversal with a
shared continuation for all substitutions. It tracks exact values of
closed binary operations using Rattle evaluation, including the target
word size and overflow behavior. Each back edge checks the remaining
trace again. Search can run out of fuel without proving the body.

A field loan through a pointer reloaded from a stack slot needs the
original input's footprint. The checker proves that the reload preserves
the input address at zero displacement and checks the field bound at
each substitution. It also checks the pending source path and the live
input on each incoming edge. Replacing the input invalidates the loan.
This covers the projected address in `0872:2`.

For an array in a stack slot, a literal count and a known index suffice
to project a field for every valid element layout. The checker proves
the field fits inside the slot and can split a whole move into disjoint
indexed moves. Each operand must consume the proposed source path.

A load through a temporary stack address can be checked together with
the address calculation. The checker compares the symbolic field type
with the load type before substitution. It checks the field projection,
the bytes needed to decode it and the destination type in each frame.
An array index must have the proposed value at that instruction and be
in bounds. Only the pending source read survives the load. This lets
`0020:0` move the three elements of a generic array even though their
stride depends on the element type.
Recomputing the address of the same place transfers the pending access,
even if the proof has forgotten its byte offset. A loaded pointer still
owes a read. These rules establish no extra right to read the pointee.

The proof uses the environment in scope when the aggregate was defined. The checker verifies each operand
against its field type, including constants and spilled parameters. The
theorem applies to every instantiation with a valid Rattle frame,
representable variant tags and field layouts, and compatible storage
for the locals actually placed on the stack. For a field read from a
product the proof recovers the field type at the requested index and
its byte layout at each substitution. It records the projected source
component until the extracted register is consumed. Transporting a
wide pointer requires a non-null data field and supplies no cell access.
Materializing a table address requires an actual implementation witness
in the instantiated environment. A constant value read must resolve
to a literal that fits the target word. Checked integer addition,
subtraction and multiplication require a named product containing
the operand's integer type and a Boolean overflow flag.

For a projected address or load, the [layout check](../Rust/Proofs/Coverage/Positions.lean)
keeps the path of variant and field numbers fixed. The offset and layout
are computed in each instance. An address inside a stack slot must fit
the allocation. A stack load needs an initialized home and a proof
that the selected bytes decode as the destination type. A sum payload
also requires the matching active variant.

Forming an input address requires a representable displacement from a
non-null base. The holder's offset guarantee for a field also covers
smaller displacements. The checker can therefore take the addresses of
both a product and its field without requesting overlapping exclusive
shares. Loads and stores still need the exact typed cell in the holder.
Repeated requests share one cell and different cells must be disjoint.

A non-null parameter can also reach a load through a prologue spill
and subsequent pointer copies. The checker proposes a footprint from
those reloads, then checks its offset and cell type at each substitution.
The spill must still hold the input pointer. The original register
must remain live and unchanged, and each incoming edge must establish
the proposed alias. A by-value owner needs its declared payload path.
This reasoning preserves the original permissions on the cell.

A write through a parameter requires
an exclusive holder, the original pointer and a matching source event.
The stored operand must have the field's declared type, even if two type
parameters happen to share the same concrete witness. Each substitution
must give that field a valid layout and support storing a typed value.
Loads also check the declared type parameter before substitution. A continuation can forget exact offsets
while retaining the source event and the base of a reserved loan.
Writing either the borrower or the base cancels its activation evidence.

The `parametric` diagnostic additionally checks the
[import signatures and dispatch invariant](../Rust/Proofs/Coverage/SymbolicControl.lean).
The type arguments remain distinct when checking the call. Every
parameter and result must resolve in the substituted environment. The
checker uses the same initialized locations for all substitutions and
proves the incoming invariant on every reachable edge, including back
edges. The Rattle call contract is indexed by the resolved argument
and result types. The [layout proof](../Rust/Proofs/Coverage/Regular.lean)
uses the variant count, field counts and encodings at each substitution.
It reconstructs the payload on a reporting call's success edge, checks
both edges, and rules out a return from an empty sum with no encodable tag.
The same layout evidence constrains the possible discriminants of a
generic value. The checker excludes a variant only after proving that
a field is empty for every permitted substitution. It still checks the
default for any remaining discriminant that can reach that branch.

The [payload test](../Rust/Proofs/Coverage/Encoding.lean) is shared by
register reads and reads from an initialized stack home. For a stack
read, decoding the observed bytes gives a typed value of the selected
variant. The checker can rule out that variant when one of its fields
has a layout but admits no typed values. For a generic projection the
[proof](../Rust/Proofs/Coverage/Symbolic.lean) follows the field indices
through the instance's declarations and checks the resulting type.
An empty payload of one product field cannot rule out an arm of its
sibling. An unconstrained type parameter still needs both arms.

The [`structured` proof](../Rust/Proofs/Coverage/SymbolicFields.lean)
also tracks references inside arguments. It fixes the component paths
and the requested operations, then checks a concrete witness and proves
typing for every substitution satisfying those layout requirements.
Reads require a readable subobject of the destination type. Writes require
exclusive access and a storable replacement. Taking an address checks
the allocation bounds. Each use separately proves that the current
register still holds the component pointer.

A component can itself hold a pointer. The checker proposes a holder
and slot from the witness layout. Each permitted substitution must
justify the pointer load at the actual byte offset, with a non-null
result and the same protected target. A subsequent access still needs
the matching live register link and the target's own cell contract.
A terminal sequence uses the same component entry as a dispatcher,
checks the events of row zero and requires that row to have no successors.

A protected input can contain a pointer to an owned allocation. For
`2236:0` the source type names the payload under the field that stores
the pointer. The `inputSlots` entry records the resulting path as
`payload`. The symbolic checker requires an unambiguous path, live
links to the same holder, and a separately typed target at offset zero.
Changing the field or choosing a different holder breaks the proof.

An enum discriminant can be read from a whole holder or a declared
field. The proof checks its tag layout at the current substitution and
accounts for all possible variants. An erased cleanup through a captured
pointer requires an exclusive holder with a storage footprint.

A by-value move through an exclusive frame receiver may take a capture
or a saved payload. The latter must belong to a declared suspension state.
The checker follows product fields and fixed array positions inside the
payload. The state word, the optional container, an out-of-range element
and a further pointer traversal receive no such permission.

The source projection treats a fixed range dropped from an owned
frame array as destruction of the individual elements. It checks the
exclusive receiver, frame slot, array type and both bounds. Address
arithmetic can leave the original destruction events pending only
when they name that computed place or its subobjects. Each event still
requires separate cleanup evidence. In `1716:39` and `1716:42` the
Rattle body computes the address even when the destructor is erased.

A [logical move](../Rust/Logic/Typing/Storage/Linear/Cleanup.lean) of a variant field
can remain in the source trace after the destructor disappears from
the machine code. Both typing checkers require the exact stack owner,
initialized storage and an observation of the tag at that home.
They check the selected variant and field against the declaration
and check the rest of the path within that field. An earlier observation
cannot justify a move after the home is overwritten. The generic proof
uses the same declaration and field indices for every substitution.

The [`published` proof](../Rust/Proofs/Coverage/SymbolicFields.lean) uses
the same projection checks for readable cells supplied by imports.
A declaration names the return entry and the pointee type in the
caller's generic environment. Distinct type parameters cannot match
just because the test instance uses the same concrete type for both.
Each access needs a live link to the entry that supplied the pointer.
For a reference inside a returned value the contract must also name
its exact sequence of variant and field indices. Extracting the success
payload of a reporting call preserves that sequence. For instance, the
two calls in `3809:2` both publish a reference at `[(1,0)]`. An equal
pointer type in a neighboring field is insufficient. A replacement call
must justify the new link. No write permission is derived from the read share.

The `structured published` proof uses the selected argument layout
and the result declarations together. In `3808:2`, the first read
uses an input slot. The second reads the reference supplied by
`GetRef::get` on its success path. The scan reports the input
requirements from the proof that succeeded and the provider's exact
component path and type. Replay recomputes the argument layout and
checks the provider declaration.

An exclusive publication can authorize a store to an initialized
cell. Each instantiation must prove the projected field writable and
the new value storable. The logical name under the owner is available
only for a direct exclusive pointer. When a loan creates a new pointer,
the checker can retain its address through copies and field extraction
if it proves the displacement zero in every frame. Reading through that
pointer still requires its own access trace and a live link to the
provider. The two repeat loops in `1774:6` and `1774:7` use both steps.

Replay checks a witness and then proves typing for every instance
satisfying the recorded result layout requirements. The provider still
owes the declared share, and borrowed results retain their separate
lifetime requirements. For example, captures `0249:0` and `0250:0`
both need a shared result from indexing and a bound on input zero.

For a store into a product field of a stack allocation, each admitted
substitution must also support replacement of that field. Replay
computes the offset and field type from that substitution and checks
that writing a value of the declared type preserves the layout of the
whole product. It then uses the ordinary `writePart` rule. The home
must already be initialized, the event must write through the proper
owner and the operand must have the selected symbolic type. The
checker forgets old value facts about the home after the write.
`2570:20` exercises both outcomes of dropping the previous field.

Each symbolic or parametric replay separately constructs [an instance](../Rust/Proofs/Coverage/Instantiation.lean)
using `u8` for the type parameters and concrete table arguments for
required drop witnesses. Every static method selection in that
instantiation must resolve. This witnesses that the layout premises
can be satisfied. It makes no claim about the arguments of a particular
Rust call. For untagged variants sharing their tag with a pointer, the
[stack proof](../Rust/Proofs/Compatibility/References/Niches.lean)
requires every possible decoded payload to have a nonzero word at the
tag offset and every explicit tag to equal zero.

The `independent` diagnostic handles callers whose Rattle operations
can be checked without inspecting the type arguments. A common example
is a generic pointee passed through a thin pointer. The scanner tries
the check with empty entries for the binders to find candidates.
The [replay tactic](../Rust/Tools/Import.lean) then constructs a proof
with an arbitrary argument at every position. The kernel must reduce
the checker for all of them at once. The resulting
[`Linked.Uniform` theorem](../Rust/Proofs/Coverage/LinkedFrame.lean)
quantifies over every list of the declared length and uses the original
Rattle function, including its binders. The frame, imported signatures
and holder requirements are checked at that substitution. The search
with empty entries supplies no premise of this theorem.

### Borrow paths

An exclusive reborrow may replace its original holder. In `1003:0`
each iteration moves a reference to a descendant back into the iterator.
The checker follows every active, unreserved loan to the overwritten
holder and requires a whole move that preserves each relative path.
A stored loan or an unfilled hole prevents the transfer. The new holder
keeps the input and its enclosing bounds. Every old alias depending
on a transferred key becomes invalid and the ordinary end events still
have to match. The [regressions](../tests/Checks/RustLoanReplacement.lean)
also cover unrelated destinations, local lenders and shared views.

For recursive references and boxes, the projector can expose the
next finite layer of a family when a loan crosses the recorded cutoff.
It reopens the exact recursive type and records only previously hidden
component paths. Both the requested path and its family slot must lie
under the borrowed place. A present, expired or inactive concrete slot
takes precedence. The [family lemma](../Rust/Proofs/BorrowSafety/Families.lean)
preserves each member and its bounds. Replay takes this layout from
the source on every step, including after a checkpoint. Repeated visits
can eliminate duplicate enclosing bounds only when the entire roots
agree, including their component paths.

When a transfer crosses a shared recursion boundary, the
[route projector](../Rust/Translation/Projection/Routes.lean) matches
the repeated reference type and the complete relative layout. It can
expand a summary to its represented members or fold the members back
into a summary. A fold has to pass the ordinary shared join check.
All possible origins, loan keys and lifetime bounds travel with it.

Projection can restore a singleton assignment following a replacement
drop through an exclusive reference. The [singleton check](../Rust/Translation/Projection/Singletons.lean)
requires the sole possible value and a unique predecessor for each
returning continuation, including cleanup. For a destructive transfer
through a loan, the [state update](../Rust/Logic/BorrowSafety/Steps.lean)
records a hole for every supporting loan. The holder cannot end the
loan until the exact place is restored. Losing its name does not
discharge the obligation.

Two other rewrites occur before both projections. For a private union
with isolated selections, [reaching definitions](../Rust/Translation/Projection/Unions.lean)
can determine a tag. Only whole assignments may change the active
member and a field selection cannot escape. For a repeated by-value
argument, the [constant projector](../Rust/Translation/Projection/Constants.lean)
can rebuild a closed tree of literal constructors. It checks that each
intermediate has just one consumer and no reference components.
The rewrite grants no copy permission to other values. Both rewrites
are part of the source evidence boundary.

For 21 of the additional callers, the report records `storeBound` in
the import column. Each pair names a reference component of an input
and an exact receiving slot, including the path through the pointer.
The source contract says the input outlives every store of that origin
into this slot. Copies and moves can change the holder. The checker
looks up the original component when the store executes.

The [search](../Rust/Proofs/Coverage/Callers.lean) considers actual
receiving slots with no named region. It records the original input
components that reach each indirect store, including every alternative
at a join. It then checks the complete loan graph again with just
the observed pairs. The [replay](../tools/replay_rust_corpus.py)
checks the recorded list against the source used by the proof. Clients
must justify it separately, just as they must justify result lifetimes.
The [store theorem](../Rust/Proofs/BorrowSafety/Routes.lean) requires
each supporting loan to stay live while the reference can remain in
caller storage. Search can retain a loan through exit and report it as
`lastingLoan`. Replay checks the recorded keys and rejects a loan end on
any path, including a back edge. Search removes keys and bounds that
the same proof can omit. A slot bound cannot discharge a retained
lender, authorize a local or thread-local root, or override a named
region. Ordinary transfer, exclusivity and writeback checks still apply.

An explicit installation effect may replace the shared reference
components of a local place through a shared loan. The [source
projection](../Rust/Translation/Projection/Layout.lean) records the
physical path into an `UnsafeCell` payload. The [borrow
judgment](../Rust/Logic/BorrowSafety/Routes.lean) requires a direct local
loan and a consumed receiver. The receiver and parent must agree on
all components and their regions. Every component needs a writeback,
including evidence for an inactive alternative. The new contents keep
the supplied origins, dependencies and bounds. Every alias that depends
on a loan to the changed owner loses its old view. External storage
still requires the input lifetime and exclusive receiver checks.
A provider can separately declare storage confined to one frame. The
report lists the affected registers as `privateHolders`, the shared
loans protecting the backing places as `guardLoans`, and any cursor
loan paired with its backing loan as `delegatedViews`. The provider
must keep the storage and its aliases private, preserve the declared
backing relationship across operations and refrain from observing
released components during cleanup. A chain of opaque calls can suggest
a backing relationship but cannot establish it. Replay checks the
recorded contract against the projected source.

The [borrow judgment](../Rust/Logic/BorrowSafety/Routes.lean) checks the
old and replacement references separately. A local reference requires
a live shared guard covering the same place or an explicit delegation
to a live guard. The check rejects additional lenders, mutable payloads,
unaccounted input roots and expired keys. A missing value needs evidence
of absence under a conditional payload. The first guard end starts a
permanent cleanup phase. The [proof of `Checks.after_guard`](../Rust/Proofs/BorrowSafety/Routes.lean)
restricts the rest of every finite execution, including loop and unwind
edges, to operations such as loan ends, scalar flag accesses and
destructors with all reference components declared unread.
[Regression tests](../tests/Checks/RustEnclosures.lean) cover missing
guards, a missing provider declaration and a read after cleanup starts.

The [regressions](../tests/Checks/RustJoinedStores.lean) exercise
missing permissions, incomplete effects, stale views and loan ends.

One exclusive holder can keep a reference to another field of its
own input. The [lifetime check](../Rust/Logic/BorrowSafety/Routes.lean)
requires disjoint paths through the same pointer with no further
dereferences, the same input root and exactly the parent's loans below
the active reborrow. The parent loans must last through exit. The checker
records the reborrow key and each receiving slot before joining origins.
Destruction of a slot releases its obligation. A by-value move can
also release it when a link carries that exact component into a local
value. The [route proof](../Rust/Proofs/BorrowSafety/Routes.lean)
requires destructive permission through the holder and a move covering
the field. The route must preserve the holder and have no additional
effect requirements. The moved reference retains its origin, so its
next use must still justify the loan. A copy leaves the obligation
in place.

An indirect move can also transfer this obligation to a disjoint
field behind the same holder. The move must cover the published
component and have an exact link for it. For each protected loan,
the checker removes its old location only after checking that the
new publications protect the same key at **every** linked destination.
The theorem `transferred.protected` establishes this property for the
resulting environment. The store check still requires a lifetime bound
for each receiving field. Moving or replacing the holder loses the
old name and keeps the key protected through exit.

The theorem `stored_until_destroyed` rules out finishing the loan
while any published component remains. Graph joins and replay snapshots
compare the outstanding obligations. [Kernel tests](../tests/Checks/RustJoinedStores.lean)
cover missing bounds, early ends, several destinations, lost holders,
destructive transfers, copies and incorrect snapshots.

For a chain of exclusive reborrows, [the checker](../Rust/Proofs/Coverage/OriginTransfers.lean)
follows each active loan back to its owner. It replaces the leading
dereference by the borrowed path and keeps the suffix of the write.
At each step the checker verifies the original binding, exclusive
access and the same reference components and named
regions at the resulting path. Only the final step can use the exact
input of a retired owner. [The proof](../Rust/Proofs/BorrowSafety/Routes.lean)
shows that ending any loan in the chain preserves agreement between
that owner and the writing child on the updated subtree.

A direct exclusive loan of a local binding can also receive a reference.
Neither the path to the loaned place nor the suffix after the child
dereference may cross another reference. The parent and child must have
the same reference components, mutability and named regions under the
write. [Writeback](../Rust/Proofs/BorrowSafety/Routes.lean) preserves their
agreement on origins, inactive fields and retained lenders when the loan
expires, including a replacement of the whole binding. The next outward
store must check every new origin, even if the old contents of the local
had their own bound.

An exclusive receiver can transfer its loan to a single returned
field. The [route](../Rust/Logic/BorrowSafety/Routes.lean) must consume the
receiver and declare the exact inline path in `views`. Each nested
transfer must preserve the suffix below that path. The loan must be
a direct issue or activation, with no intervening change to the receiver.
Reservations, multipart loans and split results cannot establish this
writeback path. The origin check keeps the key and the original lender,
so a write through the result updates the same field in the parent.
The place history still protects the full original loan.

For `1717:13`, the `DerefMut::deref_mut` contract specifies field zero
of the receiver and a separate transfer for its stored reference. The
projected union also gives its members one shared path. When all members
have the same type and the lowered home actually has that type,
[the checker](../Rust/Proofs/Coverage/Callers.lean) matches this path
against the member stored directly at the home. Access still requires
the filled home, the original owner and the exact relative projection.
The [route tests](../tests/Checks/RustRoutes.lean) check rejection of a
changed path, a stale receiver and mismatched field regions.

A whole-value move may carry an enum whose inactive payload contains
a reference. A recursive layout can expose a deeper suffix after a
reborrow. The [origin check](../Rust/Logic/BorrowSafety/Environment.lean) recognizes
that a missing suffix behind an inactive reference is also absent. It
still requires an enclosing conditional variant. A reference recorded
at that suffix, even an expired one, must pass its own liveness check.
Direct access to an inactive component remains invalid.

A shared view of an erased payload can inherit nested components from
its owner. The [projector](../Rust/Translation/Projection/Layout.lean)
requires a single definition, a matching erased type and the same
owner and path used by the loan event. It keeps variant conditions
within the selected payload under the new dereference. The loan check
still needs a live origin or explicit evidence of inactivity for each
conditional field. Direct access requires a live origin. When such
a reference is packed into a product, its reference type identifies
the erased layout. A unique assignment must justify both the
reference and the product before the projector can transfer the
payload's field paths and variant guards.

When a fixed array becomes a slice, the [route projection](../Rust/Translation/Projection/Routes.lean)
retains all possible element sources of each shared reference. A
borrowed array carries an outer loan. A boxed array must transfer
ownership and each component must come from the matching payload
field of that box. The checker compares both layouts, including the
element type. Only a borrowed empty array has an outer loan that can
bound an empty group.

For a shared recursive input the [projector](../Rust/Translation/Projection/Layout.lean)
exposes one more level of the same declared reference type at each
recursive field. The additional observations retain enclosing variant
conditions. The transfer paths and finite layout summary are unchanged.
The rule excludes mutable components and opaque ownership families.

Taking a shared reference to a recursive value can put the temporary's
cutoff one level above the owner's. When a temporary has a unique
definition and the borrowed place has the declared referent type, the
projector uses the owner's visible components relative to that place.
Each dependency retains its variant conditions. Ambiguous definitions
and mismatched types cannot supply these extra paths.

The [path checker](../Rust/Proofs/Coverage/LoanPaths.lean) reconstructs each
route at its original offset and compares the emitted events, edges and
return with the projection. On each path it checks initialization, nested
place conflicts, reference origins, reborrows and lifetime requirements.
For multiple links to one component, the [transfer checker](../Rust/Proofs/Coverage/OriginTransfers.lean)
requires shared inputs and a shared destination. A component can be
excluded from a choice only if it is explicitly absent and has no
recorded origin. An unknown source or an expired loan still blocks the
transfer. An unconditional destination needs a live supplier. When
every alternative is absent, only a conditional destination can accept
the value and its payload remains absent. The selection applies equally
to the origin, absence flag and retained lenders. Present input sources
must agree on the named region. The [joined origin](../Rust/Logic/BorrowSafety/Writeback.lean)
keeps every loan key, inherited bound and possible **input and field path**,
including alternatives from earlier joins. Ending any of those loans
invalidates the result. A store to caller storage needs a lifetime
bound for each possible field against the exact destination. A named
destination requires every source region to outlive it. Returning a
shared result requires every candidate input to be in range and to
outlive the result. The checker records each required input index.
When a route lists a program-lifetime constant as another possible
source of a shared result, `ConstantSource` requires all linked inputs
to be present and shared. The result keeps the roots, loans and bounds
of every linked input. The constant adds no lifetime restriction and
cannot rescue an expired loan. This accounts for `1699:0`, where a
string split can retain both a borrowed string and a literal pattern.
Thread-local and fresh storage cannot be combined this way. Joining
incompatible roots carried by the links still blocks an escape. The
[transfer proof](../Rust/Proofs/BorrowSafety/Function.lean) establishes
coverage of every original link or a proof that the input is absent
and has no origin. The [store theorem](../Rust/Proofs/BorrowSafety/Routes.lean)
then gives the lifetime bound for any covered field stored outside the frame.
For the same set of links into a destination, `joinedOrigin.lifetimes`
and `joinedOrigin.returns` prove that changing the first input, reordering
the links or duplicating a link preserves the region, store and result
lifetime checks.
[Kernel regressions](../tests/Checks/RustJoinedStores.lean) check both
link orders and repeated joins, including inputs with identical field
paths, an out-of-range parameter and every combination of store bounds.
A proof of [finite conflict witnesses](../Rust/Proofs/Coverage/Local.lean)
reduces the place check to paths named in the trace. Traversal must cover
every successor and end at a terminal row. The caller scan estimates the cost
of the entire reachable tree before invoking this checker. It allows
900 row visits and access events combined, counting repeated suffixes
and synthetic edges on each path. The limit can only prevent a success.

If keeping all loans live fails, the checker tries ending each loan just
before a conflicting access. `LoanPaths.conflict_iff` proves this test
against the read and write rules on places. A shared loan protects all
its descendants against writes, moves, destruction and exclusive borrows.
A write to a sibling field or replacement of a pointer above a borrowed
referent does not, by itself, require that loan to end.

A loop can also revisit a shared borrow
without an intervening conflict. Before reusing a loan key, the
[scheduler](../Rust/Proofs/Coverage/LoanPaths.lean) proposes an end for
the old loan. The origin checker rejects a later use of an alias of that
old loan, even after the new loan gets the same key.
For a loan created on just one branch it
can also place the end before the join. A further search intersects the
incoming keys and proposes ends on predecessors for just the keys missing
from another edge. This can retain an outer borrow through a loop while
ending an inner borrow on its back edge. If a predecessor branches,
a further attempt computes each intersection over all its successors.
Branches with a common successor share this constraint transitively.
The search stores one set of keys for that group. Each row needs a
new visit only when the intersection shrinks. This avoids expanding
every incoming edge to the whole group of successor rows.
This prevents an end in a predecessor from being applied a second time
in just one arm. The checker validates the proposed schedule
against the original events and routes on every incoming path. The place
checker partitions each trace by local number, preserving the exact order
of uses and skipping intervals with no events. A later use of a stale
reference or a loan that must last through return invalidates the schedule.

For `graph paths` the [graph checker](../Rust/Proofs/Coverage/FlowGraph.lean)
checks a finite collection of possible states at each block. It starts
with the argument origins and initialization state. Every incoming edge,
including every back edge, must arrive at a checked state. Distinct
incoming origins can stay separate. For each local the checker may
choose a different state at the successor. That state must agree on
the full loan environment and on all recorded paths of the local.
The proof restricts every witness to the same execution prefix and
the same schedule of loan ends. This avoids enumerating combinations
of unrelated local histories and covers nonterminating executions.

The [place checker](../Rust/Proofs/Coverage/PlaceGraph.lean) indexes
paths by bits of the local number. Each access checks its own bucket.
Lean proves that a path for that local belongs to the bucket exactly
when it occurs in the full table. The checker still compares local
numbers inside a bucket and checks all recorded paths at graph joins.

For `partitioned graph paths`, the [loan scheduler](../Rust/Proofs/Coverage/LoanContexts.lean)
can give a block separate copies for different incoming sets of loans.
For example, an incoming branch can reach a write with a live loan,
while another branch reaches the same write without having borrowed.
The first copy can end the loan just before the write. A different exit
from the borrowing branch can still use the reference.

The scheduler proposes copy numbers and loan ends. Lean proves that
forgetting the copy number recovers the exact sequence of source events
and ordered successors. Each copy retains its Rattle arm, routes and
return marker. Both judgments check this same expanded graph. The
caller search builds at most 512 distinct pairs of a row and an
incoming loan set. Repeated edges to an existing pair use no extra
capacity. A new pair still needs a source row and every successor.

The graph proof can visit a scheduled row with several combinations
of active loans, origins and place states. The scanner and guided
replay allow 32 visits per row, including an entry allowance. The
scanner caps that allowance by the requested search fuel and retains
its previous minimum of four visits per unit of fuel.

[Place comparisons](../Rust/Proofs/Coverage/PlaceGraph.lean) track all paths
named by the certificate. Each visited event must name one of these paths.
The driver can cache a tree of paths for the whole schedule. A join
counts a path only when lookup of its local reaches the leaf listing
it. The kernel checks membership on every access, including loan ends.
Omitting a path or listing it only under a different local fails the
access check. The finite conflict theorem justifies checking these
observations for all descendants. The [origin comparison](../Rust/Proofs/Coverage/EnvSupport.lean)
proves that unlisted slots have no origin, absent marker or inherited
bound. It also checks each active key, including its reservation state.
Checking both histories directly can stop at the first mismatch. Lean
proves this gives the same answer as removing duplicate keys first.
A search cutoff leaves a case open. It cannot justify an unchecked edge.

For array patterns, each constant index can have a distinct path even
when the element contains no references. This requires checking all
projected rows for dynamic indices, including cleanup edges. An unknown
index keeps these elements on one overlapping path. A non-argument
`usize` with a single literal definition, no address exposure and no
other writes or storage transitions can name a fixed position. Projection
retains the index read and checks the position against the array size.
It enumerates two-phase borrows with the same places before and after
activation. A forward slice pattern can use the same literal witness
within its named prefix. Moving an element at a known position leaves
the others available. A move from a fixed
range of the array consumes the elements in that interval. The typing
check resolves each element against the array length, including moves
that remain only in the source trace after lowering a drop. Address
arithmetic during cleanup must stay within the witnessed allocation.
Computing a one-past address grants no permission to load from it.

Taking a shared reference directly through an immutable program or
thread constant can reuse the constant's existing protection. Issuing
the loan still checks the source and registers the place access. The
child retains all earlier loan keys and the original root. Expiring an
earlier key invalidates the child. Thread-local data cannot escape by
this rule. Borrowing the binding itself, crossing an additional
reference, or taking a mutable loan still adds a fresh dependency.

For a slice of reference-free elements the caller projection checks
every access, including cleanup. With constant positions counted from
one end, a subslice that excludes all named positions can use a
separate path for the remaining elements. All such intervals share
this path. Forming the new header checks the byte displacement and length
decrease against the same input and admits a one-past address for an
empty remainder. This gives no right to read or write that address.

Iterator cursor comparisons can use offsets from the same allocation.
Replay checks that the explicit storage contract and the allocation
history identify a single dynamic result. A partial stack write can
retain a sibling pointer when the exact projections occupy disjoint
byte ranges. With the explicit vector length contract in `2584:0`,
the checker also verifies that the bounds assertion always fails.
The scanner removes its normal edge after a typing traversal succeeds
with that destination withheld. It then checks both judgments on the
reduced graph with the unwind path present.

When positions count from both ends, the [partition](../Rust/Logic/BorrowSafety/Indices.lean)
distinguishes a prefix and a suffix up through the last exclusive
position on each side. The remaining elements share one slot. The
prefix takes priority on short slices. A suffix access must exclude
the prefix and a forward access outside the prefix must exclude the
suffix. The projection checks the minimum at each site, before and
after normalizing the access graph. It may also use a borrow of the
same slice on the sole incoming edge, provided the holder stays
unchanged. Dynamic indices and subslices prevent this partition.
At any actual length, coincident indices give the same slot.

The Rattle proof checks the length again using facts at each dispatch
entry. Two lower bounds on an unchanged component imply their maximum.
A join can use the minimum bound supplied by every predecessor. Each
incoming transfer must establish the proposed bound. The runtime
element provider uses the same partition at the actual length.
The position labels leave the grouped origins of reference-bearing
slices unchanged. In particular, passing an array of references as a
slice still transfers every contributing component.

The [index proofs](../Rust/Proofs/BorrowSafety/Indices.lean) relate
slot equality to equality of actual indices for every common allowed
length. The minimum lengths at two sites can differ. Explicit patterns
distinguishing both ends still require enough room for both groups.
The [Rattle region check](../Rust/Proofs/Coverage/RegionInputs.lean)
uses one indexing convention for each view. Its proof checks the
element path against the actual index and length. A positive lower
bound on a distance suffices for a grouped access. A specific position
from the end requires the exact distance.

A displaced address retains its allocation, cumulative byte offset
and pending source path. A further field address must fit at the
cumulative displacement in the original allocation. The projected
field must match the pending source path. For a load of several
adjacent elements,
`PartOf.regroup` checks the offset and layout of each field in the
smaller product and proves that the sliced bytes decode there. The
source trace must move those elements in order. The typing derivation
then uses one aggregate operand. The borrow proof still checks each
element separately.

For a slice built from a published array, each checked offset keeps
the original publication and adds to its byte displacement. A window
must have the same element type, start at an element boundary, and
fit both the element count and the allocation size. A pointer one
past the end can describe an empty window. Reading an element still
requires a strict index bound and a separate read permission.
When a constructor nests the slice inside another value, a stack
write can retain these facts at the exact field path. A saved
displacement alone does not establish a nonzero address.

A shared borrow can cover several places under one key. The projection
expands a nonempty fixed range of reference-free elements into a share
for each element. Typing checks the array bounds, the starting offset
and the consecutive source paths. For zero-sized elements the first
source path supplies the index because their addresses coincide. The
borrow check requires every member to be readable and protects each
against a conflicting move or write until the one loan ends. This rule
requires a single owner and excludes nested reference origins and
paths through dereferences.

For `flags=[…] paths` the [projection](../Rust/Translation/Projection/Flags.lean)
tracks up to six private Boolean locals tested by switches. It scans every
use before retaining a value across a call, a drop or a synthetic edge.
Storage resets and unknown assignments forget the value. Each specialized
row keeps its original events and reference routes. An unknown Boolean
leaves both successors in the graph. For the corresponding dispatch proof,
[typing](../Rust/Proofs/Coverage/Control.lean) verifies each proposed
register value at entry and on every incoming edge. The generated pair
uses the same refined source for both judgments.

Within a single block the [source projection](../Rust/Translation/Projection/Paths.lean)
can resolve a switch on a just-read discriminant. It follows whole
assignments, copies, moves and tuple fields back to a constructor with
ordinary variant indices. An indirect write, an unknown definition or
an explicit discriminant representation leaves all successors in place.
The projector validates every target and keeps the access trace. The
Rattle switch rule must independently cover every possible value of the
selector using the reconstructed register and storage facts.

For `partitioned graph flags=[…] paths`, the scheduler first refines
the graph using private Booleans, discriminant tests on two-variant
sums, or both. A shared index records up to six independent facts.
This lets the same tag have different cleanup paths before and after
a payload move. Only an isolated Boolean can survive a call. An unknown
fact keeps every successor still permitted by the other facts.
The scheduler then tracks incoming loans separately, including
on loops and cleanup edges. A tag inspection uses
the metadata path `right.right`, disjoint from both payloads (`left` and
`right.left`). Only the final discriminant read in the test is marked.
Earlier accesses keep their original paths. Writes, deinitialization and
exclusive loans invalidate the observation. A whole constructor just
before a jump can propose a new tag when the final source event writes
that exact local. The Rattle checker verifies the tag layout and requires
each incoming edge to establish the selected variant at the same stack
location. A switch can omit its other edge only while that observation
still holds. With an unknown tag the checker requires all possible edges.

The `alternatives paths` diagnostic uses the
[branching projection](../Rust/Logic/BorrowSafety/Analysis/Alternatives.lean).
When a joined origin cannot establish a shared result's lifetime, the
projection can check every combination of origins for each component. Each visit makes an independent choice. The
typing rule can use the same instructions for all of the choices when
their events agree. Borrow checking still sees every successor, and
each escaping origin contributes its own lifetime requirements. Search
limits the product of candidate counts to 32 before expanding the rows.

The `paths` diagnostic records successful checks, including borrow results
whose typing is still open. The listed lifetime bounds are the distinct
input roots of returned references across the validated paths. The
generated theorem holds for any lifetime relation containing them.
The checker leaves unresolved effects, missing region evidence and
unsupported loan schedules open.

## Kernel replay

Run `make rust-judgments` first. With the pinned UI captures installed, run

```sh
python3 tools/sample_rust_judgments.py .evidence/rustc-ui/borrow-calculus --check
```

The [baseline](../tests/rust/judgments.tsv) names each capture and body.
The runner writes the exploratory Lean files, diagnostics, clean proof replays
and report under `build/judgment-sample`. Each replay excludes unsuccessful
judgments and rechecks the successful declarations without placeholders.
For a failed link, the replay proves that the root link returns none.

To replay the same 61 identities with the caller interfaces and
compiler-projected evidence, run

```sh
make rust-corpus-proofs REPLAY_ARGS="--sample --rattle"
```

All 61 emitted Rattle images have kernel proofs of both judgments under
their recorded contracts. Fourteen use explicit result lifetime bounds.
The caller scan fails if a pinned identity disappears, loses a judgment
or has an unresolved effect. The original comparison below uses its
own fixed assumptions and remains a separate regression test.

## Sample and results

The sample uses compiler-accepted captures with locals drawn from booleans,
unit, common integers and references to these types. In priority order it
takes every dereference, switch, move without calls and reference return
remaining after earlier categories, plus the first six remaining calls in
capture order. This biases the sample toward operations that challenge
permissions, reference flow and joins. It excludes aggregates and is
unsuitable for estimating a success rate across all 7,027 bodies.

| Primary risk | Selected | Projected with rows | WellTyped | BorrowSafe | Both |
| --- | ---: | ---: | ---: | ---: | ---: |
| Dereference | 28 | 28 | 21 | 23 | 20 |
| Reference return | 20 | 20 | 14 | 20 | 14 |
| Switch | 6 | 6 | 4 | 5 | 4 |
| Move | 1 | 1 | 0 | 0 | 0 |
| Call | 6 | 6 | 6 | 6 | 6 |
| Total | 61 | 61 | 45 | 54 | 44 |

The runner instantiates the existing x86-64 frame, extracts the result type
from the lowered function and supplies input cells from parameter types.
The declaration and permission choices remain explicit test assumptions.
A scalar behind a mutable parameter is writable. For capture 1892, body 0,
local 3 is writable because the source declares `let mut v`. Optimized MIR
omits that binding permission. In 1912 the harness explicitly permits
reusing comparison temporaries 2 and 3 across loop iterations. The sample supplies result
lifetime bounds from the pinned signatures, including the transitive
bounds through `'static`. In 0525 only the second input can escape.
The return in 1668 consumes the mutable input despite the optimized
Copy operand. The driver supplies this move explicitly.

### Evidence and proof boundaries

The sample supplies immutable allocations for unit references in 3026,
3163, 3173 and 3175, the integer references in 1560 and 2800, and six
range constants in 2988. It provides generic substitutions in 1173, 1560
and 3026. In 1965 the unit receiver selects the captured implementation
of `X::m`, whose contract returns its input. The driver checks this alias
against the projected route and the actual call operands. The full scan
does not supply these fixture-specific facts.

Five callers use [explicit imports](../Rust/Translation/Projection/ContractRoot.lean).
The TSV lists those names under `imports`. The runner lowers only the caller
for these rows. The following contracts remain assumptions.

| Capture | Imported behavior |
| --- | --- |
| 0032, 0072, 0075 | The listed local callees have closed scalar signatures and preserve reference origins. Their assertions, panic paths and library calls remain behind that boundary. |
| 1085 | The imported `foo` preserves reference origins. Formatting and I/O remain inside that call. |
| 3883 body 2 | The instantiated `apply` returns the reference from argument zero. BorrowSafe passes under this contract. Typing remains open. |

Four of the 44 paired proofs use these imports. All direct calls use
declared Rattle contracts. Compatibility requires the callee to meet its
contract, including resource restoration and call-measure obligations.
A successful caller proof does not establish the callee implementation.

### Open obligations in the original comparison

| Captures | Missing evidence or automation |
| --- | --- |
| 0568, 1555 body 0 | Typing for a switch on a loaded integer and checked negation with an abort edge. |
| 2988, 3163, 3173, 3175 | Typing for promoted storage and calls that return a static origin. All six pass borrow checking. |
| 0769, 1173, 1555 body 1, 1560, 2800, 3154 | Both judgments for stack references, loan placement, reborrows and transfers at joins. |
| 3026 | Typing for a function item passed to a generic callee before returning a static reference. |
| 3883 body 2 | Typing for a closure argument and a subsequent read of the returned reference. |
| 3855 | Borrow checking for a shared reborrow through a loaded mutable reference. The optimized copy requires origin evidence. |

A miss is an open proof obligation. The replay retains each miss in the
denominator and checks successful declarations again in a clean process.

## Implemented judgments

`WellTyped` pairs an `Inputs.EntryMatches` proof with a `TypedProgram`.
The shared [TypedBlocks relation](../Rust/Logic/Typing/Blocks.lean) admits multiple
incoming states at each join. Register programs use source block indices
and track root locations. Stack programs use lowered arm indices and track
sources after their storage prologue. The instruction relations check
layouts, routes, calls, return types and transfers to successor states.
Straight-line registers use the same relation with a terminal entry row.
Transfers, scoped spills, cell returns and exchanges retain their existing
instruction certificates. The compatibility theorem consumes the boundary
and program separately.

For capture 3791, the [indirect read proof](../Rust/Proofs/Compatibility/References/Nested.lean)
uses the pointer loaded from the input cell to locate the second read.
Each load checks the concrete layout and both destination registers.
The input contract supplies the pointer cell and a readable referent.
The result contract receives both resources and the typed value. The
checker currently recognizes two consecutive loads followed by a return.

`BorrowSafe` continues to quantify over one shared schedule. The existing
`borrow_safe_iff_certified` theorem relates it to invariants over origin
environments, loans and local states. For graphs satisfying `ValueGraph`,
the [loop tactic](../Rust/Proofs/Coverage/Loops.lean) uses the proved
value characterization to discharge the origin obligations. It computes
sets of incoming states per local, starting from the parameter boundary.
Each state is fresh, available or moved. The kernel checks entry, each
whole-local transition and closure under every outgoing edge. The number
of inference rounds limits search only. An incomplete candidate fails.
The tactic currently leaves general loan schedules and reference escapes
to other proofs.

The value graph checker requires a reference-free result on reachable returning
terminal rows. Diverging paths have no result obligation. For direct
transfers, `transfer_sound` checks the linked input origins against the
supplied escape set. The place trace needs Copy permission for a copy,
and the route check independently excludes copying exclusive components.

The [origin row checker](../Rust/Proofs/Coverage/OriginRows.lean) composes
rows that preserve the incoming reference environment with a terminal
transfer from static storage. An entry transfer can also initialize a
temporary reference. In that case the checker carries the updated origins
into successor blocks and checks scalar accesses through live references.
Its certificate checks source events,
successors, register bounds and route positions. The separate path check
establishes initialization and permission for the same events. A static
origin gives no permission to load the corresponding allocation.
