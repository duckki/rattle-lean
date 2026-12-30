<!-- Local: Instructions for checking Rattle judgments on the pinned Rust corpus. -->
# Rattle MIR judgment runs

The Rust driver supplies compiler identities, access rows and type evidence.
All typing and borrow goals refer to a lowered Rattle function. Run
`make rust-judgment-scan` on the pinned captures. Each TSV row records the
first failed stage and diagnostic or the two executable check results.

A scan success counts a pair of executable checks. Kernel replay reports
the number of bodies with result lifetime bounds, store bounds and
supplementary effects. The categories can overlap. With `--source-rows`,
the report also counts path proofs that trust the driver's projection.
The kernel checks the judgments against those supplied rows. The generated
Lean files mark each affected case. See the [replay instructions](rust-judgments.md#kernel-replay).

| Run | Reached | Typed | Borrow | Both |
| --- | ---: | ---: | ---: | ---: |
| Singleton baseline | 1,356 | 871 | 1,109 | 852 |
| Dependency linking and type ordering | 2,512 | 902 | 1,671 | 879 |
| Symbolic Rattle parameters | 3,083 | 926 | 1,802 | 879 |
| Dispatch, stores and projected Copy | 3,083 | 1,221 | 1,847 | 1,165 |
| Pure expression certificates | 3,083 | 1,237 | 1,847 | 1,180 |
| Loads and return-sensitive value graphs | 3,083 | 1,241 | 1,865 | 1,186 |
| Direct signatures and reference cells | 3,083 | 1,298 | 1,865 | 1,241 |
| Transfers to temporary references | 3,083 | 1,298 | 1,876 | 1,241 |
| Indirect reads through reference cells | 3,083 | 1,299 | 1,876 | 1,242 |
| Uniform unit returns | 3,083 | 1,407 | 1,876 | 1,350 |
| Linked frames and variant construction | 3,083 | 1,624 | 1,876 | 1,494 |
| Stack homes and nested variant tags | 3,083 | 1,896 | 1,886 | 1,640 |
| Materialized singleton results | 3,083 | 1,910 | 1,970 | 1,724 |
| Separate value layouts and loan families | 3,174 | 1,939 | 2,030 | 1,749 |
| Non-null fields in untagged variants | 3,174 | 1,951 | 2,030 | 1,752 |
| Addresses of projected storage | 3,174 | 1,960 | 2,030 | 1,752 |
| Variant and closure capture permissions | 3,174 | 1,960 | 2,078 | 1,752 |
| Layout-checked product projections | 3,174 | 1,976 | 2,078 | 1,763 |
| Checked arithmetic and layout queries | 3,174 | 1,977 | 2,078 | 1,763 |
| Projected fields and tag inspection | 3,174 | 1,977 | 2,128 | 1,763 |
| Compiler repeat counts and instantiated frames | 3,181 | 1,982 | 2,135 | 1,768 |
| Singleton constants and function items | 3,182 | 1,982 | 2,136 | 1,768 |
| Unique variants and normalized field shapes | 3,187 | 1,982 | 2,136 | 1,768 |
| Initialized drops and uninhabited register types | 3,187 | 1,992 | 2,136 | 1,778 |
| Field encodings of uninhabited products and sums | 3,187 | 1,997 | 2,136 | 1,783 |
| Stack and input field aliases | 3,187 | 1,999 | 2,136 | 1,783 |
| Checked element addresses and temporary pointer paths | 3,187 | 2,001 | 2,136 | 1,785 |
| Zero-offset address formation | 3,187 | 2,025 | 2,136 | 1,785 |
| Boolean operations and wrapping shifts | 3,187 | 2,026 | 2,136 | 1,786 |
| Shared reborrows through loaded pointers | 3,187 | 2,027 | 2,136 | 1,786 |
| Raw address formation | 3,187 | 2,029 | 2,136 | 1,787 |
| Stores to fields of initialized products | 3,187 | 2,032 | 2,136 | 1,787 |
| Metadata for unsized final fields | 3,188 | 2,033 | 2,137 | 1,788 |
| Carry indexed prefixes through nested product accesses | 3,188 | 2,035 | 2,137 | 1,790 |
| Pointer and floating comparisons with checked positive divisors | 3,188 | 2,036 | 2,137 | 1,790 |
| Non-null addresses through bounded raw displacements | 3,188 | 2,037 | 2,137 | 1,790 |
| Check fixed ranges and bounded addresses during cleanup | 3,188 | 2,037 | 2,138 | 1,790 |
| Read contiguous fields through displaced addresses | 3,188 | 2,038 | 2,138 | 1,791 |
| Type Boolean conversions to all integer widths | 3,188 | 2,039 | 2,138 | 1,792 |
| Preserve a full slice through a zero byte shift and equal length | 3,188 | 2,040 | 2,138 | 1,792 |
| Check normalized array and function signature slots | 3,189 | 2,041 | 2,139 | 1,793 |
| Reborrow a wide slice through a one-field wrapper | 3,190 | 2,042 | 2,139 | 1,793 |
| Rebuild nominal products around a widened pointer | 3,191 | 2,042 | 2,139 | 1,793 |

## Linking

`OpenDocument.linkRoot` starts from the requested item and assigns dense
indices before descending into direct dependencies. Original indices remain
in `LinkedRoot.origins`. This preserves recursive edges and lets projected
call contracts use the compiler identity. Captured local bodies require
an unambiguous definition and compiler evidence of locality. A missing
callee needs a caller- and type-slot-specific executable leaf model with an
explicit effect summary. Model correctness remains a caller obligation.
No external models are assumed in the corpus scan.

A hidden marker can carry a family of loans in the projection and have a
unit representation in the emitted code. A box also retains the type of its
payload when loan projection groups its components. The compiler shape
supplies these layouts. Borrow checking uses the separate projected table.

The original type slots survive dependency-ordered emission. Thin pointers
can be patched after their targets are emitted. Unresolved by-value cycles
are errors. `LinkInputs.promotions` supplies actual initializers in original
storage order. Static reference and byte-length facts from the capture
inform access projection and cannot reconstruct missing initializer bytes.
Closures requiring additional ABI remapping, generic call substitutions
and unavailable external implementations can still block lowering.

## Linked frames and layouts

For closed functions the scanner instantiates the emitted Rattle terms
and resolves local and result types against the linked declarations.
[The lookup proof](../Rust/Proofs/Coverage/LinkedFrame.lean) checks that
declaration IDs are distinct and shows that the kernel's list lookup and
the executable program's hash table agree. Direct calls resolve the
callee's terms in its own environment.

[Variant construction](../Rust/Proofs/Coverage/Variants.lean) checks the
variant index, operands, destination and encoding of the selected tag.
The [layout proof](../Rust/Proofs/Compatibility/References/Layout.lean)
shows that computing a field one level deeper preserves its encoder and
decoder. This handles products, arrays and tagged variants with plain
representations. In the original group of 251 single aggregate assignments
all 137 register-only programs passed both checks. The other 114 use stack
storage and now also pass both checks.

The [linear storage judgment](../Rust/Logic/Typing/Storage/Linear.lean) tracks
initialized registers, allocated homes and the source name of each loaded
operand. Its [compatibility proof](../Rust/Proofs/Compatibility/Storage/Linear.lean)
uses separation to keep the other slots intact across a load or store.
The checker proves the layout round trip recursively. Separate tags must
fit and leave all fields intact. A [nested tag](../Rust/Proofs/Compatibility/References/Niches.lean)
can identify the outer variant when every tag of the nested field selects it.
Eight of the 251 bodies construct from a type without any encodable value.
The proof derives this from the absence of both explicit and default tags.
These judgments say nothing about executions with inhabited arguments.

The transfer check also runs on rows with no escaping inputs, independently
of typing. These rows need no additional lifetime premise.

## Singleton results

The optimized input can omit the assignment of a unique zero-sized
return value. The [emitter](../Rust/Translation/Emit/Singletons.lean)
recognizes products with one constructor and arrays with zero length or
a singleton element type. It preserves explicit stores. When initialization
was elided, it constructs the value in Rattle and projects the write before
the move. This accounts for 84 additional pairs, including 14 with a nested
product or array. The expression checker verifies the array repetition
intrinsic, including the type and encoding of its element. Fresh temporaries
computed from constants or other such temporaries carry no source reads.
The [regression checks](../tests/Checks/RustJudgmentScan.lean) also reject
unwritten scalars, ambiguous tags and empty types.

## Generic Rattle frames

Symbolic linking preserves type parameters, usize binders and associated
projections as Rattle parameters. The per-item binder table identifies
associated projections by declaration and argument slot. Explicit
`BorrowArgs` override symbolic binding. Caller substitutions are supplied
by type slot. The access projection retains opaque families and Copy facts.
It shares the linked identities, body and evidence with the lowering.

`rust_uniform` verifies register transfers with identical Rattle type terms
for every frame interpreting those terms with layouts and the declared
result. The theorem is conditional on a valid frame. It does not prove that
a trait implementation exists or infer a concrete layout. The driver leaves
unknown Copy, mutation and escape permissions ungranted. It counts generic
checks separately in the TSV. The local kernel checks cover generic,
associated and const-parameter transfers.

## Dispatch and expressions

The dispatch tactic checks each arm against the same incoming root locations.
Every successor must stay in the checked table. This covers loops whose
register locations stay fixed. The straight-line tactic shares the arm
checker. Both consume projected reads in operand order and check the
destination write. An expression certificate must establish a defined,
typed result for every admissible input. Integer comparisons, wrapping
addition, subtraction and multiplication, and truncating casts have
certificates. Strict arithmetic still needs evidence excluding overflow.

Of 571 symbolic bodies, 132 pass uniform typing and 147 pass borrow checking.
The 108 passing both include direct unit returns. The proof checks the
declared result, the constant and the empty remaining access trace for every
valid frame. Capture 3181 body 3 also returns unit but first stores a generic
argument in a stack slot. That store still needs a separate proof. The scan supplies no external models, accounting for all
3,075 unresolved roots. A further 869 fail lowering. The TSV records the
first failure, so supplying a model may expose another obligation.

## Calls and reference cells

The direct call checker uses a closed Rattle signature for each resolved
function ID. It consumes ordered operands and checks the destination type.
The [routed checker](../Rust/Proofs/Coverage/Routed.lean) additionally
checks a declared alias position against the actual source and destination
slots. It accepts arbitrary incoming locations because its instructions
do not read through those pointers. A call that touches a referent still
requires a resource contract.

The [cell checker](../Rust/Proofs/Coverage/Cells.lean) handles a pointer
load through a parameter, a scratch register and either a direct return
or a reborrow of the loaded pointer. The
transfer proof verifies each crossed reference and requires Copy permission
at the precise path. For example, 2844 uses the implied lifetime bound on
the inner shared reference. See the [sample report](rust-judgments.md)
for the conditional proofs and outstanding obligations.
