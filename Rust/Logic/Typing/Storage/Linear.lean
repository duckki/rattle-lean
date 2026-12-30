-- Local: Type register computations interleaved with scoped stack homes.
module

public import Rust.Logic.Typing.Storage.Linear.Operations

@[expose] public section
namespace Rust.Storage.Linear
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.References Rust.Transfers Rust.Borrow.Places

variable {D : Declarations}

/-- Every read is initialized independently of the stack/register allocation.
    The trace records source operations, excluding the allocation and transfers
    of a parameter to its initial storage. -/
inductive Segment (F : Frame D) (imports : RegisterTypes) (n : Nat) :
    Edge → Homes → State → List Borrow.Places.Event → Body → Prop where
  /-- The chosen alternative belongs to this pointer and this visit.
      A different visit to the same node can select another cell. -/
  | openGraph {edge homes q i key origin cells xs b} :
      GraphSource F imports q i key origin → imports.readGraph.lookup key = some cells →
      cells ≠ [] → (∀ cell ∈ cells, Segment F imports n edge homes
        (q.record i [] (.graph key (some cell) origin)) xs b) →
      Segment F imports n edge homes q xs b
  /-- The path includes each intervening variant. An observation on
      one successful payload cannot be used at a sibling position. -/
  | observeInteger {edge homes q i id trail ty k value xs b}
    : Publication q i id trail → local_type F i = some ty →
      imports.returns ⟨id,[]⟩ = .observed (.exactValue (.int k (.pos value))) trail →
      Segment F imports n edge homes (q.record i [] (.number k value)) xs b →
      Segment F imports n edge homes q xs b
  /-- Open a returned pointer's actual invariant. Every allowed
      alternative must support the same continuation. -/
  | openResult {edge homes q i id trail ty cells cap xs b}
    : Publication q i id trail → local_type F i = some ty →
      imports.returns ⟨id,[]⟩ = .alternatives cells cap trail true →
      cells ≠ [] →
      (∀ cell ∈ cells, Segment F imports n edge homes
        (q.record i [] (.protectedResult cell cap)) xs b) →
      Segment F imports n edge homes q xs b
  | finish {edge homes q xs} : edge.leaves none q xs →
      Segment F imports n edge homes q xs .skip
  | leave {edge homes q xs k tail} : edge.leaves (some k) q xs →
      Segment F imports n edge homes q xs (.exit k ⨾ tail)
  /-- A loop header may discard facts. Its source position and remaining
      events stay fixed. A jump cannot erase an outstanding operand. -/
  | weaken {edge homes q r xs b} {a b' : Cursor} :
      q.pending = [] → q.tracing = some a → r.tracing = some b' → a.Agrees b' →
      (r.deposits = none ∨ r.deposits = q.deposits) →
      (∀ i, r.hidden i → q.hidden i) →
      Provides (homes ++ variantKeys imports.variants) q {r with hidden := fun _ => false} →
      Segment F imports n edge homes r xs b → Segment F imports n edge homes q xs b
  /-- A partial loop may resume at any of a family of certified states.
      Each index has its own continuation predicate. Every reachable back
      edge must establish a member of the family, including fallthrough.
      Deeper exits continue to use the enclosing edge. -/
  | cycle {edge : Edge} {homes q xs b tail}
      (inv resume : Nat → State → List Borrow.Places.Event → Prop) :
      edge.cycles = true → (∃ i, inv i q xs) →
      (∀ i s ys, inv i s ys → Segment F imports n (edge.enter (resume i)) homes s ys b) →
      (∀ i s ys, resume i s ys → ∃ j, inv j s ys) →
      Segment F imports n edge homes q xs (.loop b ⨾ tail)
  /-- A finite derivation through a block or loop must justify the
      continuation at every reachable exit, including every back edge.
      Dispatch invariants separately cover cycles of unbounded length. -/
  | scope {edge homes q xs b tail} (looping : Bool) (resume : State → List Borrow.Places.Event → Prop)
    : Segment F imports n (edge.enter resume) homes q xs b →
      (∀ s ys, resume s ys → Segment F imports n edge homes s ys
        (if looping then .loop b ⨾ tail else tail)) →
      Segment F imports n edge homes q xs ((if looping then .loop b else .block b) ⨾ tail)
  /-- A register can be refined before its next use. Every value
      admitted by its type and the current facts must be covered. -/
  | casesLocal {edge homes q i c raw b} (groups : List Refinements)
    : q.live i = true → local_type F i = some c →
      (∀ l v, l i = some v → HasType D c v → q.Facts l → q.Agreement l →
        ∃ r ∈ groups, Observed q.live l r) →
      (∀ r ∈ groups, Segment F imports n edge homes (q.refined r) raw b) →
      Segment F imports n edge homes q raw b
  /-- As with register alternatives, all possible decoded contents must
      be covered. The instruction stream and source accesses are unchanged. -/
  | casesHome {edge homes q a c raw b} (groups : List SavedLinks)
    : (a,a,c) ∈ homes → q.filled a = true → SavedLinks.Cover D c groups →
      (∀ fields ∈ groups, Segment F imports n edge homes (q.observeFields a fields) raw b) →
      Segment F imports n edge homes q raw b
  /-- A finite prediction supports a separate continuation for every
      possible value. No other register or storage fact is changed. -/
  | alternatives {edge homes q xs b x vs}
    : q.possible x = some vs →
      (∀ v ∈ vs, Segment F imports n edge homes (q.note x (some [v])) xs b) →
      Segment F imports n edge homes q xs b
  /-- Recover a declared result through its provenance, including after
      copies. Overwriting the register invalidates the provenance. -/
  | observed {edge homes q xs b x id owner fact}
    : q.links x [] = some (.returned id owner) → imports.returns ⟨id,[]⟩ = .observed fact →
      Segment F imports n edge homes (q.learn x (some fact) none) xs b →
      Segment F imports n edge homes q xs b
  | assembleRegion {edge homes q xs b x a id count r}
    : AssembledRegion D imports q x a id count r →
      Segment F imports n edge homes (q.record x [] (.parameter a)) xs b →
      Segment F imports n edge homes q xs b
  /-- Recover a provider contract from the values of the components.
      This does not depend on the syntax used to assemble them. -/
  | subregion {edge homes q xs b x i a data size off start cut bound}
    : Subregion D imports q x i a data size off start cut bound →
      Segment F imports n edge homes
        (q.restrictRegion x a size (unsigned_word D.target) (bound.shorten cut)) xs b →
      Segment F imports n edge homes q xs b
  /-- Copying a non-null pointer preserves either its equality with
      the live source or just its nonzero address. Only the latter
      fact can survive an overwrite of the source register. -/
  | pointerCopy {edge homes q xs tail x y action i path} (identity : Bool)
      (origin : Option (Local × Local × Path))
    : (origin = none ∨ q.inspection imports y = origin ∨ q.ownerInspection imports y = origin) →
      (action = .copy ∨ action = .move) →
      ((q.pending = [] ∧ i = y ∧ path = []) ∨ q.pending = [(y,i,path)]) →
      q.hidden y = false → q.live y = true →
      local_type F y = some (.scalar .non_null) →
      (local_type F x = some (.scalar .raw_pointer) ∨ local_type F x = some (.scalar .non_null)) →
      Preserves homes x →
      Segment F imports n edge homes
        (q.put x (if identity then addressLink (identityAddress y) else q.inspectedLinks y origin)) xs tail →
      Segment F imports n edge homes q ((i,⟨path,action⟩) :: (x,⟨[],.write⟩) :: xs)
        (.assign x (.operand (.copy y)) ⨾ tail)
  | viaOwner {edge homes q stmt tail xs ys}
    : q.viaOwner imports stmt xs (homes.map Prod.fst) = some ys →
      Segment F imports n edge homes q ys (stmt ⨾ tail) →
      Segment F imports n edge homes q xs (stmt ⨾ tail)
  /-- A payload assignment may install its enclosing variant in one
      store. Require the actual constructor, destination projection and
      variant path. The physical store must own the whole cell. -/
  | payloadWrite {edge homes q i path cell offset p ty k op x xs tail}
    : Projection F i p path cell offset → concrete (context_for F) ty = some cell →
      singlePayload D cell k = true →
      Segment F imports n edge homes q ((i,⟨path,.write⟩) :: xs)
        (.assign x (.construct ty k [op]) ⨾ .store p (.copy x) ⨾ tail) →
      Segment F imports n edge homes q
        ((i,⟨path ++ (List.replicate k .right ++ field 0),.write⟩) :: xs)
        (.assign x (.construct ty k [op]) ⨾ .store p (.copy x) ⨾ tail)
  /-- A weaker register fact can drop an origin altogether or retain
      just its nonzero address. No storage permission follows from the
      latter, even if the original offset was known exactly. -/
  | weakenFacts {edge homes q xs b links}
    : (∀ i path ref, links i path = some ref → q.links i path = some ref ∨
        ref = .nonzero ∧ (q.links i path).any Link.nonNull = true) →
      Segment F imports n edge homes (q.withLinks links) xs b →
      Segment F imports n edge homes q xs b
  /-- A physical arm can consume a common prefix of source events
      followed by the normal outcome of a direct call. An alternative
      may omit result writes only if it cannot re-enter the dispatcher.
      All loan effects, including those on exit, remain in the graph. -/
  | choice {edge : Edge} {homes q mid raw xs others b}
    : edge.exits = (mid,xs) :: others →
      (∀ row ∈ others, ExitTrace edge.Stops xs row) →
      Segment F imports n (edge.after mid) homes q (raw ++ xs) b →
      Segment F imports n edge homes q raw b
  /-- All continuations must agree on the operands already evaluated
      before the branch. Their remaining effects stay separate. -/
  | common {edge : Edge} {homes q xs reads b}
    : edge.exits ≠ [] → reads ≠ [] → (∀ r ∈ edge.exits, reads <+: r.2) →
      Segment F imports n (edge.dropReads reads.length) homes q (xs ++ reads) b →
      Segment F imports n edge homes q xs b
  | allocate {edge : Edge} {homes q a ty c xs b}
      {resume : Option Nat → State → List Borrow.Places.Event → Prop}
    : Preserves homes a → (∀ i r d, (i,r,d) ∈ homes ++ variantKeys imports.variants → a ≠ i) →
      q.clearFor a (homes ++ variantKeys imports.variants) = true → n ≤ a → q.live a = false → q.filled a = false → q.pending = [] →
      local_type F a = some (.scalar .non_null) →
      concrete (context_for F) ty = some c → HasLayout D c →
      Segment F imports n (onLeave resume edge.cycles) ((a,a,c) :: homes) q xs b →
      (∀ d s ys, resume d s ys → edge.releases a d s ys) →
      Segment F imports n edge homes q xs (.with_storage a ty b ⨾ .skip)
  | spill {cycles homes q i a ty c xs tail}
    : (a,a,c) ∈ homes → i < n → q.live i = true → q.filled a = false → q.pending = [] →
      local_type F i = some c → concrete (context_for F) ty = some c →
      HasLayout D c → Storable D c →
      Segment F imports n (closedEdge cycles) homes (q.spill a i) xs tail →
      Segment F imports n (closedEdge cycles) homes q xs (.store (.deref (.copy a) ty) (.copy i) ⨾ tail)
  /-- A write must own the entire selected cell and restore its declared
      type. The access event uses the register that performs the store. -/
  | write {edge homes q a place i path c off src reads xs tail}
    : q.live a = true → q.original a = true → imports.cap a = true →
      Location F q false place a off i path c → (off,c) ∈ imports.cellsAt a →
      HasLayout D c → Storable D c → Operands F q.live q.hidden (q.storeAccess i path).1 [c] [src] reads →
      Segment F imports n edge homes q.flush xs tail →
      Segment F imports n edge homes q (reads ++ (q.storeAccess i path).2 :: xs) (.store place src ⨾ tail)
  /-- A whole-cell write can reach a stack allocation by its address
      or by a derived pointer. The same type must cover the entire
      allocation, and only the owner of that allocation is initialized. -/
  | writeHome {edge homes q a place i path c src reads xs tail}
    : (a,a,c) ∈ homes → Location F q true place a 0 i path c →
      HasLayout D c → Storable D c → Operands F q.live q.hidden (q.storeAccess i path).1 [c] [src] reads →
      Segment F imports n edge homes (q.flush.store a) xs tail →
      Segment F imports n edge homes q (reads ++ (q.storeAccess i path).2 :: xs) (.store place src ⨾ tail)
  /-- A full replacement can retain decoded component facts just as
      a destination of a computation can. The slot need not have been
      initialized before this assignment. -/
  | saveHome {edge homes q a place i path c y reads xs tail fields}
    : (a,a,c) ∈ homes → Location F q true place a 0 i path c →
      HasLayout D c → Write.RoundTrip (layout_for D c) → q.records y fields homes →
      Operands F q.live q.hidden (q.storeAccess i path).1 [c] [.copy y] reads →
      Segment F imports n edge homes (q.flush.saveAs a (.saved fields)) xs tail →
      Segment F imports n edge homes q (reads ++ (q.storeAccess i path).2 :: xs)
        (.store place (.copy y) ⨾ tail)
  /-- A store followed by a load of the whole slot or a
      product component preserves the corresponding register links.
      Both source accesses are still checked. -/
  | reload {edge homes q a parent start place i path c y reads p j sub off child trail x pending raw xs tail after events setup}
    : (a,a,parent) ∈ homes → WriteTarget D parent (q.filled a) start c →
      Location F q true place a start i path c →
      HasLayout D c → Write.RoundTrip (layout_for D c) →
      Operands F q.live q.hidden (q.storeAccess i path).1 [c] [.copy y] reads →
      ReloadPath F homes (q.flush.store a) a y (start + off) child p j sub after events setup →
      ExactPart D c off child trail →
      Preserves homes x → local_type F x = some child → HasLayout D child →
      LoadUse F child after j sub x pending raw xs →
      Segment F imports n edge homes
        { after.put x (after.reloaded imports a (start + off) j sub y trail) with pending } xs tail →
      Segment F imports n edge homes q (reads ++ (q.storeAccess i path).2 :: (events ++ raw))
        (.store place (.copy y) ⨾ setup (.assign x (.load p) ⨾ tail))
  /-- Writing part of an already initialized allocation preserves the
      enclosing value type and the state of the other stack slots. -/
  | writeFields {edge homes q a parent place off i path c src reads xs tail new}
    : (a,a,parent) ∈ homes → q.filled a = true
      → StackLocation F imports q place a off i path c
      → StackWritable D parent off c (q.sources a) → HasLayout D c
      → PartStore D homes q a parent off c src new
      → Operands F q.live q.hidden (q.storeAccess i path).1 [c] [src] reads
      → Segment F imports n edge homes (q.flush.patchHome a new) xs tail
      → Segment F imports n edge homes q (reads ++ (q.storeAccess i path).2 :: xs)
          (.store place src ⨾ tail)
  | capture {edge homes q place i path c refs x xs tail pending raw}
    : ProtectedRead F imports q place i path c refs →
      Preserves homes x → q.pending.lookup x = none →
      local_type F x = some c → HasLayout D c → LoadUse F c q i path x pending raw xs →
      Segment F imports n edge homes {q.put x refs with pending} xs tail →
      Segment F imports n edge homes q raw (.assign x (.load place) ⨾ tail)
  /-- Recover a typed field from the particular allocation initialized
      by the caller. Both its byte offset and its component trail are
      supplied by the layout proof. -/
  | readAllocation {edge homes q i id start parent source result nz bounded place path off c trail
      fields x pending raw xs tail} (slot : UniqueDeposit q id)
    : slot.prior = some fields → PublishedAddress F q i id result start →
      imports.returns ⟨id,[]⟩ = .storage parent source result nz bounded →
      Projection F i place path c off → ExactPart D parent (start + off) c trail →
      Preserves homes x → q.pending.lookup x = none →
      local_type F x = some c → HasLayout D c → LoadUse F c q i path x pending raw xs →
      Segment F imports n edge homes {q.put x (fromDeposit fields trail) with pending} xs tail →
      Segment F imports n edge homes q raw (.assign x (.load place) ⨾ tail)
  /-- Retain an initialized allocation and exact scalar observations.
      In addition to writable bytes, require a round trip of the
      complete stored value and an unambiguous publication. -/
  | storeAllocation {edge homes q i owner path ty c x reads xs tail ptr id source result nz bounded}
      (slot : UniqueDeposit q id) (fields : RecordedValues)
    : StorageTarget F imports q i owner path c → AllocationAddress F q i id result
      → imports.returns ⟨id,[]⟩ = .storage c source result nz bounded
      → (∀ e ∈ fields, FieldValue imports q x e.1 e.2) → Write.RoundTrip (layout_for D c)
      → local_type F i = some ptr → concrete (context_for F) ty = some c → HasLayout D c
      → Storable D c
      → Operands F q.live q.hidden (q.storeAccess owner path).1 [c] [.copy x] reads
      → Segment F imports n edge homes (slot.replace fields) xs tail
      → Segment F imports n edge homes q (reads ++ (q.storeAccess owner path).2 :: xs)
        (.store (.deref (.copy i) ty) (.copy x) ⨾ tail)
  /-- Writable storage returned by a call may be initialized through
      a copy of the original pointer. The result contract identifies
      the owned path and the cell layout. No prior value is required. -/
  | writeStorage {edge homes q i owner path ty c src reads xs tail ptr}
    : StorageTarget F imports q i owner path c → local_type F i = some ptr
      → concrete (context_for F) ty = some c → HasLayout D c → Storable D c
      → Operands F q.live q.hidden (q.storeAccess owner path).1 [c] [src] reads
      → Segment F imports n edge homes q.flush.discard xs tail
      → Segment F imports n edge homes q (reads ++ (q.storeAccess owner path).2 :: xs)
        (.store (.deref (.copy i) ty) src ⨾ tail)
  /-- A live copy may use the full share of a cell protected across
      calls. The store restores that share and its parent invariant. -/
  | writePublished {edge homes q i start parent o valid place off name path c src reads xs tail}
    : UpdateBase F imports q i start parent o valid →
      Location F q false place i (start + off) name path c → WritablePart D parent off c o valid →
      HasLayout D c → Storable D c →
      Operands F q.live q.hidden (q.publishedStore imports i name path).1 [c] [src] reads →
      Segment F imports n edge homes q.flush xs tail →
      Segment F imports n edge homes q (reads ++ (q.publishedStore imports i name path).2 :: xs)
        (.store place src ⨾ tail)
  /-- The slot and its replacement are two independent publications.
      Restoring the slot requires the replacement's precise permission. -/
  | replacePointer {edge homes q i parent fields off t cap place name path y reads xs tail} :
      SlotObject F imports q i parent fields → (off,t,cap) ∈ fields →
      Location F q false place i off name path (.scalar .non_null) →
      PublishedTarget F imports q y t cap →
      HasLayout D (.scalar .non_null) → Write.RoundTrip (layout_for D (.scalar .non_null)) →
      Operands F q.live q.hidden (q.publishedStore imports i name path).1 [.scalar .non_null] [.copy y] reads →
      Segment F imports n edge homes q.flush xs tail →
      Segment F imports n edge homes q (reads ++ (q.publishedStore imports i name path).2 :: xs)
        (.store place (.copy y) ⨾ tail)
  /-- A protected pointer slot may be updated only with a value that
      supplies the same target contract. Its provider must explicitly
      accept every replacement admitted by that contract. -/
  | writeSlot {edge homes q i r place off name path a d y reads xs tail} :
      HolderBase imports q i r → r ∈ imports.roots → imports.cap r = true →
      Location F q false place i off name path (.scalar .non_null) →
      imports.captureAt r off = some (a,d) → (r,off) ∈ imports.replacements →
      q.captureKey y = some (a,d) → HasLayout D (.scalar .non_null) →
      Write.RoundTrip (layout_for D (.scalar .non_null)) →
      Operands F q.live q.hidden (q.storeAccess name path).1 [.scalar .non_null] [.copy y] reads →
      Segment F imports n edge homes q.flush xs tail →
      Segment F imports n edge homes q (reads ++ (q.storeAccess name path).2 :: xs)
        (.store place (.copy y) ⨾ tail)
  | writeInner {edge homes q i a d parent place off name path c src reads xs tail source}
    : q.links i [] = some (.captured a d source) → imports.nested a d = some (true,parent) →
      Location F q false place i off name path c → WritablePart D parent off c →
      HasLayout D c → Storable D c →
      Operands F q.live q.hidden (q.protectedStore imports i name a d path).1 [c] [src] reads →
      Segment F imports n edge homes q.flush xs tail →
      Segment F imports n edge homes q (reads ++ (q.protectedStore imports i name a d path).2 :: xs)
        (.store place src ⨾ tail)
  /-- The stored value must satisfy the same invariant as any prior
      read whenever the continuation can use or return the cell. -/
  | writeView {edge homes q place name path src reads xs tail cap} {cell : CellView}
    : ViewSource F imports q place name path cell cap → cap = true →
      ((∀ l v, q.Facts l → Denotation.read (context_for F) l src = some v →
        HasType D cell.ty v → cell.accept D v) ∨ abortsImmediately imports tail = true) →
      HasLayout D cell.ty → Write.RoundTrip (layout_for D cell.ty) →
      Operands F q.live q.hidden (q.storeAccess name path).1 [cell.ty] [src] reads →
      Segment F imports n edge homes q.flush xs tail →
      Segment F imports n edge homes q (reads ++ (q.storeAccess name path).2 :: xs)
        (.store place src ⨾ tail)
  /-- A write must establish or preserve this field's tag. -/
  | writeVariant {edge homes q i a place name path src reads xs tail} {g : VariantCell} {x : VariantPayload}
      {off : Nat} {c : Concrete} {fields : SavedLinks}
    : q.links i [] = some (.captured a g.holder) → imports.nested a g.holder = none →
      g ∈ imports.variants → x ∈ g.payloads → imports.cap g.holder = true →
      PayloadStore F homes q x src off c fields →
      Location F q false place i (x.offset + off) name path c →
      HasLayout D c →
      Operands F q.live q.hidden (q.storeAccess name path).1 [c] [src] reads →
      Segment F imports n edge homes (q.setPayload x.key x.tag fields) xs tail →
      Segment F imports n edge homes q (reads ++ (q.storeAccess name path).2 :: xs)
        (.store place src ⨾ tail)
  /-- Every possible selector value must justify its own continuation. -/
  | readSelector {edge homes q i a place name path x xs tail pending raw} {g : VariantCell}
    : q.links i [] = some (.captured a g.holder) → imports.nested a g.holder = none →
      g ∈ imports.variants → imports.cap g.holder = true →
      Location F q false place i g.selector name path (.scalar (.int g.kind)) →
      Preserves homes x → q.pending.lookup x = none → local_type F x = some (.scalar (.int g.kind)) →
      HasLayout D (.scalar (.int g.kind)) → LoadUse F (.scalar (.int g.kind)) q name path x pending raw xs →
      (∀ k ∈ g.values, Segment F imports n edge homes
        (q.readSelector x pending g.guards k (g.control [k]).options) xs tail) →
      Segment F imports n edge homes q raw (.assign x (.load place) ⨾ tail)
  | writeSelector {edge homes q i a place name path src reads xs tail} {g : VariantCell}
    : q.links i [] = some (.captured a g.holder) → imports.nested a g.holder = none →
      g ∈ imports.variants → imports.cap g.holder = true →
      Location F q false place i g.selector name path (.scalar (.int g.kind)) →
      ((∀ l v, q.Facts l → Denotation.read (context_for F) l src = some v →
         admits (g.writable q.filled).options v) ∨ abortsImmediately imports tail = true) →
      HasLayout D (.scalar (.int g.kind)) → Write.RoundTrip (layout_for D (.scalar (.int g.kind))) →
      Operands F q.live q.hidden (q.storeAccess name path).1 [.scalar (.int g.kind)] [src] reads →
      Segment F imports n edge homes q.flush xs tail →
      Segment F imports n edge homes q (reads ++ (q.storeAccess name path).2 :: xs)
        (.store place src ⨾ tail)
  | readView {edge homes q place name path x xs tail pending raw cap} {cell : CellView}
    : ViewSource F imports q place name path cell cap →
      Preserves homes x → q.pending.lookup x = none → local_type F x = some cell.ty →
      HasLayout D cell.ty → LoadUse F cell.ty q name path x pending raw xs →
      Segment F imports n edge homes (({q.put x with pending} : State).learn x cell.fact cell.options) xs tail →
      Segment F imports n edge homes q raw (.assign x (.load place) ⨾ tail)
  /-- Restore the origins justified by the bytes at this location.
      The ordinary load and access trace checks still apply. -/
  | restoreUsing {edge homes q a parent place off i path c refs x xs tail pending raw scratch src output} (named : Bool)
    : SavedSite F imports homes q named a parent place off i path c src →
      Recovery D imports homes q a parent off src c refs → RestoreType imports refs c output →
      Preserves homes x → q.pending.lookup x = none → local_type F x = some output →
      HasLayout D c → RestoreUse F output q i path x refs scratch pending raw xs →
      Segment F imports n edge homes
        {q.put x (if named then q.fromSlot imports a off i path refs else refs) with
          pending, hidden := if scratch then enable q.hidden x else fun j => decide (j ≠ x) && q.hidden j} xs tail →
      Segment F imports n edge homes q raw (.assign x (.load place) ⨾ tail)
  | remember {edge homes q a ty c x xs tail pending raw}
    : (a,a,c) ∈ homes → q.filled a = true → concrete (context_for F) ty = some c →
      Preserves homes x → q.clearFor x (homes ++ variantKeys imports.variants) →
      q.pending.lookup x = none → local_type F x = some c → HasLayout D c →
      LoadUse F c q (q.owner a) [] x pending raw xs →
      Segment F imports n edge homes (q.rememberRead a x pending) xs tail →
      Segment F imports n edge homes q raw (.assign x (.load (.deref (.copy a) ty)) ⨾ tail)
  | load {edge homes q i place path c x xs tail pending raw chosen}
    : CellSource F imports homes q place i path c chosen → Preserves homes x →
      q.pending.lookup x = none → local_type F x = some c → HasLayout D c →
      LoadUse F c q i path x pending raw xs →
      Segment F imports n edge homes {q.put x with pending} xs tail →
      Segment F imports n edge homes q raw (.assign x (.load place) ⨾ tail)
  /-- Observe an initialized sum and use the selected constructor for
      adjacent reads. The continuation recovers the original contract
      and cannot use the temporary tag to justify a later load. -/
  | observeCell {edge homes q i place c s x raw xs tail}
      {resume : Nat → State × List Borrow.Places.Event × Body}
    : WholeCell F imports q i c → Projection F i place [.behind] c 0 → TagLayout D c s →
      Preserves homes x → x ≠ i → q.pending = [] →
      local_type F x = some (.scalar (.int .u32)) →
      (q.live x = false ∨ q.hidden x = true) → (∀ e ∈ xs, e.1 ≠ x) →
      TagAccess i [.behind] s.variants.length [] raw xs →
      (∀ k, k < s.variants.length →
        ReadPrefix F homes i c (.tagged [] k) (q.observeValue x k) xs tail
          (resume k).1 (resume k).2.1 (resume k).2.2) →
      (∀ k, k < s.variants.length →
        Segment F imports n edge homes (resume k).1 (resume k).2.1 (resume k).2.2) →
      Segment F imports n edge homes q raw (.assign x (.variant_at place) ⨾ tail)
  | observeTag {edge homes q a parent place i path off trail c s x raw xs tail src root label}
    : SavedSite F imports homes q false a parent place off i path c src →
      ExactPartFrom D parent src off c trail →
      TagLayout D c s → Preserves homes x → q.observedPlace i path = some (root,label) →
      local_type F x = some (.scalar (.int .u32)) →
      (q.live x = false ∨ q.hidden x = true) → (∀ e ∈ xs, e.1 ≠ x) →
      TagAccess root label s.variants.length trail raw xs →
      (∀ k, k < s.variants.length → (q.memory.entry a).admits k trail →
        (∃ fs, HasType D c (.aggregate c k fs)) →
        Segment F imports n edge homes (q.observeTag a x k trail) xs tail) →
      Segment F imports n edge homes q raw (.assign x (.variant_at place) ⨾ tail)
  | tag {edge homes q i place path c s x raw xs tail chosen root label}
    : TagSource F imports homes q place i path c s chosen → TagLayout D c s →
      Preserves homes x → q.observedPlace i path = some (root,label) →
      local_type F x = some (.scalar (.int .u32)) →
      (q.live x = false ∨ q.hidden x = true) → (∀ e ∈ xs, e.1 ≠ x) →
      TagAccess root label s.variants.length [] raw xs →
      Segment F imports n edge homes ((q.prepare x).note x (some (tagValues s.variants.length chosen))) xs tail →
      Segment F imports n edge homes q raw (.assign x (.variant_at place) ⨾ tail)
  | extract {edge homes q i k j parent c x xs tail remember}
    : q.live i = true → q.hidden i = false → local_type F i = some parent →
      Payload D q i parent j c k → local_type F x = some c → Preserves homes x →
      q.pending.lookup x = none →
      Segment F imports n edge homes (q.extract i j x k xs remember (isArrayValue parent)) xs tail →
      Segment F imports n edge homes q xs (.assign x (.extract (.copy i) k j) ⨾ tail)
  /-- Computing a shared address within a published extent preserves
      non-nullness, even if the intermediate register is a raw pointer.
      No read or write of the resulting location follows from this fact. -/
  | shift {edge homes q x a d off raw after xs tail}
    : ShiftUse F imports q x a off tail raw after xs → WithinAllocation F imports homes q a off →
      q.links d [] = some (.number (signed_word D.target) off) → q.hidden d = true →
      local_type F x = some (.scalar .raw_pointer) → Preserves homes x →
      q.pending.lookup x = none → (q.live x = false ∨ q.hidden x = true) →
      (∀ e ∈ xs, e.1 ≠ x) →
      Segment F imports n edge homes after xs tail →
      Segment F imports n edge homes q raw
        (.assign x (.intrinsic .offset [.copy a,.copy d]) ⨾ tail)
  /-- Select a single element of a live region with a checked index.
      The source path must denote that position at the actual length. -/
  | cursor {edge homes q i r a idx x ty c xs tail cap path}
    : RegionSource imports q i r → r.elementAccess = some cap →
      q.links a [] = some (.same i r.data) → InRegion D q i idx r path →
      q.pending = [(a,i,field 0)] → q.pending.lookup x = none →
      local_type F a = some c → concrete (context_for F) ty = some r.element →
      HasLayout D r.element → local_type F x = some (.scalar .non_null) → Preserves homes x →
      Segment F imports n edge homes (q.cursor x i r (unsigned_word D.target)
        (layout_for D r.element).size path (q.regionPosition i idx r)) xs tail →
      Segment F imports n edge homes q
        (q.indexReads (.further (.deref (.copy a) ty) (.copy idx)) ++ xs)
        (.assign x (.address_of (.further (.deref (.copy a) ty) (.copy idx))) ⨾ tail)
  | recode {edge homes q i x arg src rv dst refs fact reads raw rest xs tail next}
    : pureOperands rv = some [.copy i] → OperandView imports q i arg src fact
      → Operands F q.live q.hidden q.pending [arg] [.copy i] reads
      → Recode F q i src rv dst refs fact → local_type F x = some dst → Preserves homes x
      → OutputUse F homes q x dst refs raw next xs tail rest
      → Segment F imports n edge homes next xs tail
      → Segment F imports n edge homes q (reads ++ raw) (.assign x rv ⨾ rest)
  /-- A lifetime boundary may overwrite the whole slot with bytes of
      MaybeUninit<T>. Require the very same layout extent and alignment,
      and check the actual constant and its encoding, including padding.
      This is a storage reset and cannot initialize a value of T. -/
  | reset {edge homes q x a c fromTy bytes addr v xs tail}
    : (a,a,c) ∈ homes → q.pending = [] → q.reusable x = true →
      Preserves homes x → (∀ e ∈ xs, e.1 ≠ x) →
      concrete (context_for F) fromTy = some c →
      local_type F x = some addr → (addr = .scalar .raw_pointer ∨ addr = .scalar .non_null) →
      concrete (context_for F) bytes = some (.maybe_uninit_of c) →
      HasLayout D (.maybe_uninit_of c) →
      (layout_for D (.maybe_uninit_of c)).size = (layout_for D c).size →
      (layout_for D (.maybe_uninit_of c)).align = (layout_for D c).align →
      Write.RoundTrip (layout_for D (.maybe_uninit_of c)) →
      scalar_value (context_for F) bytes 0 = some v → HasType D (.maybe_uninit_of c) v →
      Segment F imports n edge homes (q.vacate a x) xs tail →
      Segment F imports n edge homes q xs
        (.assign x (.address_of (.deref (.copy a) fromTy)) ⨾
         .store (.deref (.copy x) bytes) (.constant bytes 0) ⨾ tail)
  /-- An address passed as an operand names the source location of the
      subsequent use. It must be accounted for by that operand list. -/
  | address {edge homes q x i path place xs tail ref c label}
    : Address F imports homes q place i path ref →
      (label = path ∨ label = q.publishedPath imports i path) → q.pending.lookup x = none →
      local_type F x = some c → (c = .scalar .non_null ∨ c = .scalar .raw_pointer) →
      Preserves homes x →
      Segment F imports n edge homes (q.hold i label x ref place) xs tail →
      Segment F imports n edge homes q (q.indexReads place ++ xs) (.assign x (.address_of place) ⨾ tail)
  /-- The physical address and the source loan may have different roots.
      A saved pointer only names the payload of its current owner. -/
  | borrow {edge homes q x i path a place j q' xs tail rest ref c reads} {label : Local × Path}
    : Address F imports homes q place i path ref →
      LoanName D imports homes q i path label →
      LoanUse F (homes.map Prod.fst) q ref place label.1 label.2 c a reads →
      q.canBorrow place i path → local_type F x = some c → Preserves homes x →
      Destination F homes (q.issue x ref label.1 label.2 a) x c j q' tail rest →
      Segment F imports n edge homes q' xs tail →
      Segment F imports n edge homes q (q.indexReads place ++ (reads ++ (j,⟨[],.write⟩) :: xs))
        (.assign x (.address_of place) ⨾ rest)
  | activate {edge homes q stmt e x xs tail}
    : q.activation stmt e = some x →
      Segment F imports n edge homes (q.activate x) xs (stmt ⨾ tail) →
      Segment F imports n edge homes q (e :: xs) (stmt ⨾ tail)
  | relay {edge homes q x y xs tail name c}
    : q.pending.lookup y = some name → q.pending.lookup x = none →
      q.hidden y = false → q.live y = true →
      local_type F y = some c → local_type F x = some c → Preserves homes x →
      (q.live x = false ∨ q.hidden x = true) → (∀ e ∈ xs, e.1 ≠ x) →
      Segment F imports n edge homes (q.relay x y name) xs tail →
      Segment F imports n edge homes q xs (.assign x (.operand (.copy y)) ⨾ tail)
  /-- Assign a value with a common guarantee for all internal choices.
      The continuation cannot depend on the selected alternative. -/
  | value {edge homes q x rv ops params reads c fact pending events next xs tail}
    : pureOperands rv = some ops →
      (∀ l vs, q.Facts l → Language.traverse (Denotation.read (context_for F) l) ops = some vs →
        ArgumentTypes D params vs →
          AllValues (ValuePost D c fact) (evaluate (context_for F) l rv)) →
      Operands F q.live q.hidden pending params ops reads → local_type F x = some c →
      Preserves homes x → ValueWrite q x ops fact pending events next xs →
      Segment F imports n edge homes next xs tail →
      Segment F imports n edge homes q (reads ++ events) (.assign x rv ⨾ tail)
  | observe {edge homes q x y xs ys tail rv event}
    : q.hidden y = false → Inspection F x y (readName q.pending y) tail rv event xs ys →
      Segment F imports n edge homes q ys (.assign x rv ⨾ tail) →
      Segment F imports n edge homes q (event :: xs) (.assign x rv ⨾ tail)
  /-- Check every argument even when the provider's normal postcondition
      is inconsistent with the reaching facts. No result is written and
      the continuation has no incoming state. -/
  | diverge {edge homes q x id ops params c reads tail}
    : imports.calls ⟨id,[]⟩ params c →
      Operands F q.live q.hidden q.pending params ops reads →
      local_type F x = some c →
      (∀ l vs v, q.Facts l →
        Language.traverse (Denotation.read (context_for F) l) ops = some vs →
        ArgumentTypes D params vs → HasType D c v →
        (imports.returns ⟨id,[]⟩).Holds D c vs v → False) →
      Segment F imports n edge homes q reads (.call x (.function id []) ops ⨾ tail)
  /-- A conditional result view can be installed only after
      establishing its precondition for the actual operands. -/
  | guarded {edge homes q q' x i id ops params reads c xs tail rest tests cell cap}
    : imports.calls ⟨id,[]⟩ params c →
      imports.returns ⟨id,[]⟩ = .guarded tests cell cap →
      q.checkTags ops tests = true →
      Operands F q.live q.hidden q.pending params ops reads →
      local_type F x = some c → Preserves homes x →
      Destination F homes (q.put x (protectedLink cell cap)) x c i q' tail rest →
      Segment F imports n edge homes q' xs tail →
      Segment F imports n edge homes q (reads ++ (i,⟨[],.write⟩) :: xs)
        (.call x (.function id []) ops ⨾ rest)
  | prepareCases {edge homes q x stmt ops params c reads prior cursor xs tail options groups}
    : TraceStep q stmt prior cursor xs →
      Computation F imports q x stmt ops params c → Prediction F imports q x stmt ops params options →
      Operands F q.live q.hidden (q.consumed ops) params ops reads →
      local_type F x = some c → Preserves homes x →
      q.reusable x = true → (∀ e ∈ xs, e.1 ≠ x) →
      Classifies F q x stmt ops params groups →
      (∀ r ∈ groups, Segment F imports n edge homes
        ((({q with tracing := cursor}.prepare x (q.waiting ops) (q.resultLinks stmt)
          (q.copies stmt reads)).note x options).afterCall stmt |>.refined r) xs tail) →
      Segment F imports n edge homes q (reads ++ prior) (stmt ⨾ tail)
  | classify {edge homes q q' x i stmt ops params reads c xs tail rest options groups used waiting}
    : Computation F imports q x stmt ops params c → Prediction F imports q x stmt ops params options →
      OperandSchedule q stmt ops x i used waiting → Operands F q.live q.hidden used params ops reads →
      local_type F x = some c → Preserves homes x →
      Destination F homes (({q.put x (q.resultLinks stmt) with pending := waiting}).note x options) x c i q' tail rest →
      Classifies F q x stmt ops params groups →
      (∀ r ∈ groups, Segment F imports n edge homes ((q'.afterCall stmt).refined r) xs tail) →
      Segment F imports n edge homes q (reads ++ (i,⟨[],.write⟩) :: xs) (stmt ⨾ rest)
  /-- A call with a reported outcome reads its operands on both edges.
      Only the successful edge binds a payload. The discriminant
      register is private scratch on both continuations. -/
  | report {edge homes q dst tag x callee ops inputs params status payload reads success
            q' normal afterStore unwind xs ys yes no a b} {owned : Bool}
    : Computation F imports q dst (.call dst callee ops) inputs params status →
      Operands F q.live q.hidden q.pending params inputs reads →
      (∀ v, HasType D status v → ResultRule.Holds D status [] v (.report payload)) →
      local_type F dst = some status → local_type F tag = some (.scalar (.int .u32)) →
      local_type F x = some payload → dst ≠ tag →
      Preserves homes dst → Preserves homes tag → Preserves homes x →
      ReportRows edge q.tracing (reads ++ success) (reads ++ ys) yes no a b →
      OutputUse F homes ((q.put dst).prepare tag) x payload (outcomeLinks callee (if owned then some x else none))
        success q' xs normal afterStore →
      Segment F imports n yes homes ({q' with tracing := a}.afterCall (.call dst callee ops)) xs normal →
      Segment F imports n no homes ({((q.put dst).prepare tag) with tracing := b}.afterCall (.call dst callee ops)) ys unwind →
      Segment F imports n edge homes q []
        (callReport dst tag x callee ops afterStore unwind)
  | eliminate {edge homes q x stmt ops params reads c tail}
    : Computation F imports q x stmt ops params c → Operands F q.live q.hidden q.pending params ops reads →
      local_type F x = some c → (∀ v, HasType D c v → False) →
      Segment F imports n edge homes q reads (stmt ⨾ tail)
  | ret {edge homes q op reads}
    : q.finished = true → Operands F q.live q.hidden q.pending [F.result] [op] reads →
      Segment F imports n edge homes q reads (.return op ⨾ .skip)
  | expand {edge homes q raw expanded tail}
    : Expansion F imports homes q tail raw expanded →
      Segment F imports n edge homes q expanded tail →
      Segment F imports n edge homes q raw tail
  | discard {edge homes q e xs tail}
    : Cleanup F imports homes q e → q.pending = [] →
      Segment F imports n edge homes q xs tail →
      Segment F imports n edge homes q (e :: xs) tail
  | inconsistent {edge homes q raw code i a c}
    : (i,a,c) ∈ homes → q.filled i = true → (q.memory.entry i).consistent = false →
      Segment F imports n edge homes q raw code
  | impossible {edge homes q c}
    : RequiredValue F imports q c → (∀ v, HasType D c v → False) →
      Segment F imports n edge homes q [] (.unreachable ⨾ .skip)
  /-- The test consumes its reads. Each feasible arm must account for the
      remaining accesses together with the common continuation. -/
  | branch {edge homes q x reads xs yes no tail}
    : Operands F q.live q.hidden q.pending [.scalar .bool] [x] reads →
      (q.allowsBool x true → Segment F imports n edge homes (q.tested x true) xs (Denotation.append yes tail)) →
      (q.allowsBool x false → Segment F imports n edge homes (q.tested x false) xs (Denotation.append no tail)) →
      Segment F imports n edge homes q (reads ++ xs) (.cond x yes no ⨾ tail)
  | choose {edge homes q x reads xs kind arms tail}
    : Operands F q.live q.hidden q.pending [.scalar (.int kind)] [.copy x] reads →
      (∀ bits, q.selects x bits → Segment F imports n edge homes (q.chosen x bits) xs
        (Denotation.append (blockAt bits arms) tail)) →
      Segment F imports n edge homes q (reads ++ xs) (.switch (.copy x) arms ⨾ tail)
  /-- An abort skips the writes of a normal continuation. No reads
      or pending accesses can be discharged this way. -/
  | abort {edge homes q kind tail xs}
    : imports.effects (.abort kind) → q.pending = [] →
      xs.all (fun e : Borrow.Places.Event => e.2.action == .write) = true →
      Segment F imports n edge homes q xs (.abort kind ⨾ tail)
  | jump {edge homes q pc k}
    : local_type F pc = some (.scalar (.int .u32)) → Preserves homes pc →
      q.live pc = false → q.pending = [] → k < 2 ^ 32 → edge.accepts none pc k q →
      Segment F imports n edge homes q [] (toBlock pc k ⨾ .skip)

abbrev Program (F : Frame D) (imports : RegisterTypes) (n : Nat)
    (hs : Homes) (q : State) (xs : List Borrow.Places.Event) (b : Body) (cycles : Bool := false) :=
  Segment F imports n (closedEdge cycles) hs (q.begin cycles) xs b

end Rust.Storage.Linear
