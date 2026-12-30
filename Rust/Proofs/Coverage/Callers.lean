-- Local: Type Rattle callers using the imports recorded by typed-body erasure.
module

public import Rust.Translation.Projection.Obligations
public import Rust.Translation.Projection.AddressBindings
public import Rust.Proofs.Coverage.ResultBounds
public import Rust.Proofs.Coverage.FlowGraph
public import Rust.Proofs.Coverage.LoanContexts
public import Rust.Proofs.Coverage.Instantiation
public import Rust.Proofs.Coverage.ParameterFields
public import Rust.Proofs.Coverage.SymbolicFields
public import Rust.Proofs.Coverage.ResultViews

@[expose] public section
namespace Scan
open Rust Rust.Coverage Rust.Translation Rust.Translation.Import
open Rattle.Language Rattle.Sep.Statements

/-- By-value field declarations for the caller report. A declaration
    gives the logical name only. The selected holder contract must
    still supply the actual storage before a load. -/
def ownerFields (s : Borrow.Flow.Source) (n : Nat) :=
  (List.range n).flatMap fun i =>
    (s.ownedFields i).map fun (p,inner) => (i,p,inner)

/-- Keep the storage profile separate from the ordinary projection.
    Its obligations are recorded and checked again during replay. -/
def withAddresses (c : Caller) : Caller :=
  let info := c.root.info
  let profile := (c.root.projected[0]?.map Projection.AddressBindings.profile).getD {}
  let addresses := profile.bindings
  let projected := if addresses.isEmpty then c.root.projected else
    c.root.projected.mapIdx fun i m => if i == 0 then Projection.AddressBindings.borrowInputs m addresses else m
  let info := {info with addressBindings := addresses, addressRanges := profile.ranges, resultAddresses := []}
  {c with root := {c.root with projected,info}}

/-- Input cells for which the address contract supplies exclusive
    storage for the frame. Record the change of the loan projection
    independently of the storage identity and component lifetimes. -/
def borrowedInputs (root : LinkedRoot) : List Nat := Id.run do
  let some values := root.crate[0]? | return []
  let some loans := root.projected[0]? | return []
  return root.info.addressBindings.filterMap fun ((i,p),cap,_) => do
    guard (cap && p.isEmpty && i < values.body.argumentCount)
    let j := MIR.sourceLocal values.body.argumentCount i
    let .raw .Mut t ← values.types[← values.body.locals[j]?]? | none
    guard (loans.types[← loans.body.locals[j]?]? == some (.ref .Mut t))
    return i

/-- An address contract ordinarily ends at return. Request lifetime
    through the permitted uses of the result separately, for the
    identified external components only. Parameter-derived addresses
    always use the input's own bound. -/
def withResultAddresses (c : Caller) : Caller :=
  let info := c.root.info
  let keys := info.addressBindings.filterMap fun (slot,_,bound) =>
    if bound.isNone && !info.addressRanges.contains slot.1 && c.target.parameters.length < slot.1 then some slot else none
  {c with root := {c.root with info := {info with resultAddresses := keys}}}

def jumpsTo (pc target : Nat) : Body → Bool
  | .seq (.assign reg (.operand (.constant (.int .u32) n))) .skip => reg == pc && n == target
  | _ => false

/-- Recognize a field transfer followed by an erased drop. The owner
    cannot have escaped. Only a single field read and its register
    transfer can precede the jump. Typing checks the actual load
    against the selected path and the borrow proof consumes that field. -/
def finalField (src : Rust.MIR.Function) (info : BorrowInfo) (j pc target : Nat)
    (owner : Miri.MIR.LocalId) (code : Body) : Bool := Id.run do
  let some b := src.body.basicBlocks[j]? | return false
  let .Drop _ _ .Continue false none := b.terminator.kind | return false
  let #[st] := b.statements | return false
  let .Assign ⟨out,#[]⟩ (.Use (.Copy p) .No) := st.kind | return false
  unless p.localId == owner && out != owner do return false
  let some t := Projection.callOperandType src (.Copy p) | return false
  unless src.types[t]? matches some (.ref .Mut _) do return false
  let some (i,path) := slotOf src p info.indices | return false
  unless i == register src owner && !path.isEmpty && !path.contains .behind do return false
  -- Ignore just this terminator in the escape check.
  let dummy := {b with terminator := {b.terminator with kind := .Return}}
  let body := {src.body with basicBlocks := src.body.basicBlocks.set! j dummy}
  if Rust.Translation.Storage.mayExpose body owner then return false
  let some ([(x,⟨q,.copy⟩),(y,⟨[],.write⟩),(z,⟨[],.move⟩)],[next]) :=
    sourceEvents src info j | return false
  unless x == i && q == path && y == register src out && z == i && next == target do return false
  let .seq (.assign tmp r) tail := code | return false
  let some (.Field field _) := p.projection.back? | return false
  match r with
  | .load (.field_of _ _ k) => unless k == field do return false
  | .extract (.copy reg) _ k => unless k == field && reg == i do return false
  | _ => return false
  if tmp == y then return jumpsTo pc target tail
  let .seq (.assign dst (.operand (.copy fromReg))) jump := tail | return false
  return fromReg == tmp && dst == y && jumpsTo pc target jump

/-- Name the independent allocations enclosing the dispatcher. -/
def stackHomes : Body → List Local
  | .seq (.with_storage a _ b) .skip => a :: stackHomes b
  | .seq (.store ..) b => stackHomes b
  | _ => []

/-- After forming the replacement address, the block may build values
    and store them in other stack slots. It may neither read memory nor
    use or change the pointer or its base before the direct jump. -/
def replacementTail (homes : List Local) (pc target ptr base : Local) : Body → Bool
  | .seq (.assign j rv) rest =>
    if j == pc then jumpsTo pc target (.seq (.assign j rv) rest)
    else j != ptr && !homes.contains j && (References.pureOperands rv).any (fun xs =>
      !Storage.Linear.usesRegister xs ptr && !Storage.Linear.usesRegister xs base) &&
      replacementTail homes pc target ptr base rest
  | .seq (.store (.deref (.copy j) _) x) rest =>
    homes.contains j && j != base && j != ptr && x != .copy ptr && x != .copy base &&
      replacementTail homes pc target ptr base rest
  | _ => false

/-- Identify a fresh reference to an allocated local followed by
    an independent suffix. Earlier assignments remain in the source row. -/
def replacementSetup (homes : List Local) (pc target ptr : Local) : Body → Bool
  | .seq (.assign j rv) rest =>
    if j == pc || homes.contains j then false
    else if j == ptr then
      match rv with
      | .address_of (.deref (.copy base) _) =>
        homes.contains base && !homes.contains ptr && replacementTail homes pc target ptr base rest
      | _ => false
    else (References.pureOperands rv).isSome && replacementSetup homes pc target ptr rest
  | .seq (.store (.deref (.copy j) _) _) rest =>
    homes.contains j && replacementSetup homes pc target ptr rest
  | _ => false

def independentUpdate (owner pc dst : Nat) (rv : Rvalue) : Bool :=
  dst != owner && dst != pc && (References.pureOperands rv).any (fun xs =>
    !Storage.Linear.usesRegister xs owner && !Storage.Linear.usesRegister xs pc)

/-- Only local slots left untouched by the prologue are candidates.
    A parameter spill might be the physical home of the owner. -/
def freshHomes (homes : List Local) : Body → List Local
  | .seq (.with_storage a _ b) .skip =>
    if homes.contains a then [] else freshHomes (a :: homes) b
  | .seq (.store (.deref (.copy a) _) _) b =>
    if homes.contains a then freshHomes (homes.erase a) b else []
  | .seq (.store ..) _ => []
  | _ => homes

/-- The place must start at an independent stack allocation. Selecting
    an element may use a register but cannot read the discarded owner. -/
def independentPlace (owner pc : Local) (homes : List Local) : Place → Bool
  | .deref (.copy a) _ => a != owner && a != pc && homes.contains a
  | .field_of p .. => independentPlace owner pc homes p
  | .element_of p idx => idx != .copy owner && idx != .copy pc && independentPlace owner pc homes p
  | _ => false

/-- Keep every event before an erased drop. Permit pure register
    computations and writes to separate stack slots. A computed
    address must be consumed by the very next store. Typing proves
    the actual place and index, and the borrow proof checks the write. -/
def independentCode (owner pc target : Local) (homes : List Local) : Body → Bool
  | .seq (.assign j (.address_of p)) (.seq (.store (.deref (.copy a) _) x) tail) =>
    j == a && j != owner && j != pc && !homes.contains j &&
    x != .copy j && x != .copy owner && x != .copy pc &&
    independentPlace owner pc homes p && independentCode owner pc target homes tail
  | .seq (.store p x) tail =>
    x != .copy owner && x != .copy pc && independentPlace owner pc homes p &&
      independentCode owner pc target homes tail
  | .seq (.assign j rv) tail =>
    if j == pc then jumpsTo pc target (.seq (.assign j rv) tail)
    else !homes.contains j && independentUpdate owner pc j rv &&
      independentCode owner pc target homes tail
  | _ => false

def independentJump (owner pc target : Nat) (code : Body) (body : Body := .skip) : Bool :=
  independentCode owner pc target (freshHomes [] body) code

/-- No Rattle instruction may observe the owner at a silent drop.
    A preceding extraction is separately recorded as a move. -/
def discardPlan (c : Caller) : List (Nat × Bool) := Id.run do
  let some m := c.root.projected[0]? | return []
  let .seq (.assign initial (.operand (.constant (.int .u32) 0)))
      (.seq (.loop (.seq (.switch (.copy pc) arms) .skip)) .skip) :=
    Storage.dispatchBody c.target.body | return []
  unless initial == pc do return []
  let m := m.calls
  return (List.range m.body.basicBlocks.size).filterMap fun j => do
    let b ← m.body.basicBlocks[j]?
    let .Drop p target unwind replace none := b.terminator.kind | none
    guard (c.root.info.dropEffects j).isNone
    let code := Transfers.blockAt j arms
    if !p.projection.isEmpty then
      guard (replace && Projection.replacesPlace m p target unwind &&
        (jumpsTo pc target code ||
          replacementSetup (stackHomes c.target.body) pc target (register m p.localId) code))
      return (j,false)
    let base ← slotOf m p c.root.info.indices
    guard ((belowSlot m base c.root.info.indices).any (·.any (!·.isEmpty)))
    if independentJump (register m p.localId) pc target code c.target.body then return (j,false)
    guard (finalField m c.root.info j pc target p.localId code)
    return (j,true)

def silentDrops (c : Caller) : List Nat := (discardPlan c).map Prod.fst

/-- Match the source binding to its stack allocation or parameter spill. -/
def homeOwner (home : Local) : Body → Local
  | .seq (.with_storage _ _ b) .skip => homeOwner home b
  | .seq (.store (.deref (.copy a) _) (.copy i)) b =>
      if a == home then i else homeOwner home b
  | _ => home

/-- An ordinary call jumps directly. A reporting call selects the
    normal result and jumps to the declared targets on both exits. -/
def releaseExit (site : HeaderCall) (pc ret : Nat) (rest : Body) : Bool := Id.run do
  let some failure := site.cleanup | return ret == site.result && jumpsTo pc site.target rest
  let .seq (.assign tag (.variant_of (.copy a)))
      (.seq (.switch (.copy test) (.arm [1]
        (.seq (.assign out (.extract (.copy b) 1 0)) yes) (.otherwise no))) .skip) := rest | return false
  return a == ret && b == ret && test == tag && ret != tag && out == site.result &&
    jumpsTo pc site.target yes && jumpsTo pc failure no

/-- Earlier assignments retain all their ordinary access and route
    obligations. No instruction can intervene between the final loan
    and the consuming provider. -/
def headerEntry (site : HeaderCall) (pc : Nat) : Body → Option (Local × Nat)
  | .seq (.assign x (.address_of p))
      (.seq (.call ret (.function id []) [.copy y]) rest) => do
    guard (x == site.receiver && y == x && releaseExit site pc ret rest)
    let (base,.behind :: path) ← Storage.Linear.pointerPath p | none
    match site.pointer with
    | none =>
      guard (path == site.ownerPath)
      if path.isEmpty then guard (p matches .deref _ .non_null)
    | some slot => guard (slot == (base,path))
    return (base,id)
  | .seq (.assign _ _) rest | .seq (.store ..) rest => headerEntry site pc rest
  | _ => none

/-- A consuming call may borrow just the allocation header. Require a
    separate provider contract for the exact site. Check the import,
    the complete release sequence and the successors of the Rattle arm. -/
def headerReleases (c : Caller) : List (Nat × Nat) := Id.run do
  let some m := c.root.projected[0]? | return []
  let .seq (.assign initial (.operand (.constant (.int .u32) 0)))
      (.seq (.loop (.seq (.switch (.copy pc) arms) .skip)) .skip) :=
    Storage.dispatchBody c.target.body | return []
  unless initial == pc do return []
  let homes := stackHomes c.target.body
  if homes.isEmpty then return []
  let info := c.root.info
  return (List.range m.body.basicBlocks.size).filterMap fun j => do
    let site ← headerCall m info j
    let (home,id) ← headerEntry site pc (Transfers.blockAt j arms)
    match site.pointer with
    | none => guard (homes.contains home && homeOwner home c.target.body == site.owner)
    | some _ => guard (homes.any fun a => homeOwner a c.target.body == site.owner)
    guard (c.imports.any fun d => d.entry == id && d.slot == site.slot &&
      d.definition == site.provider && d.reporting == site.cleanup.isSome &&
      d.assembly.isNone && d.allocator.isNone && d.parameters == [.non_null] && (d.reporting || d.result == .unit))
    let (xs,next) ← sourceEvents m info j
    let _ ← site.events none xs
    if let some unwind := site.cleanup then
      let n := m.calls.body.basicBlocks.size + 2 * j
      let (yes,[a]) ← sourceEvents m info n | none
      let (no,[b]) ← sourceEvents m info (n+1) | none
      guard (next == [n,n+1] && a == site.target && b == unwind)
      let _ ← site.events (some true) yes
      let _ ← site.events (some false) no
    else
      guard (next == [site.target])
    return (j,id)

/-- A release either jumps directly, or accumulates a report and
    takes the declared cleanup edge (or aborts). No code after the
    release can use the old payload. -/
def releaseBranches (pc target result : Nat) (failed handler : Option Nat) (rest : Body) : Bool :=
  match failed with
  | none => handler.isNone && jumpsTo pc target rest
  | some flag => Id.run do
    let .seq (.cond (.copy x) (.seq (.cond (.copy y) (.seq (.abort .user_abort) .skip)
        (.seq (.assign z (.operand (.constant .bool 1))) .skip)) .skip) .skip)
        (.seq (.cond (.copy w) panic normal) .skip) := rest | return false
    let exit := match handler with
      | some cleanup => jumpsTo pc cleanup panic
      | none => panic matches .seq (.abort .user_abort) .skip
    return x == result && result != flag && y == flag && z == flag && w == flag &&
      exit && jumpsTo pc target normal

/-- Recover the exact header path and provider from a register
    transfer or a load at the owner's physical stack home. -/
def releaseEntry (home pc target : Nat) (handler flag : Option Nat) (b : Body) :
    Option (Borrow.Places.Path × Nat × Bool) := do
  let .seq (.assign tmp rv) (.seq (.call out (.function id []) [.copy arg]) tail) := b | none
  guard (tmp == arg && ![home,pc].contains tmp && ![home,pc].contains out &&
    flag != some tmp && releaseBranches pc target out flag handler tail)
  match rv with
  | .operand (.copy i) =>
    guard (home == i)
    return ([],id,flag.isSome)
  | .load place =>
    let (i,.behind :: path) ← Storage.Linear.pointerPath place | none
    guard (home == i && !path.isEmpty && !path.contains .behind)
    return (path,id,flag.isSome)
  | _ => none

/-- A reporting flag may be initialized after other computations.
    Only the transferred pointer can supply additional loads. The
    release register, the owner and the program counter stay intact. -/
def fieldRelease (home pc target : Nat) (handler : Option Nat) (transfer : Option PayloadTransfer) :
    Option Nat → Body → Option (Borrow.Places.Path × Nat × Bool)
  | flag,.seq (.assign j rv) tail => do
    if let some r := releaseEntry home pc target handler flag (.seq (.assign j rv) tail) then return r
    if let some t := transfer then
      guard (![home,pc,t.dest,t.owner].contains j && t.pointer != some j)
      if let .load p := rv then
        let (i,.behind :: _) ← Storage.Linear.pointerPath p | none
        guard (i == t.dest)
      else
        guard (independentUpdate home pc j rv && independentUpdate t.owner pc j rv &&
          t.pointer.all fun r => independentUpdate r pc j rv)
    else guard (independentUpdate home pc j rv)
    let flag := if rv matches .operand (.constant .bool 0) then some j else none
    fieldRelease home pc target handler transfer flag tail
  | _,_ => none

/-- For an inner allocation, the source trace reads the outer base
    and uses an extended path. Follow the original header definitions
    across compiler checks and match the complete logical path of the
    actual Rattle load. Typing still needs both physical holders. -/
def payloadAddress (m : Rust.MIR.Function) (info : BorrowInfo) (j : Nat)
    (t : PayloadTransfer) (p : Miri.MIR.Place) (reg : Nat) (suffix : Borrow.Places.Path) :
    Option Unit := do
  guard (reg == register m p.localId)
  if t.pointer.isNone || t.pointer == some reg then
    guard (suffix == t.fieldPath)
    return ()
  let .raw _ elem ← m.types[← m.body.locals[p.localId]?]? | none
  let fuel := (m.body.basicBlocks.map fun b => b.statements.size + 1).toList.sum
  let (block,n,_,source,_) ← Projection.BoxBorrow.pointerOrigin m p.localId elem fuel j 0
  let base ← Projection.BoxBorrow.originalOwner m fuel (m.body.locals.size + 1) block n source
  guard (t.pointer == some (register m base.localId))
  let f ← checkedAccessBody m info.indices info.callReborrows
  let (owner,path) ← slotOf f.calls base info.indices
  guard (owner == t.owner && path ++ Borrow.Places.field 1 ++ suffix ==
    t.ownerPath ++ Borrow.Places.field 1 ++ t.fieldPath)

/-- A payload can move out of an owned allocation before its
    release, including an allocation held in a product. Match the
    source slot and the actual field loaded by the release. The
    explicit provider must ignore the payload on both outcomes. -/
def releasedPayloads (c : Caller) : List (Nat × Nat × Nat) := Id.run do
  if c.releases.isEmpty then return []
  let some m := c.root.projected[0]? | return []
  let .seq (.assign initial (.operand (.constant (.int .u32) 0)))
      (.seq (.loop (.seq (.switch (.copy pc) arms) .skip)) .skip) :=
    Storage.dispatchBody c.target.body | return []
  unless initial == pc do return []
  let m := m.calls
  let homes := stackHomes c.target.body
  let info := c.root.info
  return (List.range m.body.basicBlocks.size).filterMap fun j => do
    let b ← m.body.basicBlocks[j]?
    let .Drop ⟨owner,#[]⟩ target unwind false none := b.terminator.kind | none
    guard (info.dropEffects j).isNone
    let st ← b.statements[0]?
    let .Assign ⟨dst,#[]⟩ (.Use (.Copy p) .No) := st.kind | none
    let .ref .Mut _ ← m.types[← Projection.callOperandType m (.Copy p)]? | none
    let t ← payloadTransfer m (← sourceEvents m info j).1
    guard (t.owner == register m owner && t.dest == register m dst)
    let .seq (.assign tmp (.load place)) (.seq (.assign out (.operand (.copy read))) tail) :=
      Transfers.blockAt j arms | none
    let (reg,.behind :: suffix) ← Storage.Linear.pointerPath place | none
    guard (tmp == read && out == t.dest)
    payloadAddress m info j t p reg suffix
    let home ← if t.ownerPath.isEmpty then some t.owner
      else homes.find? (homeOwner · c.target.body == t.owner)
    let cleanup := match unwind with | .Cleanup k => some k | _ => none
    let (path,id,reporting) ← fieldRelease home pc target cleanup (some t) none tail
    guard (path == t.ownerPath && c.releases.any fun (d,_) => d.entry == id && d.owner == t.ty &&
      d.element == t.elem && d.reporting == reporting)
    return (j,id,t.position)

/-- A field release can dispose of an owner with stale sibling
    references. Reject any overlap with the loaded field, including
    reference components reachable through its payload. Keep the
    specific release contract for both normal and cleanup blocks. -/
def siblingReleases (c : Caller) : List (Nat × Nat) := Id.run do
  if c.releases.isEmpty then return []
  let some m := c.root.projected[0]? | return []
  let .seq (.assign initial (.operand (.constant (.int .u32) 0)))
      (.seq (.loop (.seq (.switch (.copy pc) arms) .skip)) .skip) :=
    Storage.dispatchBody c.target.body | return []
  unless initial == pc do return []
  let m := m.calls
  let homes := stackHomes c.target.body
  let info := c.root.info
  return (List.range m.body.basicBlocks.size).filterMap fun j => do
    let b ← m.body.basicBlocks[j]?
    let .Drop ⟨owner,#[]⟩ target unwind false none := b.terminator.kind | none
    guard (info.dropEffects j).isNone
    let .aggregate kind ts ← m.types[← m.body.locals[owner]?]? | none
    guard (kind.arity == ts.length && match kind with
      | .tuple _ | .closure .. | .adt _ [_] | .tagged _ [_] .. => true
      | _ => false)
    let reg := register m owner
    let home ← homes.find? (homeOwner · c.target.body == reg)
    let cleanup := match unwind with | .Cleanup k => some k | _ => none
    let (path,id,reporting) ← fieldRelease home pc target cleanup none none (Transfers.blockAt j arms)
    let (t,_) ← ts.zipIdx.find? fun (_,k) => path == Borrow.Places.field k
    let .boxed elem ← m.types[t]? | none
    let refs ← belowSlot m (reg,[]) info.indices
    guard (!refs.isEmpty && refs.all fun p => !p.isPrefixOf path && !path.isPrefixOf p)
    guard (c.releases.any fun (d,_) => d.entry == id && d.owner == t &&
      d.element == elem && d.reporting == reporting)
    return (j,id)

def releasedFields (c : Caller) :=
  ((releasedPayloads c).map fun (j,id,_) => (j,id)) ++ siblingReleases c

def withSilentDrops (c : Caller) : Caller :=
  let plan := discardPlan c
  let retire := fun j => plan.lookup j == some true
  let info := {c.root.info with
    silentDrop := fun j => (plan.lookup j).isSome
    retireOwner := retire
    moved := fun j n => (n == 0 && retire j) || c.root.info.moved j n}
  {c with root := {c.root with info}}

def discardBlocks (c : Caller) :=
  silentDrops c ++ (releasedFields c).map Prod.fst ++ (headerReleases c).map Prod.fst

def withDiscards (c : Caller) : Caller :=
  let released := (releasedPayloads c).map fun (j,_,n) => (j,n)
  let siblings := (siblingReleases c).map Prod.fst
  let headers := (headerReleases c).map Prod.fst
  let base := withSilentDrops c
  let info := {base.root.info with
    silentDrop := fun j => siblings.contains j || base.root.info.silentDrop j
    releaseAfter := fun j => (released.lookup j).isSome || headers.contains j
    moved := fun j n => released.lookup j == some n || base.root.info.moved j n}
  {base with root := {base.root with info}}

def callerTypes (c : Caller) : Symbolic.Signatures := fun id => do
  if let some d := c.constants.find? (·.entry == id) then return ([],d.result)
  if let some (_,t) := c.threads.find? (·.1.entry == id) then return ([],t)
  if let some (d,t) := c.releases.find? (·.1.entry == id) then
    return ([t],if d.reporting then .bool else .unit)
  let d ← c.imports.find? (·.entry == id)
  return (d.parameters,d.result)

def callerMethods (c : Caller) : Symbolic.Methods := fun m => do
  guard (c.drops.any fun d => d.witness == m.witness && d.trait == m.trait)
  match m.index with
  | 0 => return ([.non_null],.unit)
  | 1 => return ([.non_null],.bool)
  | _ => none

/-- Use the symbolic checker's sample arguments and supply external
    drop implementations separately for their witness slots. -/
def callerActuals (c : Caller) : List Concrete :=
  let scalar := Concrete.scalar (.int .u8)
  (List.range c.target.generics.parameter_count).map fun i =>
    match c.drops.find? (·.witness == i) with
    | some d => .witness_of d.table (to_args [scalar])
    | none => Symbolic.sampleArgument c.target.generics i

def importedSignature {D : Declarations} (c : Caller) (F : Frame D) :=
  Symbolic.specialize (callerTypes c) F

-- An erased pointer signature can occur at several call sites. Recover
-- a shared result only when all uses of the same entry agree on its cell.
def resultCells (c : Caller) : List (Nat × Nat × Ty) :=
  (c.imports.filterMap fun d => do
    let cell ← d.pointee
    guard (!d.reporting && c.imports.all fun x => x.entry != d.entry || x.pointee == some cell)
    return (d.entry,cell)).eraseDups

/-- Projection paths and access modes must agree at every use of
    the instantiated entry, including the reporting wrapper. -/
def agreedViews (imports : List Translation.Import.Declaration) :
    List (Nat × List (Storage.Linear.Trail × Nat × Ty × Bool)) :=
  (imports.filterMap fun d => do
    guard (!d.views.isEmpty && imports.all fun x => x.entry != d.entry ||
      (x.reporting == d.reporting && x.views == d.views))
    return (d.entry,d.views)).eraseDups

def resultViews (c : Caller) := agreedViews c.imports

def viewCells (c : Caller) (exclusive : Bool := false) :
    List (Nat × List (Storage.Linear.Trail × Nat)) :=
  (resultViews c).filterMap fun (id,fields) => do
    let selected := fields.filterMap fun (path,t,_,cap) =>
      if cap == exclusive then some (path,t) else none
    guard (!selected.isEmpty)
    return (id,selected)

/-- An erased signature can serve several source types. The provider
    must publish the same exclusive cell at every use of the entry. -/
def exclusiveResults (imports : List Translation.Import.Declaration) : List (Nat × Nat × Ty) :=
  (imports.filterMap fun d => do
    let cell ← d.exclusiveResult
    guard (!d.reporting && imports.all fun x => x.entry != d.entry ||
      (!x.reporting && x.exclusiveResult == some cell))
    return (d.entry,cell)).eraseDups

def exclusiveResultCells (c : Caller) : List (Nat × Nat) :=
  (exclusiveResults c.imports).map fun (i,t,_) => (i,t)

/-- Select one permission for each whole result. A full share can
    replace the read share only after every use agrees on the cell. -/
def resultPermissions (imports : List Translation.Import.Declaration)
    (views exclusive : Bool) (owners := false) : List Translation.Import.Declaration :=
  let imports := if !exclusive || owners then imports else
    imports.map fun d => if d.pointee.isSome then {d with exclusiveResult := none} else d
  let full := if exclusive then exclusiveResults imports else []
  imports.map fun d =>
    {d with views := if views then d.views.filter (fun v => exclusive || !v.2.2.2) else []
            pointee := if (full.lookup d.entry).isSome then none else d.pointee
            exclusiveResult := if exclusive then d.exclusiveResult else none}

/-- Propose a normal-return condition at a direct, non-reporting site.
    The observed construction is a search hint. It need not dominate
    the call. The Rattle proof must still exclude a normal result at
    the actual operands on every incoming edge. -/
def normalTag (m : Rust.MIR.Function) (d : Translation.Import.Declaration) (block : Nat) :
    Option Nat := do
  guard (!d.reporting && d.assembly.isNone && d.allocator.isNone)
  let .Call (.Constant ⟨_,_,.Val .ZeroSized t⟩) ops _ (some _) .Continue .. :=
    (← m.body.basicBlocks[block]?).terminator.kind | none
  guard (d.slot == t)
  let op := (← ops[0]?).operand
  let receiver ← match op with
    | .Copy ⟨i,#[]⟩ | .Move ⟨i,#[]⟩ => some i
    | _ => none
  let tag ← match d.name,← m.types[← m.body.locals[receiver]?]? with
    | "std::option::Option::<T>::unwrap",.aggregate .option [_]
    | "std::option::Option::<T>::expect",.aggregate .option [_] => some 1
    | "std::result::Result::<T, E>::unwrap",.aggregate .result [_,_]
    | "std::result::Result::<T, E>::expect",.aggregate .result [_,_] => some 0
    | _,_ => none
  guard (m.body.basicBlocks.any fun b => b.statements.any fun st => match st.kind with
    | .Assign ⟨i,#[]⟩ (.Aggregate (.Adt _ k _ _ none) _) => i == receiver && k != tag
    | _ => false)
  return tag

/-- Use the existing projection for terminal calls. The original
    Rattle function and all argument reads and effects stay in place.
    The requested guard is recorded with each affected block. -/
def withNormalGuards (c : Caller) : Caller := Id.run do
  let #[m] := c.root.projected | return c
  let #[emitted] := c.root.crate | return c
  let mut blocks := m.body.basicBlocks
  let mut guards := []
  for b in m.body.basicBlocks, bb in [:m.body.basicBlocks.size] do
    let t := b.terminator
    let .Call fn ops dest (some _) .Continue source span := t.kind | continue
    let some (id,tag) := c.imports.findSome? fun d => do
      let tag ← normalTag m d bb
      let .fnDef (.direct id []) ← emitted.types[d.slot]? | none
      guard (d.entry == id && (c.nullary.lookup id).isNone)
      -- This rule carries no publication. Keep any storage contract
      -- at another use of the same entry intact.
      guard (c.imports.all fun x => x.entry != id ||
        (!x.reporting && x.views.isEmpty && x.pointee.isNone &&
         x.writable.isNone && x.exclusiveResult.isNone))
      return (id,tag)
      | continue
    let t := {t with kind := .Call fn ops dest none .Continue source span}
    blocks := blocks.set! bb {b with terminator := t}
    guards := (id,bb,0,tag) :: guards
  if guards.isEmpty then return c
  guards := guards.reverse
  let selected := guards.map (fun (_,j,_,_) => j)
  let info := c.root.info
  let sites := fun j id =>
    if selected.contains j then (info.call j id).map fun summary =>
      CallSummary.fromEffects (terminalCallSummary summary).toCallEffects
    else info.call j id
  let m := {m with body := {m.body with basicBlocks := blocks}}
  return {c with guards, root := {c.root with projected := #[m],info := {info with call := sites}}}

/-- A captured direct body can suggest a constant constructor contract.
    The provider is still required to justify that value on every normal
    return. A reporting call or a missing body supplies no such request. -/
def withConstructors (doc : OpenDocument) (item : OpenItem) (c : Caller) : Caller := Id.run do
  let requests := c.imports.filterMap fun d => do
    guard (!d.reporting && d.assembly.isNone && d.allocator.isNone && d.pointee.isNone &&
      d.writable.isNone && d.exclusiveResult.isNone)
    let callee ← doc.localBody item d.slot
    guard (callee.definition == d.definition)
    let #[block] := callee.body.basicBlocks | none
    guard (!block.cleanup && (block.terminator.kind matches .Return))
    let #[⟨_,.Assign ⟨0,#[]⟩ (.Aggregate (.Adt _ k _ _ none) #[])⟩] := block.statements | none
    return (d.entry,k)
  let nullary := requests.eraseDups.filter fun (entry,k) =>
    requests.all fun (i,v) => i != entry || k == v
  return {c with nullary, imports := c.imports.map fun d =>
    if (nullary.lookup d.entry).isSome then {d with views := []} else d}

/-- A one-block forwarding body suggests a result equal to one of
    the arguments. This is a provider postcondition. The call, effects
    and actual argument evaluations all remain in the proof. -/
def withResultAliases (doc : OpenDocument) (item : OpenItem) (c : Caller) : Caller := Id.run do
  let proposals := c.imports.filterMap fun d => do
    guard (d.result matches .usize | .isize | .int _ | .bool)
    guard (c.imports.all fun x => x.entry != d.entry ||
      (x.definition == d.definition && x.result == d.result && x.parameters == d.parameters &&
        !x.reporting && x.assembly.isNone && x.allocator.isNone && x.pointee.isNone &&
        x.views.isEmpty && x.writable.isNone && x.exclusiveResult.isNone))
    let body ← doc.localBody item d.slot
    guard (body.definition == d.definition && body.body.argumentCount == d.parameters.length)
    let #[block] := body.body.basicBlocks | none
    guard (!block.cleanup && (block.terminator.kind matches .Return))
    let #[⟨_,.Assign ⟨0,#[]⟩ (.Use op _)⟩] := block.statements | none
    let i ← match op with
      | .Copy ⟨arg,#[]⟩ | .Move ⟨arg,#[]⟩ => some arg
      | _ => none
    guard (0 < i && d.parameters[i-1]? == some d.result)
    return (d.entry,i-1)
  let resultAliases := proposals.eraseDups.filter fun (id,i) =>
    proposals.all fun (j,k) => j != id || i == k
  return {c with resultAliases}

def resultProfile (c : Caller) (views exclusive : Bool) (owners := false) : Caller :=
  {c with imports := resultPermissions c.imports views exclusive owners}

def writableResults (c : Caller) : List (Nat × Nat × Ty × List Nat) :=
  (c.imports.filterMap fun d => do
    let cell ← d.writable
    guard (c.imports.all fun x => x.entry != d.entry ||
      (x.reporting == d.reporting && x.writable == some cell))
    return (d.entry,cell)).eraseDups

def writableCells (c : Caller) : List (Nat × Nat × List Nat) :=
  (writableResults c).map fun (i,t,_,path) => (i,t,path)

/-- A raw result needs an explicit nonzero address, including the
    success component of a reporting entry. -/
def nonzeroStorage (c : Caller) : List Nat :=
  (writableResults c).filterMap fun (entry,_) =>
    if c.imports.all fun d => d.entry != entry || d.rawAllocation ||
        (!d.reporting && d.result == .raw_pointer)
    then some entry else none

/-- Expose a separate extent contract for raw allocations in callers
    that compute byte offsets. Each use still needs to identify that
    exact publication and prove that its displacement fits. -/
def boundedStorage (c : Caller) : List Nat := Id.run do
  let ids := nonzeroStorage c
  if ids.isEmpty then return []
  let offsets := Footprints.gather (fun st => match st with
    | .assign _ (.intrinsic .offset _) => [()]
    | _ => []) c.target.body
  return if offsets.isEmpty then [] else ids

def exclusiveCells (c : Caller) : List (Nat × Nat) :=
  c.constants.filterMap fun d => d.exclusive.map fun (slot,_) => (d.entry,slot)

def sharedCells (c : Caller) (returned : Bool := false) : List (Nat × Nat) :=
  let storage := c.constants.filterMap fun d => d.pointee.map fun (slot,_) => (d.entry,slot)
  if returned then storage ++ (resultCells c).map (fun (i,t,_) => (i,t)) else storage

/-- Shared results and storage constants have a symbolic pointee.
    Preserve its type binder until the caller's frame is known. -/
def publishedRules (c : Caller) (returned : Bool) : Symbolic.ResultRules := fun id => do
  if returned then
    if let some (_,i,k) := c.guards.lookup id then return .requiresTag i k
    if let some i := c.resultAliases.lookup id then return .argument i
    if let some (path,v) := c.scalarResults.lookup id then return .observed (.exactValue v) path
    if let some k := c.nullary.lookup id then
      let d ← c.imports.find? (·.entry == id)
      return .nullary d.result k
    if let some (_,ty) := (exclusiveResults c.imports).lookup id then return .whole ty true
    if let some fields := (resultViews c).lookup id then
      return .views (fields.map fun (path,_,ty,cap) => (path,ty,cap))
    if let some (_,ty,fields) := (writableResults c).lookup id then
      let reporting := c.imports.any fun d => d.entry == id && d.reporting
      return .storage ty (fields.flatMap Borrow.Places.field) (if reporting then [(1,0)] else [])
  let constant := c.constants.find? (·.entry == id)
  if let some (_,ty) := constant.bind (·.exclusive) then return .whole ty true
  let storage := constant.bind (·.pointee)
  let (_,ty) ← storage <|> (if returned then (resultCells c).lookup id else none)
  return .whole ty false

namespace ResultCases
open Rust.References Rust.Storage.Linear

abbrev Sites := List (Trail × Nat)

/-- A result carries its own case choice. Expand every active path
    and keep inactive cases without requiring a missing field. A size
    limit declines the proposal instead of pruning any alternative. -/
def split (sites : Sites) (limit := 32) : Option (List (List (Trail × Nat))) := do
  let mut cases := [[]]
  for (path,n) in sites do
    guard (0 < n ∧ n ≤ limit)
    cases := cases.flatMap fun tags =>
      if ParameterFields.activePath tags path then
        (List.range n).map fun k => (path,k) :: tags
      else [tags]
    guard (cases.length ≤ limit)
  guard (1 < cases.length)
  -- A single-constructor product has no runtime choice to preserve.
  return cases.map fun tags => tags.filter fun (path,_) => sites.lookup path != some 1

def target : ResultRule → Option (Trail × Concrete × Bool)
  | .readable cell cap => some ([],cell,cap)
  | .views [v] => some v
  | _ => none

def requests {D : Declarations} (F : Frame D) (c : Caller) : List (Nat × Sites) := Id.run do
  let reads := Footprints.gather (fun st => match st with
    | .assign _ (.variant_at p) => [p]
    | _ => []) c.target.body
  if reads.isEmpty then return []
  let defs := Footprints.gather Control.definitions c.target.body
  let stores := Control.wholeStores c.target.body
  let wanted := reads.filterMap fun p => do
    let part ← Footprints.select F p
    let (i,trail) ← Control.componentPath p
    let (id,path,inside) ← Control.providerPath defs stores true (defs.length + 1) i [] trail
    let (required,cell,_) ← target (Symbolic.publication (publishedRules c true) F ⟨id,[]⟩)
    guard (path == required)
    let sites ← ParameterFields.observedPath D id cell inside part.ty
    return (id,sites.map fun ((_,_,tr),_,n) => (tr,n))
  -- Preserve the declaration order used by the exported interface.
  return (c.imports.map (·.entry)).eraseDups.filterMap fun id => do
    let sites := ((wanted.filter (·.1 == id)).flatMap Prod.snd).eraseDups
    guard (split sites).isSome
    return (id,sites)

/-- Suggest an argument tag by following constructor inputs through
    single definitions and whole spills. This is only a search hint.
    A guarded call must prove the observation on its actual operand. -/
def argumentTag (defs : List (Local × Statement)) (stores : List (Local × Local)) :
    Nat → Local → Trail → Option Nat
  | 0,_,_ => none
  | fuel+1,i,path => do
    guard (defs.countP (·.1 == i) == 1)
    match ← defs.lookup i with
    | .assign _ (.construct _ tag ops) =>
      let (k,j) :: rest := path | return tag
      guard (k == tag)
      let .copy x ← ops[j]? | none
      argumentTag defs stores fuel x rest
    | .assign _ (.operand (.copy x)) => argumentTag defs stores fuel x path
    | .assign _ (.extract (.copy x) k j) => argumentTag defs stores fuel x ((k,j) :: path)
    | .assign _ (.load p) =>
      let (a,part) ← Control.componentPath p
      guard (stores.countP (·.1 == a) == 1)
      argumentTag defs stores fuel (← stores.lookup a) (part ++ path)
    | _ => none

/-- When the provider takes a value of the cell type, request
    preservation of the observed argument tags on normal return.
    Require agreement at all uses of this provider. A differing or
    unknown tag retains the ordinary alternatives contract. -/
def arguments {D : Declarations} (F : Frame D) (c : Caller) (wanted : List (Nat × Sites)) :
    List (Nat × Nat × Sites) := Id.run do
  if wanted.isEmpty then return []
  let defs := Footprints.gather Control.definitions c.target.body
  let stores := Control.wholeStores c.target.body
  return wanted.filterMap fun (id,sites) => do
    let .readable cell _ := Symbolic.publication (publishedRules c true) F ⟨id,[]⟩ | none
    let calls := defs.filterMap fun (_,st) => do
      let .call _ (.function key []) ops := st | none
      guard (id == key)
      return ops
    let first :: _ := calls | none
    let tested := sites.filter (1 < ·.2)
    guard (!tested.isEmpty)
    let (index,tags) ← (List.range first.length).findSome? fun index => do
      let (tags :: more) ← calls.mapM (fun ops => do
        let .copy x ← ops[index]? | none
        guard (decide (local_type F x = some cell))
        tested.mapM fun (trail,count) => do
          let k ← argumentTag defs stores (defs.length + 1) x trail
          guard (k < count)
          return (trail,k)) | none
      guard (more.all (· == tags))
      return (index,tags)
    return (id,index,tags)

def protect (sites : Sites) (rule : ResultRule) : Option ResultRule := do
  let (path,cell,cap) ← target rule
  let cases ← split sites
  return .alternatives (cases.map fun tags => ⟨0,cell,none,tags,[]⟩) cap path true

end ResultCases

/-- Request the actual discriminants of immutable promoted referents.
    Match both the storage slot and the reference type of this literal.
    Import validates the paths. The runtime obligation still belongs to
    the provider, just like the underlying read share. -/
def withConstantCases (item : OpenItem) (c : Caller) : Caller :=
  let facts := (item.staticVariants?.getD #[]).toList
  let selected := c.constants.filterMap fun d => do
    guard d.pointee.isSome
    let .Val _ t := d.literal
    let tags := facts.filterMap fun v =>
      if v.slot == d.slot && v.ty == t then some (v.path,v.tag) else none
    guard (!tags.isEmpty)
    return (d.entry,tags)
  {c with constantTags := selected}

/-- Instantiate declared read shares and storage transfers in the
    caller's frame. The provider must justify the selected result rule. -/
def resultRules {D : Declarations} (c : Caller) (returned : Bool) (F : Frame D) (entry : Callee) :
    Rust.References.ResultRule :=
  let rule := Symbolic.publication (publishedRules c returned) F entry
  if returned then
    match entry.generic_args,c.constantTags.lookup entry.id,rule with
    | [],_,.storage cty path trail _ _ => .storage cty path trail
        ((nonzeroStorage c).contains entry.id) ((boundedStorage c).contains entry.id)
    | [],some tags,.readable t false => .alternatives [⟨0,t,none,tags,[]⟩] false [] true
    | [],none,.readable t cap =>
      if let some (index,tags) := c.argumentTags.lookup entry.id then
        .guarded (tags.map fun (trail,k) => (index,trail,to_bits .u32 (.pos k))) ⟨0,t,none,tags,[]⟩ cap
      else ((c.resultTags.lookup entry.id).bind (ResultCases.protect · rule)).getD rule
    | _,_,_ => ((c.resultTags.lookup entry.id).bind (ResultCases.protect · rule)).getD rule
  else rule

/-- A frame can yield a normal result on suspension without ever
    reaching completion. Look for state writes on the actual frame
    type. This only selects a precondition for the receiver. -/
def suspendsOnly (m : Rust.MIR.Function) (cell : Nat) : Bool :=
  let tags := m.body.basicBlocks.toList.flatMap fun b =>
    b.statements.toList.filterMap fun st => do
      let .SetDiscriminant p tag := st.kind | none
      let (t,_) ← (((Translation.placeTy p).run ⟨m,#[]⟩).run ()).toOption
      guard (t == cell)
      return tag
  tags.any (3 ≤ ·) && !tags.contains 1

/-- Request a non-poisoned frame. A non-returning or suspension-only
    computation requires a live exclusive receiver. The provider must
    justify that domain before the first switch. -/
def parameterLimits (m : Rust.MIR.Function) : ParameterFields.Limits := fun (i,path) => Id.run do
  let localId := MIR.sourceLocal m.body.argumentCount i
  let some t := m.body.locals[localId]? | return []
  let some slot := pathType m path.length t path | return []
  let some (.ref kind cell) := m.types[slot]? | return []
  let some (.aggregate (.frame _ captures states) _) := m.types[cell]? | return []
  let live := i == 0 && (kind matches .Mut) &&
    (!m.body.basicBlocks.any (·.terminator.kind matches .Return) || suspendsOnly m cell)
  let suspended := (List.range states.length).map (· + 3)
  let active := (List.range (MIR.savedCount states)).map fun slot =>
    let enabled := states.zipIdx.filterMap fun (state,k) =>
      if state.fields.contains slot then some (k + 3) else none
    (Borrow.Places.field (captures + 1 + slot),enabled)
  return [⟨Borrow.Places.field 0,.u32,(if live then [0] else [0,1]) ++ suspended,active⟩]

/-- Keep the local ownership map even if the body has no borrowed
    parameters and starts by allocating stack homes. -/
def callerInputs (m : Rust.MIR.Function) (target : Rattle.Language.Function) :
    Rust.References.RegisterTypes :=
  {(inputs m target).args with contents := contents m}

/-- The source type selects the payload of an owning pointer at the
    given Rattle path. This metadata grants no storage permissions. -/
def parameterPayload (m : Rust.MIR.Function) : Symbolic.PayloadNames :=
  fun i path => do
    let t ← m.body.locals[MIR.sourceLocal m.body.argumentCount i]?
    match ← m.types[← pathType m path.length t path]? with
    | .boxed _ => return Borrow.Places.field 1
    | .borrowAllocated .. => return Borrow.Places.field 2
    | _ => none

/-- Name the payload below a projected owner in a protected input.
    Use the Rattle field offset to match the loaded pointer and require
    a unique source path for every load at that offset. The cell itself
    still needs the nested storage contract. -/
def callerFootprints {D : Declarations} (F : Frame D) (m : Rust.MIR.Function)
    (f : Rattle.Language.Function) : Rust.References.RegisterTypes := Id.run do
  let cells := Footprints.infer F f (callerInputs m f)
  if !m.types.any (· matches .boxed _ | .borrowAllocated ..) then
    return cells
  let slots := Footprints.gather (fun st => match st with
    | .assign _ (.load p) => (Footprints.select F p).toList.filterMap fun part =>
      if decide (part.ty = .scalar .non_null) then
        if (cells.nested part.root part.offset).isSome then
          some ((part.root,part.offset),part.path)
        else if !cells.roots.contains part.root && (referenceKind m part.root).isSome then
          -- A temporary reference names one payload under the borrow.
          -- Keep the entire path. Two distinct candidates invalidate it.
          some ((part.root,0),part.path)
        else if !cells.roots.contains part.root && part.path.head? == some .behind then
          some ((part.root,part.offset),part.path.tail)
        else none
      else none
    | _ => []) f.body
  if slots.isEmpty then return cells
  let payload := fun i d => do
    let path ← slots.lookup (i,d)
    guard (slots.all fun (slot,p) => slot != (i,d) || p == path)
    return path ++ (← parameterPayload m i path)
  return {cells with contents := fun i d => cells.contents i d <|> payload i d}

/-- Keep the source's canonical field name when all members agree
    and the selected value representation is exactly the member type.
    A union interpreted as a scalar or padded object does not qualify. -/
def memberHomes (src value : Rust.MIR.Function) : List Local := Id.run do
  unless src.types.any (· matches .borrowUnion (_ :: _ :: _)) do return []
  return src.body.locals.toList.zipIdx.filterMap fun (t,j) => do
    let .borrowUnion fields ← src.types[t]? | none
    let first :: _ :: _ := fields | none
    guard (fields.all (· == first) && !ownedOnly src first &&
      value.body.locals[j]? == some first && src.body.argumentCount == value.body.argumentCount)
    return register src j

/-- Keep the required value at the base of a declared reference even
    when the body never reads it. Recheck the exact lowered type before
    extending the footprint. Existing requests take precedence. -/
def declaredFootprints {D : Declarations} (F : Frame D) (m : Rust.MIR.Function)
    (c : Caller) : Rust.References.RegisterTypes := Id.run do
  let cells := callerFootprints F m c.target
  -- The value projection may already have selected a carrier. The
  -- independent access projection retains which fields overlap.
  let args := {cells with
    overlapping := (c.root.projected[0]?.map overlappingPlaces).getD []
    memberHomes := (c.root.projected[0]?.map (memberHomes · m)).getD []}
  if c.emptyReferents.isEmpty then return args
  return {args with fields := fun i => Id.run do
    let old := args.fields i
    if !old.isEmpty then return old
    let some (slot,ty) := c.emptyReferents.lookup i | return old
    let some (.ref _ t) := localTy m i | return old
    let some cell := Rattle.Language.concrete_type D.target F.environment ty | return old
    if t == slot && emptyType m (m.types.size + 1) t && Encoding.empty D 8 cell then
      return [(0,cell)]
    return old}

/-- Preserve the provider's ordinary contract unless a checked
    projection has requested a graph of protected pointer fields. The
    read graph and the provider results must refer to the same pool. -/
def callerContracts {D : Declarations} (F : Frame D) (m : Rust.MIR.Function)
    (c : Caller) (backed returned : Bool) : Rust.References.RegisterTypes := Id.run do
  let base := declaredFootprints F m c
  unless backed do return base
  let cells := {base with returns := resultRules c returned F}
  if c.resultReads.isEmpty then return cells
  return (ResultViews.build F c.resultReads cells).getD cells

/-- The search tries these derivations before opening structured
    inputs. Reporting uses the same choice for an arbitrary frame. -/
def directCallerFrame (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source)
    (hints : Control.Hints) (F : Frame (Linked.declarations c.image))
    (cells : Rust.References.RegisterTypes) : Bool :=
  let sig := importedSignature c F
  let args := callerInputs m c.target
  let boundary := withCalls cells sig
  checkDispatch F s c.target (withCalls args sig) m.body.basicBlocks.size (signatures args sig) ||
    (holdersMatch F s c.target boundary && Linear.check F s c.target boundary (signatures cells sig)) ||
    Control.check F s c.target (signatures cells sig) m.body.basicBlocks.size hints ||
    (let links := Control.linksFor F boundary c.target
     let n := m.body.basicBlocks.size
     Control.check F s c.target (signatures cells sig) n (Control.compact s c.target n hints) ||
     (Control.originPlans boundary c.target links).any fun (ls,trackOrigins) =>
       let h := {hints with links := ls, trackOrigins}
       Control.check F s c.target (signatures cells sig) n h ||
       Control.check F s c.target (signatures cells sig) n (Control.compact s c.target n h))

def checkCallerFrame (backed : Bool) (c : Caller) (m : Rust.MIR.Function)
    (s : Borrow.Flow.Source) (hints : Control.Hints) (returned : Bool)
    (F : Frame (Linked.declarations c.image)) : Bool :=
  let sig := importedSignature c F
  let cells := callerContracts F m c backed returned
  directCallerFrame c m s hints F cells ||
    (ParameterFields.certify F s c.target cells sig m.body.basicBlocks.size hints (parameterLimits m)).isSome ||
    Linear.finite F s c.target (signatures cells sig)

theorem checkCallerFrame_sound {backed c m s hints returned}
    (F : Frame (Linked.declarations c.image)) (checked : checkCallerFrame backed c m s hints returned F) :
    ∃ inputs, WellTyped F s c.target inputs := by
  unfold checkCallerFrame directCallerFrame at checked
  simp only [Bool.or_eq_true] at checked
  rcases checked with ((((blocks | straight) | mixed) | linked) | fields) | finite
  · exact ⟨_,dispatchWithCalls_sound blocks⟩
  · exact ⟨_,Linear.withImports straight⟩
  · exact ⟨_,Control.sound mixed⟩
  · rcases linked with compact | candidates
    · exact ⟨_,Control.sound compact⟩
    obtain ⟨⟨ls,trackOrigins⟩,_,ok⟩ := List.any_eq_true.mp candidates
    rcases Bool.or_eq_true_iff.mp ok with full | smaller
    · exact ⟨_,Control.sound full⟩
    · exact ⟨_,Control.sound smaller⟩
  · exact ParameterFields.sound fields
  · exact ⟨_,Linear.finite_sound finite⟩

def callerCheckWith (backed : Bool) (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source)
    (hints : Control.Hints := {}) (returned : Bool := false) : Bool :=
  typing c.image m s c.target ||
    Linked.checkFrame c.image c.target (checkCallerFrame backed c m s hints returned)

/-- Each imported call is typed in the caller's term environment. Compatibility
    requires SoundCalls for precisely the interface selected by the derivation. -/
theorem callerCheckWith_sound {backed c m s hints returned}
    (ok : callerCheckWith backed c m s hints returned) :
    Linked.Typed c.image c.target s := by
  rw [callerCheckWith,Bool.or_eq_true] at ok
  rcases ok with closed | openBody
  · exact typing_sound closed
  exact Linked.checkFrame_sound openBody checkCallerFrame_sound

/-- An erased type parameter can be irrelevant to all the operations
    in a caller. Search with empty entries for the parameters. This
    search result is only a proposal for universal kernel replay. -/
def independentFrame (c : Caller) : Option (Frame (Linked.declarations c.image)) := do
  let D := Linked.declarations c.image
  let g := c.target.generics
  let env := add_terms D.target (part_of D D.limits.max_type_depth) g.terms
    (List.replicate g.parameter_count none)
  return Linked.frame c.image c.target env (← concrete_type D.target env c.target.result)

/-- Propose a size contract from a repeated element and a literal count.
    The checked caller must assume the size at the actual provider and
    on the exact result path. In particular, matching vector types do
    not prove that an iterator yields an element of that size. -/
def repeatedLengths (c : Caller) (frame : Frame (Linked.declarations c.image)) :
    List (Nat × List (Nat × Nat) × Value) := Id.run do
  let D := Linked.declarations c.image
  let count := fun (d : Translation.Import.Declaration) =>
    c.imports.countP (fun x => x.entry == d.entry)
  let repeaters := c.imports.filter fun d =>
    d.name.endsWith "::SpecFromElem::from_elem" && count d == 1
  let [site] := repeaters | return []
  let uses := Footprints.gather (fun s => match s with
    | .call _ (.function id _) ops => if id == site.entry then [ops] else []
    | _ => []) c.target.body
  let [_,.constant .usize n,_] :: _ := uses | return []
  unless uses.all (fun ops => match ops with
    | [_,.constant .usize m,_] => m == n
    | _ => false) do return []
  let payload : Translation.Import.Declaration → Option (Concrete × List (Nat × Nat)) := fun d => do
    let result ← concrete_type D.target frame.environment d.result
    if d.reporting then
      let [elem] ← (← variants_of D result)[1]? | none
      return (elem,[(1,0)])
    else return (result,[])
  let some (vec,path) := payload site | return []
  let some [[_,len]] := variants_of D vec | return []
  let word := unsigned_word D.target
  -- Concrete's derived BEq is opaque in the kernel. Replay must
  -- reduce both the length test and the iterator payload test.
  unless decide (len = .scalar (.int word)) && n < 2 ^ (8 * word_bytes D.target) do return []
  let value := Value.int word (.pos n)
  let iterators : List (Nat × List (Nat × Nat) × Value) := c.imports.filterMap fun d => do
    guard (d.name.endsWith "::Iterator::next" && count d == 1)
    let (option,pre) ← payload d
    let [[],[someTy]] ← variants_of D option | none
    guard (someTy = vec)
    return (d.entry,pre ++ [(1,0),(0,1)],value)
  match iterators with
  | [] => return [(site.entry,path ++ [(0,1)],value)]
  | [it] => return [it]
  | _ => return []

/-- Request pure scalar results only for explicit, unambiguous providers.
    A name or a printed type suggests an obligation, never a type rule.
    A reporting pointer constrains only the payload on success. -/
def withScalarResults (c : Caller) : Caller := Id.run do
  let some frame := independentFrame c | return c
  let D := Linked.declarations c.image
  let pointers := c.imports.filterMap fun d => do
    guard (["std::ptr::null", "std::ptr::null_mut", "core::ptr::null",
      "core::ptr::null_mut"].contains d.name)
    guard d.parameters.isEmpty
    let result ← concrete_type D.target frame.environment d.result
    let ty ← if d.reporting then do
        let arm ← (← variants_of D result)[1]?
        arm[0]?
      else some result
    guard (ty = .scalar .raw_pointer)
    guard (c.imports.all fun x => x.entry != d.entry ||
      (d.name == x.name && x.reporting == d.reporting && x.parameters.isEmpty &&
       x.result == d.result && x.assembly.isNone && x.allocator.isNone &&
       x.views.isEmpty && x.writable.isNone && x.pointee.isNone && x.exclusiveResult.isNone))
    return (d.entry,if d.reporting then [(1,0)] else [],Value.ptr ⟨0,.no_provenance⟩)
  let lengths := repeatedLengths c frame
  if pointers.isEmpty then return if lengths.isEmpty then c else {c with scalarResults := lengths}
  -- Word layout constants tested against zero can require a size
  -- assumption alongside the pointer. Do not constrain unrelated uses.
  let defs := Footprints.gather Control.definitions c.target.body
  let sizes := defs.filterMap fun (_,st) => do
    let .assign _ (.binary .ne .usize (.copy i) (.constant .usize 0)) := st | none
    let .call _ (.function id []) [] ← defs.lookup i | none
    let d ← c.constants.find? (·.entry == id)
    let .unevaluated _ none args := d.storage | none
    guard (d.result == .usize && (args == "[usize]" || args == "[isize]"))
    let target := D.target
    return (id,[],Value.int (unsigned_word target) (.pos (word_bytes target)))
  return {c with scalarResults := (pointers ++ sizes ++ lengths).eraseDups}

/-- Use a frame with no proposed type arguments to discover the
    observed paths. Kernel replay still checks the instantiated layouts. -/
def withResultCases (c : Caller) : Caller :=
  match independentFrame c with
  | some F =>
    let tags := ResultCases.requests F c
    {c with resultTags := tags, argumentTags := ResultCases.arguments F c tags}
  | none => c

/-- A published pointer slot can supply a read graph without write
    permission. Use one shared contract for every occurrence of the
    same storage slot. Any write through that slot must now fail
    unless it has a separate proof of exclusive access. -/
def readOnlyRoots (c : Caller) (reads : ResultViews.Reads) : Caller := Id.run do
  if reads.isEmpty then return c
  let shared := c.constants.filterMap fun d => do
    let (_, .raw_pointer) ← d.exclusive | none
    guard (reads.any fun (id,path,_,_) => id == d.entry && path.isEmpty)
    return d.slot
  return {c with constants := c.constants.map fun d =>
    if shared.contains d.slot && d.exclusive.isSome && d.pointee.isNone then
      {d with pointee := d.exclusive, exclusive := none}
    else d}

/-- Infer readable targets from Rattle loads. An annotation on the
    result is an external requirement, even for an immutable provider. -/
def withResultReads (c : Caller) : Caller := Id.run do
  let uses := ResultViews.propose c.target
  if uses.isEmpty then return c
  let some F := independentFrame c | return c
  let some m := c.root.crate[0]? | return c
  let base := callerContracts F m (readOnlyRoots c uses) true true
  let reads := uses.filter fun (i,path,_,_) =>
    let rule := base.returns ⟨i,[]⟩
    match ResultViews.shared rule with
    | some (_,tags) =>
      -- A fixed outer tag excludes the fields of other variants.
      -- No target assumption is needed there. A reachable load
      -- still requires an edge for its actual slot.
      path.zipIdx.all fun ((tag,_),j) => (tags.lookup (path.take j)).all (· == tag)
    | none => rule matches .readable _ true
  unless (ResultViews.build F reads base).isSome do return c
  return {(readOnlyRoots c reads) with resultReads := reads}

def independentCandidate (backed : Bool) (c : Caller) (m : Rust.MIR.Function)
    (s : Borrow.Flow.Source) (hints : Control.Hints) (returned : Bool) : Bool :=
  decide ((Linked.entries c.image).map Prod.fst).Nodup &&
    (independentFrame c).any (checkCallerFrame backed c m s hints returned)

/-- Replay in the actual environment, with every type argument left
    as an arbitrary variable. No erasure or instance witness is used
    in this check. -/
def checkArguments (backed : Bool) (c : Caller) (m : Rust.MIR.Function)
    (s : Borrow.Flow.Source) (hints : Control.Hints) (returned : Bool) (g : Nat → Concrete) : Bool :=
  Linked.checkFrameAt c.image c.target ((List.range c.target.generics.parameter_count).map g)
    (checkCallerFrame backed c m s hints returned)

theorem checkArguments_sound {backed c m s hints returned}
    (ok : ∀ g, checkArguments backed c m s hints returned g) :
    Linked.Uniform c.image c.target s :=
  Linked.uniform ok checkCallerFrame_sound

def callerCheck (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source) :=
  callerCheckWith false c m s

theorem callerCheck_sound {c m s} (ok : callerCheck c m s) :
    Linked.Typed c.image c.target s := callerCheckWith_sound ok

/-- Estimate the work of unfolding the reachable graph as a tree.
    Account for duplicated suffixes and reporting edges. This is a
    search limit only. The proof still checks every reachable path. -/
def fitsTree (rows : Rust.Borrow.Places.Graph Rust.Borrow.Places.Event) (budget : Nat) : Bool :=
  Id.run do
    let mut todo := [(0,([] : List Nat))]
    let mut left := budget
    for _ in [:budget] do
      let (b,seen) :: rest := todo | return true
      if seen.contains b then return false
      let some (events,next) := rows b | return false
      let cost := events.length + 1
      if cost > left then return false
      left := left - cost
      todo := next.map (fun j => (j,b :: seen)) ++ rest
    return todo.isEmpty

/-- Try every origin with identical operand events. Exclusive alternatives
    must come from owned components consumed by this transfer. The checker
    verifies each resulting route, including the moves and store bounds.
    Bound the product before materializing the combinations. -/
def splitOrigins (s : Borrow.Flow.Source) (rows : List Nat) (limit : Nat) : Bool := Id.run do
  let mut cost := 1
  for j in rows do
    let some table := s.routes j | return false
    for (_,r) in table do
      let outputs := r.links.map Prod.snd
      for d in outputs.eraseDups do
        let options := r.candidates d
        if options.length > 1 then
          let some exclusive := s.kind d | return false
          unless options.all (fun link =>
              s.kind link.1 == some exclusive &&
              (!exclusive || (!link.1.2.contains .behind &&
                r.inputs.any fun a => a.move && decide (Borrow.Flow.Under a.slot link.1)))) do
            return false
          cost := cost * options.length
          if cost > limit then return false
  return cost > 1

def flagHints (root : LinkedRoot) (flags : List Nat) : Control.Hints := Id.run do
  if flags.isEmpty then return {}
  let some m := root.projected[0]? | return {}
  let width := 3 * m.calls.body.basicBlocks.size
  return {
    size := width * 3 ^ flags.length
    pins := fun j => flags.filterMap fun i => do
      guard (i < m.body.locals.size && !Flags.Tags.binary m i)
      return (MIR.logicalLocal m.body.argumentCount i,← Flags.lookup (j / width) i flags)
    fieldPins := fun j => flags.filterMap fun i => do
      let slot ← Flags.fieldTest m i
      match Flags.lookup (j / width) i flags with
      | some b => return (slot,.stored b)
      | none => return (slot,.excludes (← Flags.exclusion m i))
    selected := fun j => flags.filterMap fun i => do
      guard (i < m.body.locals.size && Flags.Tags.binary m i)
      return (MIR.logicalLocal m.body.argumentCount i,(← Flags.lookup (j / width) i flags).toNat)
  }

/-- Keep metadata and every access unchanged. The reduced successor
    list is a candidate for both judgments, including kernel replay. -/
def restrictEdges (base : Translation.Projection) (omitted : Control.Omissions) :
    Translation.Projection :=
  {base with rows := if omitted.isEmpty then base.rows else fun i =>
    (base.rows i).map fun (events,next) => (events,Control.retain omitted i next)}

theorem restrictEdges_row {base : Translation.Projection} {omitted i events next}
    (h : (restrictEdges base omitted).rows i = some (events,next)) :
    ∃ original, base.rows i = some (events,original) ∧ next ⊆ original := by
  unfold restrictEdges at h
  by_cases empty : omitted.isEmpty
  · simp only [empty,↓reduceIte] at h
    exact ⟨next,h,fun _ mem => mem⟩
  · simp only [empty] at h
    obtain ⟨⟨xs,js⟩,raw,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact ⟨js,raw,Control.retain_subset _ _ _⟩

/-- Original rows after the common edge restriction, before either
    flag tracking or loan partitioning can duplicate a block. -/
def baseProjection (split : Bool) (root : LinkedRoot) (mode : Modes)
    (out : Borrow.Flow.OutlivesResult) (omitted : Control.Omissions) : Translation.Projection :=
  let raw := ({
    permissions := permissions mode, outlives := out, info := root.info,
    distinguishOrigins := split} : BorrowEvidence).project root.projected 0
  restrictEdges raw omitted

def flagRows (root : LinkedRoot) (flags : List Nat) (base : Translation.Projection) : Translation.Projection :=
  match flags with
  | [] => base
  | _ :: _ =>
    let width := 3 * (root.projected[0]?.map (·.calls.body.basicBlocks.size)).getD 0
    -- Classify the flags once for this projection. Isolation checks
    -- inspect the entire function and do not depend on the queried row.
    let rows := match root.projected[0]? with
      | none => fun _ => none
      | some m => Flags.refined m flags width base.rows
    ⟨Flags.split width base.metadata, rows⟩

def projectedRows (split : Bool) (root : LinkedRoot) (mode : Modes)
    (out : Borrow.Flow.OutlivesResult) (flags : List Nat := []) (omitted : Control.Omissions := []) : Translation.Projection :=
  flagRows root flags (baseProjection split root mode out omitted)

def rowCount (root : LinkedRoot) :=
  3 * (root.projected[0]?.map (·.calls.body.basicBlocks.size)).getD 0

/-- A final assignment to the dispatcher register proposes a unique
    successor even when the block has earlier storage operations.
    Synthetic call rows are left intact. The complete typing derivation
    still has to prove that every omitted transfer is impossible. -/
def fixedJump (pc : Local) : Body → Option Nat
  | .seq (.assign reg (.operand (.constant (.int .u32) n))) .skip =>
      if reg == pc then some n else none
  | .seq (.assign ..) rest | .seq (.store ..) rest | .seq (.call ..) rest => fixedJump pc rest
  | _ => none

def fixedOmissions (f : Rattle.Language.Function) (s : Borrow.Flow.Source) (count : Nat) :
    Control.Omissions := Id.run do
  let .seq (.assign initial (.operand (.constant (.int .u32) 0)))
      (.seq (.loop (.seq (.switch (.copy pc) arms) .skip)) .skip) :=
    Storage.dispatchBody f.body | return []
  unless initial == pc do return []
  return (List.range count).flatMap fun j => Id.run do
    let some (_,next) := s.accesses f j | return []
    unless next.length > 1 && s.arm j == j && next.all (fun k => k < count && s.arm k == k) do return []
    let some dest := fixedJump pc (Transfers.blockAt j arms) | return []
    unless next.contains dest do return []
    return (next.eraseDups.filter (· != dest)).map fun k => (j,k)


/-- Keep the scanner and replay on the same provider assumptions when
    proposing a branch restriction. Only use the richer profile when
    there are constructor guards to check on the call operands. -/
def branchContracts (item : OpenItem) (c : Caller) : Caller :=
  let candidate := withResultCases (resultProfile c true true true)
  withConstantCases item (if candidate.argumentTags.isEmpty then c else candidate)

/-- A reported length can make a bounds assertion fail on every visit.
    Leave the success edge listed while withholding its destination row.
    A checked linear traversal can then succeed only if it never needs
    to enter that row. The caller rechecks both judgments after pruning. -/
def boundsOmissions (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source)
    (F : Frame (Linked.declarations c.image))
    : Control.Omissions :=
  Id.run do
    if c.scalarResults.isEmpty then return []
    let f := c.target
    let cells := callerContracts F m c true true
    let sig := importedSignature c F
    let args := withCalls cells sig
    let calls := signatures cells sig
    for i in [:m.body.basicBlocks.size] do
      let some block := m.body.basicBlocks[i]? | continue
      let .Assert _ _ (.BoundsCheck ..) success _ := block.terminator.kind | continue
      let some (_,successors) := s.accesses f i | continue
      unless successors.contains success
              && s.arm i == i
              && s.arm success == success
              && i != success
              && success != 0 do
        continue
      let blocked :=
        {s with accesses := fun g j => if j = success then none else s.accesses g j}
      if holdersMatch F blocked f args && Linear.check F blocked f args calls then
        return [(i,success)]
    return []

/-- Suggest smaller successor sets from the translated dispatcher.
    The strict checks below are repeated for the resulting source.
    In particular, no missing origin, lifetime or access permission
    participates in choosing which branch is possible. -/
def branchOmissions (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source) :
    Control.Omissions := Id.run do
  let f := c.target
  let D := Linked.declarations c.image
  let some env := instantiate D f.generics (callerActuals c) | return []
  let some result := concrete_type D.target env f.result | return []
  let F := Linked.frame c.image f env result
  let cells := {declaredFootprints F m c with returns := resultRules c true F}
  let sig := importedSignature c F
  let count := m.body.basicBlocks.size
  let fixed := fixedOmissions f s count
  let links := if c.constantTags.isEmpty && c.argumentTags.isEmpty then [] else
    let all := Control.linksFor F (withCalls cells sig) f
    if c.argumentTags.isEmpty then all.filter (fun (_,v) => v matches .protectedResult ..) else all
  let hints : Control.Hints := {links, trackOrigins := !c.argumentTags.isEmpty}
  if let some batch := Control.registerBatch F s f (signatures cells sig) count hints none then
      let omitted := (batch.omissions () ++ fixed).eraseDups
      if !omitted.isEmpty then return omitted
    if !fixed.isEmpty then return fixed
    return boundsOmissions c m s F
/-- Both the original projection and its checked cache receive exactly
    the same flag analysis and loan partition. -/
def refineRows (root : LinkedRoot) (flags : List Nat) (copies : LoanPaths.Copies)
    (raw : Translation.Projection) : Translation.Projection :=
  let base := flagRows root flags raw
  match copies with
  | [] => base
  | _ :: _ =>
    let width := rowCount root * 3 ^ flags.length
    ⟨LoanPaths.copyMetadata width base.metadata,LoanPaths.copyRows width copies base.rows⟩

/-- Restrict the original dispatcher before splitting any rows. Both
    judgments use the resulting graph. Neither flags nor loan copies
    can hide an extra edge on just one copy. -/
def source (split : Bool) (root : LinkedRoot) (mode : Modes)
    (out : Borrow.Flow.OutlivesResult) (flags : List Nat := []) (copies : LoanPaths.Copies := [])
    (omitted : Control.Omissions := []) : Translation.Projection :=
  refineRows root flags copies (baseProjection split root mode out omitted)

/-- Bound the search for a finite graph of loan sets, independently of
    the correctness checks on the proposed graph. -/
def proposeCopies (root : LinkedRoot) (mode : Modes) (f : Rattle.Language.Function)
    (flags : List Nat := []) (omitted : Control.Omissions := []) :=
  let s := (source false root mode (fun _ => False) flags (omitted := omitted)).bind (some f)
  let width := rowCount root * 3 ^ flags.length
  -- A refined cleanup graph can distinguish several outstanding
  -- loan sets at each suspension. Bound the search by the original
  -- row count, independently of how many flag states are proposed.
  let base := min 512 (12 * (width + 1))
  let refined := if flags.isEmpty then min 2048 (3 * rowCount root)
    else min 4096 (10 * rowCount root)
  let fuel := if omitted.isEmpty then base else max base refined
  -- Separating only loans with live dependents can still need several
  -- visits per row. Keep this budget independent of full partitioning.
  LoanPaths.byLoans s f width fuel (max fuel (min 2048 (3 * rowCount root)))

def loanPaths (split : Bool) (root : LinkedRoot) (mode : Modes) (f : Rattle.Language.Function) (n : Nat)
    (out : Borrow.Flow.OutlivesResult) (flags : List Nat := []) (plan : Option LoanPaths.Plan := none)
    (graph : Bool := false) (copies : LoanPaths.Copies := []) (omitted : Control.Omissions := []) :=
  let s := (source split root mode out flags copies omitted).bind (some f)
  let fuel := (if split then 6 else 3) * (n + 1) + copies.length
  let perms : s.permissions = permissions mode := by cases copies <;> cases flags <;> cases split <;> rfl
  if graph then FlowCheck.check s f mode perms fuel plan (!copies.isEmpty)
  else LoanPaths.check s f mode perms fuel plan

def pathBounds (split : Bool) (root : LinkedRoot) (mode : Modes) (f : Rattle.Language.Function)
    (n : Nat) (out : Borrow.Flow.OutlivesResult) (flags : List Nat := []) (plan : Option LoanPaths.Plan := none)
    (graph : Bool := false) (copies : LoanPaths.Copies := []) (omitted : Control.Omissions := []) : Option (List Nat) :=
  (loanPaths split root mode f n out flags plan graph copies omitted).map (·.inputs.eraseDups)

abbrev StoreBounds := List (Borrow.Flow.Slot × Borrow.Flow.Slot)

structure StoreRequirements where
  bounds : StoreBounds := []
  lasting : List Rattle.Typing.Key := []
  enclosure : Borrow.Flow.Enclosure := {}

open Rust.Borrow.Places Rust.Borrow.Flow in
/-- Follow a unique chain of whole-value moves back to a shared
    backing loan. An opaque move across a call is a request for a
    provider guarantee, never evidence for it. -/
def cursorBacking (guards : List Loan) (moves : List (Local × Local)) :
    Nat → Local → Option Rattle.Typing.Key
  | 0,_ => none
  | n+1,i => do
    if let some a := guards.find? (·.child == i) then return a.key
    let [parent] := (moves.filterMap fun (d,u) => if d == i then some u else none).eraseDups
      | none
    cursorBacking guards moves n parent

open Rust.Borrow.Places Rust.Borrow.Flow in
/-- Propose a private-storage contract for the holders of reference
    writes. Pick one shared loan per released place. The schedule must
    keep all of them live until reference-free cleanup on every path.
    Delegation requires a separate declaration for each cursor loan. -/
def proposeEnclosure (s : Source) (plan : LoanPaths.Plan) : Enclosure := Id.run do
  let mut releases := []
  let mut loans := []
  let mut moves := []
  let mut views := []
  let mut holders := []
  for (_,steps) in plan do
    for x in steps do
      match x with
      | .borrow a | .borrowField a .. | .borrowParts a .. | .borrowProduct a .. =>
        if !a.path.contains .behind then loans := a :: loans
      | .route r =>
        if !r.writesResult && !r.unread.isEmpty && retiring s x then
          releases := r.inputs.map (·.slot.1) ++ releases
        for (_,req) in r.requires do
          if let .install cell := req then holders := cell.1 :: holders
        if r.writesResult && r.dest.2.head? == some .behind && !r.links.isEmpty then
          holders := r.dest.1 :: holders
        if r.writesResult && r.dest.2.isEmpty then
          if let [arg] := r.inputs then
            if arg.move && arg.slot.2.isEmpty then
              moves := (r.dest.1,arg.slot.1) :: moves
              if r.links.any (fun (u,d) => u == arg.slot && s.kind d == some false) then
                views := arg.slot.1 :: views
      | _ => pure ()
  if holders.isEmpty then return {}
  releases := releases.eraseDups
  let mut guards : List Loan := []
  for a in loans.mergeSort (fun a b => a.key ≤ b.key) do
    if !a.mutable && releases.contains a.owner &&
        !guards.any (fun b => a.owner == b.owner && a.path == b.path) then
      guards := a :: guards
  let delegates := loans.filterMap fun a => do
    guard (a.mutable && a.path.isEmpty && views.contains a.child)
    let k ← cursorBacking guards moves (moves.length + 1) a.owner
    return (a.key,k)
  return ⟨holders.eraseDups,guards.map Loan.key,delegates.eraseDups⟩

/-- Apply the external private-storage contract after projecting the
    Rattle accesses. It cannot change a row, a route or a permission. -/
def withEnclosure (c : Caller) (scope : Borrow.Flow.Enclosure) : Caller :=
  let info := c.root.info
  let regions := {info.regions with enclosure := scope}
  {c with root := {c.root with info := {info with regions}}}

/-- A storage bound relates an exact pair of components. The additional
    keys restrict the schedule. Every attempt to end one of these loans
    is rejected. Neither list changes any access or transfer. -/
def withStoreBounds (c : Caller) (bounds : StoreBounds) (lasting : List Rattle.Typing.Key := []) : Caller :=
  let info := c.root.info
  let regions := {info.regions with stores := bounds, lasting := (info.regions.lasting ++ lasting).eraseDups}
  {c with root := {c.root with info := {info with regions}}}

/-- Propose only keys issued by the plan and never ended there. The
    borrow derivation still checks issuance, through-access, readiness,
    component lifetimes and every actual loan end on every path. -/
def retainedLoans (plan : LoanPaths.Plan) : List Rattle.Typing.Key :=
  let steps := plan.flatMap Prod.snd
  let closed := steps.filterMap fun step => match step with
    | .finish _ k => some k
    | _ => none
  (steps.filterMap fun step => match step with
    | .borrow a | .borrowField a .. | .borrowProduct a .. | .borrowParts a .. | .reserve a =>
      if closed.contains a.key then none else some a.key
    | _ => none).eraseDups

/-- Only consider inputs and actual receiving components of indirect
    writes. The replay checks the origin that reaches each write, even
    if the value was copied from a different register. A shared
    reborrow can also originate in an exclusive input. -/
def possibleStores (c : Caller) (s : Borrow.Flow.Source) : StoreBounds := Id.run do
  let inputs := (List.range c.target.parameters.length).flatMap fun i => s.components (i,[])
  if inputs.isEmpty then return []
  let destinations := (List.range (rowCount c.root)).flatMap fun j =>
    ((s.routes j).getD []).flatMap fun (_,r) =>
      if r.writesResult && r.dest.2.contains .behind then r.links.map Prod.snd else []
  return destinations.eraseDups.flatMap fun dst =>
    inputs.filterMap fun (slot,cap) => do
      let mutability ← s.kind dst
      guard ((cap || !mutability) && (s.regions.region dst).isNone)
      return (slot,dst)

/-- Try a conditional loan proof and drop redundant assumptions. Neither
    a successful search nor the absence of a region name establishes
    any of the proposed lifetime bounds. The client must provide them. -/
def proposeStores (c : Caller) (p : Modes) (n : Nat) (graph : Bool)
    (partitioned : Bool := false) (flags : List Nat := []) (omitted : Control.Omissions := []) :
    Option (StoreRequirements × LoanPaths.Copies × List Nat) := do
  let s := (source false c.root p (fun _ => False)).bind (some c.target)
  let candidates := possibleStores c s
  guard (!candidates.isEmpty)
  let (plan,copies) ← if partitioned then do
      let (plan,copies) ← proposeCopies c.root p c.target flags omitted
      pure (some plan,copies)
    else pure (none,[])
  let check := fun stores keep => (loanPaths false (withStoreBounds c stores keep).root p c.target n
    (fun _ => False) flags plan graph copies omitted).map fun proof =>
      (proof.inputs.eraseDups,proof.stores.eraseDups)
  let (keys,first) ← match check candidates [] with
    | some result => some ([],result)
    | none => do
      let src := (source false c.root p (fun _ => False) flags copies omitted).bind (some c.target)
      let schedule := plan.getD (LoanPaths.propose src c.target (3 * (n + 1) + copies.length) 0 [] [])
      let keys := retainedLoans schedule
      guard (!keys.isEmpty)
      pure (keys,← check candidates keys)
  -- Remove unused pairs in a single pass, retaining the deterministic
  -- candidate order. Recheck the proposed contract from the entry.
  let needed := candidates.filter first.2.contains
  guard (!needed.isEmpty)
  let (actual,_) ← check needed keys
  let mut bounds := actual
  let mut lasting := keys
  for k in keys do
    let reduced := lasting.erase k
    if let some (answer,_) := check needed reduced then
      lasting := reduced
      bounds := answer
  return ({bounds := needed,lasting},copies,bounds)

theorem paths_sound {split root mode f n out bounds flags plan graph copies omitted}
    (checked : pathBounds split root mode f n out flags plan graph copies omitted = some bounds)
    (ok : ∀ i ∈ bounds, out i) :
    BorrowSafe ((source split root mode out flags copies omitted).bind (some f)) f := by
  obtain ⟨proof,_,rfl⟩ := Option.map_eq_some_iff.mp checked
  cases copies <;> cases flags <;> cases split <;> exact proof.proof fun i h => ok i (List.mem_eraseDups.mpr h)

theorem paths_conditional {split root mode f n bounds flags plan graph copies omitted}
    (checked : pathBounds split root mode f n (fun i => i ∈ bounds) flags plan graph copies omitted = some bounds)
    (out : Borrow.Flow.OutlivesResult) (ok : ∀ i ∈ bounds, out i) :
    BorrowSafe ((source split root mode out flags copies omitted).bind (some f)) f := by
  cases copies <;> cases flags <;> cases split <;> exact LoanPaths.widen (out := out) (paths_sound checked (fun _ h => h)) ok

end Scan
