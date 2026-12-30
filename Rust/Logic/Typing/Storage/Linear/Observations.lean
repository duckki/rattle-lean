-- Local: Source paths, observed values and register facts.
module

public import Rust.Logic.Typing.Storage.Linear.State

@[expose] public section
namespace Rust.Storage.Linear
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.References Rust.Transfers Rust.Borrow.Places

/-- A pointer obtained from a protected owner names its logical
    payload when forming an address. The source path stays intact
    through the reservation and its later activation. -/
def State.inspectedName (q : State) (x : Local) (path : Path) : Option (Local × Path) := do
  let (base,owner,payload) ← match q.links x [] with
    | some (.inspected a r p) | some (.graph _ _ (some (a,r,p)))
    | some (.captured _ _ (some (a,r,p))) => some (a,r,p)
    | _ => none
  let .behind :: tail := path | none
  if q.links x [] matches some (.graph ..) then
    if base == owner && q.filled base && q.owner base == owner && !payload.contains .behind then
      return (owner,payload ++ tail)
  guard (base == owner && payload.head? == some .behind && q.live owner && !q.hidden owner)
  match ← q.links owner [] with
  | .captured root _ => guard (owner == root)
  | .graph .. => pure ()
  | .projected .. | .returned .. =>
    guard (q.links x [] matches some (.graph ..) | some (.captured _ _ (some _)))
  | .address ref => guard (q.live ref.root && !q.hidden ref.root)
  | _ => none
  return (owner,payload ++ tail)

/-- A loaded pointer extends the pending path with a dereference.
    For an address computed for a place, this dereference returns to
    the place itself. Only the subsequent fields extend the path. -/
def State.projectPointer (q : State) (x : Local) (path : Path) : Option (Local × Path) :=
  match q.pending.lookup x with
  | none => q.inspectedName x path <|> some (x,path)
  | some (i,pre) => do
    guard (q.pending == [(x,i,pre)])
    if q.pointsIntoPlace x then
      let .behind :: tail := path | none
      return (i,pre ++ tail)
    guard (i != x)
    return (i,pre ++ path)

/-- An observation may discharge a computed address only when it is
    the sole pending operation. A pending load still needs its own
    access event. The physical dereference of an address selects the
    source place itself. -/
def State.observedPlace (q : State) (i : Local) (path : Path) : Option (Local × Path) :=
  match q.pending with
  | [] => some (i,path)
  | [(x,_,_)] => if x == i && q.pointsIntoPlace i then q.projectPointer i path else none
  | _ => none

def pointerPath : Place → Option (Local × Path)
  | .deref (.copy x) _ => some (x,[.behind])
  | .field_of p k j => do
    let (x,pre) ← pointerPath p
    return (x,pre ++ List.replicate k .right ++ field j)
  | _ => none

/-- A zero displacement identifies the original pointer including
    provenance. The empty place describes no readable bytes. -/
def identityAddress (i : Local) : Alias :=
  ⟨i,0,.deref (.copy i) .unit⟩

/-- A by-value owner names its payload relative to its current register.
    Keep the header as a dependency even after a copy to a raw pointer. -/
def registerInspection (args : RegisterTypes) (y : Local) : Option (Local × Local × Path) := do
  let inner ← args.contents y 0
  guard (!inner.isEmpty && !inner.contains .behind)
  return (y,y,inner)

/-- A protected input or a borrowed subobject can contain an owner.
    A borrow must name the exact payload below its own dereference.
    Following the allocation's original name instead requires a
    zero-displacement alias and the declared outer path. -/
def nestedName (args : RegisterTypes) (y base : Local) (path : Path) (link : Option Link)
    (protectedSlot := false) :
    Option (Local × Local × Path) := do
  let .behind :: tail := path | none
  let (_,_,inner) ← registerInspection args y
  if link matches some (.graph ..) then return (base,base,path ++ inner)
  if link matches some (.projected ..) | some (.returned ..) then
    -- The pending read of a protected pointer slot already supplies
    -- its base name. The observed value supplies the owner suffix.
    if protectedSlot then return (base,base,path ++ inner)
    let pre ← args.contents base 0
    guard (pre == path ++ inner || (pre.head? == some .behind && pre.isPrefixOf path))
    return (base,base,path ++ inner)
  if let some (.captured owner _) := link then
    guard (base == owner)
    return (base,owner,path ++ inner)
  let some (.address ref) := link | none
  if args.contents base 0 == some (path ++ inner) then
    return (base,base,path ++ inner)
  let outer ← args.contents ref.root 0
  guard (ref.offset == 0 && !outer.isEmpty && !outer.contains .behind)
  return (base,ref.root,outer ++ tail ++ inner)

/-- A header read inside a stack owner's published payload may
    identify a nested owner. Preserve the physical home and the exact
    source path. This gives no read permission for the inner cell. -/
def stackInspection (args : RegisterTypes) (y home : Local) (path : Path) :
    Option (Local × Local × Path) := do
  let outer ← args.contents home 0
  let (_,_,inner) ← registerInspection args y
  guard (!outer.isEmpty && outer.isPrefixOf path && !path.contains .behind)
  return (home,home,path ++ inner)

/-- An active input slot can own a header just like a stack home.
    The declared payload name must be rooted at the pending access.
    A matching name by itself never supplies a storage resource. -/
def State.guardedOwner (q : State) (args : RegisterTypes) (owner : Local) (payload : Path)
    (value : Link) : Option Local := do
  let .captured root holder ← q.links owner [] | none
  guard ((args.nested root holder).isNone && args.cap holder &&
    payload.head? == some .behind && args.contents owner 0 == some payload)
  let g ← args.variants.find? (fun g => g.holder == holder)
  g.payloads.findSome? fun x => do
    let .saved fields _ := q.memory.entry x.key | none
    guard (q.filled x.key && fields.any fun (_,v) => v == value)
    return x.key

def State.inspection (q : State) (args : RegisterTypes) (y : Local) :
    Option (Local × Local × Path) := do
  if q.pending.isEmpty then return ← registerInspection args y
  let [(j,i,path)] := q.pending | none
  guard (y == j)
  if q.filled i && q.owner i == i && !path.contains .behind then
    if let some (.graph _ _ (some (home,owner,payload))) := q.links y [] then
      if home == i && owner == i && path.isPrefixOf payload then return (i,i,payload)
    return ← stackInspection args y i path
  nestedName args y i path (q.links i []) (q.links y [] matches some (.captured ..))

/-- A guarded projection additionally uses the concrete entry layout.
    Name-only replay for a generic function can use ordinary inspection
    without making any assumption about its instantiated fields. -/
def State.ownerInspection (q : State) (args : RegisterTypes) (y : Local) :
    Option (Local × Local × Path) := Id.run do
  if !args.variants.isEmpty then
    if let [(j,i,path)] := q.pending then
      if y == j then
        if let some v := q.links y [] then
          let payload := path ++ field 1
          if let some a := q.guardedOwner args i payload v then return some (a,i,payload)
  return q.inspection args y

def erasedLink (origin : Option (Local × Local × Path)) : Aliases
  | [] => some (match origin with
    | some (i,r,path) => .inspected i r path
    | none => .nonzero)
  | _ => none

/-- Inspecting an owner's pointer changes its representation and its
    trace name, but the copied pointer still reaches the same cell. -/
def State.inspectedLinks (q : State) (y : Local) (origin : Option (Local × Local × Path)) : Aliases :=
  match origin,q.links y [] with
  | some src,some (.graph key selected _) => fun
    | [] => some (.graph key selected (some src))
    | _ => none
  | some (home,owner,path),some (.projected id trail) => fun
    | [] => some (.stored id trail home (owner,path))
    | _ => none
  | some src,some (.captured a d _) =>
    if src.1 != src.2.1 || (q.links src.2.1 [] matches some (.projected ..) | some (.returned ..)) then
      captureLink a d (some src)
    else erasedLink origin
  | _,_ => erasedLink origin

def Link.nonNull : Link → Bool
  | .nonzero | .inspected .. | .advanced .. => true
  | .interior _ _ known => known
  | _ => false

/-- A register copy or a constructor with one register and constant
    siblings reads that register once. The source additionally inspects
    and lends its sole exclusive component. Keep the whole write and
    check the original computation on its actual operand stream. -/
def State.productRead (q : State) (stmt : Statement)
    (xs : List Borrow.Places.Event) : Option (List Borrow.Places.Event) := do
  let (i,⟨[],.inspect⟩) :: rest := xs | none
  let .assign j value := stmt | none
  guard (q.live i && !q.hidden i && q.pending.isEmpty && i != j)
  let (pre,tail) ← match value with
    | .operand (.copy x) => do
      let (y,⟨[],.copy⟩) :: tail := rest | none
      guard (i == x && i == y)
      pure (true,tail)
    | .construct _ 0 ops => do
      let [.copy x] := ops.filter (fun op => !(op matches .constant ..)) | none
      guard (i == x)
      pure (false,rest)
    | _ => none
  let (r,⟨path,.lend _⟩) :: (d,⟨[],.write⟩) :: tail := tail | none
  guard (r == i && d == j && path.getLast? == some .behind &&
    !path.dropLast.contains .behind && pre == !path.dropLast.isEmpty)
  return (i,⟨[],.copy⟩) :: (j,⟨[],.write⟩) :: tail

/-- Recover the Rattle place only for the corresponding source action. -/
def accessedPlace : Statement → Borrow.Access → Option Place
  | .assign _ (.load p),.copy | .assign _ (.load p),.move
  | .assign _ (.load p),.inspect | .assign _ (.variant_at p),.inspect
  | .assign _ (.address_of p),.lend _ | .assign _ (.address_of p),.share _
  | .store p _,.write => some p
  | _,_ => none

/-- A reloaded header identifies its logical payload only while the
    physical home and its source name are still available. Writes to
    either invalidate the stored link. -/
def State.storedName (q : State) (i : Local) (tail : Path) : Option (Local × Path) := do
  let (a,root,pre) ← match q.links i [] with
    | some (.stored _ _ a (root,pre)) => some (a,root,pre)
    | some (.protectedResult _ _ src) => src
    | _ => none
  guard (q.filled a && (if root == a then q.owner a == a else q.live root))
  return (root,pre ++ tail)

/-- Loading a header from a stored publication can expose its owner's
    payload directly. Derive the name from the checked publication and
    the two projected payloads, even if no named temporary intervenes. -/
def State.graphOwner (q : State) (args : RegisterTypes) (holder i : Local) (path : Path) :
    Option (Local × Local × Path) := do
  let .stored id [] home (owner,pre) ← q.links i [] | none
  let .behind :: tail := path | none
  let suffix ← args.contents holder id
  guard (home == owner && args.contents home 0 == some pre && !pre.isEmpty &&
    !suffix.isEmpty && !(pre ++ tail ++ suffix).contains .behind)
  return (home,owner,pre ++ tail ++ suffix)

/-- A computed array address reads its index before the access to the
    selected place. An internal register already accounted for by its
    defining instruction has no source read of its own. -/
def State.indexReads (q : State) : Place → List Borrow.Places.Event
  | .element_of _ (.copy i) => if q.hidden i then [] else [(i,⟨[],.copy⟩)]
  | .further _ (.copy i) => if q.hidden i || q.copied.contains i then [] else [(i,⟨[],.copy⟩)]
  | _ => []

/-- A projected address can defer the actual access. Rebase the
    declared payload of a live owner onto its copied pointer, keeping
    the index reads, complete suffix and mode. Address formation and
    the consuming instruction still check the index and suffix. -/
def State.payloadAddress (q : State) (args : RegisterTypes) (p : Place)
    (xs : List Borrow.Places.Event) : Option (List Borrow.Places.Event) := do
  let (ptr,.behind :: tail) ← pointerPath (match p with
    | .element_of base _ => base
    | _ => p) | none
  let reads := q.indexReads p
  -- Both operands can be explicit. Consume one copy of the base and
  -- exactly the required index reads, in their source order. A pending
  -- load, move or unrelated read cannot stand in for either operand.
  let base : Borrow.Places.Event := (ptr,⟨[],.copy⟩)
  guard ((reads ++ [base]).isPrefixOf xs || (base :: reads).isPrefixOf xs)
  let (r,⟨path,a⟩) :: rest := xs.drop (reads.length + 1) | none
  -- A reload from a saved pointer can name a component moved into
  -- the next instruction. Check the whole payload suffix before
  -- replacing the source name by the pending physical address.
  if a == .move && reads.isEmpty && q.pending.isEmpty && q.live ptr && !q.hidden ptr &&
      !(p matches .element_of ..) && q.storedName ptr tail == some (r,path) then
    return (ptr,⟨.behind :: tail,a⟩) :: rest
  let i := ptr
  guard (i != r && q.pending.isEmpty &&
    q.live i && !q.hidden i && q.live r && !q.hidden r)
  guard (a matches .copy | .inspect | .move | .write | .lend _ | .share _)
  let ref ← q.alias i
  guard (ref.root == r && ref.offset == 0)
  let pre ← args.contents r 0
  let projected := if p matches .element_of .. then tail ++ [.left] else tail
  guard (!pre.isEmpty && !pre.contains .behind && (pre ++ projected).isPrefixOf path)
  return reads ++ (i,⟨.behind :: path.drop pre.length,a⟩) :: rest

/-- A header loan is bound to the actual receiver. A non-reporting
    call must also consume the receiver and retire that same owner.
    For a reporting call the two effects occur in the successors. -/
def releaseSuffix (owner dst : Local) (path : Path) (xs : List Borrow.Places.Event) : Bool :=
  match xs with
  | (x,⟨[],.write⟩) :: tail =>
    x == dst && owner != dst && match tail with
    | [] => true
    | [(y,⟨[],.move⟩),(out,⟨[],.write⟩),(k,⟨p,.deinit⟩)] =>
      y == dst && owner == k && path == p && owner != out && out != dst
    | _ => false
  | _ => false

/-- A transparent owner can expose a pointer register separately from
    the logical payload. Only a copy of the original base may name its
    payload. The source records both the pointer read and the access at
    the exact suffix, while the machine uses a single dereference. -/
def State.ownerAccess (q : State) (args : RegisterTypes) (stmt : Statement)
    (xs : List Borrow.Places.Event) : Option (List Borrow.Places.Event) := do
  if let .assign _ (.address_of p) := stmt then
    if let some normalized := q.payloadAddress args p xs then return normalized
  -- A load can materialize the entire owner header before its move
  -- through a representation change. The source names field zero
  -- while the payload remains a distinct place under field one.
  if let .assign _ (.intrinsic (.transmute ..) [.copy i]) := stmt then
    let (j,⟨path,.move⟩) :: rest := xs | none
    guard (path == field 0 && args.contents j 0 == some (field 1) &&
      q.pending.lookup i == some (j,[]) && q.filled j && q.owner j == j &&
      q.live i && !q.hidden i)
    return (j,⟨[],.move⟩) :: rest
  -- A by-value owner is represented by its allocation pointer. A
  -- header move and immediate retirement pass that pointer alone.
  if let .assign _ (.operand (.copy i)) := stmt then
    let (j,⟨pre,.move⟩) :: (k,⟨[],.deinit⟩) :: rest := xs | none
    guard (i == j && i == k && pre == field 0 && args.contents i 0 == some (field 1))
    guard (q.original i && q.live i && !q.hidden i && q.pending.isEmpty)
    return (i,⟨[],.move⟩) :: rest
  -- A consuming call can receive the exclusive header loan.
  -- For a reporting call the argument move and retirement are
  -- checked separately on both outgoing edges.
  if let .assign dst (.address_of p) := stmt then
    if let (i,⟨pre,.lend key⟩) :: rest := xs then
      let (home,.behind :: path) ← pointerPath p | none
      if path.isEmpty then
        guard ((p matches .deref _ .non_null) && args.contents i 0 == some (field 1))
      guard (pre == path ++ field 0 && !path.contains .behind && releaseSuffix i dst path rest)
      guard (q.filled home && q.owner home == i && q.pending.isEmpty)
      return (i,⟨path,.lend key⟩) :: rest
  let (i,⟨[],.copy⟩) :: (r,⟨path,a⟩) :: rest := xs | none
  let p ← accessedPlace stmt a
  let (j,.behind :: tail) ← pointerPath p | none
  guard (q.live i && !q.hidden i && (q.pending.lookup i).isNone)
  if let some (.inspected base owner payload) := q.links j [] then
    guard (stmt matches .assign _ (.address_of _))
    guard (r == owner && path == payload ++ tail && q.live j && !q.hidden j &&
      (q.pending.lookup j).isNone)
    if i == j then
      guard (q.live owner && !q.hidden owner &&
        registerInspection args owner == some (base,owner,payload))
    else if base == i then
      let ref ← q.alias i
      guard (q.live r && ref.root == r && ref.offset == 0)
    else
      let .stored _ _ home (name,pre) ← q.links i [] | none
      guard (base == owner && home == owner && name == owner && q.filled home &&
        q.owner home == home && pre.isPrefixOf payload && args.contents home 0 == some pre)
    return (j,⟨.behind :: tail,a⟩) :: rest
  -- An inspected graph edge may be reached through the same stored
  -- owner. Check both the retained home and its exact published prefix.
  if let some (.graph _ _ (some (home,owner,payload))) := q.links j [] then
    let pre ← args.contents owner 0
    guard (q.live j && !q.hidden j && q.pending.isEmpty && home == owner &&
      !pre.isEmpty && pre.isPrefixOf payload && !payload.contains .behind &&
      q.filled home && q.owner home == owner && r == owner)
    if i != j then
      let .stored _ [] base (root,stored) ← q.links i [] | none
      guard (home == base && root == owner && stored == pre)
    if path == payload ++ tail then return (r,⟨path,a⟩) :: rest
    guard (path == payload ++ tail ++ field 0)
    match stmt,a with
    | .assign _ (.load _),.inspect => return (r,⟨path,a⟩) :: rest
    | .assign dst (.address_of _),.lend _ =>
      guard (releaseSuffix r dst (payload ++ tail) rest)
      return (r,⟨payload ++ tail,a⟩) :: rest
    | _,_ => none
  if let some (.captured holder key (some (home,owner,payload))) := q.links j [] then
    -- The source also reads the enclosing allocation pointer. Require
    -- the same publication and still-filled home as the inner load.
    let .stored id [] base (root,pre) ← q.links i [] | none
    let suffix ← args.contents holder key
    guard (q.live j && !q.hidden j && q.pending.isEmpty && home == owner && home == base &&
      root == owner && id == key && !suffix.isEmpty && pre.isPrefixOf payload &&
      suffix.isSuffixOf payload && !payload.contains .behind && args.contents owner 0 == some pre &&
      q.filled home && q.owner home == owner && r == owner &&
      q.contents args j holder key (.behind :: tail) == (r,path))
    if stmt matches .assign _ (.address_of _) then
      return (j,⟨.behind :: tail,a⟩) :: rest
    return (r,⟨path,a⟩) :: rest
  guard (i == j)
  if let some src := q.storedName j tail then
    -- A tag read can carry a metadata suffix. The actual tag
    -- instruction verifies its length against the variant layout.
    if a == .inspect && (stmt matches .assign _ (.variant_at _)) then
      guard (src.1 == r && src.2.isPrefixOf path && (path.drop src.2.length).all (· == .right))
      return (r,⟨path,a⟩) :: rest
    if src != (r,path) then
      guard (src.1 == r && src.2 ++ field 0 == path)
      match stmt,a with
      | .assign _ (.load _),.inspect => pure ()
      | .assign dst (.address_of _),.lend _ =>
        guard (q.pending.isEmpty && !src.2.contains .behind && releaseSuffix r dst src.2 rest)
      | _,_ => none
    -- Reads and writes check the published name and their own permissions.
    -- Address formation checks the physical pointer and the same suffix.
    match stmt with
    | .assign _ (.load _) | .store .. | .assign _ (.variant_at _) => return (r,⟨path,a⟩) :: rest
    | .assign _ (.address_of _) => return (j,⟨.behind :: tail,a⟩) :: rest
    | _ => none
  let ref ← q.alias i
  -- A move to another holder can preserve the original allocation
  -- as the base of both addresses. Require byte-for-byte agreement.
  guard (ref.offset == 0 && q.live r &&
    (ref.root == r || (q.alias r).any fun source =>
      source.root == ref.root && source.offset == ref.offset))
  -- Two simultaneously live copies of the same address can both
  -- name the dereference. Do not identify different displacements.
  if (a == .copy || a == .inspect) && path == .behind :: tail && !q.hidden r &&
      (q.pending.lookup r).isNone &&
      (q.alias r).any (fun source => source.root == ref.root && source.offset == ref.offset) then
    return (i,⟨.behind :: tail,a⟩) :: rest
  let pre ← args.contents r 0
  let suffix := match stmt,a with
    | .assign _ (.load _),.inspect => tail ++ field 0
    | _,_ => tail
  guard (!pre.isEmpty && !pre.contains .behind && path == pre ++ suffix)
  return (i,⟨.behind :: suffix,a⟩) :: rest

/-- Retain the discriminant's metadata path when changing the name
    of a pointer. The tag rule checks its length against the actual
    variant count. Ordinary reads still need the exact suffix. -/
def accessSuffix (stmt : Statement) (action : Borrow.Access) (projected suffix : Path) :=
  projected == suffix || (action == .inspect && (stmt matches .assign _ (.variant_at _)) &&
    projected.isPrefixOf suffix && (suffix.drop projected.length).all (· == .right))

/-- A copied owner can still name the input payload if its original
    register is unchanged. The protected-access check distinguishes
    a unique holder from two pointers into the same nested region. -/
def State.holderPath (q : State) (contents : Local → Nat → Option Path) (stmt : Statement)
    (xs : List Borrow.Places.Event) :
    Option (Local × Local × Borrow.Access × List Borrow.Places.Event) := do
  let (i,⟨[],.copy⟩) :: (r,⟨path,a⟩) :: rest := xs | none
  let p ← match stmt,a with
    | .assign _ (.load p),.lend _ | .assign _ (.load p),.share _ => some p
    | _,_ => accessedPlace stmt a
  let (j,.behind :: tail) ← pointerPath p | none
  let .captured owner holder ← q.links j [] | none
  guard (i == j && owner == r && q.live i && !q.hidden i && q.pending.isEmpty &&
    q.live r && q.original r && !q.hidden r && q.links r [] == some (.captured owner holder))
  let pre ← contents r 0
  guard (!pre.isEmpty && !pre.contains .behind)
  if path == pre ++ tail then return (owner,holder,a,(i,⟨.behind :: tail,a⟩) :: rest)
  guard ((stmt matches .assign _ (.load _)) && (a matches .lend _ | .share _) &&
    path == pre ++ tail ++ [.behind])
  return (owner,holder,a,(i,⟨.behind :: (tail ++ [.behind]),a⟩) :: rest)

/-- A copied input pointer can be the base of a protected owner.
    Use its actual register for the event. The holder key must occur
    in both links, independently of the register numbers. Forming an
    address preserves the loan kind. It never grants write access. -/
def State.protectedPath (q : State) (contents : Local → Nat → Option Path) (stmt : Statement)
    (xs : List Borrow.Places.Event) :
    Option (Local × Local × Borrow.Access × List Borrow.Places.Event) := do
  if let some route := q.holderPath contents stmt xs then return route
  let (r,⟨.behind :: path,a⟩) :: rest := xs | none
  let p ← accessedPlace stmt a
  let (j,.behind :: tail) ← pointerPath p | none
  let .captured input holder ← q.links r [] | none
  let .captured key d ← q.links j [] | none
  guard (j != r && holder == key && d == 0)
  let .behind :: pre ← contents r 0 | none
  guard (!pre.isEmpty && !pre.contains .behind && pre.isPrefixOf path &&
    accessSuffix stmt a tail (path.drop pre.length) && q.live r && !q.hidden r && q.live j && !q.hidden j && q.pending.isEmpty)
  return (input,holder,a,(j,⟨.behind :: path.drop pre.length,a⟩) :: rest)

/-- The projection and live links determine the path. The actual
    holder must separately grant the access at this instantiation. -/
def State.protectedAccess (q : State) (args : RegisterTypes) (stmt : Statement)
    (xs : List Borrow.Places.Event) : Option (List Borrow.Places.Event) := do
  let (input,holder,a,events) ← q.protectedPath args.contents stmt xs
  let (cap,_) ← args.nested holder 0
  guard (args.roots.contains holder && (args.nested input holder).isNone &&
    (args.children holder 0).isNone && (a != .write || cap))
  return events

def componentPath (trail : Trail) : Path :=
  trail.flatMap fun (k,j) => List.replicate k Rattle.Typing.Side.right ++ field j

/-- A spill can be overwritten while a temporary retains an earlier
    pointer. Only a current field equality can relate that pointer to
    the logical owner. Check every stack home of the parameter. -/
def State.holdsOwner (q : State) (homes : List Local) (i r : Local) (pre : Path) : Bool :=
  q.original i && q.live i && homes.all fun home =>
    if q.owner home != i then true else
    q.filled home && match q.memory.entry home with
      | .saved fields _ => fields.any fun (trail,ref) =>
        componentPath trail == pre && decide (ref = .captured i r)
      | _ => false

/-- Follow transparent owner headers at offset zero. Each edge must
    identify the next holder in the same argument and extend the path
    by exactly the declared payload. -/
def ownerChain (holder : Local → Option (Path × Path)) (child : Local → Option Local)
    (target : Local) : Nat → Local → Path → Bool
  | 0,_,_ => false
  | fuel+1,r,path => Id.run do
    let some (pre,inner) := holder r | return false
    unless pre == path do return false
    if r == target then return true
    let some next := child r | return false
    return ownerChain holder child target fuel next (pre ++ inner)

/-- A raw base read must name the original holder. A captured
    descendant is usable only through the corresponding chain. -/
def State.ownerBase (q : State) (args : RegisterTypes) (homes : List Local)
    (ptr owner holder : Local) : Bool := Id.run do
  let some (.captured a root) := q.links ptr [] | return false
  let some (i,[],inner) := args.owners.lookup root | return false
  -- The chain depends only on holder metadata, even before specializing
  -- the frame's field types and call signatures.
  let atHolder := fun r => do
    let (j,pre,payload) ← args.owners.lookup r
    -- Intermediate headers are edges between holders. A terminal
    -- holder may itself supply a whole protected value.
    guard (j == owner && args.roots.contains r &&
      (r == holder || (args.nested j r).isNone))
    return (pre,payload)
  let child := fun r => do
    let (j,next) ← args.children r 0
    guard (j == owner)
    return next
  return a == owner && i == owner && args.contents i 0 == some inner &&
    q.holdsOwner homes i root [] && q.links i [] == some (.captured i root) &&
    q.live ptr && !q.hidden ptr && !q.hidden i &&
    ownerChain atHolder child holder args.roots.length root []

/-- A reloaded header can name a moved owner. Use the recorded
    holder and slot together. A bare alias cannot supply this name. -/
def State.componentPrefix (q : State) (args : RegisterTypes) (homes : List Local)
    (ptr : Option Local) (i a r : Local) (site : Option (Local × Local × Path)) : Option Path := do
  let (owner,pre,inner) ← args.owners.lookup r
  guard (owner == a && args.roots.contains r && !inner.isEmpty && !inner.contains .behind)
  if let some (home,name,payload) := site then
    -- Nested loads use the separate provider path. Only a label
    -- originating at a component reload can supply a moved name.
    guard ((args.contents a r).isNone && !pre.isEmpty && i == name && i != owner &&
      homes.contains home && q.filled home && inner.isSuffixOf payload)
    if let some idx := ptr then
      -- A later use can repeat the index read. Its current value
      -- must select exactly the same component of the live base.
      let .number _ k ← q.links idx [] | none
      guard (k ≤ payload.length && q.live idx && !q.hidden idx &&
        (.behind :: .left :: field k).isPrefixOf (payload.take (payload.length - inner.length)))
    if name == home then
      guard (q.owner home == name && !payload.contains .behind)
    else
      guard (q.live name && !q.hidden name && payload.head? == some .behind &&
        !payload.tail.contains .behind && (q.alias name).any (·.root == home))
    return payload
  guard (i == owner && !pre.contains .behind)
  if let some base := ptr then
    guard (q.ownerBase args homes base owner r)
  else
    guard (q.holdsOwner homes i r pre && !pre.isEmpty &&
      !args.owners.any fun (other,root,p,child) =>
        other != r && root == i && (p ++ child).isPrefixOf pre)
  return pre ++ inner

/-- Use one holder for a contiguous run of element moves. Stop at
    the first different owner, action or pointer crossing. A window
    read still has to establish the first index, count and stride and
    match the complete ordered list of source elements. -/
def ownedMoves (i j : Local) (pre : Path) :
    List Borrow.Places.Event → List Borrow.Places.Event
  | [] => []
  | e :: es =>
    let rest := e.2.path.drop pre.length
    if e.1 == i && e.2.action == .move && pre.isPrefixOf e.2.path &&
        rest.head? == some .left && !rest.contains .behind then
      (j,⟨.behind :: rest,.move⟩) :: ownedMoves i j pre es
    else e :: es

/-- A by-value owner may be used through its header or a projection
    computed from it. Preserve index reads and the entire remaining
    suffix. The eventual load, borrow or store must consume the event.
    Only a transfer immediately followed by retirement can pass the
    header itself to a release call. -/
def State.componentAccess (q : State) (args : RegisterTypes) (homes : List Local) (stmt : Statement)
    (xs : List Borrow.Places.Event) : Option (List Borrow.Places.Event) := do
  guard (!args.owners.isEmpty && q.pending.isEmpty)
  let reads := match stmt with
    | .assign _ (.address_of p) => q.indexReads p
    | _ => []
  let (ptr,events) ← if reads.isPrefixOf xs then
      match xs.drop reads.length with
      | (p,⟨[],.copy⟩) :: es => some (some p,es)
      | es => some (none,es)
    else do
      let (p,⟨[],.copy⟩) :: es := xs | none
      guard (reads.isPrefixOf es)
      pure (some p,es.drop reads.length)
  let (i,⟨path,action⟩) :: rest := events | none
  let place ← match stmt,action with
    | .assign _ (.address_of p),.copy | .assign _ (.address_of p),.move
    | .assign _ (.address_of p),.inspect | .assign _ (.address_of p),.write => some p
    | _,_ => accessedPlace stmt action
  let (j,.behind :: tail) ← pointerPath (match place with
    | .element_of base _ => base
    | _ => place) | none
  if let some (.captured a r site) := q.links j [] then
    let pre ← q.componentPrefix args homes ptr i a r site
    guard (q.live j && !q.hidden j && pre.isPrefixOf path)
    let suffix := path.drop pre.length
    guard (!suffix.contains .behind)
    if stmt matches .assign _ (.address_of _) then
      let projected := if place matches .element_of .. then tail ++ [.left] else tail
      guard (projected.isPrefixOf suffix)
    else
      guard (accessSuffix stmt action tail suffix || (action == .inspect && (stmt matches .assign _ (.load _)) &&
        suffix == tail ++ field 0))
    let next := if action == .move && (stmt matches .assign _ (.address_of _)) then
        ownedMoves i j pre rest else rest
    return reads ++ (j,⟨.behind :: suffix,action⟩) :: next
  guard (reads.isEmpty && (stmt matches .assign _ (.load _)))
  guard ptr.isNone
  let (k,⟨[],.deinit⟩) :: rest := rest | none
  guard (action == .move && (stmt matches .assign _ (.load _)) && i == k &&
    q.filled j && q.owner j == i && !tail.isEmpty && path == tail ++ field 0)
  guard (args.roots.any fun r =>
    (args.owners.lookup r).any fun (a,pre,_) => a == i && pre == tail && q.holdsOwner homes i r pre)
  return (i,⟨tail,.move⟩) :: rest

/-- A reference can name a stack place through a raw copy of its
    address. Match the address read and the subsequent access together.
    The instruction still proves the actual location, type and access. -/
def State.homeAccess (q : State) (homes : List Local) (stmt : Statement)
    (xs : List Borrow.Places.Event) : Option (List Borrow.Places.Event) := do
  let (i,⟨[],.copy⟩) :: (owner,⟨path,action⟩) :: tail := xs | none
  let p ← accessedPlace stmt action
  let (j,.behind :: sub) ← pointerPath p | none
  let ref ← q.alias i
  guard (i == j && q.live i && !q.hidden i && (q.pending.lookup i).isNone &&
    homes.contains ref.root && q.filled ref.root && q.owner ref.root == owner &&
    ref.offset == 0 && (ref.place matches .deref ..) && path == sub)
  return (i,⟨.behind :: sub,action⟩) :: tail

/-- The value representation of a homogeneous union can be its member
    itself. Contract the canonical field only at that exact stack home
    and physical projection. Preserve every pointer crossing. -/
def State.memberAccess (q : State) (args : RegisterTypes) (homes : List Local)
    (stmt : Statement) (xs : List Borrow.Places.Event) : Option (List Borrow.Places.Event) := do
  guard (!args.memberHomes.isEmpty)
  let (i,⟨path,action⟩) :: tail := xs | none
  let p ← accessedPlace stmt action
  let (a,.behind :: sub) ← pointerPath p | none
  guard (a == i && args.memberHomes.contains a && homes.contains a &&
    q.filled a && q.owner a == a && (q.pending.lookup a).isNone &&
    path == field 0 ++ sub && !sub.contains .behind)
  return (i,⟨sub,action⟩) :: tail

def State.viaOwner (q : State) (args : RegisterTypes) (stmt : Statement)
    (xs : List Borrow.Places.Event) (homes : List Local := []) :=
  q.productRead stmt xs <|> q.ownerAccess args stmt xs <|> q.protectedAccess args stmt xs <|>
    q.componentAccess args homes stmt xs <|> q.homeAccess homes stmt xs <|>
    q.memberAccess args homes stmt xs

/-- The payload of a published cell can have a source
    name under its pointer. Only that pointer can use this name.
    A pending address retains the name until its eventual access. -/
def State.publishedPath (q : State) (args : RegisterTypes) (i : Local) (path : Path) : Path :=
  match args.contents i 0,path with
  | some pre,.behind :: tail =>
    match q.links i [] with
    | some (.returned id _ []) =>
      if !pre.isEmpty && !pre.contains .behind &&
          (args.returns ⟨id,[]⟩ matches .readable .. | .refined _ _ [] | .graph _ _ [])
      then pre ++ tail else path
    | _ => path
  | _,_ => path

/-- A direct dereference of a reloaded pointer reads the payload
    under the owner. Any subsequent home write removes this link. -/
def State.publishedName (q : State) (args : RegisterTypes) (i name : Local) (path : Path) :=
  match q.links i [],path with
  | some (.protectedResult _ _ (some _)),.behind :: tail
  | some (.stored ..),.behind :: tail =>
    if i == name then (q.storedName i tail).getD (name,path) else (name,path)
  | _,_ => (name,q.publishedPath args name path)

def State.graphName (q : State) (args : RegisterTypes) (name : Local) (path : Path) : Local × Path :=
  let stored := match path with
    | .behind :: tail => q.storedName name tail
    | _ => none
  (stored <|> q.inspectedName name path).getD (name,q.publishedPath args name path)

def State.canBorrow (q : State) (p : Place) (i : Local) (path : Path) : Bool :=
  match q.pending with
  | [] => true
  | [(y,_,_)] => (pointerPath p).any fun (x,suffix) =>
      y == x && q.projectPointer x suffix == some (i,path)
  | _ => false

def numberLink : Results → Option Link
  | some [.int k (.pos n)] => some (.number k n)
  | _ => none

/-- A singleton prediction fixes the whole aggregate. Projections
    must still select the actual variant and a present field. -/
def exactAggregate : Results → Option Value
  | some [v@(.aggregate ..)] => some v
  | _ => none

def resultObservation (options : Results) : Aliases
  | [] => numberLink options
  | path => (exactAggregate options).bind fun v => (follow (some v) path).map Link.literal

def State.note (q : State) (x : Local) (options : Results) :=
  {q with
    possible := fun i => if i = x then options else q.possible i
    links := fun i path =>
      if i = x then q.links i path <|> resultObservation options path else q.links i path}

/-- Import only a fact proved by this result or read. A function link
    replaces the origin at the root, keeping the ordinary copy, overwrite
    and join checks for function pointers. -/
def State.learn (q : State) (x : Local) (fact : Option ValueFact) (options : Results) : State :=
  let values := match fact with
    | some (.exactValue v) => some [v]
    | _ => options
  let after := q.note x values
  {after with links := match fact with
    | some (.functions ids) => (after.record x [] (.functions ids)).links
    | some .nonzero => (after.record x [] .nonzero).links
    | some (.atMost k n) => (after.record x [] (.upper k n)).links
    | _ => after.links}

/-- A field keeps the finite values obtained from its constructor.
    Select by both variant and field before narrowing the domain. -/
def State.projectedValues (q : State) (i k j : Local) : Results :=
  (q.possible i).map fun vs => vs.filterMap fun v => follow (some v) [(k,j)]

/-- The parent link and the finite domain are independent information.
    A write to the parent invalidates the link, while an already copied
    field keeps its own value. -/
def State.extract (q : State) (i j x : Local) (k : Nat := 0)
    (xs : List Borrow.Places.Event := []) (remember := false) (array := false) : State :=
  let out := q.rawExtract i j x k xs array
  let out := if remember ∧ i ≠ x then out.record x [] (.same i [(k,j)]) else out
  out.note x (q.projectedValues i k j)

def State.knows (q : State) (l : Locals) :=
  ∀ i vs, q.possible i = some vs → q.live i = true ∧ ∃ v ∈ vs, l i = some v

/-- The difference is a natural number. The equality excludes both
    underflow and changes to the source since the computation. -/
def AtDistance (kind : IntTy) (delta : Distance) (value source : Option Value) :=
  ∃ n d, value = some (.int kind (.pos n)) ∧ source = some (.int kind (.pos (n+d))) ∧ delta.contains d

/-- In addition to finite register domains, a component can retain a
    known integer through construction, extraction and control transfer. -/
structure State.Facts (q : State) (l : Locals) : Prop where
  known : q.knows l
  number : ∀ i path k n, q.links i path = some (.number k n) →
    follow (l i) path = some (.int k (.pos n))
  nonzero : ∀ i path, (q.links i path).any Link.nonNull = true →
    ∃ p, follow (l i) path = some (.ptr p) ∧ p.address ≠ 0
  function : ∀ i ids, q.links i [] = some (.functions ids) →
    ∃ id ∈ ids, (l i).bind as_callee = some ⟨id,[]⟩
  selected : ∀ i bits, q.links i [] = some (.variant bits) →
    ∃ c k fs, l i = some (.aggregate c k fs) ∧ to_bits .u32 (.pos k) = bits
  lower : ∀ i path k m, q.links i path = some (.lower k m) →
    ∃ n, m ≤ n ∧ follow (l i) path = some (.int k (.pos n))
  upper : ∀ i path k m, q.links i path = some (.upper k m) →
    ∃ n, n ≤ m ∧ follow (l i) path = some (.int k (.pos n))
  excluded : ∀ i path vs, q.links i path = some (.excludes vs) →
    ∀ v ∈ vs, follow (l i) path ≠ some v
  same : ∀ i path a trail, q.links i path = some (.same a trail) → q.live a →
    follow (l i) path = follow (l a) trail
  distance : ∀ i path a trail k d, q.links i path = some (.distance a trail k d) → q.live a →
    AtDistance k d (follow (l i) path) (follow (l a) trail)

/-- A component supplies a natural length bound to both the indexed
    read and the allocation check, independently of how it was proved. -/
def State.atLeast (q : State) (i : Local) (path : Trail) (k : IntTy) (m : Nat) :=
  ∀ l, q.Facts l → ∃ n : Nat, m ≤ n ∧ follow (l i) path = some (.int k (.pos n))

/-- The key identifies one protected value, even across different
    loads or copies. Weaker links to a derived region cannot be used. -/
def State.Agreement (q : State) (l : Locals) : Prop :=
  ∀ i j a, q.links i [] = some (.parameter a true) →
    q.links j [] = some (.parameter a true) → l i = l j

def State.takes (q : State) (x : Local) (b : Bool) : Prop :=
  match q.possible x with
  | some vs => b ∈ vs.filterMap as_bool
  | none => True

instance {q : State} {x : Local} {b : Bool} : Decidable (q.takes x b) := by
  unfold State.takes
  split <;> infer_instance

def State.testSite (q : State) (x : Local) : Local × Trail :=
  match q.links x [] with
  | some (.same i path) => (i,path)
  | _ => (x,[])

def State.agrees (q : State) (x : Local) (v : Value) : Bool :=
  let (i,path) := q.testSite x
  match q.links i path with
  | some (.literal w) => decide (v = w)
  | some (.excludes vs) => vs.all fun w => decide (v ≠ w)
  | _ => true

/-- Check a conditional against the possible values of its operand.
    The operand judgment separately validates the scalar encoding. -/
def State.allowsBool (q : State) (op : Operand) (b : Bool) : Prop :=
  match op with
  | .copy i => q.takes i b ∧ q.agrees i (.bool b) = true
  | .constant .bool bits => eqb bits 1 = b
  | .constant .. => True

instance {q : State} {op : Operand} {b : Bool} : Decidable (q.allowsBool op b) := by
  unfold State.allowsBool
  split <;> infer_instance

/-- A copied or extracted value can keep an exact value at its
    original site even when the register has lost its finite domain.
    Intersect independently established facts before enumerating arms. -/
def State.switchDomain (q : State) (x : Local) : Results :=
  match q.possible x with
  | some vs => some (vs.filter (q.agrees x))
  | none =>
    let (i,path) := q.testSite x
    match q.links i path with
    | some (.literal w) => some [w]
    | _ => none

def State.selects (q : State) (x : Local) (k : Nat) :=
  match q.switchDomain x with
  | some vs => k ∈ vs.filterMap as_bits
  | none => True

def indices (n : Nat) := (List.range n).map fun k => Value.int .u32 (.pos k)

def tagValues (n : Nat) : Option Nat → List Value
  | none => indices n
  | some k => [.int .u32 (.pos k)]

/-- Refine the home and the observed register together. Each index is
    checked on its own continuation, including casts and copies. -/
def State.observeTag (q : State) (a x k : Local) (trail : Trail := []) : State :=
  { (q.prepare x).note x (some [.int .u32 (.pos k)]) with
    memory := q.memory.update a ((q.memory.entry a).observe trail k) }

/-- Reusing storage invalidates both its decoded contents and local
    aliases that depend on them. The address used for the reset is
    compiler scratch. The slot cannot be read again until filled. -/
def State.vacate (q : State) (a x : Local) :=
  {(q.prepare x).forgetHome a with filled := fun j => j != a && q.filled j}

def State.store (q : State) (a : Local) :=
  {q.forgetHome a with filled := enable q.filled a}

end Rust.Storage.Linear
