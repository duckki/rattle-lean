-- Local: Specialize borrow paths using checked drop flags and discriminants.
module

public import Rust.Translation.Projection.Routes
public import Rust.Translation.Projection.Extract
public import Rust.Translation.Emit.Storage

@[expose] public section
namespace Rust.Translation.Flags

open Miri.MIR Rust.Borrow.Places Rust.Borrow.Flow

-- One ternary digit per selected MIR local. Zero is unknown, one is
-- false and two is true. The entry state has no known flags.
def code : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

def decode (n : Nat) : Option Bool :=
  match n % 3 with
  | 1 => some false
  | 2 => some true
  | _ => none

def lookup (s i : Nat) : List Nat → Option Bool
  | [] => none
  | x :: xs => if x = i then decode s else lookup (s / 3) i xs

-- A plain assignment to a different local preserves a flag unless
-- it consumes it. Forget the fact on indirect writes and opaque actions.
def keeps (i : Nat) : Operand → Bool
  | .Move p => p.localId != i
  | _ => true

def step (i : Nat) (v : Option Bool) (st : Statement) : Option Bool :=
  match st.kind with
  | .Assign ⟨j,#[]⟩ rhs =>
      if j = i then
        match rhs with
        | .Use (.Constant ⟨_,_,.Val (.Scalar (.Int n 1)) _⟩) _ =>
            if n < 2 then some (n == 1) else none
        | _ => none
      else
        match rhs with
        | .Use op _ => if keeps i op then v else none
        | .Aggregate _ args => if args.all (keeps i) then v else none
        | _ => none
  | .StorageLive j | .StorageDead j => if i = j then none else v
  | .Nop => v
  | _ => none

-- A private Boolean can only be copied, assigned or have its storage
-- reset. Check the entire body, including diagnostic operands and the
-- destinations of edge-specific writes, before preserving it across calls.
def isolated (src : MIR.Function) (i : Nat) : Bool :=
  let allowed := fun (use : Projection.PlaceUse) =>
    !use.mentions i || match use with
    | .copy ⟨_,#[]⟩ | .write ⟨_,#[]⟩ | .storageLive _ | .storageDead _ => true
    | _ => false
  i != 0 && src.body.locals[i]?.bind (src.types[·]?) == some .bool &&
    !Storage.mayExpose src.body i && src.body.basicBlocks.all fun b =>
      b.statements.all (fun st => (Projection.statementSite st.kind).uses.all allowed) &&
      let t := Projection.terminatorSite b.terminator.kind
      t.uses.all allowed && t.diagnosticUses.all allowed &&
      match b.terminator.kind with
      | .Call _ _ p .. => !(Projection.PlaceUse.write p).mentions i
      | .InlineAsm .. | .Yield .. => false
      | _ => true

def candidates (src : MIR.Function) : List Nat :=
  let tests := src.body.basicBlocks.toList.filterMap fun b =>
    match b.terminator.kind with
    | .SwitchInt (.Copy ⟨i,#[]⟩) _ => some i
    | _ => none
  tests.eraseDups.filter fun i => isolated src i && src.body.basicBlocks.any fun b =>
    b.statements.any (fun st => (step i none st).isSome)

def advance (privateFlag : Bool) (i : Nat) (v : Option Bool) (st : Statement) : Option Bool :=
  if privateFlag && !(Projection.statementSite st.kind).uses.any (fun use =>
    match use with
    | .write p => p.localId == i
    | .storageLive j | .storageDead j => j == i
    | _ => false) then v
  else step i v st

def update (privateFlags : Bool) (b : BasicBlock) (s : Nat) : List Nat → Nat
  | [] => 0
  | i :: is => code (b.statements.foldl (advance privateFlags i) (decode s)) + 3 * update privateFlags b (s / 3) is

-- Never prune an edge at an unknown switch. Retain across calls and
-- auxiliary edge blocks only facts proved private by the syntactic check.
def transfer (privateFlags : Bool) (src : MIR.Function) (flags : List Nat) (s bb : Nat) (next : List Nat)
    : Nat × List Nat :=
  Id.run do
    let some b := src.body.basicBlocks[bb]? | return (if privateFlags then s else 0,next)
    let state := update privateFlags b s flags
    match b.terminator.kind with
    | .Goto .. => return (state,next)
    | .SwitchInt (.Copy ⟨i,#[]⟩) arms =>
        let some v := lookup state i flags | return (state,next)
        unless src.body.locals[i]?.bind (src.types[·]?) == some .bool do
          return (state,next)
        let target :=
          (arms.cases.findSome?
            fun (.Case n j) =>
              if n = v.toNat then some j else none).getD
            arms.otherwise
        return (state,if target ∈ next then [target] else next)
    | _ => return (if privateFlags then state else 0,next)

-- A copy of a reachable row retains all events and reference routes.
-- Only its successors may depend on the known flag values.
def projectRows (privateFlags : Bool) (mir : MIR.Function) (flags : List Nat) (width : Nat)
    (raw : Graph Event) (i : Nat)
    : Option (List Event × List Nat) := do
  let (xs,next) ← raw (i % width)
  guard (next.all (· < width))
  let (s,js) := transfer privateFlags mir flags (i / width) (i % width) next
  return (xs,js.map fun j => j + s * width)

def rows := projectRows false

namespace Tags

/-- Split a repeated discriminant test on a two-way sum. The dispatcher
    proof checks the actual tag count and all tag-dependent transfers. -/
def binary (src : MIR.Function) (i : Nat) :=
  match src.body.locals[i]?.bind (src.types[·]?) with
  | some (.aggregate .result _) | some (.aggregate .option _)
  | some (.aggregate (.adt _ [_,_]) _) => true
  | _ => false

def selector (b : BasicBlock) : Option (Nat × Nat × Nat) := do
  let .SwitchInt op arms := b.terminator.kind | none
  let test ← match op with
    | .Copy ⟨x,#[]⟩ | .Move ⟨x,#[]⟩ => some x
    | _ => none
  let stmt ← b.statements.back?
  let .Assign ⟨j,#[]⟩ (.Discriminant ⟨i,#[]⟩) := stmt.kind | none
  guard (j == test)
  let branch := fun (k : Nat) =>
    (arms.cases.findSome? fun (.Case n dst) => if n == k then some dst else none).getD arms.otherwise
  guard (branch 0 != branch 1)
  return (i,branch 0,branch 1)

/-- A whole constructor immediately before a jump can establish the
    discriminant just as a prior test can. The dispatcher must prove
    the tag in the emitted Rattle home at the target of that jump. -/
def constructor (b : BasicBlock) (i : Nat) : Option Bool := do
  let .Goto .. := b.terminator.kind | none
  let st ← b.statements.back?
  let .Assign ⟨dst,#[]⟩ (.Aggregate (.Adt _ k _ _ none) _) := st.kind | none
  guard (dst == i && k < 2)
  return k == 1

def candidates (src : MIR.Function) : List Nat :=
  let ids := src.body.basicBlocks.toList.filterMap fun b => (selector b).map Prod.fst
  ids.eraseDups.filter fun i => binary src i &&
    (ids.count i > 1 || src.body.basicBlocks.any (fun b => (constructor b i).isSome))

def encode (pins : Nat → Option Bool) : List Nat → Nat
  | [] => 0
  | i :: is => Flags.code (pins i) + 3 * encode pins is

/-- Mark just the final discriminant read, keeping every earlier
    inspection of the same source unchanged. -/
def mark (a : Nat) (xs : List Event) : List Event :=
  match xs.reverse with
  | use :: write@(j,⟨[],.write⟩) :: (k,⟨[],.inspect⟩) :: earlier =>
    if k == a && use.1 == j && use.2.path.isEmpty &&
        (use.2.action == .move || use.2.action == .copy) then
      earlier.reverse ++ [(k,⟨[.right,.right],.inspect⟩),write,use]
    else xs
  | _ => xs

/-- A write, storage reset or new exclusive access forgets the previous
    observation. Only a matching whole write at the end of a constructor
    block proposes a new tag. Unknown tests keep all successors. -/
def track (mixed : Bool) (m : MIR.Function) (tags : List Nat) (width : Nat)
    (raw : Graph Event) (i : Nat) : Option (List Event × List Nat) := do
  let (xs,next) ← raw (i % width)
  guard (next.all (· < width))
  -- Private Booleans and tag observations share one base-three index.
  -- Retain Boolean facts only when every non-tag entry is isolated.
  let (pins,next) := if mixed then transfer true m tags (i / width) (i % width) next else (0,next)
  let value := fun j =>
    if mixed && !binary m j then lookup pins j tags else
    let a := MIR.logicalLocal m.body.argumentCount j
    if xs.any (fun (k,u) => k == a && match u.action with
          | .write | .deinit | .lend _ => true
          | _ => false) then
      if xs.getLast? == some (a,⟨[],.write⟩) then
        m.body.basicBlocks[i % width]?.bind (constructor · j)
      else none
    else Flags.lookup (i / width) j tags
  if let some (reg,l,r) := m.body.basicBlocks[i % width]?.bind selector then
    -- A constructor in this block may already have resolved the
    -- switch. Carry its selected tag to that successor unchanged.
    let both := next.contains l && next.contains r
    if tags.contains reg && (!mixed || binary m reg) && (both || next == [l] || next == [r]) then
      let a := MIR.logicalLocal m.body.argumentCount reg
      let choices := match value reg with
        | none => next
        | some t => if both then next.filter (· == if t then r else l) else next
      return (mark a xs,choices.map fun b =>
        let selected := if b == l then some false else if b == r then some true else none
        b + width * encode (fun k => if k == reg then selected else value k) tags)
  return (xs,next.map (· + width * encode value tags))

def rows := track false

end Tags

/-- Projection hints for Boolean fields. Number each tested slot by
    its first switch block, beyond the range of real local indices.
    The code for a row uses the same ternary digits as local flags. -/
def fieldSlot (m : MIR.Function) (p : Place) : Option Slot := do
  guard (p.projection.any (· matches .Field ..) &&
    p.projection.all (· matches .Deref | .Downcast .. | .Field ..))
  let t ← Projection.callOperandType m (.Copy p)
  guard (m.types[t]? == some .bool)
  slotOf m p

/-- Field keys follow the locals, in three ranges indexed by test
    block. The latter two propose excluding one Boolean on entry.
    Each proposed edge still needs a Rattle dispatcher proof. -/
def excluding (m : MIR.Function) (key : Nat) (bit : Bool) :=
  key + (if bit then 1 else 2) * m.body.basicBlocks.size

def exclusion (m : MIR.Function) (key : Nat) : Option Bool :=
  let first := m.body.locals.size
  if key < excluding m first true then none
  else if key < excluding m first false then some true
  else if key < first + 3 * m.body.basicBlocks.size then some false
  else none

def fieldTest (m : MIR.Function) (key : Nat) : Option Slot := do
  guard (m.body.locals.size ≤ key)
  let index := match exclusion m key with
    | none => key
    | some bit => key - excluding m 0 bit
  let b ← m.body.basicBlocks[index - m.body.locals.size]?
  let .SwitchInt (.Copy p) _ := b.terminator.kind | none
  fieldSlot m p

def fieldWrite (m : MIR.Function) (slot : Slot) (st : Statement) : Option Bool := do
  let .Assign p (.Use (.Constant ⟨_,_,.Val (.Scalar (.Int n 1)) _⟩) _) := st.kind | none
  guard (n < 2 && fieldSlot m p == some slot)
  return n == 1

def projectedFlags (m : MIR.Function) : List Nat := Id.run do
  let mut out := []
  let mut seen := []
  for j in [:m.body.basicBlocks.size] do
    let key := j + m.body.locals.size
    let some slot := fieldTest m key | continue
    if seen.contains slot then continue
    unless m.body.basicBlocks.any (fun b => b.statements.any fun st => (fieldWrite m slot st).isSome) do continue
    seen := slot :: seen
    out := key :: out
  return out.reverse

def fieldChange (slot : Slot) (event : Event) : Bool :=
  let (i,u) := event
  i == slot.1 && (u.path.isPrefixOf slot.2 || slot.2.isPrefixOf u.path) &&
    (u.action matches .write | .deinit | .move | .destroy | .lend _)

/-- The access trace includes indirect writes, call destinations and
    edge-specific effects. Forget overlapping changes, including changes
    to the holder. When every change is an exact constant store, use
    the last value. The Rattle dispatcher checks these proposals against the actual
    memory invariant on each edge, including unwinding edges. -/
def fieldStep (m : MIR.Function) (bb : Nat) (slot : Slot) (v : Option Bool)
    (events : List Event) : Option Bool := do
  let changes := events.filter (fieldChange slot)
  match changes with
  | [] => v
  | _ =>
    guard (changes.all fun (_,u) => u.path == slot.2 && u.action == .write)
    let b ← m.body.basicBlocks[bb]?
    let values := b.statements.toList.filterMap (fieldWrite m slot)
    guard (values.length = changes.length)
    values.getLast?

def fieldRows (m : MIR.Function) (keys : List Nat) (width : Nat)
    (raw : Graph Event) (i : Nat) : Option (List Event × List Nat) := do
  let (xs,next) ← raw (i % width)
  guard (next.all (· < width))
  let bits ← keys.mapM fun k => do
    let slot ← fieldTest m k
    let prior := lookup (i / width) k keys
    let v := fieldStep m (i % width) slot prior xs
    -- Digit zero on a restricted field denotes the entry condition.
    -- Assigning the base register does not write through the pointer.
    -- The dispatcher must still recover the exact input holder. No
    -- possible write to the field can reinstate the input condition.
    if v.isNone && (exclusion m k).isSome then
      guard (prior.isNone && xs.all fun e => !fieldChange slot e ||
        (slot.2.head? == some .behind && e.2.path.isEmpty && e.2.action == .write))
    return (slot,k,v)
  let s := Tags.encode (fun k => bits.findSome? fun (_,j,v) => if j == k then v else none) keys
  let edges := Id.run do
    let some b := m.body.basicBlocks[i % width]? | return next
    let .SwitchInt (.Copy p) arms := b.terminator.kind | return next
    let some t := fieldSlot m p | return next
    let some (key,value) := bits.lookup t | return next
    let some v := value <|> (exclusion m key).map (!·) | return next
    unless xs.contains (t.1,⟨t.2,.copy⟩) do return next
    let dest := (arms.cases.findSome? fun (.Case n j) => if n == v.toNat then some j else none).getD arms.otherwise
    if next.contains dest then return [dest]
    return next
  return (xs,edges.map (· + width * s))

def refined (mir : MIR.Function) (flags : List Nat) (width : Nat) (raw : Graph Event) :=
  if !flags.isEmpty && flags.all (fun k => (fieldTest mir k).isSome) then fieldRows mir flags width raw
  else if !flags.isEmpty && flags.all (Tags.binary mir) then Tags.rows mir flags width raw
  else if flags.any (Tags.binary mir) && flags.all (fun i => Tags.binary mir i || isolated mir i) then
    Tags.track true mir flags width raw
  else projectRows (flags.all (isolated mir)) mir flags width raw

def split (width : Nat) (src : Source) : Source :=
  {
    src with
      arm := fun i => i % width
      routes := fun i => src.routes (i % width)
      returnsAt := fun i => src.returnsAt (i % width)
  }

end Rust.Translation.Flags
