-- Local: Continuation contracts and state requirements at control-flow edges.
module

public import Rust.Logic.Typing.Storage.Linear.Operands

@[expose] public section
namespace Rust.Storage.Linear
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.References Rust.Transfers Rust.Borrow.Places

/-- A block can transfer control only through a checked successor.
    Allocation scopes surround the loop and cannot jump out of a block. -/
structure Edge where
  exits : List (Nat × List Borrow.Places.Event)
  accepts : Option Nat → Local → Nat → State → Prop
  leaves : Option Nat → State → List Borrow.Places.Event → Prop := fun _ _ _ => False
  /-- The entry proof supplies partial correctness and a free ledger. -/
  cycles : Bool := false

/-- A synthetic exit with no continuation cannot resume at a later
    dispatcher block. Its trace can omit writes made only on return. -/
def Edge.Stops (edge : Edge) (id : Nat) :=
  ∀ pc k q, ¬edge.accepts (some id) pc k q

def ExitTrace (stops : Nat → Prop) (xs : List Borrow.Places.Event)
    (r : Nat × List Borrow.Places.Event) :=
  r.2 = xs ∨ r.2 <+: xs ∧
    (xs.drop r.2.length).all (fun e => e.2.action == .write) = true ∧ stops r.1

instance (stops : Nat → Prop) [DecidablePred stops] (xs r) :
    Decidable (ExitTrace stops xs r) := by
  unfold ExitTrace
  infer_instance

/-- A saved pointer into a released scope cannot be used on re-entry,
    even if the next allocation uses the same register. Other components
    and observations of the saved value remain available. -/
def Link.survives (a : Local) (link : Link) : Bool :=
  match link with
  | .address ref => ref.root != a
  | .same i _ => i != a
  | _ => link.outside a

def SlotOrigin.release (a : Local) : SlotOrigin → SlotOrigin
  | .plain o => .plain o
  | .saved fields marks => .saved (fields.filter fun item => item.2.survives a) marks

/-- A released stack slot carries neither contents nor a live address.
    Drop observations of its contents and aliases whose validity came
    from this allocation. Preserve unrelated register and home facts. -/
def State.release (q : State) (a : Local) : State :=
  let s := q.forgetHome a
  {s with
    filled := fun i => if i = a then false else q.filled i
    copied := []
    reservations := fun _ => none
    owner := fun i => if i = a then i else q.owner i
    memory := .ofEntries fun i => (s.memory.entry i).release a
    links := fun i path => (s.links i path).filter (Link.survives a)}

/-- A scoped allocation can return to its parent only after accounting
    for every live home outside the allocation. The exit depth and the
    remaining reads pass through unchanged. -/
def Edge.releases (outer : Edge) (a : Local)
    (depth : Option Nat) (s : State) (xs : List Borrow.Places.Event) : Prop :=
  s.live a = false ∧ s.pending = [] ∧
    outer.leaves depth (s.release a) xs

def onLeave (resume : Option Nat → State → List Borrow.Places.Event → Prop)
    (cycles : Bool := false) : Edge :=
  ⟨[],fun _ _ _ _ => False,resume,cycles⟩

def closedEdge (cycles : Bool) : Edge := onLeave (fun _ _ _ => False) cycles

abbrev terminal : Edge := closedEdge false

/-- A structured scope consumes one level of exits. Fallthrough and
    exit zero continue at the same point. The continuation must accept
    both the exact storage state and all unconsumed source events. -/
def Edge.enter (edge : Edge) (resume : State → List Borrow.Places.Event → Prop) : Edge where
  exits := []
  accepts _ _ _ _ := False
  leaves
    | none | some 0 => resume
    | some (k+1) => edge.leaves (some k)
  cycles := edge.cycles

/-- Each branch discharges its own synthetic row before returning to
    the dispatcher. Its successor is selected from that row alone. -/
def Edge.after (edge : Edge) (id : Nat) : Edge :=
  ⟨[],fun atRow => match atRow with
    | none => edge.accepts (some id)
    | some _ => fun _ _ _ => False,fun _ _ _ => False,false⟩

/-- Source operands can be common to several synthetic successors.
    After moving them to the caller, a transfer still has to select
    one of the original rows. It cannot skip the branch obligation. -/
def Edge.dropReads (edge : Edge) (n : Nat) : Edge where
  exits := edge.exits.map fun (i,xs) => (i,xs.drop n)
  accepts atRow pc k q := atRow.isSome = true ∧ edge.accepts atRow pc k q

/-- A substitution may change a physical offset. Forget just the links
    that depend on it. Independent parameter origins and reservation
    obligations can still be used by the continuation. -/
def State.withLinks (q : State) (links : Local → Aliases) := {q with links}

def State.readSelector (q : State) (x : Local) (pending : Pending)
    (guards : VariantKeys) (k : Nat) (options : Results) :=
  ({q.put x with pending, filled := withGuards guards q.filled k} : State).note x options

/-- Testing a copy reveals the value of its source until that source
    changes. For an extraction the same observation applies to the
    corresponding component of the parent register. -/
def State.tested (q : State) (op : Operand) (b : Bool) : State :=
  {q.flush with links := match op with
    | .copy x =>
      let (i,path) := q.testSite x
      if q.live i then (q.record i path (.literal (.bool b))).links else q.links
    | _ => q.links}

/-- An observed tag describes a register only while the source and the
    observation both survive. Unknown switches retain the old state. -/
def State.chosen (q : State) (x : Local) (bits : Nat) : State :=
  {q.flush with links :=
    if (q.possible x).isSome then
      match q.links x [] with
      | some (.discriminant i) =>
        if q.live i then fun j path =>
          if j = i ∧ path = [] then some (.variant bits) else q.links j path
        else q.links
      | _ => q.links
    else q.links}

namespace ScalarValues

/-- Compare actual Rattle values, including the layout and every field
    of an arithmetic result. Pointer equality here includes provenance. -/
def sameValues (xs ys : List Value) : Bool := decide (xs = ys)

/-- Inclusion for both possible values and ruled-out values. -/
def includes (vs us : List Value) :=
  sameValues vs us || us.all fun u => vs.any fun v => sameValues [u] [v]

end ScalarValues

-- Retaining a known address through a join also retains its base when
-- that base is a live register. Stack homes have separate slot evidence.
def Link.supported (out next : Local → Bool) : Link → Bool
  | .address a => !out a.root || next a.root
  | .inspected i r _ => (next i && next r) || (i == r && !out r)
  | .graph _ _ (some (i,r,_)) => (next i && next r) || (i == r && !out r)
  | .graph _ _ none | .protectedResult .. | .returned .. | .stored .. | .projected .. | .interior .. | .inputAddress .. | .parameter .. | .captured .. | .variant _ | .discriminant _ | .literal .. | .lower .. | .upper .. | .excludes .. | .same .. | .advanced .. | .distance .. | .element .. | .nonzero | .functions _ => true

/-- A join can forget a prior owner, weaken a numeric bound, or widen
    the set of callees. A published cell must retain its result path. -/
def Link.accepts (wanted : Link) (actual : Option Link) : Bool :=
  decide (actual = some wanted ∨ actual.map Link.detached = some wanted) || match wanted,actual with
    | .nonzero,some ref => ref.nonNull
    | .interior id d false,some (.interior j k _) => decide (id = j ∧ d = k)
    | .functions ids,some (.functions xs) => xs.all ids.contains
    | .excludes vs,some (.excludes xs) => ScalarValues.includes xs vs
    | .lower k m,some (.lower t n) => decide (k = t ∧ m ≤ n)
    | .lower k m,some (.number t n) => decide (k = t ∧ m ≤ n)
    | _,_ => false

def State.graphKey (q : State) (i : Local) : Option Nat :=
  match q.samePointerLink i with
  | some (.graph key ..) => some key
  | _ => none

def State.suppliesLink (q : State) (i : Local) (path : Trail) (wanted : Link) :=
  wanted.accepts (q.links i path) || match wanted with
    | .graph key none none => decide (path = [] ∧ q.graphKey i = some key)
    | .captured a d none => decide (path = [] ∧ q.captureKey i = some (a,d))
    | _ => false

/-- A successor can forget scratch registers and the values of stack homes.
    Each predecessor supplies every value the successor relies on. -/
def Provides (hs : Homes) (out incoming : State) :=
  (∀ i, incoming.live i → out.live i = true ∧ (incoming.original i → out.original i)) ∧ (∀ h ∈ hs,
    (incoming.filled h.1 → out.filled h.1) ∧ out.owner h.1 = incoming.owner h.1 ∧
      (∀ ctx, ((out.memory.entry h.1).render ctx).Implies ((incoming.memory.entry h.1).render ctx))) ∧
  (incoming.pending = [] ∧ incoming.remembered = (fun _ => false)) ∧ incoming.hidden = (fun _ => false) ∧
  (∀ i loan, incoming.reservations i = some loan → out.reservations i = some loan) ∧
  (∀ i path link,
    incoming.links i path = some link → incoming.live i = true ∧
      out.suppliesLink i path link = true ∧ link.supported out.live incoming.live = true) ∧
  (∀ i vs, incoming.possible i = some vs → incoming.live i = true ∧
    ∃ us, out.possible i = some us ∧ us ⊆ vs)

end Rust.Storage.Linear
