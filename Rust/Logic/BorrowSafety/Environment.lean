-- Local: Live origins, loan state and access to references.
module

public import Rust.Logic.BorrowSafety.Source

@[expose] public section
namespace Rust.Borrow.Flow
open Rattle.Language (Function Local local_types)
open Rattle.Typing (Side Key)
open Places

-- A reference retains all parent loans. Invalidating a key invalidates
-- every dependent alias, including aliases in other locals. Re-issuing
-- the same key on a loop back edge cannot revive an old reference.
structure Origin where
  root : Option Root
  keys : List Key
  valid : Bool

structure Active where
  loan : Loan
  reserved : Bool

structure Environment where
  lookup : Slot → Option Origin
  -- Frame-local range permissions apply to each initialized value of
  -- the named register. They never renew an input or a returned view.
  renewals : List Local := []
  active : Key → Option Active
  -- An unmodified ordinary loan or activation. A stale
  -- register name cannot stand in for an unmodified receiver.
  recent : Option Loan := none
  -- Some guards remain protected until teardown. None means cleanup has begun.
  scope : Option Enclosure := some {}
  -- A lost holder name keeps its key pinned until exit.
  pins : List (Key × Option Slot) := []
  -- A destroyed local place keeps its lenders suspended until replacement.
  holes : List (Key × Option Slot) := []
  unfoldings : Family.Unfoldings := fun _ => []
  absent : Slot → Bool := fun _ => false
  -- Additional lifetime bounds travel with the reference value. Query
  -- mutability from the same fixed source as Through, even after a move.
  lenders : Slot → (Slot → Option Bool) → List (Option Root) := fun _ _ => []

/-- Prefer every concrete observation, including stale and inactive
    cells. Only an unrepresented suffix can consult the family. -/
def Family.sourcePath (env : Environment) (a : Loan) (rest : Path) : Path :=
  let direct := a.path ++ rest
  match (exposures env.unfoldings a).lookup rest with
  | none => direct
  | some root =>
    if (env.lookup (a.owner,direct)).isSome || env.absent (a.owner,direct)
    then direct else root

def Environment.origins (env : Environment) (i : Local) := env.lookup (i,[])

def initialAt (src : Source) (arity : Nat) : Environment where
  unfoldings := src.unfoldings
  renewals := src.addressRanges.filter fun i => arity < i && (src.address (i,[])).isSome
  scope := some src.regions.enclosure
  lookup slot :=
    (if slot.1 < arity then
      (src.kind slot).map fun _ => ⟨some (.input slot),[],true⟩
    else none) <|> (src.addressOrigin arity slot).map fun bound =>
      ⟨src.bindingRoot slot bound,[],true⟩
  active _ := none

def initial (src : Source) (f : Function) := initialAt src f.parameters.length

def expire (env : Environment) (k : Key) : Environment where
  unfoldings := env.unfoldings
  renewals := env.renewals
  scope := env.scope.filter fun c => !c.guards.contains k
  lookup slot :=
    (env.lookup slot).map fun o => if k ∈ o.keys then {o with valid := false} else o
  active j := if j = k then none else env.active j
  pins := env.pins
  holes := env.holes
  absent := env.absent
  lenders := env.lenders

def Ready (env : Environment) (o : Origin) :=
  o.valid = true ∧ ∀ k ∈ o.keys, ∃ a, env.active k = some ⟨a,false⟩

def ViaSlot (src : Source) (env : Environment) (slot : Slot) (exclusive : Bool) :=
  ∃ o m,
    env.lookup slot = some o
    ∧ Ready env o
    ∧ src.accessKind slot = some m
    ∧ (exclusive = true → m = true)

def Via (src : Source) (env : Environment) (i : Local) (exclusive : Bool) :=
  ViaSlot src env (i,[]) exclusive

-- Each dereference crosses a distinct typed slot. A write behind a
-- shared reference is forbidden even when the innermost reference is mutable.
def Through (src : Source) (env : Environment) (i : Local) (exclusive : Bool) (pre : Path)
    : Path → Prop
  | [] => True
  | .behind :: tail =>
      ViaSlot src env (i,pre) exclusive
      ∧ Through src env i exclusive (pre ++ [.behind]) tail
  | side :: tail => Through src env i exclusive (pre ++ [side]) tail

def Reachable (src : Source) (env : Environment) (i : Local) (path : Path)
    (exclusive : Bool) :=
  src.contains i path = false ∧ Through src env i exclusive [] path

def dereferences (i : Local) (pre : Path) : Path → List Slot
  | [] => []
  | .behind :: tail => (i,pre) :: dereferences i (pre ++ [.behind]) tail
  | side :: tail => dereferences i (pre ++ [side]) tail

def parents (env : Environment) (i : Local) (pre path : Path) :=
  (dereferences i pre path).filterMap env.lookup

/-- A shared view of a reference supplied for the entire program or
    thread can reuse its existing protection. Keep every earlier key.
    A loan of the binding itself, a mutable reborrow, or a reference
    reached through another lender still needs the new key. -/
def loanKeys (a : Loan) (chain : List Origin) : List Key :=
  let keys := chain.flatMap Origin.keys
  if !a.mutable && a.path == [.behind] &&
      (chain matches [⟨some .static,_,true⟩] | [⟨some .thread,_,true⟩]) then keys
  else a.key :: keys

-- Taking &r borrows the local slot. Only &*r inherits r's input lifetime.
def originOf (env : Environment) (a : Loan) : Origin :=
  let chain := parents env a.owner [] a.path
  ⟨chain.getLast?.bind Origin.root,loanKeys a chain,true⟩

-- Reborrowing through &mut depends on access to its enclosing cell.
-- At a shared reference the value can be copied out independently.
def enclosing (env : Environment) (kind : Slot → Option Bool)
    : List Slot → List (Option Root)
  | [] => []
  | s :: rest =>
      env.lenders s kind
      ++ match rest with
          | [] => []
          | t :: _ =>
              if kind s == some true then
                ((env.lookup t).bind Origin.root) :: enclosing env kind rest
              else
                []

/-- In the absence of a named result region, the caller must cover every
    enclosing lender. A local or thread-duration origin cannot supply
    that lifetime. The result slot follows the input locals. -/
def SupportsResult (src : Source) (arity : Nat) : Option Root → Prop
  | some (.input x) => x.1 < arity ∧ src.outlivesResult x.1
  | some (.choices x rest) => ∀ s ∈ x :: rest, s.1 < arity ∧ src.outlivesResult s.1
  | some (.provider key) => arity < key.1 ∧ src.coversAddress arity key
  | some .static | some .fresh => True
  | none | some .thread => False

-- A temporary may defer a named bound. On return, either the named
-- region applies to all lenders, or each lender needs its own bound.
def WithinRegion (src : Source) (env : Environment) (slot : Slot) (root : Option Root)
    (target : Option Nat) (returning := false)
    : Prop :=
  match env.lenders slot src.kind with
  | [] => src.regions.Satisfies root target
  | outer =>
      src.regions.Satisfies root target
      ∧ (if returning then target.isSome = true ∨
            ∀ r ∈ outer, SupportsResult src slot.1 r else True)
      ∧ ∀ r ∈ outer, src.regions.Satisfies r target

/-- The referent of an inactive reference is absent too. A recursive
    layout can describe the referent at different depths on either
    side of a reborrow. Keep the stored facts finite and query only
    the enclosing pointers of the component being checked. Never
    hide a recorded origin, including one invalidated by loan expiry. -/
def Environment.inactive (env : Environment) (s : Slot) : Bool :=
  env.absent s ||
    ((dereferences s.1 [] s.2).any env.absent && (env.lookup s).isNone)

-- Copying a shared reference does not copy the value behind it. A
-- reference read through a dereference still requires all outer loans.
def OperandOk (src : Source) (env : Environment) (a : Input) (unread : List Slot := []) :=
  if src.contains a.slot.1 a.slot.2 then
    Through src env a.slot.1 false [] a.slot.2
    ∧ ∀ item ∈ src.observed a.slot unread,
        (if env.inactive item.1 then
            src.conditional a.slot item.1 = true
          else
            ViaSlot src env item.1 false)
        ∧ (a.move = false → Side.behind ∉ item.1.2.drop a.slot.2.length → item.2 = false)
  else
    Reachable src env a.slot.1 a.slot.2 false

/-- A transfer through a pointer consumes the field and retires its
    parent bindings. The authorization is for the exact field, never
    for a second dereference or for the receiver itself. -/
def Moving (src : Source) (env : Environment) (a : Input) (unread : List Slot := []) :=
  if a.move && a.slot.2.contains .behind then
    OperandOk src env a unread ∧
    (src.permissions a.slot.1 a.slot.2).mutation.take = true ∧
    Through src env a.slot.1 true [] a.slot.2 ∧
    ∃ tail s o, a.slot.2 = .behind :: tail ∧ tail ≠ [] ∧ Side.behind ∉ tail ∧
      env.origins a.slot.1 = some o ∧ o.root = some (.input s) ∧ src.kind s = some true ∧
      ∀ k ∈ o.keys, ∀ p ∈ (env.active k).toList, p.loan.mutable = true ∧
        Side.behind ∈ p.loan.path ∧ p.loan.owner ≠ a.slot.1
  else OperandOk src env a unread

abbrev Root.Within (arity : Nat) : Root → Prop
  | .input s => s.1 < arity
  | .choices s rest => ∀ x ∈ s :: rest, x.1 < arity
  | .provider key => arity < key.1
  | .static | .fresh | .thread => True

abbrev Root.InScope (f : Function) := Root.Within f.parameters.length

abbrev Root.MayReturn (src : Source) (slot : Slot) : Root → Prop
  | .input s => src.outlivesResult s.1
  | .choices s rest => ∀ x ∈ s :: rest, src.outlivesResult x.1
  | .provider key => src.coversAddress slot.1 key
  | .static => src.kind slot = some false
  | .fresh => True
  | .thread => False

def EscapesAt (src : Source) (arity : Nat) (env : Environment) (slot : Slot) :=
  ∃ o root,
    env.lookup slot = some o
    ∧ Ready env o
    ∧ o.root = some root
    ∧ Root.Within arity root
    ∧ Root.MayReturn src slot root
    ∧ WithinRegion src env slot (some root) (src.regions.region slot) true

def Escapes (src : Source) (f : Function) := EscapesAt src f.parameters.length

end Rust.Borrow.Flow
