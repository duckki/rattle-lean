-- Local: Update origins and loans after a transfer or a write through a reference.
module

public import Rust.Logic.BorrowSafety.Routes

@[expose] public section
namespace Rust.Borrow.Flow
open Rattle.Language (Function Local local_types)
open Rattle.Typing (Side Key)
open Places

/-- Gather the other possible sources of a single result slot. -/
def Route.otherInputs (r : Route) (first dst : Slot) : List Slot :=
  r.links.filterMap fun (s,d) => if d == dst && s != first then some s else none

/-- Use one selection for origins, absence and receiver bounds. Keep
    the original route for a single source or when every alternative
    is absent. Either way the ordinary single-source absence rules apply. -/
def Route.liveSources (r : Route) (env : Environment) (first dst : Slot) : Slot × Route :=
  if (r.otherInputs first dst).isEmpty then (first,r)
  else
    let links := r.links.filter fun p => p.2 == dst && !env.omitted p.1
    match links.find? (fun p => p.2 == dst) with
    | none => (first,r)
    | some p => (p.1,{r with links})

/-- A shared result depends on every loan that could have supplied it.
    Expiry of any one invalidates the result. Without a common root we
    cannot use the result to justify an escape from the frame. -/
def joinedOrigin (env : Environment) (r : Route) (first dst : Slot) : Option Origin := do
  let o ← env.lookup first
  let others := r.otherInputs first dst
  if others.isEmpty then return o
  let more ← others.mapM env.lookup
  let common := more.all fun p => p.root.map Root.group == o.root.map Root.group
  let slots := more.flatMap fun p => p.root.toList.flatMap Root.slots
  return {
    root := if common then o.root.map (·.combine slots) else none
    keys := (o.keys ++ more.flatMap Origin.keys).eraseDups
    valid := o.valid && more.all Origin.valid }

/-- A view through a local receiver may depend on loans not present
    in the receiver itself. Keep their keys on the derived reference.
    Its root stays local, so the added dependencies cannot authorize
    a transfer out of the frame. -/
def Route.viewParents (r : Route) (env : Environment) (s d : Slot) : List Origin := Id.run do
  let some spec := r.views s | return []
  let some path := spec.parts.lookup d | return []
  return parents env s.1 (s.2 ++ [.behind]) path

def Origin.protect (o : Origin) (chain : List Origin) : Origin :=
  if o.root.isSome || chain.isEmpty then o
  else {o with keys := (o.keys ++ chain.flatMap Origin.keys).eraseDups}

def routedOrigin (env : Environment) (r : Route) (s d : Slot) : Option Origin :=
  let deps := r.viewParents env s d
  if deps.isEmpty then joinedOrigin env r s d
  else (joinedOrigin env r s d).map (·.protect deps)

/-- Receiver bounds are conjunctive even when several sources are possible. -/
def joinedBounds (env : Environment) (r : Route) (first dst : Slot)
    (kind : Slot → Option Bool) :=
  let bounds := transferBounds env r first kind
  let others := r.otherInputs first dst
  if others.isEmpty then bounds
  else (bounds ++ others.flatMap fun s => transferBounds env r s kind).eraseDups

-- Always read the pre-assignment environment. Moving both halves of
-- a tuple into the opposite positions must not overwrite the second input.
def owners (env : Environment) (i : Local) : List Local :=
  (env.origins i).toList.flatMap
    fun o => o.keys.filterMap fun k => (env.active k).map (·.loan.owner)

/-- As with destruction, removing a field must invalidate the old
    bindings of every lender, even after the reborrow expires. -/
def retiredBy (env : Environment) (r : Route) (i : Local) :=
  r.inputs.any fun a => a.move &&
    (a.slot.2.contains .behind || r.requires.contains (a.slot,.extract)) &&
    (owners env a.slot.1).contains i

/-- Extraction leaves an initialized empty value in the source.
    Preserve only its parent pointer and that pointer's own bounds.
    Forget every payload origin and record the conditional cells as
    absent. A later write must establish new origins independently. -/
def emptiedBy (env : Environment) (r : Route) (i : Local) : Bool :=
  r.inputs.any fun a => a.move && r.requires.contains (a.slot,.extract) &&
    r.dest.1 != i && extractionOwner env a.slot == some i

def route (env : Environment) (r : Route) : Environment :=
  {
    env with
      lenders :=
        fun slot kind =>
          match r.links.find? (fun pair => pair.2 == slot) with
          | some pair =>
              let p := r.liveSources env pair.1 slot
              joinedBounds env p.2 p.1 slot kind
          | none =>
              if r.underResult slot
                  || r.inputs.any (fun a => a.move && decide (Under a.slot slot))
                  || (retiredBy env r slot.1 && !(slot.2.isEmpty && emptiedBy env r slot.1)) then
                []
              else
                env.lenders slot kind
      absent :=
        fun slot =>
          match r.links.find? (fun pair => pair.2 == slot) with
          | some pair => env.inactive (r.liveSources env pair.1 slot).1
          | none =>
              if r.underResult slot then
                decide (slot ∈ r.inactive)
              else if r.inputs.any (fun a => a.move && decide (Under a.slot slot)) then
                false
              else if retiredBy env r slot.1 then
                (env.absent slot || (env.lookup slot).isSome) &&
                  slot.2.head? == some .behind && emptiedBy env r slot.1
              else
                env.absent slot
      lookup :=
        fun slot =>
          match r.links.find? (fun pair => pair.2 == slot) with
          | some pair =>
              let p := r.liveSources env pair.1 slot
              routedOrigin env p.2 p.1 slot
          | none =>
              if r.underResult slot then
                if slot ∈ r.fresh then
                  some ⟨some .fresh,[],true⟩
                else if slot ∈ r.statics then
                  some ⟨some .static,[],true⟩
                else if slot ∈ r.threads then
                  some ⟨some .thread,[],true⟩
                else
                  none
              else if r.inputs.any (fun a => a.move && decide (Under a.slot slot)) ||
                  (retiredBy env r slot.1 && !(slot.2.isEmpty && emptiedBy env r slot.1)) then
                none
              else
                env.lookup slot
  }

def view (env : Environment) (dest s : Slot) : Slot :=
  if s.1 == dest.1 then s
  else if dest.2.head? == some .behind && (owners env dest.1).contains s.1 && !privateView env dest.1 then
    let pre := ownerPath env dest.1 s.1
    if (pre ++ dest.2.drop 1).isPrefixOf s.2 then
      (dest.1,.behind :: s.2.drop pre.length)
    else s
  else s

/-- A replacement of a holder cannot prove destruction of its former
    contents. Keep the loan protected even if the register is reused. -/
def loseNames (changed : Local → Bool) (pins : List (Key × Option Slot)) :=
  pins.map fun (k,dst) => (k,dst.filter fun (d : Slot) => !(changed d.1))

def detach (i : Local) := loseNames (· == i)

/-- Moving a published reference can release its original location.
    Require a move through the holder, an exact link, no effects and
    no replacement of the holder. An indirect transfer must stay on
    this holder and target a disjoint sibling. `transferred` below
    additionally requires protection at every new destination. -/
def Route.TakesField (r : Route) (d : Slot) :=
  r.writesResult = true ∧ writesHolder r d.1 = false ∧ r.requires = [] ∧
  ((Side.behind ∉ r.dest.2 ∧ ∃ t ∈ r.links, t.1 = d ∧ Side.behind ∉ t.2.2) ∨
    (r.dest.1 = d.1 ∧ r.dest.2.head? = some .behind ∧ Side.behind ∉ r.dest.2.drop 1 ∧
      ¬ Under d r.dest ∧ ¬ Under r.dest d ∧ ∃ t ∈ r.links, t.1 = d)) ∧
  ∃ a ∈ r.inputs, a.move = true ∧ Side.behind ∈ a.slot.2 ∧ Under a.slot d

instance (r : Route) (d : Slot) : Decidable (r.TakesField d) := by
  unfold Route.TakesField
  infer_instance

/-- For a field-to-field move the new pins must protect the same
    loan at every destination, even if the old slot had several
    possible sources. A missing publication keeps the old pin. -/
def transferred (r : Route) (added : List (Key × Option Slot)) (k : Key) (d : Slot) :=
  r.TakesField d ∧
    (Side.behind ∈ r.dest.2 → ∀ t ∈ r.links, t.1 = d → (k,some t.2) ∈ added)

instance (r : Route) (added : List (Key × Option Slot)) (k : Key) (d : Slot) :
    Decidable (transferred r added k d) := by
  unfold transferred
  infer_instance

def retainedPins (r : Route) (added pins : List (Key × Option Slot)) :=
  pins.filter fun (k,dst) => !(dst.any fun d => decide (transferred r added k d))

def afterStore (env : Environment) (r : Route) :=
  if r.writesResult || r.inputs.any Input.move then
    let added := publications env r
    (added ++ loseNames (writesHolder r) (retainedPins r added env.pins)).eraseDups
  else env.pins

def withdraw (env : Environment) (s : Slot) :=
  env.pins.filter fun (_,dst) => !(dst.any fun d => decide (Under s d))

/-- Losing a holder name can never count as a replacement. Only a
    completed write to the exact pending place discharges its keys. -/
def fill (s : Slot) (holes : List (Key × Option Slot)) :=
  holes.filter fun (_,dst) => dst != some s

def afterWrite (r : Route) (holes : List (Key × Option Slot)) :=
  if r.writesResult || r.inputs.any Input.move then
    let rest := loseNames (writesHolder r) holes
    if r.writesResult then fill r.dest rest else rest
  else holes

def suspend (env : Environment) (s : Slot) : List (Key × Option Slot) :=
  match env.origins s.1 with
  | some ⟨none,keys,_⟩ => keys.map (·,some s) ++ env.holes
  | _ => env.holes

/-- A moved reference can take the place of its own exclusive lender.
    Every key must still name a live, activated reborrow through a
    reference. At each link, check the exact holder and the entire
    remaining key chain. Stop only at the overwritten input-derived
    holder, never at a borrow of a local. -/
def returnsTo (env : Environment) (dst : Slot) : List Key → Bool
  | [] => false
  | k :: ks =>
    match env.active k with
    | some ⟨a,false⟩ =>
      let fromSlot := holder (a.owner,a.path)
      a.mutable && k == a.key && a.path.contains .behind &&
        (env.lookup fromSlot).any (fun p =>
          p.valid && (p.root matches some (.input _)) && p.keys == ks) &&
        if ks.isEmpty then fromSlot == dst else fromSlot != dst && returnsTo env dst ks
    | _ => false

/-- Recognize a single whole transfer, including each nested field at
    its original relative path. Never detach a receiver on a store, a
    merge, a conversion, or a call with an independent effect. Additional
    read-only operands may compute the destination address. They cannot
    supply any output component or read either binding. -/
def Route.replacement (r : Route) : Option Slot :=
  if r.writesResult && !r.dest.2.contains .behind then
    match r.inputs.filter Input.move with
    | [⟨src,true⟩] =>
      if src.2.isEmpty && src.1 != r.dest.1 && r.requires.isEmpty &&
          r.inputs.all (fun x => x.move || (x.slot.1 != src.1 && x.slot.1 != r.dest.1)) &&
          r.constants.isEmpty && r.inactive.isEmpty && r.links.contains (src,r.dest) &&
          r.links.all (fun ((i,p),(j,q)) => i == src.1 && j == r.dest.1 && q == r.dest.2 ++ p)
      then some src else none
    | _ => none
  else none

def replacedKeys (env : Environment) (r : Route) : List Key :=
  match r.replacement with
  | none => []
  | some src =>
    match env.lookup src with
    | some ⟨some (.input _),ks,true⟩ =>
      if returnsTo env r.dest ks && !(env.pins ++ env.holes).any (fun e => ks.contains e.1)
      then ks else []
    | _ => []

def Origin.directInput (o : Origin) : Bool := o.root matches some (.input _)

/-- Transfer the sole right to use this chain. All old aliases that
    depend on any retired key become invalid immediately. Keep the
    active records until their ordinary loan ends, and preserve every
    root, enclosing lifetime bound, publication and replacement duty. -/
def Origin.rebind (o : Origin) (ks : List Key) (dst s : Slot) : Origin :=
  if ks.isEmpty then o
  else if s == dst && o.keys == ks && o.directInput then {o with keys := []}
  else if ¬ Under dst s ∧ o.keys.any ks.contains then {o with valid := false}
  else o

/-- A shared loan may have aliases holding snapshots of the old
    contents. Retire every such view, even when copied to a different
    holder or combined with other origins. Keys and bounds survive. -/
def Origin.invalidate (active : Key → Option Active) (i : Local) (o : Origin) : Origin :=
  if o.keys.any fun k => (active k).any (fun u => u.loan.owner == i)
    then {o with valid := false} else o

def refresh (active : Key → Option Active) : Option Local → Option Origin → Option Origin
  | none => id
  | some owner => Option.map (Origin.invalidate active owner)

/-- A single, consumed receiver may return an exclusive view of an
    inline field. Require the exact projection and the same relative
    paths for all transfers below it. A split, installation, retained
    receiver, or another level of indirection needs its own evidence. -/
def Route.projectedLoan (r : Route) (a : Loan) : Option Path := do
  let s := (a.child,[])
  guard (a.mutable && r.inputs == [⟨s,true⟩] && r.writesResult &&
    r.dest.2.isEmpty && r.dest.1 != a.owner && r.dest.1 != a.child &&
    r.constants.isEmpty && r.inactive.isEmpty)
  let [(fromSlot,.views ⟨[(toSlot,p)],none⟩)] := r.requires | none
  guard (s == fromSlot && r.dest == toSlot && !p.isEmpty && !p.contains .behind)
  guard (r.links.contains (s,r.dest) && r.links.all fun (u,v) =>
    if v == r.dest then u == s
    else v.1 == r.dest.1 && v.2.head? == some .behind &&
      u == (a.child,.behind :: (p ++ v.2.drop 1)))
  return a.path ++ p

/-- Refine the name used to reflect a store at the lender. This does
    not shorten the original access in the place history. Only a
    just-issued, single exclusive loan can change hands this way. -/
def forwarded (recent : Option Loan) (r : Route) (k : Key) (entry : Active) : Active :=
  match recent with
  | none => entry
  | some a =>
    if a.key == k && !entry.reserved && entry.loan.key == a.key &&
        entry.loan.owner == a.owner && entry.loan.child == a.child &&
        entry.loan.path == a.path && entry.loan.mutable then
      match r.projectedLoan a with
      | some path => {entry with loan := {entry.loan with child := r.dest.1, path}}
      | none => entry
    else entry

def Route.singleView (r : Route) : Bool :=
  r.requires matches [(_, .views ⟨[_],none⟩)]

def transferActive (recent : Option Loan) (r : Route) (active : Key → Option Active) :=
  if recent.isSome && r.singleView && r.writesResult && !r.inputs.isEmpty then
    fun k => (active k).map (forwarded recent r k)
  else active

/-- A projection transfers the original key, including all of its
    dependencies. The place history still holds the larger loan until
    the separate retention check. A multi-place issue cannot be recent. -/
def Route.afterTransfer (r : Route) (recent : Option Loan) : Option Loan := do
  let a ← recent
  if !r.writesResult && !r.inputs.any Input.move then return a
  let _ ← r.projectedLoan a
  -- Keep the last place certified by the access history until retention.
  return a

/-- The active single-place loan has been narrowed by the transfer.
    Its former place must cover the new one strictly. -/
def narrowerThan (a old : Loan) : Bool :=
  old.key == a.key && old.owner == a.owner &&
    old.path.length < a.path.length && old.path.isPrefixOf a.path

def writeThrough (env : Environment) (r : Route) : Environment :=
  let next := route env r
  let resultView := if r.writesResult then view env r.dest else id
  let keys := replacedKeys env r
  {
    next with
      recent := r.afterTransfer env.recent
      active := transferActive env.recent r env.active
      pins := afterStore env r
      holes := afterWrite r env.holes
      lookup :=
        fun s =>
          refresh env.active (changedOwner env r) <|
            match installedFrom env r s with
            | some input => env.lookup input
            | none => (next.lookup (resultView s)).map (·.rebind keys r.dest s)
      lenders :=
        fun s kind =>
          match installedFrom env r s with
          | some input => transferBounds env r input kind
          | none => next.lenders (resultView s) kind
      absent :=
        fun s =>
          match installedFrom env r s with
          | some input => env.absent input
          | none => next.absent (resultView s)
  }

end Rust.Borrow.Flow
