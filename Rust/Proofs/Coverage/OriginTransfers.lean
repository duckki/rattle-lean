-- Local: Check reference inputs and outputs before applying a simultaneous assignment.
module

public import Rust.Proofs.Coverage.Origins

@[expose] public section
namespace Rust.Coverage.Origins
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow Rattle.Typing

local instance (r : Route) (x : Slot) : Decidable (FromInput r x) := by
  unfold FromInput
  infer_instance

local instance (r : Route) (x : Slot) : Decidable (r.underResult x) := by
  unfold Route.underResult
  infer_instance

def Link (s : Source) (e : Environment) (r : Route) (a d : Slot) : Prop :=
  FromInput r a ∧ r.underResult d ∧
    (if e.inactive a then s.conditional r.dest d = true ∨ (e.omitted a = true ∧ r.supplied e d = true)
     else ∃ o m, e.lookup a = some o ∧ Ready e o ∧ s.kind a = some m ∧
        (if (r.views a).isSome then (s.kind d).isSome = true else s.kind d = some m) ∧
        WithinRegion s e a o.root (s.regions.region d) ∧
        (if (r.views a).isSome then True else m = true → DirectTransfer r a d ∨ OperandTransfer s r a d))

def link (s : Source) (e : Environment) (r : Route) (a d : Slot) :
    Option (PLift (Link s e r a d)) := do
  let slots ← require (FromInput r a ∧ r.underResult d)
  if absent : e.inactive a then
    let skip ← require (s.conditional r.dest d = true ∨ (e.omitted a = true ∧ r.supplied e d = true))
    return ⟨slots.down.1,slots.down.2,by rw [ite_eq_left absent]; exact skip.down⟩
  else
    match h : e.lookup a, ty : s.kind a with
    | some o, some m =>
      let ok ← ready e o
      let cap ← require
        (if (r.views a).isSome then (s.kind d).isSome = true else s.kind d = some m)
      let bound ← within s e a o.root (s.regions.region d)
      let move ← require (if (r.views a).isSome then True else
        m = true → DirectTransfer r a d ∨ OperandTransfer s r a d)
      return ⟨slots.down.1,slots.down.2,by
        rw [ite_eq_right absent]
        exact ⟨o,m,h,ok.down,ty,cap.down,bound.down,move.down⟩⟩
    | _,_ => none

deriving instance DecidableEq for Origin

/-- The source is either moved out of a value or simultaneously replaced.
    The latter witness must be one of the declared effects of this call. -/
def consumed (r : Route) (a : Slot) : Option (PLift (Consumed r a)) := do
  if move : ∃ x ∈ r.inputs, x.move = true ∧ Under x.slot a ∧ Side.behind ∉ a.2 then
    return ⟨.inl move⟩
  let found ← require (∃ p ∈ r.requires, p.2 = .install a)
  return ⟨by
    obtain ⟨⟨t,req⟩,mem,equal⟩ := found.down
    cases equal
    exact .inr ⟨t,mem⟩⟩

set_option synthInstance.maxSize 512 in
/-- Follow a single exclusive loan back from a consumed temporary to its
    parent. The parent's write must select this very source. -/
def projectedReceiver (s : Source) (e : Environment) (r : Route) (a cell : Slot) :
    Option (PLift (ProjectedReceiver s e r a cell)) := do
  match current : e.origins cell.1 with
  | some ⟨some (.input p), [k], true⟩ =>
    match active : e.active k with
    | some ⟨loan,false⟩ =>
      let target := (loan.owner,loan.path ++ cell.2.drop 1)
      let check ← require (loan.child = cell.1 ∧ loan.key = k ∧ loan.mutable = true ∧
        e.origins cell.1 = some (originOf e loan) ∧ loan.path.contains .behind = true ∧
        (if r.writesResult then loan.owner ≠ r.dest.1 else True) ∧
        (∀ x ∈ r.inputs, x.slot.1 ≠ loan.owner) ∧ s.kind target = s.kind cell ∧
        s.regions.region target = s.regions.region cell ∧ installedFrom e r target = some a)
      let access ← through s e loan.owner true [] loan.path
      return ⟨by
        obtain ⟨child,key,flag,root,path,distinct,inputs,fields⟩ := check.down
        have same : (⟨loan.owner,cell.1,k,loan.path,true⟩ : Loan) = loan := by
          rw [← child,← key,← flag]
        exact ⟨loan.owner,loan.path,k,p,current,by rw [same]; exact active,
          by rw [same]; exact root,access.down,path,distinct,inputs,fields⟩⟩
    | _ => none
  | _ => none

def inputRoot (e : Environment) (slot : Slot) :
    Option (PLift (∃ p, e.lookup slot = some ⟨some (.input p),[],true⟩)) :=
  match e.lookup slot with
  | some ⟨some (.input p),[],true⟩ => some ⟨p,rfl⟩
  | _ => none

def receiver (s : Source) (e : Environment) (r : Route) (a cell : Slot) :
    Option (PLift ((∃ p, e.lookup (holder cell) = some ⟨some (.input p),[],true⟩) ∨
      (cell.2.head? = some .behind ∧ ProjectedReceiver s e r a cell))) := do
  if let some root := inputRoot e (holder cell) then return ⟨.inl root.down⟩
  let head ← require (cell.2.head? = some .behind)
  let via ← projectedReceiver s e r a cell
  return ⟨.inr ⟨head.down,via.down⟩⟩

set_option synthInstance.maxSize 512 in
/-- Check uniqueness over the finite contract. If a receiver is itself
    returned, every transferred copy must carry the new component. -/
def inputInstall (s : Source) (e : Environment) (r : Route) (a cell : Slot) :
    Option (PLift (InputInstall s e r a cell)) := do
  let base ← require (a ≠ cell ∧ ⟨(cell.1,[]),true⟩ ∈ r.inputs ∧
    Side.behind ∈ cell.2 ∧ ∀ o ∈ (parents e cell.1 [] cell.2).drop 1, o.keys = [])
  let links ← require (∀ p ∈ r.links, p.1 = holder cell →
    (r.views a).bind Reborrows.retained == some cell ∧
    (a,(p.2.1,p.2.2 ++ cell.2.drop (holder cell).2.length)) ∈ r.links)
  let access ← through s e cell.1 true [] cell.2
  let owner ← receiver s e r a cell
  let unique ← require (∀ p ∈ r.requires, p.2 = .install cell → p.1 = a)
  let complete ← require (∀ c ∈ s.components cell, ∃ p ∈ r.requires, p.2 = .install c.1)
  match mode : s.kind a, region : s.regions.region cell, orig : e.lookup a with
  | some m, some n, some ⟨some root,ks,true⟩ =>
    let fits ← require (if (r.views a).isSome then (s.kind cell).isSome = true else s.kind cell = some m)
    let lasts ← require (ks.all s.regions.lasting.contains = true)
    let bound ← within s e a (some root) (some n)
    let use ← show Option (PLift (if (r.views a).isSome then True else m = true →
        Consumed r a ∧ (∀ d, (a,d) ∉ r.links) ∧
        ∀ i, (a,Requirement.install i) ∈ r.requires → i = cell)) from do
      if v : (r.views a).isSome then return ⟨by rw [ite_eq_left v]; trivial⟩
      else
        if no : m ≠ true then return ⟨by rw [ite_eq_right v]; exact fun h => False.elim (no h)⟩
        let moved ← consumed r a
        let once ← require ((∀ p ∈ r.links, p.1 ≠ a) ∧
          ∀ p ∈ r.requires, p.1 = a → ∀ i ∈ (match p.2 with | .install i => [i] | _ => []), i = cell)
        return ⟨by
          rw [ite_eq_right v]
          exact fun _ => ⟨moved.down,fun d h => once.down.1 (a,d) h rfl,
            fun i h => once.down.2 (a,.install i) h rfl i (.head _)⟩⟩
    return ⟨by
      refine ⟨base.down.1,base.down.2.1,?_,base.down.2.2,access.down,owner.down,
        m,n,root,fits.down,mode,region,⟨ks,orig,lasts.down⟩,bound.down,
        fun t h => unique.down (t,.install cell) h rfl,?_,use.down⟩
      · split
        · exact fun d h => (links.down (holder cell,d) h rfl).2
        · rename_i missing
          exact fun d h => missing (links.down (holder cell,d) h rfl).1
      · intro c mem
        obtain ⟨⟨t,req⟩,found,eq⟩ := complete.down c mem
        cases eq
        exact ⟨t,found⟩⟩
  | _,_,_ => none

def localInstall (s : Source) (e : Environment) (r : Route) (a cell : Slot) :
    Option (PLift (LocalInstall s e r a cell)) := do
  let moved ← require (⟨(cell.1,[]),true⟩ ∈ r.inputs)
  match loan : localReceiver e cell.1 with
  | some owner =>
    let fits ← require (InteriorTarget s e r a cell owner)
    match get : e.lookup a with
    | some o =>
      let live ← ready e o
      let bound ← within s e a o.root (s.regions.region cell)
      return ⟨moved.down,owner,loan,fits.down,.inr ⟨o,get,live.down,bound.down⟩⟩
    | none =>
      let skip ← require (e.omitted a = true ∧ s.conditional (cell.1,[.behind]) cell = true ∧
        s.conditional (owner.owner,owner.path) (owner.owner,owner.path ++ cell.2.drop 1) = true)
      return ⟨moved.down,owner,loan,fits.down,.inl skip.down⟩
  | none => none

def install (s : Source) (e : Environment) (r : Route) (a cell : Slot) :
    Option (PLift (CanInstall s e r a cell)) := do
  if let some ok := inputInstall s e r a cell then return ⟨.inl ok.down⟩
  if let some ok := localInstall s e r a cell then return ⟨.inr (.inl ok.down)⟩
  let ok ← require (EnclosedInstall s e r a cell)
  return ⟨.inr (.inr ok.down)⟩

def viewPath (s : Source) (e : Environment) (r : Route) (a : Slot) (v : Reborrows)
    (x : Slot × Path) : Option (PLift (Side.behind ∉ x.2 ∨ v.guarded s e r a x)) := do
  if h : Side.behind ∉ x.2 then return ⟨.inl h⟩
  let one ← require (v.parts = [x] ∧ v.retained = none ∧ Side.behind ∉ a.2 ∧ s.kind x.1 = some true)
  let protect ← require (protectedPath s e r a x.2 = true)
  let pointers ← through s e a.1 true [] (a.2 ++ [.behind] ++ x.2)
  return ⟨.inr ⟨one.down.1,one.down.2.1,one.down.2.2.1,one.down.2.2.2,protect.down,pointers.down⟩⟩

def withinReceiver (s : Source) (cell d : Slot) :
    Option (PLift (WithinReceiver s cell d)) := do
  match a : s.regions.region (holder cell), b : s.regions.region d with
  | some i,some j =>
    let same ← require (i = j)
    return ⟨i,j,a,b,by rw [same.down]; exact .refl _⟩
  | _,_ => none

/-- A view of a borrowed payload that was neither moved nor replaced
    must be limited by the receiver's lifetime at every destination. -/
def viewSource (s : Source) (e : Environment) (r : Route) (a : Slot) :
    Option (PLift (s.kind a = some false ∨ Consumed r a ∨
      (Side.behind ∈ a.2 ∧ ⟨(a.1,[]),true⟩ ∈ r.inputs ∧
        (∃ p, e.lookup (holder a) = some ⟨some (.input p),[],true⟩) ∧
        (∀ d, (holder a,d) ∉ r.links) ∧
        ∀ d ∈ r.outputs a ++ r.writes a, WithinReceiver s a d ∧
          Through s e a.1 (s.kind d == some true) [] a.2))) := do
  if shared : s.kind a = some false then return ⟨.inl shared⟩
  if let some move := consumed r a then return ⟨.inr (.inl move.down)⟩
  let outer ← require (Side.behind ∈ a.2 ∧ ⟨(a.1,[]),true⟩ ∈ r.inputs ∧
    ∀ p ∈ r.links, p.1 ≠ holder a)
  let owner ← inputRoot e (holder a)
  let targets ← each (fun d => WithinReceiver s a d ∧ Through s e a.1 (s.kind d == some true) [] a.2)
    (fun d => do
      let bound ← withinReceiver s a d
      let access ← through s e a.1 (s.kind d == some true) [] a.2
      return ⟨bound.down,access.down⟩) (r.outputs a ++ r.writes a)
  return ⟨.inr (.inr ⟨outer.down.1,outer.down.2.1,owner.down,
    fun d h => outer.down.2.2 (holder a,d) h rfl,targets.down⟩)⟩

local instance (r : Route) (cell d : Slot) : Decidable (ReturnedCell r cell d) := by
  unfold ReturnedCell
  infer_instance

/-- A retained reference stays in one cell. Returning its receiver
    requires forwarding the updated cell at the same relative path. -/
def retainedView (s : Source) (e : Environment) (r : Route) (a : Slot)
    (parts : List (Slot × Path)) : (retained : Option Slot) →
    Option (PLift (match retained with
      | none => True
      | some cell =>
        r.writes a = [cell] ∧ s.kind cell = s.kind a ∧
        (∃ p, e.lookup (holder cell) = some ⟨some (.input p),[],true⟩) ∧
        (if (r.outputs (holder cell)).isEmpty then ∀ d ∈ r.outputs a, WithinReceiver s cell d
         else ∀ x ∈ parts, x.2 = [] ∧ s.kind x.1 = s.kind cell ∧ ReturnedCell r cell x.1)))
  | none => some ⟨trivial⟩
  | some cell => do
    let writes ← require (r.writes a = [cell] ∧ s.kind cell = s.kind a)
    let root ← inputRoot e (holder cell)
    if h : (r.outputs (holder cell)).isEmpty then
      let bounds ← each _ (withinReceiver s cell) (r.outputs a)
      return ⟨writes.down.1,writes.down.2,root.down,by rw [ite_eq_left h]; exact bounds.down⟩
    else
      let forwarded ← require (∀ x ∈ parts, x.2 = [] ∧ s.kind x.1 = s.kind cell ∧ ReturnedCell r cell x.1)
      return ⟨writes.down.1,writes.down.2,root.down,by rw [ite_eq_right h]; exact forwarded.down⟩

def view (s : Source) (e : Environment) (r : Route) (a : Slot) (v : Reborrows) :
    Option (PLift (CanView s e r a v)) := do
  let targets := r.outputs a ++ r.writes a
  let parts ← require (r.views a = some v ∧ (s.kind a).isSome = true ∧
    e.absent a = false ∧ v.parts ≠ [] ∧ targets.Nodup ∧
    targets.Perm (v.parts.map Prod.fst ++ v.retained.toList))
  let paths ← each (fun x => Side.behind ∉ x.2 ∨ v.guarded s e r a x) (viewPath s e r a v) v.parts
  let disjoint ← require ((∀ x ∈ v.parts,
    (s.kind x.1).isSome = true ∧ (s.kind x.1 = some true → s.kind a = some true)) ∧
    (∀ x ∈ v.parts, ∀ y ∈ v.parts, x.1 ≠ y.1 → s.kind x.1 = some true →
      ¬ x.2 <+: y.2 ∧ ¬ y.2 <+: x.2))
  let used ← viewSource s e r a
  let retained ← retainedView s e r a v.parts v.retained
  return ⟨by
    obtain ⟨lookup,kind,present,ne,nodup,perm⟩ := parts.down
    exact ⟨lookup,kind,present,ne,nodup,perm,fun x hx => ⟨paths.down x hx,disjoint.down.1 x hx⟩,
      disjoint.down.2,used.down,retained.down⟩⟩

def Obligation (s : Source) (e : Environment) (r : Route) (a : Slot) (req : Requirement) : Prop :=
  FromInput r a ∧ match req with
    | .extract => CanExtract s e r a
    | .unread => Discards s r a = true
    | .views spec => CanView s e r a spec
    | .install i => CanInstall s e r a i
    | .region region => ∃ o, e.lookup a = some o ∧ Ready e o ∧ WithinRegion s e a o.root (some region)
    | .outsideFrame =>
      (e.absent a = true ∧ e.lookup a = none) ∨
        ∃ o root, e.lookup a = some o ∧ Ready e o ∧ o.root = some root

set_option synthInstance.maxSize 512 in
local instance (s : Source) (e : Environment) (r : Route) (a : Slot) :
    Decidable (CanExtract s e r a) := by
  unfold CanExtract
  infer_instance

def obligation (s : Source) (e : Environment) (r : Route) (a : Slot) :
    (req : Requirement) → Option (PLift (Obligation s e r a req))
  | .extract => do
    let source ← require (FromInput r a)
    let checked ← require (CanExtract s e r a)
    return ⟨source.down,checked.down⟩
  | .unread => do
    let source ← require (FromInput r a)
    let drop ← require (Discards s r a = true)
    return ⟨source.down,drop.down⟩
  | .views v => do
    let source ← require (FromInput r a)
    let valid ← view s e r a v
    return ⟨source.down,valid.down⟩
  | .region n => do
    let source ← require (FromInput r a)
    match h : e.lookup a with
    | some o =>
      let ok ← ready e o
      let bounds ← within s e a o.root (some n)
      return ⟨source.down,o,h,ok.down,bounds.down⟩
    | none => none
  | .outsideFrame => do
    let source ← require (FromInput r a)
    match h : e.lookup a with
    | some o =>
      let ok ← ready e o
      match outside : o.root with
      | some root => return ⟨source.down,.inr ⟨o,root,h,ok.down,outside⟩⟩
      | none => none
    | none =>
      let absent ← require (e.absent a = true)
      return ⟨source.down,.inl ⟨absent.down,h⟩⟩
  | .install cell => do
    let source ← require (FromInput r a)
    let valid ← install s e r a cell
    return ⟨source.down,valid.down⟩

/-- Compare two candidate sources for the same result component.
    Other components place no requirements on one another. -/
def agree (s : Source) (e : Environment) (_r : Route) (p q : Slot × Slot) :=
  p.2 = q.2 → p.1 ≠ q.1 → CompatibleSources s e p.1 q.1 p.2

def agreement (s : Source) (e : Environment) (r : Route) (p q : Slot × Slot) :
    Option (PLift (agree s e r p q)) := do
  if h : p.2 = q.2 ∧ p.1 ≠ q.1 then
    let kinds ← require (s.kind p.1 = some false ∧ s.kind p.2 = some false)
    if missing : e.omitted p.1 then
      return ⟨fun _ _ => ⟨kinds.down.1,kinds.down.2,.inl missing⟩⟩
    let present ← require (e.absent p.1 = false)
    match hp : e.lookup p.1 with
    | none => none
    | some a =>
      if missing : e.omitted q.1 then
        return ⟨fun _ _ => ⟨kinds.down.1,kinds.down.2,.inr ⟨present.down,a,hp,.inl missing⟩⟩⟩
      match hq : e.lookup q.1 with
      | none => none
      | some b =>
        let same ← require (a.root.map Root.group = b.root.map Root.group →
          a.root.bind s.regions.ofRoot = b.root.bind s.regions.ofRoot)
        return ⟨fun _ _ => ⟨kinds.down.1,kinds.down.2,.inr ⟨present.down,a,hp,.inr ⟨b,hq,same.down⟩⟩⟩⟩
  else
    return ⟨fun eq ne => False.elim (h ⟨eq,ne⟩)⟩

def alternatives (s : Source) (e : Environment) (r : Route) :
    Option (PLift ((r.links.map Prod.snd).Nodup ∨ Uniform s e r)) := do
  if h : (r.links.map Prod.snd).Nodup then return ⟨.inl h⟩
  let checked ← each (fun p => ∀ q ∈ r.links, agree s e r p q)
    (fun p => each (agree s e r p) (agreement s e r p) r.links) r.links
  return ⟨.inr fun a b d ha hb => checked.down (a,d) ha (b,d) hb rfl⟩

def storeBound (s : Source) (e : Environment) (r : Route) (a d : Slot) :
    Option (PLift (e.absent a = false → StoreBound s e r a d)) := do
  if present : e.absent a = false then
    match h : e.lookup a with
    | none => none
    | some o =>
      let lasts ← require (StoreLifetime s e r d o)
      let bound ← require ((s.regions.region d).isSome = true ∨
        (∀ root ∈ o.root :: transferBounds e r a s.kind, s.regions.permitsStore d root))
      return ⟨fun _ => ⟨o,h,lasts.down,bound.down⟩⟩
  else return ⟨fun bad => False.elim (present bad)⟩

set_option synthInstance.maxSize 512 in
def storeChain (s : Source) (e : Environment) (dest : Slot) :
    (child : Rattle.Language.Local) → (ks : List Key) →
    Option (PLift (StoreChain s e dest child ks))
  | _,[] => some ⟨trivial⟩
  | child,k :: ks => do
    match active : e.active k, current : e.origins child with
    | some ⟨a,false⟩,some o =>
      let step ← require (a.key = k ∧ a.child = child ∧ a.owner ≠ child ∧ a.owner ≠ dest.1 ∧
        a.mutable = true ∧ a.path.contains .behind = true ∧
        (ks = [] ∨ a.path.head? = some .behind) ∧
        o.root.isSome = true ∧ o.keys = k :: ks ∧ o.valid = true)
      let parent ← show Option (PLift ((o = originOf e a ∧ Through s e a.owner true [] a.path) ∨
          (ks = [] ∧ RetiredInput s e a o))) from do
        if h : ks = [] ∧ RetiredInput s e a o then return ⟨.inr h⟩
        let original ← require (o = originOf e a)
        let access ← through s e a.owner true [] a.path
        return ⟨.inl ⟨original.down,access.down⟩⟩
      let pre := if child == dest.1 then [.behind] else ownerPath e dest.1 child
      let path ← require (ownerPath e dest.1 a.owner = a.path ++ pre.drop 1)
      let same ← require (storedComponents s (a.owner,ownerPath e dest.1 a.owner ++ dest.2.drop 1) =
        storedComponents s dest)
      let rest ← storeChain s e dest a.owner ks
      return ⟨by
        obtain ⟨key,receiver,diff,outer,exclusive,behind,pos,root,keys,live⟩ := step.down
        exact ⟨a,o,active,current,key,receiver,diff,outer,exclusive,behind,pos,root,keys,live,
          parent.down,path.down,same.down,rest.down⟩⟩
    | _,_ => none

def projectedStore (s : Source) (e : Environment) (dest : Slot) (o : Origin) :
    Option (PLift (ProjectedStore s e dest o)) := do
  let current ← require (o.keys ≠ [] ∧ e.origins dest.1 = some o)
  let check ← storeChain s e dest dest.1 o.keys
  return ⟨current.down.1,current.down.2,check.down⟩

def storeParent (s : Source) (e : Environment) (dest : Slot) (o : Origin) :
    Option (PLift ((o.keys = [] ∧ o.root.isSome) ∨
      (dest.2.head? = some .behind ∧ Side.behind ∉ dest.2.drop 1 ∧
       ProjectedStore s e dest o))) := do
  if h : o.keys = [] ∧ o.root.isSome then return ⟨.inl h⟩
  let pos ← require (dest.2.head? = some .behind ∧ Side.behind ∉ dest.2.drop 1)
  let via ← projectedStore s e dest o
  return ⟨.inr ⟨pos.down.1,pos.down.2,via.down⟩⟩

def localStore (s : Source) (e : Environment) (dest : Slot) :
    Option (PLift (LocalStore s e dest)) := do
  match receiver : e.origins dest.1 with
  | some ⟨none,[k],true⟩ =>
    match active : e.active k with
    | some ⟨a,false⟩ =>
      let same ← require (a.key = k ∧ a.child = dest.1 ∧ a.owner ≠ dest.1 ∧ a.mutable = true ∧
        Side.behind ∉ a.path ∧ dest.2.head? = some .behind ∧ Side.behind ∉ dest.2.drop 1 ∧
        storedComponents s (a.owner,a.path ++ dest.2.drop 1) = storedComponents s dest)
      return ⟨⟨k,a,receiver,active,same.down⟩⟩
    | _ => none
  | _ => none

/-- Check each pointer crossed by the destination. For a reference-bearing
    value also check the owners and the lifetime of each present link. -/
def destination (s : Source) (e : Environment) (r : Route) :
    Option (PLift (Side.behind ∉ (if r.writesResult then r.dest.2 else []) ∨ StoreThrough s e r)) := do
  if direct : Side.behind ∉ (if r.writesResult then r.dest.2 else []) then return ⟨.inl direct⟩
  let access ← through s e r.dest.1 true [] r.dest.2
  if refs : s.contains r.dest.1 r.dest.2 then
    if let some localWrite := localStore s e r.dest then
      return ⟨.inr ⟨access.down,fun _ => .inl localWrite.down⟩⟩
    if let some ok := require (EnclosedStore s e r) then
      return ⟨.inr ⟨access.down,fun _ => .inr (.inl ok.down)⟩⟩
    let owners ← each _ (storeParent s e r.dest) (parents e r.dest.1 [] r.dest.2)
    let stores ← each (fun p : Slot × Slot => e.absent p.1 = false → StoreBound s e r p.1 p.2)
      (fun p => storeBound s e r p.1 p.2) r.links
    return ⟨.inr ⟨access.down,fun _ =>
      .inr (.inr ⟨owners.down,fun a d mem => stores.down (a,d) mem⟩)⟩⟩
  else return ⟨.inr ⟨access.down,fun bad => False.elim (refs bad)⟩⟩

def moving (s : Source) (e : Environment) (a : Input) (unread : List Slot := []) :
    Option (PLift (Moving s e a unread)) := do
  let value ← operand s e a unread
  if h : a.move && a.slot.2.contains .behind then
    let permission ← require ((s.permissions a.slot.1 a.slot.2).mutation.take = true)
    let access ← through s e a.slot.1 true [] a.slot.2
    match path : a.slot.2, src : e.origins a.slot.1 with
    | .behind :: tail, some ⟨some (.input t),ks,v⟩ =>
      let ok ← require (tail ≠ [] ∧ Side.behind ∉ tail ∧ s.kind t = some true ∧
        ∀ k ∈ ks, ∀ p ∈ (e.active k).toList, p.loan.mutable = true ∧
          Side.behind ∈ p.loan.path ∧ p.loan.owner ≠ a.slot.1)
      return ⟨by
        rw [Moving,ite_eq_left h]
        obtain ⟨field,plain,cap,lenders⟩ := ok.down
        exact ⟨value.down,permission.down,access.down,tail,t,_,path,field,plain,src,rfl,cap,lenders⟩⟩
    | _,_ => none
  else return ⟨by rw [Moving,ite_eq_right h]; exact value.down⟩

local instance (s : Source) (e : Environment) (r : Route) (d : Slot) :
    Decidable (ConstantSource s e r d) := by
  unfold ConstantSource
  infer_instance

set_option synthInstance.maxSize 512 in
def transfer (s : Source) (e : Environment) (r : Route) :
    Option (PLift (CanRoute s e r)) := do
  let args ← each (fun a => Moving s e a r.unread) (fun a => moving s e a r.unread) r.inputs
  let dest ← destination s e r
  let outputs ← alternatives s e r
  let complete ← require (∀ x ∈ (if r.writesResult then s.components r.dest else []),
    if x.1 ∈ r.inactive then s.conditional r.dest x.1 = true
    else if x.1 ∈ r.constants.map Prod.fst then x.2 = decide (x.1 ∈ r.fresh)
    else x.1 ∈ r.links.map Prod.snd)
  let links ← each (fun p : Slot × Slot => Link s e r p.1 p.2)
    (fun p => link s e r p.1 p.2) r.links
  let globals ← each (fun d : Slot =>
    r.underResult d ∧ s.kind d = some (decide (d ∈ r.fresh)) ∧
    d ∉ r.inactive ∧ ConstantSource s e r d ∧
    (d ∈ r.threads → d ∉ r.statics ∧ r.threadPath d = true ∧ s.regions.region d = none) ∧
    (d ∈ r.fresh → d ∉ r.statics ∧ d ∉ r.threads))
    (fun d => require _) (r.constants.map Prod.fst)
  let obligations ← each (fun p : Slot × Requirement => Obligation s e r p.1 p.2)
    (fun p => obligation s e r p.1 p.2) r.requires
  return ⟨by
    refine ⟨args.down,dest.down,outputs.down,?_,?_,globals.down,?_⟩
    · intro x mem
      have ok := complete.down x mem
      split <;> rename_i inactive
      · rwa [ite_eq_left inactive] at ok
      rw [ite_eq_right inactive] at ok
      split <;> rename_i constant
      · rwa [ite_eq_left constant] at ok
      rw [ite_eq_right constant] at ok
      obtain ⟨⟨a,d⟩,m,eq⟩ := List.mem_map.mp ok
      exact ⟨a,by simpa using (show d = x.1 from eq) ▸ m⟩
    · exact fun a d mem => links.down (a,d) mem
    · exact fun a req mem => obligations.down (a,req) mem⟩

end Rust.Coverage.Origins
