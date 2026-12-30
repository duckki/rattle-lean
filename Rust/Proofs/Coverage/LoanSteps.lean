-- Local: Replay loans against their parent origins and collect escaping input roots.
module

public import Rust.Proofs.Coverage.OriginTransfers
public import Rust.Proofs.BorrowSafety.Steps

@[expose] public section
namespace Rust.Coverage.Origins
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow Rattle.Typing
open Rattle.Language (Function)

deriving instance DecidableEq for Loan, Active

/-- The checker produces the premise, independently of whether the client
    has supplied it. An empty list discharges the result lifetime check. -/
structure Derived (s : Source) (P : Prop) where
  inputs : List Nat
  proof : (∀ i ∈ inputs, s.outlivesResult i) → P
  stores : List (Slot × Slot)

def Derived.done {s P} (h : P) : Derived s P := ⟨[],fun _ => h,[]⟩

def Derived.and {s P Q} (a : Derived s P) (b : Derived s Q) : Derived s (P ∧ Q) :=
  ⟨a.inputs ++ b.inputs, fun h =>
    ⟨a.proof fun i m => h i (List.mem_append_left _ m),
     b.proof fun i m => h i (List.mem_append_right _ m)⟩,a.stores ++ b.stores⟩

def Derived.map {s P Q} (a : Derived s P) (k : P → Q) : Derived s Q :=
  ⟨a.inputs,fun h => k (a.proof h),a.stores⟩

def collect {s} {α : Type} (P : α → Prop) (test : (x : α) → Option (Derived s (P x))) :
    (xs : List α) → Option (Derived s (∀ x ∈ xs, P x))
  | [] => some (.done (by simp))
  | x :: xs => do
    let head ← test x
    let tail ← collect P test xs
    return (head.and tail).map List.forall_mem_cons.mpr

def resultInput (s : Source) (n : Nat) (a : Slot) :
    Option (Derived s (a.1 < n ∧ s.outlivesResult a.1)) :=
  if h : a.1 < n then some ⟨[a.1],fun bounds => ⟨h,bounds _ (.head _)⟩,[]⟩ else none

def resultChoices (s : Source) (n : Nat) :=
  collect (fun a : Slot => a.1 < n ∧ s.outlivesResult a.1) (resultInput s n)

def allowedRoot (s : Source) (n : Nat) (x : Slot) :
    (root : Root) → Option (Derived s (root.Within n ∧ root.MayReturn s x))
  | .input a => resultInput s n a
  | .choices a rest =>
    (resultChoices s n (a :: rest)).map fun d => d.map fun h =>
      ⟨fun p m => (h p m).1, fun p m => (h p m).2⟩
  | .provider key =>
    if h : n < key.1 ∧ key ∈ s.resultAddresses ∧ s.addressOrigin x.1 key = some none then
      some (.done h)
    else none
  | .static => if h : s.kind x = some false then some (.done ⟨trivial,h⟩) else none
  | .fresh => some (.done ⟨trivial,trivial⟩)
  | .thread => none

def resultLender (s : Source) (n : Nat) :
    (r : Option Root) → Option (Derived s (SupportsResult s n r))
  | some (.input x) => resultInput s n x
  | some (.choices x rest) => resultChoices s n (x :: rest)
  | some (.provider key) =>
    if h : n < key.1 ∧ key ∈ s.resultAddresses ∧ s.addressOrigin n key = some none then
      some (.done h)
    else none
  | some .static | some .fresh => some (.done trivial)
  | none | some .thread => none

def resultRegion (s : Source) (e : Environment) (slot : Slot) (root : Root) (dest : Option Nat) :
    Option (Derived s (WithinRegion s e slot (some root) dest true)) := do
  let ordinary ← within s e slot (some root) dest
  match h : e.lenders slot s.kind with
  | [] => return .done (by
      have ok := ordinary.down
      rw [WithinRegion,h] at ok ⊢
      exact ok)
  | a :: rest =>
    let limits ← if named : dest.isSome = true then
        some (Derived.done (s := s) (P := dest.isSome = true ∨
          ∀ r ∈ a :: rest, SupportsResult s slot.1 r) (.inl named))
      else
        (collect (SupportsResult s slot.1) (resultLender s slot.1) (a :: rest)).map
          (·.map Or.inr)
    return limits.map fun covered => by
      have ok := ordinary.down
      rw [WithinRegion,h] at ok ⊢
      exact ⟨ok.1,covered,ok.2.2⟩

def ResultSlot (s : Source) (n : Nat) (e : Environment) (i : Nat) (x : Slot) :=
  if s.conditional (i,[]) x && e.absent x then e.lookup x = none
  else EscapesAt s n e x

def resultSlot (s : Source) (n : Nat) (e : Environment) (i : Nat) (x : Slot) :
    Option (Derived s (ResultSlot s n e i x)) := do
  if absent : s.conditional (i,[]) x && e.absent x then
    let empty ← require (e.lookup x = none)
    return .done (by rw [ResultSlot,ite_eq_left absent]; exact empty.down)
  else
    match h : e.lookup x with
    | none => none
    | some o =>
      let use ← ready e o
      match r : o.root with
      | none => none
      | some root =>
        let scope ← allowedRoot s n x root
        let bounds ← resultRegion s e x root (s.regions.region x)
        return (scope.and bounds).map fun ok => by
          rw [ResultSlot,ite_eq_right absent]
          exact ⟨o,root,h,use.down,r,ok.1.1,ok.1.2,ok.2⟩

theorem component {s : Source} {i : Nat} {p : Path} {m : Bool} (h : s.kind (i,p) = some m) :
    ((i,p),m) ∈ s.components (i,[]) := by
  unfold Source.components
  refine List.mem_filter.mpr ⟨?_,by simp [Under]⟩
  cases p with
  | nil =>
    have eq : s.reference i = some m := h
    simp [eq]
  | cons head tail =>
    have eq : (s.fields i).lookup (head :: tail) = some m := h
    obtain ⟨before,after,eq,_⟩ := List.lookup_eq_some_iff.mp eq
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨(head :: tail,m),by simp [eq],rfl⟩

def result (s : Source) (n : Nat) (e : Environment) (i : Nat) :
    Option (Derived s (AllowedAt s n e (.giveBack i))) := do
  let arity ← require (i = n)
  let checked ← collect (fun item : Slot × Bool => ResultSlot s n e i item.1)
    (fun item => resultSlot s n e i item.1) (s.components (i,[]))
  return checked.map fun ok =>
    ⟨arity.down,fun p m h => ok ((i,p),m) (component h)⟩

/-- Finite support for the active loan map. Storage-dead checks may only
    ignore keys proved inactive. -/
def Tracked (e : Environment) (keys : List Key) :=
  ∀ k a, e.active k = some a → k ∈ keys

def track (keys : List Key) : Step → List Key
  | .borrow a | .borrowParts a .. | .borrowField a .. | .borrowProduct a .. | .reserve a | .activate a => a.key :: keys
  | _ => keys

theorem Tracked.step {e keys} (seen : Tracked e keys) (x : Step) :
    Tracked (update e x) (track keys x) := by
  intro k a h
  cases x with
  | read i path mode => cases mode <;> exact seen _ _ h
  | borrow loan | borrowParts loan _ _ | borrowField loan _ _ | borrowProduct loan _ _ | reserve loan | activate loan =>
    by_cases eq : k = loan.key
    · exact List.mem_cons.mpr (.inl eq)
    · apply List.mem_cons_of_mem
      exact seen k a (by simpa [update,issue,eq] using h)
  | finish i j =>
    by_cases eq : k = j
    · simp [update,expire,eq] at h
    exact seen k a (by simpa [update,expire,eq] using h)
  | route r =>
    obtain ⟨prev,hit,_⟩ := transferActive.origin (recent := e.recent) (r := r) (active := e.active) h
    exact seen k prev hit
  | _ => exact seen _ _ h

/-- Record the exact component pairs used for unregioned indirect
    stores. These are search hints. A proposal using only these pairs
    must still pass the complete checker with that smaller contract.
    Include all retained lenders as well as the direct value. A joined
    origin in either position contributes every alternative. -/
def observedStores (s : Source) (e : Environment) (r : Route) : List (Slot × Slot) :=
  if s.regions.stores.isEmpty || !r.writesResult || !r.dest.2.contains .behind ||
      !s.contains r.dest.1 r.dest.2 || (localStore s e r.dest).isSome then []
  else r.links.flatMap fun (a,d) =>
    if e.absent a || (s.regions.region d).isSome then []
    else ((e.lookup a).bind (·.root) :: transferBounds e r a s.kind).flatMap fun root =>
      root.toList.flatMap fun u => u.slots.map fun p => (p,d)

def checkStep (s : Source) (n : Nat) (e : Environment) (keys : List Key) (seen : Tracked e keys) :
    (x : Step) → Option (Derived s (AllowedAt s n e x))
  | .read i p m => do return .done (← moving s e ⟨(i,p),m⟩).down
  | .inspect i p | .header i p => do return .done (← operand s e ⟨(i,p),true⟩).down
  | .write i p => do return .done (← reachable s e i p true).down
  | .borrow a => do return .done (← borrow s e a).down
  | .borrowParts a p ps => do
    let parts ← require (loanParts s a p ps = true)
    let first ← borrow s e a
    if all : (p :: ps).all fun q => (through s e a.owner a.mutable [] q).isSome then
      return .done ⟨parts.down,first.down,fun q mem =>
        (Option.isSome_iff_exists.mp (List.all_eq_true.mp all q mem)).choose.down⟩
    else none
  | .borrowField a h t => do return .done (← borrowField s e a (h :: t)).down
  | .borrowProduct a pre dest => do
    let product ← require (productLoan s a pre dest = true)
    return .done ⟨product.down,(← borrowField s e a dest).down⟩
  | .reserve a => do
    let cap ← require (a.mutable = true)
    return .done ⟨cap.down,(← borrow s e a).down⟩
  | .activate a => do
    let original ← require (e.active a.key = some ⟨a,true⟩ ∧
      e.origins a.child = some (originOf e a))
    return .done ⟨original.down.1,original.down.2,(← through s e a.owner true [] a.path).down⟩
  | .retain a => do
    return .done (← require (e.active a.key = some ⟨a,false⟩ ∧ a.mutable = true ∧
      e.recent.any (narrowerThan a) = true)).down
  | .finish i k => do
    match h : e.active k with
    | some ⟨a,r⟩ =>
      let ok ← require (if s.regions.lasting.contains k then False else a.owner = i)
      let free ← require (k ∉ e.pins.map Prod.fst)
      let full ← require (k ∉ e.holes.map Prod.fst)
      return .done ⟨a,r,h,ok.down,free.down,full.down⟩
    | none => none
  | .route r => do
    let ok ← transfer s e r
    return ⟨[],fun _ => ok.down,observedStores s e r⟩
  | .giveBack i => result s n e i
  | .deinit i path => do
    let owned ← require (Side.behind ∉ path)
    let ok ← require (∀ k ∈ keys, ∀ a ∈ (e.active k).toList,
      a.loan.owner = i → Side.behind ∈ a.loan.path ∨
        (¬ path <+: a.loan.path) ∧ ¬ a.loan.path <+: path)
    return .done ⟨owned.down,fun k a h => ok.down k (seen k a h) a (by simp [h])⟩
  | .destroy i path => do
    let access ← through s e i true [] path
    let value ← operand s e ⟨(i,path),true⟩
    match eq : path with
    | .behind :: tail =>
      let plain ← require (Side.behind ∉ tail)
      match h : e.origins i with
      | some ⟨some (.input t),ks,v⟩ =>
        let lenders ← require (s.kind t = some true ∧ ∀ k ∈ ks, ∀ a ∈ (e.active k).toList,
          a.loan.mutable = true ∧ Side.behind ∈ a.loan.path ∧ a.loan.owner ≠ i)
        return .done ⟨access.down,value.down,tail,_,eq,plain.down,h,
          .inl ⟨t,rfl,lenders.down⟩⟩
      | some ⟨none,ks,v⟩ =>
        if let some owned := localStore s e (i,path) then
          return .done ⟨access.down,value.down,tail,_,eq,plain.down,h,
            .inr ⟨rfl,.inl owned.down⟩⟩
        let clear ← require (s.contains i path = false ∧ PlainLenders s.contains e.active i ks)
        return .done ⟨access.down,value.down,tail,_,eq,plain.down,h,
          .inr ⟨rfl,.inr clear.down⟩⟩
      | _ => none
    | _ => none

/-- Expiration changes only validity. Compute that flag separately so
    looking up the root or the key list never re-tests older expirations. -/
def advanceEnv (e : Environment) (x : Step) : Environment :=
  match x with
  | .finish _ k =>
      {expire e k with lookup := fun t =>
        (e.lookup t).map fun o => {o with valid := if k ∈ o.keys then false else o.valid}}
  | _ => update e x

theorem advanceEnv_eq (e : Environment) (x : Step) : advanceEnv e x = update e x := by
  cases x <;> try rfl
  rename_i i k
  simp only [advanceEnv,update,expire,Environment.mk.injEq,and_true]
  funext t
  cases h : e.lookup t with
  | none => rfl
  | some o =>
    by_cases hit : k ∈ o.keys <;> simp [hit]

/-- Replay the interference check using the same active keys as the
    regular loan history. No separate lifetime schedule is permitted. -/
def storage (s : Source) (e : Environment) (keys : List Key) (seen : Tracked e keys)
    (x : Step) : Option (PLift (CompatibleStorage s.storageGroups e.active x)) := do
  if empty : s.storageGroups = [] then return ⟨by simp [CompatibleStorage,empty]⟩
  let ok ← require (∀ k ∈ keys, ∀ a ∈ (e.active k).toList,
    ∀ group ∈ s.storageGroups, (group.any fun p => p.1 == a.loan.owner) = true →
      ∀ event ∈ x.events, compatibleAccess group a event = true)
  return ⟨fun k a eq => ok.down k (seen k a eq) a (by simp [eq])⟩

def follows (s : Source) (f : Function) (e : Environment) (keys : List Key)
    (seen : Tracked e keys) : (xs : List Step) → Option (Derived s (Follows s f e xs))
  | [] => some (.done trivial)
  | x :: xs => do
    let localStep ← checkStep s f.parameters.length e keys seen x
    let shared ← storage s e keys seen x
    let safe ← require (e.scope = none → retiring s x = true)
    let head := localStep.map fun ok => jointStep_iff.mpr ⟨ok,shared.down,safe.down⟩
    let tail ← follows s f (advanceEnv e x) (track keys x)
      (by rw [advanceEnv_eq]; exact seen.step x) xs
    return head.and (tail.map fun ok => by rwa [advanceEnv_eq] at ok)

/-- Replay a complete sequence from the declared argument origins.
    A successful check with no outstanding result bounds needs no
    additional assumptions about the caller's lifetimes. -/
theorem follows_initial {s : Source} {f : Function} {xs : List Step}
    (ok : (follows s f (initial s f) [] (by intro k a h; contradiction) xs).map
      Derived.inputs = some []) : Follows s f (initial s f) xs := by
  obtain ⟨cert,_,empty⟩ := Option.map_eq_some_iff.mp ok
  exact cert.proof (by simp [empty])

end Rust.Coverage.Origins
