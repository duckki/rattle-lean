-- Local: Check imported calls and control-flow invariants before type substitution.
module

public import Rust.Proofs.Coverage.Symbolic
public import Rust.Proofs.Coverage.Control

@[expose] public section
namespace Rust.Coverage.Symbolic
open Rattle Rattle.Language Rattle.Sep.Statements
open Rust.Storage Rust.Storage.Linear Rust.References Rust.Transfers Rust.Borrow.Flow
open Rust.Coverage.Control (Facts active get initial)

variable {D : Declarations} {f : Language.Function} {s : Source} {hs : SymbolicHomes}
  {pc count : Nat} {q : State}

abbrev Signatures := Nat → Option (List Ty × Ty)
abbrev Methods := Method → Option (List Ty × Ty)

def noMethods : Methods := fun _ => none

/-- An import must be resolvable at the caller's substitution. In particular,
    a missing term cannot use the fallback of `resolve` to obtain a signature. -/
def specialize {α : Type} (sig : α → Option (List Ty × Ty)) (F : Frame D) (id : α) : Option (List Concrete × Concrete) := do
  let (ts,t) ← sig id
  return (← ts.mapM (concrete_type D.target F.environment),
    ← concrete_type D.target F.environment t)

def known (D : Declarations) (f : Language.Function) (t : Ty) : Bool :=
  ((local_types f).any fun u => decide (u = t)) ||
    (closed t && (concrete_type D.target [] t).isSome)

theorem known_sound {t} (ok : known D f t) (z : Instance D f) :
    concrete_type D.target z.frame.environment t = some (resolve z.frame t) := by
  suffices ∃ c, concrete_type D.target z.frame.environment t = some c by
    obtain ⟨_,h⟩ := this
    rw [resolve_eq (F := z.frame) h,h]
  rcases Bool.or_eq_true_iff.mp ok with mem | fixed
  · obtain ⟨c,ty,_⟩ := z.valid.layout t (member mem)
    exact ⟨c,ty⟩
  obtain ⟨independent,found⟩ := Bool.and_eq_true_iff.mp fixed
  rw [closed_eq _ _ [] independent]
  exact Option.isSome_iff_exists.mp found

theorem known_list {ts : List Ty} (ok : ts.all (known D f)) (z : Instance D f) :
    ts.mapM (concrete_type D.target z.frame.environment) = some (ts.map (resolve z.frame)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    simp [List.mapM_cons,known_sound head z,ih tail]

/-- Only the implementation selected by a supplied witness gets the method
    contract. A direct import keeps its own entry and has no type arguments. -/
def contracts (f : Language.Function) (args : RegisterTypes) (sig : Signatures) (methods : Methods) (F : Frame D) :
    RegisterTypes :=
  let plain := withCalls args (specialize sig F)
  {plain with fields := Positions.fields F f, calls := fun callee ts t =>
    plain.calls callee ts t ∨ ∃ m : Method, m.resolve F = some callee ∧
      specialize methods F m = some (ts,t)}

def imports (D : Declarations) (f : Language.Function) (args : RegisterTypes)
    (sig : Signatures) (methods : Methods) : Calls D f where
  inputs z := contracts f args sig methods z.frame
  exclusive i := if h : args.roots.contains i = true ∧ args.cap i = true then some ⟨fun _ => h⟩ else none
  direct := true
  cells i :=
    if h : args.roots.contains i then
      some ⟨rfl,fun _ => ⟨List.contains_iff_mem.mp h,ite_eq_left (List.contains_iff_mem.mp h)⟩⟩
    else none
  viaOwner q st raw hs :=
    match via : q.viaOwner args st raw hs with
    | some events => some ⟨events,⟨fun _ => via⟩⟩
    | none => none
  signature id := (sig id).filter fun (ts,t) => known D f t && ts.all (known D f)
  declared := by
    intro id ts t h z
    obtain ⟨atId,ok⟩ := Option.filter_eq_some_iff.mp h
    obtain ⟨ret,params⟩ := Bool.and_eq_true_iff.mp ok
    exact Or.inl ⟨rfl,by simp [specialize,atId,known_list params z,known_sound ret z]⟩
  abort kind :=
    if ok : args.effects (.abort kind) then some ⟨fun _ => ok⟩ else none
  methods m := (methods m).filter fun (ts,t) => known D f t && ts.all (known D f)
  selected := by
    intro m ts t h z callee found
    obtain ⟨atId,ok⟩ := Option.filter_eq_some_iff.mp h
    obtain ⟨ret,params⟩ := Bool.and_eq_true_iff.mp ok
    exact Or.inr ⟨m,found,by simp [specialize,atId,known_list params z,known_sound ret z]⟩

/-- Only local names are needed for the dispatch invariant. Substitute the
    types in the actual memory assertion at each instantiation. -/
def names (hs : SymbolicHomes) : Homes := hs.map fun (a,_) => (a,a,.scalar .unit)

def incoming (hs : SymbolicHomes) (q : State) (facts : Facts) (j : Nat) : State :=
  Control.incoming (names hs) q facts j

theorem provides {out xs pins links domains marks reserved}
    (ok : Control.provides (names hs) q out xs pins links domains marks reserved)
    (z : Instance D f) : Provides (homes hs z) out (Control.state (names hs) q xs pins links domains marks reserved) := by
  obtain ⟨live,slots,rest⟩ := Control.provides_sound ok
  refine ⟨live,?_,rest⟩
  intro a mem
  obtain ⟨⟨x,t⟩,m,rfl⟩ := List.mem_map.mp mem
  exact slots (x,x,.scalar .unit) (List.mem_map.mpr ⟨(x,t),m,rfl⟩)

def exits (D : Declarations) (f : Language.Function) (s : Source)
    (hs : SymbolicHomes) (q : State) (count pc : Nat) (facts : Facts) (next : List Nat) (enabled : Nat → Bool := fun _ => true) :
    Exit D f where
  edge z := successor (homes hs z) s f pc count next (fun j => [incoming hs q facts j]) enabled
  stops i := if h : targets s f count next (some i) = [] then
    some ⟨by intro z; simp [Edge.Stops,Storage.Linear.successor,h]⟩ else none
  rows := (successor [] s f pc count next (fun j => [incoming hs q facts j]) enabled).exits
  trackBounds := facts.hints.trackBounds
  exactRows _ := rfl
  transfer atRow reg k out :=
    if h : reg = pc ∧ k < count ∧ ∃ j ∈ targets s f count next atRow, s.arm j = k ∧ enabled j = true ∧
        Control.provides (names hs) (Control.atStorage q (facts.stored j)) out ((get facts j).getD []) (facts.hints.pins j) (Control.atLinks facts j)
          (Control.atDomains facts j) (facts.homeTags j) (Control.loans (names hs) q facts j) = true then
      some ⟨fun z => by
        obtain ⟨rfl,lt,j,mem,arm,yes,ok⟩ := h
        exact ⟨rfl,j,mem,arm,lt,yes,_,.head _,provides ok z⟩⟩
    else none

/-- Keep each synthetic successor distinct after consuming a common
    sequence of reads. A transfer must still choose an actual row. -/
def Exit.dropReads (dst : Exit D f) (n : Nat) : Exit D f where
  edge z := (dst.edge z).dropReads n
  rows := dst.rows.map fun (i,xs) => (i,xs.drop n)
  trackBounds := dst.trackBounds
  exactRows z := by simp only [Edge.dropReads,dst.exactRows]
  transfer
    | some i,pc,k,q => (dst.transfer (some i) pc k q).map fun p => ⟨fun z => ⟨rfl,p.down z⟩⟩
    | none,_,_,_ => none

def sharedReads (D : Declarations) (f : Language.Function) (calls : Calls D f)
    (dst : Exit D f) (fuel : Nat) (hs : SymbolicHomes) (q : State) (raw : Linear.Trace) (b : Body) :
    Option (PLift (∀ z : Instance D f, calls.Supports z → Segment z.frame (calls.inputs z) f.parameters.length
      (dst.edge z) (homes hs z) q raw b)) :=
  Control.commonReads dst.rows fun reads rows used prefixOf => do
    let p ← segment D f calls (dst.dropReads reads.length) (fuel + reads.length * 3) hs q (raw ++ reads) b
    return ⟨fun z support => .common (by rw [dst.exactRows]; exact rows) used
      (by rw [dst.exactRows]; exact prefixOf) (p.down z support)⟩

def region (D : Declarations) (f : Language.Function) (calls : Calls D f)
    (dst : Exit D f) (fuel : Nat) (hs : SymbolicHomes) (q : State) (raw : Linear.Trace) (b : Body) :
    Option (PLift (∀ z : Instance D f, calls.Supports z → Segment z.frame (calls.inputs z) f.parameters.length
      (dst.edge z) (homes hs z) q raw b)) :=
  segment D f calls dst fuel hs q raw b <|> sharedReads D f calls dst fuel hs q raw b <|> do
    match rows : dst.rows with
    | (mid,xs) :: rest =>
      if same : ∀ r ∈ rest, ExitTrace (fun i => (dst.stops i).isSome = true) xs r then
        let p ← segment D f calls (dst.after mid) (fuel + xs.length * 3) hs q (raw ++ xs) b
        return ⟨fun z support => .choice ((dst.exactRows z).trans rows)
          (fun r mem => (same r mem).weaken fun _ ok =>
            (Option.isSome_iff_exists.mp ok).choose.down z) (p.down z support)⟩
      else none
    | [] => none

def row (D : Declarations) (f : Language.Function) (s : Source) (calls : Calls D f)
    (count pc : Nat) (arms : Arms) (hs : SymbolicHomes) (q : State)
    (facts : Facts) (enabled : Nat → Bool) (j : Nat) : Bool :=
  !(active facts j) || (s.accesses f j).any fun (raw,next) =>
    next.all (active facts) && (decide (enabled j = false ∨ count ≤ s.arm j) ||
      (region D f calls (exits D f s (calls.tracked hs) q count pc facts next enabled)
        ((local_types f).length * 2 + raw.length * 3 + 2) hs (incoming (calls.tracked hs) q facts j) raw
        (blockAt (s.arm j) arms)).isSome)

def ready (D : Declarations) (f : Language.Function) (s : Source) (calls : Calls D f)
    (count pc : Nat) (hs : SymbolicHomes) (q plan : State) (facts : Facts)
    (enabled : Nat → Bool) : Bool :=
  decide (enabled 0 = true ∧ 0 < count ∧ s.arm 0 = 0 ∧ (local_types f)[pc]? = some (.int .u32) ∧
    (∀ h ∈ hs, h.1 ≠ pc) ∧ q.live pc = false) && active facts 0 &&
    Control.provides (names (calls.tracked hs)) (Control.atStorage plan (facts.stored 0)) q ((get facts 0).getD []) (facts.hints.pins 0) (Control.atLinks facts 0)
      (Control.atDomains facts 0) (facts.homeTags 0) (Control.loans (names (calls.tracked hs)) plan facts 0)

def loop (D : Declarations) (f : Language.Function) (s : Source) (calls : Calls D f)
    (count pc : Nat) (arms : Arms) (hs : SymbolicHomes) (q : State) (facts : Facts)
    (enabled : Nat → Bool) : Bool :=
  let plan := Control.stableInputs f q
  ready D f s calls count pc hs q plan facts enabled && facts.keys.all (row D f s calls count pc arms hs plan facts enabled)

def loopTests (D : Declarations) (f : Language.Function) (s : Source) (calls : Calls D f)
    (count pc : Nat) (arms : Arms) (hs : SymbolicHomes) (q : State) (facts : Facts)
    (enabled : Nat → Bool) : List Bool :=
  let plan := Control.stableInputs f q
  ready D f s calls count pc hs q plan facts enabled :: facts.keys.map (row D f s calls count pc arms hs plan facts enabled)

theorem loop_sound {arms facts enabled} {calls : Calls D f}
    (ok : loop D f s calls count pc arms hs q facts enabled) (z : Instance D f) (support : calls.Supports z) :
    Dispatcher z.frame (calls.inputs z) f s count (homes hs z) q
      (toBlock pc 0 ⨾ .loop (dispatch pc arms) ⨾ .skip) := by
  simp only [loop,ready,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨initially,positive,first,reg,keep,free⟩,start⟩,init⟩,rows⟩ := ok
  let plan := Control.stableInputs f q
  have checked {j raw next} (hit : active facts j) (access : s.accesses f j = some (raw,next)) :
      (∀ k ∈ next, active facts k) ∧
      ((enabled j = false ∨ count ≤ s.arm j) ∨ (region D f calls (exits D f s (calls.tracked hs) plan count pc facts next enabled)
        ((local_types f).length * 2 + raw.length * 3 + 2) hs (incoming (calls.tracked hs) plan facts j) raw
        (blockAt (s.arm j) arms)).isSome = true) := by
    have bound : j ∈ facts.keys := List.contains_iff_mem.mp hit
    simpa only [row,hit,Bool.not_true,Bool.false_or,access,Option.any_some,
      Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] using rows j bound
  refine .loop (fun j => [incoming (calls.tracked hs) plan facts j]) enabled initially positive first (z.localTy reg) (preserve z keep) free
    ⟨_,.head _,by rw [← Calls.tracked_eq support]; exact provides init z⟩ ?_
  intro j prior events next onPath small visit access state mem
  obtain rfl := List.mem_singleton.mp mem
  have hit : active facts j := by
    clear access small onPath mem
    induction visit with
    | entry => exact start
    | edge _ heard mem ih => exact (checked ih heard).1 _ mem
  obtain ⟨p,_⟩ := Option.isSome_iff_exists.mp ((checked hit access).2.resolve_left (by simp [onPath,Nat.not_le.mpr small]))
  rw [← Calls.tracked_eq support]
  exact p.down z support

/-- Carry stable links from the entry into a stack home only if the
    same layout round-trips at every permitted substitution. -/
def spillOrigin (D : Declarations) (f : Language.Function) (t : Ty)
    (hints : Control.Hints) (q : State) (i : Local) :
    Σ o : SlotOrigin, PLift (∀ z : Instance D f, o = .plain .value ∨
      ∃ fields, o = .saved fields ∧ Write.RoundTrip (layout_for D (resolve z.frame t)) ∧
        q.records i fields) := Id.run do
  let fields := (Control.forRegister hints.links i).filter fun (_,ref) => ref.stable
  if h : fields ≠ [] ∧ q.records i fields ∧
      ((stackTypes f.body).any fun y => decide (y = t)) = true then
    return ⟨.saved fields,⟨fun z => .inr ⟨fields,rfl,z.round (member h.2.2),h.2.1⟩⟩⟩
  return ⟨.plain .value,⟨fun _ => .inl rfl⟩⟩

/-- Every proposed invariant must hold on entry and on every incoming
    edge for all admissible instances. The table includes live variant keys. -/
structure CallPlan where
  table : Control.Table
  limited : Bool
  proposal : Option Control.Proposal := none

def CallPlan.enrich (plan : CallPlan) {goal} (batch : Control.Batch goal) : CallPlan :=
  match batch.proposal () with
  | some (rows,facts) => ⟨rows,plan.limited,some facts⟩
  | none => plan

/-- Guess stable links for live stack homes from their whole stores.
    A missing source or disagreeing store discards the suggestion.
    Every incoming edge must prove the proposed contents, including
    on a loop back to the same store. -/
def withSavedLinks (f : Language.Function) (hs : SymbolicHomes)
    (facts : Control.Facts) : Control.Facts := Id.run do
  if hs.isEmpty || facts.hints.links.isEmpty then return facts
  let stores := Control.wholeStores f.body
  let known : Control.Links := hs.filterMap fun (i,_) => do
    let sources := (stores.filter (·.1 == i)).map Prod.snd
    let x :: rest := sources | none
    let ref := (facts.hints.links.lookup (x,[])).map Link.detached
    let some value := ref | none
    guard (value.stable && rest.all fun y =>
      (facts.hints.links.lookup (y,[])).map Link.detached == ref)
    return ((i,[]),value)
  if known.isEmpty then return facts
  let stored := fun j =>
    let live := (facts.rows.lookup j).getD []
    known.filter (fun ((a,_),_) => live.contains a) ++ facts.stored j
  return {facts with stored}

def prepare (replay : Option CallPlan) (D : Declarations) (f : Language.Function) (s : Source) (calls : Calls D f)
    (count : Nat) (hints : Control.Hints) :
    Nat → (hs : SymbolicHomes) → (q : State) → (b : Body) →
    Option (Control.Batch (∀ z : Instance D f, calls.Supports z → Dispatcher z.frame (calls.inputs z) f s count (homes hs z) q b))
  | 0,_,_,_ => none
  | fuel+1,hs,q,.seq (.with_storage a t b) .skip => do
    if h : (∀ u ∈ calls.tracked hs, u.1 ≠ a) ∧ ((calls.tracked hs).all fun u => (q.memory.entry u.1).avoids a) = true ∧
        f.parameters.length ≤ a ∧ q.live a = false ∧
        q.filled a = false ∧ (local_types f)[a]? = some .non_null ∧
        ((stackTypes f.body).any fun y => decide (y = t)) = true then
      let p ← prepare replay D f s calls count hints fuel ((a,t) :: hs) q b
      return ⟨p.tests,p.proposal,p.omissions,fun done z support => by
        obtain ⟨fresh,unused,bound,free,empty,dest,stack⟩ := h
        obtain ⟨res,layout,_⟩ := z.home (member stack)
        have sub : hs ⊆ calls.tracked hs := fun _ h => List.mem_append_left _ h
        exact .stack (preserve z fun _ h => fresh _ (sub h))
          (by rw [← Calls.tracked_eq support]; exact fun _ _ _ mem => (keep z fresh _ _ _ mem).2)
          (by rw [← Calls.tracked_eq support]; exact clearFor z unused) bound free empty (z.pointer dest) res layout (p.finish done z support)⟩
    else none
  | fuel+1,hs,q,.seq (.store (.deref (.copy a) t) (.copy i)) tail => do
    if h : (hs.any fun u => decide (u = (a,t))) = true ∧
        ((stackTypes f.body).any fun y => decide (y = t)) = true ∧ i < f.parameters.length ∧ q.live i = true ∧
        q.filled a = false ∧ (local_types f)[i]? = some t then
      if ptr : t = .non_null ∧ q.original i = true ∧
          hints.links.any (fun entry => entry.2 == .address (identityAddress i)) = true then
        if let some holder := calls.cells i then
          let p ← prepare replay D f s calls count hints fuel hs (q.spill a i (.root i)) tail
          return ⟨p.tests,p.proposal,p.omissions,fun done z support => by
            obtain ⟨rfl,original,_⟩ := ptr
            obtain ⟨mem,stack,bound,alive,empty,dest⟩ := h
            obtain ⟨res,layout,spill⟩ := z.home (member stack)
            exact .spill (has z (member mem)) bound alive empty (z.localTy dest)
              res layout spill (.inr (.inl ⟨rfl,(holder.down.2 z).1,original,rfl⟩)) (p.finish done z support)⟩
      let ⟨origin,checked⟩ := spillOrigin D f t hints q i
      let p ← prepare replay D f s calls count hints fuel hs (q.spillAs a i origin) tail
      return ⟨p.tests,p.proposal,p.omissions,fun done z support => by
        obtain ⟨mem,stack,bound,alive,empty,dest⟩ := h
        obtain ⟨res,layout,spill⟩ := z.home (member stack)
        exact .spill (has z (member mem)) bound alive empty (z.localTy dest)
          res layout spill ((checked.down z).imp_right Or.inr) (p.finish done z support)⟩
    else none
  | _+1,hs,q,.seq (.assign pc v) (.seq (.loop (.seq (.switch op arms) .skip)) .skip) =>
    if h : v = .operand (.constant (.int .u32) 0) ∧ op = .copy pc then
      let hints := match replay with
        | none => hints
        | some p => {hints with table := some p.table}
      let facts := initial s f count hints arms (names hs)
      let facts := {facts with rows := Control.variantRows s f arms facts.rows calls.paths}
      let facts := if calls.published.isEmpty then facts else withSavedLinks f hs facts
      let basic := fun active => loop D f s calls count pc arms hs q facts active
      if let some plan := replay then
        -- The replayed table is only a candidate. The entry test and
        -- every transfer check the same facts as ordinary inference.
        let (facts,enabled) := match plan.proposal with
          | some p => (p.facts plan.table,fun j => (p.claim j).enabled)
          | none => (facts,if plan.limited then Control.available s arms else fun _ => true)
        some ⟨loopTests D f s calls count pc arms hs q facts enabled,
          fun _ => some (facts.rows,Control.propose [] q facts enabled),
          fun _ => Control.proposeOmissions s f count facts.keys enabled fun src =>
            row D f src calls count pc arms hs q facts enabled,by
          intro done
          obtain ⟨rfl,rfl⟩ := h
          apply loop_sound (facts := facts) (enabled := enabled)
          simpa [loop,loopTests,Function.comp_def] using done⟩
      else if ok : basic (fun _ => true) = true ∨ basic (Control.available s arms) = true then
        some ⟨[],fun _ => none,fun _ => [],fun _ => by
          obtain ⟨rfl,rfl⟩ := h
          exact ok.elim (fun a => loop_sound a) (fun a => loop_sound a)⟩
      else if !hs.isEmpty && facts.keys.any (fun j => !Control.available s arms j) then
        let plan := Control.withComparisons D s f arms facts
        if checked : plan.hints.trackBounds = true ∧
            loop D f s calls count pc arms hs q plan (Control.available s arms) = true then
          some ⟨[],fun _ => none,fun _ => [],fun _ => by
            obtain ⟨rfl,rfl⟩ := h
            exact loop_sound checked.2⟩
        else none
      else none
    else none
  | _,_,_,_ => none

def prologue (D : Declarations) (f : Language.Function) (s : Source) (calls : Calls D f)
    (count : Nat) (hints : Control.Hints) (fuel : Nat) (hs : SymbolicHomes) (q : State) (b : Body) :
    Option (PLift (∀ z : Instance D f, calls.Supports z →
      Dispatcher z.frame (calls.inputs z) f s count (homes hs z) q b)) := do
  let batch ← prepare none D f s calls count hints fuel hs q b
  if ok : batch.tests.all id then return ⟨batch.finish ok⟩ else none

def narrow (f : Language.Function) (i : Local) :=
  decide ((local_types f)[i]?.map (normalize f.generics) = some .non_null)

def parameters (s : Source) (f : Language.Function) : RegisterTypes where
  roots := (List.range f.parameters.length).filter fun i =>
    ((s.reference i).isSome || (s.ownedPath i).isSome) && narrow f i
  cap i := (s.reference i).getD (s.ownedPath i).isSome
  contents i d := if d == 0 then s.ownedPath i else none
  fields _ := []
  effects op := match op with
    | .abort kind => (Footprints.gather Footprints.aborts f.body).any fun k => decide (kind = k)
    | _ => false

/-- A wide pointer may be transported as a value. Its data field does
    not supply permission to dereference the pointer. -/
def wide (D : Declarations) (f : Language.Function) (i : Local) : Bool :=
  (local_types f)[i]?.any fun t => match variants D f.generics t with
    | some [[data,_]] => decide (normalize f.generics data = .non_null)
    | _ => false

theorem wide_sound {i} (ok : wide D f i) (z : Instance D f) : carriesPointer z.frame i := by
  simp only [wide,Option.any_eq_true] at ok
  obtain ⟨t,ty,test⟩ := ok
  split at test <;> try contradiction
  rename_i data metadata table
  have eq : resolve z.frame data = .scalar .non_null := by
    rw [← normalize_eq z.env data,of_decide_eq_true test]
    rfl
  have shape := (z.declaration (List.mem_of_getElem? ty) table).2
  simp [carriesPointer,z.localTy ty,shape,eq]

def pointers (D : Declarations) (s : Source) (f : Language.Function) : Bool :=
  (List.range f.parameters.length).all fun i =>
    !(s.reference i).isSome || narrow f i || wide D f i

theorem parameters_sound (ok : pointers D s f) (sig : Signatures) (methods : Methods) (z : Instance D f) :
    HolderParameters z.frame s f ((imports D f (parameters s f) sig methods).inputs z) := by
  refine ⟨rfl,List.Pairwise.filter _ List.nodup_range,?_,?_⟩
  · intro i mem
    obtain ⟨len,ref⟩ := List.mem_filter.mp mem
    obtain ⟨reference,ptr⟩ := Bool.and_eq_true_iff.mp ref
    refine ⟨List.mem_range.mp len,z.compatible (t := .non_null) (of_decide_eq_true ptr),?_⟩
    cases r : s.reference i with
    | some cap =>
      left
      change some cap = some ((s.reference i).getD (s.ownedPath i).isSome)
      rw [r]
      rfl
    | none =>
      have owned : (s.ownedPath i).isSome = true := by simpa [r] using reference
      right
      refine ⟨rfl,?_,owned,rfl⟩
      change (s.reference i).getD (s.ownedPath i).isSome = true
      simpa [r] using owned
  · intro i len reference
    have repr := List.all_eq_true.mp ok i (List.mem_range.mpr len)
    simp only [reference,Bool.not_true,Bool.false_or,Bool.or_eq_true] at repr
    rcases repr with direct | data
    · exact .inl (List.mem_filter.mpr ⟨List.mem_range.mpr len, Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr (.inl reference),direct⟩⟩)
    · exact .inr (wide_sound data z)

/-- A direct borrow does not depend on the size of any type parameter.
    Propose its address only at projected uses. A unique assignment is
    a search hint. All control-flow edges must supply the same address. -/
def projectedBorrows (f : Language.Function) (prior : Control.Links) : Control.Links :=
  let refs := (Positions.uses f).filterMap fun (p,x) => do
    let (i,_,_ :: _) ← Positions.name p | none
    guard x.isNone
    return i
  if refs.isEmpty then [] else
    let defs := Footprints.gather Control.definitions f.body
    defs.filterMap fun (i,stmt) => do
      let .assign _ (.address_of p@(.deref (.copy base) _)) := stmt | none
      guard (refs.contains i && i ≥ f.parameters.length && base ≥ f.parameters.length &&
        (prior.lookup (i,[])).isNone && defs.countP (fun t => t.1 == i) == 1)
      return ((i,[]),Link.address ⟨base,0,p⟩)

/-- A candidate alias has the same register identity at every substitution.
    Control.provides checks it on every incoming edge, including back edges. -/
def inputHints (f : Language.Function) (args : RegisterTypes) (hints : Control.Hints) :=
  let aliases := Footprints.spilledPointers f.body args.roots
  let uses := (Positions.uses f).filterMap fun (p,_) => (Positions.name p).map Prod.fst
  let links := aliases.filterMap fun (x,r,_) =>
    if !uses.contains x || (hints.links.lookup (x,[])).isSome then none
    else some ((x,[]),Link.address (identityAddress r))
  let proposed := hints.links ++ links
  {hints with links := proposed ++ projectedBorrows f proposed}

def checkCalls (image : MIR) (s : Source) (f : Language.Function) (sig : Signatures)
    (count : Nat) (methods : Methods := noMethods) (hints : Control.Hints := {}) :=
  let D := Linked.declarations image
  let calls := imports D f (parameters s f) sig methods
  let fuel := (local_types f).length * 2 + 2
  decide ((Linked.entries image).map Prod.fst).Nodup && pointers D s f &&
    ((prologue D f s calls count (inputHints f (parameters s f) hints) fuel [] (start f.parameters.length) f.body).isSome ||
      (Linear.trace (s.accesses f)).any fun raw =>
        (program D f calls (fuel + raw.length * 3) []
          (start f.parameters.length) raw f.body).isSome)

def UniformCalls (image : MIR) (s : Source) (f : Language.Function) (sig : Signatures)
    (methods : Methods := noMethods) :=
  ∀ z : DirectInstance image.program.declarations f,
    WellTyped z.val.frame s f (.registers (contracts f (parameters s f) sig methods z.val.frame))

theorem calls_sound {image sig methods hints} (ok : checkCalls image s f sig count methods hints) :
    UniformCalls image s f sig methods := by
  simp only [checkCalls,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Option.any_eq_true,
    Option.isSome_iff_exists] at ok
  obtain ⟨⟨unique,params⟩,proof⟩ := ok
  unfold UniformCalls
  rw [← Linked.declarations_eq unique]
  rintro ⟨z,flat⟩
  refine ⟨parameters_sound params sig methods z,?_⟩
  rcases proof with ⟨dispatcher,_⟩ | ⟨raw,row,body,_⟩
  · exact .dispatcher .registers (dispatcher.down z (Calls.noRequests rfl rfl rfl rfl rfl rfl rfl rfl rfl z rfl (fun _ => flat)))
  · exact .linear (.registers _) (.flat (Linear.trace_sound row)) (body.down z (Calls.noRequests rfl rfl rfl rfl rfl rfl rfl rfl rfl z rfl (fun _ => flat)))

def taskCount (p : Option CallPlan) : Nat :=
  (p.map fun plan => plan.table.length + 2).getD 1

def callTests (plan : Option CallPlan) (image : MIR) (s : Source) (f : Language.Function)
    (sig : Signatures) (count : Nat) (methods : Methods) (hints : Control.Hints) : List Bool :=
  match plan with
  | none => [checkCalls image s f sig count methods hints]
  | some p =>
    let D := Linked.declarations image
    let calls := imports D f (parameters s f) sig methods
    let facts := inputHints f (parameters s f) hints
    let fuel := (local_types f).length * 2 + 2
    match prepare (some p) D f s calls count facts fuel [] (start f.parameters.length) f.body with
    | none => [false]
    | some batch => (decide ((Linked.entries image).map Prod.fst).Nodup && pointers D s f) :: batch.tests

theorem callTests_sound {image sig methods hints plan}
    (ok : (callTests plan image s f sig count methods hints).all id = true) :
    UniformCalls image s f sig methods := by
  cases plan with
  | none => exact calls_sound (by simpa [callTests] using ok)
  | some p =>
    unfold callTests at ok
    dsimp only at ok
    split at ok
    · contradiction
    · rename_i batch found
      simp only [List.all_cons,id_eq,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨unique,params⟩,rows⟩ := ok
      unfold UniformCalls
      rw [← Linked.declarations_eq unique]
      rintro ⟨z,flat⟩
      exact ⟨parameters_sound params sig methods z,.dispatcher .registers
        (batch.finish rows z (Calls.noRequests rfl rfl rfl rfl rfl rfl rfl rfl rfl z rfl (fun _ => flat)))⟩

/-- Search can fall back to the original checker for straight-line
    functions and for loops that need an additional comparison plan. -/
def proposeCalls (image : MIR) (s : Source) (f : Language.Function) (sig : Signatures)
    (count : Nat) (methods : Methods) (hints : Control.Hints) : Option CallPlan := do
  let table := (Control.initial s f count hints).rows
  let D := Linked.declarations image
  let calls := imports D f (parameters s f) sig methods
  let facts := inputHints f (parameters s f) hints
  let fuel := (local_types f).length * 2 + 2
  [false,true].findSome? fun limited => do
    let base : CallPlan := {table,limited}
    let b ← prepare (some base) D f s calls count facts fuel [] (start f.parameters.length) f.body
    let p := some (base.enrich b)
    guard ((callTests p image s f sig count methods hints).all id)
    p

end Rust.Coverage.Symbolic
