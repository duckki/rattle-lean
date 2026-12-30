-- Local: Finite support for origin, lifetime and loan observations across back edges.
module

public import Rust.Proofs.Coverage.LoanSteps

@[expose] public section
namespace Rust.Coverage.FlowCheck
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow Rust.Coverage.Origins
open Rattle.Language (Function Local)
open Rattle.Typing (Side Key)

variable {s : Source} {f : Function} {e : Environment} {x : Step} {slots : List Slot}

def focus (s : Source) (e : Environment) : Environment :=
  {e with lenders := fun slot _ => e.lenders slot s.kind}

theorem focused_through {i b pre path} :
    Through s (focus s e) i b pre path ↔ Through s e i b pre path := by
  induction path generalizing pre with
  | nil => rfl
  | cons a xs ih => cases a <;> simp only [Through,ih] <;> rfl

theorem focused_chain {dest i ks} :
    StoreChain s (focus s e) dest i ks ↔ StoreChain s e dest i ks := by
  induction ks generalizing i with
  | nil => rfl
  | cons k ks ih =>
    simp only [StoreChain,focused_through,ih]
    rfl

theorem focused_enclosing {xs} :
    enclosing (focus s e) s.kind xs = enclosing e s.kind xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs <;> try rfl
    conv => lhs; rw [enclosing]
    conv => rhs; rw [enclosing]
    rw [ih]
    rfl

theorem focused_fits {a path} : LoanFits s (focus s e) a path ↔ LoanFits s e a path := by
  unfold LoanFits
  cases s.regions.region (a.child,path) with
  | none => rfl
  | some n =>
    simp only [WithinRegion,issue,focused_enclosing]
    rfl

theorem focused_allowed : Allowed s f (focus s e) x ↔ Allowed s f e x := by
  cases x <;> simp only [Flow.Allowed,JointStep,AllowedAt,Moving,OperandTransfer,OperandOk,Reachable,CanIssue,CanIssueField,
    CanRoute,StoreThrough,Destructible,LocalStore,StoreBound,ProjectedStore,CanView,Reborrows.guarded,CanInstall,InputInstall,LocalInstall,ProjectedReceiver,focused_chain,focused_through,focused_fits] <;> rfl

theorem focus_ext {a b : Environment}
    (lookup : ∀ slot, a.lookup slot = b.lookup slot)
    (active : ∀ k, a.active k = b.active k)
    (absent : ∀ slot, a.absent slot = b.absent slot)
    (lenders : ∀ slot, a.lenders slot s.kind = b.lenders slot s.kind) (pins : a.pins = b.pins)
    (holes : a.holes = b.holes) (layout : a.unfoldings = b.unfoldings) (recent : a.recent = b.recent)
    (scope : a.scope = b.scope) (renewals : a.renewals = b.renewals) :
    focus s a = focus s b := by
  unfold focus
  rw [funext lookup,funext active,funext absent,pins,holes,layout,recent,scope,renewals]
  simp only [lenders]

theorem focused_update : focus s (update (focus s e) x) = focus s (update e x) := by
  cases x <;> try rfl
  case read i path moved =>
    cases moved
    · rfl
    apply focus_ext <;> try rfl
    all_goals intro t <;> try rfl
    have same : owners (focus s e) i = owners e i := rfl
    by_cases lost : Under (i,path) t ∨ (path.contains .behind ∧ t.1 ∈ owners e i) <;>
      simp only [update,destroyAt,same,lost,ite_true,ite_false] <;> rfl
  case destroy i path =>
    apply focus_ext <;> try rfl
    all_goals intro t <;> try rfl
    have same : owners (focus s e) i = owners e i := rfl
    by_cases lost : Under (i,path) t ∨ (path.contains .behind ∧ t.1 ∈ owners e i) <;>
      simp only [update,destroyAt,same,lost,ite_true,ite_false] <;> rfl
  case route r =>
    have same : replacedKeys (focus s e) r = replacedKeys e r := by
      have step := returnsTo.congr (a := focus s e) (b := e) rfl (fun _ _ _ _ => rfl)
      simp only [replacedKeys,step]
      rfl
    apply focus_ext <;> try rfl
    all_goals intro t <;> try rfl
    simp only [update,writeThrough,same]
    rfl
  case deinit =>
    apply focus_ext <;> try rfl
    all_goals intro i <;> try rfl
    simp only [update,consume]
    split <;> rfl
  all_goals
    apply focus_ext <;> try rfl
    all_goals intro i <;> try rfl
    simp only [update,issue,focused_enclosing]
    rfl

theorem focused_follows {xs} : Follows s f (focus s e) xs ↔ Follows s f e xs := by
  induction xs generalizing e with
  | nil => rfl
  | cons x xs ih =>
    rw [Follows,Follows,focused_allowed,← ih (e := update (focus s e) x),focused_update,ih]

def Blank (s : Source) (e : Environment) (t : Slot) :=
  e.lookup t = none ∧ e.absent t = false ∧ e.lenders t s.kind = []

def Supported (s : Source) (e : Environment) (slots : List Slot) :=
  ∀ t, t ∉ slots → Blank s e t

def arguments (s : Source) (n : Nat) :=
  s.addressBindings.map Prod.fst ++
    (List.range n).flatMap fun i => (s.components (i,[])).map Prod.fst

theorem start_supported : Supported s (initial s f) (arguments s f.parameters.length) := by
  rintro ⟨i,path⟩ outside
  refine ⟨?_,rfl,rfl⟩
  obtain ⟨unbound,missing⟩ := not_or.mp (mt List.mem_append.mpr outside)
  have no : s.address (i,path) = none := by
    have empty : s.addressBindings.filter (·.1 == (i,path)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x mem hit
      exact unbound (List.mem_map.mpr ⟨x,mem,eq_of_beq hit⟩)
    simp [Source.address,empty]
  simp only [initial,initialAt]
  have empty : (if i < f.parameters.length then
      (s.kind (i,path)).map (fun _ => Origin.mk (some (.input (i,path))) [] true)
    else none) = none := by
    split
    · rename_i bound
      cases ref : s.kind (i,path) with
      | none => rfl
      | some m =>
        exact False.elim (missing (List.mem_flatMap.mpr
          ⟨i,List.mem_range.mpr bound,List.mem_map.mpr ⟨_,component ref,rfl⟩⟩))
    · rfl
  rw [empty]
  simp [Source.addressOrigin,no]

def extend (layout : Family.Unfoldings) (slots : List Slot) (a : Loan) (dest : Path) :=
  (a.child,dest) :: ((Family.exposures layout a).map
    (fun entry => (a.child,dest ++ .behind :: entry.1)) ++ (slots.filter fun t => t.1 == a.owner && a.path.isPrefixOf t.2).map
    (fun t => (a.child,dest ++ .behind :: t.2.drop a.path.length))) ++ slots

theorem Supported.issue {a b dest} (h : Supported s e slots) :
    Supported s (Flow.issue e a b dest) (extend e.unfoldings slots a dest) := by
  rintro ⟨i,path⟩ out
  have miss : (i,path) ∉ slots := fun mem => out (List.mem_append_right _ mem)
  by_cases k : i = a.child ∧ dest <+: path
  · obtain ⟨rfl,tail,rfl⟩ := k
    cases tail with
    | nil => exact False.elim (out (by simp [extend]))
    | cons side tail =>
      cases side <;> try simp [Blank,Flow.issue]
      have none : (Family.exposures e.unfoldings a).lookup tail = none := by
        cases result : (Family.exposures e.unfoldings a).lookup tail with
        | none => rfl
        | some root =>
          obtain ⟨before,after,eq,_⟩ := List.lookup_eq_some_iff.mp result
          exact False.elim (out (by simp [extend,eq]))
      have old : (a.owner,a.path ++ tail) ∉ slots := by
        intro mem
        apply out
        apply List.mem_append_left
        apply List.mem_cons_of_mem
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem,by simp⟩,by simp⟩
      have empty := h _ old
      simp [Blank] at empty
      simp [Family.sourcePath,none]
      exact empty
  · simpa [Blank,Flow.issue,k] using h _ miss

def resultSlots (r : Route) (slots : List Slot) :=
  (r.links.map Prod.snd ++ r.inactive ++ r.fresh ++ r.statics ++ r.threads) ++ slots

theorem Supported.route (h : Supported s e slots) (r : Route) :
    Supported s (Flow.route e r) (resultSlots r slots) := by
  intro t out
  simp only [resultSlots,List.mem_append,not_or] at out
  obtain ⟨⟨⟨⟨⟨links,inactive⟩,fresh⟩,statics⟩,threads⟩,missing⟩ := out
  have empty := h t missing
  have no : (r.links.find? (fun p => p.2 == t)) = none := by
    apply List.find?_eq_none.mpr
    intro a m
    exact fun eq => links (List.mem_map.mpr ⟨a,m,beq_iff_eq.mp eq⟩)
  obtain ⟨v,a,b⟩ := empty
  simp only [Blank,Flow.route,no,inactive,fresh,statics,threads,v,a,b]
  simp

def reflected (e : Environment) (r : Route) (slots : List Slot) : List Slot :=
  let range := resultSlots r slots
  if r.dest.2.head? == some .behind then
    range ++ (owners e r.dest.1).flatMap fun i =>
      (range.filter (·.1 == r.dest.1)).map (fun t => (i,ownerPath e r.dest.1 i ++ t.2.drop 1))
  else range

theorem outside_view {r : Route} {t : Slot} (h : t ∉ reflected e r slots) :
    (if r.writesResult then view e r.dest else id) t ∉ resultSlots r slots := by
  have old : t ∉ resultSlots r slots := by
    intro m
    apply h
    unfold reflected
    split
    · exact List.mem_append_left _ m
    · exact m
  split
  · unfold Flow.view
    split
    · exact old
    split
    · rename_i visible
      simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at visible
      dsimp only
      split
      · rename_i starts
        intro m
        apply h
        simp only [reflected,visible.1.1,beq_self_eq_true,ite_true]
        apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨_,visible.1.2,List.mem_map.mpr
          ⟨_,List.mem_filter.mpr ⟨m,by simp⟩,?_⟩⟩
        have pre : ownerPath e r.dest.1 t.1 <+: t.2 :=
          (List.prefix_append _ _).trans (List.isPrefixOf_iff_prefix.mp starts)
        obtain ⟨rest,eq⟩ := pre
        refine Prod.ext rfl ?_
        simp [← eq]
      · exact old
    · exact old
  · exact old

-- Locations reached through an installed reference are computed from
-- the pre-call receiver, just like the original simultaneous transfer.
def written (e : Environment) : Slot × Requirement → Option Slot
  | (_,.install (i,.behind :: rest)) => do
    let some ⟨_,[k],true⟩ := e.origins i | none
    let some ⟨a,false⟩ := e.active k | none
    return (a.owner,a.path ++ rest)
  | _ => none

theorem miss_write {t : Slot} {u : Slot × Requirement} (no : written e u ≠ some t) :
    writeBack e t u = none := by
  obtain ⟨s,req⟩ := u
  cases req <;> try rfl
  rename_i cell
  obtain ⟨i,path⟩ := cell
  cases path with
  | nil => rfl
  | cons a rest =>
    cases a <;> try rfl
    simp only [written,writeBack] at no ⊢
    split <;> try rfl
    rename_i src
    split <;> try rfl
    rename_i loan atKey
    simp only [src,atKey] at no
    have ne : (t == (loan.owner,loan.path ++ rest)) = false :=
      beq_eq_false_iff_ne.mpr (fun h => no (by rw [h]; rfl))
    simp [ne,guard]

theorem no_install {r : Route} {t : Slot} (no : t ∉ r.requires.filterMap (written e)) :
    installedFrom e r t = none := by
  have absent {xs : List (Slot × Requirement)} (h : t ∉ xs.filterMap (written e)) :
      xs.findSome? (writeBack e t) = none := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have miss : written e x ≠ some t := fun eq => h (List.mem_filterMap.mpr ⟨x,by simp,eq⟩)
      have tail : t ∉ xs.filterMap (written e) := by
        intro m
        obtain ⟨a,mem,eq⟩ := List.mem_filterMap.mp m
        exact h (List.mem_filterMap.mpr ⟨a,List.mem_cons_of_mem _ mem,eq⟩)
      simp [List.findSome?,miss_write miss,ih tail]
  simp only [installedFrom,absent no]
  simp [guard]

def targets (e : Environment) (r : Route) (slots : List Slot) :=
  r.requires.filterMap (written e) ++ reflected e r slots

theorem Supported.transfer (h : Supported s e slots) (r : Route) :
    Supported s (writeThrough e r) (targets e r slots) := by
  intro t out
  simp only [targets,List.mem_append,not_or] at out
  obtain ⟨look,absent,lenders⟩ := h.route r _ (outside_view out.2)
  simp only [Blank,writeThrough,refresh.empty,no_install out.1,look,absent,lenders,Option.map_none,and_self]

def expand (e : Environment) (slots : List Slot) : Step → List Slot
  | .borrow a | .borrowParts a .. | .reserve a => extend e.unfoldings slots a []
  | .borrowField a head tail => extend e.unfoldings slots a (head :: tail)
  | .borrowProduct a _ dest => extend e.unfoldings slots a dest
  | .write i path => if path.isEmpty && e.renewals.contains i then (i,[]) :: slots else slots
  | .route r => targets e r slots
  | _ => slots

theorem Supported.consumed (h : Supported s e slots) (v : Slot) :
    Supported s (consume e v) slots := by
  intro t out
  have old := h t out
  by_cases under : Under v t <;> simp [Blank,consume,under] at old ⊢
  exact old

theorem Supported.removed (h : Supported s e slots) (v : Slot) :
    Supported s (destroyAt e v) slots := by
  intro t out
  have old := h t out
  by_cases lost : Under v t ∨ (v.2.contains .behind ∧ t.1 ∈ owners e v.1)
  · simp only [Blank,destroyAt,ite_eq_left lost,and_self]
  · simpa only [Blank,destroyAt,ite_eq_right lost] using old

theorem Supported.after (h : Supported s e slots) (x : Step) :
    Supported s (update e x) (expand e slots x) := by
  cases x with
  | read i path mode => cases mode; exact h; exact h.removed _
  | deinit i _ => exact h.consumed _
  | write i path =>
    intro t out
    simp only [expand] at out
    by_cases can : (path.isEmpty && e.renewals.contains i) = true
    · rw [ite_eq_left can,List.mem_cons,not_or] at out
      simpa only [Blank,update,renew,can,Bool.true_and,beq_iff_eq,out.1,ite_false] using h t out.2
    · rw [ite_eq_right can] at out
      simpa only [Blank,update,renew,can,Bool.false_and,Bool.false_eq_true,ite_false] using h t out
  | destroy i path => exact h.removed _
  | borrowParts a _ _ => exact h.issue (a := a) (b := false) (dest := [])
  | reserve a | borrow a | borrowField a _ _ | borrowProduct a _ _ => exact h.issue
  | route r => exact h.transfer r
  | activate a => exact fun t miss => h t miss
  | finish i k =>
    intro t out
    have old := h t out
    simp only [Blank,update,expire] at old ⊢
    rw [old.1]
    exact ⟨rfl,old.2⟩
  | _ => exact h

/-- A finite support certificate. Both new loans and references
    propagated by views are included in the next comparison. -/
structure Memory (s : Source) where
  env : Environment
  slots : List Slot
  keys : List Key
  support : Supported s env slots
  seen : Tracked env keys
  layout : env.unfoldings = s.unfoldings

def Memory.initial (s : Source) (f : Function) : Memory s :=
  ⟨Flow.initial s f,arguments s f.parameters.length,[],start_supported,by intro k a h; contradiction,rfl⟩

theorem fixed_layout (e : Environment) (x : Step) :
    (update e x).unfoldings = e.unfoldings := by
  cases x <;> try rfl
  case read mode => cases mode <;> rfl

def Memory.step (m : Memory s) (x : Step) : Memory s :=
  ⟨advanceEnv m.env x,expand m.env m.slots x,track m.keys x,
    by rw [advanceEnv_eq]; exact m.support.after x,
    by rw [advanceEnv_eq]; exact m.seen.step x,
    by rw [advanceEnv_eq,fixed_layout,m.layout]⟩

theorem Memory.advance (m : Memory s) (xs : List Step) :
    (xs.foldl Memory.step m).env = xs.foldl update m.env := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.foldl_cons]
    exact congrArg (fun e => xs.foldl update e) (advanceEnv_eq _ _)

/-- Compare the observable fields directly. Avoid dependent equality
    transport over two full environment histories during kernel replay. -/
def sameOrigin : Option Origin → Option Origin → Bool
  | some a,some b => decide (a.root = b.root) && decide (a.keys = b.keys) && a.valid == b.valid
  | none,none => true
  | _,_ => false

theorem sameOrigin_iff {a b} : sameOrigin a b = true ↔ a = b := by
  cases a with
  | none => cases b <;> simp [sameOrigin]
  | some a =>
    cases b with
    | none => simp [sameOrigin]
    | some b =>
      cases a; cases b
      simp [sameOrigin,and_assoc]

/-- Check both finite supports directly. A mismatch can end the
    comparison before traversing either complete history. The test is
    pure, so seeing the same key twice cannot change the verdict. -/
def agreeOn {α : Type} (xs ys : List α) (test : α → Bool) :=
  xs.all test && ys.all test

@[simp] theorem agreeOn_iff {α : Type} {xs ys : List α} {test : α → Bool} :
    agreeOn xs ys test = true ↔ ∀ x ∈ xs ++ ys, test x = true := by
  rw [agreeOn,← List.all_append,List.all_eq_true]

theorem agreeOn_eq {α : Type} [BEq α] [LawfulBEq α] (xs ys : List α) (test : α → Bool) :
    agreeOn xs ys test = (xs ++ ys).eraseDups.all test := by
  apply Bool.eq_iff_iff.mpr
  simp only [agreeOn_iff,List.all_eq_true,List.mem_eraseDups]

def Memory.same (a b : Memory s) :=
  decide (a.env.renewals = b.env.renewals) && (
  decide (a.env.scope = b.env.scope) && decide (a.env.recent = b.env.recent) && decide (a.env.pins = b.env.pins) &&
  decide (a.env.holes = b.env.holes) &&
  agreeOn a.keys b.keys (fun k => decide (a.env.active k = b.env.active k)) &&
  agreeOn a.slots b.slots (fun t => sameOrigin (a.env.lookup t) (b.env.lookup t) &&
    (a.env.absent t == b.env.absent t && decide (a.env.lenders t s.kind = b.env.lenders t s.kind))))

theorem Memory.same_sound {a b : Memory s} (ok : a.same b) : focus s a.env = focus s b.env := by
  simp only [same,Bool.and_eq_true,agreeOn_iff,
    sameOrigin_iff,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨renewals,ok⟩ := ok
  have full (t : Slot) : a.env.lookup t = b.env.lookup t ∧ a.env.absent t = b.env.absent t ∧
      a.env.lenders t s.kind = b.env.lenders t s.kind := by
    by_cases h : t ∈ a.slots ++ b.slots
    · exact ok.2 t h
    simp only [List.mem_append,not_or] at h
    obtain ⟨a1,a2,a3⟩ := a.support t h.1
    obtain ⟨b1,b2,b3⟩ := b.support t h.2
    simp [a1,a2,a3,b1,b2,b3]
  refine focus_ext (fun t => (full t).1) ?_ (fun t => (full t).2.1) (fun t => (full t).2.2) ok.1.1.1.2 ok.1.1.2
    (a.layout.trans b.layout.symm) ok.1.1.1.1.2 ok.1.1.1.1.1 renewals
  intro k
  by_cases h : k ∈ a.keys ++ b.keys
  · exact ok.1.2 k h
  simp only [List.mem_append,not_or] at h
  cases u : a.env.active k with
  | some x => exact False.elim (h.1 (a.seen k x u))
  | none =>
    cases v : b.env.active k with
    | some x => exact False.elim (h.2 (b.seen k x v))
    | none => rfl

-- Both initial proof search and guided replay can replace the history
-- of an environment by a finite table of its current observations.
namespace Replay

abbrev SlotData := Option Origin × Bool × List (Option Root)

/-- Checkpoints contain many fields. Group by local so a read need only
    search the paths of nearby locals. The tree is untrusted and need
    not be sorted, balanced or free of duplicates. -/
inductive SlotTable where
  | leaf (entries : List (Slot × SlotData))
  | split (pivot : Nat) (left right : SlotTable)

namespace SlotTable

def lookup : SlotTable → Slot → Option SlotData
  | .leaf xs, t => xs.lookup t
  | .split pivot l r, t => if t.1 < pivot then l.lookup t else r.lookup t

def support : SlotTable → List Slot
  | .leaf xs => xs.map Prod.fst
  | .split _ l r => l.support ++ r.support

/-- A bad pivot cannot hide additional support from the replay check. -/
theorem outside {table : SlotTable} {t : Slot} (h : t ∉ table.support) :
    table.lookup t = none := by
  induction table with
  | leaf xs =>
    simp only [support] at h
    rw [lookup]
    cases hit : xs.lookup t with
    | none => rfl
    | some x =>
      obtain ⟨a,b,split,_⟩ := List.lookup_eq_some_iff.mp hit
      exact False.elim (h (by simp [split]))
  | split pivot l r left right =>
    simp only [support,List.mem_append,not_or] at h
    simp [lookup,left h.1,right h.2]

/-- The generator chooses the shape. A depth limit only affects
    lookup cost, as the final leaf keeps every remaining entry. -/
def index : Nat → List (Slot × SlotData) → SlotTable
  | 0, xs => .leaf xs
  | depth + 1, xs =>
    if xs.length ≤ 6 then .leaf xs else
    let lo := xs.foldl (fun a x => min a x.1.1) (xs.head?.map (·.1.1) |>.getD 0)
    let hi := xs.foldl (fun a x => max a x.1.1) 0
    if lo == hi then .leaf xs else
    let pivot := (lo + hi + 1) / 2
    let (l,r) := xs.partition (·.1.1 < pivot)
    .split pivot (index depth l) (index depth r)

end SlotTable

/-- Sparse, untrusted observations of a loan environment. Omitted
    entries are empty. We check the union of the two supports, so an
    incorrect omission fails just like a fabricated observation. -/
structure Snapshot where
  renewals : List Local := []
  slots : SlotTable
  keys : List (Key × Active)
  recent : Option Loan := none
  running : Bool := true
  pins : List (Key × Option Slot) := []
  holes : List (Key × Option Slot) := []

def Snapshot.env (u : Snapshot) (s : Source) : Environment where
  unfoldings := s.unfoldings
  renewals := u.renewals
  lookup t := (u.slots.lookup t).bind Prod.fst
  active k := u.keys.lookup k
  recent := u.recent
  scope := if u.running then some s.regions.enclosure else none
  pins := u.pins
  holes := u.holes
  absent t := ((u.slots.lookup t).map (·.2.1)).getD false
  lenders t _ := ((u.slots.lookup t).map (·.2.2)).getD []

def Snapshot.memory (u : Snapshot) (s : Source) : Memory s where
  env := u.env s
  layout := rfl
  slots := u.slots.support
  keys := u.keys.map Prod.fst
  support := by
    intro t outside
    simp [Blank,env,SlotTable.outside outside]
  seen := by
    intro k v hit
    obtain ⟨a,b,split,_⟩ := List.lookup_eq_some_iff.mp (show u.keys.lookup k = some v from hit)
    simp [split]

def Snapshot.capture (m : Memory s) : Snapshot where
  renewals := m.env.renewals
  recent := m.env.recent
  running := m.env.scope.isSome
  pins := m.env.pins
  holes := m.env.holes
  slots := SlotTable.index 16 <| m.slots.eraseDups.filterMap fun t =>
    let o := m.env.lookup t
    let absent := m.env.absent t
    let bounds := m.env.lenders t s.kind
    if o.isNone && !absent && bounds.isEmpty then none else some (t,o,absent,bounds)
  keys := m.keys.eraseDups.filterMap fun k => (m.env.active k).map (k,·)

end Replay

/-- A checkpoint is just a candidate. Keep the complete history if
    any origin, active loan, absence, bound or publication differs. -/
def Memory.checkpoint (m : Memory s) (save : Bool) : {copy : Memory s // m.same copy} :=
  if save then
    let copy := (Replay.Snapshot.capture m).memory s
    if ok : m.same copy then ⟨copy,ok⟩
    else ⟨m,by simp [Memory.same,sameOrigin_iff]⟩
  else ⟨m,by simp [Memory.same,sameOrigin_iff]⟩

end Rust.Coverage.FlowCheck
