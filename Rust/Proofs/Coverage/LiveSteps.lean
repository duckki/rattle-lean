-- Local: Check the live reference names at every row and successor.
module

public import Rust.Proofs.Coverage.LiveTransfers

@[expose] public section
namespace Rust.Coverage.FlowCheck.Live
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow
open Rattle.Language (Function Local)
open Rattle.Typing (Side Key)

variable {s : Source} {a b : Environment} {i : Local}

variable {f : Function} {live : List Local} {x : Step}

def reads : Step → List Local
  | .read i .. | .inspect i _ | .header i _ | .write i _ | .destroy i _ | .giveBack i => [i]
  | .borrow l | .borrowParts l .. | .borrowField l .. | .borrowProduct l .. | .reserve l => [l.owner]
  | .activate l => [l.owner,l.child]
  | .route r => inputs r
  | .finish .. | .retain _ | .deinit .. => []

/-- A field update can leave sibling origins intact. Only kill the
    incoming value of a local for a whole assignment or storage end. -/
def overwritten : Step → Option Local
  | .route r => if r.writesResult then some r.dest.1 else none
  | .borrow l | .borrowParts l .. | .reserve l => some l.child
  | .deinit i [] => some i
  | _ => none

def before (x : Step) (live : List Local) : List Local :=
  reads x ++ live.filter fun i => overwritten x != some i

theorem Related.allowed (h : Related s a b (reads x))
    (step : Allowed s f a x) : Allowed s f b x := by
  have step := jointStep_iff.mp step
  refine jointStep_iff.mpr ⟨?_,by rw [← h.active,← h.scope]; exact step.2⟩
  have step := step.1
  cases x with
  | read i p mv => exact ((h.localAt i (.head _)).moving h.toCommon).mp step
  | inspect i p | header i p => exact ((h.localAt i (.head _)).operand h.toCommon).mp step
  | write i p => exact ⟨step.1,((h.localAt i (.head _)).through h.toCommon).mp step.2⟩
  | retain _ => simpa only [AllowedAt,h.active,h.recent] using step
  | deinit _ _ | finish _ _ =>
    simpa only [Flow.Allowed,AllowedAt,h.active,h.pins,h.holes] using step
  | destroy i p =>
    have obs := h.localAt i (.head _)
    exact ⟨(obs.through h.toCommon).mp step.1,(obs.operand h.toCommon).mp step.2.1,
      by simpa only [Destructible,LocalStore,Environment.origins,obs.lookup,h.active] using step.2.2⟩
  | borrow l | reserve l | borrowField l _ _ | borrowProduct l _ _ | borrowParts l _ _ =>
    have obs := h.localAt l.owner (.head _)
    simpa only [Flow.Allowed,AllowedAt,CanIssue,CanIssueField,h.active,obs.through h.toCommon,obs.fits] using step
  | activate l =>
    have owner := h.localAt l.owner (.head _)
    have child := h.localAt l.child (.tail _ (.head _))
    simpa only [Flow.Allowed,AllowedAt,h.active,Environment.origins,child.lookup,owner.orig,
      owner.through h.toCommon] using step
  | route r => exact (h.transfer (fun _ seen => seen)).allowed step
  | giveBack i =>
    have obs := h.localAt i (.head _)
    simpa only [Flow.Allowed,AllowedAt,EscapesAt,obs.absent,obs.lookup,h.toCommon.ready,obs.region] using step

theorem At.issueAt {l : Loan} {reserved dest}
    (owner : At s a b l.owner) (layout : a.unfoldings = b.unfoldings)
    (old : (i ≠ l.child ∨ dest ≠ []) → At s a b i) :
    At s (issue a l reserved dest) (issue b l reserved dest) i := by
  have same (p : Path) : Family.sourcePath a l p = Family.sourcePath b l p := by
    simp only [Family.sourcePath,layout,owner.lookup,owner.absent]
  have bounds := owner.enclosing (xs := (dereferences l.owner [] l.path).reverse)
    (fun _ mem => derefs (List.mem_reverse.mp mem))
  by_cases kill : i = l.child ∧ dest = []
  · obtain ⟨rfl,rfl⟩ := kill
    constructor <;> intro p <;>
      simp [issue,same,owner.orig,owner.lookup,owner.lenders,owner.absent,bounds]
  have seen := old (by by_cases hi : i = l.child; exact .inr fun hd => kill ⟨hi,hd⟩; exact .inl hi)
  constructor <;> intro p <;>
    simp only [issue,same,owner.orig,owner.lookup,owner.lenders,owner.absent,bounds,
      seen.lookup,seen.absent,seen.lenders]

theorem Related.advanceCommon (h : Related s a b (reads x)) :
    Common (update a x) (update b x) := by
  cases x with
  | route r => exact (h.transfer (fun _ seen => seen)).common
  | destroy i path =>
    have obs := h.localAt i (.head _)
    constructor <;> simp only [update,destroyAt,withdraw,suspend,Environment.origins,
      h.active,h.pins,h.holes,h.scope,h.renewals,h.layout,obs.lookup]
  | read i path mv =>
    cases mv <;> constructor <;>
      simp only [update,destroyAt,h.active,h.pins,h.holes,h.scope,h.renewals,h.layout,h.recent]
  | _ =>
    constructor <;> simp only [update,consume,issue,expire,h.active,h.pins,h.holes,h.scope,h.renewals,h.layout,h.recent]

private theorem branch_lenders {α β : Type} (g h : α → β) (x : α) (p : Prop) [Decidable p] :
    (if p then g else h) x = (if p then g x else h x) := by split <;> rfl

theorem Related.advanceAt (h : Related s a b (reads x))
    (old : overwritten x ≠ some i → At s a b i) :
    At s (update a x) (update b x) i := by
  cases x with
  | route r =>
    apply (h.transfer (fun _ seen => seen)).update
    intro stay
    apply old
    rcases stay with no | other
    · simp only [overwritten,no,Bool.false_eq_true,ite_false,ne_eq,reduceCtorEq,not_false_eq_true]
    · simp [overwritten,other]
  | borrowParts l _ _ =>
    have same := (h.localAt l.owner (.head _)).issueAt (i := i) (reserved := false) (dest := []) h.layout
      (fun stay => old (by simpa [overwritten,ne_comm] using stay))
    exact ⟨same.lookup,same.absent,same.lenders⟩
  | borrow l | reserve l =>
    apply (h.localAt l.owner (.head _)).issueAt h.layout
    intro stay
    exact old (by simpa [overwritten,ne_comm] using stay)
  | borrowField l _ _ | borrowProduct l _ _ =>
    exact (h.localAt l.owner (.head _)).issueAt h.layout (fun _ => old (by simp [overwritten]))
  | deinit j path =>
    by_cases eq : j = i ∧ path = []
    · obtain ⟨rfl,rfl⟩ := eq
      constructor <;> intro p <;> simp [update,consume,Under]
    have seen := old (by cases path <;> simp_all [overwritten])
    constructor <;> intro p <;> simp only [update,consume,branch_lenders,seen.lookup,seen.absent,seen.lenders]
  | finish j k =>
    have seen := old (by simp [overwritten])
    constructor <;> intro p <;> simp only [update,expire,seen.lookup,seen.absent,seen.lenders]
  | read j p mv =>
    have seen := old (by simp [overwritten])
    cases mv
    · exact seen
    have chain := (h.localAt j (.head _)).owners h.toCommon
    constructor <;> intro path <;>
      simp only [update,destroyAt,chain,branch_lenders,seen.lookup,seen.absent,seen.lenders]
  | destroy j p =>
    have seen := old (by simp [overwritten])
    have chain := (h.localAt j (.head _)).owners h.toCommon
    constructor <;> intro path <;>
      simp only [update,destroyAt,chain,branch_lenders,seen.lookup,seen.absent,seen.lenders]
  | write j path =>
    have seen := old (by simp [overwritten])
    refine ⟨?_,seen.absent,seen.lenders⟩
    intro p
    simp only [update,renew,h.renewals,seen.lookup]
  | activate _ | retain _ =>
    have seen := old (by simp [overwritten])
    exact ⟨seen.lookup,seen.absent,seen.lenders⟩
  | _ => exact old (by simp [overwritten])

theorem Related.restrict {xs} (h : Related s a b live) (sub : xs ⊆ live) : Related s a b xs :=
  ⟨h.toCommon,fun i mem => h.localAt i (sub mem),h.onLoan⟩

/-- Every newly active lender is a direct input of the current step.
    Finishing a loan can only remove a key. -/
theorem update_owner {k u} (hit : (update a x).active k = some u) :
    u.loan.owner ∈ reads x ∨ ∃ v, a.active k = some v ∧ u.loan.owner = v.loan.owner := by
  have old (h : a.active k = some u) :
      ∃ v, a.active k = some v ∧ u.loan.owner = v.loan.owner := ⟨u,h,rfl⟩
  cases x with
  | read i p mode => cases mode <;> exact .inr (old hit)
  | borrow l | borrowParts l _ _ | borrowField l _ _ | borrowProduct l _ _ | reserve l | activate l =>
    by_cases eq : k = l.key
    · simp [update,issue,eq] at hit
      subst u
      exact .inl (.head _)
    exact .inr (old (by simpa [update,issue,eq] using hit))
  | finish i j =>
    by_cases eq : k = j
    · simp [update,expire,eq] at hit
    exact .inr (old (by simpa [update,expire,eq] using hit))
  | route r =>
    exact .inr (transferActive.origin (recent := a.recent) (r := r) (active := a.active) hit)
  | _ => exact .inr (old hit)

def needs (xs : List Step) (out : List Local) : List Local := xs.foldr before out

/-- This is a simulation on the original, unprojected environments.
    No event is erased and no permission or origin is synthesized. -/
theorem Related.follows {xs} (h : Related s a b (needs xs live))
    (flow : Follows s f a xs) :
    Follows s f b xs ∧ Related s (xs.foldl update a) (xs.foldl update b) live := by
  induction xs generalizing a b with
  | nil => exact ⟨trivial,h⟩
  | cons x xs ih =>
    have use : Related s a b (reads x) := h.restrict fun _ mem => List.mem_append_left _ mem
    have next : Related s (update a x) (update b x) (needs xs live) :=
      ⟨use.advanceCommon,fun i mem => use.advanceAt fun old =>
        h.localAt i (List.mem_append_right _ (List.mem_filter.mpr ⟨mem,by simpa using old⟩)),
       fun k u hit => use.advanceAt fun _ =>
         (update_owner hit).elim (use.localAt _) (by
           rintro ⟨v,prev,eq⟩
           rw [eq]
           exact use.onLoan k v prev)⟩
    obtain ⟨tail,atEnd⟩ := ih next flow.2
    exact ⟨⟨use.allowed flow.1,tail⟩,atEnd⟩

abbrev Table := List (Nat × List Local)
def watched (table : Table) (j : Nat) := (table.lookup j).getD []

def outgoing (table : Table) (next : List Nat) := next.flatMap (watched table)

/-- The empty table chooses exact equality. Otherwise every row
    checks its reads and the union of all its successors' demands.
    This check does not depend on the way the table was computed. -/
def check (table : Table) (j : Nat) (xs : List Step) (next : List Nat) : Bool :=
  table.isEmpty || (needs xs (outgoing table next)).all (watched table j).contains

def Rel (s : Source) (table : Table) (j : Nat) (a b : Environment) :=
  if table.isEmpty then focus s a = focus s b
  else Related s a b (watched table j)

variable {table : Table} {j : Nat}

theorem Rel.refl : Rel s table j a a := by
  unfold Rel
  split
  · rfl
  have same : ∀ i, At s a a i := fun _ => ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fun i _ => same i,fun _ _ _ => same _⟩

theorem Rel.trans {c} (h : Rel s table j a b) (k : Rel s table j b c) :
    Rel s table j a c := by
  unfold Rel at *
  cases vis : table.isEmpty <;> simp only [vis,Bool.false_eq_true,ite_true,ite_false] at h k ⊢ <;>
    exact h.trans k

theorem focused_after {xs : List Step} (h : focus s a = focus s b) :
    focus s (xs.foldl update a) = focus s (xs.foldl update b) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    rw [← focused_update (e := a),← focused_update (e := b),h]

theorem Rel.extend {xs next} (h : Rel s table j a b) (ok : check table j xs next)
    (flow : Follows s f a xs) :
    Follows s f b xs ∧ ∀ k ∈ next, Rel s table k (xs.foldl update a) (xs.foldl update b) := by
  unfold Rel at *
  cases all : table.isEmpty with
  | true =>
    simp only [all,ite_true] at h ⊢
    refine ⟨?_,fun _ _ => focused_after h⟩
    rw [← focused_follows,← h,focused_follows]
    exact flow
  | false =>
    simp only [check,all,Bool.false_or,Bool.false_eq_true,ite_false] at ok h ⊢
    have sub : needs xs (outgoing table next) ⊆ watched table j :=
      fun _ m => List.contains_iff_mem.mp (List.all_eq_true.mp ok _ m)
    obtain ⟨legal,after⟩ := (h.restrict sub).follows flow
    exact ⟨legal,fun k m => after.restrict fun _ seen => List.mem_flatMap.mpr ⟨k,m,seen⟩⟩

/-- Only the comparison is restricted. The computed successor, every
    snapshot and the underlying borrow semantics retain the full state. -/
def observe (live : List Local) (m : Memory s) : Memory s where
  env := {m.env with
    lookup := fun t => if t.1 ∈ live then m.env.lookup t else none
    absent := fun t => if t.1 ∈ live then m.env.absent t else false
    lenders := fun t => if t.1 ∈ live then m.env.lenders t else fun _ => []}
  slots := m.slots.filter fun t => live.contains t.1
  keys := m.keys
  support := by
    intro t missing
    by_cases mem : t.1 ∈ live
    · have out : t ∉ m.slots := fun h =>
        missing (List.mem_filter.mpr ⟨h,List.contains_iff_mem.mpr mem⟩)
      simpa only [Blank,mem,ite_true] using m.support t out
    simp [Blank,mem]
  seen := m.seen
  layout := m.layout

/-- The table tracks direct reads. Each comparison also observes the
    owners of every outstanding loan in the actual incoming memory. -/
def observedLocals (table : Table) (j : Nat) (m : Memory s) :=
  watched table j ++ m.keys.filterMap fun k => (m.env.active k).map (·.loan.owner)

def compare (table : Table) (j : Nat) (m n : Memory s) :=
  if table.isEmpty then m.same n else
  let live := observedLocals table j m
  (observe live m).same (observe live n)

theorem compare_sound {m n : Memory s} (ok : compare table j m n) :
    Rel s table j n.env m.env := by
  unfold compare at ok
  unfold Rel
  by_cases exactMode : table.isEmpty = true
  · simp only [exactMode,ite_true] at ok ⊢
    exact (Memory.same_sound ok).symm
  simp only [exactMode] at ok ⊢
  have eq := (Memory.same_sound ok).symm
  have active := congrArg Environment.active eq
  change n.env.active = m.env.active at active
  have recent := congrArg Environment.recent eq
  have pins := congrArg Environment.pins eq
  have holes := congrArg Environment.holes eq
  have scope := congrArg Environment.scope eq
  have renewals := congrArg Environment.renewals eq
  have all : ∀ i ∈ observedLocals table j m, At s n.env m.env i := by
    intro i mem
    constructor <;> intro p
    · simpa [observe,focus,mem] using congrArg (fun e => e.lookup (i,p)) eq
    · simpa [observe,focus,mem] using congrArg (fun e => e.absent (i,p)) eq
    · simpa [observe,focus,mem] using congrArg (fun e => e.lenders (i,p) s.kind) eq
  refine ⟨⟨active,pins,holes,n.layout.trans m.layout.symm,recent,scope,renewals⟩,fun i mem => all i (List.mem_append_left _ mem),?_⟩
  intro k u hit
  rw [active] at hit
  apply all
  exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨k,m.seen _ _ hit,by simp [hit]⟩)

theorem compare_of_same {m n : Memory s} (ok : m.same n) : compare table j m n := by
  unfold compare
  split
  · exact ok
  simp only [Memory.same,Bool.and_eq_true,agreeOn_iff] at ok ⊢
  obtain ⟨same,ok⟩ := ok
  refine ⟨same,ok.1,?_⟩
  intro t hit
  simp only [observe,List.mem_append,List.mem_filter,List.contains_iff_mem] at hit
  obtain ⟨seen,mem⟩ : (t ∈ m.slots ++ n.slots) ∧ t.1 ∈ observedLocals table j m := by
    simp only [List.mem_append]
    exact hit.elim (fun h => ⟨.inl h.1,h.2⟩) (fun h => ⟨.inr h.1,h.2⟩)
  simpa only [observe,mem,ite_true] using ok.2 t seen

end Rust.Coverage.FlowCheck.Live
