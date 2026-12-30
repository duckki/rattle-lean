-- Local: Compose origin-preserving rows with terminal transfers.
module

public import Rust.Proofs.Coverage.ProjectedTransfer

@[expose] public section
namespace Rust.Coverage.OriginRows
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places
open Rattle.Language (Function local_types)

variable {s : Source} {f : Function}

/-- A row consumes its projected accesses without synthetic loan ends.
    Rows with successors establish their successor environments. -/
structure Row (s : Source) (f : Function) (env : Environment) (next : Nat → Environment) (events : List Event) (edges : List Nat) where
  steps : List Step
  emitted : steps.flatMap Step.source = events
  observed : steps.flatMap Step.events = events
  follows : Follows s f env steps
  keep
    : ∀ j ∈ edges,
        ∀ tail, Follows s f (next j) tail → Follows s f env (steps ++ tail)
  last : ∀ i, Step.giveBack i ∈ steps → edges = [] ∧ steps.getLast? = some (.giveBack i)

private theorem plain_write (e : Environment) (i : Rattle.Language.Local) (p : List Rattle.Typing.Side)
    (full : e.holes = []) (fresh : e.recent = none) (plain : i ∉ e.renewals) :
    update e (.write i p) = e := by
  have keep : renew e i p = e.lookup := by
    funext slot
    simp [renew,plain]
  simp only [Flow.update,keep,full]
  obtain ⟨_,_,_,r,_,_,hs,_,_,_⟩ := e
  change r = none at fresh
  change hs = [] at full
  subst r hs
  cases p <;> rfl

def ordinary (s : Source) (f : Function) (edges : List Nat)
    : (xs : List Event) → Option (Row s f (initial s f) (fun _ => initial s f) xs edges)
  | [] => some ⟨[],rfl,rfl,trivial,fun _ _ _ h => h,by simp⟩
  | (i,⟨[],a⟩) :: rest => do
    let tail ← ordinary s f edges rest
    let .isTrue ordinarySlot := (inferInstance : Decidable (i ∉ (initial s f).renewals)) | none
    if h : s.contains i [] = false then
      let step : Step := match a with
        | .copy => .read i [] false
        | .inspect => .inspect i []
        | _ => .write i []
      if eq : step.events = [(i,⟨[],a⟩)] then
        have allow : Flow.Allowed s f (initial s f) step := by
          refine joint_of_open rfl ?_ CompatibleStorage.idle
          cases a <;> simp [step,AllowedAt,Moving,OperandOk,Reachable,h,Through]
        have same : update (initial s f) step = initial s f := by
          cases a <;> first | rfl | exact plain_write _ i [] rfl rfl ordinarySlot
        have source : step.source = step.events := by cases a <;> rfl
        return ⟨step :: tail.steps,by simp [source,eq,tail.emitted],
          by simp [eq,tail.observed],⟨allow,by rw [same]; exact tail.follows⟩,by
            intro j mem post valid
            exact ⟨allow,by rw [same]; exact tail.keep j mem post valid⟩,by
            intro j mem
            have ne : Step.giveBack j ≠ step := by cases a <;> simp [step]
            have last := tail.last j ((List.mem_cons.mp mem).resolve_left ne)
            refine ⟨last.1,?_⟩
            cases g : tail.steps <;> simp [g] at last ⊢
            exact last.2⟩
      else none
    else none
  | _ => none

def terminal (s : Source) (f : Function) (events : List Event) (edges : List Nat)
    : Option (Row s f (initial s f) (fun _ => initial s f) events edges) := do
  let n := f.parameters.length
  if h : edges = []
          ∧ s.reference n = some false
          ∧ s.fields n = []
          ∧ events = [(n,⟨[],.write⟩),(n,⟨[],.move⟩)] then
    let valid := static_transfer s n h.2.1 h.2.2.1
    return ⟨
      [.route (Route.promote n),.giveBack n],
      h.2.2.2.symm,
      h.2.2.2.symm,
      ⟨joint_of_open rfl (valid.1) CompatibleStorage.idle,
        joint_of_open rfl (valid.2) CompatibleStorage.idle,trivial⟩,
      by simp [h.1],
      by simp [h.1]
    ⟩
  else
    none

-- The entry route establishes the environment shared by its successors.
def after (s : Source) (f : Function) (r : Route) :=
  update (initial s f) (.route r)

def incoming (s : Source) (f : Function) (r : Option Route) (b : Nat) :=
  match r with
  | some t => if b = 0 then initial s f else after s f t
  | none => initial s f

def via (s : Source) (e : Environment) (i : Nat) (w : Bool) : Bool :=
  (e.lookup (i,[])).any fun o =>
    o.valid && o.keys.isEmpty && (s.accessKind (i,[])).any fun m => !w || m

theorem via_sound {e i w} (h : via s e i w) : ViaSlot s e (i,[]) w := by
  simp only [via,Option.any_eq_true,Bool.and_eq_true,List.isEmpty_iff] at h
  obtain ⟨o,a,⟨v,k⟩,m,b,c⟩ := h
  exact ⟨o,m,a,⟨v,by simp [k]⟩,b,by intro hw; simpa [hw] using c⟩

def scalar (s : Source) (f : Function) (r : Route) (edges : List Nat)
    (forward : ∀ j ∈ edges, j ≠ 0)
    : (xs : List Event) → Option (Row s f (after s f r) (incoming s f (some r)) xs edges)
  | [] => some ⟨[],rfl,rfl,trivial,by
      intro j mem tail ok
      simpa [incoming,forward j mem] using ok,by simp⟩
  | (i,⟨p,a⟩) :: rest => do
    let tail ← scalar s f r edges forward rest
    let .isTrue ordinarySlot := (inferInstance : Decidable (i ∉ (after s f r).renewals)) | none
    let step : Step := match a with
      | .copy => .read i p false
      | .move => .read i p true
      | .inspect => .inspect i p
      | _ => .write i p
    if h : s.contains i p = false ∧ (p = [] ∨
        (p = [.behind] ∧ via s (after s f r) i (decide (a = .write)) = true))
        ∧ step.events = [(i,⟨p,a⟩)] ∧ (a = .move → p = []) ∧
        (a = .move → tail.steps.length = 0 ∧ edges = []) then
      let empty := h.1
      let path := h.2.1
      let eq := h.2.2.1
      have flat := h.2.2.2.1
      let last := h.2.2.2.2
      have reach : Reachable s (after s f r) i p (decide (a = .write)) := by
        refine ⟨empty,?_⟩
        rcases path with rfl | ⟨rfl,v⟩
        · trivial
        · exact ⟨via_sound v,trivial⟩
      have allow : Flow.Allowed s f (after s f r) step := by
        refine joint_of_open rfl ?_ CompatibleStorage.idle
        cases a <;> simp [step,Step.events] at eq <;>
          first
          | simpa [step,Flow.Allowed,AllowedAt,Moving,OperandOk,empty] using reach
          | obtain rfl := flat rfl
            simpa [step,Flow.Allowed,AllowedAt,Moving,OperandOk,empty] using reach
      have source : step.source = step.events := by cases a <;> rfl
      have same (ne : a ≠ .move) : update (after s f r) step = after s f r := by
        have full : (after s f r).holes = [] := by
          change afterWrite r [] = []
          simp [afterWrite,loseNames,fill]
        have fresh : (after s f r).recent = none := by
          simp [after,Flow.update,writeThrough,Flow.initial,initialAt,Route.afterTransfer]
        cases a <;> first | rfl | contradiction | exact plain_write _ i p full fresh ordinarySlot
      return ⟨step :: tail.steps,by simp [source,eq,tail.emitted],
        by simp [eq,tail.observed],⟨allow,by
          by_cases m : a = .move
          · have nil := (last m).1
            have t : tail.steps = [] := by
              exact List.length_eq_zero_iff.mp nil
            rw [t]; trivial
          · rw [same m]; exact tail.follows⟩,by
          intro j mem post valid
          have ne : a ≠ .move := fun m => by simp [(last m).2] at mem
          exact ⟨allow,by rw [same ne]; exact tail.keep j mem post valid⟩,by
          intro j mem
          have ne : Step.giveBack j ≠ step := by cases a <;> simp [step]
          have fin := tail.last j ((List.mem_cons.mp mem).resolve_left ne)
          refine ⟨fin.1,?_⟩
          cases g : tail.steps <;> simp [g] at fin ⊢
          exact fin.2⟩
    else none

def routed (s : Source) (f : Function) (r : Route) (b : Nat)
    (events : List Event) (edges : List Nat)
    : Option (Row s f (incoming s f (some r) b) (incoming s f (some r)) events edges) := do
  if forward : ∀ j ∈ edges, j ≠ 0 then
    if entry : b = 0 then
      let tail ← scalar s f r edges forward (events.drop r.events.length)
      if h : Owned.transferTo s f.parameters.length r.dest.1 r = true
          ∧ r.events ++ events.drop r.events.length = events then
        have can : Flow.Allowed s f (incoming s f (some r) b) (.route r) := by
          rw [entry]; exact joint_of_open rfl (Owned.canTo _ _ _ _ h.1) CompatibleStorage.idle
        return ⟨.route r :: tail.steps,by simp [Step.source,Step.events,tail.emitted,h.2],
          by simp [Step.events,tail.observed,h.2],⟨can,by rw [entry]; exact tail.follows⟩,by
            intro j mem post valid
            exact ⟨can,by rw [entry]; exact tail.keep j mem post valid⟩,by
            intro j mem
            have fin := tail.last j (by simpa using mem)
            refine ⟨fin.1,?_⟩
            cases g : tail.steps <;> simp [g] at fin ⊢
            exact fin.2⟩
      else none
    else
      have eq : incoming s f (some r) b = after s f r := by simp [incoming,entry]
      eq.symm ▸ scalar s f r edges forward events
  else none

structure Block (r : Option Route) (s : Source) (f : Function) (index : Nat) where
  events : List Event
  edges : List Nat
  row : Row s f (incoming s f r index) (incoming s f r) events edges
  projected : s.accesses f index = some (events,edges)
  bounded : ∀ i u, (i,u) ∈ events → i < (local_types f).length
  routes : s.routes index = some (routing row.steps 0)
  returns
    : edges = [] ∧ s.returnsAt index = true → s.contains f.parameters.length []
      → row.steps.getLast? = some (.giveBack f.parameters.length)

def ends (n : Nat) : Option Step → Bool
  | some (.giveBack i) => i == n
  | _ => false

theorem ends_sound {n x} (ok : ends n x) : x = some (.giveBack n) := by
  unfold ends at ok
  split at ok
  · simp_all
  · contradiction

def block (r : Option Route) (src : Source) (fn : Function) (b : Nat) : Option (Block r src fn b) := do
  match h : src.accesses fn b with
  | none => none
  | some (events,edges) =>
      let row ← (match (motive := (t : Option Route) → Option (Row src fn (incoming src fn t b)
          (incoming src fn t) events edges)) r with
        | none => terminal src fn events edges <|> ordinary src fn edges events
        | some t => routed src fn t b events edges)
      if ok : (∀ e ∈ events, e.1 < (local_types fn).length)
              ∧ src.routes b = some (routing row.steps 0)
              ∧ (edges = [] ∧ src.returnsAt b = true
                  → src.contains fn.parameters.length []
                  → ends fn.parameters.length row.steps.getLast? = true) then
        return ⟨
          events,
          edges,
          row,
          h,
          fun i u => ok.1 (i,u),
          ok.2.1,
          fun h k => ends_sound (ok.2.2 h k)
        ⟩
      else
        none

def graph (r : Option Route) (src : Source) (fn : Function) : Graph Step :=
  fun i => (block r src fn i).map fun b => (b.row.steps,b.edges)

def verify (r : Option Route) (src : Source) (fn : Function) (live : List Nat) :=
  live.contains 0
  && live.all
      fun i =>
        (block r src fn i).any fun b => b.edges.all live.contains

theorem sound {r : Option Route} {live : List Nat} {n p} (perms : s.permissions = permissions p)
    (shape : verify r s f live)
    (check
      : checkPaths (s.accesses f) p f.parameters.length (local_types f).length n 0 [])
    : BorrowSafe s f := by
  simp only [verify,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at shape
  refine ⟨graph r s f,paths_checks ?_ ?_⟩
  · refine ⟨(· ∈ live),shape.1,?_⟩
    intro i mem
    have valid := shape.2 i mem
    cases h : block r s f i with
    | none => simp [h] at valid
    | some b =>
        refine ⟨
          b.row.steps,
          b.edges,
          by simp [graph,h],
          by rw [b.row.emitted,b.projected],
          ?_,
          by rw [b.row.observed]; exact b.bounded,
          b.row.last,
          b.routes,
          b.returns
        ⟩
        simpa [h,List.all_eq_true] using valid
  · have extend {i ys} (path : PrefixOf (graph r s f) i ys)
        : ∃ xs,
            ys <+: xs
            ∧ Follows s f (incoming s f r i) xs
            ∧ Walk (s.accesses f) i (xs.flatMap Step.events) := by
      induction path with
      | stop row pref =>
          obtain ⟨b,_,eq⟩ := Option.map_eq_some_iff.mp row
          cases eq
          exact ⟨_,pref,b.row.follows,by rw [b.row.observed]; exact .stop b.projected⟩
      | edge row mem _ ih =>
          obtain ⟨b,_,eq⟩ := Option.map_eq_some_iff.mp row
          cases eq
          obtain ⟨xs,pref,flow,walk⟩ := ih
          refine ⟨b.row.steps ++ xs,(List.prefix_append_right_inj _).mpr pref,
            b.row.keep _ mem _ flow,?_⟩
          rw [List.flatMap_append,b.row.observed]
          exact .edge b.projected mem walk
    intro ys path
    obtain ⟨xs,pref,flow,walk⟩ := extend path
    have ini : incoming s f r 0 = initial s f := by cases r <;> rfl
    rw [ini] at flow
    exact ⟨xs,pref,flow,fun i lt =>
      allPaths_walk (checkPaths_sound p perms check) walk i (List.mem_range.mpr lt)⟩

end Rust.Coverage.OriginRows

macro "rust_origin_rows" live:term:arg fuel:term:arg mode:term:arg : tactic =>
  `(tactic| exact Rust.Coverage.OriginRows.sound (r := none) (live := $live) (n := $fuel)
    (p := $mode) rfl (by decide +kernel) (by decide +kernel))

macro "rust_origin_transfer" src:term:arg live:term:arg fuel:term:arg mode:term:arg : tactic =>
  `(tactic| exact Rust.Coverage.OriginRows.sound
    (r := (($src).routes 0).bind fun xs => xs.head?.map Prod.snd)
    (live := $live) (n := $fuel) (p := $mode) rfl (by decide +kernel) (by decide +kernel))
