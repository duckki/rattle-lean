-- Local: Transport a fixed Rust borrow witness between two Rattle lowerings.
module

public import Rust.Proofs.Coverage.OpenCrate
public import Rust.Proofs.Coverage.Traces

@[expose] public section
namespace Rust.Borrow.Flow
open Rust.Coverage Rattle
open Places Rust.Translation
open Rattle.Language (Function local_types)

variable {g : Graph Step} {src : Source} {f h : Function}

theorem Matches.fits (ok : Matches src f g) : Fits g (local_types f).length := by
  obtain ⟨live,start,closed⟩ := ok
  refine ⟨live,start,?_⟩
  intro i hi
  obtain ⟨xs,next,row,_,edges,bound,_⟩ := closed i hi
  exact ⟨xs,next,row,edges,bound⟩

theorem Fits.mono {n m : Nat} (ok : Fits g n) (le : n ≤ m) : Fits g m := by
  obtain ⟨live,start,closed⟩ := ok
  refine ⟨live,start,?_⟩
  intro i hi
  obtain ⟨xs,next,row,edges,bound⟩ := closed i hi
  exact ⟨xs,next,row,edges,fun j u mem => Nat.lt_of_lt_of_le (bound j u mem) le⟩

theorem Fits.silent {n : Nat} (ok : Fits g n) {xs : List Step} (path : PrefixOf g 0 xs)
    {i : Nat} (extra : n ≤ i)
    : uses xs i = [] := by
  obtain ⟨live,start,closed⟩ := ok
  have empty {j ys next} (seen : live j) (row : g j = some (ys,next)) :
      uses ys i = [] ∧ ∀ k ∈ next, live k := by
    obtain ⟨_,_,got,edges,bound⟩ := closed j seen
    cases Option.some.inj (got.symm.trans row)
    refine ⟨?_,edges⟩
    unfold uses onLocal
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    rintro ⟨l,u⟩ mem
    have lt := bound l u mem
    simpa using (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt extra))
  suffices ∀ j ys, PrefixOf g j ys → live j → uses ys i = [] from this _ _ path start
  intro j ys walk
  induction walk with
  | stop row sub =>
      intro here
      obtain ⟨tail,rfl⟩ := sub
      have h := (empty here row).1
      simp only [uses,onLocal,List.flatMap_append,List.filter_append,List.map_append,
        List.append_eq_nil_iff]
        at h
      exact h.1
  | edge row mem _ ih =>
      intro here
      obtain ⟨none,reach⟩ := empty here row
      have later := ih (reach _ mem)
      simp only [uses,onLocal,List.flatMap_append,List.filter_append,List.map_append] at *
      rw [none,later]; rfl

variable (a : Function → Graph Event)

private theorem through_target (env : Environment) (i : Nat) (ex : Bool) (pre rest : Path)
    : Through {src with accesses := a} env i ex pre rest
      = Through src env i ex pre rest := by
  induction rest generalizing pre with
  | nil => rfl
  | cons side rest ih => cases side <;> simp only [Through,ih] <;> rfl

private theorem store_target (env : Environment) (dest : Slot)
    (i : Nat) (ks : List Rattle.Typing.Key)
    : StoreChain {src with accesses := a} env dest i ks
      = StoreChain src env dest i ks := by
  induction ks generalizing i with
  | nil => rfl
  | cons k ks ih => simp only [StoreChain,through_target,ih]; rfl

theorem allowed_target (arity : Nat) (env : Environment) (x : Step)
    : JointStep {src with accesses := a} arity env x = JointStep src arity env x := by
  cases x <;> simp only [JointStep,AllowedAt,CanRoute,Moving,OperandTransfer,OperandOk,Reachable,CanIssue,CanIssueField,
    StoreThrough,LocalStore,StoreBound,ProjectedStore,CanInstall,InputInstall,LocalInstall,CanView,Reborrows.guarded,ProjectedReceiver,through_target,store_target,EscapesAt] <;> rfl

private theorem follows_target (arity : h.parameters.length = f.parameters.length)
    (env : Environment) (xs : List Step)
    : Follows {src with accesses := a} h env xs ↔ Follows src f env xs := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih =>
      rw [Follows,Follows,ih]
      simp only [Allowed,allowed_target,arity]

theorem rebind (arity : h.parameters.length = f.parameters.length)
    (same : a h = src.accesses f) (ok : Checks src f g)
    (fits : Fits g (local_types h).length)
    : Checks {src with accesses := a} h g := by
  obtain ⟨⟨matched,obeys⟩,checked⟩ := ok
  refine ⟨⟨?_,?_⟩,?_⟩
  · obtain ⟨left,l0,rows⟩ := matched
    obtain ⟨right,r0,bounds⟩ := fits
    refine ⟨fun i => left i ∧ right i,⟨l0,r0⟩,?_⟩
    rintro i ⟨hl,hr⟩
    obtain ⟨xs,next,row,projection,edges,_,last,table,ret⟩ := rows i hl
    obtain ⟨_,_,other,further,fit⟩ := bounds i hr
    cases Option.some.inj (other.symm.trans row)
    refine ⟨xs,next,row,?_,fun j hj => ⟨edges j hj,further j hj⟩,fit,last,table,?_⟩
    · exact (congrFun same i).trans projection
    · rw [arity]; exact ret
  · intro xs walk
    rw [follows_target a arity]
    have init : initial {src with accesses := a} h = initial src f := by
      unfold initial
      rw [arity]
      rfl
    rw [init]
    exact obeys xs walk
  · intro xs walk i hi
    rw [arity]
    by_cases used : i < (local_types f).length
    · exact checked xs walk i used
    rw [Fits.silent matched.fits walk (Nat.le_of_not_lt used)]
    cases decide (i < f.parameters.length) <;> trivial

/-- Retain one placement of loan ends and the entire borrow projection
    when changing the target. The arity fixes entry and result slots.
    Coverage of every reachable logical slot is necessary and sufficient. -/
theorem witness_compatibility
    : ∀ (e : BorrowEvidence) (c : MIR.Crate) i (f h : Language.Function) g,
        h.parameters.length = f.parameters.length
        → Checks (e.source c i (some f)) f g
        → (Checks (e.source c i (some h)) h g
            ↔ Fits g (Language.local_types h).length) := by
  intro e c i f h g arity ok
  refine ⟨fun check => check.1.1.fits,?_⟩
  intro fit
  let s := e.source c i (some f)
  let t := e.source c i (some h)
  have data : t = {s with accesses := t.accesses} := rfl
  have access : t.accesses h = s.accesses f := by
    funext b
    simp [s,t,BorrowEvidence.source,Projection.bind,guard]
  change Checks t h g
  rw [data]
  exact rebind _ arity access ok fit

private def Owners (env : Environment) (n : Nat) :=
  ∀ k active, env.active k = some active → active.loan.owner < n

private theorem install {env : Environment} {n : Nat} (bound : Owners env n)
    {loan : Loan} (owner : loan.owner < n) (reserve : Bool) (dest : Path)
    : Owners (issue env loan reserve dest) n := by
  intro k active h
  simp only [issue] at h
  split at h
  · cases h; exact owner
  exact bound _ _ h

private theorem bounded_step {n : Nat} {env : Environment} (s : Step)
    (bound : Owners env n) (ok : Allowed src f env s)
    (raw : ∀ j u, (j,u) ∈ s.source → j < n)
    : Owners (update env s) n ∧ ∀ j u, (j,u) ∈ s.events → j < n := by
  cases s with
  | finish i k =>
      obtain ⟨loan,r,atKey,ends,_⟩ := (jointStep_iff.mp ok).1
      split at ends
      · contradiction
      subst i
      constructor
      · intro a active seen
        simp only [update,expire] at seen
        split at seen
        · contradiction
        exact bound _ _ seen
      · rintro j u mem
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
        exact bound _ _ atKey
  | retain loan =>
      have owner := bound _ _ (jointStep_iff.mp ok).1.1
      refine ⟨bound,?_⟩
      intro j u mem
      simp [Step.events,Loan.finish] at mem
      rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact owner
  | activate loan =>
      have owner : loan.owner < n := raw _ _ (.head _)
      constructor
      · intro a active seen
        simp only [update] at seen
        split at seen
        · cases seen; exact owner
        exact bound _ _ seen
      · intro j u mem
        simp [Step.events,Loan.finish,Loan.issue] at mem
        rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact owner
  | route r =>
      refine ⟨?_,raw⟩
      intro k u hit
      obtain ⟨v,prev,eq⟩ := transferActive.origin (active := env.active)
        (recent := env.recent) (r := r) (k := k) (u := u) hit
      rw [eq]
      exact bound _ _ prev
  | borrowParts loan _ _ =>
      exact ⟨install bound (loan := loan) (raw _ _ (.head _)) false [],raw⟩
  | borrow loan | borrowField loan _ _ | borrowProduct loan _ _ | reserve loan =>
      exact ⟨install bound (loan := loan) (raw _ _ (.head _)) _ _,raw⟩
  | read i p move => cases move <;> exact ⟨bound,raw⟩
  | _ => exact ⟨bound,raw⟩

private theorem bounded_steps {n : Nat} {env : Environment} (xs : List Step)
    (bound : Owners env n) (ok : Follows src f env xs)
    (raw : ∀ j u, (j,u) ∈ xs.flatMap Step.source → j < n)
    : Owners (xs.foldl update env) n ∧ ∀ j u, (j,u) ∈ xs.flatMap Step.events → j < n := by
  induction xs generalizing env with
  | nil => exact ⟨bound,by simp⟩
  | cons x xs ih =>
      obtain ⟨first,head⟩ := bounded_step x bound ok.1
        (fun _ _ h => raw _ _ (List.mem_append_left _ h))
      obtain ⟨final,tail⟩ := ih first ok.2 (fun _ _ h => raw _ _ (List.mem_append_right _ h))
      refine ⟨final,?_⟩
      intro j u mem
      exact (List.mem_append.mp mem).elim (head j u) (tail j u)

-- Simultaneously follow the raw and annotated graphs. A synthetic end
-- always names the owner of a previously issued, still active loan.
theorem loan_end_slots
    : ∀ src f g count, Checks src f g → SourceSlots src f count → Fits g count := by
  intro src f g n checked slots
  obtain ⟨live,start,closed⟩ := checked.1.1
  have valid := ((reachable_blocks _ _ _).mp checked).2
  let seen := fun i => live i ∧ ∃ prior p, Reaches (src.accesses f) i prior ∧
    Arrives g (entry src f) i p ∧ Owners p.env n
  refine ⟨seen,⟨start,[],entry src f,.entry,.entry,?_⟩,?_⟩
  · intro k active h; contradiction
  rintro i ⟨hi,prior,p,reach,here,owners⟩
  obtain ⟨xs,next,row,source,edges,_⟩ := closed i hi
  obtain ⟨after,bounds⟩ := bounded_steps xs owners (valid i p here xs next row).1
    (slots i prior reach _ _ source)
  exact ⟨xs,next,row,fun j hj => ⟨edges _ hj,_,p.after xs,.edge reach source hj,
    .edge here row hj,after⟩,bounds⟩

end Rust.Borrow.Flow

namespace Rust.Coverage
open Rust.Borrow.Flow Rust.Translation

/-- A linked borrow proof using the original MIR slots works with
    every structural binding. Resource contracts remain target specific. -/
theorem linked_to_open
    : ∀ (c : MIR.Crate) (facts : Nat → BorrowEvidence),
        LinkedCrateCoverage c facts
        → (∀ src ∈ c, Structural.runtime src.body = true)
        → (∀ i src,
            c[i]? = some src
            → ∀ f,
                linkedFunction c i = some f
                → f.parameters.length = src.body.argumentCount
                  ∧ SourceSlots ((facts i).source c i) f src.body.locals.size)
        → ∀ env, OpenCrateCoverage c env facts := by
  intro c facts linked runtime slots env i hi
  have atIndex := Array.getElem?_eq_getElem hi
  obtain ⟨f,source,g,checked⟩ := linked.2 i hi
  obtain ⟨arity,raw⟩ := slots i c[i] atIndex f source
  have scope := loan_end_slots _ _ _ _ checked raw
  obtain ⟨h,lowered,length,space⟩ := embedded_frame c env i c[i] atIndex (runtime _ (Array.getElem_mem hi))
  refine ⟨h,lowered,g,?_⟩
  rw [BorrowEvidence.openSource,lowered]
  rw [source] at checked
  exact (witness_compatibility _ _ _ _ _ _ (length.trans arity.symm) checked).mpr (scope.mono space)

end Rust.Coverage
