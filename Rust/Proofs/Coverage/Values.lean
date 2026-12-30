-- Local: Construct a single function-wide witness for arbitrary Rust value control flow.
module

public import Rust.Proofs.BorrowSafety.Initialization
public import Rust.Proofs.Coverage.LinkedCrate

@[expose] public section
namespace Rust.Borrow.Flow
open Rust.Coverage Rust.Translation
open Places Rust.Correctness
open Rattle.Language (Function)
variable {src : Source} {f : Function}

-- These scalar traces only traverse reference operands. Ignore any
-- separate address contracts when scalar moves retire their names.
private def Keeps (src : Source) (f : Function) (env : Environment) :=
  ∀ s, (src.kind s).isSome → env.lookup s = (initial src f).lookup s

private theorem keep_inputs {env : Environment} {i : Nat} {path : Path}
    (stable : Keeps src f env)
    (plain : src.contains i path = false)
    : Keeps src f (consume env (i,path)) := by
  intro slot kind
  simp only [consume,stable slot kind]
  split
  · rename_i h
    obtain ⟨j,q⟩ := slot
    obtain ⟨rfl,sub⟩ : i = j ∧ path <+: q := h
    suffices src.kind (i,q) = none by simp [this] at kind
    cases hq : q with
    | nil =>
        rw [hq] at sub; simp at sub
        subst path
        simpa [Source.contains,Source.kind] using (Bool.or_eq_false_iff.mp plain).1
    | cons a qs =>
        simp only [Source.kind,List.isEmpty_cons,Bool.false_eq_true,ite_false]
        cases ht : (src.fields i).lookup (a :: qs) with
        | none => rfl
        | some m =>
            obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp ht
            have no := (Bool.or_eq_false_iff.mp plain).2
            rw [hq] at sub
            exact False.elim
              ((List.any_eq_false.mp no) (a :: qs,m) (by simp [eq])
                (List.isPrefixOf_iff_prefix.mpr sub))
  · rfl

private theorem through_inputs {env : Environment}
    (stable : Keeps src f env)
    (i : Nat) (ex : Bool) (p pre : Path) (ok : inputPath src f i ex pre p)
    : Through src env i ex pre p := by
  induction p generalizing pre with
  | nil => trivial
  | cons a p ih =>
      cases a with
      | behind =>
          simp only [inputPath,dereferences,List.all_cons,Bool.and_eq_true,
            decide_eq_true_eq]
            at ok
          refine ⟨?_,ih _ ok.2⟩
          cases hk : src.kind (i,pre) with
          | none => simp [hk] at ok
          | some m =>
              refine ⟨⟨some (.input (i,pre)),[],true⟩,m,?_,⟨rfl,by simp⟩,Source.accessKind_of_kind hk,?_⟩
              · rw [stable (i,pre) (by simp [hk])]
                simp [initial,initialAt,ok.1.1,hk]
              · intro h
                simpa [hk,h] using ok.1.2
      | _ => exact ih _ ok

private def annotate (e : Event) : Step :=
  match e.2.action with
  | .write => .write e.1 e.2.path
  | .inspect => .inspect e.1 e.2.path
  | .deinit => .deinit e.1
  | .move => .read e.1 e.2.path true
  | _ => .read e.1 e.2.path false

private theorem annotate_block {xs : List Event} (all : ∀ e ∈ xs, ValueEvent src f e)
    : (xs.map annotate).flatMap Step.source = xs
      ∧ (xs.map annotate).flatMap Step.events = xs
      ∧ (∀ env : Environment,
          (∀ k, env.active k = none)
          → env.scope ≠ none → Keeps src f env
          → Follows src f env (xs.map annotate))
      ∧ (∀ i, .giveBack i ∉ xs.map annotate)
      ∧ ∀ n, routing (xs.map annotate) n = [] := by
  induction xs with
  | nil => simp [Follows,routing]
  | cons e xs ih =>
      obtain ⟨source,events,flow,last,routes⟩ := ih (fun t h => all t (.tail _ h))
      obtain ⟨i,path,a⟩ := e
      obtain ⟨_,scalar,direct,actions⟩ := all _ (.head _)
      change src.contains i path = false at scalar
      change inputPath src f i (a == .write) [] path = true at direct
      change a = .copy ∨ (a = .move ∧ path.contains .behind = false) ∨ a = .write ∨ a = .inspect ∨ (⟨path,a⟩ : Use) = ⟨[],.deinit⟩ at actions
      rcases actions with rfl|⟨rfl,flat⟩|rfl|rfl|eq
      all_goals try cases eq
      all_goals
        simp [annotate,Step.source,Step.events,readMode,source,events,Follows,Allowed,
          jointStep_iff,AllowedAt,Moving,OperandOk,Reachable,scalar,last,
          routing,routes]
        intro env h running stable
        simp only [show env.active = fun _ => none from funext h,CompatibleStorage.idle,running,and_true,false_implies]
        first
        | exact ⟨through_inputs stable i _ _ [] direct, flow _ h running stable⟩
        | refine ⟨through_inputs stable i _ _ [] direct, flow _ h running ?_⟩
          intro slot kind
          change renew env i path slot = _
          unfold renew
          split
          · rename_i hit
            simp only [Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at hit
            obtain ⟨⟨rfl,_⟩,rfl⟩ := hit
            simp [Source.contains,Source.kind] at kind scalar
            simp [scalar.1] at kind
          exact stable slot kind
        | have plain : Rattle.Typing.Side.behind ∉ path := by simpa using flat
          rw [ite_eq_right plain]
          exact ⟨through_inputs stable i _ _ [] direct, flow _ h running (by
            simpa [Keeps,update,destroyAt,consume,plain] using keep_inputs stable scalar)⟩
        | exact ⟨by simp, flow _ h running (keep_inputs stable scalar)⟩

-- Without an issue there cannot be a synthetic end, even when the
-- supplied witness grouped accesses differently from annotate.
private theorem no_ends {steps : List Step} {env : Environment}
    (inactive : ∀ k, env.active k = none)
    (ok : Follows src f env steps)
    (plain : ∀ e ∈ steps.flatMap Step.source, ValueEvent src f e)
    : steps.flatMap Step.events = steps.flatMap Step.source := by
  induction steps generalizing env with
  | nil => rfl
  | cons step steps ih =>
      have tail := fun h => ih h ok.2 (fun e he => plain e (List.mem_append_right _ he))
      rw [List.flatMap_cons,List.flatMap_cons]
      cases step with
      | finish i k =>
          obtain ⟨a,r,h,_⟩ := ok.valid
          rw [inactive] at h
          contradiction
      | activate a | retain a =>
          have h := ok.valid.1
          rw [inactive] at h
          contradiction
      | reserve a =>
          have h := (plain _ (.head _)).2.2.2
          simp at h
      | borrowProduct a pre dest =>
          have h := (plain a.issue (List.mem_append_left _ (Step.product_issue a pre dest))).2.2.2
          cases m : a.mutable <;> simp [Loan.issue,m] at h
      | borrow a | borrowParts a _ _ | borrowField a _ _ =>
          have h := (plain a.issue (.head _)).2.2.2
          cases he : a.mutable <;> simp [Loan.issue,he] at h
      | read i p m =>
          cases m <;> exact congrArg (_ ++ ·) (tail inactive)
      | route r => exact congrArg (_ ++ ·) (tail (transferActive.empty inactive r))
      | _ => exact congrArg (_ ++ ·) (tail inactive)

private def annotated (src : Source) (f : Function) : Graph Step :=
  fun b => (src.accesses f b).map fun (xs,next) => (xs.map annotate,next)

private theorem source_walk {b ys} (walk : PrefixOf (annotated src f) b ys)
    : ∃ xs, Walk (src.accesses f) b xs ∧ ys <+: xs.map annotate := by
  induction walk with
  | stop row front =>
      obtain ⟨⟨xs,next⟩,raw,eq⟩ := Option.map_eq_some_iff.mp row
      cases eq
      exact ⟨xs,.stop raw,front⟩
  | edge row step _ ih =>
      obtain ⟨⟨xs,next⟩,raw,eq⟩ := Option.map_eq_some_iff.mp row
      cases eq
      obtain ⟨ys,walk,front⟩ := ih
      exact ⟨
        xs ++ ys,
        .edge raw step walk,
        by
          rw [List.map_append]
          exact (List.prefix_append_right_inj _).mpr front
      ⟩

/-- Only reachable terminal returns can expose a result reference. -/
def ValueGraph (src : Source) (f : Rattle.Language.Function) :=
  ∃ live : Nat → Prop, live 0 ∧ ∀ b, live b →
    ∃ xs next, src.accesses f b = some (xs,next) ∧ src.routes b = some [] ∧
      (∀ j ∈ next, live j) ∧ (∀ e ∈ xs, ValueEvent src f e) ∧
      (next = [] ∧ src.returnsAt b = true → src.contains f.parameters.length [] = false)

theorem graph_characterization
    : ∀ src f, ValueGraph src f → (Rust.BorrowSafe src f ↔ ValueTraces src f) := by
  rintro src f ⟨live,start,rows⟩
  have plain {b xs} (path : Walk (src.accesses f) b xs) (hb : live b)
      : ∀ e ∈ xs, ValueEvent src f e := by
    induction path with
    | stop row =>
        obtain ⟨_,_,raw,_,_,all,_⟩ := rows _ hb
        cases Option.some.inj (row.symm.trans raw)
        exact all
    | edge row edge _ ih =>
        obtain ⟨_,_,raw,_,closed,all,_⟩ := rows _ hb
        cases Option.some.inj (row.symm.trans raw)
        intro e he
        exact (List.mem_append.mp he).elim (all e) (ih (closed _ edge) e)
  constructor
  · rintro ⟨g,⟨⟨seen,entryOk,blocks⟩,flow⟩,locals⟩ xs path i hi
    have graph : ∀ b, seen b → ∃ ys next, g b = some (ys,next)
        ∧ src.accesses f b = some (ys.flatMap Step.source,next) ∧ ∀ j ∈ next, seen j := by
      intro b hb
      obtain ⟨ys,next,row,raw,edges,_⟩ := blocks b hb
      exact ⟨ys,next,row,raw,edges⟩
    obtain ⟨ys,pref,rfl⟩ := lift_walk graph path entryOk
    have ok := locals ys pref i hi
    rw [uses,no_ends (fun _ => rfl) (flow _ pref) (plain path start)] at ok
    exact (trace_characterization _ _ _).mp ok
  · intro traces
    refine ⟨annotated src f,(from_entry src f _).mpr ⟨⟨live,start,?_⟩,?_⟩⟩
    · intro b hb
      obtain ⟨xs,next,row,routes,edges,all,result⟩ := rows b hb
      obtain ⟨raw,eventsEq,_,last,routingEq⟩ := annotate_block all
      refine ⟨xs.map annotate,next,by simp [annotated,row],by rw [raw,row],edges,?_,
        fun i h => False.elim (last i h),by rw [routingEq,routes],fun h => by simp [result h]⟩
      rw [eventsEq]
      exact fun i u h => (all (i,u) h).1
    · intro ys pref
      obtain ⟨xs,path,⟨tail,eq⟩⟩ := source_walk pref
      obtain ⟨_,events,flow,_⟩ := annotate_block (plain path start)
      have full : ValidBlock src f (entry src f) (xs.map annotate) := by
        refine ⟨flow _ (fun _ => rfl) (by exact Option.some_ne_none _) (fun _ _ => rfl),?_⟩
        intro i hi
        have ok := (trace_characterization _ _ _).mpr (traces xs path i hi)
        simp only [uses,events,entry]
        cases h : decide (i < f.parameters.length) <;> rw [h] at ok <;> exact ok
      rw [← eq] at full
      exact ((valid_append _ _ _ _ _).mp full).1

theorem value_characterization
    : ∀ src f, ValueBody src f → (Rust.BorrowSafe src f ↔ ValueTraces src f) := by
  rintro src f ⟨result,live,start,rows⟩
  apply graph_characterization
  refine ⟨live,start,?_⟩
  intro b hb
  obtain ⟨xs,next,row,routes,edges,all⟩ := rows b hb
  exact ⟨xs,next,row,routes,edges,all,fun _ => result⟩

end Rust.Borrow.Flow

namespace Rust.Coverage
open Rust.Borrow.Flow Rust.Translation Rust.Correctness

/-- No annotated graph, placement of loan ends or flow invariant is
    supplied by the caller. The trace obligations use only raw MIR events. -/
theorem value_coverage
    : ∀ {Program : Type} (accepted : Program → Prop)
        (read : Program → Option MIR.Crate) (facts : Program → Nat → BorrowEvidence),
        (∀ p,
          accepted p
          → ∃ crate,
              read p = some crate
              ∧ (Rust.translate crate).isOk = true
              ∧ ∀ i,
                  i < crate.size
                  → ∃ f,
                      linkedFunction crate i = some f
                      ∧ ValueBody ((facts p i).source crate i) f
                      ∧ ValueTraces ((facts p i).source crate i) f)
        → LinkedProgramCoverage accepted read facts := by
  intro Program accepted read facts evidence p ok
  obtain ⟨crate,got,linked,all⟩ := evidence p ok
  refine ⟨crate,got,linked,?_⟩
  intro i hi
  obtain ⟨f,code,body,checks⟩ := all i hi
  exact ⟨f,code,(value_characterization _ _ body).mpr checks⟩

end Rust.Coverage
