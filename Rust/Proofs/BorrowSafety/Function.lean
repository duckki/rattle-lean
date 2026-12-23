-- Local: Function-wide borrow characterization and single-block witnesses.
module

public import Rust.Correctness.BorrowSafety
public import Rust.Proofs.BorrowSafety.Join
public import Rust.Proofs.BorrowSafety.Places

@[expose] public section
namespace Rust.Borrow.Flow
open Rust.Coverage Rust.Correctness
open Places
open Rattle.Language (Function local_types)

variable {src : Source} {f : Function} {g : Graph Step}

theorem WithinRegion.primary {env slot root target ret}
    (fits : WithinRegion src env slot root target ret)
    : src.regions.Satisfies root target := by
  unfold WithinRegion at fits
  split at fits
  · exact fits
  · exact fits.1

/-- A named bound applies to every enclosing lender, including
    when an anonymous temporary delayed the check. -/
theorem WithinRegion.lender {env slot root target ret r}
    (fits : WithinRegion src env slot root target ret)
    (mem : r ∈ env.lenders slot src.kind)
    : src.regions.Satisfies r target := by
  unfold WithinRegion at fits
  split at fits
  · rename_i empty
    rw [empty] at mem
    contradiction
  · exact fits.2.2 _ mem

theorem Matches.complete (h : Matches src f g) : CompleteBlocks g := by
  obtain ⟨live,start,closed⟩ := h
  refine ⟨live,start,?_⟩
  intro i hi
  obtain ⟨xs,next,found,_,edges,_⟩ := closed i hi
  exact ⟨xs,next,found,edges⟩

theorem checks_iff
    : Checks src f g
      ↔ Coherent src f g ∧ Covered (some f) (projection f g) src.permissions := by
  constructor
  · rintro ⟨coherent,all⟩
    obtain ⟨_,start,closed⟩ := coherent.1.complete
    obtain ⟨xs,_,get,_⟩ := closed 0 start
    refine ⟨coherent,f,rfl,fun i hi => ⟨⟨_,rfl,xs,.stop get (List.prefix_refl _),rfl⟩,?_⟩⟩
    rintro _ ⟨_,ys,path,rfl⟩
    exact all ys path i hi
  · rintro ⟨coherent,f',eq,cov⟩
    cases eq
    exact ⟨coherent,fun xs path i hi => (cov i hi).2 _ ⟨rfl,xs,path,rfl⟩⟩

theorem function_characterization : FunctionCharacterization := by
  intro src f
  apply exists_congr
  intro g
  rw [checks_iff,coverage_characterization]
  simp

theorem follows_append (src : Source) (f : Function) (env : Environment)
    (xs ys : List Step)
    : Follows src f env (xs ++ ys)
      ↔ Follows src f env xs ∧ Follows src f (xs.foldl update env) ys := by
  induction xs generalizing env with
  | nil => simp [Follows]
  | cons a xs ih => simp only [List.cons_append,Follows,ih,List.foldl_cons,and_assoc]

def single (xs : List Step) : Graph Step
  | 0 => some (xs,[])
  | _ + 1 => none

/-- Different paths may need different complete witnesses, as when a
    call has correlated return and write effects. -/
theorem paths_checks (matchesGraph : Matches src f g)
    (complete
      : ∀ ys,
          PrefixOf g 0 ys
          → ∃ xs,
              ys <+: xs
              ∧ Follows src f (initial src f) xs
              ∧ ∀ i,
                  i < (local_types f).length
                  → AcceptsFrom (src.permissions i) (decide (i < f.parameters.length))
                      (uses xs i))
    : Checks src f g := by
  refine ⟨⟨matchesGraph,?_⟩,?_⟩
  · intro ys path
    obtain ⟨_,⟨zs,rfl⟩,flow,_⟩ := complete ys path
    exact ((follows_append _ _ _ _ _).mp flow).1
  · intro ys path i hi
    obtain ⟨_,⟨zs,rfl⟩,_,access⟩ := complete ys path
    have eq : uses (ys ++ zs) i = uses ys i ++ uses zs i := by
      simp [uses,onLocal]
    have ok := access i hi
    rw [eq] at ok
    generalize decide (i < f.parameters.length) = b at ok ⊢
    cases b
    · exact ((check_append _ none _ _).mp ok).1
    · exact ((check_append _ (some (fun _ => available)) _ _).mp ok).1

theorem linear_checks {xs : List Step}
    (matchesGraph : Matches src f g)
    (flow : Follows src f (initial src f) xs)
    (access
      : ∀ i,
          i < (local_types f).length
          → AcceptsFrom (src.permissions i) (decide (i < f.parameters.length))
              (uses xs i))
    (pref : ∀ ys, PrefixOf g 0 ys → ys <+: xs)
    : Checks src f g := by
  exact paths_checks matchesGraph fun ys path => ⟨xs,pref ys path,flow,access⟩

theorem single_checks {xs : List Step}
    (matchesGraph : Matches src f (single xs))
    (flow : Follows src f (initial src f) xs)
    (access
      : ∀ i,
          i < (local_types f).length
          → AcceptsFrom (src.permissions i) (decide (i < f.parameters.length))
              (uses xs i))
    : Checks src f (single xs) := by
  have pref : ∀ ys, PrefixOf (single xs) 0 ys → ys <+: xs := by
    intro ys path
    cases path with
    | stop get sub => cases get; exact sub
    | edge get mem => cases get; contradiction
  exact linear_checks matchesGraph flow access pref

theorem can_promote (src : Source) (env : Environment) (i : Nat)
    (kind : src.reference i = some false) (fields : src.fields i = [])
    : CanRoute src env (Route.promote i) := by
  refine ⟨
    by simp [Route.promote],
    .inl (by simp [Route.promote]),
    .inl (by simp [Route.promote]),?_,
    by simp [Route.promote],?_,
    by simp [Route.promote]
  ⟩
  · intro item mem
    simp [Source.components,kind,fields,Route.promote,Under] at mem
    subst item
    simp [Route.promote,Route.fresh]
  · intro slot mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨⟨rfl,List.prefix_refl _⟩,kind,List.not_mem_nil,List.not_mem_nil, by simp [Route.threads,Route.promote],by simp [Route.fresh,Route.promote]⟩

/-- A zero-argument body that writes an immutable promotion to its
    result and returns needs no permissions or lifetime bounds. -/
theorem static_return
    : ∀ src f,
        f.parameters.length = 0
        → 0 < (local_types f).length
        → src.reference 0 = some false
        → src.fields 0 = []
        → src.accesses f 0 = some ([(0,⟨[],.write⟩),(0,⟨[],.move⟩)],[])
        → src.routes 0 = some [(0,Route.promote 0)]
        → Rust.BorrowSafe src f := by
  intro src f arity bound kind fields events routes
  let xs : List Step := [.route (Route.promote 0),.giveBack 0]
  refine ⟨single xs,single_checks ?_ ?_ ?_⟩
  · refine ⟨fun i => i = 0,rfl,?_⟩
    rintro _ rfl
    refine ⟨xs,[],rfl,events,by simp,?_,by simp [xs],routes,fun _ _ => by rw [arity]; rfl⟩
    intro i u mem
    simp [xs,Step.events,Route.events,Route.promote] at mem
    rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact bound
  · refine ⟨can_promote _ _ _ kind fields,⟨arity.symm,?_⟩,trivial⟩
    intro p m ref
    cases p
    case cons => simp [Source.kind,fields] at ref
    have shared : src.kind (0,[]) = some false := kind
    have present : src.conditional (0,[]) (0,[]) = false := by simp [Source.conditional]
    simp only [present,Bool.false_and,Bool.false_eq_true,ite_false]
    refine ⟨⟨some .static,[],true⟩,.static,rfl,⟨rfl,by simp⟩,rfl,trivial,shared,?_⟩
    cases src.regions.region (0,[]) <;> trivial
  · intro i _
    rw [arity]
    cases i with
    | zero => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | succ => trivial

end Rust.Borrow.Flow
