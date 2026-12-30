-- Local: Construct the function-wide witness from source diagnostics, and extract one back.
module

public import Rust.Correctness.Coverage
public import Rust.Proofs.Coverage.Rebinding
public import Rust.Proofs.Coverage.Local

@[expose] public section
namespace Rust.Coverage
open Borrow.Flow Translation
open Rattle.Language (local_types)

def ProjectionChecked (p : Translation.Projection) (arity slots : Nat) :=
  NoErrors p.metadata p.rows arity slots

/-- A linked executable may use a different register allocation from the
    structural embedding. Check arity and capacity at each original index. -/
def LinkedFrames (c : MIR.Crate) :=
  (Rust.translate c).isOk = true
  ∧ ∀ i src,
      c[i]? = some src
      → ∃ f,
          linkedFunction c i = some f
          ∧ f.parameters.length = src.body.argumentCount
          ∧ src.body.locals.size ≤ (local_types f).length

/-- An accepted program must import successfully. A binder for external
    calls can be chosen independently for each function of each program. -/
def OpenProgramCoverage {Program : Type} (accepted : Program → Prop)
    (read : Program → Option MIR.Crate) (facts : Program → Nat → BorrowEvidence) :=
  ∀ x, accepted x → ∃ c, read x = some c ∧ ∀ env, OpenCrateCoverage c env (facts x)

end Rust.Coverage

namespace Rust.Borrow.Flow
open Rust.Coverage
open Places Rust.Correctness Rust.Translation
open Rattle.Language (Function local_types)

variable {p : Translation.Projection} {f : Function} {plan : Plan} {n : Nat}

private theorem attached (p : Translation.Projection) (f : Function)
    : (p.bind (some f)).accesses f = p.rows := by
  funext b
  simp [Projection.bind,guard]

private theorem origins (p : Translation.Projection) (f : Function) (past xs : List Step)
    : Follows (p.bind (some f)) f
        (past.foldl update (initialAt p.metadata f.parameters.length)) xs
      ↔ ∀ pre s rest,
          xs = pre ++ s :: rest
          → JointStep p.metadata f.parameters.length
              ((past ++ pre).foldl update (initialAt p.metadata f.parameters.length))
              s := by
  induction xs generalizing past with
  | nil => simp [Follows]
  | cons x xs ih =>
      rw [Follows]
      have head : Allowed (p.bind (some f)) f
          (past.foldl update (initialAt p.metadata f.parameters.length)) x =
          JointStep p.metadata f.parameters.length
            (past.foldl update (initialAt p.metadata f.parameters.length)) x :=
        allowed_target _ _ _ _
      have ih' := ih (past ++ [x])
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil] at ih'
      rw [head,ih']
      constructor
      · rintro ⟨h,t⟩ (_|⟨y,ys⟩) s rest eq
        · cases eq; simpa using h
        · obtain ⟨rfl,tail⟩ := List.cons.inj eq
          simpa using t ys s rest tail
      · intro all
        refine ⟨by simpa using all [] x xs rfl,?_⟩
        intro pre s rest eq
        simpa using all (x :: pre) s rest (by simp [eq])

/-- A single returning block can be checked at the source slot count
    before any physical stack or scratch registers are counted. -/
theorem _root_.Rust.Coverage.ProjectionChecked.of_single {xs : List Step}
    (row : p.rows 0 = some (xs.flatMap Step.source,[]))
    (shape
      : DescribesRow p.metadata f.parameters.length n 0 xs (xs.flatMap Step.source) [])
    (flow : Follows (p.bind (some f)) f (initialAt p.metadata f.parameters.length) xs)
    (places
      : ∀ i,
          i < n
          → Places.AcceptsFrom (p.metadata.permissions i)
              (decide (i < f.parameters.length)) (uses xs i))
    : ProjectionChecked p f.parameters.length n := by
  let plan : Plan := fun _ => xs
  have only {b past} (v : Visit p.rows plan b past) : b = 0 ∧ past = [] := by
    induction v with
    | start => exact ⟨rfl,rfl⟩
    | next _ get mem ih =>
        rw [ih.1,row] at get
        cases get
        contradiction
  refine ⟨plan,?_⟩
  intro bad
  cases bad with
  | missing v none => rw [(only v).1,row] at none; contradiction
  | mismatch v found wrong =>
      obtain ⟨rfl,_⟩ := only v
      cases Option.some.inj (found.symm.trans row)
      exact wrong shape
  | origin v eq wrong =>
      obtain ⟨_,rfl⟩ := only v
      exact wrong ((origins p f [] xs).mp flow _ _ _ eq)
  | place v lt wrong =>
      obtain ⟨_,rfl⟩ := only v
      exact wrong ((trace_characterization _ _ _).mp (places _ lt))

private def decorate (rows : Graph Event) (plan : Plan) : Graph Step :=
  fun i => (rows i).map fun (_,js) => (plan i,js)

-- Every finite prefix can be extended to the end of its current source
-- block. This does not require a path to any exit.
private theorem extend {rows : Graph Event} {i prior ys}
    (here : Visit rows plan i prior)
    (walk : PrefixOf (decorate rows plan) i ys)
    : ∃ b past, Visit rows plan b past ∧ prior ++ ys <+: past ++ plan b := by
  induction walk generalizing prior with
  | stop row sub =>
      obtain ⟨⟨xs,js⟩,_,eq⟩ := Option.map_eq_some_iff.mp row
      cases eq
      exact ⟨_,_,here,(List.prefix_append_right_inj _).mpr sub⟩
  | edge row edge _ ih =>
      obtain ⟨⟨xs,js⟩,found,eq⟩ := Option.map_eq_some_iff.mp row
      cases eq
      obtain ⟨b,past,v,h⟩ := ih (.next here found edge)
      exact ⟨b,past,v,by simpa [List.append_assoc] using h⟩

theorem from_diagnostics (size : n ≤ (local_types f).length)
    (ok : ProjectionChecked p f.parameters.length n)
    : Rust.BorrowSafe (p.bind (some f)) f := by
  obtain ⟨steps,no⟩ := ok
  let g := decorate p.rows steps
  let live := fun i => ∃ prior, Visit p.rows steps i prior
  have rows (b) (hb : live b)
      : ∃ xs js,
          p.rows b = some (xs,js)
          ∧ DescribesRow p.metadata f.parameters.length n b (steps b) xs js
          ∧ ∀ j ∈ js, live j := by
    obtain ⟨prior,v⟩ := hb
    cases h : p.rows b with
    | none => exact False.elim (no (.missing v h))
    | some row =>
        obtain ⟨xs,js⟩ := row
        exact ⟨xs,js,rfl,Classical.byContradiction fun bad => no (.mismatch v h bad),
          fun _ edge => ⟨_,.next v h edge⟩⟩
  have start : live 0 := ⟨[],.start⟩
  have fits : Fits g n := by
    refine ⟨live,start,?_⟩
    intro b hb
    obtain ⟨xs,js,row,desc,edges⟩ := rows b hb
    exact ⟨steps b,js,by simp [g,decorate,row],edges,desc.2.1⟩
  refine ⟨g,(from_entry _ _ _).mpr ⟨⟨live,start,?_⟩,?_⟩⟩
  · intro b hb
    obtain ⟨xs,js,row,⟨eq,bound,last,table,ret⟩,edges⟩ := rows b hb
    refine ⟨steps b,js,by simp [g,decorate,row],?_,edges,
      fun i u mem => Nat.lt_of_lt_of_le (bound i u mem) size,last,table,ret⟩
    rw [attached,row,eq]
  intro ys walk
  obtain ⟨b,past,here,tail,eq⟩ := extend (.start : Visit p.rows steps 0 []) walk
  have full
      : ValidBlock (p.bind (some f)) f (entry (p.bind (some f)) f) (past ++ steps b) := by
    constructor
    · have origin
          : ∀ prior j,
              Visit p.rows steps j prior
              → Follows (p.bind (some f)) f (initialAt p.metadata f.parameters.length)
                  (prior ++ steps j) := by
        intro prior j visit
        induction visit with
        | start =>
            exact (origins p f [] _).mpr fun _ _ _ eq =>
              Classical.byContradiction fun bad => no (.origin .start eq bad)
        | next prev row edge ih =>
            exact (follows_append _ _ _ _ _).mpr ⟨ih,(origins p f _ _).mpr
              fun _ _ _ atStep => Classical.byContradiction fun bad =>
                no (.origin (.next prev row edge) atStep bad)⟩
      exact origin _ _ here
    · intro i hi
      have pass
          : AcceptsFrom (p.metadata.permissions i) (decide (i < f.parameters.length))
              (uses (past ++ steps b) i) := by
        by_cases lt : i < n
        · exact (trace_characterization _ _ _).mpr
            (Classical.byContradiction fun bad => no (.place here lt bad))
        have path : PrefixOf g 0 (past ++ steps b) := by
          suffices ∀ j pre, Visit p.rows steps j pre →
              ∀ ys, PrefixOf g j ys → PrefixOf g 0 (pre ++ ys) by
            obtain ⟨xs,js,row,_⟩ := rows b ⟨_,here⟩
            exact this _ _ here _ (.stop (next := js) (by simp [g,decorate,row])
              (List.prefix_refl _))
          intro j pre v
          induction v with
          | start => exact fun _ h => h
          | next prev row edge ih =>
              intro more walk
              rw [List.append_assoc]
              exact ih _ (.edge (by simp [g,decorate,row]) edge walk)
        rw [fits.silent path (Nat.le_of_not_lt lt)]
        cases decide (i < f.parameters.length) <;> trivial
      change CheckAt (p.metadata.permissions i) (atEntry (decide (i < f.parameters.length))) _
      cases h : decide (i < f.parameters.length) <;> rw [h] at pass <;> exact pass
  rw [← eq] at full
  exact ((valid_append _ _ _ _ _).mp full).1

private def supplied (g : Graph Step) : Plan :=
  fun i => ((g i).getD ([],[])).1

/-- Exact correspondence for any target. No hypothesis about its body,
    its control flow, or which compiler produced the loan placement. -/
theorem diagnostic_characterization
    : ∀ (p : Translation.Projection) (f : Function),
        ProjectionChecked p f.parameters.length (local_types f).length
        ↔ Rust.BorrowSafe (p.bind (some f)) f := by
  intro p f
  refine ⟨from_diagnostics (Nat.le_refl _),?_⟩
  rintro ⟨g,⟨⟨live,first,rows⟩,flow⟩,checks⟩
  let plan := supplied g
  have row (b) (hb : live b) : ∃ xs js, g b = some (plan b,js) ∧ p.rows b = some (xs,js) ∧
      DescribesRow p.metadata f.parameters.length (local_types f).length b (plan b) xs js ∧
      ∀ j ∈ js, live j := by
    obtain ⟨steps,next,get,raw,edges,bound,last,table,ret⟩ := rows _ hb
    rw [attached] at raw
    have value : plan b = steps := by simp [plan,supplied,get]
    rw [value]
    exact ⟨_,_,get,raw,⟨rfl,bound,last,table,ret⟩,edges⟩
  have visit {b prior} (v : Visit p.rows plan b prior)
      : live b ∧ ∀ more, PrefixOf g b more → PrefixOf g 0 (prior ++ more) := by
    induction v with
    | start => exact ⟨first,fun _ h => h⟩
    | next here found mem ih =>
        obtain ⟨xs,js,get,raw,_,edges⟩ := row _ ih.1
        cases Option.some.inj (raw.symm.trans found)
        exact ⟨edges _ mem,fun _ h => by rw [List.append_assoc]; exact ih.2 _ (.edge get mem h)⟩
  have full {b prior} (v : Visit p.rows plan b prior) : PrefixOf g 0 (prior ++ plan b) := by
    obtain ⟨_,_,get,_⟩ := row b (visit v).1
    exact (visit v).2 _ (.stop get (List.prefix_refl _))
  refine ⟨plan,?_⟩
  intro bad
  cases bad with
  | missing v none =>
      obtain ⟨_,_,_,raw,_⟩ := row _ (visit v).1
      rw [none] at raw
      contradiction
  | mismatch v found wrong =>
      obtain ⟨_,_,_,raw,ok,_⟩ := row _ (visit v).1
      cases Option.some.inj (raw.symm.trans found)
      exact wrong ok
  | origin v atStep wrong =>
      have ok := ((follows_append _ _ _ _ _).mp (flow _ (full v))).2
      exact wrong ((origins p f _ _).mp ok _ _ _ atStep)
  | place v lt wrong =>
      exact wrong ((trace_characterization _ _ _).mp (checks _ (full v) _ lt))

/-- The entry row forces the adapter's exact target, even for an empty
    trace. Once fixed, only its argument and local counts enter diagnostics. -/
theorem bound_projection_iff (p : Translation.Projection) (target : Option Function)
    (f : Function)
    : Rust.BorrowSafe (p.bind target) f
      ↔ target = some f
        ∧ ProjectionChecked p f.parameters.length (local_types f).length := by
  rw [diagnostic_characterization]
  refine ⟨fun checked => ?_,fun ⟨eq,ok⟩ => eq.symm ▸ ok⟩
  have eq : target = some f := by
    obtain ⟨_,⟨⟨_,start,rows⟩,_⟩,_⟩ := checked
    obtain ⟨_,_,_,row,_⟩ := rows 0 start
    cases target with
    | none => contradiction
    | some h =>
        by_cases same : h = f
        · exact congrArg some same
        simp [Projection.bind,guard,same] at row
        contradiction
  exact ⟨eq,eq ▸ checked⟩

/-- A missing route table at entry cannot be repaired by loan ends,
    specializing switches, or selecting separate reference origins. -/
theorem missing_entry_routes
    : ∀ (c : MIR.Crate) i raw,
        c[i]? = some raw
        → (∀ info, routesAt raw info 0 = none)
        → ∀ (e : BorrowEvidence) f, ¬ Rust.BorrowSafe (e.source c i (some f)) f := by
  intro c i raw get missing e f safe
  obtain ⟨g,⟨⟨_,first,rows⟩,_⟩,_⟩ := safe
  obtain ⟨xs,next,_,access,_,_,_,routes,_⟩ := rows 0 first
  rw [BorrowEvidence.source,attached] at access
  have entry
      : ((e.project c i).metadata.routes 0 = none ∨ (e.project c i).rows 0 = none) := by
    cases h : e.distinguishOrigins
    <;> cases he : e.flags.isEmpty
    <;> simp [BorrowEvidence.project,h,he,Flags.split,Source.distinguish,
          Source.branch,Source.alternatives,branchRows,Source.selections,borrowSource,
          Projection.routeRows,get,missing]
    all_goals exact (Classical.em _).imp_right fun ne eq => False.elim (ne eq)
  change (e.project c i).metadata.routes 0 = some _ at routes
  rcases entry with bad|bad
  · rw [bad] at routes; contradiction
  · rw [bad] at access; contradiction

end Rust.Borrow.Flow

namespace Rust.Coverage
open Rust.Borrow.Flow Rust.Translation Rust.Correctness

theorem linked_coverage_of_source_checked
    : ∀ (c : MIR.Crate) (facts : Nat → BorrowEvidence),
        LinkedFrames c → SourceChecked c facts → LinkedCrateCoverage c facts := by
  rintro c facts ⟨linked,frames⟩ checked
  refine ⟨linked,?_⟩
  intro i hi
  have atIndex := Array.getElem?_eq_getElem hi
  obtain ⟨f,found,arity,space⟩ := frames _ _ atIndex
  have ok := (checked _ _ atIndex).2
  rw [← arity] at ok
  refine ⟨f,found,?_⟩
  rw [found]
  exact from_diagnostics space ok

theorem linked_program_coverage_of_source_checked
    : ∀ {Program : Type} (accepted : Program → Prop)
        (read : Program → Option MIR.Crate) (facts : Program → Nat → BorrowEvidence),
        (∀ x,
          accepted x → ∃ c, read x = some c ∧ LinkedFrames c ∧ SourceChecked c (facts x))
        → LinkedProgramCoverage accepted read facts := by
  intro Program accepted read facts evidence x ok
  obtain ⟨c,got,frames,checked⟩ := evidence x ok
  exact ⟨c,got,linked_coverage_of_source_checked _ _ frames checked⟩

theorem open_coverage_of_source_checked : SourceCheckedImpliesOpenCoverage := by
  intro c facts checked env i hi
  have atIndex := Array.getElem?_eq_getElem hi
  obtain ⟨runtime,ok⟩ := checked _ _ atIndex
  obtain ⟨f,lowered,arity,size⟩ := embedded_frame c env i _ atIndex runtime
  refine ⟨f,lowered,?_⟩
  rw [BorrowEvidence.openSource,lowered]
  rw [← arity] at ok
  exact from_diagnostics size ok

theorem open_program_coverage_of_source_checked
    : ∀ {Program : Type} (accepted : Program → Prop)
        (read : Program → Option MIR.Crate) (facts : Program → Nat → BorrowEvidence),
        (∀ x, accepted x → ∃ c, read x = some c ∧ SourceChecked c (facts x))
        → OpenProgramCoverage accepted read facts := by
  intro Program accepted read facts evidence x ok
  obtain ⟨c,got,checked⟩ := evidence x ok
  exact ⟨c,got,open_coverage_of_source_checked _ _ checked⟩

end Rust.Coverage
