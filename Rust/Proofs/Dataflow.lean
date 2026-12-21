-- Local: Exact abstraction of place histories at joins, including first assignment.
module

public import Rust.Correctness.Dataflow
public import Rust.Proofs.Values
public import Rust.Proofs.Branches

@[expose] public section
namespace Rust.Borrow.Flow
open Places Rust.Correctness
open Rattle.Language (Function local_types)

namespace May

-- Single-state interpretation used only in the simulation proof.
private def one : Option Places.State → May
  | none => entry false
  | some s =>
      ⟨
        False,
        True,
        fun q a =>
          match a with
          | .move => (s q).initialized = false
          | .lend k => k ∈ (s q).exclusive
          | .share k => k ∈ (s q).shared
          | _ => False
      ⟩

private theorem start (b : Bool) : one (atEntry b) = entry b := by
  cases b
  · rfl
  · unfold atEntry
    simp only [↓reduceIte,one,entry,available]
    congr 1
    · simp
    · funext q a; cases a <;> simp

private theorem step (s : Option Places.State) (u : Use)
    : (one s).transfer u = one (afterUse s u) := by
  obtain ⟨path,op⟩ := u
  cases s with
  | none =>
      cases op <;> cases path <;> simp [afterUse,one,entry,transfer,available]
      all_goals funext q a; cases a <;> simp
  | some s =>
      simp only [afterUse,one,transfer,true_or,false_and]
      congr 1
      funext q a
      cases op <;> cases a <;> by_cases sub : path <+: q <;>
        simp [advance,available,marksPlace,clearsPlace,sub,@eq_comm Rattle.Typing.Key]
      all_goals first | split <;> simp_all [@eq_comm Rattle.Typing.Key] | (have ne : q ≠ path := fun e => sub (e ▸ List.prefix_refl _); simp [ne])

private theorem allowed (p : Path → Permissions) (s : Option Places.State) (u : Use)
    : (one s).permits p u ↔ checkAt p s [u] := by
  cases s with
  | none =>
      obtain ⟨path,a⟩ := u
      cases a
      <;> cases path
      <;> simp [one,entry,permits,checkAt,AcceptsFrom,fromEntry,afterInitialization,
            Places.Accepts]
  | some s =>
      simp [one,permits,checkAt,Places.Accepts,per_place,CanRead,CanWrite,
        List.eq_nil_iff_forall_not_mem,forall_and]

private theorem single (p : Path → Permissions) (s : Option Places.State) (xs : List Use)
    : valid p (one s) xs ↔ checkAt p s xs := by
  induction xs generalizing s with
  | nil => cases s <;> rfl
  | cons u us ih =>
      rw [valid,allowed,step,ih]
      exact (check_append p s [u] us).symm

private theorem single_end (s : Option Places.State) (xs : List Use)
    : xs.foldl transfer (one s) = one (xs.foldl afterUse s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons u us ih => simp only [List.foldl_cons,step,ih]

variable {a b c : May}

private theorem trans (h : Includes a b) (k : Includes b c) : Includes a c :=
  ⟨fun f => h.1 (k.1 f),fun f => h.2.1 (k.2.1 f),fun q m f => h.2.2 q m (k.2.2 q m f)⟩

private theorem propagate (h : Includes a b) (u : Use)
    : Includes (a.transfer u) (b.transfer u) := by
  unfold Includes transfer at *
  grind

private theorem weaker (h : Includes a b) (p : Path → Permissions) (u : Use)
    (ok : a.permits p u)
    : b.permits p u := by
  unfold Includes at h
  unfold permits at *
  grind

private theorem simulate (h : Includes a b) (p : Path → Permissions) (xs : List Use)
    (ok : valid p a xs)
    : valid p b xs ∧ Includes (xs.foldl transfer a) (xs.foldl transfer b) := by
  induction xs generalizing a b with
  | nil => exact ⟨trivial,h⟩
  | cons u us ih =>
      obtain ⟨tail,last⟩ := ih (propagate h u) ok.2
      exact ⟨⟨weaker h _ _ ok.1,tail⟩,last⟩

-- Pointwise union over any family of incoming paths. No assumption about
-- how often a block was reached, or about common loan keys, is needed.
private def collect (P : Point → Prop) (F : Point → May) : May :=
  ⟨
    ∃ x, P x ∧ (F x).fresh,
    ∃ x, P x ∧ (F x).assigned,
    fun q a => ∃ x, P x ∧ (F x).active q a
  ⟩

private theorem collect_transfer (P : Point → Prop) (F : Point → May) (u : Use)
    : (collect P F).transfer u = collect P (fun x => (F x).transfer u) := by
  unfold collect transfer
  congr 1
  · apply propext; grind
  · apply propext; grind
  · funext q a; apply propext; grind

private theorem collect_end (P : Point → Prop) (F : Point → May) (xs : List Use)
    : xs.foldl transfer (collect P F) = collect P (fun x => xs.foldl transfer (F x)) := by
  induction xs generalizing F with
  | nil => rfl
  | cons u us ih => simp only [List.foldl_cons,collect_transfer,ih]

private theorem collect_valid (P : Point → Prop) (F : Point → May)
    (p : Path → Permissions) (xs : List Use) (all : ∀ x, P x → valid p (F x) xs)
    : valid p (collect P F) xs := by
  induction xs generalizing F with
  | nil => trivial
  | cons u us ih =>
      refine ⟨?_,by rw [collect_transfer]; exact ih _ (fun x hx => (all x hx).2)⟩
      have permits_each := fun x hx => (all x hx).1
      clear all
      unfold permits collect at *
      grind

private theorem inject {P : Point → Prop} {F : Point → May} {x} (hx : P x)
    : Includes (collect P F) (F x) :=
  ⟨fun h => ⟨x,hx,h⟩,fun h => ⟨x,hx,h⟩,fun _ _ h => ⟨x,hx,h⟩⟩

private theorem lift {P Q : Point → Prop} {F G : Point → May} (next : Point → Point)
    (closed : ∀ x, P x → Q (next x)) (eq : ∀ x, F x = G (next x))
    : Includes (collect Q G) (collect P F) := by
  unfold Includes collect
  simp only [eq]
  grind

end May

variable {src : Source} {f : Function} {g : Graph Step}

-- Collapse all the incoming local states. Keep the set of possible
-- environments separately, without forming products of sets of origins.
private def summarize (inv : Nat → Point → Prop) : Analysis where
  origins b e := ∃ x, inv b x ∧ x.env = e
  places b i := May.collect (inv b) (fun x => May.one (x.locals i))

private theorem summarize_valid {inv : Nat → Point → Prop}
    (h : InductiveBlocks src f g inv)
    : Analysis.Valid (summarize inv) src f g := by
  refine ⟨⟨_,h.1,rfl⟩,?_,?_⟩
  · intro i _
    rw [← May.start]
    exact May.inject h.1
  · rintro b ⟨_,x,hx,_⟩
    obtain ⟨xs,next,row,_⟩ := h.2 _ _ hx
    have atRow : ∀ y, inv b y → ValidBlock src f y xs ∧ ∀ j ∈ next, inv j (y.after xs) := by
      intro y hy
      obtain ⟨_,_,eq,ok⟩ := h.2 _ _ hy
      cases Option.some.inj (eq.symm.trans row)
      exact ok
    refine ⟨xs,next,row,?_,?_⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨(atRow y hy).1.1,fun j hj => ⟨_,(atRow y hy).2 j hj,rfl⟩⟩
    · intro i hi
      constructor
      · apply May.collect_valid
        intro y hy
        exact (May.single _ _ _).mpr ((atRow y hy).1.2 i hi)
      · intro j hj
        simp only [summarize,May.collect_end]
        exact May.lift (fun y => y.after xs) (fun y hy => (atRow y hy).2 j hj)
          (fun y => May.single_end (y.locals i) _)

private theorem instantiate {a : Analysis} (h : a.Valid src f g)
    : ∃ inv, InductiveBlocks src f g inv := by
  let inv := fun b (x : Point) =>
    a.origins b x.env ∧ ∀ i, i < (local_types f).length →
      (a.places b i).Includes (May.one (x.locals i))
  refine ⟨inv,⟨h.1,?_⟩,?_⟩
  · intro i hi
    simp only [entry,May.start]
    exact h.2.1 i hi
  · rintro b x ⟨scope,locals⟩
    obtain ⟨xs,next,row,origins,places⟩ := h.2.2 b ⟨_,scope⟩
    have run := fun i hi => May.simulate (locals i hi) _ _ (places i hi).1
    refine ⟨xs,next,row,⟨(origins x.env scope).1,?_⟩,?_⟩
    · intro i hi
      exact (May.single _ _ _).mp (run i hi).1
    · intro j hj
      refine ⟨(origins x.env scope).2 j hj,?_⟩
      intro i hi
      have last := (run i hi).2
      rw [May.single_end] at last
      exact May.trans ((places i hi).2 j hj) last

theorem analysis_characterization : AnalysisCharacterization := by
  intro src f g
  rw [block_characterization]
  exact and_congr_right fun _ =>
    ⟨fun ⟨_,ok⟩ => ⟨_,summarize_valid ok⟩,fun ⟨_,ok⟩ => instantiate ok⟩

theorem analyzed_iff : Analyzed src f ↔ Rust.BorrowSafe src f := by
  constructor
  · rintro ⟨g,a,m,h⟩
    exact ⟨g,(analysis_characterization _ _ _).mpr ⟨m,a,h⟩⟩
  · rintro ⟨g,h⟩
    obtain ⟨m,a,h⟩ := (analysis_characterization _ _ _).mp h
    exact ⟨g,a,m,h⟩

theorem analysis_coverage : AnalysisCoverage := by
  intro Program accepted read facts
  simp only [RustCoverage,CrateCoverage,analyzed_iff]

theorem analysis_loans : AnalysisLoans := by
  intro src f
  rw [analyzed_iff,function_characterization]

open Rust.Transfers

theorem analysis_transfers {D : Rattle.Language.Declarations}
    {R : Rattle.Assertions.Resources} {S : Rattle.Typing.Setting R}
    {Z : Rattle.Checker.Scene D S} {laws : Rattle.Checker.HolderLaws Z}
    {s around goal xs}
    : AnalysisTransfers laws s around goal src f xs := by
  intro entry real body shape path prefixBound
  rw [analyzed_iff]
  constructor
  · intro safe
    refine ⟨function_safety entry body path safe,?_⟩
    obtain ⟨raw,walk,same⟩ := path
    intro i hi
    have ok := (value_characterization src f shape).mp safe _ walk i hi
    rw [same i hi] at ok
    exact ((access_conditions body i _ _).mp ((trace_characterization _ _ _).mpr ok)).2
  · rintro ⟨safe,extra⟩
    have init := (transfer_initialization entry body real).mp safe
    apply (value_characterization src f shape).mpr
    intro raw walk i hi
    apply (trace_characterization _ _ _).mp
    have ok := (access_conditions body i _ _).mpr ⟨init i hi, extra i hi⟩
    obtain ⟨tail,eq⟩ := prefixBound raw walk i hi
    rw [← eq] at ok
    generalize decide (i < f.parameters.length) = b at ok ⊢
    cases b
    · exact ((check_append _ none _ _).mp ok).1
    · exact ((check_append _ (some (fun _ => available)) _ _).mp ok).1

theorem analysis_branches {D : Rattle.Language.Declarations}
    {R : Rattle.Assertions.Resources.{0}} {S : Rattle.Typing.Setting R}
    {Z : Rattle.Checker.Scene D S} {laws : Rattle.Checker.HolderLaws Z}
    {s around goal pc arms paths}
    : AnalysisBranches laws s around goal src f pc arms paths := by
  intro entry code routes correspondence ok
  apply branch_of_initialized entry code routes
  intro xs hx i hi
  rw [entry.locals] at hi
  obtain ⟨raw,walk,same⟩ := correspondence xs hx
  by_cases eq : i = pc
  · subst i
    cases routes with
    | jump target more =>
        obtain ⟨ys,_,rfl⟩ := List.mem_map.mp hx
        simp [before,fromEntry,afterInitialization]; split <;> rfl
    | finish tail =>
        cases tail with
        | assign _ _ rest => cases rest
    | assign _ _ rest =>
        cases rest with
        | finish tail => cases tail
  · rw [← same i hi eq]
    exact function_initialization src f (fun j => onLocal j raw) ⟨raw,walk,fun _ _ => rfl⟩
      (analyzed_iff.mp ok) i hi

open Rattle.Triples.State Rattle.Ownership

theorem analysis_references {C : Type} {D : Rattle.Language.Declarations}
    {interpret : C → Pred C} {m : RunClaims} {contracts : Contracts C}
    {Z : Rattle.Checker.Scene D (Stored.setting interpret D m contracts)}
    {laws : Rattle.Checker.HolderLaws Z} {s around goal xs i P}
    : AnalysisReferences laws s around goal src f xs i P := by
  intro entry param ty ref body path ok
  apply References.initialized_safety entry param ty ref body
  rw [entry.locals]
  intro j hj
  rw [← same_first]
  exact function_initialization _ _ _ path (analyzed_iff.mp ok) j hj

end Rust.Borrow.Flow
