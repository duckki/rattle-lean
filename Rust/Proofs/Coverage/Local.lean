-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rust.Logic.BorrowSafety.Analysis.LocalCoverage

@[expose] public section
namespace Rust.Borrow.Places
open Rattle.Language (Local local_types)
open Rust.Coverage

open Rattle.Typing

variable {xs : List Use} {s : State} {q : Path} {u : Use}

private theorem outstanding_snoc (xs : List Use) (u : Use) (q : Path) (a : Access)
    : Outstanding (xs ++ [u]) q a
      ↔ MarksPlace q a u ∨ (Outstanding xs q a ∧ ¬ ClearsPlace q a u) := by
  constructor
  · rintro ⟨pre,issue,gap,eq,mark,kept⟩
    have shape : gap = [] ∨ ∃ rest last, gap = rest ++ [last] := by
      rw [← List.reverse_reverse gap]
      cases gap.reverse with
      | nil => exact .inl rfl
      | cons => exact .inr ⟨_,_,List.reverse_cons⟩
    rcases shape with rfl | ⟨rest,last,rfl⟩
    · obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp eq
      exact .inl mark
    · rw [← List.cons_append,← List.append_assoc] at eq
      obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp eq
      exact .inr ⟨⟨pre,issue,rest,rfl,mark,fun v h => kept v (List.mem_append_left _ h)⟩,
        kept _ (by simp)⟩
  · rintro (mark | ⟨⟨pre,issue,gap,rfl,mark,kept⟩,last⟩)
    · exact ⟨xs,u,[],rfl,mark,by simp⟩
    · exact ⟨pre,issue,gap ++ [u],by simp,mark,by
        intro v hv
        rcases List.mem_append.mp hv with h|h
        · exact kept v h
        · simpa [List.mem_singleton.mp h] using last⟩

-- At each path the facts record exactly the unresolved earlier events.
private def Records (xs : List Use) (s : State) :=
  ∀ q,
    (Outstanding xs q .move ↔ (s q).initialized = false)
    ∧ (∀ k, Outstanding xs q (.lend k) ↔ k ∈ (s q).exclusive)
    ∧ (∀ k, Outstanding xs q (.share k) ↔ k ∈ (s q).shared)

private theorem initial : Records [] (fun _ => available) := by
  simp [Records,Outstanding,available]

private theorem Records.step (h : Records xs s) (u : Use)
    : Records (xs ++ [u]) (advance s u) := by
  intro q
  obtain ⟨m,w,r⟩ := h q
  obtain ⟨path,action⟩ := u
  cases action
  <;> by_cases sub : path <+: q
  <;> simp [outstanding_snoc,MarksPlace,ClearsPlace,m,w,r,advance,available,sub,
        @eq_comm Key]
  all_goals first | split <;> simp_all [@eq_comm Key] | (intro same; subst q; simp at sub)

private theorem readable (h : Records xs s) (q : Path)
    : CanRead (s q) ↔ ¬ (Outstanding xs q .move ∨ ∃ k, Outstanding xs q (.lend k)) := by
  obtain ⟨m,w,_⟩ := h q
  simp [CanRead,m,w,List.eq_nil_iff_forall_not_mem]

private theorem writable (h : Records xs s) (q : Path)
    : CanWrite (s q)
      ↔ ¬ (∃ k, Outstanding xs q (.lend k) ∨ Outstanding xs q (.share k)) := by
  obtain ⟨_,w,r⟩ := h q
  simp [CanWrite,w,r,List.eq_nil_iff_forall_not_mem,forall_and]

private theorem at_place (h : Records xs s) (u : Use) (q : Path)
    : ¬ ConflictAt xs u q
      ↔ (ReadsPlace u q → CanRead (s q)) ∧ (WritesPlace u q → CanWrite (s q)) := by
  rw [readable h, writable h,ConflictAt,not_or]
  simp only [not_and]

theorem per_place (s : State) (u : Use)
    : Allowed s u
      ↔ ∀ q, (ReadsPlace u q → CanRead (s q)) ∧ (WritesPlace u q → CanWrite (s q)) := by
  obtain ⟨p,a⟩ := u
  have deep : (∀ q, q <+: p ∨ p <+: q → CanRead (s q)) ↔
      Accessible s p ∧ ∀ tail, CanRead (s (p ++ tail)) := by
    constructor
    · exact fun ok => ⟨fun q sub _ => ok q (.inl sub),
        fun tail => ok _ (.inr (List.prefix_append _ _))⟩
    · rintro ⟨above,below⟩ q (sub | ⟨tail,rfl⟩)
      · by_cases same : q = p
        · simpa [same] using below []
        · exact above q sub same
      · exact below tail
  have header : (∀ q, q <+: p ∨ (p <+: q ∧ Side.behind ∉ q.drop p.length) → CanRead (s q)) ↔
      Accessible s p ∧ ∀ tail, Side.behind ∉ tail → CanRead (s (p ++ tail)) := by
    constructor
    · exact fun ok => ⟨fun q sub _ => ok q (.inl sub),fun tail clean =>
        ok _ (.inr ⟨List.prefix_append _ _,by simpa using clean⟩)⟩
    · rintro ⟨above,below⟩ q (sub | ⟨⟨tail,rfl⟩,clean⟩)
      · by_cases same : q = p
        · simpa [same] using below [] (by simp)
        · exact above q sub same
      · exact below tail (by simpa using clean)
  have take : (∀ q, p <+: q → CanWrite (s q)) ↔
      ∀ tail, CanWrite (s (p ++ tail)) := by
    constructor
    · exact fun ok tail => ok _ (List.prefix_append _ _)
    · rintro ok _ ⟨tail,rfl⟩
      exact ok tail
  have write : (∀ q, (∃ tail, q = p ++ tail ∧ Side.behind ∉ tail) → CanWrite (s q)) ↔
      ∀ tail, Side.behind ∉ tail → CanWrite (s (p ++ tail)) := by
    constructor
    · exact fun ok tail h => ok _ ⟨tail,rfl,h⟩
    · rintro ok _ ⟨tail,rfl,h⟩
      exact ok tail h
  cases a <;> simp only [Allowed,ReadsPlace,WritesPlace,forall_and,deep,header,take,write]
  all_goals simp [Accessible]
  all_goals simp [CanRead,CanWrite,forall_and,and_assoc,and_left_comm,and_comm]

private theorem clear_mono {p q : Path} (sub : p <+: q) (v : Use) (a : Access)
    : ClearsPlace p a v → ClearsPlace q a v := by
  cases e : v.action <;> simp only [ClearsPlace,e] <;> intro h
  all_goals first | exact h | exact h.trans sub

private theorem write_sub {p q : Path} (h : WritesPlace u q)
    (lo : u.path <+: p) (hi : p <+: q)
    : WritesPlace u p := by
  cases e : u.action <;> simp only [WritesPlace,e] at h ⊢
  all_goals first | contradiction | exact lo | skip
  all_goals
    obtain ⟨tail,rfl,ok⟩ := h
    obtain ⟨front,rfl⟩ := lo
    exact ⟨front,rfl,fun h => ok (((List.prefix_append_right_inj _).mp hi).mem h)⟩

-- A shared loan and a later write can overlap at an unnamed descendant.
-- Restrict the witness to the longer of the two named paths.
private theorem named (bad : ConflictAt xs u q)
    : ∃ p ∈ (u :: xs).map Use.path, ConflictAt xs u p := by
  have direct {a : Access} (h : Outstanding xs q a)
      (atPath : ∀ v, MarksPlace q a v → q = v.path) :
      ∃ p ∈ (u :: xs).map Use.path, ConflictAt xs u p := by
    obtain ⟨pre,v,gap,rfl,mark,_⟩ := h
    exact ⟨q,by simp [atPath v mark],bad⟩
  rcases bad with (⟨_,m | ⟨_,l⟩⟩ | ⟨wr,k,l | sh⟩)
  · exact direct m (fun _ mark => mark.2)
  · exact direct l (fun _ mark => mark.2)
  · exact direct l (fun _ mark => mark.2)
  obtain ⟨pre,v,gap,rfl,mark,kept⟩ := sh
  have left : v.path <+: q := mark.2
  have right : u.path <+: q := by
    cases e : u.action <;> simp only [WritesPlace,e] at wr
    all_goals first | contradiction | exact wr | skip
    all_goals
      obtain ⟨tail,rfl,_⟩ := wr
      exact List.prefix_append _ _
  have shrink (p : Path) (hp : v.path <+: p) (hw : u.path <+: p) (sub : p <+: q) :
      ConflictAt (pre ++ v :: gap) u p :=
    .inr ⟨write_sub wr hw sub,k,.inr ⟨pre,v,gap,rfl,⟨mark.1,hp⟩,
      fun w mem clear => kept w mem (clear_mono sub w _ clear)⟩⟩
  rcases List.prefix_or_prefix_of_prefix left right with h|h
  · exact ⟨u.path,by simp,shrink _ h (List.prefix_refl _) right⟩
  · exact ⟨v.path,by simp,shrink _ (List.prefix_refl _) h left⟩

/-- It suffices to test the current path and the paths that have already
    appeared in the local trace. In particular, no bound on descendant depth
    enters the finite check. -/
theorem allowed_named (prior : List Use) (u : Use) (s : State)
    (eq : prior.foldl advance (fun _ => available) = s)
    (ok : ∀ q ∈ (u :: prior).map Use.path,
      (ReadsPlace u q → CanRead (s q)) ∧ (WritesPlace u q → CanWrite (s q))) :
    Allowed s u := by
  have tracked (pre tail : List Use) (st : State) (h : Records pre st) :
      Records (pre ++ tail) (tail.foldl advance st) := by
    induction tail generalizing pre st with
    | nil => simpa
    | cons a rest ih => simpa using ih _ _ (h.step a)
  have recd : Records prior s := by
    rw [← eq]
    simpa using tracked [] prior _ initial
  rw [per_place]
  intro q
  apply (at_place recd u q).mp
  intro conflict
  obtain ⟨p,mem,clash⟩ := named conflict
  exact (at_place recd u p).mpr (ok p mem) clash

private def Clear (prior xs : List Use) :=
  ∀ pre u rest, xs = pre ++ u :: rest → ∀ q, ¬ ConflictAt (prior ++ pre) u q

private theorem clear_cons (prior : List Use) (u : Use) (xs : List Use)
    : Clear prior (u :: xs)
      ↔ (∀ q, ¬ ConflictAt prior u q) ∧ Clear (prior ++ [u]) xs := by
  constructor
  · intro h
    refine ⟨by simpa using h [] u xs rfl, ?_⟩
    rintro pre v rest rfl
    simpa using h (u :: pre) v rest rfl
  · rintro ⟨first,later⟩ (_|⟨v,pre⟩) w rest eq
    · cases eq
      simpa using first
    · cases eq
      simpa using later pre w rest rfl

private theorem clear_entry (xs : List Use) : Clear [] xs ↔ ¬ Conflict xs := by
  constructor
  · rintro ok ⟨pre,u,rest,eq,q,_,bad⟩
    exact ok pre u rest eq q bad
  · intro ok pre u rest eq q bad
    exact ok ⟨pre,u,rest,eq,named bad⟩

private theorem accepts_iff (p : Path → Permissions) (ys : List Use) (h : Records xs s)
    : Accepts p s ys ↔ (∀ u ∈ ys, Typed p u) ∧ Clear xs ys := by
  induction ys generalizing xs s with
  | nil => simp [Accepts,Clear]
  | cons u ys ih =>
      rw [Accepts,List.forall_mem_cons,clear_cons,ih (h.step u),per_place,
        forall_congr' (at_place h u)]
      simp only [and_assoc,and_left_comm,and_comm]

theorem trace_characterization
    : ∀ p ready xs, AcceptsFrom p ready xs ↔ TraceConditions p ready xs := by
  intro p ready xs
  unfold AcceptsFrom TraceConditions
  cases fromEntry ready xs with
  | none => simp
  | some ys => simp [Option.elim,accepts_iff p ys initial,clear_entry]

end Rust.Borrow.Places

namespace Rust.Coverage
open Rust.Borrow Rust.Borrow.Places
open Rattle.Language (Local local_types)

/-- The exact obligations on a compiler and its source correspondence.
    They quantify over the original acceptance predicate, including any
    accepted inputs on which translation or access extraction fails. -/
theorem per_local_coverage_iff
    : ∀ {Source : Type} (acceptedSafe : Source → Prop)
        (lower : Source → Option Rattle.Language.Function)
        (describes : Source → Describes Use)
        (permissions : Source → Local → Path → Permissions),
        PerLocalCoverage acceptedSafe lower describes permissions
        ↔ (∀ src, acceptedSafe src → (lower src).isSome = true)
          ∧ ∀ src f,
              acceptedSafe src
              → lower src = some f
              → SourceTraces f (describes src) (permissions src) := by
  intro Source acceptedSafe lower describes permissions
  constructor
  · intro covered
    constructor
    · intro src ok
      obtain ⟨f,eq,_⟩ := covered src ok
      simp [eq]
    · intro src f ok eq i bound
      obtain ⟨g,code,locals⟩ := covered src ok
      cases Option.some.inj (eq.symm.trans code)
      obtain ⟨witness,safe⟩ := locals i bound
      exact ⟨witness,fun xs h => (trace_characterization _ _ _).mp (safe xs h)⟩
  · rintro ⟨total,events⟩ src ok
    obtain ⟨f,code⟩ := Option.isSome_iff_exists.mp (total src ok)
    refine ⟨f,code,?_⟩
    intro i bound
    obtain ⟨witness,checks⟩ := events src f ok code i bound
    exact ⟨witness,fun xs h => (trace_characterization _ _ _).mpr (checks xs h)⟩

variable {Source : Type} {acceptedSafe : Source → Prop}
  {lower : Source → Option Rattle.Language.Function}
  {describes : Source → Describes Use} {permissions : Source → Local → Path → Permissions}

theorem per_local_coverage_of_traces
    (total : ∀ src, acceptedSafe src → (lower src).isSome = true)
    (events
      : ∀ src f,
          acceptedSafe src
          → lower src = some f
          → SourceTraces f (describes src) (permissions src))
    : PerLocalCoverage acceptedSafe lower describes permissions :=
  (per_local_coverage_iff _ _ _ _).mpr ⟨total,events⟩

/-- A single rejected translation refutes coverage for *any* choice of
    source evidence or permissions. -/
theorem unsupported {src : Source} (ok : acceptedSafe src) (failed : lower src = none)
    : ¬ PerLocalCoverage acceptedSafe lower describes permissions := by
  intro covered
  have total := (per_local_coverage_iff _ _ _ _).mp covered |>.1 src ok
  simp [failed] at total

end Rust.Coverage
