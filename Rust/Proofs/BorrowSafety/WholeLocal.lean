-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rust.Logic.BorrowSafety.WholeLocal
public import Rust.Correctness.Compatibility.Loans

@[expose] public section
namespace Rust.Borrow

open Rattle.Typing

private theorem read_ok {L : Loans} (h : IsReadable L) : CanRead (facts L) := by
  obtain ⟨w, m, _⟩ := without_here h
  exact ⟨by simp [facts, m], by simpa [has, facts] using w⟩

private theorem free_ok {L : Loans} (h : IsFree L)
    : (facts L).initialized = true ∧ CanWrite (facts L) := by
  obtain ⟨w, r, m, _⟩ := without_here h
  exact ⟨by simp [facts, m], by simpa [has, facts] using w, by simpa [has, facts] using r⟩

private theorem write_ok {L : Loans} (h : IsWritable L) : CanWrite (facts L) := by
  obtain ⟨w, r, _⟩ := without_here h
  exact ⟨by simpa [has, facts] using w, by simpa [has, facts] using r⟩

theorem without_key_filter (k : Key) (ks : List Key)
    : without_key k ks = ks.filter (· != k) := by
  induction ks with
  | nil => rfl
  | cons a ks ih => by_cases h : a = k <;> simp [without_key, h, ih]

/-- The Rattle guards imply Rust's whole-local rules given type permissions. -/
theorem accepts_of_admits
    : ∀ {L : Loans} {xs : List Access} {p : Permissions},
        Admits L xs → (∀ x ∈ xs, Authorized p x) → Accepts p (facts L) xs := by
  intro L xs p h typed
  induction h
  case done => trivial
  all_goals rw [List.forall_mem_cons] at typed
  case copy _ _ ok _ ih => exact ⟨typed.1, read_ok ok, ih typed.2⟩
  case inspect _ _ ok _ ih => exact ⟨read_ok ok,ih typed.2⟩
  case header _ _ ok _ ih => exact ⟨read_ok ok,ih typed.2⟩
  case deinit _ _ ok _ ih => exact ⟨write_ok ok,ih typed.2⟩
  case move _ _ ok _ ih => exact ⟨(free_ok ok).1, (free_ok ok).2, ih typed.2⟩
  case destroy _ _ ok _ ih =>
    exact ⟨typed.1, (free_ok ok).1, (free_ok ok).2, ih typed.2⟩
  case share L k rest ok _ ih =>
    refine ⟨read_ok ok, ?_⟩
    cases L <;> exact ih typed.2
  case retain _ _ _ ok _ ih =>
    exact ⟨typed.1, (free_ok ok).1, (free_ok ok).2, ih typed.2⟩
  case lend _ _ _ ok _ ih =>
    exact ⟨typed.1, (free_ok ok).1, (free_ok ok).2, ih typed.2⟩
  case write _ _ ok _ ih => exact ⟨typed.1, write_ok ok, ih typed.2⟩
  case endLoan L k rest _ ih =>
    cases L <;> simpa [Accepts, facts, marks, after_end, without_key_filter, has] using ih typed.2

/-- A live loan excludes incompatible owner accesses until its end. -/
theorem no_conflicts
    : ∀ {p : Permissions} {s : Facts} {k : Key} {exclusive : Bool}
        {before rest : List Access},
        Accepts p s (before ++ rest)
        → Live s exclusive k
        → .endLoan k ∉ before
        → ∀ a ∈ before, Compatible exclusive a := by
  intro p s k exclusive before rest accepted live ongoing
  induction before generalizing s with
  | nil => simp
  | cons a xs ih =>
      simp only [List.cons_append] at accepted
      rw [List.forall_mem_cons]
      have tail : .endLoan k ∉ xs := fun h => ongoing (List.mem_cons_of_mem _ h)
      have noWrite (h : CanWrite s) : False := by
        simp [Live, h.1, h.2] at live
      have shared (h : CanRead s) : exclusive = false := by
        cases exclusive
        · rfl
        · simp [Live, h.2] at live
      cases a with
      | copy => exact ⟨shared accepted.2.1, ih accepted.2.2 live tail⟩
      | inspect | header => exact ⟨shared accepted.1,ih accepted.2 live tail⟩
      | deinit => exact (noWrite accepted.1).elim
      | share j =>
          have e := shared accepted.1
          refine ⟨e, ih accepted.2 ?_ tail⟩
          subst exclusive
          exact List.mem_cons_of_mem _ live
      | move => exact (noWrite accepted.2.1).elim
      | destroy | lend _ | retain _ => exact (noWrite accepted.2.2.1).elim
      | write => exact (noWrite accepted.2.1).elim
      | endLoan j =>
          have ne : k ≠ j := by
            intro he
            exact ongoing (by simp [he])
          refine ⟨
            trivial,
            ih
              (s :=
                {
                  s with
                    exclusive := s.exclusive.filter (· != j),
                    shared := s.shared.filter (· != j)
                })
              accepted ?_ tail
          ⟩
          cases exclusive <;> simp_all [Live]

-- With only whole-local accesses, every proper subtree carries just the
-- shared loans of the root. A projection could invalidate this invariant.
private inductive Whole : Loans → Prop where
  | only (r : List Key) : Whole (.only r)
  | marked (w r : List Key) (moved : Bool)
    : Whole (.node ⟨w, r, moved, false, ⟨false, none⟩⟩ (.only r) (.only r) (.only r))

private theorem Whole.shared {L : Loans} (h : Whole L) (k : Key)
    : Whole (shared_with k L) := by
  cases h with
  | only r => exact .only (k :: r)
  | marked w r m => exact .marked w (k :: r) m

private theorem Whole.ended {L : Loans} (h : Whole L) (k : Key)
    : Whole (after_end k L) := by
  cases h with
  | only r => exact .only (without_key k r)
  | marked w r m => exact .marked (without_key k w) (without_key k r) m

private theorem Whole.without {L : Loans} {deep : Bool} {ts : List Trouble}
    (h : Whole L) (root : Lacks ts (marks L))
    : Without deep ts L := by
  constructor
  intro path sees
  clear sees
  cases path with
  | nil => exact root
  | cons side path =>
      have child : below side L = .only (marks L).readers := by
        cases h <;> cases side <;> rfl
      rw [marks_at, child]
      have same
          : marks_at path (.only (marks L).readers)
            = marks (.only (marks L).readers) := by
        induction path with
        | nil => rfl
        | cons _ _ ih => exact ih
      rw [same]
      induction ts with
      | nil => trivial
      | cons t ts ih =>
          refine ⟨?_, ih root.2⟩
          cases t <;> first | rfl | exact root.1

private theorem admits_of_accepts {L : Loans} {p : Permissions} {xs : List Access}
    (whole : Whole L) (accepted : Accepts p (facts L) xs)
    : Admits L xs := by
  induction xs generalizing L with
  | nil => exact .done
  | cons a xs ih =>
      have intact : has .a_break (marks L) = false := by cases whole <;> rfl
      have readable (r : CanRead (facts L)) : IsReadable L := by
        apply whole.without
        exact ⟨
          by simpa [has, facts] using r.2,
          by simpa [facts] using r.1,
          intact,
          trivial
        ⟩
      have writable (w : CanWrite (facts L)) : IsWritable L := by
        apply whole.without
        simpa [Lacks, has, facts, CanWrite] using w
      have free (m : (facts L).initialized = true) (w : CanWrite (facts L))
          : IsFree L := by
        apply whole.without
        obtain ⟨a, b, _⟩ := without_here (writable w)
        exact ⟨a, b, by simpa [facts] using m, intact, trivial⟩
      cases a with
      | copy => exact .copy (readable accepted.2.1) (ih whole accepted.2.2)
      | inspect => exact .inspect (readable accepted.1) (ih whole accepted.2)
      | header => exact .header (readable accepted.1) (ih whole accepted.2)
      | deinit => exact .deinit (writable accepted.1) (ih (.marked [] [] true) accepted.2)
      | move =>
          exact .move (free accepted.1 accepted.2.1) (ih (.marked [] [] true) accepted.2.2)
      | destroy =>
          exact .destroy (free accepted.2.1 accepted.2.2.1)
            (ih (.marked [] [] true) accepted.2.2.2)
      | share k =>
          refine .share (readable accepted.1) (ih (whole.shared k) ?_)
          cases L <;> exact accepted.2
      | retain k =>
          exact .retain (free accepted.2.1 accepted.2.2.1)
            (ih (.marked [k] [] false) accepted.2.2.2)
      | lend k =>
          exact .lend (free accepted.2.1 accepted.2.2.1)
            (ih (.marked [k] [] false) accepted.2.2.2)
      | write => exact .write (writable accepted.2.1) (ih (.only []) accepted.2.2)
      | endLoan k =>
          refine .endLoan (ih (whole.ended k) ?_)
          cases L <;> simpa [Accepts, facts, marks, after_end, without_key_filter, has] using accepted

/-- Both judgments concern the same Rattle body, local and source evidence.
    Begin with an initialized local and no outstanding loans. -/
theorem whole_local_loan_equivalence
    : ∀ (describes : Accesses) (body : Rattle.Language.Body) (i : Rattle.Language.Local)
        (p : Permissions),
        (∀ xs, describes body i xs → ∀ x ∈ xs, Authorized p x)
        → (Borrow.BorrowSafe describes body i p available
            ↔ LoanSafe describes body i clean) := by
  intro describes body i p typed
  constructor
  · rintro ⟨existsTrace, accepted⟩
    exact ⟨existsTrace, fun xs hx => admits_of_accepts (p := p) (.only []) (accepted xs hx)⟩
  · rintro ⟨existsTrace, admitted⟩
    exact ⟨existsTrace, fun xs hx => accepts_of_admits (admitted xs hx) (typed xs hx)⟩

end Rust.Borrow
