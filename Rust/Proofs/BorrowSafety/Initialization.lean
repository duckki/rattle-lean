-- Local: Project source walks and prove initialization and permission requirements.
module

public import Rust.Proofs.BorrowSafety.Function
public import Rust.Proofs.Coverage.Traces

@[expose] public section
namespace Rust.Borrow.Flow
open Rust.Coverage
open Places
open Rattle.Language (Function local_types)

variable {src : Source} {f : Function} {g : Graph Step}

theorem visible_uses (xs : List Step) (i : Rattle.Language.Local)
    : (uses xs i).filter actual = onLocal i (xs.flatMap Step.source) := by
  have commute (ys : List Event)
      : (onLocal i ys).filter actual = onLocal i (ys.filter fun e => actual e.2) := by
    induction ys with
    | nil => rfl
    | cons e es ih =>
        unfold onLocal at *
        cases h : e.1 == i <;> cases a : actual e.2 <;>
          simp only [List.filter_cons,h,a,Bool.false_eq_true,↓reduceIte,List.map_cons,ih]
  rw [uses,commute]
  apply congrArg (onLocal i)
  induction xs with
  | nil => rfl
  | cons e xs ih =>
      rw [List.flatMap_cons,List.flatMap_cons,List.filter_append,ih]
      apply congrArg (· ++ _)
      cases e with
      | retain a => simp [Step.events,Step.source,Loan.finish,release,actual]
      | borrow a | borrowField a _ _ | activate a =>
          cases h : a.mutable
          <;> simp [Step.events,Step.source,Loan.issue,Loan.finish,Loan.bindChild,h,
                release,actual]
      | borrowProduct a pre dest =>
          cases pre <;> cases h : a.mutable <;>
            simp [Step.events,Step.source,Loan.issue,Loan.bindChild,h,actual]
      | borrowParts a p ps =>
          apply List.filter_eq_self.mpr
          intro item mem
          simp only [Step.events,List.mem_cons,List.mem_append,List.mem_map,List.not_mem_nil,or_false] at mem
          rcases mem with rfl | rfl | ⟨q,_,rfl⟩ | rfl
          all_goals cases h : a.mutable <;> simp [Loan.issue,Loan.bindChild,h,actual]
      | read _ _ move => cases move <;> rfl
      | route r =>
          cases written : r.writesResult <;>
          apply List.filter_eq_self.mpr
          all_goals
            intro item h
            simp only [Step.events,Route.events,Route.resultEvents,written,
              Bool.false_eq_true,↓reduceIte,List.mem_append,List.mem_map,
              List.mem_singleton,List.not_mem_nil,or_false] at h
          · obtain ⟨a,_,rfl⟩ := h
            cases a with
            | mk slot move => cases move <;> rfl
          · rcases h with ⟨a,_,rfl⟩ | rfl
            · cases a with
              | mk slot move => cases move <;> rfl
            · rfl
      | _ => rfl

theorem lift_walk {live : Nat → Prop}
    (rows
      : ∀ b,
          live b
          → ∃ xs next,
              g b = some (xs,next)
              ∧ src.accesses f b = some (xs.flatMap Step.source,next)
              ∧ ∀ j ∈ next, live j)
    {b raw} (path : Walk (src.accesses f) b raw) (atBlock : live b)
    : ∃ xs, PrefixOf g b xs ∧ xs.flatMap Step.source = raw := by
  induction path with
  | stop found =>
      obtain ⟨xs,next,h,e,_⟩ := rows _ atBlock
      rw [found] at e
      cases e
      exact ⟨xs,.stop h (List.prefix_refl _),rfl⟩
  | edge found step _ ih =>
      obtain ⟨xs,next,h,e,closed⟩ := rows _ atBlock
      rw [found] at e
      cases e
      obtain ⟨ys,follow,rfl⟩ := ih (closed _ step)
      exact ⟨xs ++ ys,.edge h step follow,List.flatMap_append⟩

/-- Only an initialized history may contain a retained loan.
    Erasure preserves initialization on checked histories. -/
private theorem erase_entry (ready : Bool) (xs ys : List Use)
    (valid : fromEntry ready xs = some ys) :
    fromEntry ready (xs.filter actual) = some (ys.filter actual) := by
  cases ready with
  | true => cases valid; rfl
  | false =>
      induction xs with
      | nil => cases valid; rfl
      | cons u xs ih =>
          obtain ⟨path,action⟩ := u
          cases action <;> cases path <;> first | contradiction | exact ih valid | (cases valid; rfl)

theorem same_first (ready : Bool) (xs : List Use)
    (valid : (fromEntry ready xs).isSome) : (fromEntry ready (xs.filter actual)).isSome := by
  obtain ⟨ys,ok⟩ := Option.isSome_iff_exists.mp valid
  rw [erase_entry _ _ _ ok]; rfl

private theorem projected {traces : Traces} {i : Nat} (source : SourcePath src f traces)
    (safe : Rust.BorrowSafe src f) (hi : i < (local_types f).length)
    : ∃ xs,
        AcceptsFrom (src.permissions i) (decide (i < f.parameters.length)) xs
        ∧ xs.filter actual = traces i := by
  obtain ⟨raw,path,project⟩ := source
  obtain ⟨g,checks⟩ := safe
  obtain ⟨live,start,closed⟩ := checks.1.1
  have rows : ∀ b, live b → ∃ xs next, g b = some (xs,next)
      ∧ src.accesses f b = some (xs.flatMap Step.source,next) ∧ ∀ j ∈ next, live j := by
    intro b hb
    obtain ⟨xs,next,h,e,edges,_⟩ := closed b hb
    exact ⟨xs,next,h,e,edges⟩
  obtain ⟨xs,walk,rfl⟩ := lift_walk rows path start
  exact ⟨uses xs i,checks.2 xs walk i hi,(visible_uses xs i).trans (project i hi)⟩

private theorem next_after_loss {p : Path → Permissions} {s : State} {xs : List Use}
    {u post} (dead : (s []).initialized = false) (ok : Places.Accepts p s xs)
    (eq : xs.filter (fun u => u.action != .deinit && actual u) = u :: post)
    : u = ⟨[],.write⟩ := by
  induction xs generalizing s with
  | nil => contradiction
  | cons a xs ih =>
      obtain ⟨path,action⟩ := a
      simp only [List.filter_cons] at eq
      split at eq
      · obtain ⟨rfl,_⟩ := List.cons.inj eq
        have allowed := ok.2.1
        have root : path = [] := by
          apply Classical.byContradiction
          intro ne
          cases action
          case endLoan => contradiction
          all_goals exact Bool.noConfusion (dead.symm.trans (allowed.1 [] (by simp) (Ne.symm ne)).1)
        subst path
        cases action
        case endLoan => contradiction
        case deinit => contradiction
        case write => rfl
        case header => exact Bool.noConfusion (dead.symm.trans (allowed.2 [] (by simp)).1)
        all_goals exact Bool.noConfusion (dead.symm.trans (allowed.2 []).1)
      · cases action <;> try contradiction
        case deinit =>
          apply ih (s := advance s ⟨path,.deinit⟩) _ ok.2.2 eq
          cases path <;> simp [advance,dead]
        case retain k _ =>
          have allowed := ok.2.1
          cases path with
          | nil => exact Bool.noConfusion (dead.symm.trans (allowed.2 []).1)
          | cons p path =>
            exact Bool.noConfusion (dead.symm.trans (allowed.1 [] (by simp) (by simp)).1)
        case endLoan k _ => exact ih (s := advance s ⟨path,.endLoan k⟩) dead ok.2.2 eq

private theorem next_before_init {p : Path → Permissions} {xs : List Use} {u post}
    (ok : CheckAt p none xs)
    (eq : xs.filter (fun u => u.action != .deinit && actual u) = u :: post)
    : u = ⟨[],.write⟩ := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
      obtain ⟨path,action⟩ := a
      cases action <;> cases path <;>
        first | contradiction | exact ih ok eq | exact (List.cons.inj eq).1.symm

private theorem loss_next {p : Path → Permissions} {s : Option State}
    {xs pre rest : List Use} {u post} {a : Access} (loss : a = .move ∨ a = .deinit)
    (ok : CheckAt p s xs) (eq : xs.filter actual = pre ++ ⟨[],a⟩ :: rest)
    (next : rest.filter (·.action != .deinit) = u :: post)
    : u = ⟨[],.write⟩ := by
  induction xs generalizing s pre with
  | nil => simp at eq
  | cons head xs ih =>
      have tail := ((check_append p s [head] xs).mp ok).2
      simp only [List.filter_cons] at eq
      split at eq
      · cases pre with
        | cons b pre => exact ih tail (List.cons.inj eq).2
        | nil =>
            obtain ⟨rfl,rfl⟩ := List.cons.inj eq
            rw [List.filter_filter] at next
            cases s with
            | none =>
                rcases loss with rfl|rfl
                · exact False.elim ok
                · exact next_before_init tail next
            | some s =>
                rcases loss with rfl|rfl
                · exact next_after_loss (s := advance s ⟨[],.move⟩) rfl tail next
                · exact next_after_loss (s := advance s ⟨[],.deinit⟩) rfl tail next
      · exact ih tail eq

private theorem needs_init {a : Access} (loss : a = .move ∨ a = .deinit)
    : NeedsInitialization a := by
  intro src f traces source safe i hi pre rest u post eq next
  obtain ⟨xs,ok,project⟩ := projected source safe hi
  apply loss_next (p := src.permissions i) (s := atEntry (decide (i < f.parameters.length)))
    loss _ (project.trans eq) next
  cases h : decide (i < f.parameters.length) <;> rw [h] at ok <;> exact ok

theorem after_move : NeedsInitialization .move := needs_init (.inl rfl)
theorem after_storage : NeedsInitialization .deinit := needs_init (.inr rfl)

/-- Ending one owned field removes exactly its subtree of origins and
    lender bounds. Siblings keep their own bounds and can remain
    borrowed. Every overlapping loan must be through a pointer. -/
theorem storage_end_at {xs i p} (checks : Checks src f g)
    (walk : PrefixOf g 0 (xs ++ [.deinit i p])) :
    let env := xs.foldl Borrow.Flow.update (Borrow.Flow.initial src f)
    let next := Borrow.Flow.update env (.deinit i p)
    Rattle.Typing.Side.behind ∉ p ∧
    (∀ t, Under (i,p) t → next.lookup t = none ∧ next.absent t = false ∧
      ∀ kind, next.lenders t kind = []) ∧
    (∀ t, ¬ Under (i,p) t → next.lookup t = env.lookup t ∧ next.absent t = env.absent t ∧
      next.lenders t = env.lenders t) ∧
    ∀ k a, env.active k = some a → a.loan.owner = i →
      Rattle.Typing.Side.behind ∈ a.loan.path ∨ (¬ p <+: a.loan.path) ∧ ¬ a.loan.path <+: p := by
  have ok := ((follows_append _ _ _ _ _).mp (checks.1.2 _ walk)).2.valid
  refine ⟨ok.1,?_,?_,ok.2⟩ <;> intro t inside <;> simp [update,consume,inside]

/-- Releasing storage clears all its component origins and presence
    information. No live loan of that allocation may cross this step. -/
theorem storage_end
    : ∀ src f g xs i,
        Checks src f g
        → PrefixOf g 0 (xs ++ [.deinit i])
        → let env := xs.foldl Borrow.Flow.update (Borrow.Flow.initial src f)
          let next := Borrow.Flow.update env (.deinit i)
          (∀ path, next.lookup (i,path) = none ∧ next.absent (i,path) = false)
          ∧ ∀ k a,
              env.active k = some a
              → a.loan.owner = i
              → Rattle.Typing.Side.behind ∈ a.loan.path := by
  intro src f g xs i checks path env next
  obtain ⟨_,cleared,_,loans⟩ := storage_end_at checks path
  refine ⟨fun p => ?_,by simpa using loans⟩
  obtain ⟨absent,known,_⟩ := cleared (i,p) (by simp [Under])
  exact ⟨absent,known⟩

theorem function_initialization
    : ∀ src f traces,
        SourcePath src f traces
        → Rust.BorrowSafe src f
        → ∀ i,
            i < (local_types f).length
            → (fromEntry (decide (i < f.parameters.length)) (traces i)).isSome
              = true := by
  intro src f traces source safe i hi
  obtain ⟨xs,ok,project⟩ := projected source safe hi
  rw [← project]
  apply same_first
  unfold AcceptsFrom at ok
  cases h : fromEntry _ _ with
  | none => rw [h] at ok; exact False.elim ok
  | some => rfl

/-- Erasing loan ends preserves the source permissions on each original
    walk. In particular, no placement of ends can authorize a forbidden copy. -/
theorem function_permissions {traces : Traces} (source : SourcePath src f traces)
    (safe : Rust.BorrowSafe src f) {i : Nat} (hi : i < (local_types f).length)
    : Permitted (src.permissions i) (decide (i < f.parameters.length)) (traces i) := by
  obtain ⟨xs,ok,project⟩ := projected source safe hi
  obtain ⟨ys,first,typed,_⟩ := (trace_characterization _ _ _).mp ok
  unfold Permitted
  rw [← project,erase_entry _ _ _ first]
  exact fun u mem => typed u (List.mem_filter.mp mem).1

end Rust.Borrow.Flow
