-- Local: Shared proofs for linear access graphs with optional bounds checks.
import Rust.Proofs.BorrowSafety.Function

namespace Tests.Rust.Bounds
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places
open Rattle.Language (Function local_types)

theorem entryVia {src : Source} {n} {s : Slot} {m : Bool}
    (bound : s.1 < n) (kind : src.kind s = some m)
    : ViaSlot src (initialAt src n) s m :=
  ⟨⟨some (.input s),[],true⟩,m,by simp [initialAt,bound,kind],⟨rfl,by simp⟩,kind,id⟩

theorem entryOperand {src : Source} {n i : Nat} {move : Bool} (bound : i < n)
    (kinds : ∀ item ∈ src.components (i,[]), src.kind item.1 = some item.2)
    (copy
      : ∀ item ∈ src.components (i,[]),
          move = false → .behind ∉ item.1.2 → item.2 = false)
    : OperandOk src (initialAt src n) ⟨(i,[]),move⟩ := by
  by_cases contains : src.contains i [] = true
  · refine (ite_eq_left contains).mpr ⟨trivial,?_⟩
    intro item h
    have shape : Under (i,[]) item.1 := of_decide_eq_true (List.mem_filter.mp h).2
    have kind := kinds item h
    have via := entryVia (by change item.1.1 < n; rw [← shape.1]; exact bound) kind
    obtain ⟨o,_,get,ready,_,_⟩ := via
    exact ⟨⟨o,item.2,get,ready,kind,fun h => by contradiction⟩,copy item h⟩
  · exact (ite_eq_right contains).mpr ⟨Bool.eq_false_iff.mpr contains,trivial⟩

private def blocks (xs ys : List Step) : Graph Step
  | 0 => some (xs,[1])
  | 1 => some (ys,[])
  | _ => none

theorem indexed {s : Source} {f : Function} {xs ys : List Step}
    (first : s.accesses f 0 = some (xs.flatMap Step.source,[1]))
    (last : s.accesses f 1 = some (ys.flatMap Step.source,[]))
    (routes : s.routes 0 = some (routing xs 0))
    (endRoutes : s.routes 1 = some (routing ys 0))
    (bound : ((xs ++ ys).flatMap Step.events).all (fun e => e.1 < (local_types f).length))
    (noReturn : ∀ i, Step.giveBack i ∉ xs)
    (ends : ∀ i, Step.giveBack i ∈ ys → ys.getLast? = some (.giveBack i))
    (exit
      : s.contains f.parameters.length []
        → ys.getLast? = some (.giveBack f.parameters.length))
    (flow : Follows s f (Flow.initial s f) (xs ++ ys))
    (access
      : ∀ i,
          i < (local_types f).length
          → AcceptsFrom (s.permissions i) (decide (i < f.parameters.length))
              (uses (xs ++ ys) i))
    : Rust.BorrowSafe s f := by
  refine ⟨blocks xs ys,linear_checks (xs := xs ++ ys) ?_ flow access ?_⟩
  · rw [List.flatMap_append] at bound
    refine ⟨fun i => i = 0 ∨ i = 1,.inl rfl,?_⟩
    rintro _ (rfl|rfl)
    · refine ⟨_,_,rfl,first,by simp,?_,fun i h => (noReturn i h).elim,routes,by simp⟩
      intro i u mem
      exact of_decide_eq_true (List.all_eq_true.mp bound (i,u) (List.mem_append_left _ mem))
    · refine ⟨_,_,rfl,last,by simp,?_,fun i h => ⟨rfl,ends i h⟩,endRoutes,fun _ => exit⟩
      intro i u mem
      exact of_decide_eq_true (List.all_eq_true.mp bound (i,u) (List.mem_append_right _ mem))
  · intro zs path
    cases path with
    | stop row sub => cases row; exact sub.trans (List.prefix_append _ _)
    | edge row mem rest =>
        cases row
        obtain rfl := List.mem_singleton.mp mem
        cases rest with
        | stop row sub => cases row; exact (List.prefix_append_right_inj _).mpr sub
        | edge row mem => cases row; contradiction

-- All paths of these small functions are prefixes of the successful path.
-- The pattern's short branch skips the assignments and goes to an empty exit.
private def threeBlocks (a b c : List Step) (js ks : List Nat) : Graph Step
  | 0 => some (a,js)
  | 1 => some (b,ks)
  | 2 => some (c,[])
  | _ => none

theorem line {a b c : List Step} {js ks : List Nat} {s : Source} {f : Function}
    (edges : ∀ j ∈ js, j = 1 ∨ j = 2 ∧ c = [])
    (next : ∀ k ∈ ks, k = 2)
    (rows : Matches s f (threeBlocks a b c js ks))
    (flow : Follows s f (Flow.initial s f) (a ++ (b ++ c)))
    (perm
      : ∀ i,
          i < (local_types f).length
          → AcceptsFrom (s.permissions i) (decide (i < f.parameters.length))
              (uses (a ++ (b ++ c)) i))
    : Rust.BorrowSafe s f := by
  refine ⟨_,linear_checks rows flow perm ?_⟩
  intro zs path
  cases path with
  | stop row sub => cases row; exact sub.trans (List.prefix_append _ _)
  | edge row mem tail =>
      cases row
      apply (List.prefix_append_right_inj _).mpr
      rcases edges _ mem with rfl|⟨rfl,rfl⟩
      · cases tail with
        | stop row sub => cases row; exact sub.trans (List.prefix_append _ _)
        | edge row mem tail =>
            cases row
            obtain rfl := next _ mem
            cases tail with
            | stop row sub => cases row; exact (List.prefix_append_right_inj _).mpr sub
            | edge row mem => cases row; contradiction
      · cases tail with
        | stop row sub => cases row; exact sub.trans (by simp)
        | edge row mem => cases row; contradiction

def scalarCheck (src : Source) : Step → Bool
  | .read i p false => !src.contains i p && !p.contains .behind
  | .write i [] => !src.contains i []
  | _ => false

private theorem noDeref {src : Source} {env : Environment} {i p} (pure : .behind ∉ p)
    : Through src env i false [] p := by
  have check (pre : Path) (p : Path) (pure : .behind ∉ p)
      : Through src env i false pre p := by
    induction p generalizing pre with
    | nil => trivial
    | cons a p ih =>
        cases a
        · exact ih _ fun h => pure (.tail _ h)
        · exact ih _ fun h => pure (.tail _ h)
        · exact False.elim (pure (.head _))
  exact check _ _ pure

theorem scalarChecks {src : Source} {f : Function} (env : Environment) (xs : List Step)
    (ok : xs.all (scalarCheck src))
    : Follows src f env xs ∧ xs.foldl Flow.update env = env := by
  induction xs with
  | nil => exact ⟨trivial,rfl⟩
  | cons e xs ih =>
      obtain ⟨use,rest⟩ := Bool.and_eq_true_iff.mp ok
      cases e <;> try contradiction
      case read i p m =>
        cases m <;> try contradiction
        obtain ⟨raw,path⟩ := Bool.and_eq_true_iff.mp use
        have scalar : src.contains i p = false := by simpa using raw
        have noPointer : .behind ∉ p := by simpa using path
        exact ⟨
          ⟨
            (ite_eq_right (by simp [scalar])).mpr ⟨scalar,noDeref noPointer⟩,(ih rest).1
          ⟩,(ih rest).2
        ⟩
      case write i p =>
        cases p <;> try contradiction
        exact ⟨⟨⟨by simpa [scalarCheck] using use,trivial⟩,(ih rest).1⟩,(ih rest).2⟩

def typedUse (copying mutable : Path → Bool) (u : Use) : Bool :=
  match u.action with
  | .copy => copying u.path
  | .write | .destroy | .lend _ => mutable u.path
  | .move => !u.path.contains .behind
  | _ => true

private theorem typedByCheck {copying mutable : Path → Bool} (u : Use)
    (h : typedUse copying mutable u)
    : Typed (fun p => ⟨copying p,mutable p⟩) u := by
  rcases u with ⟨p,a⟩
  cases a <;> simp [typedUse,Typed,Authorized] at * <;> assumption

private def simpleTrace : List Use → Bool
  | [] | [_] => true
  | u :: v :: rest => (u.action matches .copy | .inspect) && simpleTrace (v :: rest)

private theorem acceptsSimple {copying mutable : Path → Bool} (xs : List Use)
    (simple : simpleTrace xs) (typed : ∀ u ∈ xs, Typed (fun p => ⟨copying p,mutable p⟩) u)
    : Accepts (fun p => ⟨copying p,mutable p⟩) (fun _ => available) xs := by
  induction xs with
  | nil => trivial
  | cons u xs ih =>
      refine ⟨typed u (.head _),initial_allowed _,?_⟩
      cases xs with
      | nil => trivial
      | cons v rest =>
          obtain ⟨quiet,simple⟩ := Bool.and_eq_true_iff.mp simple
          have tail := ih simple (fun _ h => typed _ (.tail _ h))
          rcases u with ⟨p,a⟩
          cases a <;> first | exact tail | contradiction

def localCheck (copying mutable : Path → Bool) (ready : Bool) (xs : List Use) : Bool :=
  (fromEntry ready xs).any
    fun xs =>
      simpleTrace xs && xs.all (typedUse copying mutable)

theorem checkedLocal {copying mutable : Path → Bool} {ready : Bool} {uses : List Use}
    (h : localCheck copying mutable ready uses)
    : AcceptsFrom (fun p => ⟨copying p,mutable p⟩) ready uses := by
  unfold localCheck at h
  unfold AcceptsFrom
  generalize fromEntry ready uses = xs at *
  cases xs with
  | none => contradiction
  | some xs =>
      obtain ⟨simple,typed⟩ := Bool.and_eq_true_iff.mp h
      exact acceptsSimple xs simple (fun u m =>
        typedByCheck u (List.all_eq_true.mp typed u m))

def observes (e : Event) : Bool := e.2.action matches .copy | .inspect | .write

-- A checked sequence of ordinary reads and scalar writes leaves the
-- initial origins intact. The fixed empty route table excludes transfers.
theorem observations_unchanged {s : Source} {f : Function} {env : Environment}
    {xs : List Step} {offset : Nat} (flow : Follows s f env xs)
    (events : (xs.flatMap Step.source).all observes) (routes : routing xs offset = [])
    (empty : ∀ k, env.active k = none)
    : xs.foldl Flow.update env = env := by
  induction xs generalizing offset with
  | nil => rfl
  | cons e xs ih =>
      cases e with
      | write | inspect =>
          exact ih (offset := offset + 1) flow.2 (Bool.and_eq_true_iff.mp events).2 routes
      | read i p m =>
          cases m
          · exact ih (offset := offset + 1) flow.2 (Bool.and_eq_true_iff.mp events).2 routes
          · contradiction
      | finish _ k =>
          obtain ⟨_,_,active,_⟩ := flow.1
          rw [empty] at active
          contradiction
      | activate a =>
          have active := flow.1.1
          change env.active a.key = _ at active
          rw [empty] at active
          contradiction
      | route => contradiction
      | borrow a | borrowField a _ _ =>
          cases m : a.mutable <;> simp [Step.source,Step.events,Loan.issue,observes,m] at events
      | _ => contradiction

private def resultOf : Step → Option Nat
  | .giveBack i => some i
  | _ => none

private def returns (xs : List Step) := xs.getLast?.bind resultOf

def matchesRow (s : Source) (f : Function) (g : Graph Step) (blocks b : Nat) : Bool :=
  (g b).any
    fun (xs,next) =>
      decide (s.accesses f b = some (xs.flatMap Step.source,next))
      && decide (s.routes b = some (routing xs 0))
      && next.all (· < blocks)
      && (xs.flatMap Step.events).all (·.1 < (local_types f).length)
      && xs.all
          (fun e => (resultOf e).all (fun i => next.isEmpty && returns xs == some i))
      && (!(next.isEmpty && s.returnsAt b && s.contains f.parameters.length [])
          || returns xs == some f.parameters.length)

private theorem returnsLast {xs : List Step} {i : Nat} (h : returns xs = some i)
    : xs.getLast? = some (.giveBack i) := by
  unfold returns at h
  cases last : xs.getLast? with
  | none => simp [last] at h
  | some e =>
      cases e <;> simp_all [resultOf]

theorem rowsMatch {s : Source} {f : Function} {g : Graph Step} {blocks : Nat}
    (entry : 0 < blocks) (allRows : (List.range blocks).all (matchesRow s f g blocks))
    : Matches s f g := by
  refine ⟨(· < blocks),entry,?_⟩
  intro b reachable
  have check := List.all_eq_true.mp allRows b (List.mem_range.mpr reachable)
  cases row : g b with
  | none => simp [matchesRow,row] at check
  | some pair =>
      obtain ⟨xs,next⟩ := pair
      simp only [matchesRow,row,Option.any_some,Bool.and_eq_true,decide_eq_true_eq]
        at check
      obtain ⟨⟨⟨⟨⟨read,routes⟩,edges⟩,bound⟩,ends⟩,returned⟩ := check
      refine ⟨xs,next,rfl,read,fun j h => by simpa using List.all_eq_true.mp edges j h,
        fun i u h => by simpa using List.all_eq_true.mp bound (i,u) h,?_,routes,?_⟩
      · intro i h
        have finish := List.all_eq_true.mp ends (.giveBack i) h
        change next.isEmpty && (returns xs == some i) = true at finish
        exact ⟨List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp finish).1,
          returnsLast (beq_iff_eq.mp (Bool.and_eq_true_iff.mp finish).2)⟩
      · rintro ⟨done,normal⟩ ref
        have fin : (returns xs == some f.parameters.length) = true := by simpa [done,normal,ref] using returned
        exact returnsLast (beq_iff_eq.mp fin)

theorem splitPrefix {g : Graph Step} {i : Nat} {row xs : List Step} {next : List Nat}
    (same : g i = some (row,next)) (p : PrefixOf g i xs)
    : xs <+: row ∨ ∃ j rest, j ∈ next ∧ PrefixOf g j rest ∧ xs = row ++ rest := by
  cases p with
  | stop got front =>
      cases Option.some.inj (same.symm.trans got)
      exact .inl front
  | edge got mem rest =>
      cases Option.some.inj (same.symm.trans got)
      exact .inr ⟨_,_,mem,rest,rfl⟩

theorem endPrefix {g : Graph Step} {i : Nat} {row xs : List Step}
    (same : g i = some (row,[])) (p : PrefixOf g i xs)
    : xs <+: row := by
  rcases splitPrefix same p with h|⟨_,_,impossible,_⟩
  · exact h
  · contradiction

theorem prependPrefix {g : Graph Step} {i j : Nat} {row xs tail : List Step}
    (same : g i = some (row,[j])) (p : PrefixOf g i xs)
    (sub : ∀ ys, PrefixOf g j ys → ys <+: tail)
    : xs <+: row ++ tail := by
  rcases splitPrefix same p with h|⟨_,ys,hit,path,rfl⟩
  · exact h.trans (List.prefix_append _ _)
  · obtain rfl := List.mem_singleton.mp hit
    exact (List.prefix_append_right_inj _).mpr (sub ys path)

end Tests.Rust.Bounds
