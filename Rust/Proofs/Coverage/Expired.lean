-- Local: Find a reachable use of an expired loan in a proposed schedule.
module

public import Rust.Proofs.Coverage.LoanPaths

@[expose] public section
namespace Rust.Coverage.LoanPaths
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow
open Rattle.Language (Function)

/-- Search for an invalidated, observed input. Conditional absence and
    unread components cannot witness a violation. -/
def expired (s : Source) (env : Environment) (r : Route) : Bool :=
  r.inputs.any fun a =>
    s.contains a.slot.1 a.slot.2 && (s.observed a.slot r.unread).any fun (slot,_) =>
      !env.inactive slot && (env.lookup slot).any fun o => !o.valid

theorem expired_rejects {s env r} (h : expired s env r) : ¬ CanRoute s env r := by
  simp only [expired,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',Option.any_eq_true] at h
  obtain ⟨a,mem,contains,⟨slot,m⟩,observed,present,o,found,invalid⟩ := h
  intro ok
  have operand := (ok.1 a mem).operand
  rw [OperandOk,ite_eq_left contains] at operand
  have via := (operand.2 (slot,m) observed).1
  simp [present] at via
  obtain ⟨p,_,lookup,ready,_⟩ := via
  cases Option.some.inj (found.symm.trans lookup)
  exact Bool.noConfusion (invalid.symm.trans ready.1)

/-- A counterexample concerns a particular graph, never all possible
    placements of loan ends. Check a complete prefix from its entry. -/
def stale (s : Source) (env : Environment) : List Step → Bool
  | [] => false
  | e :: es =>
    (match e with | .route r => expired s env r | _ => false) || stale s (update env e) es

theorem stale_rejects {s f env xs} (h : stale s env xs) : ¬ Follows s f env xs := by
  induction xs generalizing env with
  | nil => contradiction
  | cons e rest ih =>
    intro ok
    rcases Bool.or_eq_true_iff.mp h with hit | next
    · cases e <;> first | contradiction | exact expired_rejects hit ok.valid
    · exact ih next ok.2

def path (g : Graph Step) (i : Nat) : List Nat → Option (List Step)
  | [] => (g i).map Prod.fst
  | j :: rest => do
    let (xs,next) ← g i
    if j ∈ next then (path g j rest).map (xs ++ ·) else none

theorem path_prefix {g i rows xs} (h : path g i rows = some xs) : PrefixOf g i xs := by
  induction rows generalizing i xs with
  | nil =>
    obtain ⟨⟨_,_⟩,found,rfl⟩ := Option.map_eq_some_iff.mp h
    exact .stop found (List.prefix_refl _)
  | cons j rest ih =>
    cases found : g i with
    | none => simp [path,found] at h
    | some data =>
      obtain ⟨events,edges⟩ := data
      by_cases mem : j ∈ edges
      · simp [path,found,mem] at h
        obtain ⟨tail,ok,rfl⟩ := h
        exact .edge found mem (ih ok)
      · simp [path,found,mem] at h

def invalidPath (s : Source) (f : Function) (g : Graph Step) (rows : List Nat) : Bool :=
  (path g 0 rows).any (stale s (initial s f))

theorem invalidPath_sound {s f g rows} (bad : invalidPath s f g rows) : ¬ Checks s f g := by
  simp only [invalidPath,Option.any_eq_true] at bad
  obtain ⟨xs,hit,violation⟩ := bad
  intro ok
  exact stale_rejects violation (ok.1.2 xs (path_prefix hit))

/-- Only the success result carries information. The fuel bounds
    the search, and the selected path is independently checked. -/
def findExpired (s : Source) (g : Graph Step) :
    Nat → Nat → Environment → Option (List Nat)
  | 0,_,_ => none
  | n+1,i,env => do
    let (xs,next) ← g i
    if stale s env xs then return []
    next.findSome? fun j => (findExpired s g n j (xs.foldl update env)).map (j :: ·)

def rejects (s : Source) (f : Function) (g : Graph Step) (fuel : Nat) : Bool :=
  (findExpired s g fuel 0 (initial s f)).any (invalidPath s f g)

theorem rejects_sound {s f g fuel} (h : rejects s f g fuel) : ¬ Checks s f g := by
  simp only [rejects,Option.any_eq_true] at h
  exact invalidPath_sound h.choose_spec.2

end Rust.Coverage.LoanPaths
