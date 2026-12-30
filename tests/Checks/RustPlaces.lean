-- Local: Regression proofs for the Rust adaptation of Rattle.
import Rust.Translation
import Checks.RustTranslation
import Rust.Proofs
import Rust.Proofs.Coverage.PlaceGraph

open Rust.Coverage (Traces)
open Rust.Translation.Projection (accesses pathOf statements twoPhase)

namespace Tests.Rust.Places
open Miri.MIR Rattle.Typing
open Rust.Borrow (Permissions available Describes)
open Rust.Borrow.Places

section
open Rust.Coverage.FlowCheck

-- A collision in the finite index never identifies two registers. A
-- missing name is rejected even if its bucket contains that same path.
private def keyed (depth i : Nat) (q : Path) :=
  let names := Names.index [(0,[]),(0,field 1),(2,[]),(0,[])] depth
  (run names (fun _ _ => (true,true)) (entry 5)
    [(0,⟨field 1,.move⟩),(i,⟨q,.copy⟩)]).isSome

example : keyed 1 2 [] := by decide +kernel
example : keyed 4 2 [] := by decide +kernel
example : !keyed 1 4 [] := by decide +kernel
example : !keyed 0 2 (field 1) := by decide +kernel
example : !keyed 1 0 [] := by decide +kernel
example : !keyed 4 0 [] := by decide +kernel

end

-- A binding of type &mut (u8, u8) need not itself be mutable.
def pairRef (q : Path) : Permissions := ⟨False, Side.behind ∈ q⟩

def first : Path := .behind :: field 0
def second : Path := .behind :: field 1
def split : List Use := [⟨first, .lend 1⟩, ⟨second, .lend 2⟩]
def swap : List Use := [⟨field 1, .move⟩, ⟨field 0, .move⟩]

theorem split_ok : Accepts pairRef (fun _ => available) split :=
  (split_borrow pairRef first second 1 2 (by simp [pairRef, first])
    (by simp [pairRef, second])).mpr
    (by decide)

-- Disjoint moves of arbitrary T, with neither Copy nor mutability.
theorem swap_ok : Accepts (fun _ => ⟨False, False⟩) (fun _ => available) swap := by
  exact ⟨
    ⟨trivial, fun _ => by decide⟩,
    initial_allowed _,
    ⟨trivial, fun _ => by decide⟩,
    allowed_apart _ _ (by decide) (by decide),
    trivial
  ⟩

-- For the straight-line compiler fixtures, check the actual projected
-- statements and the corresponding Rattle body of the first parameter.
def uses (f : Rust.MIR.Function) (i : LocalId) : Option (List Use) := do
  let [b] := f.body.basicBlocks.toList | none
  let .Return := b.terminator.kind | none
  statements i b.statements

def lower (f : Rust.MIR.Function) : Option Rattle.Language.Function :=
  Tests.Rust.Translation.result f

def lowered (f : Rust.MIR.Function) := (lower f).map (·.body)

def describes (f : Rust.MIR.Function) : Describes Use :=
  fun body i xs => lowered f = some body ∧ i = 0 ∧ uses f 1 = some xs

theorem fixture (f : Rust.MIR.Function) {xs : List Use} {p : Path → Permissions}
    (translated : (lowered f).isSome = true) (events : uses f 1 = some xs)
    (ok : Accepts p (fun _ => available) xs)
    : ∃ body, BorrowSafe (describes f) body 0 p ∧ LoanSafe (describes f) body 0 := by
  obtain ⟨body, code⟩ := Option.isSome_iff_exists.mp translated
  have h : BorrowSafe (describes f) body 0 p := by
    refine ⟨⟨xs, code, rfl, events⟩, ?_⟩
    rintro ys ⟨_, _, e⟩
    exact Option.some.inj (events.symm.trans e) ▸ ok
  exact ⟨body, h, ((place_characterization _ _ _ _).mp h).1⟩

-- Hand-supplied source evidence for split. Include each first assignment.
-- The two temporary &mut values are consumed by the tuple,
-- which is consumed by Return. The optimized copies do not imply Copy.
def splitPermissions (i : Nat) : Path → Permissions :=
  if i = 0 then pairRef else fun _ => ⟨False, False⟩

def splitEvidence (src : Rust.MIR.Function) : Describes Use :=
  fun body i xs =>
    lowered src = some body
    ∧ if 4 ≤ i then
        xs = []
      else if i = 0 then
        uses src 1 = some xs
      else
        xs = [⟨[], .write⟩, ⟨[], .move⟩]
        ∧ if i = 1 then
            uses src 0 = some [⟨[], .write⟩]
          else
            uses src i = some [⟨[], .write⟩, ⟨[], .copy⟩]

theorem split_covered (src : Rust.MIR.Function)
    (size : (lower src).map (fun f => (Rattle.Language.local_types f).length) = some 12)
    (params : (lower src).map (fun f => f.parameters.length) = some 1)
    (arg : uses src 1 = some split)
    (ret : uses src 0 = some [⟨[], .write⟩])
    (a : uses src 2 = some [⟨[], .write⟩, ⟨[], .copy⟩])
    (b : uses src 3 = some [⟨[], .write⟩, ⟨[], .copy⟩])
    : Rust.Coverage.Covered (lower src) (splitEvidence src) splitPermissions := by
  obtain ⟨f, code, n⟩ := Option.map_eq_some_iff.mp size
  refine ⟨f, code, ?_⟩
  intro (i : Nat) bound
  change (Rattle.Language.local_types f).length = 12 at n
  simp [code] at params
  rw [params]
  have body : lowered src = some f.body := by simp [lowered, code]
  by_cases tail : 4 ≤ i
  · refine ⟨⟨[], body, by simp [tail]⟩, ?_⟩
    rintro xs ⟨_, e⟩
    rw [ite_eq_left tail] at e
    rw [e, decide_eq_false (show ¬i < 1 by omega)]
    trivial
  by_cases h : i = 0
  · subst i
    refine ⟨⟨split, body, by simpa using arg⟩, ?_⟩
    rintro xs ⟨_, e⟩
    simp [arg] at e
    exact e ▸ split_ok
  · have notParam : ¬ i < 1 := by simpa using h
    rw [decide_eq_false notParam]
    have evidence : splitEvidence src f.body i [⟨[], .write⟩, ⟨[], .move⟩] := by
      refine ⟨body, ?_⟩
      simp only [ite_eq_right tail, ite_eq_right h, true_and]
      split
      · exact ret
      · rename_i ne
        have small : i < 4 := by omega
        have cases4 : ∀ j : Fin 4, j.val ≠ 0 → j.val ≠ 1 → j.val = 2 ∨ j.val = 3 := by decide
        have pos : i = 2 ∨ i = 3 := cases4 ⟨i, small⟩ h ne
        rcases pos with rfl | rfl
        · exact a
        · exact b
    refine ⟨⟨_, evidence⟩, ?_⟩
    rintro xs ⟨_, e⟩
    rw [ite_eq_right tail, ite_eq_right h] at e
    rw [e.1]
    exact ⟨⟨trivial, fun _ => by simp⟩, initial_allowed _, trivial⟩

-- Overlapping loans: the same field twice or a parent and a field.
example
    : ¬ Accepts pairRef (fun _ => available) [⟨first, .lend 1⟩, ⟨first, .lend 2⟩] := by
  rw [split_borrow _ _ _ _ _ (by simp [pairRef, first]) (by simp [pairRef, first])]
  simp

example : ¬ Admits clean [⟨[.behind], .lend 1⟩, ⟨first, .lend 2⟩] := by
  rw [← trace_equivalence (p := pairRef) (by
    simp [Typed, Rust.Borrow.Authorized, pairRef, first]),
    split_borrow _ _ _ _ _ (by simp [pairRef]) (by simp [pairRef, first])]
  decide

example
    : ¬ Accepts (fun _ => ⟨False, False⟩) (fun _ => available)
          [⟨field 1, .move⟩, ⟨field 1, .move⟩] := by
  intro h
  have bad := (h.2.2.2.1.2 []).1
  simp [advance] at bad

-- The original reference becomes usable again at the end of the reborrow.
theorem resume (q : Path) (p : Path → Permissions) (writable : (p q).mutable)
    : Accepts p (fun _ => available) [⟨q, .lend 1⟩, release 1, ⟨q, .lend 2⟩] := by
  have ended : advance (advance (fun _ => available) ⟨q, .lend 1⟩) (release 1) =
      (fun _ => available) := by
    funext r
    simp only [release, advance]
    split <;> try split
    all_goals rfl
  refine ⟨
    ⟨(p q).mutation.of_reassign 1 writable, by simp⟩,
    initial_allowed _,
    ⟨trivial, by simp [release]⟩,
    trivial,
    ?_
  ⟩
  rw [ended]
  exact ⟨⟨(p q).mutation.of_reassign 2 writable, by simp⟩, initial_allowed _, trivial⟩

-- A write to the binding stops at the reference boundary. The second
-- reborrow in rebind reaches the new referent, without ending loan 1.
example
    : Accepts (fun _ => ⟨False, True⟩) (fun _ => available)
        [⟨[.behind], .lend 1⟩, ⟨[], .write⟩, ⟨[.behind], .lend 2⟩] := by
  refine ⟨
    ⟨trivial, by simp⟩,
    initial_allowed _,
    ⟨trivial, by simp⟩,
    ?_,
    ⟨trivial, by simp⟩,
    ?_,
    trivial
  ⟩
  · refine ⟨by simp [Accessible], ?_⟩
    intro q sees
    have outside : ¬ [Side.behind] <+: q := by
      rintro ⟨tail, rfl⟩
      simp at sees
    simp [advance, outside, Rust.Borrow.CanWrite, available]
  · simp [Allowed, Accessible, advance, Rust.Borrow.CanRead, Rust.Borrow.CanWrite,
      available]

-- A shared reborrow of the pair excludes writing either field.
example
    : ¬ Accepts pairRef (fun _ => available)
          [⟨[.behind], .share 1⟩, ⟨second, .write⟩] := by
  intro h
  have bad := (h.2.2.2.1.2 [] (by simp)).2
  simp [advance, second] at bad

-- Loan guards alone cannot establish Copy for a mutable reference.
example
    : Admits clean [⟨[], .copy⟩]
      ∧ ¬ Accepts pairRef (fun _ => available) [⟨[], .copy⟩] := by
  constructor
  · apply (trace_equivalence (p := fun _ => ⟨True, False⟩)
      (by simp [Typed, Rust.Borrow.Authorized])).mp
    exact ⟨⟨trivial, by simp⟩, initial_allowed _, trivial⟩
  · exact fun h => h.1.1

example
    : accesses 1 7 (.Assign ⟨2, #[]⟩ (.Ref .Erased .Shared ⟨1, #[.Deref, .Field 1 0]⟩))
      = some [⟨second, .share 7⟩] := by rfl

example
    : pathOf ⟨1, #[.Deref, .Field 0 1, .Field 1 2]⟩
      = some (.behind :: (field 0 ++ field 1)) := by rfl

example : pathOf ⟨1, #[.Deref, .Index 2]⟩ = none := by rfl

example
    : accesses 1 7 (.Assign ⟨2, #[]⟩ (.Ref .Erased (.Mut .TwoPhaseBorrow) ⟨1, #[]⟩))
      = none := by rfl

-- replace(x, *x) reserves *x before reading it, then takes the exclusive
-- loan. With an explicit &mut *x the read conflicts immediately (E0503).
def byteRef (q : Path) : Permissions := ⟨q = [.behind], q = [.behind]⟩

theorem receiver_permissions
    : Accepts byteRef (fun _ => available)
        (twoPhase [.behind] 1 [⟨[.behind], .copy⟩]) := by
  have ended : advance (advance (fun _ => available) ⟨[.behind], .share 1⟩) (release 1) =
      (fun _ => available) := by
    funext q
    simp only [advance, release]
    split <;> rfl
  refine ⟨
    ⟨trivial, by simp⟩,
    initial_allowed _,
    ⟨rfl, by simp⟩,
    ?_,
    ⟨trivial, by simp [release]⟩,
    trivial,
    ?_
  ⟩
  · simp [Allowed, Accessible, Rust.Borrow.CanRead, advance, available]
    all_goals intros; split <;> simp
  · change Accepts byteRef (advance (advance (fun _ => available) ⟨[.behind], .share 1⟩)
      (release 1)) [⟨[.behind], .lend 1⟩]
    rw [ended]
    exact ⟨⟨rfl, by simp⟩, initial_allowed _, trivial⟩

example
    : ¬ Accepts byteRef (fun _ => available)
          [⟨[.behind], .lend 1⟩, ⟨[.behind], .copy⟩] := by
  intro h
  have bad := (h.2.2.2.1.2 []).2
  simp [advance] at bad

-- A free field still needs a mutable binding to issue &mut (E0596).
example
    : Admits clean [⟨field 0, .lend 1⟩]
      ∧ ¬ Accepts (fun _ => ⟨True, False⟩) (fun _ => available) [⟨field 0, .lend 1⟩] := by
  constructor
  · apply (trace_equivalence (p := fun _ => ⟨True, True⟩)
      (by simp [Typed, Rust.Borrow.Authorized])).mp
    exact ⟨⟨trivial, by simp⟩, initial_allowed _, trivial⟩
  · exact fun h => h.1.1

-- conditional tests the same boolean twice. A path-sensitive description
-- can end the loan before writing on the true branch. The false branch
-- uses only the borrower. Rustc also considers a path between them (E0506).
def branch (c : Bool) : List Use :=
  if c then
    [⟨[], .share 1⟩, release 1, ⟨[], .write⟩, ⟨[], .copy⟩]
  else
    [⟨[], .share 1⟩, release 1]

example (c : Bool) : Accepts (fun _ => ⟨True, True⟩) (fun _ => available) (branch c) := by
  cases c <;> simp [branch, release, Typed, Rust.Borrow.Authorized, Accepts, Allowed, Accessible,
    advance, available, Rust.Borrow.CanRead, Rust.Borrow.CanWrite]

example
    : ¬ Accepts (fun _ => ⟨True, True⟩) (fun _ => available)
          [⟨[], .share 1⟩, ⟨[], .write⟩, release 1] := by
  intro h
  have bad := (h.2.2.2.1.2 [] (by simp)).2
  simp [advance] at bad

section Reborrows

private def parentLoan : Loan := ⟨0,1,1,second,true⟩
private def middleLoan : Loan := ⟨1,2,2,[.behind],true⟩
private def leafLoan : Loan := ⟨2,3,3,[.behind],false⟩

private def chain (leaf : Loan) :=
  [
    parentLoan.issue,
    parentLoan.bindChild,
    middleLoan.issue,
    middleLoan.bindChild,
    leaf.issue,
    leaf.bindChild
  ]

-- Even with no later use of the intermediate variables, each parent
-- lasts through its child. An unused leaf ends at its own assignment.
example
    : firstBorrow (chain leafLoan)
      = some (chain leafLoan ++ [leafLoan.finish,middleLoan.finish,parentLoan.finish]) :=
  rfl

-- A write through the middle reference keeps it live after the leaf
-- ends. The next write can resume using the outermost owner.
example
    : firstBorrow
        (chain leafLoan
          ++ [(3,⟨[.behind],.copy⟩),(2,⟨[.behind],.write⟩),(0,⟨second,.write⟩)])
      = some
          (chain leafLoan
            ++ [
              (3,⟨[.behind],.copy⟩),
              leafLoan.finish,
              (2,⟨[.behind],.write⟩),
              middleLoan.finish,
              parentLoan.finish,(0,⟨second,.write⟩)
            ]) :=
  rfl

-- The original reference can itself be moved after the loans end.
example
    : firstBorrow (chain leafLoan ++ [(0,⟨[],.move⟩)])
      = some
          (chain leafLoan
            ++ [leafLoan.finish,middleLoan.finish,parentLoan.finish,(0,⟨[],.move⟩)]) :=
  rfl

-- Reject aliases that escape, duplicate loan keys, injected ends,
-- and mutable reborrows through a shared child.
example : firstBorrow (chain leafLoan ++ [(3,⟨[],.copy⟩)]) = none := rfl
example : firstBorrow (chain leafLoan ++ [(1,⟨[],.move⟩)]) = none := rfl
example : firstBorrow (chain {leafLoan with key := 1}) = none := rfl
example : firstBorrow (chain leafLoan ++ [parentLoan.finish]) = none := rfl

example
    : firstBorrow
        [
          {parentLoan with mutable := false}.issue,
          parentLoan.bindChild,
          middleLoan.issue,
          middleLoan.bindChild
        ]
      = none :=
  rfl

end Reborrows

section Product
open Rattle.Language Rust.Transfers

-- Recover both input types from the ordinary tuple layout. The pointer
-- field is moved before the boolean, as in the swap trace above.
private def D : Declarations :=
  ⟨
    x86_64,
    ⟨8⟩,
    fun _ => some (Rust.Translation.tupleDef 2),
    fun _ => none,
    0,
    fun _ => none
  ⟩

private def pair : Concrete := .instance_of 0 (to_args [.scalar .bool, .scalar .non_null])
private def shape := (shape_of D pair).getD (array_shape unit_layout 0)
private def fields := (shape.variants[0]?).getD []

private def frame : Rattle.Sep.Statements.Frame D where
  valid := ⟨⟨3, rfl⟩, ⟨4, rfl⟩, ⟨3, rfl⟩, ⟨12, rfl⟩, by decide, by decide⟩
  known := ⟨D.types, D.impls, fun _ _ => id, fun _ _ => id, 0, Nat.zero_le _⟩
  environment := [some pair]
  locals := [.generic 0, .non_null, .bool]
  result := .scalar .bool

private def takeBoth : Rattle.Language.Body :=
  .assign 1 (.extract (.copy 0) 0 1)
  ⨾ .assign 2 (.extract (.copy 0) 0 0)
  ⨾ .return (.copy 2)
  ⨾ .skip

private def reads : Traces :=
  before (some (0, ⟨field 1, .move⟩))
    (before (some (1, ⟨[], .write⟩))
      (before (some (0, ⟨field 0, .move⟩))
        (before (some (2, ⟨[], .write⟩)) (before (some (2, ⟨[], .move⟩)) (fun _ => [])))))

private theorem typed : TypedTransfers frame takeBoth reads :=
  .assign (c := .scalar .non_null) rfl
    (.field (parent := pair) rfl
      ⟨shape, fields, fields[1]?.getD ⟨0, unit_layout⟩, rfl, rfl, rfl, rfl⟩ (.inr rfl))
    (.assign (c := .scalar .bool) rfl
      (.field (parent := pair) rfl
        ⟨shape, fields, fields[0]?.getD ⟨0, unit_layout⟩, rfl, rfl, rfl, rfl⟩ (.inr rfl))
      (.ret (.read rfl (.inr rfl))))

example : NoReuse [] (reads 0) :=
  ((access_conditions typed 0 (fun _ => ⟨False, False⟩) true).mp swap_ok).2.2

end Product

namespace Ordered
open Rust.Borrow.Flow

-- These tests isolate the cross-local part of the judgment. They do
-- not assume that compiling a flat list establishes its MIR correspondence.
private def fn : Rattle.Language.Function :=
  ⟨⟨0,[]⟩,[.non_null],.unit,[.unit,.non_null,.non_null,.non_null],.skip⟩

private def src : Source where
  accesses _ _ := none
  permissions _ _ := ⟨True,True⟩
  reference
    | 0 | 4 => some true
    | 2 | 3 => some false
    | _ => none
  outlivesResult _ := False

private def child : Loan := ⟨0,2,7,[.behind],false⟩
private def exclusive : Loan := ⟨0,4,8,[.behind],true⟩
private def start := initial src fn
private def shared := update start (.borrow child)
private def copied := update shared (.route (direct 2 3 false))
private def pending := update start (.reserve exclusive)
private def active := update pending (.activate exclusive)

example : Rust.Borrow.Flow.Allowed src fn shared (.route (direct 2 3 false)) := by
  let o : Origin := ⟨some (.input (0,[])),[7],true⟩
  have ready : Ready shared o := by
    refine ⟨rfl,?_⟩
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact ⟨child,rfl⟩
  refine ⟨?_,.inl (by decide),.inl (by decide),?_,?_,by simp [direct]⟩
  · intro op mem
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨trivial,?_⟩
    intro item h
    change item ∈ [((2,[]),false)] at h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨⟨o,false,rfl,ready,rfl,fun h => h⟩,fun _ _ => rfl⟩
  · intro item h
    change item ∈ [((3,[]),false)] at h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨_,.head _⟩
  · intro s dst h
    simp [direct] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨⟨_,.head _,by decide⟩,by decide,o,false,rfl,ready,rfl,rfl,trivial,by simp⟩

example : ¬ Via src (expire copied 7) 3 false :=
  expiry src copied 3 7 ⟨some (.input (0,[])),[7],true⟩ rfl (by simp) false

-- A new iteration can use the same issuance number. The old copy
-- cannot be revived, even though the key is once again present.
example : ¬ Via src (update (expire copied 7) (.borrow child)) 3 false := by
  rintro ⟨o,_,eq,h,_⟩
  change some ⟨some (.input (0,[])),[7],false⟩ = some o at eq
  cases eq
  exact Bool.false_ne_true h.1

example : ¬ Via src pending 4 true := by
  rintro ⟨o,_,eq,h,_⟩
  change some ⟨some (.input (0,[])),[8],true⟩ = some o at eq
  cases eq
  obtain ⟨a,ha⟩ := h.2 8 (.head _)
  exact Bool.false_ne_true (congrArg Active.reserved (Option.some.inj ha).symm)

example : Via src active 4 true := by
  refine ⟨⟨some (.input (0,[])),[8],true⟩,true,rfl,⟨rfl,?_⟩,rfl,fun _ => rfl⟩
  intro k hk
  obtain rfl := List.mem_singleton.mp hk
  exact ⟨exclusive,rfl⟩

example : ¬ Rust.Borrow.Flow.Allowed src fn active (.route (direct 4 0 false)) := by
  intro h
  have op := h.1 _ (.head _)
  have bad := op.2 ((4,[]),true) (.head _)
  exact Bool.false_ne_true (bad.2 rfl (by decide)).symm

example
    : Rust.Borrow.Flow.uses
        [.reserve exclusive,.read 0 [.behind] false,.activate exclusive] 0
      = twoPhase [.behind] 8 [⟨[.behind],.copy⟩] :=
  rfl

example : ¬ Rust.BorrowSafe src fn := by
  rintro ⟨_,⟨⟨_,start,closed⟩,_⟩,_⟩
  obtain ⟨_,_,_,bad,_⟩ := closed 0 start
  contradiction

end Ordered
end Tests.Rust.Places
