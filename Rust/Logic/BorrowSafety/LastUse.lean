-- Local: Rust borrow safety specification over Rattle MIR.
module

public import Rust.Logic.BorrowSafety.Places

@[expose] public section
namespace Rust.Borrow.Places

open Rattle.Language (Local)
open Rattle.Typing (Key)

/-- Preserve evaluation order across locals until the loan ends are known. -/
abbrev Event := Local × Use

def onLocal (i : Local) (xs : List Event) : List Use :=
  (xs.filter (fun e => e.1 == i)).map Prod.snd

structure Loan where
  owner : Local
  child : Local
  key : Key
  path : Path
  mutable : Bool

def Loan.issue (a : Loan) : Event :=
  (a.owner,⟨a.path,if a.mutable then .lend a.key else .share a.key⟩)

def Loan.bindChild (a : Loan) : Event := (a.child,⟨[],.write⟩)
def Loan.finish (a : Loan) : Event := (a.owner,release a.key)

/-- A direct, nonescaping borrow. A copy of the pointer itself or a
    reborrow from it may keep the loan alive through another local.
    Such a child needs separate evidence. -/
def directUse (a : Loan) (e : Event) : Bool :=
  match e.2.action with
  | .endLoan _ | .retain _ => false
  | .share k | .lend k => k != a.key && e.1 != a.child
  | .copy => e.1 != a.child || e.2.path.head? == some .behind
  | .write => e.1 != a.child || (a.mutable && e.2.path.head? == some .behind)
  | .deinit | .inspect | .header | .move | .destroy => e.1 != a.child

def endAfterLast (a : Loan) : List Event → List Event
  | [] => [a.finish]
  | e :: es =>
      if (e :: es).any (fun x => x.1 == a.child) then
        e :: endAfterLast a es
      else
        a.finish :: e :: es

/-- Insert the end only after the final use of the destination. Inputs
    start with the source borrow and assignment to a fresh child. -/
def loanTrace (a : Loan) (tail : List Event) : Option (List Event) :=
  if a.child != a.owner && tail.all (directUse a) then
    some (a.issue :: a.bindChild :: endAfterLast a tail)
  else
    none

def readLoan : Event → Event → Option Loan
  | (owner,⟨path,.share k⟩), (child,⟨[],.write⟩) => some ⟨owner,child,k,path,false⟩
  | (owner,⟨path,.lend k⟩), (child,⟨[],.write⟩) => some ⟨owner,child,k,path,true⟩
  | _, _ => none

/-- A nested loan goes through the reference just bound. The remaining
    events must not copy that reference out, reuse its key or rebind it. -/
def follows (outer inner : Loan) (rest : List Event) : Bool :=
  outer.child != outer.owner
  && inner.owner == outer.child
  && inner.path.head? == some .behind
  && inner.key != outer.key
  && (!inner.mutable || outer.mutable)
  && (inner.bindChild :: rest).all
      (fun e =>
        directUse outer e
        && !(e.1 == outer.owner && e.2.path.isEmpty && (e.2.action matches .write)))

/-- Infer consecutive reborrows inside out. The inner loan end is an
    event on the outer child, so the outer loan lasts at least that long. -/
def chainTrace (a : Loan) : List Event → Option (List Event)
  | x :: y :: rest =>
      match readLoan x y with
      | some b =>
          if follows a b rest then
            (chainTrace b rest).map fun es => a.issue :: a.bindChild :: endAfterLast a es
          else
            loanTrace a (x :: y :: rest)
      | none => loanTrace a (x :: y :: rest)
  | tail => loanTrace a tail

def firstBorrow : List Event → Option (List Event)
  | x :: y :: tail => (readLoan x y).bind fun a => chainTrace a tail
  | _ => none

/-- Keep the paths distinct until every child's last use is known. -/
def branchLoans (paths : List (List Event)) := paths.mapM firstBorrow

/-- A reference returned through a chain of reborrows keeps all the
    underlying loans live. Intermediates must be fresh temporaries. -/
def returnedChain (result : Local) (a : Loan) : List Event → Option (List Loan)
  | [(i,⟨[],.move⟩)] =>
      if i == result && a.child == result && a.owner != result then some [a] else none
  | x :: y :: rest => do
      let b ← readLoan x y
      if result < a.child
          && follows a b rest
          && (x :: y :: rest).all (fun e => e.1 != a.owner) then
        (returnedChain result b rest).map (a :: ·)
      else
        none
  | _ => none

/-- The root must come through a reference parameter of the appropriate
    mutability. The result slot immediately follows the parameters. -/
def returnedLoans (result : Local) (input : Local → Bool → Bool)
    : List Event → Option (List Loan)
  | x :: y :: rest => do
      let a ← readLoan x y
      if a.owner < result && input a.owner a.mutable && a.path.head? == some .behind then
        returnedChain result a rest
      else
        none
  | _ => none

/-- The inserted end follows the last use, or the assignment for an
    unused child. Erasing that one event recovers the original order. -/
def DirectEnd (a : Loan) (tail annotated : List Event) :=
  a.owner ≠ a.child
  ∧ (∀ e ∈ tail, directUse a e = true)
  ∧ ∃ live rest,
      tail = live ++ rest
      ∧ annotated = a.issue :: a.bindChild :: (live ++ a.finish :: rest)
      ∧ (live = [] ∨ ∃ pre e, live = pre ++ [e] ∧ e.1 = a.child)
      ∧ ∀ e ∈ rest, e.1 ≠ a.child

/-- Each parent ends after its last direct use or the end of a
    reborrow, whichever comes later. -/
inductive NestedEnds : Loan → List Event → List Event → Prop where
  | direct {a tail out} : DirectEnd a tail out → NestedEnds a tail out
  | nested {a b rest inner live later}
    : follows a b rest = true → NestedEnds b rest inner → inner = live ++ later
      → b.finish ∈ live → (∃ pre e, live = pre ++ [e] ∧ e.1 = a.child)
      → (∀ e ∈ later, e.1 ≠ a.child)
      → NestedEnds a (b.issue :: b.bindChild :: rest)
          (a.issue :: a.bindChild :: (live ++ a.finish :: later))

def original (e : Event) : Bool :=
  match e.2.action with
  | .endLoan _ | .retain _ => false
  | _ => true

end Rust.Borrow.Places
