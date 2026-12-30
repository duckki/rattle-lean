-- Local: Apply Rattle loan guards to whole locals and projected Rust accesses.
module

public import Rust.Logic.BorrowSafety.Access

@[expose] public section
namespace Rust.Borrow

open Rattle.Typing

/-- Application of the Rattle access judgments to a whole local. Only the
    guards and loan operations are upstream definitions. -/
inductive Admits : Loans → List Access → Prop where
  | done {L} : Admits L []
  | copy {L rest} : IsReadable L → Admits L rest → Admits L (.copy :: rest)
  | inspect {L rest} : IsReadable L → Admits L rest → Admits L (.inspect :: rest)
  | header {L rest} : IsReadable L → Admits L rest → Admits L (.header :: rest)
  | deinit {L rest} : IsWritable L → Admits moved_out rest → Admits L (.deinit :: rest)
  | move {L rest} : IsFree L → Admits moved_out rest → Admits L (.move :: rest)
  | destroy {L rest} : IsFree L → Admits moved_out rest → Admits L (.destroy :: rest)
  | share {L k rest}
    : IsReadable L → Admits (shared_with k L) rest → Admits L (.share k :: rest)
  | lend {L k rest} : IsFree L → Admits (lent_to k) rest → Admits L (.lend k :: rest)
  | retain {L k rest} : IsFree L → Admits (lent_to k) rest → Admits L (.retain k :: rest)
  | write {L rest} : IsWritable L → Admits clean rest → Admits L (.write :: rest)
  | endLoan {L k rest} : Admits (after_end k L) rest → Admits L (.endLoan k :: rest)

/-- Rattle loan conditions for the accesses to one local. This is the
    whole-local fragment of the typing rules. -/
def LoanSafe (describes : Accesses) (body : Rattle.Language.Body)
    (i : Rattle.Language.Local) (L : Loans)
    : Prop :=
  OnLocal describes body i (Admits L)

end Rust.Borrow

namespace Rust.Borrow.Places
open Rattle.Typing

def focus : Path → Loans → Loans
  | [], L => L
  | s :: path, L => focus path (below s L)

def change (f : Loans → Loans) : Path → Loans → Loans
  | [], L => f L
  | s :: path, L => with_below s (change f path (below s L)) L

-- The parent must be accessible, but a sibling's loans need not be free.
-- In particular, passing through &mut requires IsPresent at the reference.
def Reach (L : Loans) (path : Path) : Prop :=
  ∀ pre, pre <+: path → pre ≠ path → IsPresent (focus pre L)

/-- Apply the read exclusions to all inline storage up to the first
    dereference, using the same depth as Rattle's write guard. -/
abbrev HeaderReadable := Without false [.a_writer, .a_move, .a_break]

def Guard (L : Loans) (u : Use) : Prop :=
  match u.action with
  | .endLoan _ => True
  | .header => Reach L u.path ∧ HeaderReadable (focus u.path L)
  | .copy | .inspect | .share _ => Reach L u.path ∧ IsReadable (focus u.path L)
  | .move | .destroy | .lend _ | .retain _ => Reach L u.path ∧ IsFree (focus u.path L)
  | .write | .deinit => Reach L u.path ∧ IsWritable (focus u.path L)

def update (L : Loans) (u : Use) : Loans :=
  match u.action with
  | .endLoan k => after_end k L
  | .copy | .inspect | .header => L
  | .share k => change (shared_with k) u.path L
  | .lend k | .retain k => change (fun _ => lent_to k) u.path L
  | .move | .destroy | .deinit => change (fun _ => moved_out) u.path L
  | .write => change (fun _ => clean) u.path L

def Admits (L : Loans) : List Use → Prop
  | [] => True
  | u :: rest => Guard L u ∧ Admits (update L u) rest

/-- Rattle's loan guards on the described paths for one local. Upstream
    Checker.Safe also requires a typing derivation for the program position. -/
def LoanSafe (describes : Describes Use) (body : Rattle.Language.Body)
    (i : Rattle.Language.Local) (initialized : Bool := true)
    : Prop :=
  OnLocal describes body i (Admits (if initialized then clean else moved_out))

end Rust.Borrow.Places
