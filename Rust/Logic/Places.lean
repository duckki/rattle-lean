-- Local: Rust specification over Rattle MIR.
module

public import Rust.Logic.Access

@[expose] public section
namespace Rust.Borrow.Places

open Rattle.Typing

-- Rattle's in_variant k descends right k times and then left. A product
-- has variant zero. Each dereference enters the referent of a reference.
abbrev Path := List Side

def field (i : Nat) : Path := .left :: (List.replicate i .right ++ [.left])

structure Use where
  path : Path
  action : Access
deriving DecidableEq

def release (k : Key) : Use := ⟨[], .endLoan k⟩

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

def Guard (L : Loans) (u : Use) : Prop :=
  match u.action with
  | .endLoan _ => True
  | .copy | .share _ => Reach L u.path ∧ IsReadable (focus u.path L)
  | .move | .destroy | .lend _ => Reach L u.path ∧ IsFree (focus u.path L)
  | .write => Reach L u.path ∧ IsWritable (focus u.path L)

def update (L : Loans) (u : Use) : Loans :=
  match u.action with
  | .endLoan k => after_end k L
  | .copy => L
  | .share k => change (shared_with k) u.path L
  | .lend k => change (fun _ => lent_to k) u.path L
  | .move | .destroy => change (fun _ => moved_out) u.path L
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
