-- Local: Rust borrow safety specification over Rattle MIR.
module

public import Rust.Logic.BorrowSafety.Access

@[expose] public section
namespace Rust.Borrow

open Rattle.Typing

/-- Changing a binding permits an exclusive loan. A source can also
    authorize a particular exclusive loan without permitting writes to
    that binding. Both kinds of loan require the usual conflict checks. -/
structure Mutation where
  reassign : Prop
  lend : Key → Prop
  of_reassign : ∀ k, reassign → lend k
  /-- The holder allows this field to be left empty on return. This
      permission is independent of permission to replace its value. -/
  take : Bool := false

-- Ordinary mutable and immutable places use the same fact for both.
instance : Coe Prop Mutation where
  coe p := ⟨p, fun _ => p, fun _ h => h,false⟩

structure Permissions where
  copyable : Prop
  mutation : Mutation

@[simp] abbrev Permissions.mutable (p : Permissions) := p.mutation.reassign

def Authorized (p : Permissions) : Access → Prop
  | .copy => p.copyable
  | .destroy | .write => p.mutable
  | .lend k | .retain k => p.mutation.lend k
  | _ => True

-- A flat Rust description of one local at a point. Each active loan is
-- identified by its issuance key. A write can initialize a moved-out local.
structure Facts where
  initialized : Bool
  exclusive : List Key
  shared : List Key

def available : Facts := ⟨true, [], []⟩

def CanRead (s : Facts) : Prop := s.initialized = true ∧ s.exclusive = []
def CanWrite (s : Facts) : Prop := s.exclusive = [] ∧ s.shared = []

/-- Initialization, mutability, Copy and active-loan conflicts for the
    supplied sequence. Loan liveness is supplied, not inferred. -/
def Accepts (p : Permissions) (s : Facts) : List Access → Prop
  | [] => True
  | .copy :: rest => p.copyable ∧ CanRead s ∧ Accepts p s rest
  | .inspect :: rest | .header :: rest => CanRead s ∧ Accepts p s rest
  | .deinit :: rest => CanWrite s ∧ Accepts p ⟨false,[],[]⟩ rest
  | .move :: rest =>
      s.initialized = true ∧ CanWrite s ∧ Accepts p ⟨false, [], []⟩ rest
  | .destroy :: rest =>
      p.mutable ∧ s.initialized = true ∧ CanWrite s ∧ Accepts p ⟨false, [], []⟩ rest
  | .share k :: rest =>
      CanRead s ∧ Accepts p {s with shared := k :: s.shared} rest
  | .lend k :: rest | .retain k :: rest =>
      p.mutation.lend k ∧ s.initialized = true ∧ CanWrite s ∧ Accepts p ⟨true, [k], []⟩ rest
  | .write :: rest => p.mutable ∧ CanWrite s ∧ Accepts p available rest
  | .endLoan k :: rest =>
      Accepts p
        {
          s with
            exclusive := s.exclusive.filter (· != k), shared := s.shared.filter (· != k)
        }
        rest

def facts (L : Loans) : Facts :=
  let m := marks L
  ⟨!(has .a_move m), m.writers, m.readers⟩

-- Interval formulation. Until a loan ends the owner cannot move or overwrite
-- the local or lend it exclusively. A live exclusive loan also rules out reads.
def Compatible (exclusive : Bool) : Access → Prop
  | .endLoan _ => True
  | .copy | .inspect | .header | .share _ => exclusive = false
  | .deinit | .destroy | .move | .lend _ | .retain _ | .write => False

def Live (s : Facts) (exclusive : Bool) (k : Key) : Prop :=
  k ∈ if exclusive then s.exclusive else s.shared

/-- Rust-style owner permissions for one local in an ordinary Rattle body.
    The caller supplies source access information and initial loan facts. -/
def BorrowSafe (describes : Accesses) (body : Rattle.Language.Body)
    (i : Rattle.Language.Local) (p : Permissions) (s : Facts)
    : Prop :=
  OnLocal describes body i (Accepts p s)

end Rust.Borrow
