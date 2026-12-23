-- Local: Interpret register inputs, call arguments, loans and returned reference origins.
module

public import Rust.Typing.References.Types

@[expose] public section
namespace Rust.References

open Rattle Rattle.Language Rattle.Assertions Rattle.Triples.State Rattle.Ownership
open Rattle.Typing Rattle.Checker Rattle.Sep.Statements Rust.Transfers
open Rattle.Denotation (offset_by)

variable {C : Type} {D : Declarations} {S : Setting (space C)}

def outcome (status : Concrete) : Option Value → Value
  | none => .aggregate status 0 (to_values [])
  | some v => .aggregate status 1 (to_values [v])

/-- The extra information in the result contract, beyond its Rattle type. -/
inductive ResultRule where
  | value
  | related (relation : List Value → Value → Prop)
  | alias (index : Nat)
  | component (argument field : Nat)
  | reporting (payload : Concrete) (success : ResultRule)
  | report (payload : Concrete)
  | reportAlias (payload : Concrete) (index : Nat)

def ResultRule.Holds (D : Declarations) (result : Concrete) (vs : List Value) (w : Value)
    : ResultRule → Prop
  | .value => True
  | .related relation => relation vs w
  | .alias n => vs[n]? = some w
  | .component n i =>
      ∃ c fields,
        vs[n]? = some (.aggregate c 0 fields) ∧ (from_values fields)[i]? = some w
  | .reporting payload success =>
      ∃ r,
        w = outcome result r
        ∧ ∀ a, r = some a → HasType D payload a ∧ ResultRule.Holds D payload vs a success
  | .report payload =>
      ∃ r, w = outcome result r ∧ ∀ a, r = some a → HasType D payload a
  | .reportAlias payload n =>
      ∃ r, w = outcome result r ∧ ∀ a, r = some a → HasType D payload a ∧ vs[n]? = some a

/-- The callee has no normal result under this contract. -/
def ResultRule.never : ResultRule := .related fun _ _ => False

/-- Each pair identifies an argument position in the callee and the
    caller parameter whose reference supplies that argument. -/
structure CellCall where
  callee : Callee
  params : List Concrete
  result : Concrete
  loans : List (Nat × Local)

/-- Each root is a distinct parameter. Mutability and fields are indexed
    by the source local so a reborrow can retain its original layout. -/
structure RegisterTypes where
  roots : List Local
  cap : Local → Bool
  fields : Local → List (Nat × Concrete)
  calls : Callee → List Concrete → Concrete → Prop := fun _ _ _ => False
  returns : Callee → ResultRule := fun _ => .value
  cellCalls : List CellCall := []

/-- A plain stack frame has no reference parameters or declared calls. -/
def RegisterTypes.empty : RegisterTypes where
  roots := []
  cap _ := false
  fields _ := []

def RegisterTypes.one (i : Local) (cap : Bool) (fields : List (Nat × Concrete))
    : RegisterTypes :=
  {roots := [i], cap := fun _ => cap, fields := fun _ => fields}

def RegisterTypes.cellsAt (args : RegisterTypes) (i : Local) :=
  if i ∈ args.roots then args.fields i else []

/-- Rejoin one holder per argument, regardless of how many references
    it contains. Values may be ordinary pointers or aggregate parameters. -/
def supplied (Q : Local → Value → Pred C) (values : Local → Value) : List Local → Pred C
  | [] => emp
  | i :: rest => Q i (values i) ∗ supplied Q values rest

/-- The product is indexed by arguments, never by the number of aliases. -/
def bundle (P : Local → Value → Pred C) (base : Local → Pointer) : List Local → Pred C
  | [] => emp
  | i :: rest => P i (.ptr (base i)) ∗ bundle P base rest

open Rattle.Triples

inductive ArgumentTypes (D : Declarations) : List Concrete → List Value → Prop where
  | nil : ArgumentTypes D [] []
  | cons {c v cs vs}
    : HasType D c v → ArgumentTypes D cs vs → ArgumentTypes D (c :: cs) (v :: vs)

/-- The result preserves the argument's provenance and adds a byte offset.
    The caller still needs the selected field's footprint to access it. -/
def ResultRule.project (n off : Nat) : ResultRule :=
  .related fun vs w => ∃ p, vs[n]? = some (.ptr p) ∧ w = .ptr (offset_by p off)

/-- The result contract fixes the variant, arity, type and origin of each component. -/
def ResultRule.variant (D : Declarations) (parent : Concrete) (tag : Nat)
    (fields : List (Concrete × ResultRule))
    : ResultRule :=
  .related
    fun vs w =>
      ∃ ws,
        w = .aggregate parent tag (to_values ws)
        ∧ ArgumentTypes D (fields.map Prod.fst) ws
        ∧ ∀ (i : Nat) (f : Concrete × ResultRule),
            fields[i]? = some f → ∃ v, ws[i]? = some v ∧ f.2.Holds D f.1 vs v

/-- A product uses the sole variant of its aggregate. -/
def ResultRule.product (D : Declarations) (parent : Concrete)
    (fields : List (Concrete × ResultRule))
    : ResultRule :=
  .variant D parent 0 fields

/-- Select one complete outcome, including all fields of a product. -/
def ResultRule.choice (D : Declarations) (result : Concrete) (rules : List ResultRule)
    : ResultRule :=
  .related fun vs w => ∃ rule ∈ rules, rule.Holds D result vs w

/-- The callee supplies ownership indexed by its actual result. The caller
    may receive fresh storage or give up resources consumed by a destructor. -/
def TransferAt (D : Declarations) (L : Logic (space C)) (claim : Claim)
    (rule : ResultRule) (A : Pred C) (callee : Callee) (vs : List Value)
    (result : Concrete) (after : Value → Pred C) :=
  ∃ (z : L.Ghost (.call callee vs result)) (rest : Pred C),
    CanCall claim.fold (L.fold _ z)
    ∧ Entails A (L.pre claim.thread _ z ∗ rest)
    ∧ ((L.fold _ z).measure = none → Entails A (free L claim.thread A))
    ∧ ∀ w,
        Entails (L.post claim.thread _ z w ∗ rest)
          (given (HasType D result w ∧ rule.Holds D result vs w) (after w))

/-- Separate normal ownership of the returned payload from the panic resources.
    The report rule restricts the result to these two encodings. -/
def onReport (success : Value → Pred C) (panic : Pred C) : Value → Pred C
  | .aggregate _ 0 .no_values => panic
  | .aggregate _ 1 (.next_value v .no_values) => success v
  | _ => never

/-- A call whose result restores the input resources. -/
def CallAt (D : Declarations) (L : Logic (space C)) (claim : Claim) (rule : ResultRule)
    (A : Pred C) (callee : Callee) (vs : List Value) (result : Concrete) :=
  TransferAt D L claim rule A callee vs result (fun _ => A)

/-- A declared call has a Rattle contract for every typed argument tuple.
    The call may use the available resources and must restore the caller's
    invariant on return. The caller also respects Rattle's call measure. -/
def CallContracts (D : Declarations) (L : Logic (space C)) (claim : Claim)
    (args : RegisterTypes) (A : Pred C) :=
  ∀ callee params result,
    args.calls callee params result
    → ∀ vs,
        ArgumentTypes D params vs
        → CallAt D L claim (args.returns callee) A callee vs result

/-- The callee receives the declared fields of the selected parameters.
    Private resources of their holders stay with the caller. -/
def lent (C : Type) (D : Declarations) (args : RegisterTypes) (base : Local → Pointer)
    : List Local → Pred C
  | [] => emp
  | i :: rest => cells C D (args.cap i) (base i) (args.fields i) ∗ lent C D args base rest

/-- Either outcome restores the same shares at the same addresses.
    The contents of exclusive cells may change. -/
def CellContracts (D : Declarations) (L : Logic (space C)) (claim : Claim)
    (args : RegisterTypes) (A : Pred C) :=
  ∀ site ∈ args.cellCalls,
    ∀ (base : Local → Pointer) (vs : List Value),
      ArgumentTypes D site.params vs
      → (∀ n i, (n,i) ∈ site.loans → vs[n]? = some (Value.ptr (base i)))
      → CallAt D L claim (args.returns site.callee)
          (lent C D args base (site.loans.map Prod.snd) ∗ A) site.callee vs site.result

structure RegisterOwnership (Z : Scene D S) (s : Checker.State) (around : Around)
    (f : Language.Function) (args : RegisterTypes) (P : Local → Value → Pred C)
    : Prop where
  frame : FrameMatches Z s around f
  holder : ∀ i ∈ args.roots, ReferenceTo Z s i (P i)
  own : ∀ i ∈ args.roots, Footprint D (P i) (args.cap i) (args.fields i)

structure RegisterInput (Z : Scene D S) (s : Checker.State) (around : Around)
    (f : Language.Function) (args : RegisterTypes) (P : Local → Value → Pred C)
    : Prop
    extends RegisterOwnership Z s around f args P where
  result
    : ∀ base w,
        HasType D Z.typing.frame.result w
        → Entails (bundle P base args.roots ∗ Z.typing.carried)
            ((activation S Z.typing).post w)

end Rust.References
