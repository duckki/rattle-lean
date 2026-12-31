-- Local: Interpret Rust function boundaries for partial, single-threaded Rattle safety.
module

public import Rust.Logic.Typing.Function

@[expose] public section
namespace Rust.Boundary
open Rattle Rattle.Language Rattle.Assertions Rattle.Checker Rattle.Triples
open Rattle.Ownership Rattle.Sep.Statements
open Rattle.Triples.State Rust.References Rust.Transfers

variable {C : Type} {D : Declarations} {S : Rattle.Typing.Setting (space C)}

/-- Ask for a typed return and the thread's empty progress ledger. The
    existing checker world, holders and loan facts remain unchanged. -/
def typedReturn (Z : Scene D S) : Scene D S :=
  let ledger := S.logic.obligations Z.typing.thread.id []
  {
    Z with
      typing :=
        {
          Z.typing with
            token := ⟨[],fun _ => entire⟩
            returned := ledger
            post := fun _ => emp
        }
  }

abbrev scene (Z : Scene D S) := partialScene (typedReturn Z)

/-- Interpret the parameter types at entry, independently of any return specification. -/
inductive InputsAt (Z : Scene D S) (s : Checker.State) (around : Around)
    (f : Language.Function)
    : Inputs → Prop where
  | values : FrameMatches Z s around f → InputsAt Z s around f .values
  | registers {args P}
    : RegisterOwnership Z s around f args P → InputsAt Z s around f (.registers args)
  | structured {p : Storage.Parameters} {Q P}
    : Storage.ParameterOwnership Z s around f p.taken (fun _ : Unit => p) Q (fun _ => P)
      → InputsAt Z s around f (.structured p)
  | family {first rest Q P}
    : Storage.ParameterOwnership Z s around f first.taken
        (fun i : InputCase first rest => i.val) Q P
      → InputsAt Z s around f (.family first rest)
  | indirect {i} : IndirectOwnership Z s around f i → InputsAt Z s around f (.indirect i)
  | cell {i off P}
    : CellOwnership Z s around f i off P → InputsAt Z s around f (.cell i off)
  | exchange {effect}
    : ExchangeOwnership Z s around f effect → InputsAt Z s around f (.exchange effect)

/-- A borrowed footprint is indexed by the callee argument, independently of caller locals. -/
structure Loan where
  argument : Nat
  exclusive : Bool
  fields : List (Nat × Concrete)

/-- The optional payload selects the success/unwind encoding. Neither
    encoding promises an identity between the result and an argument. -/
structure Signature where
  params : List Concrete
  result : Concrete
  payload : Option Concrete
  loans : List Loan

def resultRule : Option Concrete → ResultRule
  | none => .value
  | some ty => .report ty

abbrev Interface := Callee → Signature → Prop

def loans (args : RegisterTypes) (site : CellCall) : List Loan :=
  site.loans.map fun (n,i) => ⟨n,args.cap i,args.fields i⟩

/-- Check only declared signatures. A caller relying on an exact returned
    origin needs a stronger contract than this interface provides. -/
def Declared (api : Interface) (args : RegisterTypes) :=
  (∀ callee params result,
    args.calls callee params result
    → ∃ payload,
        api callee ⟨params,result,payload,[]⟩ ∧ args.returns callee = resultRule payload)
  ∧ args.primitives = []
  ∧ ∀ site ∈ args.cellCalls,
      ∃ payload,
        api site.callee ⟨site.params,site.result,payload,loans args site⟩
        ∧ args.returns site.callee = resultRule payload

def Uses (api : Interface) : Inputs → Prop
  | .qualified _ entry => Uses api entry
  | .values | .indirect .. | .cell .. => True
  | .exchange effect => effect.callee = none
  | .family first rest => ∀ p ∈ first :: rest, Declared api p.args
  | inputs => Declared api inputs.args

def borrowed (C : Type) (D : Declarations) (vs : List Value) : List Loan → Pred C
  | [] => emp
  | loan :: rest =>
      match vs[loan.argument]? with
      | some (.ptr p) => cells C D loan.exclusive p loan.fields ∗ borrowed C D vs rest
      | _ => never

/-- Each Rattle row is selected by an actual instantiated signature and typed arguments. -/
structure Row (D : Declarations) (api : Interface) (callee : Callee)
    (vs : List Value) (result : Concrete) where
  params : List Concrete
  payload : Option Concrete
  loans : List Loan
  declared : api callee ⟨params,result,payload,loans⟩
  typed : ArgumentTypes D params vs

/-- Instantiate the modular call rule. Implementations must separately
    establish every row of this table for whole-program safety. -/
def contracts (C : Type) (D : Declarations) (api : Interface) : Contracts C where
  Ghost
    | .call callee vs result => Row D api callee vs result
  fold _ _ := partial_fold
  pre me
    | .call _ vs _, row => borrowed C D vs row.loans ∗ obligations C me []
  post me
    | .call _ vs result, row, w =>
        given (HasType D result w ∧ (resultRule row.payload).Holds D result vs w)
          (borrowed C D vs row.loans ∗ obligations C me [])

/-- A call may change the caller's resources. The same contract instance
    supplies the precondition, result relation and result-indexed postcondition.
    A client can quantify over an old cell value in its choice of instance. -/
structure Effect (C : Type) where
  params : List Concrete
  result : Concrete
  rule : ResultRule
  pre : List Value → Pred C
  post : List Value → Value → Pred C

/-- An effect at exact argument and result values with a resource transition. -/
def Effect.exact (params : List Concrete) (result : Concrete) (args : List Value)
    (value : Value) (before after : Pred C)
    : Effect C where
  params := params
  result := result
  rule := .related (fun _ v => v = value)
  pre vs := given (vs = args) before
  post _ _ := after

/-- Register one exchange at its actual arguments and old cell contents.
    The rest of the caller's ownership is framed around this contract. -/
def exchangeEffect (e : Exchange) (left right old oldRight : Pointer) : Effect C where
  params := [pointerType,pointerType]
  result := e.resultType
  rule := .related fun _ w => w = e.resultValue old
  pre vs :=
    given (vs = [.ptr left,.ptr right]) (e.before (D := D) left right old oldRight)
  post _ _ := e.after (D := D) left right old oldRight

/-- The effectful counterpart of `contracts`. As with a signature row,
    the callee must establish every registered instance at linking time. -/
def effectContracts (D : Declarations) (api : Callee → Effect C → Prop)
    : Contracts C where
  Ghost
    | .call callee vs result =>
        {e : Effect C // api callee e ∧ result = e.result ∧ ArgumentTypes D e.params vs}
  fold _ _ := partial_fold
  pre me
    | .call _ vs _, row => row.val.pre vs ∗ obligations C me []
  post me
    | .call _ vs result, row, w =>
        given (HasType D result w ∧ row.val.rule.Holds D result vs w)
          (row.val.post vs w ∗ obligations C me [])

end Rust.Boundary
