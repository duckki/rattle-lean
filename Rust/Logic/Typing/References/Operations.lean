-- Local: Match typed register operations to unannotated source accesses.
module

public import Rust.Logic.Typing.References.Contracts
public import Rust.Logic.Typing.References.Actions

@[expose] public section
namespace Rust.Transfers
open Rattle Rattle.Language

def dispatch (pc : Local) (arms : Arms) : Body :=
  .switch (.copy pc) arms ⨾ .skip

def toBlock (pc : Local) (n : Nat) : Statement :=
  .assign pc (.operand (.constant (.int .u32) n))

/-- Resolve a switch label to its first matching case. -/
def blockAt (bits : Nat) : Arms → Body
  | .arm keys body rest =>
      cond (is_some (Language.find (eqb bits) keys)) body (blockAt bits rest)
  | .otherwise body => body

def callReport (dst tag x : Local) (name : FunctionRef) (args : List Operand)
    (normal unwind : Body)
    : Body :=
  .call dst name args
  ⨾ .assign tag (.variant_of (.copy dst))
  ⨾ dispatch tag
      (.arm [1] (.assign x (.extract (.copy dst) 1 0) ⨾ normal) (.otherwise unwind))

end Rust.Transfers

namespace Rust.References
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.Borrow.Places Rust.Borrow.Flow Rust.Transfers
variable {D : Declarations}

/-- A reference register records its original parameter and byte offset. -/
abbrev Locations := Local → Local × Nat

def initialLocations : Locations := fun i => (i,0)

def focus (starts : Locations) (j : Local) (atField : Local × Nat) : Locations :=
  fun i => if i = j then atField else starts i

/-- A jump carries its actual location map into the target row. The row
    must type-check for every map admitted by its invariant, so a join can
    leave dead temporaries unconstrained without guessing their locations. -/
def edgeTo (src : Source) (count pc : Nat) (offsets : Nat → Locations → Prop)
    (next : List Nat) (starts : Locations) (reg n : Nat) :=
  reg = pc ∧ ∃ j ∈ next, src.arm j = n ∧ src.arm j < count ∧ offsets j starts

/-- Constants contribute no event. A register contributes its original copy or move. -/
inductive TypedOperand (F : Frame D) (f : Language.Function) (c : Concrete)
    : Operand → List Borrow.Places.Event → Prop where
  | constant {ty bits v}
    : scalar_value (context_for F) ty bits = some v → HasType D c v
      → TypedOperand F f c (.constant ty bits) []
  | register {i move}
    : i < (local_types f).length → local_type F i = some c
      → TypedOperand F f c (.copy i) [(i,⟨[],readMode move⟩)]

/-- Operand evaluation follows the order of the source reads. -/
inductive Arguments (F : Frame D) (f : Language.Function)
    : List Concrete → List Operand → List Borrow.Places.Event → Prop where
  | nil : Arguments F f [] [] []
  | cons {c op reads cs ops rest}
    : TypedOperand F f c op reads → Arguments F f cs ops rest
      → Arguments F f (c :: cs) (op :: ops) (reads ++ rest)

/-- A reference result inherits the argument's origin. The contract
    can advance its offset and drop exclusive access. A value result has no reference links. -/
inductive Binding (src : Source) (starts : Locations) (j : Local) (ops : List Operand)
    : List (Borrow.Flow.Slot × Borrow.Flow.Slot) → ResultRule → Locations → Prop where
  | value : src.reference j = none → Binding src starts j ops [] .value starts
  | alias {n i m}
    : ops[n]? = some (.copy i) → src.reference i = some m
      → src.reference j = some m
      → Binding src starts j ops [((i,[]),(j,[]))] (.alias n) (focus starts j (starts i))
  | project {n i a b off}
    : ops[n]? = some (.copy i) → src.reference i = some a → src.reference j = some b
      → (b = true → a = true)
      → Binding src starts j ops [((i,[]),(j,[]))] (.project n off)
          (focus starts j ((starts i).1,(starts i).2 + off))

/-- Operand order for pure computations. The semantic premise below
    additionally requires a defined result on every typed input tuple. -/
def pureOperands : Rvalue → Option (List Operand)
  | .operand x | .address_of (.deref x _) | .unary _ _ x | .cast _ _ x | .truncating_cast _ _ x
  | .rounding_cast _ _ _ x | .saturating_cast _ _ x | .bit_cast _ _ x | .extract x _ _ | .variant_of x => some [x]
  | .binary _ _ x y => some [x,y]
  | .construct _ _ xs | .intrinsic (.repeat _) xs | .intrinsic (.wide ..) xs
  | .intrinsic .addr xs | .intrinsic .offset xs | .intrinsic (.transmute ..) xs => some xs
  | .const_value _ | .size_of _ | .align_of _ => some []
  | _ => none

def TotalExpression (F : Frame D) (rv : Rvalue) (ops : List Operand)
    (params : List Concrete) (c : Concrete) :=
  ∀ l vs, Language.traverse (Denotation.read (context_for F) l) ops = some vs →
    ArgumentTypes D params vs →
    ∃ v, HasType D c v ∧ evaluate (context_for F) l rv = gives v

/-- Consecutive exclusive accesses with one key issue one loan.
    A prefix of such a group cannot be a standalone activation. -/
def separateActivation (k : Rattle.Typing.Key) : List Action → Bool
  | .inl (_,⟨_,.lend j⟩) :: _ => j != k
  | _ => true

/-- Match lowered instructions to the source row. The offset map is threaded
    syntactically. It contains no evidence that a register is live, has a
    particular address or permits a write. Scratch assignments have no event. -/
inductive Operations (F : Frame D) (f : Language.Function) (src : Source)
    (args : RegisterTypes) (edge : Locations → Local → Nat → Prop)
    : Locations → List Action → Body → Prop where
  | borrow {i j k path} {m : Bool} {place c off starts xs tail}
    : Projection F i place (.behind :: path) c off
      → local_type F i = some (.scalar .non_null)
      → ((starts i).2 + off,c) ∈ args.cellsAt (starts i).1 → (src.reference j).isSome
      → local_type F j = some (.scalar .non_null)
      → Operations F f src args edge (focus starts j ((starts i).1,(starts i).2 + off)) xs
          tail
      → Operations F f src args edge starts
          (.inl (i,⟨.behind :: path,if m then .lend k else .share k⟩)
            :: .inl (j,⟨[],.write⟩)
            :: xs)
          (.assign j (.address_of place) ⨾ tail)
  -- Activation is a source access without an extra Rattle instruction.
  -- A lend followed by a reference binding is an address assignment.
  | activate {i path k starts xs tail}
    : separateActivation k xs = true → Operations F f src args edge starts xs tail
      → Operations F f src args edge starts (.inl (i,⟨path,.lend k⟩) :: xs) tail
  | compute {j c rv ops params reads starts xs tail}
    : pureOperands rv = some ops → Arguments F f params ops reads
      → TotalExpression F rv ops params c
      → local_type F j = some c → src.reference j = none
      → Operations F f src args edge starts xs tail
      → Operations F f src args edge starts
          (reads.map Sum.inl ++ .inl (j,⟨[],.write⟩) :: xs)
          (.assign j rv ⨾ tail)
  | call {dst name callee params result operands reads starts xs tail}
    : if_late name = none → (∀ l, callee_too_deep (context_for F) l name = false)
      → (∀ l, read_callee (context_for F) l name = some callee)
      → args.calls callee params result → Arguments F f params operands reads
      → local_type F dst = some result → src.reference dst = none
      → Operations F f src args edge starts xs tail
      → Operations F f src args edge starts
          (reads.map Sum.inl ++ .inl (dst,⟨[],.write⟩) :: xs)
          (.call dst name operands ⨾ tail)
  | forward {i j m move starts xs tail}
    : i < (local_types f).length → local_type F i = some (.scalar .non_null)
      → local_type F j = some (.scalar .non_null) → src.reference i = some m
      → src.reference j = some m
      → Operations F f src args edge (focus starts j (starts i)) xs tail
      → Operations F f src args edge starts (.inr (direct i j move) :: xs)
          (.assign j (.operand (.copy i)) ⨾ tail)
  | routedCall {dst name callee params result operands} {inputs : List Borrow.Flow.Input}
    {links req starts next xs tail}
    : if_late name = none → (∀ l, callee_too_deep (context_for F) l name = false)
      → (∀ l, read_callee (context_for F) l name = some callee)
      → args.calls callee params result
      → Arguments F f params operands (inputs.map Borrow.Flow.Input.event)
      → local_type F dst = some result
      → Binding src starts dst operands links (args.returns callee) next
      → Operations F f src args edge next xs tail
      → Operations F f src args edge starts
          (.inr ⟨inputs,(dst,[]),links,req,[],[],none⟩ :: xs)
          (.call dst name operands ⨾ tail)
  | diverge {dst name callee params result operands starts r tail}
    : if_late name = none → (∀ l, callee_too_deep (context_for F) l name = false)
      → (∀ l, read_callee (context_for F) l name = some callee)
      → args.calls callee params result
      → Arguments F f params operands (r.inputs.map Borrow.Flow.Input.event)
      → local_type F dst = some result → args.returns callee = .never
      → r.writesResult = false
      → Operations F f src args edge starts [.inr r] (.call dst name operands ⨾ tail)
  | branch {arg reads starts xs yes no}
    : TypedOperand F f (.scalar .bool) arg reads
      → Operations F f src args edge starts xs yes
      → Operations F f src args edge starts xs no
      → Operations F f src args edge starts (reads.map Sum.inl ++ xs)
          (.cond arg yes no ⨾ .skip)
  | load {i j t path place c off starts xs tail}
    : Projection F i place (.behind :: path) c off
      → local_type F i = some (.scalar .non_null)
      → ((starts i).2 + off,c) ∈ args.cellsAt (starts i).1 → HasLayout D c
      → local_type F t = some c → local_type F j = some c → src.reference t = none
      → src.reference j = none → Operations F f src args edge starts xs tail
      → Operations F f src args edge starts
          (.inl (i,⟨.behind :: path,.copy⟩) :: .inl (j,⟨[],.write⟩) :: xs)
          (.assign t (.load place) ⨾ .assign j (.operand (.copy t)) ⨾ tail)
  | store {i t path place c off arg reads starts xs tail}
    : Projection F i place (.behind :: path) c off
      → local_type F i = some (.scalar .non_null)
      → ((starts i).2 + off,c) ∈ args.cellsAt (starts i).1 → HasLayout D c → Storable D c
      → TypedOperand F f c arg reads → local_type F t = some c → src.reference t = none
      → Operations F f src args edge starts xs tail
      → Operations F f src args edge starts
          (reads.map Sum.inl ++ .inl (i,⟨.behind :: path,.write⟩) :: xs)
          (.assign t (.operand arg) ⨾ .store place (.copy t) ⨾ tail)
  | returnOperand {arg reads starts}
    : TypedOperand F f F.result arg reads
      → Operations F f src args edge starts (reads.map Sum.inl) (.return arg ⨾ .skip)
  | jump {pc n starts}
    : local_type F pc = some (.scalar (.int .u32)) → src.reference pc = none
      → n < 2 ^ 32 → edge starts pc n
      → Operations F f src args edge starts [] (toBlock pc n ⨾ .skip)

end Rust.References
