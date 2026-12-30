-- Local: Type computation, control flow and returns within one stack dispatch arm.
module

public import Rust.Logic.Typing.Storage.Arguments

@[expose] public section
namespace Rust.Storage
open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Denotation
open Rust.References Rust.Transfers Rust.Borrow.Places Rust.Borrow.Flow

variable {D : Declarations}

/-- Intrinsics may expand to a retry loop and require separate control rules. -/
def ordinary : Rvalue → Prop
  | .intrinsic .. => False
  | _ => True

/-- The value stored in a destination home may be computed from any
    number of arguments. Pure expressions must be defined and well typed
    at every argument tuple. Reporting calls also have a failure continuation. -/
inductive Compute (F : Frame D) (args : RegisterTypes) (homes : Homes)
    (origins : List Origin) (regs : List Local) (y : Local)
    (params : List Concrete) (output : Concrete)
    : Origin → (Body → Body) → Prop where
  | pure {rv o}
    : ordinary rv → late_method (.assign y rv) = none
      → (∀ l vs base,
          Language.traverse (Denotation.read (context_for F) l) (regs.map Operand.copy)
            = some vs
          → ArgumentTypes D params vs
          → Origins base origins vs
          → ∃ v,
              HasType D output v
              ∧ Origin.Holds base v o
              ∧ evaluate (context_for F) l rv = gives v)
      → Compute F args homes origins regs y params output o
          (fun tail => .assign y rv ⨾ tail)
  | invoke {name callee o}
    : if_late name = none → (∀ l, callee_too_deep (context_for F) l name = false)
      → (∀ l, read_callee (context_for F) l name = some callee)
      → CallSite args origins callee params output
      → Returned origins (args.returns callee) o
      → Compute F args homes origins regs y params output o
          (fun tail => .call y name (regs.map Operand.copy) ⨾ tail)
  | call {name status dst tag tmp result o}
    : ReportCall F args homes origins params output status name dst tag o
      → concrete (context_for F) result = some F.result → local_type F tmp = some F.result
      → (HasType D status (outcome status none)
          → HasType D F.result (outcome F.result none))
      → Compute F args homes origins regs y params output o
          (fun tail =>
            callReport dst tag y name (regs.map Operand.copy) tail (propagate tmp result))

/-- Direct jumps have no intermediate accesses. A call with cleanup selects
    a projected edge row whose accesses occur before the next real arm. -/
def successor (src : Source) (f : Language.Function) (count : Nat) (next : List Nat)
    (via : Option (List Borrow.Places.Event)) (n : Nat) :=
  let direct := fun targets : List Nat => ∃ k ∈ targets, src.arm k = n ∧ src.arm k < count
  match via with
  | none => direct next
  | some events =>
      ∃ k ∈ next,
        count ≤ src.arm k
        ∧ ∃ targets, src.accesses f k = some (events,targets) ∧ direct targets

/-- Rust tests a Boolean directly in an assertion, negates it for a
    false expectation, or casts it to a u32 for a MIR switch. -/
inductive BoolTest (F : Frame D) (homes : Homes) (pc x : Local)
    : Body → (Bool → Body) → Prop where
  | direct {yes no}
    : BoolTest F homes pc x (.cond (.copy x) yes no ⨾ .skip) (fun b => cond b yes no)
  | negated {y yes no}
    : local_type F y = some (.scalar .bool) → Preserves homes y
      → BoolTest F homes pc x
          (.assign y (.unary .not .bool (.copy x)) ⨾ .cond (.copy y) yes no ⨾ .skip)
          (fun b => cond b no yes)
  | switch {cases}
    : BoolTest F homes pc x
        (.assign pc (.cast .bool (.int .u32) (.copy x)) ⨾ dispatch pc cases)
        (fun b => blockAt b.toNat cases)

/-- The straight-line glue of a product can call multiple destructors
    inside a single source drop. Each call uses the same stack home. -/
inductive DropCalls (F : Frame D) (args : RegisterTypes) (homes : Homes)
    (a : Local) (storage : Concrete)
    : (Body → Body) → Prop where
  | done : DropCalls F args homes a storage id
  | call {place path c off ptr dst callee name rest}
    : Projection F a place path c off
      → off + (layout_for D c).size ≤ (layout_for D storage).size
      → local_type F ptr = some (.scalar .non_null) → Preserves homes ptr
      → local_type F dst = some (.scalar .unit) → Preserves homes dst
      → if_late name = none → (∀ l, callee_too_deep (context_for F) l name = false)
      → (∀ l, read_callee (context_for F) l name = some callee)
      → args.calls callee [.scalar .non_null] (.scalar .unit)
      → DropCalls F args homes a storage rest
      → DropCalls F args homes a storage
          (fun tail =>
            .assign ptr (.address_of place) ⨾ .call dst name [.copy ptr] ⨾ rest tail)

/-- Stack operations match visible source events directly. Borrow
    checking accounts for the hidden loan ends and simultaneous routes. -/
inductive StackOps (F : Frame D) (args : RegisterTypes) (homes : Homes) (pc : Local)
    (edge : Option (List Borrow.Places.Event) → Nat → Sources → Prop) (ret : Local)
    : Sources → List Borrow.Places.Event → Body → Prop where
  | assign {sources j xs b y ty tail d op params regs events before origins}
    : Gather F args homes sources [] params regs origins events before
      → (o : Origin)
        → (j,b,d) ∈ homes
          → Preserves homes y
          → concrete (context_for F) ty = some d
          → HasLayout D d
          → Stores D d o
          → local_type F y = some d
          → Compute F args homes origins regs y params d o op
          → StackOps F args homes pc edge ret (replace sources j o) xs tail
          → StackOps F args homes pc edge ret sources (events ++ (j,⟨[],.write⟩) :: xs)
              (before (op (.store (.deref (.copy b) ty) (.copy y) ⨾ tail)))
  | storeThrough
    {sources root i cursor address pre place path d y xs tail op params regs events before
      origins}
    : Gather F args homes sources [] params regs origins events before
      → Through F args homes sources root i cursor address pre place path d
      → args.cap root = true → Preserves homes y → cursor ≠ y → local_type F y = some d
      → Storable D d → Compute F args homes origins regs y params d .value op
      → StackOps F args homes pc edge ret sources xs tail
      → StackOps F args homes pc edge ret sources
          (events ++ (i,⟨pre ++ path,.write⟩) :: xs)
          (before (op (followAt address cursor (.store place (.copy y) ⨾ tail))))
  | storeSlice {sources s root d idx len y xs tail op params regs events before origins}
    : Gather F args homes sources [] params regs origins events before
      → SliceAccess.Typed s F args homes sources root d idx len → args.cap root = true
      → Preserves homes y → y ∉ s.scratch → local_type F y = some d → Storable D d
      → Compute F args homes origins regs y params d .value op
      → StackOps F args homes pc edge ret sources xs tail
      → StackOps F args homes pc edge ret sources
          (events ++ (s.index,⟨[],.copy⟩) :: (s.receiver,⟨[.behind,.left],.write⟩) :: xs)
          (before (op (s.prepare (.store s.place (.copy y) ⨾ tail))))
  | cleanup
    {sources j b y ty d params regs events before name status dst tag good bad origins o}
    : Gather F args homes sources [] params regs origins events before → (j,b,d) ∈ homes
      → Preserves homes y → concrete (context_for F) ty = some d → HasLayout D d
      → Stores D d o → local_type F y = some d
      → ReportCall F args homes origins params d status name dst tag o → good < 2 ^ 32
      → edge (some (events ++ [(j,⟨[],.write⟩)])) good (replace sources j o)
      → bad < 2 ^ 32 → edge (some events) bad sources
      → StackOps F args homes pc edge ret sources []
          (before
            (callReport dst tag y name (regs.map Operand.copy)
              (.store (.deref (.copy b) ty) (.copy y) ⨾ toBlock pc good ⨾ .skip)
              (toBlock pc bad ⨾ .skip)))
  | diverge {sources params regs events before name callee dst result origins tail}
    : Gather F args homes sources [] params regs origins events before
      → if_late name = none → (∀ l, callee_too_deep (context_for F) l name = false)
      → (∀ l, read_callee (context_for F) l name = some callee)
      → CallSite args origins callee params result → args.returns callee = .never
      → local_type F dst = some result
      → StackOps F args homes pc edge ret sources events
          (before (.call dst name (regs.map Operand.copy) ⨾ tail))
  | dropCalls {sources i a c code xs tail}
    : i < F.locals.length → (i,a,c) ∈ homes → DropCalls F args homes a c code
      → StackOps F args homes pc edge ret sources xs tail
      → StackOps F args homes pc edge ret sources ((i,⟨[],.move⟩) :: xs) (code tail)
  | returnValue {sources y params regs events before op origins}
    : Gather F args homes sources [] params regs origins events before
      → local_type F y = some F.result → Preserves homes y
      → Compute F args homes origins regs y params F.result .value op
      → StackOps F args homes pc edge ret sources events
          (before (op (.return (.copy y) ⨾ .skip)))
  | returnUnit {sources}
    : F.result = .scalar .unit
      → StackOps F args homes pc edge ret sources [] (.return (.constant .unit 0) ⨾ .skip)
  | test {sources x events before code arm origins}
    : Gather F args homes sources [] [.scalar .bool] [x] origins events before
      → BoolTest F homes pc x code arm
      → (∀ bit,
          (∃ base, Origins base origins [.bool bit])
          → StackOps F args homes pc edge ret sources [] (arm bit))
      → StackOps F args homes pc edge ret sources events (before code)
  | resume {sources tmp result}
    : concrete (context_for F) result = some F.result → local_type F tmp = some F.result
      → HasType D F.result (outcome F.result none)
      → StackOps F args homes pc edge ret sources [] (propagate tmp result)
  | switchOn {sources x events before kind cases origins}
    : Gather F args homes sources [] [.scalar (.int kind)] [x] origins events before
      → (∀ bits,
          (∃ base v,
            HasType D (.scalar (.int kind)) v
            ∧ Origins base origins [v]
            ∧ as_bits v = some bits)
          → StackOps F args homes pc edge ret sources [] (blockAt bits cases))
      → StackOps F args homes pc edge ret sources events (before (dispatch x cases))
  | jump {sources n}
    : n < 2 ^ 32 → edge none n sources
      → StackOps F args homes pc edge ret sources [] (toBlock pc n ⨾ .skip)
  | finish {sources a x y ty result c}
    : ret < F.locals.length → (ret,a,c) ∈ homes → concrete (context_for F) ty = some c
      → HasLayout D c → local_type F x = some c
      → concrete (context_for F) result = some F.result → local_type F y = some F.result
      → (∀ v, HasType D c v → HasType D F.result (success F.result v))
      → StackOps F args homes pc edge ret sources [(ret,⟨[],.move⟩)]
          (report a x y ty result)

end Rust.Storage
