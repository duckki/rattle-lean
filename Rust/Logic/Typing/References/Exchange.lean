-- Local: Type reference-cell exchanges against explicit changes in ownership.
module

public import Rust.Logic.Typing.References.Nested
public import Rust.Logic.Typing.References.Operations
public import Rust.Logic.Typing.Storage.Slices

@[expose] public section
namespace Rust.References
open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Denotation
open Rattle.Assertions Rattle.Triples.State Rattle.Triples Rattle.Checker Rattle.Typing
open Rattle.Ownership Rust.Borrow.Places Rust.Transfers
open Rust.Borrow.Flow (Route Source)

inductive ExchangeKind where
  | replace
  | swap
deriving DecidableEq

/-- The call takes two pointers. The second is the incoming reference for
    replacement and the address of a second pointer cell for swapping. -/
structure Exchange where
  kind : ExchangeKind
  payload : Concrete
  exclusive : Bool
  callee : Option Callee := none

abbrev pointerType := Concrete.scalar .non_null

def Exchange.resultType (e : Exchange) : Concrete :=
  match e.kind with
  | .replace => pointerType
  | .swap => .scalar .unit

def Exchange.resultValue (e : Exchange) (old : Pointer) : Value :=
  match e.kind with
  | .replace => .ptr old
  | .swap => .unit

/-- The route refers to the values before the operation, even when a
    source cell is overwritten by the same operation. -/
def Exchange.route (e : Exchange) (a b dst : Local) : Route :=
  match e.kind with
  | .replace =>
      ⟨
        [⟨(a,[]),true⟩,⟨(b,[]),true⟩],(dst,[]),
        [((a,[.behind]),(dst,[]))],[((b,[]),.install (a,[.behind]))],[],[],
        none
      ⟩
  | .swap =>
      ⟨
        [⟨(a,[]),true⟩,⟨(b,[]),true⟩],(dst,[]),[],
        [
          ((b,[.behind]),.install (a,[.behind])),((a,[.behind]),.install (b,[.behind]))
        ],[],[],
        none
      ⟩

variable {D : Declarations} {C : Type}

def Exchange.referent (e : Exchange) := Referent C D e.payload e.exclusive

def Exchange.argument (e : Exchange) (i : Local) : Value → Pred C :=
  if i = 0 ∨ e.kind = .swap then
    NestedReference D (e.referent (D := D))
  else
    e.referent (D := D)

def Exchange.rightValue (e : Exchange) (right oldRight : Pointer) :=
  match e.kind with
  | .replace => right
  | .swap => oldRight

def Exchange.before (e : Exchange) (left right old oldRight : Pointer) : Pred C :=
  match e.kind with
  | .replace => ReferenceCell C D left old
  | .swap => ReferenceCell C D left old ∗ ReferenceCell C D right oldRight

def Exchange.after (e : Exchange) (left right old oldRight : Pointer) : Pred C :=
  match e.kind with
  | .replace => ReferenceCell C D left right
  | .swap => ReferenceCell C D left oldRight ∗ ReferenceCell C D right old

def Exchange.frame (e : Exchange) (right old oldRight : Pointer) (carry : Pred C) :=
  e.referent (D := D) (.ptr old)
  ∗ e.referent (D := D) (.ptr (e.rightValue right oldRight))
  ∗ carry

/-- Only the cells are lent to the callee. Both referents stay in the
    caller's frame. The result and the new cells name the actual old pointers. -/
def Exchange.contract (e : Exchange) (L : Logic (space C)) (claim : Claim)
    (carry : Pred C) :=
  ∀ target,
    e.callee = some target
    → ∀ left right old oldRight,
        HasType D pointerType (.ptr left)
        → HasType D pointerType (.ptr right)
        → TransferAt D L claim (.related fun _ w => w = e.resultValue old)
            (e.before (D := D) left right old oldRight ∗ carry)
            target [.ptr left,.ptr right] e.resultType
            (fun _ => e.after (D := D) left right old oldRight ∗ carry)

variable {S : Setting (space C)}

structure ExchangeOwnership (Z : Scene D S) (s : Checker.State) (around : Around)
    (f : Language.Function) (e : Exchange)
    : Prop where
  frame : FrameMatches Z s around f
  holder : ∀ i ∈ ([0,1] : List Local), ReferenceTo Z s i (e.argument (D := D) i)

structure ExchangeInput (Z : Scene D S) (s : Checker.State) (around : Around)
    (f : Language.Function) (e : Exchange)
    : Prop
    extends ExchangeOwnership Z s around f e where
  result
    : ∀ left right old oldRight,
        HasType D e.resultType (e.resultValue old)
        → Entails
            (e.after (D := D) left right old oldRight
              ∗ e.frame (D := D) right old oldRight Z.typing.carried)
            ((activation S Z.typing).post (e.resultValue old))

def cellPlace (i : Local) := Place.deref (.copy i) .non_null

def copyPointer (dst src : Local) := Statement.assign dst (.operand (.copy src))

def exchangeArms (pc : Local) (first : Body → Body) (ret : Operand) :=
  Arms.arm [0] (first (toBlock pc 1 ⨾ .skip))
    (.arm [1] (.return ret ⨾ .skip) (.otherwise (.unreachable ⨾ .skip)))

def exchangeDispatch (pc : Local) (first : Body → Body) (ret : Operand) :=
  toBlock pc 0 ⨾ .loop (dispatch pc (exchangeArms pc first ret)) ⨾ .skip

def Exchange.returnOperand (e : Exchange) (dst : Local) :=
  match e.kind with
  | .replace => Operand.copy dst
  | .swap => .constant .unit 0

def Exchange.returnEvents (e : Exchange) (dst : Local) : List Borrow.Places.Event :=
  match e.kind with
  | .replace => [(dst,⟨[],.move⟩)]
  | .swap => []

def replaceFrom (receiver incoming a b old dst : Local) (tail : Body) : Body :=
  copyPointer a receiver
  ⨾ copyPointer b incoming
  ⨾ .assign old (.load (cellPlace a))
  ⨾ .store (cellPlace a) (.copy b)
  ⨾ copyPointer dst old
  ⨾ tail

abbrev replaceCode := replaceFrom 0 1

/-- The lowered receiver computation for an element of a register slice. -/
structure SliceReceiver where
  header : Local
  index : Local
  count : Local
  data : Local
  address : Local
  receiver : Local

namespace SliceReceiver

def scratch (s : SliceReceiver) := [s.count,s.data,s.address,s.receiver]

def prepare (s : SliceReceiver) (tail : Body) :=
  .assign s.count (.extract (.copy s.header) 0 1)
  ⨾ .assign s.data (.extract (.copy s.header) 0 0)
  ⨾ Storage.checkIndex s.count s.index
      (.assign s.address (.address_of (.further (cellPlace s.data) (.copy s.index)))
        ⨾ .assign s.receiver (.address_of (cellPlace s.address))
        ⨾ tail)

structure Typed (s : SliceReceiver) (F : Frame D) : Prop where
  countType : local_type F s.count = some (Storage.SliceAccess.word D)
  dataType : local_type F s.data = some pointerType
  addressType : local_type F s.address = some pointerType
  receiverType : local_type F s.receiver = some pointerType
  countKeeps : s.count ≠ s.header ∧ s.count ≠ s.index
  dataKeeps : s.data ≠ s.count ∧ s.data ≠ s.index

end SliceReceiver

def swapCode (a b x y dst : Local) (tail : Body) : Body :=
  copyPointer a 0
  ⨾ copyPointer b 1
  ⨾ .assign x (.load (cellPlace a))
  ⨾ .assign y (.load (cellPlace b))
  ⨾ .store (cellPlace a) (.copy y)
  ⨾ .store (cellPlace b) (.copy x)
  ⨾ .assign dst (.operand (.constant .unit 0))
  ⨾ tail

def Exchange.source (e : Exchange) (src : Source) (f : Language.Function)
    (a b dst : Local) (prior : List Borrow.Places.Event) :=
  let route := e.route a b dst
  src.routes 0 = some [(prior.length,route)]
  ∧ src.accesses f 0 = some (prior ++ route.events,[1])
  ∧ src.accesses f 1 = some (e.returnEvents dst,[])
  ∧ src.kind (0,[]) = some true
  ∧ src.kind (0,[.behind]) = some e.exclusive
  ∧ src.kind (1,[]) = some (if e.kind = .replace then e.exclusive else true)
  ∧ src.kind (if e.kind = .replace then (dst,[]) else (1,[.behind])) = some e.exclusive

/-- Check the actual call or the loads and stores emitted for an intrinsic.
    Source routes and machine instructions share the same exchange specification. -/
inductive ExchangeBody (F : Frame D) (src : Source) (f : Language.Function) (e : Exchange)
    : Prop where
  | call {name target dst pc}
    : e.callee = some target → if_late name = none
      → (∀ l, callee_too_deep (context_for F) l name = false)
      → (∀ l, read_callee (context_for F) l name = some target)
      → local_type F dst = some e.resultType → pc ≠ 0 → pc ≠ 1 → pc ≠ dst
      → local_type F pc = some (.scalar (.int .u32)) → e.source src f 0 1 dst []
      → f.body
        = exchangeDispatch pc (fun tail => .call dst name [.copy 0,.copy 1] ⨾ tail)
            (e.returnOperand dst)
      → ExchangeBody F src f e
  | replace {a b old dst pc}
    : e.kind = .replace → e.callee = none
      → a ≠ 1 → [a,b,old].Nodup → pc ≠ 0 → pc ≠ 1 → pc ≠ dst
      → local_type F pc = some (.scalar (.int .u32))
      → (∀ i ∈ [a,b,old,dst], local_type F i = some pointerType)
      → e.source src f 0 1 dst []
      → f.body = exchangeDispatch pc (replaceCode a b old dst) (.copy dst)
      → ExchangeBody F src f e
  | swap {a b x y dst pc k j}
    : e.kind = .swap → e.callee = none → a ≠ 1 → [a,b,x,y].Nodup → pc ≠ 0 → pc ≠ 1
      → local_type F pc = some (.scalar (.int .u32))
      → (∀ i ∈ [a,b,x,y], local_type F i = some pointerType)
      → local_type F dst = some (.scalar .unit)
      → e.source src f a b dst
          [
            (0,⟨[.behind],.lend k⟩),(a,⟨[],.write⟩),(1,⟨[.behind],.lend j⟩),(
              b,
              ⟨[],.write⟩
            )
          ]
      → f.body = exchangeDispatch pc (swapCode a b x y dst) (.constant .unit 0)
      → ExchangeBody F src f e

end Rust.References
