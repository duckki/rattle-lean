-- Local: MIR adapters for standard library iterator methods omitted by rustc 1.100.1.
module

public import Rust.Translation.MIR

@[expose] public section
namespace Rust.MIR.Iterators
open Miri.MIR

-- A witness needs a function ID even when the operation is normally
-- lowered at its call site. Reuse that operation in a one-call MIR body.
def adapter (name : String) (parameters : Nat) (types : Array Ty)
    (receiver result : TyId) (method : Callee)
    : Function :=
  let fn := Operand.Constant ⟨⟨0⟩,none,.Val .ZeroSized types.size⟩
  let call :=
    TerminatorKind.Call fn #[⟨⟨0⟩,.Move ⟨1,#[]⟩⟩] ⟨0,#[]⟩ (some 1) .Continue .Normal ⟨0⟩
  ⟨
    name,
    parameters,
    types.push (.fnDef method),
    ⟨
      .Runtime .Optimized,
      1,
      none,
      #[result,receiver],
      #[
        ⟨#[],⟨⟨⟨0⟩,0⟩,call⟩,false⟩,
        ⟨#[],⟨⟨⟨0⟩,0⟩,.Return⟩,false⟩
      ]
    ⟩,
    #[]
  ⟩

def next (name : String) (parameters : Nat) (types : Array Ty)
    (iter item : TyId) (method : Callee)
    : Function :=
  adapter name parameters (types ++ #[.ref .Mut iter,.aggregate .option [item]])
    types.size (types.size + 1) method

-- <T, const N: usize>. Index 3 is [T; N].
def arrayTypes : Array Ty := #[.param 0,.int .usize,.constParam 1 1,.arrayParam 0 2]

def arrayNext : Function :=
  next "array::IntoIter::next" 2 (arrayTypes.push (.aggregate .arrayIter [3])) 4 0
    (.arrayNext false)

def sliceNext (k : Mutability) : Function :=
  next s!"slice::Iter::{reprStr k}::next" 1 #[.param 0,.sliceIter k 0,.ref k 0] 1 2
    (.sliceNext false)

def rangeNext (k : IntegerKind) : Function :=
  next s!"Range::{reprStr k}::next" 0 #[.int k,.aggregate .range [0]] 1 0 (.rangeNext 0)

def fromArray : Function :=
  adapter "array::into_iter" 2 (arrayTypes.push (.aggregate .arrayIter [3])) 3 4 .intoIter

def fromArrayRef (k : Mutability) : Function :=
  adapter s!"array::{reprStr k}::into_iter" 2 (arrayTypes ++ #[.ref k 3,.sliceIter k 0]) 4
    5 .intoIter

def fromSlice (k : Mutability) : Function :=
  adapter s!"slice::{reprStr k}::into_iter" 1 #[.param 0,.slice 0,.ref k 1,.sliceIter k 0]
    2 3 .intoIter

def fromIterator : Function :=
  adapter "Iterator::into_iter" 1 #[.param 0] 0 0 .intoIter

-- MIR for the lazy adapters whose library bodies are absent from --emit=mir.
-- The pair owns its iterator and closure, in destruction order.
namespace Lazy
def slot (i : Nat) : Place := ⟨i,#[]⟩

def setLocal (i : Nat) (value : Rvalue) : Statement :=
  ⟨⟨⟨0⟩,0⟩,.Assign (slot i) value⟩

def block (ss : Array Statement) (last : TerminatorKind) (cleanup := false)
    : BasicBlock :=
  ⟨ss,⟨⟨⟨0⟩,0⟩,last⟩,cleanup⟩

def pair : Function :=
  let value := Rvalue.Aggregate .Tuple #[.Move (slot 1),.Move (slot 2)]
  ⟨
    "Iterator::pair",
    2,
    #[.param 0,.param 1,.aggregate (.tuple 2) [0,1]],
    ⟨.Runtime .Optimized,2,none,#[2,0,1],#[block #[setLocal 0 value] .Return]⟩,
    #[]
  ⟩

inductive Kind where
  | map
  | filter
  | filterMap
deriving BEq, Repr

def call (target : Nat) (actual : List Operand) (dest normal : Nat)
    (unwind : UnwindAction := .Continue)
    : TerminatorKind :=
  let fn := Operand.Constant ⟨⟨0⟩,none,.Val .ZeroSized target⟩
  .Call fn (actual.map fun v => ⟨⟨0⟩,v⟩).toArray (slot dest) (some normal) unwind .Normal
    ⟨0⟩

def branch (i no yes : Nat) : TerminatorKind :=
  .SwitchInt (.Move (slot i)) ⟨#[.Case 0 no],yes⟩

-- Parameters are the iterator I, the closure F, the output item B and
-- the witness for I: Iterator. I::Item comes from that witness. The
-- reader checks the concrete closure body's receiver, argument and result.
def next (kind : Kind) (trait closure : Nat) : Function :=
  let types : Array Ty :=
    #[
      .param 0,
      .param 1,
      .param 2,
      .bound 3 0 trait 1 1,
      .associated 3 0,
      .aggregate (.tuple 2) [0,1],
      .ref .Mut 5,
      .ref .Mut 0,
      .aggregate .option [4],
      .int .isize,
      .ref .Mut 1,
      .ref .Not 4,
      .bool,
      .aggregate .option [2],
      .fnDef (.method 3 trait 0 []),
      .fnDef (.direct closure [])
    ]
  -- Locals 2 and 5 reborrow disjoint fields of the pair. Local 3 owns
  -- the optional input until the item is moved out or dropped.
  let locals := #[13,6,7,8,9,10,11,12,2]
  let borrow := fun i t => Rvalue.Ref .Erased (.Mut .Default) ⟨1,#[.Deref,.Field i t]⟩
  let payload : Place := ⟨3,#[.Downcast none 1,.Field 0 4]⟩
  let someItem := fun item => Rvalue.Aggregate (.Adt 0 1 #[] none none) #[item]
  let start :=
    #[
      block #[setLocal 2 (borrow 0 0)] (call 14 [.Move (slot 2)] 3 1),
      block #[setLocal 4 (.Discriminant (slot 3))] (branch 4 2 3),
      block #[setLocal 0 (.Aggregate (.Adt 0 0 #[] none none) #[])] .Return
    ]
  let callback := setLocal 5 (borrow 1 1)
  let apply := call 15 [.Move (slot 5),.Move payload]
  let rest :=
    match kind with
    | .map =>
        #[
          block #[callback] (apply 8 4),
          block #[setLocal 0 (someItem (.Move (slot 8)))] .Return
        ]
    | .filterMap =>
        #[
          block #[callback] (apply 0 4),
          block #[setLocal 4 (.Discriminant (slot 0))] (branch 4 0 5),
          block #[] .Return
        ]
    | .filter =>
        #[
          -- A predicate borrows its input. On rejection or unwind the
          -- adapter is responsible for dropping that input exactly once.
          block #[callback,setLocal 6 (.Ref .Erased .Shared payload)]
            (call 15 [.Move (slot 5),.Move (slot 6)] 7 4 (.Cleanup 7)),
          block #[] (branch 7 6 5),
          block #[setLocal 0 (someItem (.Move payload))] .Return,
          block #[] (.Drop (slot 3) 0 .Continue false none),
          block #[] (.Drop (slot 3) 8 (.Terminate .InCleanup) false none) true,
          block #[] .UnwindResume true
        ]
  ⟨
    s!"{reprStr kind}::{closure}::next",
    4,
    types,
    ⟨.Runtime .Optimized,1,none,locals,start ++ rest⟩,
    #[]
  ⟩

end Lazy

end Rust.MIR.Iterators
