-- Local: Evaluate MIR call arguments and select direct, indirect, trait or library calls.
module

public import Rust.Translation.Emit.Assignments
public import Rust.Translation.Emit.Memory
public import Rust.Translation.Emit.Methods

@[expose] public section
namespace Rust.TypedBody.Emit

open Miri.MIR
open Rust.Translation (getAt srcTy placeTy)

-- A failed call has not assigned its destination. Return the temporary
-- so the terminator can inspect the tag before writing the result.
def directCall (p : Place) (id : Nat) (ts : List Nat) (xs : List Rattle.Typed.Operand)
    (recover : Bool)
    : M (Option Nat) := do
  unless recover do
    invoke p id ts xs
    return none
  let some index := (← get).workers.idxOf? id | throw "missing unwind entry"
  let dest ← fresh (← outcomeTy (← ty (← placeTy p)))
  emit
    (.call dest (.function (Translation.workerBase (← read).functions + index) (args ts))
      xs)
  return some dest

-- Resolve the function and evaluate arguments before invoking the callee.
-- This is also the point at which a tail caller may release its storage.
def prepare (p : Place) (fn : Operand) (actual : Array SpannedOperand)
    : M ((Nat ⊕ MIR.Callee) × List Argument) := do
  let target ←
    match fn with
    | .Constant ⟨_,_,.Val .ZeroSized index⟩ => do
        let .fnDef target ← srcTy index | throw "expected a function item"
        pure (Sum.inr target)
    | _ => do
        let (a,t) ← operand fn
        let .fnPtr ps ret ← srcTy t | throw "expected function pointer"
        unless ps.length == actual.size && ret == (← placeTy p) do
          throw "indirect signature mismatch"
        pure (Sum.inl (← assignTemp (← ty t) (.operand a)))
  return (target,← actual.toList.mapM fun a => operand a.operand)

def preparedCall (p : Place) (target : Nat ⊕ MIR.Callee) (operands : List Argument)
    (recover : Bool)
    : M (Option Nat) := do
  let xs := operands.map Prod.fst
  let .inr target := target | do let .inl callee := target | throw
                                                              "expected indirect callee"
                                  let t ← ty (← placeTy p)
                                  let status ← fresh (← outcomeTy t)
                                  emit (.call status (.indirect callee) xs)
                                  if recover then return some status
                                  emit
                                    (.switch (.variable status)
                                      (arms [(1,.skip)] (seq [.abort])))
                                  write p
                                    fun v =>
                                      .assign v
                                        (.take (.payload (.variable status) 1 0 t))
                                  return none
  let fs := (← read).functions
  match target with
  | .direct id ts =>
      if (← get).imports.contains id then
        unless ts.isEmpty do throw "import expects an instantiated signature"
        let params ← operands.mapM fun a => ty a.2
        let destination ← placeTy p
        let result ← ty destination
        let entry ←
          if recover then do
            let some i := (← get).workers.idxOf? id | throw "missing reporting import"
            pure (Translation.workerBase fs + i)
          else pure id
        let output ← if recover then outcomeTy result else pure result
        modify fun s => {s with used :=
          ⟨id,entry,params,output,some destination,
            match p with | ⟨i,#[]⟩ => some i | _ => none⟩ :: s.used}
        return ← directCall p id [] xs recover
      let f ← getAt fs id "functions"
      unless f.parameters == ts.length && f.body.argumentCount == xs.length do
        throw "wrong call arity"
      return ← directCall p id (← substitution id ts) xs recover
  | .intoFuture =>
      let [(a,t)] := operands | throw "into_future arity"
      unless t == (← placeTy p) do
        throw "non-identity IntoFuture"
      write p fun v => .assign v (.operand a)
  | .pinNew =>
      let [(a,t)] := operands | throw "new_unchecked arity"
      let .aggregate (.adt "Pin" [1]) [e] ← srcTy (← placeTy p) | throw "expected Pin"
      unless t == e && ((← srcTy e) matches .ref .Mut _) do
        throw "invalid pin pointer"
      write p fun v => .assign v (.construct 0 [a])
  | .pinGet =>
      let [(a,t)] := operands | throw "get_mut arity"
      let .aggregate (.adt "Pin" [1]) [e] ← srcTy t | throw "expected Pin"
      unless e == (← placeTy p) do
        throw "invalid get_mut"
      let pin ← assignTemp (← ty t) (.operand a)
      let ref ← ty e
      write p fun v => .assign v (.read (.field (.variable pin) 0 ref))
  | .pin | .pinMut =>
      let [(a,t)] := operands | throw "pin arity"
      let .ref .Mut holder ← srcTy t | throw "expected mutable receiver"
      let dest ← placeTy p
      let .aggregate (.adt "Pin" [1]) [r] ← srcTy dest | throw "expected Pin"
      let .ref .Mut frame ← srcTy r | throw "expected mutable pin"
      let .aggregate (.frame ..) _ ← srcTy frame | throw "expected a future"
      let v ← assignTemp (← ty t) (.operand a)
      let slot := Rattle.Typed.Place.deref (.variable v) (← ty holder)
      if target matches .pinMut then
        unless holder == dest do
          throw "inconsistent Pin::as_mut"
        write p fun out => .assign out (.read slot)
      else
        let .aggregate (.adt "PinMacroHelper" [1]) [inner] ← srcTy holder
        | throw "expected pin! storage"
        unless inner == frame do
          throw "inconsistent pin! storage"
        let ptr ← assignTemp (← ty r) (.borrow .unique (.field slot 0 (← ty frame)))
        write p fun out => .assign out (.construct 0 [.move ptr])
  | .boxNew e =>
      let [(a,t)] := operands | throw "Box::new arity"
      unless t == e do
        throw "Box::new argument"
      newBox p e a
  | .strLen | .strBytes | .formatLiteral =>
      let [(a,t)] := operands | throw "expected one string"
      let .ref .Not r ← srcTy t | throw "expected shared reference"
      let .slice e ← srcTy r | throw "expected string slice"
      let .int .u8 ← srcTy e | throw "expected byte data"
      if target matches .formatLiteral then
        let .aggregate (.adt "std::fmt::Arguments" [1]) [field] ← srcTy (← placeTy p)
        | throw "expected literal format arguments"
        unless field == t do
          throw "invalid literal format field"
        write p fun v => .assign v (.construct 0 [a])
      else if target matches .strLen then
        let pair ← assignTemp (← ty t) (.operand a)
        let usize ← term (.scalar .usize)
        write p fun v => .assign v (.read (.field (.variable pair) 1 usize))
      else
        unless (← ty t) == (← ty (← placeTy p)) do
          throw "expected shared byte slice"
        write p fun v => .assign v (.operand a)
  | .tryBranch | .fromResidual =>
      let [a] := operands | throw "expected one Try argument"
      if target matches .tryBranch then tryBranch p a else fromResidual p a
  | .memory op => memory p op operands
  | .storage method e => storageMethod p method e operands
  | .pointerMethod method =>
      if distanceMethod method then return ← pointerDistance p method operands recover
      pointerMethod p method operands
  | .ordCmp t =>
      let [(a,r),(b,s)] := operands | throw "comparison arity"
      let .ref .Not e ← srcTy r | throw "expected comparison references"
      unless r == s && e == t do
        throw "wrong comparison types"
      let load :=
        fun arg => do
          let ptr ← assignTemp (← ty r) (.operand arg)
          assignTemp (← ty t) (.read (.deref (.variable ptr) (← ty t)))
      compareInto p t (.move (← load a)) (.move (← load b))
  | .layoutQuery align value t => layoutQuery p align value t operands
  | .numeric method t =>
      if [
            "from_le_bytes",
            "from_ne_bytes",
            "from_be_bytes",
            "to_le_bytes",
            "to_ne_bytes",
            "to_be_bytes"
          ].contains
          method then
        byteConversion p method t operands
      else
        numeric p method t xs
  | .panic _ | .panicFmt => throw "panic must diverge"
  | .virtual trait slot =>
      let (arg,t) :: rest := operands | throw "missing virtual receiver"
      let (d,boxed) ←
        match ← srcTy t with
        | .ref _ d => pure (d,false)
        | .boxed d => pure (d,true)
        | _ => throw "expected borrowed or boxed virtual receiver"
      let .dynamic key n ← srcTy d | throw "expected a trait object"
      unless key == trait && slot < n do
        throw "invalid virtual method"
      -- A Rust method taking Box<Self> receives the allocation itself.
      -- Its compiled body owns the free, including on panic. Use the
      -- same two-word dispatch representation as the release method.
      let xs ←
        if boxed then do
          let lang := languageItems (← get).first
          let owner ← assignTemp (← ty t) (.operand arg)
          let recv ←
            assignTemp (← objectType lang.mut_dyn trait n) (.reborrow (.variable owner))
          pure (Rattle.Typed.Operand.move recv :: rest.map Prod.fst)
        else
          pure xs
      let method :=
        Rattle.Typed.Callee.dyn_method none trait
          (if recover then n + slot else slot) (args [])
      if recover then
        let dest ← fresh (← outcomeTy (← ty (← placeTy p)))
        emit (.call dest method xs)
        return some dest
      callInto p method xs
  | .method w trait slot own =>
      let ws ← (← methodTypes own).mapM dropWitness
      let actual := args ((← own.mapM ty) ++ ws)
      let receiver ← ty w
      let (key,n) ←
        match ← srcTy w with
        | .bound _ _ key n _ | .projectedBound _ _ key n _ => pure (key,n)
        | _ => throw "missing method witness"
      unless key == trait && (n == 0 || slot < n) do
        throw "invalid method slot"
      if recover then
        -- An external method has no linked unwind entry.
        unless n > 0 do
          throw "method requires an unwind contract"
        let dest ← fresh (← outcomeTy (← ty (← placeTy p)))
        emit (.call dest (.method receiver trait (n + slot) actual) xs)
        return some dest
      callInto p (.method receiver trait slot actual) xs
  | .closure id ts =>
      let f ← getAt fs id "functions"
      let [(receiver,_),(tuple,t)] := operands | throw "closure arguments"
      let fields ←
        match ← srcTy t with
        | .aggregate (.tuple _) fields => pure fields
        | .unit => pure []
        | _ => throw "expected tuple"
      unless f.parameters == ts.length do
        throw "wrong closure substitution"
      let params ← substitution id ts
      -- rust-call splits the last argument at the ABI boundary and
      -- reconstructs it for a spread local. Keep the tuple across the
      -- direct MIR call when both sides already have that representation.
      if let some i := f.body.spreadArgument then
        unless i == 2 do
          throw "expected a receiver and spread tuple"
        let expected ← getAt f.types (← getAt f.body.locals i)
        let arity ←
          match expected with
          | .aggregate (.tuple n) _ => pure n
          | .unit => pure 0
          | _ => throw "expected a tuple argument"
        unless arity == fields.length do
          throw "spread tuple arity"
        return ← directCall p id params xs recover
      unless f.body.argumentCount == fields.length + 1 do
        throw "closure argument count"
      let v ← assignTemp (← ty t) (.operand tuple)
      let unpacked ←
        fields.zipIdx.mapM
          fun (field,i) => do
            let t ← ty field
            let a ← assignTemp t (.take (.field (.variable v) i t))
            pure (Rattle.Typed.Operand.move a)
      return ← directCall p id params (receiver :: unpacked) recover
  | .rangeNext e =>
      let .int _ ← srcTy e | throw "expected integer range"
      let [(_,t)] := operands | throw "expected range receiver"
      let .ref .Mut r ← srcTy t | throw "expected mutable range reference"
      let .aggregate .range [elem] ← srcTy r | throw "expected range"
      let .aggregate .option [o] ← srcTy (← placeTy p) | throw "expected option"
      unless elem == e && e == o do
        throw "inconsistent range"
      invoke p fs.size [← ty e] xs
  | .intoIter =>
      let [arg] := operands | throw "expected one iterable"
      intoIter p arg
  | .arrayNext back =>
      let [arg] := operands | throw "expected one iterator"
      arrayNext p arg back
  | .sliceNext back =>
      let [arg] := operands | throw "expected one iterator"
      sliceNext p arg back
  | .intFrom .. =>
      let [arg] := xs | throw "expected one integer"
      write p fun v => .assign v (.cast arg)
  return none

def call (p : Place) (fn : Operand) (actual : Array SpannedOperand) (recover : Bool)
    : M (Option Nat) := do
  let (target,operands) ← prepare p fn actual
  preparedCall p target operands recover

end Rust.TypedBody.Emit
