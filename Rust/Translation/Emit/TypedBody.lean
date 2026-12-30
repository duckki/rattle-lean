-- Local: Assemble Rust function bodies, generated helpers and the crate for Rattle lowering.
module

public import Rust.Translation.Emit.Blocks
public import Rattle.Compiler.Body.Lowering

@[expose] public section
/-! Build Rattle typed bodies. Lowering and the optional AnTT comparison
    both consume these same functions. -/

namespace Rust.TypedBody
namespace Emit

open Miri.MIR
open Rust.Translation (getAt slotTy srcTy reg placeTy)

-- MIR already has explicit drop sites. A direct drop of a type parameter
-- requires a separate glue witness, even in a function with no Rust bounds.
def binders (f : MIR.Function) (needed : List Nat) : M Unit := do
  let order := parameterOrder f needed
  unless order.length == f.parameters + needed.length
          && order.eraseDups == order
          && f.methodParams.all (· < f.parameters) do
    throw "invalid method parameter positions"
  modify fun s => {s with order}
  let mut params :=
    Array.ofFn
      fun i : Fin f.parameters =>
        Rattle.Typed.Parameter.type_parameter s!"T{order.idxOf i.val}"
  -- A forwarding function can require a trait without calling a method.
  for t in f.types do
    if let .constParam i _ := t then
      let .type_parameter _ ← getAt params i | throw "duplicate const binder"
      params := params.set! i (.const_parameter s!"N{order.idxOf i}")
    if let .bound w i trait .. := t then
      unless i < w && w < f.parameters do
        throw "invalid trait bound"
      let .type_parameter _ ← getAt params w | throw "duplicate witness"
      params := params.set! w (witness trait (← parameter i))
  for b in f.body.basicBlocks do
    if let .Call (.Constant ⟨_,_,.Val .ZeroSized id⟩) actual .. := b.terminator.kind then
      if let .fnDef (.method w trait _ _) ← srcTy id then
        let some recv := actual[0]? | throw "missing method receiver"
        let self ←
          match recv.operand with
          | .Copy p | .Move p => placeTy p
          | _ => throw "unsupported method receiver"
        let base ←
          match ← srcTy self with
          | .ref _ inner | .boxed inner => pure inner
          | _ => pure self
        match ← srcTy w with
        | .bound _ i key .. =>
            let .param j ← srcTy base | throw "expected a type parameter as receiver"
            unless i == j && key == trait do
              throw "inconsistent method witness"
        | .projectedBound t _ key .. =>
            unless t == base && key == trait do
              throw "inconsistent projected witness"
        | _ => throw "invalid method witness"
  for i in needed do
    let .type_parameter _ ← getAt params i | throw "drop requires a type parameter"
    let index ← parameter params.size
    modify fun s => {s with drops := (i,index) :: s.drops}
    params := params.push (witness (languageItems (← get).first).drop (← parameter i))
  let reordered ← order.mapM (getAt params)
  modify fun s => {s with params := reordered.toArray}

/-- By-value dependencies of an open type. Thin pointers can be patched
    later. Wide pointers need their element representation immediately. -/
def layoutDependencies (f : MIR.Function) : MIR.Ty → List Nat
  | t@(.aggregate _ ts) => if (unsizedTail f f.types.size t).isSome then [] else ts
  | .array e _ | .maybeUninit e | .manuallyDrop e | .sliceIter _ e => [e]
  | .arrayParam e n => [e,n]
  | .fnPtr ps r => r :: ps
  | .boxed t | .raw _ t | .nonNullRaw _ t | .ref _ t =>
      match f.types[metadataTarget f t]? with
      | some (.slice e) => [e]
      | _ => []
  | _ => []

/-- Keep the original slot numbers even when a capture lists a composite
    before its fields. Reject unresolved by-value cycles. -/
def unorderedTypes (f : MIR.Function) : M Unit := do
  modify fun s => {s with types := Array.replicate f.types.size none}
  let mut pending := List.range f.types.size
  for _ in [:f.types.size] do
    let mut later := []
    for i in pending do
      let t ← getAt f.types i "source types"
      let done := (← get).types
      -- A direct function item is a singleton in value position. The
      -- declaration stays in the type table to resolve calls by identity.
      if (layoutDependencies f t).all (fun j =>
          (done[j]?.join).isSome || f.types[j]? matches some (.fnDef (.direct ..))) then
        let index ← typeEntry t true
        modify fun s => {s with types := s.types.set! i index}
      else
        later := i :: later
    if later.isEmpty then return
    if later.length == pending.length then
      throw s!"unresolved by-value type dependencies at slots {later}"
    pending := later.reverse
  unless pending.isEmpty do
    throw "unresolved type dependencies"

def initTypes (f : MIR.Function) (needed : List Nat) : M Unit := do
  binders f needed
  let deferred :=
    f.types.toList.zipIdx.any
      fun (t,i) =>
        (layoutDependencies f t).any (· ≥ i)
  if deferred then
    unorderedTypes f
  else
    for t in f.types do
      let index ← typeEntry t
      modify fun s => {s with types := s.types.push index}
  for t in f.types, i in [:f.types.size] do
    let e ←
      match t with
      | .boxed e => pure (metadataTarget f e)
      | .ref _ e | .raw _ e =>
          if !deferred && e < i then continue else pure (metadataTarget f e)
      | _ => continue
    if (← srcTy e) matches .slice _ | .dynamic .. then continue
    let ptr ← ty i
    let target ← ty e
    let term :=
      match t with
      | .ref kind _ =>
          .reference .inferred (if kind matches .Mut then .unique else .shared) target
      | .raw kind _ => .pointer (kind matches .Mut) target
      | _ => Rattle.Typed.Term.reference .inferred .unique target
    modify fun s => {s with terms := s.terms.set! (ptr - s.params.size) term}

def glueFunction (needed : List Nat) (t : TyId) (report : Bool)
    : M Rattle.Typed.Function := do
  let f := (← read).source
  initTypes f needed
  let value ← ty t
  let ptr ← fresh (← term (.reference .inferred .unique value))
  let bit ← term (.scalar .bool)
  let flag ← assignTemp bit (.operand (.constant bit 0))
  for st in ← dropCode (some flag) f.types.size t (.deref (.variable ptr) value) do
    emit st
  let result ← if report then pure bit else term (.scalar .unit)
  if report then
    emit (.return (.move flag))
  else
    emit (.branch (.move flag) (seq [.abort]) (seq [.return (.constant result 0)]))
  let s ← get
  return {
    table := ⟨[],s.params.toList,[],s.terms.toList,s.terms.size⟩
    parameter_count := 1
    result
    variables := s.vars.toList.map fun t => ⟨site,t,true,false,.in_local⟩
    flagged := []
    must_move := []
    body := seq [.scope ((List.range s.vars.size).drop 1) (seq s.code.toList)]
  }

-- One generic method shared by all owned trait tables. The dictionary
-- supplies Self and its drop witness. Drop reports a panic as a bit so the
-- mapping can be released before the caller takes the unwind edge.
def objectDrop (first : Nat) : Rattle.Typed.Function :=
  let lang := languageItems first
  let params := [Rattle.Typed.Parameter.type_parameter "T0",witness lang.drop 0]
  let types : List Rattle.Typed.Term :=
    [.reference .inferred .unique 0,.scalar .bool,.scalar .usize,.scalar .unit]
  let ptr := 0
  let raised := 1
  let size := 2
  let empty := 3
  let unit := 4
  let code : List Rattle.Typed.Statement :=
    [
      .call raised (.method 1 lang.drop 1 (args [])) [.copy ptr],
      .call size (.function (first + 15) (args [0])) []
    ]
    ++ nonemptyMapping size empty 4
    ++ [
      .call unit (.function (first + 14) (args [])) [.move ptr,.move size],
      .return (.move raised)
    ]
  {
    table := ⟨[],params,[],types,types.length⟩
    parameter_count := 1
    result := 3
    variables := [2,3,4,3,5].map fun t => ⟨site,t,true,false,.in_local⟩
    flagged := []
    must_move := []
    body := seq [.scope [raised,size,empty,unit] (seq code)]
  }

-- Rust's closure body receives an extra &Self. Materialize the
-- zero-sized environment for exactly the duration of the indirect call.
def closureAdapter (needed : List Nat) : M Rattle.Typed.Function := do
  let ctx ← read
  let f := ctx.source
  initTypes f needed
  let .ref .Not env ← srcTy (← slotTy 1) | throw "expected shared closure receiver"
  let .aggregate (.closure id 0 _) [] ← srcTy env | throw "closure captures values"
  unless id == (← get).caller do
    throw "wrong closure receiver"
  let some k := (← get).workers.idxOf? id | throw "missing closure entry"
  let count := f.body.argumentCount - 1
  for i in [:count] do
    let _ ← fresh (← ty (← slotTy (i + 2)))
  let storage ← fresh (← ty env)
  let empty ← assignTemp (← ty env) (.construct 0 [])
  emit (.write (.variable storage) (.move empty))
  let recv ← assignTemp (← ty (← slotTy 1)) (.borrow .shared (.variable storage))
  let result ← outcomeTy (← ty (← slotTy 0))
  let status ← fresh result
  let target := Translation.workerBase ctx.functions + k
  emit
    (.call status (.function target (args (List.range (← get).params.size)))
      (.move recv :: (List.range count).map .move))
  emit (.return (.move status))
  let s ← get
  return {
    table := ⟨[],s.params.toList,[],s.terms.toList,s.terms.size⟩
    parameter_count := count
    result
    variables :=
      s.vars.toList.zipIdx.map
        fun (t,i) =>
          ⟨site,t,true,false,if i == storage then .on_stack else .in_local⟩
    flagged := []
    must_move := []
    body := seq [.scope ((List.range s.vars.size).drop count) (seq s.code.toList)]
  }

def function (needed : List Nat) (worker : Bool) : M Rattle.Typed.Function := do
  let f := (← read).source
  let b := f.body
  let .Runtime _ := b.phase | throw "expected runtime MIR"
  -- The wire carries MIR locals, before LLVM argument flattening.
  -- A generic rust-call body may receive an Args: Tuple parameter.
  if let some i := b.spreadArgument then
    unless i != 0 && i == b.argumentCount do
      throw "spread local must be the final argument"
    unless (← srcTy (← slotTy i)) matches .unit | .aggregate (.tuple _) _ | .param _ do
      throw "spread argument must be a tuple"
  unless b.argumentCount < b.locals.size do
    throw "missing argument or return slot"
  if b.basicBlocks[0]?.any (·.cleanup) then throw "entry is a cleanup block"
  initTypes f needed
  let result :: locals ← b.locals.toList.mapM ty | throw "missing return slot"
  let n := b.argumentCount
  let slots := locals.take n ++ result :: locals.drop n
  modify fun s => {s with vars := slots.toArray}
  if worker then
    let outcome ← outcomeTy result
    modify fun s => {s with outcome := some outcome}
  Translation.planStorage b address (← get).constantBase.isSome
  planNested b
  let original ← getAt (← read).functions (← get).caller
  let slots := (Translation.Storage.managed b).eraseDups
  let plan : Translation.Storage.Plan ←
    if slots.isEmpty then
      pure {}
    else
      match Translation.Storage.execution original.body b.basicBlocks.size with
      | .ok result => pure result
      | .error msg => throw msg
  for i in plan.mapped do
    let v ← reg i
    let ptr ← term (.pointer true (← ty (← slotTy i)))
    modify fun s => {s with vars := s.vars.set! v ptr}
  modify fun s => {s with mapped := plan.mapped}
  let managed := slots.filter fun i => !plan.hidden.contains i && !plan.mapped.contains i
  let mut code ← compileBlocks b managed plan.hidden plan.entries
  let s ← get
  for (i,home) in s.stack do
    let v ← reg i
    if v < n then
      code := .seq site (.write (.variable home) (.move v)) code
  let onStack := fun i => !s.mapped.contains i && s.stack.any (·.2 == i)
  let vars : List Rattle.Typed.Declaration :=
    s.vars.toList.zipIdx.map
      fun (t,i) =>
        let home : Rattle.Typed.Home := if onStack i then .on_stack else .in_local
        ⟨site,t,true,false,home⟩
  let temporaries := ((List.range s.vars.size).drop n).filter (!managed.contains ·)
  let mut outer := temporaries
  if !s.tails.isEmpty then
    let some (pc,_) := s.pc | throw "missing tail dispatch"
    let (stack,locals) := temporaries.partition onStack
    outer := locals
    code :=
      seq
        [
          .block (seq [.scope stack code]),
          .switch (.variable pc) (arms s.tails (seq [.unreachable]))
        ]
  return {
    table := ⟨[],s.params.toList,[],s.terms.toList,s.terms.size⟩
    parameter_count := n
    result := s.outcome.getD result
    variables := vars
    flagged := []
    must_move := []
    body := seq [.scope outer code]
  }

def layouts (crate : MIR.Crate) (withWorkers : Bool := false) : Array MIR.Aggregate :=
  Id.run do
    let mut defs := #[]
    for f in crate do
      for t in f.types do
        if let .fnDef (.pointerMethod m) := t then
          if distanceMethod m && !defs.contains .option then defs := defs.push .option
        if (t matches .fnPtr ..) && !defs.contains .option then defs := defs.push .option
        if let .aggregate k _ := t then
          unless defs.contains k do
            defs := defs.push k
        match t with
        | .raw _ i | .nonNullRaw _ i =>
          if (f.types[metadataTarget f i]? matches some (.slice _) | some (.dynamic ..))
              && !defs.contains (.tuple 2) then
            defs := defs.push (.tuple 2)
        | _ => pure ()
    if withWorkers && !defs.contains .option then defs := defs.push .option
    return defs

end Emit

open Emit

structure Item where
  body : Rattle.Typed.Function
  -- The dispatch register is used by the separate source trace proofs.
  pc : Option Nat
deriving Repr

structure Module where
  first : Nat
  items : List Item
deriving Repr

def Module.functions (m : Module) := m.items.map (·.body)

/-- Translate into Rattle's typed syntax in source order, before erasure. -/
def ofCrate (crate : MIR.Crate) : Except String Module := do
  let workers := Translation.workers crate
  let defs := layouts crate (!workers.isEmpty)
  let (needs,instances) ← signatures crate
  let adapters := Translation.closureAdapters crate
  let owned := !(Translation.ownedTraits crate).isEmpty
  let first :=
    Translation.workerBase crate
    + workers.length
    + 2 * instances.length
    + adapters.length
    + owned.toNat
    + defs.size
  let jobs :=
    (List.range crate.size).map (fun i => (i,fun ns => function ns false))
    ++ workers.map (fun i => (i,fun ns => function ns true))
    ++ instances.flatMap
        fun (i,t) =>
          [(i,fun ns => glueFunction ns t false),(i,fun ns => glueFunction ns t true)]
  let items ←
    (jobs ++ adapters.map (fun i => (i,closureAdapter))).mapM
      fun (i,build) => do
        let some f := crate[i]? | throw "missing callee"
        let some required := needs[i]? | throw "missing drop signature"
        let (body,s) ←
          (((build required).run ⟨f.calls,crate⟩).run
            {layouts := defs,first,needs,workers,caller := i,instances}).mapError
            (fun msg => s!"{f.name}: {msg}")
        return Item.mk body (s.pc.map Prod.fst)
  let tail := if owned then [Item.mk (objectDrop first) none] else []
  return ⟨first,items ++ tail⟩

def Module.lower (m : Module) : List (Option Rattle.Language.Function) :=
  m.functions.map (Rattle.Typed.lower_function (languageItems m.first))

end Rust.TypedBody
