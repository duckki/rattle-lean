-- Local: Link a dependency closure of open captures before lowering to Rattle.
module

public import Rust.Translation.Projection.Import
public import Rust.Translation.Projection.Borrow

@[expose] public section
namespace Rust.Translation.Import

/-- An external leaf supplies its executable MIR signature and implementation
    together with its projected call effect. No implicit no-op implementations. -/
structure ExternalModel where
  implementation : MIR.Function
  effect : CallSummary

/-- The same associated declaration can be applied to different inputs.
    Keep the item-local slot as part of its identity. -/
inductive BinderKey where
  | parameter (binder : Nat)
  | length (binder : Nat)
  | associated (definition slot : Nat)
  | representation (slot : Nat)
deriving DecidableEq, Repr

structure LinkInputs where
  symbolic : Bool := false
  substitutions : OpenItem → Nat → List Nat := fun _ _ => []
  arguments : OpenItem → BorrowArgs := fun _ => {}
  promotions : OpenItem → Array MIR.Promotion := fun _ => #[]
  external : OpenItem → Nat → FunctionRef → Option ExternalModel := fun _ _ _ => none
  evidence : OpenItem → BorrowInfo := fun _ => {}

structure LinkedRoot where
  crate : MIR.Crate
  -- Opaque loan families are retained in the evidence projection only.
  projected : MIR.Crate
  binders : Array (Array BinderKey)
  -- Original document indices, followed in the crate by explicit external models.
  origins : Array Nat
  info : BorrowInfo

/-- Loan families and markers describe hidden origins. Only the emitted
    value uses the original constructor when the capture includes one. -/
def OpenItem.valueShapes (x : OpenItem) (m : MIR.Function) : Array MIR.Ty :=
  m.types.mapIdx fun i t =>
    match t, x.types[i]?.bind (·.shape?) with
    | .borrowMarker, some .unit | .borrowShared, some .unit => .unit
    | .borrowAllocated e _, _ => .boxed e
    | .borrowFamily, some (.boxed e) => .boxed e
    | .borrowFamily, some (.maybeUninit e) => .maybeUninit e
    | .borrowFamily, some .borrowFamily =>
      match x.types[i]?.bind (·.objectInterface?) with
      | some (tr,n) => .dynamic tr n
      | none => t
    | _, _ => t

/-- The open protocol indexes repeats by constant slot. Emission expects
    the checked length or a type slot for the length binder. Preserve the
    original indices and nominal wrapper fields in the borrow projection. -/
def OpenItem.forEmission (x : OpenItem) (m : MIR.Function) : Except String MIR.Function := do
  let types := m.types.mapIdx fun i ty =>
    match ty with
    | .aggregate (.adt _ [1]) [e] =>
      if (x.types[i]?.bind (·.manuallyDrop?)).getD false then .manuallyDrop e else ty
    | .raw kind e =>
      if (x.types[i]?.bind (·.nonNullRaw?)).getD false then .nonNullRaw kind e else ty
    | _ => ty
  let some counts := x.repeatLengths? | return {m with types}
  unless counts.any Option.isSome do return {m with types}
  let blocks ← m.body.basicBlocks.mapM fun bb => do
    let statements ← bb.statements.mapM fun st => do
      let .Assign p (.Repeat op i) := st.kind | return st
      let (t,_) ← ((placeTy p).run ⟨m,#[]⟩).run ()
      let count ← match m.types[t]? with
        | some (.array _ n) => do
          let some (.repeatLengths known) := m.types.back? | throw "missing repeat counts"
          unless known[i]? == some (some n) do throw "inconsistent repeat length"
          pure n
        | some (.arrayParam _ j) => do
          let some (.constParam p _) := m.types[j]? | throw "missing repeat binder"
          let some (some (.param q)) := counts[i]? | throw "missing repeat parameter"
          unless p == q do throw "inconsistent repeat binder"
          pure j
        | _ => throw "expected an array for a repeat"
      return {st with kind := .Assign p (.Repeat op count)}
    return {bb with statements}
  return {m with types,body := {m.body with basicBlocks := blocks}}

def OpenItem.bindings (x : OpenItem) (env : LinkInputs) (m : MIR.Function)
    : MIR.Function × Array BinderKey :=
  Id.run do
    if !env.symbolic then return ({m with types := x.valueShapes m},#[])
    let args := env.arguments x
    let mut keys : Array BinderKey := #[]
    let mut types := x.valueShapes m
    for h : slot in [:x.types.size] do
      let t := x.types[slot]
      let key ←
        match t.associated?,t.shape? with
        | some d,_ =>
            if (args.associated d slot).isSome then continue
            pure (BinderKey.associated d slot)
        | _,some (.param p) =>
            if (args.argument p).isSome then continue
            pure (.parameter p)
        | _,some (.constParam p _) =>
            if (args.argument p).isSome then continue
            pure (.length p)
        | _,_ => continue
      unless keys.contains key do
        keys := keys.push key
      let i := keys.idxOf key
      let ty :=
        match t.shape? with
        | some (.constParam _ ty) => MIR.Ty.constParam i ty
        | _ => .param i
      types := types.set! slot ty
    return ({m with types, parameters := keys.size},keys)

def OpenDocument.localIndex (d : OpenDocument) (fn : FunctionRef) : Option Nat := do
  guard (fn.hasLocalBody?.getD false)
  let [i] :=
    (List.range d.bodies.size).filter
      fun i =>
        d.bodies[i]?.any fun x => x.definition == fn.definition && !x.dropBody
  | none
  return i

/-- Reserve local indices before following calls, including back edges.
    A definition number alone cannot select an external instantiation. -/
def OpenDocument.linkRoot (d : OpenDocument) (root : Nat) (env : LinkInputs := {})
    : Except String LinkedRoot := do
  let some item := d.bodies[root]? | throw "invalid root"
  let mut origins := #[root]
  let mut locals := #[]
  let mut models : Array ExternalModel := #[]
  let mut patches : List (Nat × Nat × Nat) := []
  for k in [:d.bodies.size] do
    let some idx := origins[k]? | break
    let some x := d.bodies[idx]? | throw "invalid dependency"
    let args := env.arguments x
    let m ← x.borrowFunction (if env.symbolic then args.abstractTypes else args)
    let mut types := x.valueShapes m
    for h : slot in [:x.types.size] do
      let some fn := x.types[slot].function | continue
      if let some j := d.localIndex fn then
        unless origins.contains j do
          origins := origins.push j
        types :=
          types.set! slot (.fnDef (.direct (origins.idxOf j) (env.substitutions x slot)))
      else
        let some model := env.external x slot fn
        | throw
            s!"{x.name}: missing external model at type {slot} for {fn.path} ({fn.definition})"
        if model.implementation.types.any (fun t => t matches .fnDef _) then
          throw "external model must be a leaf"
        patches := (k,slot,models.size) :: patches
        models := models.push model
    locals := locals.push {m with types, promotions := env.promotions x}
  for (k,slot,j) in patches do
    let some m := locals[k]? | throw "invalid patch"
    let types := m.types.set! slot (.fnDef (.direct (locals.size + j) []))
    locals := locals.set! k {m with types}
  let info := d.borrowInfo item (env.evidence item)
  let ids := origins
  let leaves := models
  let linked :=
    {
      info with
        call :=
          fun bb id =>
            if id < ids.size then do
              let localItem ← d.bodies[← ids[id]?]?
              info.call bb localItem.definition
            else
              (leaves[id - ids.size]?).map ExternalModel.effect
    }
  let bodies := leaves.map ExternalModel.implementation
  let mut crate := #[]
  let mut binders := #[]
  for m in locals, i in ids do
    let some x := d.bodies[i]? | throw "invalid origin"
    let (generic,keys) := x.bindings env (← x.forEmission m)
    crate := crate.push generic
    binders := binders.push keys
  return ⟨crate ++ bodies,locals ++ bodies,binders,ids,linked⟩

def LinkedRoot.lower (r : LinkedRoot) : Except String Rattle.Language.Function := do
  let out ← Rust.translate r.crate
  let some f := out.functions[0]? | throw "missing lowered root"
  unless f.id == 0 do
    throw "unexpected root identifier"
  return f.item

-- Direct contracts use closed signatures from the linked Rattle declarations.
open Rattle.Language in
def LinkedRoot.signature (r : LinkedRoot) (target : Target) (id : Nat) : Option (List Concrete × Concrete) := do
  let out ← (Rust.translate r.crate).toOption
  let entry ← out.functions[id]?
  guard (entry.id == id)
  let f := entry.item
  guard (f.generics.parameter_count == 0)
  let ps ← f.parameters.mapM (concrete_type target [])
  let result ← concrete_type target [] f.result
  return (ps,result)

end Rust.Translation.Import
