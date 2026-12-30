-- Local: Check the rustc 1.100.1 wire format before linking Lean MIR functions.
module

public import Rust.Translation.Import.Body
public import Rust.Translation.Emit.Iterators

@[expose] public section
namespace Rust.Translation.Import
open Lean (FromJson ToJson)
open Miri.MIR

inductive BinderKind where
  | type
  | usize
  | scalar
  | wide
deriving FromJson, ToJson, BEq

structure Binder where
  name : String
  kind : BinderKind
deriving FromJson, ToJson

inductive Bound where
  | sized : Nat → Bound
  | copy : Nat → Bound
  | add : Nat → Bound
  | addOutput : Nat → Bound
deriving FromJson, ToJson, BEq

structure Template where
  binders : Array Binder
  bounds : Array Bound
  spans : Array Span
  scopes : Nat
  item : Rust.MIR.Function
deriving FromJson, ToJson

deriving instance FromJson, ToJson for MIR.Iterators.Lazy.Kind

inductive Helper where
  | dropValue
  | dropInPlace : Bool → Helper
  | pair
  | lazyNext : MIR.Iterators.Lazy.Kind → Nat → Helper
  | arrayNext
  | sliceNext : Mutability → Helper
  | rangeNext : IntegerKind → Helper
  | fromArray
  | fromArrayRef : Mutability → Helper
  | fromSlice : Mutability → Helper
  | fromIterator
deriving FromJson, ToJson

def Helper.item : Helper → MIR.Function
  | .dropValue => MIR.dropValue
  | .dropInPlace b => MIR.dropInPlace b
  | .pair => MIR.Iterators.Lazy.pair
  | .lazyNext k id => MIR.Iterators.Lazy.next k 1010 id
  | .arrayNext => MIR.Iterators.arrayNext
  | .sliceNext m => MIR.Iterators.sliceNext m
  | .rangeNext k => MIR.Iterators.rangeNext k
  | .fromArray => MIR.Iterators.fromArray
  | .fromArrayRef m => MIR.Iterators.fromArrayRef m
  | .fromSlice m => MIR.Iterators.fromSlice m
  | .fromIterator => MIR.Iterators.fromIterator

structure LinkedDocument where
  schema : String
  compiler : String
  target : String
  functions : Array Template
  helpers : Array Helper
deriving FromJson, ToJson

def decodeLinked (text : String) : Result LinkedDocument := decode text

namespace Template
variable (f : Template)

def binder (i : Nat) (kind : BinderKind) : Result Unit := do
  unless f.binders[i]?.any (·.kind == kind) do
    throw s!"invalid binder {i}"

def signature : Result Unit := do
  unless (f.binders.map (·.name)).toList.eraseDups.length == f.binders.size do
    throw "duplicate binder name"
  for b in f.bounds do
    let i :=
      match b with
      | .sized i | .copy i | .add i | .addOutput i => i
    f.binder i .type
  for p in f.binders, i in [:f.binders.size] do
    if p.name.isEmpty then throw "empty binder name"
    unless f.bounds.contains (.add i) == f.bounds.contains (.addOutput i) do
      throw s!"expected Add<Self, Output = Self> for binder {i}"

def toFunction (size : Nat) (addTrait : Option Nat) : Result MIR.Function := do
  f.signature
  let body := f.item.body
  unless body.phase == .Runtime .Optimized
          || (body.phase == .Runtime .Initial && f.item.name.startsWith "Drop::") do
    throw "unsupported MIR phase"
  let refs : BodyRefs :=
    ⟨body, f.spans, f.scopes, f.item.promotions.size, .linked size f.item.types⟩
  for p in f.item.promotions do
    refs.checkType p.pointee
  let mut params := f.binders.size
  let mut types := #[]
  for t in f.item.types do
    let mut entry := t
    match t with
    | .param i => f.binder i .type
    | .borrowFamily
    | .borrowShared
    | .borrowMarker
    | .borrowAllocated ..
    | .borrowUnion ..
    | .repeatLengths .. =>
        throw "borrow metadata in linked capture"
    | .constParam i k =>
        match f.item.types[k]? with
        | some (.int .usize) => f.binder i .usize
        | some (.int .i128) | some (.int .u128) =>
            f.binder i .wide
            f.binder (i + 1) .usize
            unless f.item.types.any
                    (fun
                      | .constParam j t =>
                          j == i + 1 && f.item.types[t]? == some (.int .usize)
                      | _ => false) do
              throw "missing high word"
        | some (.int _) | some .bool => f.binder i .scalar
        | _ => throw "invalid const binder type"
    | .arrayParam k n =>
        refs.checkType k
        let some (.constParam _ t) := f.item.types[n]? | throw "invalid const binder"
        unless f.item.types[t]? == some (.int .usize) do
          throw "invalid array length type"
    | .ref _ k
    | .raw _ k
    | .nonNullRaw _ k
    | .boxed k
    | .array k _
    | .maybeUninit k
    | .manuallyDrop k
    | .slice k
    | .sliceIter _ k
    | .dynMetadata k
    | .threadLocal _ _ k _
    | .projectedBound k .. => refs.checkType k
    | .fnPtr xs k | .dropArgs k xs =>
        refs.checkType k
        for x in xs do
          refs.checkType x
    | .layoutOf _ k r => refs.checkType k; refs.checkType r
    | .associated w slot =>
        let count ←
          match f.item.types[w]? with
          | some (.bound _ _ _ _ n) | some (.projectedBound _ _ _ _ n) => pure n
          | some (.implementation _ e ..) => pure e.associated
          | _ => throw "missing associated type witness"
        unless slot < count do
          throw "invalid associated type slot"
    | .methodParams xs =>
        unless xs.eraseDups == xs && xs.all (· < f.item.parameters) do
          throw "invalid method parameters"
    | .implementation k e actual parts bounds =>
        unless e.associated == parts.length && e.bounds == bounds.length do
          throw "invalid witness arity"
        for x in k :: actual ++ parts ++ bounds do
          refs.checkType x
        for id in e.methods do
          BodyRefs.checkFunction size id
    | .aggregate a xs =>
        for k in xs do
          refs.checkType k
        unless a.arity == xs.length do
          throw "invalid aggregate arity"
        match a with
        | .closure id _ args =>
            for k in args do
              refs.checkType k
            BodyRefs.checkFunction size id
        | .frame id captures states =>
            BodyRefs.checkFunction size id
            for state in states do
              unless state.fields.eraseDups == state.fields
                      && state.fields.all (fun j => j + captures + 1 < xs.length) do
                throw "invalid saved field"
              if let some order := state.dropOrder then
                unless order.mergeSort == state.fields.mergeSort do
                  throw "invalid cancellation order"
        | _ => pure ()
    | .bound n i tr m a =>
        f.binder i .type
        unless n == params do
          throw "invalid witness parameter"
        params := params + 1
        if tr == 0 then
          unless f.bounds.contains (.add i) && m == 0 && a == 0 do
            throw "invalid Add bound"
          let some id := addTrait | throw "missing external Add binding"
          if id == 0 then throw "reserved Add trait ID"
          entry := .bound n i id m a
    | .fnDef (.method w tr slot own) =>
        for k in own do
          refs.checkType k
        unless f.item.types[w]?.any
                (fun
                  | .bound _ _ k m _ | .projectedBound _ _ k m _ =>
                      k == tr && (if k == 0 then slot == 0 && own.isEmpty else slot < m)
                  | _ => false) do
          throw "missing method witness"
        if tr == 0 then
          let some id := addTrait | throw "missing external Add binding"
          entry := .fnDef (.method w id slot own)
    | .fnDef (.direct id args) | .fnDef (.closure id args) =>
        BodyRefs.checkFunction size id
        for k in args do
          refs.checkType k
    | .fnDef (.rangeNext k)
    | .fnDef (.boxNew k)
    | .fnDef (.storage _ k)
    | .fnDef (.ordCmp k)
    | .fnDef (.layoutQuery _ _ k)
    | .fnDef (.numeric _ k) => refs.checkType k
    | .fnDef (.intFrom k r) => refs.checkType k; refs.checkType r
    | _ => pure ()
    types := types.push entry
  unless params == f.item.parameters do
    throw "invalid parameter count"
  refs.check
  unless Structural.runtime body do
    throw "invalid runtime MIR body"
  return {f.item with types}

end Template

/-- Use the caller's Add trait ID for the external dictionary and append the
    requested polymorphic library helpers after all compiler-owned functions. -/
def LinkedDocument.toCrate (d : LinkedDocument) (addTrait : Option Nat := none)
    : Result MIR.Crate := do
  if d.functions.isEmpty then throw "empty MIR export"
  for h in d.helpers do
    if let .lazyNext _ id := h then BodyRefs.checkFunction d.functions.size id
  let mut crate := #[]
  for f in d.functions do
    let name := f.item.name
    if name.isEmpty || crate.any (fun (g : MIR.Function) => g.name == name) then
      throw s!"empty or duplicate function name {name}"
    let size := d.functions.size + d.helpers.size
    crate := crate.push (← (f.toFunction size addTrait).mapError fun e => s!"{name}: {e}")
  return crate ++ d.helpers.map Helper.item

end Rust.Translation.Import
