-- Local: Match the source path to the erased owning pointer.
module

public import Rust.Translation.MIR

@[expose] public section
namespace Rust.Translation
open Miri.MIR

/-- After a move the owning header can appear as a separate value.
    Accept a transparent pointer wrapper and a unit marker. In
    particular no allocator state or second payload may be erased. -/
def headerPointee (f : MIR.Function) (header : TyId) : Option TyId := do
  let some (.aggregate (.adt _ [2]) [pointer,marker]) := f.types[header]? | none
  let some .unit := f.types[marker]? | none
  let some (.aggregate (.adt _ [1]) [data]) := f.types[pointer]? | none
  let some (.raw _ elem) := f.types[data]?.map Rust.MIR.Ty.withoutPointerValidity | none
  guard (elem < f.types.size)
  return elem

namespace Projection

/-- Interpret the two path components for a variant and its field.
    Arity lists in the type table use flattened declaration order. -/
def layoutField (ty : Rust.MIR.Ty) (k n : Nat) : Option Nat := do
  match ty with
  | .aggregate (.tuple arity) ts | .aggregate (.closure _ arity _) ts =>
    guard (k = 0 ∧ arity = ts.length)
    ts[n]?
  | .aggregate (.adt _ ns) ts | .aggregate (.tagged _ ns ..) ts =>
    let arity ← ns[k]?
    guard (ns.sum = ts.length ∧ n < arity)
    ts[(ns.take k).sum + n]?
  | .aggregate .option [t] =>
    guard (k = 1 ∧ n = 0)
    return t
  | .aggregate .result [t,e] =>
    guard (n = 0)
    [t,e][k]?
  | .aggregate .range [t] =>
    guard (k = 0 ∧ n < 2)
    return t
  | .aggregate (.frame _ captures states) ts =>
    guard (k = 0 ∧ ts.length = captures + 1 + Rust.MIR.savedCount states)
    ts[n]?
  | .boxed t =>
    guard (k = 0 ∧ n = 1)
    return t
  | .borrowAllocated t allocator =>
    guard (k = 0)
    if n == 1 then return allocator
    guard (n = 2)
    return t
  | _ => none

-- The restored projection can cross more than one transparent owner.
-- Check source fields against their declared types before folding.
-- A downcast selects just the immediately following field.
def ownerType (src : Rust.MIR.Function) (p : Place) : Option TyId := do
  let mut t ← src.body.locals[p.localId]?
  let mut variant : Option Nat := none
  for step in p.projection do
    let ty ← src.types[t]?
    if let .Downcast _ k := step then
      guard variant.isNone
      variant := some k
    else
      match step,ty with
      | .Deref,.ref _ e | .Deref,.raw _ e | .Deref,.nonNullRaw _ e | .Deref,.boxed e
      | .Deref,.borrowAllocated e _ =>
        guard variant.isNone
        t := e
      | .ConstantIndex off min fromEnd,.array e n =>
        guard (variant.isNone && Rust.MIR.validIndex off min fromEnd (some n))
        t := e
      | .Field i e,.aggregate (.frame _ n saved) ts =>
        if let some tag := variant then
          let slot ← Rust.MIR.savedSlot saved tag i
          let .aggregate .option [child] ← src.types[← ts[n + 1 + slot]?]? | none
          guard (child == e)
        else
          guard (i < n && ts[i + 1]? == some e)
        t := e
      | .Field i e,.aggregate kind _ =>
        match kind with
        | .adt _ ns | .tagged _ ns .. => guard (variant.isSome || ns.length == 1)
        | .option | .result => guard variant.isSome
        | _ => guard variant.isNone
        guard (layoutField ty (variant.getD 0) i == some e)
        t := e
      | _,_ => none
      variant := none
  guard variant.isNone
  return t

end Projection

/-- Drop elaboration sometimes projects the data pointer through both
    wrapper fields. The sized owner is already a single pointer in
    Rattle. Check both declarations and the payload before erasing the
    second projection. The same operation informs the access trace. -/
def boxPointer (f : MIR.Function) (rv : Rvalue) : Rvalue := Id.run do
  let .Cast .Transmute (.Copy ⟨i,path⟩) dst := rv | return rv
  let some (.Field 0 ptr) := path.back? | return rv
  let some (.Field 0 header) := path.pop.back? | return rv
  let owner := Projection.ownerType f ⟨i,path.pop.pop⟩
  let some (.boxed elem) := owner.bind (f.types[·]?) | return rv
  let some (.raw _ target) := f.types[dst]? | return rv
  let some ([n],fields) := f.types[header]?.bind MIR.Ty.nominalFields | return rv
  let some ([1],[data]) := f.types[ptr]?.bind MIR.Ty.nominalFields | return rv
  let some (.raw _ source) := f.types[data]?.map Rust.MIR.Ty.withoutPointerValidity | return rv
  let some ty := f.types[elem]? | return rv
  if ty matches .slice _ | .dynamic .. then return rv
  unless n == fields.length && fields.head? == some ptr && source == elem && target == elem do
    return rv
  return .Cast .BoxDerefTransmute (.Copy ⟨i,path.pop⟩) dst

end Rust.Translation
