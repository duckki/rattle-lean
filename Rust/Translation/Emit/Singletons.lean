-- Local: Recover return values with a unique zero-sized representation.
module

public import Rust.Translation.Emit.Context

@[expose] public section
namespace Rust.Translation
open Miri.MIR

/-- Resolve the generic fields of each variant against its actual
    arguments. Decline types whose layout has synthetic fields. -/
def variantFields (k : MIR.Aggregate) (ts : List TyId) : Option (List (List TyId)) := do
  guard (ts.length == k.arity)
  (layout k).variants.mapM fun variant =>
    variant.mapM fun ty => do
      let .generic i := ty | none
      ts[i]?

/-- A product needs every field. A sum needs at least one possible
    variant. Follow only mandatory, by-value fields. Empty arrays and
    optional suspension slots do not require a value of their element
    type. Missing metadata or exhausted fuel supplies no evidence. -/
def emptyType (f : MIR.Function) : Nat → TyId → Bool
  | 0,_ => false
  | fuel + 1,t =>
    match f.types[t]? with
    | some (.array e n) => n != 0 && emptyType f fuel e
    | some (.aggregate k fields) =>
      !(k matches .frame ..) &&
        (variantFields k fields).any fun vs => vs.all fun xs => xs.any (emptyType f fuel)
    | _ => false

/-- Compute the one possible constructor and its instantiated fields.
    An empty field type rules out the entire variant, including for
    nonzero surviving tags such as the error case of Result<!, E>. -/
def uniqueVariant (f : MIR.Function) (k : MIR.Aggregate) (ts : List TyId) :
    Option (Nat × List TyId) := do
  let fields ← variantFields k ts
  let empty := emptyType f (f.types.size + 1)
  let [(args,tag)] := fields.zipIdx.filter (fun (xs,_) => !xs.any empty) | none
  return (tag,args)

/-- The surviving constructor inherits the unique value of each field.
    An empty array needs no value of its element type. -/
def singleton (f : MIR.Function) : Nat → TyId → Bool
  | 0,_ => false
  | fuel + 1,t =>
    match f.types[t]? with
    | some .unit | some (.fnDef (.direct ..)) | some (.array _ 0) => true
    | some (.array e _) | some (.manuallyDrop e) => singleton f fuel e
    | some (.aggregate k fields) =>
      (uniqueVariant f k fields).any fun (_,xs) => xs.all (singleton f fuel)
    | _ => false

/-- A compiler-elided return place has no defining store. Retain all real
    assignments and call destinations, including partial initialization. -/
def elidedResult (f : MIR.Function) : Bool :=
  (f.body.locals[0]?).any fun t =>
    !(f.types[t]? matches some .unit) && singleton f (f.types.size + 1) t &&
    f.body.basicBlocks.all fun b =>
      b.statements.all (fun st =>
        match st.kind with
        | .Assign dst _ | .SetDiscriminant dst _ => dst.localId != 0
        | _ => true) &&
      match b.terminator.kind with
      | .Call _ _ dst .. => dst.localId != 0
      | .InlineAsm .. => false
      | _ => true

end Rust.Translation
