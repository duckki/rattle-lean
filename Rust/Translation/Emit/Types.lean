-- Local: Rattle language items, aggregate representations, emitter state and type witnesses.
module

public import Rust.Translation.Emit.Context
public import Rattle.Compiler.Body.Erasure

@[expose] public section
namespace Rust.TypedBody

open Miri.MIR
open Rust.Translation (WithContext getAt srcTy placeTy)

/-- IDs following functions, the range helper and the aggregate declarations.
    The independent reference configuration is in tools/verify/Typed.antt. -/
def languageItems (first : Nat) : Rattle.Typed.LangItems where
  drop := first + 4
  future := first + 7
  ref_slice := first + 5
  mut_slice := first + 6
  ref_dyn := first + 8
  mut_dyn := first + 9
  box_dyn := first + 10
  bare_pointers := []
  vectors := []
  own_method := fun _ _ => none
  intrinsics :=
    fun id =>
      if id == first then
        some (.wide .overflowing_add)
      else if id == first + 1 then
        some (.wide .overflowing_sub)
      else if id == first + 2 then
        some (.wide .overflowing_mul)
      else if id == first + 3 then
        some .truncating_cast
      else if id == first + 12 then
        some (.of_mir .addr)
      else if id == first + 13 then
        some (.of_mir .map_pages)
      else if id == first + 14 then
        some (.of_mir .unmap_pages)
      else if id == first + 15 then
        some .size_of
      else if id == first + 16 then
        some .align_of
      else if id == first + 17 then
        some .saturating_cast
      else if id == first + 18 then
        some .rounding_cast
      else if id == first + 19 then
        some .choose_bits
      else if id == first + 20 then
        some .bit_cast
      else if id == first + 21 then
        some (.of_mir .offset)
      else if id == first + 22 then
        some (.of_mir .with_addr)
      else if id == first + 23 then
        some (.bulk .copy_bytes)
      else if id == first + 24 then
        some (.bulk .copy_nonoverlapping)
      else if id == first + 25 then
        some (.bulk .fill_bytes)
      else if id == first + 26 then
        some .reread
      else if id == first + 27 then
        some .size_from
      else if id == first + 28 then
        some .align_from
      else if id == first + 29 then
        some .load_unaligned
      else if id == first + 30 then
        some .store_unaligned
      else
        none
  free_dyn := first + 11

-- A value parameter can change where Rattle places an enum's tag, or
-- whether it uses a niche. The pointee of a pointer cannot do so.
def dependsOnParameter (f : MIR.Function) : Nat → TyId → Bool
  | 0, _ => true
  | fuel + 1, i =>
      match f.types[i]? with
      | some (.param _) | some (.associated ..) | some (.arrayParam ..) => true
      | some (.array e _) | some (.maybeUninit e) | some (.manuallyDrop e) =>
          dependsOnParameter f fuel e
      | some (.aggregate _ fields) => fields.any (dependsOnParameter f fuel)
      | _ => false

-- A generic body must know the tag location before any payload field
-- is initialized. Choose one representation per declaration, shared
-- with the concrete callers and all enclosing layouts in the crate.
def fixedTags (crate : MIR.Crate) : List MIR.Aggregate :=
  Id.run do
    let mut kinds := []
    for f in crate do
      if f.parameters == 0 then continue
      for bb in f.body.basicBlocks do
        for st in bb.statements do
          let .SetDiscriminant p _ := st.kind | continue
          let .ok (t,_) := ((placeTy p).run ⟨f,crate⟩).run () | continue
          let some (.aggregate kind _) := f.types[t]? | continue
          if kind matches .tagged .. | .frame .. then continue
          if dependsOnParameter f f.types.size t then kinds := kinds.insert kind
    return kinds

def representation (fixed : List MIR.Aggregate) (kind : MIR.Aggregate) :=
  let defn := Translation.layout kind
  let n := defn.variants.length
  if n ≤ 1 || !fixed.contains kind then
    defn
  else
    let k : Rattle.Language.IntTy :=
      if n ≤ 256 then .u8 else if n ≤ 65536 then .u16 else .u32
    {defn with repr := {defn.repr with tag := some k}}

-- Use one set of declarations when inspecting a concrete layout and
-- when linking the lowered functions. Only type IDs matter to shape_of.
def typeDefinitions (crate : MIR.Crate) (layouts : Array MIR.Aggregate) (base : Nat)
    : List (Nat × String × Rattle.Language.TypeDefinition) :=
  Id.run do
    let lang := languageItems (base + layouts.size)
    let fixed := fixedTags crate
    let mut decls :=
      layouts.toList.zipIdx.map
        fun (kind, i) => (base + i,s!"type_{i}",representation fixed kind)
    if crate.any (fun f => f.types.any (· matches .slice _ | .sliceIter ..)) then
      let slice := {Rust.Translation.sliceRefDef with generics := ⟨1,[]⟩}
      decls :=
        decls ++ [(lang.ref_slice,"RefSlice",slice),(lang.mut_slice,"MutSlice",slice)]
    if crate.any (fun f => f.types.any (· matches .dynamic ..)) then
      let object : Rattle.Language.TypeDefinition :=
        ⟨⟨1,[]⟩, [[.non_null,.non_null]], Rattle.Language.default_repr, false⟩
      decls := decls ++ [(lang.ref_dyn,"RefDyn",object),(lang.mut_dyn,"MutDyn",object)]
      if !(Translation.ownedTraits crate).isEmpty then
        decls := decls ++ [(lang.box_dyn,"BoxDyn",object)]
    return decls

namespace Emit

def site : Rattle.Typed.Site := ⟨0,0,""⟩

def args (ts : List Nat) : Rattle.Typed.Arguments := ⟨[],ts⟩

def witness (trait self : Nat) : Rattle.Typed.Parameter :=
  .witness_parameter ⟨0,trait,[],[self],[]⟩

def seq (stmts : List Rattle.Typed.Statement) : Rattle.Typed.Body :=
  stmts.foldr (.seq site) .skip

def arms (cases : List (Nat × Rattle.Typed.Body)) (fallback : Rattle.Typed.Body)
    : Rattle.Typed.Arms :=
  cases.foldr (fun (k,b) rest => .arm [k] b rest) (.otherwise fallback)

-- Type indices refer first to binders and then to terms. Rust's type
-- table also contains function items and unsized types with no value slot.
structure State where
  caller : Nat := 0
  instances : List (Nat × TyId) := []
  workers : List Nat := []
  -- Internal bodies return None to resume unwinding and Some on success.
  outcome : Option Nat := none
  cleanup : Bool := false
  redirects : List (BasicBlockId × Nat) := []
  layouts : Array MIR.Aggregate
  -- Reserved LangItems start after the functions, range helper and layouts.
  -- See languageItems above for intrinsic, drop and slice IDs.
  first : Nat
  params : Array Rattle.Typed.Parameter := #[]
  order : List Nat := []  -- Rust binder at each Rattle parameter position.
  terms : Array Rattle.Typed.Term := #[]
  types : Array (Option Nat) := #[]
  vars : Array Nat := #[]
  stack : List (LocalId × Nat) := []
  mapped : List LocalId := []  -- non-lexical slots held by pointer
  inactive : List LocalId := []  -- storage slots outside their source lifetime
  needs : Array (List Nat) := #[]  -- Callee parameters requiring drop witnesses.
  drops : List (Nat × Nat) := []  -- Generic parameter to glue witness.
  pc : Option (Nat × Nat) := none
  tails : List (Nat × Rattle.Typed.Body) := []
  code : Array Rattle.Typed.Statement := #[]

abbrev M := WithContext State

def term (expr : Rattle.Typed.Term) : M Nat := do
  let s ← get
  let i := s.terms.idxOf expr
  if i == s.terms.size then set {s with terms := s.terms.push expr}
  return s.params.size + i

def ty (id : TyId) : M Nat := do
  let some n ← getAt (← get).types id | throw s!"not a value type: {id}"
  return n

def slice (kind : Mutability) (e : TyId) : M Nat := do
  let lang := languageItems (← get).first
  let id := if kind matches .Mut then lang.mut_slice else lang.ref_slice
  term (.named id (args [← ty e]))

-- Place local trait implementations after drop glue and immutable data.
def implBase (first : Nat) := first + 31

def traitBase (crate : MIR.Crate) (first count : Nat) :=
  implBase first + count + crate.foldl (fun n f => n + f.promotions.size) 0

def actualDrops {σ : Type} (needs : Array (List Nat)) (id : Nat) (ts : List TyId)
    : WithContext σ (List Nat) := do
  (← getAt needs id).mapM
    fun k => do
      let some t := ts[k]? | throw "missing drop type argument"
      return t

-- An implementation fixes the receiver, its bounds and the drop
-- witnesses for its own type parameters. Method arguments arrive later.
def receiverDrops {σ : Type} (needs : Array (List Nat)) (id : Nat) (ts : List TyId)
    : WithContext σ (List TyId) := do
  let f ← getAt (← read).functions id
  let params := f.receiverParams
  unless params.length == ts.length do
    throw "implementation argument count"
  let mut result := []
  for i in ← getAt needs id do
    if let some j := params.idxOf? i then
      let some t := ts[j]? | throw "missing receiver argument"
      result := result ++ [t]
  return result

-- Witness dispatch appends arguments at the call, so place each group's
-- glue directly after its generics. Direct calls use this same order.
def parameterOrder (f : MIR.Function) (needed : List Nat) : List Nat :=
  let group :=
    fun (ps : List Nat) =>
      ps
      ++ needed.zipIdx.filterMap
          (fun (i,j) => if ps.contains i then some (f.parameters + j) else none)
  if f.methodParams.isEmpty then
    List.range (f.parameters + needed.length)
  else
    group f.receiverParams ++ group f.methodParams

def parameter (i : Nat) : M Nat := do
  let some j := (← get).order.idxOf? i | throw "invalid binder"
  return j

-- The caller of an abstract method cannot inspect its body. Supply
-- glue for each method type, excluding values and evidence.
def methodTypes {σ : Type} (ts : List TyId) : WithContext σ (List TyId) := do
  ts.filterM
    fun t => do
      return !((← srcTy t)
                matches .constParam .. | .constArg _ | .bound .. | .projectedBound ..
                        | .implementation ..)

-- Rattle part zero is Self. A bound supplies a type and a drop
-- witness for every associated type, even when the caller just forwards it.
def associatedCount (w : TyId) : M Nat := do
  match ← srcTy w with
  | .bound _ _ _ _ n | .projectedBound _ _ _ _ n => return n
  | _ => throw "expected a trait bound"

def associatedPart (w slot : Nat) (drop : Bool) : M Nat := do
  let count ← associatedCount w
  unless slot < count do
    throw "associated type outside trait"
  term (.part (← ty w) (1 + slot + if drop then count else 0))

def dropWitness (t : TyId) : M Nat := do
  let s ← get
  if let .associated w slot ← srcTy t then return ← associatedPart w slot true
  if let .param i ← srcTy t then
    let some w := s.drops.lookup i | throw "missing forwarded drop witness"
    return w
  let some k := s.instances.idxOf? (s.caller,t) | throw "missing drop implementation"
  -- Self is the last argument. Methods receive exactly the caller's
  -- generic parameters, including any required component witnesses.
  term (.impl (implBase s.first + k) (args (List.range s.params.size ++ [← ty t])))

def substitution (id : Nat) (ts : List TyId) : M (List Nat) := do
  let f ← getAt (← read).functions id
  let needs := (← get).needs
  let ws ← (← actualDrops needs id ts).mapM dropWitness
  let actual := ((← ts.mapM ty) ++ ws).toArray
  (parameterOrder f (← getAt needs id)).mapM (getAt actual)

def outcomeTy (t : Nat) : M Nat := do
  let s ← get
  let some i := s.layouts.idxOf? .option | throw "missing unwind result layout"
  term (.named (s.first - s.layouts.size + i) (args [t]))

def rawWords (kind : Mutability) (i : TyId) : M (Nat × Nat) := do
  let (pointee,metadata) ←
    match ← srcTy i with
    | .slice e => do pure (← ty e, ← term (.scalar .usize))
    | .dynamic .. => do pure (← term (.scalar .unit), ← term (.scalar .non_null))
    | _ => throw "expected a wide pointer"
  return (← term (.pointer (kind == .Mut) pointee),metadata)

def objectType (id trait n : Nat) : M Nat := do
  unless n > 0 do
    throw "empty dynamic interface"
  let d ← term (.dyn [⟨0,trait,[],[],[]⟩] .inferred)
  term (.named id (args [d]))

-- A recursive pointee may occur later in the source table. Give each
-- forward edge its own slot so interning never merges unrelated pointers.
def reservePointer (mk : Nat → Rattle.Typed.Term) : M (Option Nat) := do
  let s ← get
  let sentinel := s.params.size + 3 * (← read).source.types.size
  set {s with terms := s.terms.push (mk sentinel)}
  return some (s.params.size + s.terms.size)

def typeEntry (t : MIR.Ty) : M (Option Nat) := do
  match t with
  | .unit | .taskContext => return some (← term (.scalar .unit))
  | .maybeUninit e => return some (← term (.maybe_uninit (← ty e)))
  | .manuallyDrop e => return some (← ty e)
  | .bool => return some (← term (.scalar .bool))
  | .dynMetadata i =>
      let .dynamic .. ← srcTy i | throw "expected a trait object metadata type"
      return some (← term (.scalar .non_null))
  | .int k => return some (← term (.scalar (Translation.integer k)))
  | .float fmt => return some (← term (.scalar (.float fmt)))
  | .param i =>
      unless i < (← read).source.parameters do
        throw "invalid type parameter"
      return some (← parameter i)
  | .constParam i t =>
      match ← srcTy t with
      | .int .i128 | .int .u128 =>
          let .const_parameter _ ← getAt (← get).params (← parameter (i + 1))
          | throw "missing high word"
      | .int _ | .bool => pure ()
      | _ => throw "expected scalar const parameter"
      let i ← parameter i
      let .const_parameter _ ← getAt (← get).params i | throw "expected const binder"
      return some i
  | .constArg n =>
      unless n < 2 ^ 64 do
        throw "const argument exceeds usize"
      return some (← term (.number n))
  | .arrayParam e n =>
      let .constParam _ k ← srcTy n | throw "expected array length parameter"
      let .int .usize ← srcTy k | throw "expected usize array length"
      return some (← term (.array (← ty e) (← ty n)))
  | .array e n =>
      let count ← term (.number n)
      return some (← term (.array (← ty e) count))
  | .sliceIter kind e => return some (← slice kind e)
  | .ref kind i =>
      if let .slice e ← srcTy i then return some (← slice kind e)
      if let .dynamic trait n ← srcTy i then
        let lang := languageItems (← get).first
        let id := if kind matches .Mut then lang.mut_dyn else lang.ref_dyn
        return some (← objectType id trait n)
      let access : Rattle.Typed.Access := if kind matches .Mut then .unique else .shared
      if i ≥ (← get).types.size then return ← reservePointer (.reference .inferred access)
      return some (← term (.reference .inferred access (← ty i)))
  | .raw kind i =>
      if (← srcTy i) matches .slice _ | .dynamic .. then
        -- Unlike a reference, the data word of a raw pointer can be null.
        let s ← get
        let some k := s.layouts.idxOf? (.tuple 2) | throw "missing raw pointer layout"
        let (ptr,metadata) ← rawWords kind i
        return some (← term (.named (s.first - s.layouts.size + k) (args [ptr,metadata])))
      if i ≥ (← get).types.size then
        return ← reservePointer (.pointer (kind matches .Mut))
      return some (← term (.pointer (kind matches .Mut) (← ty i)))
  | .boxed i =>
      if let .slice e ← srcTy i then return some (← slice .Mut e)
      if let .dynamic trait n ← srcTy i then
        return some (← objectType (languageItems (← get).first).box_dyn trait n)
      if (← srcTy i) matches .layoutOf .. | .fnDef _ then
        throw "unsupported Box payload"
      reservePointer (.pointer true)
  | .fnPtr ps r =>
      return some (← term (.function_type 0 (← ps.mapM ty) (← outcomeTy (← ty r))))
  | .aggregate kind ts =>
      if let .frame _ n states := kind then
        let count := MIR.savedCount states
        for state in states do
          unless state.fields.eraseDups == state.fields && state.fields.all (· < count) do
            throw "bad saved-local map"
          if let some order := state.dropOrder then
            unless order.eraseDups == order
                    && order.length == state.fields.length
                    && order.all state.fields.contains do
              throw "invalid cancellation order"
        let some word := ts[0]? | throw "missing coroutine state"
        unless (← srcTy word) matches .int .u32 do
          throw "expected u32 coroutine state"
        for field in ts.drop (n + 1) do
          unless (← srcTy field) matches .aggregate .option [_] do
            throw "bad saved slot"
      if let .tagged _ arities tag values := kind then
        let k := Translation.tagType tag
        unless Rattle.Language.width k ≤ 64 do
          throw "Rattle enum tags are at most eight bytes"
        let modulus : Int := 2 ^ Rattle.Language.width k
        let lower := if Rattle.Language.is_signed k then -(modulus / 2) else 0
        unless values.length == arities.length
                && values.eraseDups == values
                && values.all (fun n => lower ≤ n && n < lower + modulus) do
          throw "invalid enum discriminants"
      unless ts.length == kind.arity do
        throw "aggregate arity"
      let some i := (← get).layouts.idxOf? kind | throw "missing aggregate"
      let id := (← get).first - (← get).layouts.size + i
      return some (← term (.named id (args (← ts.mapM ty))))
  | .bound w .. => return some (← parameter w)
  | .associated w slot => return some (← associatedPart w slot false)
  | .projectedBound self index .. =>
      let .associated w _ ← srcTy self | throw "expected associated type"
      let n ← associatedCount w
      return some (← term (.part (← ty w) (1 + 2 * n + index)))
  | .implementation self evidence actual parts bounds =>
      unless parts.length == evidence.associated && bounds.length == evidence.bounds do
        throw "associated type arity"
      let fs := (← read).functions
      let some k := (Translation.implementations fs).idxOf? evidence
      | throw "missing trait implementation"
      let s ← get
      let id := traitBase fs s.first s.instances.length + k
      let mut inputs ← actual.mapM ty
      for method in evidence.methods do
        let needed ← receiverDrops s.needs method actual
        inputs := inputs ++ (← needed.mapM dropWitness)
      if (Translation.ownedTraits fs).contains evidence.trait then
        inputs := inputs ++ [← dropWitness self]
      inputs := inputs ++ [← ty self] ++ (← parts.mapM ty) ++ (← parts.mapM dropWitness)
      return some (← term (.impl id (args (inputs ++ (← bounds.mapM ty)))))
  | .slice _
  | .dynamic ..
  | .layoutOf ..
  | .fnDef _
  | .methodParams ..
  | .borrowFamily
  | .borrowShared
  | .borrowMarker
  | .borrowAllocated ..
  | .borrowUnion ..
  | .repeatLengths ..
  | .dropArgs ..
  | .checks ..
  | .threadLocal .. => return none

end Emit

end Rust.TypedBody
