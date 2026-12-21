-- Local: Translation from lean-miri syntax to Rattle typed bodies.
module

public import Rust.Translation.Context
public import Rattle.Compiler.Body.Lowering
public import Rattle.Logic.Semantics.Language.Floats

@[expose] public section
namespace Rust.TypedBody

open Miri.MIR
open Rust.Translate (WithContext getAt slotTy srcTy reg placeTy)

/-! Build Rattle typed bodies. Lowering and the optional AnTT comparison
    both consume these same functions. -/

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
      else
        none
  free_dyn := first + 11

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
  layouts : Array MIR.Aggregate
  -- Reserved LangItems start after the functions, range helper and layouts.
  -- See languageItems above for intrinsic, drop and slice IDs.
  first : Nat
  params : Array Rattle.Typed.Parameter := #[]
  terms : Array Rattle.Typed.Term := #[]
  types : Array (Option Nat) := #[]
  vars : Array Nat := #[]
  stack : List (LocalId × Nat) := []
  needs : Array (List Nat) := #[]  -- Callee parameters requiring drop witnesses.
  drops : List (Nat × Nat) := []  -- Generic parameter to glue witness.
  pc : Option (Nat × Nat) := none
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
def implBase (first : Nat) := first + 27

def traitBase (crate : MIR.Crate) (first count : Nat) :=
  implBase first + count + crate.foldl (fun n f => n + f.promotions.size) 0

def actualDrops {σ : Type} (needs : Array (List Nat)) (id : Nat) (ts : List TyId)
    : WithContext σ (List Nat) := do
  (← getAt needs id).mapM
    fun k => do
      let some t := ts[k]? | throw "missing drop type argument"
      return t

def dropWitness (t : TyId) : M Nat := do
  let s ← get
  if let .param i ← srcTy t then
    let some w := s.drops.lookup i | throw "missing forwarded drop witness"
    return w
  let some k := s.instances.idxOf? (s.caller,t) | throw "missing drop implementation"
  -- Self is the last argument. Methods receive exactly the caller's
  -- generic parameters, including any required component witnesses.
  term (.impl (implBase s.first + k) (args (List.range s.params.size ++ [← ty t])))

def typeEntry (t : MIR.Ty) : M (Option Nat) := do
  match t with
  | .unit | .taskContext => return some (← term (.scalar .unit))
  | .bool => return some (← term (.scalar .bool))
  | .int k => return some (← term (.scalar (Translate.integer k)))
  | .float fmt => return some (← term (.scalar (.float fmt)))
  | .param i =>
      unless i < (← read).source.parameters do
        throw "invalid type parameter"
      return some i
  | .array e n =>
      let count ← term (.number n)
      return some (← term (.array (← ty e) count))
  | .ref kind i =>
      if let .slice e ← srcTy i then return some (← slice kind e)
      let access : Rattle.Typed.Access := if kind matches .Mut then .unique else .shared
      return some (← term (.reference .inferred access (← ty i)))
  | .raw kind i => return some (← term (.pointer (kind matches .Mut) (← ty i)))
  | .boxed i =>
      if (← srcTy i) matches .slice _ | .layoutOf .. | .fnDef _ then
        throw "unsupported Box payload"
      -- The back edge in a recursive layout is always a thin pointer.
      -- Reserve it now and fill in the payload index after building the table.
      let s ← get
      -- Keep interning of raw pointers separate until the fixup. Each
      -- source type emits at most two layout terms plus one drop witness.
      let sentinel := s.params.size + 3 * (← read).source.types.size
      set {s with terms := s.terms.push (.pointer true sentinel)}
      return some (s.params.size + s.terms.size)
  | .fnPtr ps r => return some (← term (.function_type 0 (← ps.mapM ty) (← ty r)))
  | .metadataPtr i =>
      let .slice e ← srcTy i | throw "metadata pointer to non-slice"
      return some (← slice .Not e)
  | .aggregate kind ts =>
      unless ts.length == (Translate.layout kind).generics.parameter_count do
        throw "aggregate arity"
      let some i := (← get).layouts.idxOf? kind | throw "missing aggregate"
      let id := (← get).first - (← get).layouts.size + i
      return some (← term (.named id (args (← ts.mapM ty))))
  | .bound w .. => return some w
  | .implementation self evidence actual =>
      let fs := (← read).functions
      let some k := (Translate.implementations fs).idxOf? evidence
      | throw "missing trait implementation"
      let s ← get
      let id := traitBase fs s.first s.instances.length + k
      let mut inputs ← actual.mapM ty
      for method in evidence.methods do
        let f ← getAt fs method
        unless f.parameters == actual.length do
          throw "implementation argument count"
        let needed ← actualDrops s.needs method actual
        inputs := inputs ++ (← needed.mapM dropWitness)
      return some (← term (.impl id (args (inputs ++ [← ty self]))))
  | .slice _ | .layoutOf .. | .fnDef _ | .dropArgs .. | .checks .. => return none

def fresh (t : Nat) : M Nat := do
  let s ← get
  set {s with vars := s.vars.push t}
  return s.vars.size

def emit (st : Rattle.Typed.Statement) : M Unit :=
  modify fun s => {s with code := s.code.push st}

def assignTemp (t : Nat) (expr : Rattle.Typed.Rvalue) : M Nat := do
  let v ← fresh t
  emit (.assign v expr)
  return v

-- A parameter is passed by value. If its address is taken, move it
-- into a temporary stack variable at entry. Other slots can live there directly.
def address (i : LocalId) : M Unit := do
  if ((← get).stack.lookup i).isSome then return
  let t ← ty (← slotTy i)
  let v ← reg i
  let home ← if v < (← read).source.body.argumentCount then fresh t else pure v
  modify fun s => {s with stack := (i,home) :: s.stack}

-- Rattle can extract one field of a local. A further field selection, or
-- indexing an array in a field, needs an address. Reserve the enclosing
-- slot before emitting any assignment, including the move from a parameter.
def planNested (b : Miri.MIR.Body) : M Unit := do
  for i in [:b.locals.size] do
    if let .aggregate _ fields ← srcTy (← slotTy i) then
      for t in fields do
        match ← srcTy t with
        | .aggregate .. | .array .. | .metadataPtr .. => address i
        | .ref _ e => if (← srcTy e) matches .slice _ then address i
        | _ => pure ()

def variableOf (i : LocalId) : M Nat := do
  let _ ← slotTy i
  return ((← get).stack.lookup i).getD (← reg i)

def place (p : Place) : M Rattle.Typed.Place := do
  let mut path : Rattle.Typed.Place := .variable (← variableOf p.localId)
  let mut t ← slotTy p.localId
  let mut variant := none
  for step in p.projection do
    match step with
    | .Downcast _ tag => variant := some tag
    | .Field i fieldTy =>
        if let .aggregate (.adt _ arities) ts ← srcTy t then
          let tag := variant.getD 0
          let some n := arities[tag]? | throw "unknown variant"
          unless i < n
                  && (variant.isSome || arities.length == 1)
                  && ts[(arities.take tag).sum + i]? == some fieldTy do
            throw "inconsistent ADT projection"
        let i ←
          match ← srcTy t with
          | .aggregate (.frame _ n saved) ts => do
              if let some tag := variant then
                unless 3 ≤ tag && tag < 3 + saved && i == 0 do
                  throw "bad suspend projection"
                let index := n + 1 + (tag - 3)
                let some opt := ts[index]? | throw "missing saved local"
                let .aggregate .option [e] ← srcTy opt | throw "expected optional child"
                unless e == fieldTy do
                  throw "inconsistent saved local"
                path := .field path index (← ty opt)
                variant := some 1
                pure 0
              else
                unless i < n && ts[i + 1]? == some fieldTy do
                  throw "invalid future capture"
                pure (i + 1)
          | _ => pure i
        path ←
          match variant with
          | none => pure (.field path i (← ty fieldTy))
          | some tag => pure (.payload path tag i (← ty fieldTy))
        variant := none
        t := fieldTy
    | .Deref =>
        let inner ←
          match ← srcTy t with
          | .ref _ e | .raw _ e => pure e
          | _ => throw "expected a reference or raw pointer"
        -- Slice elements are addressed from the two-word reference itself.
        unless (← srcTy inner) matches .slice _ do
          path := .deref path (← ty inner)
        t := inner
    | .ConstantIndex offset minimum fromEnd =>
        let usize ← term (.scalar .usize)
        let (elem,index) ←
          match ← srcTy t with
          | .array e n => do
              unless MIR.validIndex offset minimum fromEnd (some n) do
                throw "invalid constant array index"
              let k := if fromEnd then n - offset else offset
              pure (e,← assignTemp usize (.operand (.constant usize k)))
          | .slice e => do
              unless MIR.validIndex offset minimum fromEnd none do
                throw "invalid constant slice index"
              let k := Rattle.Typed.Operand.constant usize offset
              if fromEnd then
                let n ← assignTemp usize (.read (.field path 1 usize))
                pure (e,← assignTemp usize (.binary (.sub .strict) (.move n) k))
              else
                pure (e,← assignTemp usize (.operand k))
          | _ => throw "expected array or slice"
        path := .element path index (← ty elem)
        t := elem
    | .Index i =>
        let .int .usize ← srcTy (← slotTy i) | throw "expected usize index"
        let e ←
          match ← srcTy t with
          | .array e _ | .slice e => pure e
          | _ => throw "unsupported index"
        let mut index ← variableOf i
        if ((← get).stack.lookup i).isSome then
          index ← assignTemp (← ty (← slotTy i)) (.read (.variable index))
        path := .element path index (← ty e)
        t := e
    | .OpaqueCast i | .UnwrapUnsafeBinder i =>
        unless i == t do
          throw "non-identity place adjustment"
    | _ => throw "unsupported projection"
  if variant.isSome then throw "downcast without a field"
  return path

def inLocal (p : Place) : M Bool := do
  return p.projection.isEmpty && ((← get).stack.lookup p.localId).isNone

def staticBase (crate : MIR.Crate) (first count caller : Nat) :=
  implBase first
  + count
  + (crate.toList.take caller).foldl (fun n f => n + f.promotions.size) 0

-- Rattle operands name variables. Preserve moves on projected places
-- with a take into a temporary, and copies with a read.
def operand (op : Operand) : M (Rattle.Typed.Operand × TyId) := do
  match op with
  | .Copy p | .Move p =>
      let t ← placeTy p
      let move := op matches .Move _
      if ← inLocal p then
        let v ← variableOf p.localId
        return (if move then .move v else .copy v,t)
      let q ← place p
      let v ← assignTemp (← ty t) (if move then .take q else .read q)
      return (.move v,t)
  | .Constant ⟨_,_,.Val (.Scalar (.Ptr (.Allocation i 0 true true))) t⟩ =>
      let s ← get
      let ctx ← read
      let data ← getAt ctx.source.promotions i
      let .ref .Not e ← srcTy t | throw "expected shared promoted reference"
      unless e == data.pointee do
        throw "promoted pointee type mismatch"
      let base := staticBase ctx.functions s.first s.instances.length s.caller
      let ptr ← assignTemp (← ty t) (.borrow_static (base + i))
      return (.move ptr,t)
  | .Constant ⟨_,_,.Val (.Slice i n) t⟩ =>
      let s ← get
      let ctx ← read
      let data ← getAt ctx.source.promotions i
      let .ref .Not r ← srcTy t | throw "expected shared slice"
      let .slice e ← srcTy r | throw "expected slice pointee"
      let .array a len ← srcTy data.pointee | throw "expected static array"
      unless n == len && e == a do
        throw "inconsistent slice literal"
      let base := staticBase ctx.functions s.first s.instances.length s.caller
      let ptr ← term (.reference .inferred .shared (← ty data.pointee))
      let address ← assignTemp ptr (.borrow_static (base + i))
      let pair ← assignTemp (← ty t) (.to_slice (.move address) (← term (.number n)))
      return (.move pair,t)
  | .Constant ⟨_,_,.Val (.Scalar (.Int bits _)) t⟩ =>
      return (.constant (← ty t) bits,t)
  | .Constant ⟨_,_,.Val .ZeroSized t⟩ =>
      if let .layoutOf align elem result ← srcTy t then
        let .int .usize ← srcTy result | throw "layout constant must be usize"
        let id := (← get).first + (if align then 16 else 15)
        let v ← fresh (← ty result)
        emit (.call v (.function id (args [← ty elem])) [])
        return (.move v,result)
      if let .aggregate .option [inner] ← srcTy t then
        let .aggregate .never [] ← srcTy inner | throw "expected Option<!>"
        let v ← assignTemp (← ty t) (.construct 0 [])
        return (.move v,t)
      let .unit ← srcTy t | throw "unsupported zero-sized constant"
      return (.constant (← ty t) 0,t)
  | .RuntimeChecks check =>
      let types := (← read).source.types
      let [enabled] :=
        types.toList.filterMap
          (fun t =>
            match t with
            | .checks ub contracts overflow =>
                some
                  (match check with
                    | .UbChecks => ub
                    | .ContractChecks => contracts
                    | .OverflowChecks => overflow)
            | _ => none)
      | throw "expected one set of runtime check flags"
      let some t := types.findIdx? (fun t => t matches .bool) | throw "missing bool type"
      return (.constant (← ty t) (if enabled then 1 else 0),t)
  | _ => throw "unsupported constant operand"

def write (p : Place) (make : Nat → Rattle.Typed.Statement) : M Unit := do
  if ← inLocal p then
    emit (make (← variableOf p.localId))
  else
    let v ← fresh (← ty (← placeTy p))
    emit (make v)
    let q ← place p
    -- rustc initializes the saved local before changing the frame tag.
    -- Construct the whole Some so no write uses an inactive payload.
    if let #[.Deref,.Downcast _ tag,.Field 0 _] := p.projection then
      if tag ≥ 3 then
        let .ref _ f ← srcTy (← slotTy p.localId) | throw "expected frame pointer"
        if (← srcTy f) matches .aggregate (.frame ..) _ then
          let .payload (field@(.field _ _ opt)) 1 0 _ := q | throw "bad saved local"
          let value ← assignTemp opt (.construct 1 [.move v])
          return ← emit (.write field (.move value))
    emit (.write q (.move v))

def callInto (p : Place) (target : Rattle.Typed.Callee) (xs : List Rattle.Typed.Operand)
    : M Unit :=
  write p fun v => .call v target xs

def invoke (p : Place) (id : Nat) (ts : List Nat) (xs : List Rattle.Typed.Operand)
    : M Unit :=
  callInto p (.function id (args ts)) xs

-- Rattle offsets are signed byte counts. Compute the count modulo the
-- target word size and keep the pointer (including provenance) intact.
def shiftPointer (ptr amount : Rattle.Typed.Operand) (out : Nat)
    (elem : Option TyId) (signed subtract : Bool)
    : M Nat := do
  let first := (← get).first
  let usize ← term (.scalar .usize)
  let isize ← term (.scalar .isize)
  let mut bytes := amount
  if signed then
    let n ← fresh usize
    emit (.call n (.function (first + 3) (args [isize,usize])) [bytes])
    bytes := .move n
  if let some e := elem then
    let size ← fresh usize
    emit (.call size (.function (first + 15) (args [← ty e])) [])
    bytes := .move (← assignTemp usize (.binary (.mul .wrapping) bytes (.move size)))
  if subtract then
    bytes :=
      .move (← assignTemp usize (.binary (.sub .wrapping) (.constant usize 0) bytes))
  let displacement ← fresh isize
  emit (.call displacement (.function (first + 3) (args [usize,isize])) [bytes])
  let v ← fresh out
  emit (.call v (.function (first + 21) (args [])) [ptr,.move displacement])
  return v

-- A slice pattern can bind an empty tail exactly one past the end. An
-- element projection would check index < len even when no element is read.
def subslice (p q : Place) (dest lo hi : Nat) (fromEnd : Bool)
    (mode : Rattle.Typed.Access)
    : M Unit := do
  let base := {q with projection := q.projection.pop}
  let .ref _ result ← srcTy dest | throw "expected reference to subslice"
  let path ← place base
  let usize ← term (.scalar .usize)
  let count := fun n => Rattle.Typed.Operand.constant usize n
  match ← srcTy (← placeTy base), ← srcTy result with
  | .slice t, .slice e =>
      unless fromEnd && t == e do
        throw "invalid slice pattern"
      let ptr ← term (.reference .inferred mode (← ty e))
      let start ← assignTemp ptr (.read (.field path 0 ptr))
      let n ← assignTemp usize (.read (.field path 1 usize))
      let len ← assignTemp usize (.binary (.sub .strict) (.move n) (count (lo + hi)))
      let data ← shiftPointer (.move start) (count lo) ptr (some e) false false
      write p fun v => .assign v (.construct 0 [.move data,.move len])
  | .array t n, .array e m =>
      unless !fromEnd && t == e && lo ≤ hi && hi ≤ n && m == hi - lo do
        throw "invalid array pattern"
      let ptr ← term (.reference .inferred mode (← ty (← placeTy base)))
      let start ← assignTemp ptr (.borrow mode path)
      let data ← shiftPointer (.move start) (count lo) (← ty dest) (some e) false false
      write p fun v => .assign v (.operand (.move data))
  | _, _ => throw "incompatible subslice types"

def assign (p : Place) (rv : Rvalue) : M Unit := do
  let dest ← placeTy p
  let result ← ty dest
  let first := (← get).first
  let put := fun (value : Rattle.Typed.Rvalue) => write p fun v => .assign v value
  match rv with
  | .Use op _ => put (.operand (← operand op).1)
  | .CopyForDeref q => put (.operand (← operand (.Copy q)).1)
  | .Repeat op count =>
      -- The wire uses evaluated usize literals for repeat counts.
      let .array e n ← srcTy dest | throw "expected array destination"
      unless count == n do
        throw "repeat length mismatch"
      let (value,t) ← operand op
      unless (← ty e) == (← ty t) do
        throw "repeat element type"
      put (.repeat value (← term (.number n)))
  | .Ref _ kind q =>
      let access : Rattle.Typed.Access ←
        match kind with
        | .Shared => pure .shared
        | .Mut _ => pure .unique
        | _ => throw "unsupported borrow"
      if let some (.Subslice lo hi fromEnd) := q.projection.back? then
        return ← subslice p q dest lo hi fromEnd access
      if (← srcTy (← placeTy q)) matches .slice _ then
        put (.reborrow (← place q))
      else
        put (.borrow access (← place q))
  | .RawPtr .FakeForPtrMetadata q =>
      let .slice _ ← srcTy (← placeTy q) | throw "expected slice metadata"
      -- Rebuild the pair at the metadata pointer's shared slice type.
      put (.reborrow (← place q))
  | .RawPtr _ q =>
      let .raw _ e ← srcTy dest | throw "expected a thin raw pointer"
      unless e == (← placeTy q) do
        throw "raw pointer pointee mismatch"
      put (.address (← place q))
  | .UnaryOp .Not x => put (.unary .not (← operand x).1)
  | .UnaryOp .Neg x =>
      let (a,t) ← operand x
      if (← srcTy t) matches .float _ then
        put (.unary .neg a)
      else
        put (.binary (.sub .wrapping) (.constant result 0) a)
  | .UnaryOp .PtrMetadata x =>
      let (arg,t) ← operand x
      Translate.checkSlice t
      let v ← assignTemp (← ty t) (.operand arg)
      put (.read (.field (.variable v) 1 result))
  | .BinaryOp op x y =>
      let (a,t) ← operand x
      let (b,u) ← operand y
      if let .float fmt ← srcTy t then
        let .float other ← srcTy u | throw "expected float"
        unless fmt == other do
          throw "mismatched float operands"
        let floatOp : Rattle.Language.BinaryOp ←
          match op with
          | .Add => pure (.add .any_nan)
          | .Sub => pure (.sub .any_nan)
          | .Mul => pure (.mul .any_nan)
          | .Div => pure (.div .any_nan)
          | .Rem => pure (.rem .any_nan)
          | .Eq | .Ne | .Lt | .Gt | .Le | .Ge => Translate.binary op
          | _ => throw "invalid float operator"
        return ← put (.binary floatOp a b)
      match op with
      | .AddWithOverflow | .SubWithOverflow | .MulWithOverflow =>
          let n :=
            match op with
            | .AddWithOverflow => 0
            | .SubWithOverflow => 1
            | _ => 2
          invoke p (first + n) [← ty t,result] [a,b]
      | _ => put (.binary (← Translate.binary op) a b)
  | .Cast (.PointerCoercion (.ReifyFnPointer .Safe) _)
      (.Constant ⟨_,_,.Val .ZeroSized t⟩) _ =>
      let .fnDef (.direct id ts) ← srcTy t | throw "expected function item"
      let .fnPtr ps _ ← srcTy dest | throw "expected function pointer"
      let f ← getAt (← read).functions id
      unless f.parameters == ts.length
              && f.body.argumentCount == ps.length
              && (← getAt (← get).needs id).isEmpty do
        throw "unsupported function pointer signature"
      put (.to_pointer (.function id (args (← ts.mapM ty))))
  | .Cast .BoxDerefTransmute (.Copy ⟨i,#[.Field 0 _]⟩) _ =>
      -- rustc projects Unique<T> from Box<T>. Both carry the same pointer.
      let .boxed e ← srcTy (← slotTy i) | throw "expected a Box"
      let .raw _ t ← srcTy dest | throw "expected a Box data pointer"
      unless e == t do
        throw "Box payload mismatch"
      put (.operand (← operand (.Copy ⟨i,#[]⟩)).1)
  | .Cast .Subtype x _
  | .WrapUnsafeBinder x _
  | .Cast (.PointerCoercion .UnsafeFnPointer _) x _ =>
      let (a,t) ← operand x
      unless (← ty t) == result do
        throw "non-identity type adjustment"
      put (.operand a)
  | .Cast (.PointerCoercion .ArrayToPointer _) x _ =>
      let (a,t) ← operand x
      let .raw _ array ← srcTy t | throw "expected pointer to array"
      let .array e _ ← srcTy array | throw "expected array"
      let .raw _ d ← srcTy dest | throw "expected pointer to element"
      unless e == d do
        throw "array pointer element mismatch"
      put (.operand a)
  | .Cast .PtrToPtr x _ | .Cast (.PointerCoercion .MutToConstPointer _) x _ =>
      let (a,t) ← operand x
      unless ((← srcTy t) matches .raw ..) && ((← srcTy dest) matches .raw ..) do
        throw "expected a thin pointer cast"
      put (.operand a)
  | .Cast .Transmute x _ =>
      -- The compiler reads the address for null and alignment checks.
      -- This operation must not expose the allocation's provenance.
      let (a,t) ← operand x
      match ← srcTy t, ← srcTy dest with
      | .raw .., .int .usize => invoke p (first + 12) [] [a]
      | .ref .Mut e, .raw .Mut d | .raw .Mut e, .ref .Mut d =>
          -- rustc wraps the opaque task context in NonNull.
          unless e == d && ((← srcTy e) matches .taskContext) do
            throw "unsupported context cast"
          put (.operand a)
      | _, _ => invoke p (first + 26) [← ty t,result] [a]
  | .Cast .PointerExposeProvenance x _ =>
      let (a,t) ← operand x
      let .raw .. ← srcTy t | throw "expected raw pointer"
      let .int .usize ← srcTy dest | throw "expected usize"
      put (.cast a)
  | .Cast .PointerWithExposedProvenance x _ =>
      let (a,t) ← operand x
      let .int .usize ← srcTy t | throw "expected usize"
      let .raw .. ← srcTy dest | throw "expected raw pointer"
      let v ← assignTemp (← ty t) (.operand a)
      put (.cast (.move v))
  | .Cast .FloatToInt x _ =>
      let (a,t) ← operand x
      let .float _ ← srcTy t | throw "expected float"
      let .int _ ← srcTy dest | throw "expected integer"
      invoke p (first + 17) [← ty t,result] [a]
  | .Cast .IntToFloat x _ =>
      let (a,t) ← operand x
      let .int _ ← srcTy t | throw "expected integer"
      let .float _ ← srcTy dest | throw "expected float"
      invoke p (first + 18) [← ty t,result] [a]
  | .Cast .FloatToFloat x _ =>
      let (a,t) ← operand x
      let .float src ← srcTy t | throw "expected float"
      let .float dst ← srcTy dest | throw "expected float"
      if src == dst then return ← put (.operand a)
      -- A strict cast to float faults on NaN. Round into maybe_nan first,
      -- then select the result bits once, at the point of the cast.
      let intermediate ← term (.scalar (.maybe_nan dst))
      let v ← fresh intermediate
      emit (.call v (.function (first + 18) (args [← ty t,intermediate])) [a])
      invoke p (first + 19) [intermediate] [.move v]
  | .Cast .IntToInt x _ =>
      let (a,t) ← operand x
      invoke p (first + 3) [← ty t,result] [a]
  | .Cast (.PointerCoercion .Unsize _) x _ =>
      let (a,t) ← operand x
      let n ← Translate.unsizeLength t dest
      put (.to_slice a (← term (.number n)))
  | .Discriminant q =>
      let t ← term (.scalar (.int .u32))
      if let .aggregate (.frame ..) _ ← srcTy (← placeTy q) then
        unless result == t do
          throw "invalid future discriminant"
        put (.read (.field (← place q) 0 t))
      else
        let v ← assignTemp t (.variant_of (← place q))
        invoke p (first + 3) [t,result] [.move v]
  | .Aggregate kind xs =>
      let tag ← Translate.aggregateTag dest kind xs.size
      let values ← xs.toList.mapM operand
      if let .aggregate (.adt _ arities) ts ← srcTy dest then
        let fields := (ts.drop (arities.take tag).sum).take values.length
        unless values.map Prod.snd == fields do
          throw "inconsistent ADT fields"
      if let .aggregate (.frame _ n _) (state :: fields) ← srcTy dest then
        unless (kind matches .Coroutine ..)
                && ((← srcTy state) matches .int .u32)
                && values.map Prod.snd == fields.take n do
          throw "invalid future constructor"
        let mut slots := #[]
        for field in fields.drop n do
          let .aggregate .option [_] ← srcTy field | throw "expected child slot"
          let v ← assignTemp (← ty field) (.construct 0 [])
          slots := slots.push (Rattle.Typed.Operand.move v)
        put
          (.construct 0 (.constant (← ty state) 0 :: values.map Prod.fst ++ slots.toList))
      else
        put (.construct tag (values.map Prod.fst))
  | _ => throw "unsupported rvalue"

-- Instantiate each callee witness in the caller's parameter space.
-- A concrete instantiation needs an actual implementation of its glue.
def destructorArgs {σ : Type} (t id : Nat) : WithContext σ (List TyId) := do
  let f ← getAt (← read).functions id
  let actual :=
    ((← read).source.types.findSome?
      fun item =>
        match item with
        | .dropArgs owner ts => if owner == t then some ts else none
        | _ => none).getD
      []
  unless actual.length == f.parameters do
    throw "wrong destructor substitution"
  return actual

-- Follow ownership edges once per type. Box payloads use ordinary
-- glue functions, so a recursive edge adds a call rather than unrolling
-- the layout. Only reachable payloads need methods or type witnesses.
def requirements (needs : Array (List Nat)) (prev : List Nat)
    : WithContext Unit (List Nat × List TyId) := do
  let f := (← read).source.calls
  let mut pending := []
  let mut instances := []
  for b in f.body.basicBlocks do
    match b.terminator.kind with
    | .Drop p _ _ _ none => pending := pending ++ [← placeTy p]
    | .Call (.Constant ⟨_,_,.Val .ZeroSized t⟩) .. =>
        if let .fnDef (.direct id ts) ← srcTy t then
          for t in ← actualDrops needs id ts do
            pending := pending ++ [t]
            unless (← srcTy t) matches .param _ do
              instances := instances ++ [t]
    | _ => pure ()
  -- A call through evidence can invoke any method, even if the caller
  -- only forwards the witness. Close over the same drops as direct calls.
  for t in f.types do
    if let .implementation _ evidence actual := t then
      for method in evidence.methods do
        for a in ← actualDrops needs method actual do
          pending := pending ++ [a]
          unless (← srcTy a) matches .param _ do
            instances := instances ++ [a]
  let mut needed := prev
  let mut visited := []
  for _ in [:f.types.size] do
    let t :: rest := pending | break
    visited := t :: visited
    let mut children := []
    match ← srcTy t with
    | .param i =>
        unless i < f.parameters do
          throw "invalid drop parameter"
        unless needed.contains i do
          needed := needed ++ [i]
    | .boxed e =>
        unless (← srcTy e) matches .bool | .int _ | .float _ do
          instances := instances ++ [e]
          children := [e]
    | .array _ 0 | .aggregate .sliceRef _ => pure ()
    | .array e _ => children := [e]
    | .aggregate kind fields =>
        children := fields
        if let some id := Translate.destructor (← read).functions kind then
          for a in ← actualDrops needs id (← destructorArgs t id) do
            children := a :: children
            unless (← srcTy a) matches .param _ do
              instances := instances ++ [a]
    | .slice _
    | .layoutOf ..
    | .checks ..
    | .fnDef _
    | .dropArgs ..
    | .bound ..
    | .implementation .. =>
        throw "unsupported drop type"
    | _ => pure ()
    pending := (children ++ rest).eraseDups.filter (fun i => !visited.contains i)
  unless pending.isEmpty do
    throw "invalid drop type graph"
  return (needed,instances.eraseDups)

-- Solve all signatures before lowering calls. Each changing round adds
-- at least one (function, parameter) pair, including on recursive edges.
def signatures (crate : MIR.Crate)
    : Except String (Array (List Nat) × List (Nat × TyId)) := do
  let mut needs := Array.replicate crate.size []
  unless crate.any
          (fun f =>
            f.body.basicBlocks.any (fun b => b.terminator.kind matches .Drop ..)) do
    return (needs,[])
  let bound := crate.foldl (fun n f => n + f.parameters) 0
  for _ in [:bound + 1] do
    let mut next := #[]
    let mut instances := #[]
    for f in crate, previous in needs, caller in [:crate.size] do
      let ((req,keys),_) ←
        (((requirements needs previous).run ⟨f,crate⟩).run ()).mapError
          (fun msg => s!"{f.name}: {msg}")
      next := next.push req
      for t in keys do
        instances := instances.push (caller,t)
    if next == needs then return (needs,instances.toList)
    needs := next
  throw "inconsistent drop requirements"

def outcomeTy (t : Nat) : M Nat := do
  let s ← get
  let some i := s.layouts.idxOf? .option | throw "missing unwind result layout"
  term (.named (s.first - s.layouts.size + i) (args [t]))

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
    (.call dest (.function (Translate.workerBase (← read).functions + index) (args ts))
      xs)
  return some dest

-- Boxes use Rattle page mappings. Allocate one byte for a zero-sized
-- value to give it a non-null address without a special pointer value.
def mappingSize (e size : Nat) : M (List Rattle.Typed.Statement) := do
  let op :=
    Rattle.Typed.Statement.call size (.function ((← get).first + 15) (args [← ty e])) []
  if (← srcTy e) matches .bool | .int _ | .float _ then return [op]
  let usize ← term (.scalar .usize)
  let empty ← fresh (← term (.scalar .bool))
  return [
    op,
    .assign empty (.binary .eq (.copy size) (.constant usize 0)),
    .branch (.move empty) (seq [.assign size (.operand (.constant usize 1))]) .skip
  ]

def newBox (p : Place) (e : TyId) (x : Rattle.Typed.Operand) : M Unit := do
  let t ← placeTy p
  let .boxed inner ← srcTy t | throw "expected Box destination"
  unless inner == e do
    throw "Box element mismatch"
  let first := (← get).first
  let size ← fresh (← term (.scalar .usize))
  for st in ← mappingSize e size do
    emit st
  let ptr ← fresh (← ty t)
  emit (.call ptr (.function (first + 13) (args [])) [.move size])
  let usize ← term (.scalar .usize)
  let addr ← fresh usize
  emit (.call addr (.function (first + 12) (args [])) [.copy ptr])
  let null ←
    assignTemp (← term (.scalar .bool)) (.binary .eq (.move addr) (.constant usize 0))
  emit (.branch (.move null) (seq [.abort]) .skip)
  emit (.write (.deref (.variable ptr) (← ty e)) x)
  write p fun v => .assign v (.operand (.move ptr))

def freeBox (e : TyId) (x : Rattle.Typed.Operand) : M (List Rattle.Typed.Statement) := do
  let first := (← get).first
  let size ← fresh (← term (.scalar .usize))
  let unit ← fresh (← term (.scalar .unit))
  return (← mappingSize e size)
  ++ [.call unit (.function (first + 14) (args [])) [x,.move size]]

def pointerMethod (p : Place) (method : String) (ops : List (Rattle.Typed.Operand × TyId))
    : M Unit := do
  let (ptr,t) :: rest := ops | throw "missing pointer receiver"
  let first := (← get).first
  let dest ← placeTy p
  let put := fun (v : Rattle.Typed.Rvalue) => write p fun x => .assign x v
  if method == "as_ptr" || method == "as_mut_ptr" then
    let .ref kind s ← srcTy t | throw "expected slice reference"
    let .slice e ← srcTy s | throw "expected slice"
    let .raw _ u ← srcTy dest | throw "expected pointer"
    unless rest.isEmpty && e == u && (method == "as_ptr" || (kind matches .Mut)) do
      throw "invalid slice pointer"
    let pair ← assignTemp (← ty t) (.operand ptr)
    put (.read (.field (.variable pair) 0 (← ty dest)))
    return
  let .raw _ e ← srcTy t | throw "expected thin pointer"
  match method,rest with
  | "cast",[] | "cast_const",[] | "cast_mut",[] =>
      let .raw .. ← srcTy dest | throw "expected pointer"
      put (.operand ptr)
  | "addr",[] => invoke p (first + 12) [] [ptr]
  | "with_addr",[(n,_)] => invoke p (first + 22) [] [ptr,n]
  | "is_null",[] =>
      let usize ← term (.scalar .usize)
      let addr ← fresh usize
      emit (.call addr (.function (first + 12) (args [])) [ptr])
      put (.binary .eq (.move addr) (.constant usize 0))
  | _, [(n,u)] =>
      let bytes := method.startsWith "wrapping_byte_" || method.startsWith "byte_"
      unless [
                "add",
                "sub",
                "offset",
                "byte_add",
                "byte_sub",
                "byte_offset",
                "wrapping_add",
                "wrapping_sub",
                "wrapping_offset",
                "wrapping_byte_add",
                "wrapping_byte_sub",
                "wrapping_byte_offset"
              ].contains
              method do
        throw s!"unsupported pointer method {method}"
      let signed := method.endsWith "offset"
      let .int k ← srcTy u | throw "expected integer offset"
      unless dest == t && (if signed then k == .isize else k == .usize) do
        throw "wrong pointer offset signature"
      let v ←
        shiftPointer ptr n (← ty dest) (if bytes then none else some e) signed
          (method.endsWith "sub")
      put (.operand (.move v))
  | _,_ => throw s!"unsupported pointer method {method}"

-- The bulk operations use a byte count and destination-first order.
-- Rust supplies a count in elements. Keep layout evaluation polymorphic
-- and retain the distinction between overlapping and disjoint copies.
abbrev Argument := Rattle.Typed.Operand × TyId

def bulk (op : String) (xs : List Argument) : M Nat := do
  let [a,b,(count,n)] := xs | throw "bulk operation arity"
  let .int .usize ← srcTy n | throw "expected element count"
  let fill := op == "write_bytes"
  let (dst,src) := if fill || op.startsWith "copy_from" then (a,b) else (b,a)
  let .raw .Mut e ← srcTy dst.2 | throw "expected writable destination"
  if fill then
    let .int .u8 ← srcTy src.2 | throw "expected fill byte"
  else
    let .raw _ t ← srcTy src.2 | throw "expected copy source"
    unless e == t do
      throw "copy element mismatch"
  let first := (← get).first
  let size ← fresh (← ty n)
  emit (.call size (.function (first + 15) (args [← ty e])) [])
  let bytes ← assignTemp (← ty n) (.binary (.mul .strict) count (.move size))
  let item := if fill then 25 else if op.endsWith "nonoverlapping" then 24 else 23
  let result ← fresh (← term (.scalar .unit))
  emit (.call result (.function (first + item) (args [])) [dst.1,src.1,.move bytes])
  return result

def assumeTrue (arg : Argument) : M Unit := do
  let .bool ← srcTy arg.2 | throw "expected boolean assumption"
  emit (.branch arg.1 .skip (seq [.unreachable]))

-- Materialize operands before mutating either location. For replace and
-- swap the old values are transferred without running any destructor.
def memory (p : Place) (op : String) (xs : List Argument) : M Unit := do
  let dest ← placeTy p
  let unit := do
    let .unit ← srcTy dest | throw "expected unit result"
    let u ← ty dest
    write p fun v => .assign v (.operand (.constant u 0))
  if [
        "copy",
        "copy_nonoverlapping",
        "write_bytes",
        "copy_to",
        "copy_from",
        "copy_to_nonoverlapping",
        "copy_from_nonoverlapping"
      ].contains
      op then
    let .unit ← srcTy dest | throw "expected unit result"
    let result ← bulk op xs
    return ← write p fun v => .assign v (.operand (.move result))
  let (a,t) :: rest := xs | throw "missing memory operand"
  if op == "assume" || op == "mem_forget" then
    unless rest.isEmpty do
      throw "unexpected extra operand"
    if op == "assume" then
      assumeTrue (a,t)
    else
      let _ ← assignTemp (← ty t) (.operand a)
    return ← unit
  let pointee :=
    fun u => do
      match ← srcTy u with
      | .ref .Mut e =>
          if op.startsWith "mem_" then pure e else throw "expected raw pointer"
      | .raw k e =>
          unless !op.startsWith "mem_" && (op == "read" || (k matches .Mut)) do
            throw "expected writable pointer"
          pure e
      | _ => throw "expected pointer"
  let e ← pointee t
  let typ ← ty e
  let ptr ← assignTemp (← ty t) (.operand a)
  let lhs := Rattle.Typed.Place.deref (.variable ptr) typ
  match op,rest with
  | "read",[] =>
      unless dest == e do
        throw "read type mismatch"
      write p fun v => .assign v (.read lhs)
  | "write",[(b,u)] =>
      unless u == e do
        throw "write type mismatch"
      emit (.write lhs b)
      unit
  | "mem_replace",[(b,u)] | "replace",[(b,u)] =>
      unless dest == e && u == e do
        throw "replace type mismatch"
      let value ← assignTemp typ (.operand b)
      let old ← assignTemp typ (.read lhs)
      emit (.write lhs (.move value))
      write p fun v => .assign v (.operand (.move old))
  | "mem_swap",[(b,u)] | "swap",[(b,u)] =>
      unless (← pointee u) == e do
        throw "swap type mismatch"
      let other ← assignTemp (← ty u) (.operand b)
      let rhs := Rattle.Typed.Place.deref (.variable other) typ
      let x ← assignTemp typ (.read lhs)
      let y ← assignTemp typ (.read rhs)
      emit (.write lhs (.move y))
      emit (.write rhs (.move x))
      unit
  | _,_ => throw "invalid memory operation"

def floatMethod (p : Place) (method : String) (t : TyId) (fmt : Rattle.Ieee.Format)
    (xs : List Rattle.Typed.Operand)
    : M Unit := do
  let put := fun (v : Rattle.Typed.Rvalue) => write p fun x => .assign x v
  let f ← ty t
  match method,xs with
  | "to_bits", [a] | "from_bits", [a] =>
      let bits ← term (.scalar (.int (Rattle.Language.bits_type fmt)))
      invoke p ((← get).first + 20) (if method == "to_bits" then [f,bits] else [bits,f])
        [a]
  | "is_nan", [a] => put (.unary .is_nan a)
  | "is_finite", [a] | "is_infinite", [a] =>
      let v ← assignTemp f (.unary (.abs .strict) a)
      let inf := Rattle.Ieee.to_bits fmt (.inf false)
      put
        (.binary (if method == "is_finite" then .lt else .eq) (.move v) (.constant f inf))
  | "abs", [a] => put (.unary (.abs .strict) a)
  | "sqrt", [a] => put (.unary (.sqrt .any_nan) a)
  | "min", [a,b] => put (.binary (.min .any_nan) a b)
  | "max", [a,b] => put (.binary (.max .any_nan) a b)
  | "copysign", [a,b] => put (.binary .copy_sign a b)
  | _, [a] =>
      let way : Rattle.Ieee.Rounding ←
        match method with
        | "floor" => pure .toward_negative
        | "ceil" => pure .toward_positive
        | "trunc" => pure .toward_zero
        | "round" => pure .ties_away
        | "round_ties_even" => pure .ties_even
        | _ => throw s!"unsupported float method {method}"
      put (.unary (.to_whole .any_nan way) a)
  | _, _ => throw s!"unsupported float method {method}"

def numeric (p : Place) (method : String) (t : TyId) (xs : List Rattle.Typed.Operand)
    : M Unit := do
  if let .float fmt ← srcTy t then return ← floatMethod p method t fmt xs
  let .int _ ← srcTy t | throw "integer receiver required"
  let put := fun (v : Rattle.Typed.Rvalue) => write p fun x => .assign x v
  match xs with
  | [a,b] =>
      if let some k :=
          ["overflowing_add","overflowing_sub","overflowing_mul"].idxOf? method then
        let dst ← placeTy p
        let .aggregate (.tuple 2) [v,bit] ← srcTy dst | throw "expected overflow result"
        unless v == t && ((← srcTy bit) matches .bool) do
          throw "invalid overflow pair"
        return ← invoke p ((← get).first + k) [← ty t,← ty dst] [a,b]
      let op : Rattle.Language.BinaryOp ←
        match method with
        | "wrapping_add" => pure (.add .wrapping)
        | "wrapping_sub" => pure (.sub .wrapping)
        | "wrapping_mul" => pure (.mul .wrapping)
        | "wrapping_shl" => pure (.shl .wrapping)
        | "wrapping_shr" => pure (.shr .wrapping)
        | "saturating_add" => pure (.add .saturating)
        | "saturating_sub" => pure (.sub .saturating)
        | "saturating_mul" => pure (.mul .saturating)
        | _ => throw s!"unsupported integer method {method}"
      put (.binary op a b)
  | [a] =>
      let op : Rattle.Language.UnaryOp ←
        match method with
        | "swap_bytes" => pure .swap_bytes
        | "reverse_bits" => pure .reverse_bits
        | "leading_zeros" => pure .leading_zeros
        | "trailing_zeros" => pure .trailing_zeros
        | "count_ones" => pure .count_ones
        | _ => throw s!"unsupported integer method {method}"
      if t == (← placeTy p) then
        put (.unary op a)
      else
        let n ← assignTemp (← ty t) (.unary op a)
        put (.cast (.move n))
  | _ => throw "integer method arity"

-- ControlFlow<Residual,Output> has the same two singleton variants
-- as Result<Output,Residual>. Only the selected payload is evaluated.
def tryBranch (p : Place) (arg : Argument) : M Unit := do
  let dest ← placeTy p
  let .aggregate .result [out,residual] ← srcTy dest | throw "expected ControlFlow"
  let x ← assignTemp (← ty arg.2) (.operand arg.1)
  let flow ← fresh (← ty dest)
  let value ← fresh (← ty out)
  let stop ← fresh (← ty residual)
  let (tag,makeStop) ←
    match ← srcTy arg.2, ← srcTy residual with
    | .aggregate .option [t], .aggregate .option [never] => do
        unless t == out && ((← srcTy never) matches .aggregate .never []) do
          throw "incorrect Option residual"
        pure (1,[Rattle.Typed.Statement.assign stop (.construct 0 [])])
    | .aggregate .result [t,e], .aggregate .result [never,err] => do
        unless t == out && e == err && ((← srcTy never) matches .aggregate .never []) do
          throw "incorrect Result residual"
        let error ← fresh (← ty e)
        pure
          (
            0,[
              .assign error (.take (.payload (.variable x) 1 0 (← ty e))),
              .assign stop (.construct 1 [.move error])
            ]
          )
    | _,_ => throw "unsupported Try implementation"
  let yes :=
    seq
      [
        .assign value (.take (.payload (.variable x) tag 0 (← ty out))),
        .assign flow (.construct 0 [.move value])
      ]
  let no := seq (makeStop ++ [.assign flow (.construct 1 [.move stop])])
  emit (.switch (.variable x) (arms [(tag,yes),(1 - tag,no)] (seq [.unreachable])))
  write p fun v => .assign v (.operand (.move flow))

def fromResidual (p : Place) (arg : Argument) : M Unit := do
  let x ← assignTemp (← ty arg.2) (.operand arg.1)
  match ← srcTy arg.2, ← srcTy (← placeTy p) with
  | .aggregate .option [never], .aggregate .option [_] =>
      let .aggregate .never [] ← srcTy never | throw "expected Option<!>"
      write p fun v => .assign v (.construct 0 [])
  | .aggregate .result [never,e], .aggregate .result [_,err] =>
      let .aggregate .never [] ← srcTy never | throw "expected Result<!, E>"
      let value ← assignTemp (← ty e) (.take (.payload (.variable x) 1 0 (← ty e)))
      let error ←
        if e == err then
          pure value
        else do
          -- rustc has selected a lossless From implementation. Other
          -- conversions need their own linked body and unwind edge.
          let .int _ ← srcTy e | throw "unsupported residual conversion"
          let .int _ ← srcTy err | throw "unsupported residual conversion"
          assignTemp (← ty err) (.cast (.move value))
      write p fun v => .assign v (.construct 1 [.move error])
  | _,_ => throw "unsupported FromResidual implementation"

def call (p : Place) (fn : Operand) (actual : Array SpannedOperand) (recover : Bool)
    : M (Option Nat) := do
  unless fn matches .Constant _ do
    if recover then throw "indirect call requires an unwind contract"
    let (a,t) ← operand fn
    let .fnPtr ps ret ← srcTy t | throw "expected function pointer"
    unless ps.length == actual.size && ret == (← placeTy p) do
      throw "indirect signature mismatch"
    let callee ← assignTemp (← ty t) (.operand a)
    let xs ← actual.toList.mapM fun arg => do return (← operand arg.operand).1
    callInto p (.indirect callee) xs
    return none
  let .Constant ⟨_,_,.Val .ZeroSized index⟩ := fn | throw "expected direct call"
  let .fnDef target ← srcTy index | throw "expected a function item"
  let operands ← actual.toList.mapM fun a => operand a.operand
  let xs := operands.map Prod.fst
  let fs := (← read).functions
  match target with
  | .direct id ts =>
      let f ← getAt fs id
      unless f.parameters == ts.length && f.body.argumentCount == xs.length do
        throw "wrong call arity"
      let ws ← (← actualDrops (← get).needs id ts).mapM dropWitness
      return ← directCall p id ((← ts.mapM ty) ++ ws) xs recover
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
  | .boxDrop e =>
      let [(a,t)] := operands | throw "drop arity"
      let .boxed inner ← srcTy t | throw "expected Box argument"
      unless inner == e && ((← srcTy e) matches .bool | .int _ | .float _) do
        throw "drop payload"
      for st in ← freeBox e a do
        emit st
      let u ← term (.scalar .unit)
      write p fun v => .assign v (.operand (.constant u 0))
  | .strLen | .strBytes =>
      let [(a,t)] := operands | throw "expected one string"
      let .ref .Not r ← srcTy t | throw "expected shared reference"
      let .slice e ← srcTy r | throw "expected string slice"
      let .int .u8 ← srcTy e | throw "expected byte data"
      if target matches .strLen then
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
  | .pointerMethod method => pointerMethod p method operands
  | .numeric method t => numeric p method t xs
  | .panic _ => throw "panic must diverge"
  | .method w trait slot =>
      unless w < (← read).source.parameters do
        throw "missing witness"
      if recover then
        -- Linked witnesses pair each ordinary entry with a panic-reporting
        -- entry in the second half of the method table.
        let some n :=
          ((← read).source.types.findSome?
            fun t =>
              match t with
              | .bound i _ key n =>
                  if w == i && key == trait && slot < n then some n else none
              | _ => none)
        | throw "method requires an unwind contract"
        let dest ← fresh (← outcomeTy (← ty (← placeTy p)))
        emit (.call dest (.method w trait (n + slot) (args [])) xs)
        return some dest
      callInto p (.method w trait slot (args [])) xs
  | .closure id =>
      let f ← getAt fs id
      let [(receiver,_),(tuple,t)] := operands | throw "closure arguments"
      let fields ←
        match ← srcTy t with
        | .aggregate (.tuple _) fields => pure fields
        | .unit => pure []
        | _ => throw "expected tuple"
      unless f.parameters == 0
              && f.body.argumentCount == fields.length + 1
              && (← getAt (← get).needs id).isEmpty do
        throw "unsupported closure signature"
      let v ← assignTemp (← ty t) (.operand tuple)
      let unpacked ←
        fields.zipIdx.mapM
          fun (field,i) => do
            let t ← ty field
            let a ← assignTemp t (.take (.field (.variable v) i t))
            pure (Rattle.Typed.Operand.move a)
      return ← directCall p id [] (receiver :: unpacked) recover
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
      let [(arg,t)] := operands | throw "expected range"
      let .aggregate .range _ ← srcTy t | throw "unsupported iterator"
      write p fun v => .assign v (.operand arg)
  | .intFrom .. =>
      let [arg] := xs | throw "expected one integer"
      write p fun v => .assign v (.cast arg)
  return none

def jump (bb : Nat) (unwinding : Bool := false) : M Rattle.Typed.Statement := do
  let cleanup := unwinding || (← get).cleanup
  if let .error msg := Translate.edge (← read).source.body bb cleanup then throw msg
  if (← get).pc.isNone then
    let t ← term (.scalar (.int .u32))
    let v ← fresh t
    modify fun s => {s with pc := some (v,t)}
  let some (v,t) := (← get).pc | throw "missing dispatch variable"
  return .assign v (.operand (.constant t bb))

-- Structural glue can also be required without a generic parameter.
def needsDrop : Nat → TyId → M Bool
  | 0,_ => throw "recursive drop type"
  | fuel + 1,t => do
      match ← srcTy t with
      | .param _ | .boxed _ => return true
      | .array _ 0 | .aggregate .sliceRef _ => return false
      | .array e _ => needsDrop fuel e
      | .aggregate kind ts =>
          if (Translate.destructor (← read).functions kind).isSome then return true
          ts.anyM (needsDrop fuel)
      | _ => return false

-- A second panic while destroying fields aborts immediately. The first
-- is propagated only after the remaining fields and storage are released.
def rememberPanic (flag : Nat) : M Rattle.Typed.Body := do
  let bit ← term (.scalar .bool)
  return seq
    [.branch (.copy flag) (seq [.abort])
      (seq [.assign flag (.operand (.constant bit 1))])]

def userDrop (failed : Option Nat) (kind : MIR.Aggregate) (t : TyId)
    (p : Rattle.Typed.Place)
    : M (List Rattle.Typed.Statement) := do
  let fs := (← read).functions
  let some id := Translate.destructor fs kind | return []
  let f ← getAt fs id
  let .ref .Mut self ← getAt f.types (← getAt f.body.locals 1)
  | throw "expected &mut self"
  let .aggregate k _ ← getAt f.types self | throw "expected nominal self"
  let .unit ← getAt f.types (← getAt f.body.locals 0) | throw "drop must return unit"
  unless f.body.argumentCount == 1 && kind == k do
    throw "invalid destructor signature"
  let ts ← destructorArgs t id
  let ws ← (← actualDrops (← get).needs id ts).mapM dropWitness
  let subst := args ((← ts.mapM ty) ++ ws)
  let ptr ← fresh (← term (.reference .inferred .unique (← ty t)))
  let unit ← term (.scalar .unit)
  let borrow := Rattle.Typed.Statement.assign ptr (.borrow .unique p)
  let some flag := failed | return [
                              borrow,
                              .call (← fresh unit) (.function id subst) [.move ptr]
                            ]
  let some n := (← get).workers.idxOf? id | throw "missing destructor unwind entry"
  let result ← fresh (← outcomeTy unit)
  return [
    borrow,
    .call result (.function (Translate.workerBase fs + n) subst) [.move ptr],
    .switch (.variable result) (arms [(1,.skip)] (← rememberPanic flag))
  ]

-- Arrays use a loop so the size of the body is independent of the
-- array length. Exit 1 leaves the surrounding block, exit 0 continues.
def dropCode (failed : Option Nat)
    : Nat → TyId → Rattle.Typed.Place → M (List Rattle.Typed.Statement)
  | 0, _, _ => throw "recursive by-value drop"
  | fuel + 1, t, p => do
      unless ← needsDrop (fuel + 1) t do
        return []
      match ← srcTy t with
      | .boxed e =>
          let ptr ← fresh (← ty t)
          let mut code := [Rattle.Typed.Statement.assign ptr (.take p)]
          unless (← srcTy e) matches .bool | .int _ | .float _ do
            let s ← get
            let some k := s.instances.idxOf? (s.caller,e) | throw "missing Box drop glue"
            let base := Translate.workerBase (← read).functions + s.workers.length + 2 * k
            let arg ← fresh (← term (.reference .inferred .unique (← ty e)))
            code :=
              code ++ [.assign arg (.borrow .unique (.deref (.variable ptr) (← ty e)))]
            let target :=
              Rattle.Typed.Callee.function (base + failed.isSome.toNat)
                (args (List.range s.params.size))
            if let some flag := failed then
              let raised ← fresh (← term (.scalar .bool))
              code :=
                code
                ++ [
                  .call raised target [.move arg],
                  .branch (.move raised) (← rememberPanic flag) .skip
                ]
            else
              code :=
                code ++ [.call (← fresh (← term (.scalar .unit))) target [.move arg]]
          return code ++ (← freeBox e (.move ptr))
      | .param i =>
          let some w := (← get).drops.lookup i | throw "missing drop witness"
          let some flag := failed | return [.drop p w]
          -- Method one borrows the same address as ordinary drop glue.
          -- True reports a Rust panic. Finish the remaining fields after
          -- the first panic, abort immediately on a second one.
          let ptr ← fresh (← term (.reference .inferred .unique (← ty t)))
          let bit ← term (.scalar .bool)
          let raised ← fresh bit
          let lang := languageItems (← get).first
          let panic ← rememberPanic flag
          return [
            .assign ptr (.borrow .unique p),
            .call raised (.method w lang.drop 1 (args [])) [.move ptr],
            .branch (.move raised) panic .skip
          ]
      | .array e n =>
          let usize ← term (.scalar .usize)
          let index ← fresh usize
          let done ← fresh (← term (.scalar .bool))
          let element ← dropCode failed fuel e (.element p index (← ty e))
          let test :=
            Rattle.Typed.Statement.assign done
              (.binary .eq (.copy index) (.constant usize n))
          let next :=
            Rattle.Typed.Statement.assign index
              (.binary (.add .strict) (.copy index) (.constant usize 1))
          let body :=
            seq ([test,.branch (.copy done) (seq [.exit 1]) .skip] ++ element ++ [next])
          return [.assign index (.operand (.constant usize 0)),.block (seq [.loop body])]
      | .aggregate (.frame _ captures _) (state :: fields) =>
          -- Cancellation visits only the child in the current suspend state.
          -- Normal and panic exits already ran the explicit MIR drops.
          let tag ← fresh (← ty state)
          let mut branches := #[]
          for e in fields.drop captures, j in [:fields.length - captures] do
            let child := Rattle.Typed.Place.field p (1 + captures + j) (← ty e)
            branches := branches.push (3 + j, seq (← dropCode failed fuel e child))
          return [
            .assign tag (.read (.field p 0 (← ty state))),
            .switch (.variable tag) (arms branches.toList .skip)
          ]
      | .aggregate kind ts =>
          let before ← userDrop failed kind t p
          let variants := (Translate.layout kind).variants
          let mut branches := #[]
          for fields in variants, tag in [:variants.length] do
            let mut actions := #[]
            for field in fields, i in [:fields.length] do
              let .generic k := field | throw "unsupported drop field"
              let some child := ts[k]? | throw "missing drop field type"
              let id ← ty child
              let slot :=
                if variants.length = 1 then
                  Rattle.Typed.Place.field p i id
                else
                  .payload p tag i id
              actions := actions ++ (← dropCode failed fuel child slot).toArray
            if variants.length = 1 then return before ++ actions.toList
            branches := branches.push (tag,seq actions.toList)
          return before ++ [.switch p (arms branches.toList (seq [.unreachable]))]
      | _ => throw "missing structural drop glue"

-- Only the internal entry point can return a panic to a Rust caller.
-- The exported entry point observes an uncaught panic as user_abort.
def resumePanic : M Rattle.Typed.Body := do
  let some outcome := (← get).outcome | return seq [.abort]
  let v ← fresh outcome
  return seq [.assign v (.construct 0 []),.return (.move v)]

def checkAction (u : UnwindAction) : M Bool := do
  if let .error msg := Translate.checkUnwind (← read).source.body (← get).cleanup u then
    throw msg
  return (u matches .Cleanup _) || ((u matches .Continue) && (← get).outcome.isSome)

def onPanic : UnwindAction → M Rattle.Typed.Body
  | .Cleanup bb => do return seq [← jump bb true]
  | .Continue => resumePanic
  | .Terminate _ | .Unreachable => pure (seq [.abort])

def dispatchCall (dest : Place) (status : Nat) (normal : Nat) (u : UnwindAction)
    : M Unit := do
  let t ← ty (← placeTy dest)
  let prior := (← get).code
  modify fun s => {s with code := #[]}
  write dest fun v => .assign v (.take (.payload (.variable status) 1 0 t))
  emit (← jump normal)
  let success := seq (← get).code.toList
  modify fun s => {s with code := prior}
  emit (.switch (.variable status) (arms [(1,success)] (← onPanic u)))

def terminator (endOfBlock : TerminatorKind) : M Unit := do
  match endOfBlock with
  | .Return =>
      if (← get).cleanup then throw "return in cleanup"
      let result ← slotTy 0
      let value ←
        if (← srcTy result) matches .unit then
          pure (Rattle.Typed.Operand.constant (← ty result) 0)
        else
          pure (← operand (.Move ⟨0,#[]⟩)).1
      if let some outcome := (← get).outcome then
        let v ← assignTemp outcome (.construct 1 [value])
        emit (.return (.move v))
      else
        emit (.return value)
  | .UnwindResume =>
      unless (← get).cleanup do
        throw "resume outside cleanup"
      if let some outcome := (← get).outcome then
        let v ← assignTemp outcome (.construct 0 [])
        emit (.return (.move v))
      else
        emit .abort
  | .UnwindTerminate _ =>
      unless (← get).cleanup do
        throw "terminate outside cleanup"
      emit .abort
  | .FalseEdge bb imaginary =>
      let _ ← jump imaginary
      emit (← jump bb)
  | .FalseUnwind bb unwind =>
      let _ ← checkAction unwind
      emit (← jump bb)
  | .Goto bb _ => emit (← jump bb)
  | .Unreachable => emit .unreachable
  | .SwitchInt x targets =>
      let (arg,id) ← operand x
      let fallback := seq [← jump targets.otherwise]
      let mut cases := []
      for .Case n bb in targets.cases do
        if (cases.lookup n).isSome then throw "duplicate switch key"
        cases := (n,seq [← jump bb]) :: cases
      match ← srcTy id with
      | .bool =>
          if cases.any (·.1 > 1) then throw "invalid boolean case"
          let arm := fun k => (cases.lookup k).getD fallback
          emit (.branch arg (arm 1) (arm 0))
      | .int _ =>
          let v ← assignTemp (← ty id) (.operand arg)
          emit (.switch (.variable v) (arms cases fallback))
      | _ => throw "unsupported switch"
  | .Assert test expected _ bb unwind =>
      let _ ← checkAction unwind
      let panic ← onPanic unwind
      let next := seq [← jump bb]
      let (yes,no) := if expected then (next,panic) else (panic,next)
      emit (.branch (← operand test).1 yes no)
  | .Call fn xs dest none unwind _ _ =>
      let recover ← checkAction unwind
      if let .Constant ⟨_,_,.Val .ZeroSized t⟩ := fn then
        if let .fnDef (.panic _) ← srcTy t then
          unless xs.isEmpty do
            throw "unexpected panic arguments"
          let panic ← onPanic unwind
          emit (.block panic)
          return
      if let some status ← call dest fn xs recover then
        emit
          (.switch (.variable status) (arms [(0,← onPanic unwind)] (seq [.unreachable])))
      else
        emit .unreachable
  | .Call fn xs dest (some bb) unwind _ _ =>
      let recover ← checkAction unwind
      if let some status ← call dest fn xs recover then
        dispatchCall dest status bb unwind
      else
        emit (← jump bb)
  | .Drop p bb unwind _ none =>
      let recover ← checkAction unwind
      let t ← placeTy p
      let fuel := (← read).source.types.size
      let structural := (← srcTy t) matches .aggregate .. | .array .. | .boxed _
      let mut failed := none
      if (recover || (structural && (unwind matches .Continue)))
          && (← needsDrop fuel t) then
        let bit ← term (.scalar .bool)
        failed := some (← assignTemp bit (.operand (.constant bit 0)))
      for st in ← dropCode failed fuel t (← place p) do
        emit st
      let next ← jump bb
      if let some flag := failed then
        emit (.branch (.move flag) (← onPanic unwind) (seq [next]))
      else
        emit next
  | _ => throw "unsupported terminator"

def block (b : BasicBlock) : M Rattle.Typed.Body := do
  modify fun s => {s with code := #[],cleanup := b.cleanup}
  let mut scopes : List (Nat × Nat) := []
  for st in b.statements do
    match st.kind with
    | .StorageLive i =>
        if (scopes.lookup i).isSome then throw "overlapping storage for the same local"
        scopes := (i,(← get).code.size) :: scopes
    | .StorageDead i =>
        let (j,start) :: rest := scopes | throw "unmatched StorageDead"
        unless i == j do
          throw "crossing explicit storage lifetimes"
        scopes := rest
        let code := (← get).code
        let inner := seq (code.extract start code.size).toList
        let v ← variableOf i
        modify fun s => {s with code := (code.extract 0 start).push (.scope [v] inner)}
    | .PlaceMention p =>
        -- Evaluate the place, including projections, without loading it.
        let t ← ty (← placeTy p)
        let _ ← assignTemp (← term (.pointer false t)) (.address (← place p))
    | .Assign p x => assign p x
    | .SetDiscriminant p tag =>
        let dest ← placeTy p
        let .aggregate kind _ ← srcTy dest | throw "expected an enum"
        unless kind matches .frame .. do
          let some [] := (Translate.layout kind).variants[tag]?
          | throw "expected empty variant"
          write p fun v => .assign v (.construct tag [])
          continue
        let .aggregate (.frame _ _ saved) (state :: _) ← srcTy dest
        | throw "expected an async state transition"
        unless tag > 0 && tag < saved + 3 do
          throw "unsupported async state"
        let t ← ty state
        let v ← assignTemp t (.operand (.constant t tag))
        emit (.write (.field (← place p) 0 t) (.move v))
    | .Intrinsic (.Assume condition) => assumeTrue (← operand condition)
    | .Intrinsic (.CopyNonOverlapping a) =>
        let _ ←
          bulk "copy_nonoverlapping" (← [a.source,a.destination,a.count].mapM operand)
    | .FakeRead ..
    | .AscribeUserType ..
    | .Coverage ..
    | .ConstEvalCounter
    | .BackwardIncompatibleDropHint ..
    | .Nop => pure ()
  unless scopes.isEmpty do
    throw "storage lifetime crosses a basic block"
  terminator b.terminator.kind
  return seq (← get).code.toList

-- MIR already has explicit drop sites. A direct drop of a type parameter
-- requires a separate glue witness, even in a function with no Rust bounds.
def binders (f : MIR.Function) (needed : List Nat) : M Unit := do
  let mut params :=
    Array.ofFn
      fun i : Fin f.parameters => Rattle.Typed.Parameter.type_parameter s!"T{i.val}"
  -- A forwarding function can require a trait without calling a method.
  for t in f.types do
    if let .bound w i trait n := t then
      unless i < w && w < f.parameters && n > 0 do
        throw "invalid trait bound"
      let .type_parameter _ ← getAt params w | throw "duplicate witness"
      params := params.set! w (witness trait i)
  for b in f.body.basicBlocks do
    if let .Call (.Constant ⟨_,_,.Val .ZeroSized id⟩) actual .. := b.terminator.kind then
      if let .fnDef (.method w trait _) ← srcTy id then
        let some recv := actual[0]? | throw "missing method receiver"
        let self ←
          match recv.operand with
          | .Copy p | .Move p => placeTy p
          | _ => throw "unsupported method receiver"
        let base ←
          match ← srcTy self with
          | .ref _ inner => srcTy inner
          | other => pure other
        let .param i := base | throw "expected a type parameter as receiver"
        unless i < w && w < f.parameters do
          throw "invalid method witness"
        let bound := witness trait i
        let old ← getAt params w
        unless old == .type_parameter s!"T{w}" || old == bound do
          throw "inconsistent method witness"
        params := params.set! w bound
  for i in needed do
    let .type_parameter _ ← getAt params i | throw "drop requires a type parameter"
    modify fun s => {s with drops := (i,params.size) :: s.drops}
    params := params.push (witness (languageItems (← get).first).drop i)
  modify fun s => {s with params}

def initTypes (f : MIR.Function) (needed : List Nat) : M Unit := do
  binders f needed
  for t in f.types do
    let index ← typeEntry t
    modify fun s => {s with types := s.types.push index}
  for t in f.types, i in [:f.types.size] do
    if let .boxed e := t then
      let ptr ← ty i
      let target ← ty e
      modify
        fun s =>
          {s with terms := s.terms.set! (ptr - s.params.size) (.pointer true target)}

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

def function (needed : List Nat) (worker : Bool) : M Rattle.Typed.Function := do
  let f := (← read).source
  let b := f.body
  let .Runtime _ := b.phase | throw "expected runtime MIR"
  if b.spreadArgument.isSome then throw "spread argument"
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
  Translate.planStorage b address
  planNested b
  let original ← getAt (← read).functions (← get).caller
  if original.hasTail && !(← get).stack.isEmpty then
    throw "tail call with caller stack storage"
  let blocks ←
    b.basicBlocks.toList.zipIdx.mapM
      fun (bb,i) => do
        try
          block bb
        catch e =>
          throw s!"bb{i}: {e}"
  modify fun s => {s with cleanup := false}
  let some start := blocks.head? | throw "missing entry block"
  let s ← get
  let mut code := start
  if let some (pc,_) := s.pc then
    let cases := blocks.zipIdx.map fun (body,i) => (i,body)
    let dispatch :=
      Rattle.Typed.Statement.switch (.variable pc) (arms cases (seq [.unreachable]))
    code := seq [← jump 0, .loop (seq [dispatch])]
  for (i,home) in s.stack do
    let v ← reg i
    if v < n then
      code := .seq site (.write (.variable home) (.move v)) code
  let vars : List Rattle.Typed.Declaration :=
    s.vars.toList.zipIdx.map
      fun (t,i) =>
        let home : Rattle.Typed.Home :=
          if s.stack.any (·.2 == i) then .on_stack else .in_local
        ⟨site,t,true,false,home⟩
  let managed :=
    b.basicBlocks.toList.flatMap
      fun bb =>
        bb.statements.toList.filterMap
          fun st =>
            match st.kind with
            | .StorageLive i => some i
            | _ => none
  let temporaries := ((List.range s.vars.size).drop n).filter (!managed.contains ·)
  return {
    table := ⟨[],s.params.toList,[],s.terms.toList,s.terms.size⟩
    parameter_count := n
    result := s.outcome.getD result
    variables := vars
    flagged := []
    must_move := []
    body := seq [.scope temporaries code]
  }

def layouts (crate : MIR.Crate) (withWorkers : Bool := false) : Array MIR.Aggregate :=
  Id.run do
    let mut defs := #[]
    for f in crate do
      for t in f.types do
        if let .aggregate k _ := t then
          unless defs.contains k do
            defs := defs.push k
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
  let workers := Translate.workers crate
  let defs := layouts crate (!workers.isEmpty)
  let (needs,instances) ← signatures crate
  let first :=
    Translate.workerBase crate + workers.length + 2 * instances.length + defs.size
  let jobs :=
    (List.range crate.size).map (fun i => (i,fun ns => function ns false))
    ++ workers.map (fun i => (i,fun ns => function ns true))
    ++ instances.flatMap
        fun (i,t) =>
          [(i,fun ns => glueFunction ns t false),(i,fun ns => glueFunction ns t true)]
  let items ←
    jobs.mapM
      fun (i,build) => do
        let some f := crate[i]? | throw "missing callee"
        let some required := needs[i]? | throw "missing drop signature"
        let (body,s) ←
          (((build required).run ⟨f.calls,crate⟩).run
            {layouts := defs,first,needs,workers,caller := i,instances}).mapError
            (fun msg => s!"{f.name}: {msg}")
        return Item.mk body (s.pc.map Prod.fst)
  return ⟨first,items⟩

def Module.lower (m : Module) : List (Option Rattle.Language.Function) :=
  m.functions.map (Rattle.Typed.lower_function (languageItems m.first))

end Rust.TypedBody
