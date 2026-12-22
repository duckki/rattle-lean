-- Local: Lower Rust places, promoted constants and operands, preserving read and move modes.
module

public import Rust.Translation.Emit.Types
public import Rust.Translation.Emit.Initializers

@[expose] public section
namespace Rust.TypedBody.Emit

open Miri.MIR
open Rust.Translation (getAt slotTy srcTy reg placeTy)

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
  -- The tail continuation must be able to write _0 after freeing the
  -- addressable copy. Keep its ordinary return register separate then.
  let ctx ← read
  let tailResult := i == 0 && ctx.functions[(← get).caller]?.any (·.hasTail)
  let home ← if v < ctx.source.body.argumentCount || tailResult then fresh t else pure v
  modify fun s => {s with stack := (i,home) :: s.stack}

-- Rattle can extract one field of a local. A further field selection, or
-- indexing an array in a field, needs an address. Reserve the enclosing
-- slot before emitting any assignment, including the move from a parameter.
def planNested (b : Miri.MIR.Body) : M Unit := do
  for i in [:b.locals.size] do
    if let .aggregate _ fields ← srcTy (← slotTy i) then
      for t in fields do
        match ← srcTy t with
        | .aggregate .. | .array .. | .arrayParam .. => address i
        | .ref _ e | .raw _ e | .boxed e =>
            if (← srcTy e) matches .slice _ | .dynamic .. then address i
        | _ => pure ()

def variableOf (i : LocalId) : M Nat := do
  if (← get).inactive.contains i then throw s!"access outside storage for _{i}"
  let _ ← slotTy i
  return ((← get).stack.lookup i).getD (← reg i)

def localPlace (i : LocalId) : M Rattle.Typed.Place := do
  let v ← variableOf i
  if (← get).mapped.contains i then return .deref (.variable v) (← ty (← slotTy i))
  return .variable v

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

def place (p : Place) : M Rattle.Typed.Place := do
  let mut path ← localPlace p.localId
  let mut t ← slotTy p.localId
  let mut variant := none
  let mut rawSlice : Option (Nat × Nat) := none
  for step in p.projection do
    -- Indexing requires an actual element. Only here may we narrow a
    -- raw pair to Rattle's non-null slice and use its bounds checks.
    if let some (elem,_) := rawSlice then
      if step matches .Index _ | .ConstantIndex .. then
        let pair ← assignTemp (← slice .Not elem) (.reborrow path)
        path := .variable pair
        rawSlice := none
    match step with
    | .Downcast _ tag => variant := some tag
    | .Field i fieldTy =>
        -- rustc writes the value arm of MaybeUninit<T> through its
        -- transparent ManuallyDrop<T> field. Neither projection shifts
        -- the address or requires a read of the uninitialized bytes.
        if let .maybeUninit elem ← srcTy t then
          let .manuallyDrop inner ← srcTy fieldTy | throw "expected a ManuallyDrop field"
          unless i == 1 && inner == elem do
            throw "wrong MaybeUninit field"
          let value ← ty elem
          let ptr ← assignTemp (← term (.pointer true value)) (.address path)
          path := .deref (.variable ptr) value
          t := fieldTy
          continue
        if let .manuallyDrop elem ← srcTy t then
          unless i == 0 && fieldTy == elem do
            throw "wrong ManuallyDrop field"
          t := fieldTy
          continue
        if let some (arities,ts) := (← srcTy t).nominalFields then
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
                let some slot := MIR.savedSlot saved tag i
                | throw "bad suspend projection"
                let index := n + 1 + slot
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
        if let .raw .. ← srcTy t then
          if let .slice e ← srcTy inner then rawSlice := some (e,← ty t)
        -- Retain the metadata word when reborrowing an unsized pointee.
        unless (← srcTy inner) matches .slice _ | .dynamic .. do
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
          | .array e _ | .arrayParam e _ | .slice e => pure e
          | _ => throw "unsupported index"
        let mut index ← variableOf i
        if ((← get).stack.lookup i).isSome then
          index ← assignTemp (← ty (← slotTy i)) (.read (← localPlace i))
        path := .element path index (← ty e)
        t := e
    | .Subslice lo hi fromEnd =>
        if let .slice e ← srcTy t then
          -- The projected place remains unsized. Keep both words so
          -- another range, an index, or a raw address can follow.
          -- An empty tail can begin one element past the end.
          unless fromEnd && lo + hi < 2 ^ 64 do
            throw "invalid slice range"
          let usize ← term (.scalar .usize)
          let count := fun n => Rattle.Typed.Operand.constant usize n
          let ptr ← term (.pointer false (← ty e))
          let start ← assignTemp ptr (.read (.field path 0 ptr))
          let n ← assignTemp usize (.read (.field path 1 usize))
          let len ← assignTemp usize (.binary (.sub .strict) (.move n) (count (lo + hi)))
          let data ← shiftPointer (.move start) (count lo) ptr (some e) false false
          let pair ←
            match rawSlice with
            | some (_,pair) => pure pair
            | none => slice .Not e
          path := .variable (← assignTemp pair (.construct 0 [.move data,.move len]))
          continue
        let .array e n ← srcTy t | throw "expected array or slice range"
        let out ← Translation.arrayRange e n lo hi fromEnd
        -- An empty range can start one past the last element. Address
        -- the whole array and offset it without loading an element.
        let ptr ← term (.pointer true (← ty t))
        let start ← assignTemp ptr (.address path)
        let offset := Rattle.Typed.Operand.constant (← term (.scalar .usize)) lo
        let result ← ty out
        let data ←
          shiftPointer (.move start) offset (← term (.pointer true result))
            (some e) false false
        path := .deref (.variable data) result
        t := out
    | .OpaqueCast i | .UnwrapUnsafeBinder i =>
        unless (← ty i) == (← ty t) do
          throw "representation-changing place adjustment"
        t := i
    | .PhantomDeref => throw "PhantomDeref only exists during borrow checking"
  if variant.isSome then throw "downcast without a field"
  return path

def inLocal (p : Place) : M Bool := do
  return p.projection.isEmpty && ((← get).stack.lookup p.localId).isNone

def staticBase (crate : MIR.Crate) (first count caller : Nat) :=
  implBase first
  + count
  + (crate.toList.take caller).foldl (fun n f => n + f.promotions.size) 0

-- Local promotions have distinct IDs even with identical bytes. All
-- references to the same named static use its first declaration.
def staticId (crate : MIR.Crate) (first count caller i : Nat) (data : MIR.Promotion)
    : Nat :=
  Id.run do
    if let .named name .. := data.initial then
      if let some id := namedId crate (implBase first + count) name then return id
    return staticBase crate first count caller + i

def promotedPointer (i off elem pointer : Nat) (writable := false) : M Nat := do
  let s ← get
  let ctx ← read
  unless Translation.promotedAt ctx.source i off elem do
    throw "invalid promoted subobject"
  let data ← getAt ctx.source.promotions i
  unless writable == (data.initial matches .named _ true _) do
    throw "static mutability mismatch"
  let id := staticId ctx.functions s.first s.instances.length s.caller i data
  if off == 0 then return ← assignTemp pointer (.borrow_static id)
  let t ← term (.pointer writable (← ty data.pointee))
  let start ← assignTemp t (.borrow_static id)
  shiftPointer (.move start) (.constant (← term (.scalar .usize)) off) pointer none false
    false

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
  | .Constant ⟨_,_,.Val (.Scalar (.Ptr (.Allocation i off true shared))) t⟩ =>
      let e ←
        match ← srcTy t, shared with
        | .ref .Not e, true | .raw .Not e, false => pure e
        | _,_ => throw "expected a shared promotion or const raw pointer"
      return (.move (← promotedPointer i off e (← ty t)),t)
  | .Constant ⟨_,_,.Val (.Scalar (.Ptr (.Allocation i off false false))) t⟩ =>
      let .raw _ e ← srcTy t | throw "expected a raw static pointer"
      return (.move (← promotedPointer i off e (← ty t) true),t)
  | .Constant ⟨_,_,.Val (.Scalar (.Ptr (.Allocation _ _ false true))) _⟩ =>
      throw "expected immutable backing for a shared static"
  | .Constant ⟨_,_,.Val (.Scalar (.Ptr (.Address addr width))) t⟩ =>
      let .raw _ e ← srcTy t | throw "address constant requires a raw pointer"
      let _ ← ty e
      unless width == 8 && addr < 2 ^ 64 do
        throw "address constant does not fit the target"
      -- Do not acquire exposed provenance from an address literal.
      return (.constant (← ty t) addr,t)
  | .Constant ⟨_,_,.Val (.Indirect i off) t⟩ =>
      let value ← ty t
      let ptr ← promotedPointer i off t (← term (.reference .inferred .shared value))
      return (.move (← assignTemp value (.read (.deref (.variable ptr) value))),t)
  | .Constant ⟨_,_,.Val (.Slice i n) t⟩ =>
      let ctx ← read
      let data ← getAt ctx.source.promotions i
      let .ref .Not r ← srcTy t | throw "expected shared slice"
      let .slice e ← srcTy r | throw "expected slice pointee"
      let .array a len ← srcTy data.pointee | throw "expected static array"
      unless n == len && e == a do
        throw "inconsistent slice literal"
      let ptr ← term (.reference .inferred .shared (← ty data.pointee))
      let address ← promotedPointer i 0 data.pointee ptr
      let pair ← assignTemp (← ty t) (.to_slice (.move address) (← term (.number n)))
      return (.move pair,t)
  | .Constant ⟨_,_,.Val (.Scalar (.Int bits _)) t⟩ =>
      return (.constant (← ty t) bits,t)
  | .Constant ⟨_,_,.Val .ZeroSized t⟩ =>
      if let .constParam i result ← srcTy t then
        -- Const arguments carry the source bits in one or two target words.
        let word ← term (.scalar .usize)
        let v ← assignTemp word (.const_value (← parameter i))
        match ← srcTy result with
        | .int .usize => return (.move v,result)
        | .bool =>
            let b ← assignTemp (← ty result) (.binary .eq (.move v) (.constant word 1))
            return (.move b,result)
        | .int k =>
            let dst ← ty result
            let convert (n : Nat) : M Nat := do
              let out ← fresh dst
              emit (.call out (.function ((← get).first + 3) (args [word,dst])) [.move n])
              return out
            let lo ← convert v
            if k matches .i128 | .u128 then
              let high ← assignTemp word (.const_value (← parameter (i + 1)))
              let hi ← convert high
              let shifted ←
                assignTemp dst (.binary (.shl .wrapping) (.move hi) (.constant dst 64))
              let both ← assignTemp dst (.binary .bit_or (.move shifted) (.move lo))
              return (.move both,result)
            return (.move lo,result)
        | _ => throw "expected scalar const parameter"
      if let .layoutOf align elem result ← srcTy t then
        let .int .usize ← srcTy result | throw "layout constant must be usize"
        let id := (← get).first + (if align then 16 else 15)
        let v ← fresh (← ty result)
        emit (.call v (.function id (args [← ty elem])) [])
        return (.move v,result)
      if let .array elem n ← srcTy t then
        if n == 0 then return (.move (← assignTemp (← ty t) (.construct 0 [])),t)
        let .unit ← srcTy elem | throw "expected an array of units"
        let value := Rattle.Typed.Operand.constant (← ty elem) 0
        let count ← term (.number n)
        return (.move (← assignTemp (← ty t) (.repeat value count)),t)
      if let .aggregate .option [inner] ← srcTy t then
        let .aggregate .never [] ← srcTy inner | throw "expected Option<!>"
        let v ← assignTemp (← ty t) (.construct 0 [])
        return (.move v,t)
      if let .aggregate kind [] ← srcTy t then
        unless (Translation.layout kind).variants matches [[]] do
          throw "zero-sized constant requires a unique empty variant"
        return (.move (← assignTemp (← ty t) (.construct 0 [])),t)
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

def write (p : Place) (make : Nat → Rattle.Typed.Statement) : M Unit := do
  if ← inLocal p then
    emit (make (← variableOf p.localId))
  else
    let v ← fresh (← ty (← placeTy p))
    emit (make v)
    let q ← place p
    -- rustc initializes the saved local before changing the frame tag.
    -- Construct the whole Some so no write uses an inactive payload.
    if let #[.Deref,.Downcast _ tag,.Field _ _] := p.projection then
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

abbrev Argument := Rattle.Typed.Operand × TyId

end Rust.TypedBody.Emit
