-- Local: Translate MIR assignment rvalues, including aggregates, coercions and arithmetic.
module

public import Rust.Translation.Emit.Pointers
public import Rust.Translation.Emit.Headers

@[expose] public section
namespace Rust.TypedBody.Emit

open Miri.MIR
open Rust.Translation (getAt slotTy srcTy placeTy)

/-- Follow the same nominal last field on both sides of an unsizing.
    Its metadata belongs to the whole pointer. No field is addressed
    and no offset is inferred from the length. -/
def coercionTail (f : MIR.Function) : Nat → TyId → TyId → Option (TyId × TyId)
  | 0,_,_ => none
  | fuel+1,t,u => do
    match ← f.types[t]?, ← f.types[u]? with
    | .aggregate (.adt a [n]) xs, .aggregate (.adt b [m]) ys =>
      guard (a == b && n == m && xs.length == n && ys.length == n &&
        xs.dropLast == ys.dropLast)
      coercionTail f fuel (← xs.getLast?) (← ys.getLast?)
    | _,_ => return (t,u)

/-- A wide pointer can retain both words when its principal trait and
    method count are unchanged. Propagate that comparison through
    nominal products with one changing field and erased unit markers.
    Emission also requires the same interned Rattle type. -/
def retainsTable (f : MIR.Function) : Nat → TyId → TyId → Bool
  | 0,_,_ => false
  | fuel+1,t,u => Id.run do
    let some src := f.types[t]? | return false
    let some dst := f.types[u]? | return false
    match src,dst with
    | .ref k i,.ref l j | .raw k i,.raw l j =>
      unless k == l do return false
      let some (a,b) := coercionTail f f.types.size i j | return false
      let some (.dynamic tr n) := f.types[a]? | return false
      return f.types[b]? == some (.dynamic tr n)
    | .boxed i,.boxed j =>
      let some (.dynamic tr n) := f.types[i]? | return false
      return f.types[j]? == some (.dynamic tr n)
    | .aggregate (.adt a [n]) xs,.aggregate (.adt b [m]) ys =>
      unless a == b && n == m && xs.length == n && ys.length == n do return false
      let mut found := false
      for i in xs, j in ys do
        if i == j || (f.types[i]? == some .unit && f.types[j]? == some .unit) then continue
        unless !found && retainsTable f fuel i j do return false
        found := true
      return found
    | _,_ => return false

-- Concrete and generic coercions use the same evidence as a static method
-- call. The table must describe the pointee, including its substitution.
def objectWitness (self interface trait n : Nat) : M Nat := do
  let base ← srcTy self
  let mut matchesForSelf := []
  for (t,i) in (← read).source.types.toList.zipIdx do
    match t, base with
    | .implementation receiver impl _ _ _, _ =>
        if receiver == self && impl.trait == trait && impl.methods.length == n then
          matchesForSelf := (← ty i) :: matchesForSelf
    | .bound w param key count _, .param j =>
        if param == j && key == trait && count == n then
          matchesForSelf := (← parameter w) :: matchesForSelf
    | _, _ => pure ()
  if let [w] := matchesForSelf then return w
  unless matchesForSelf.isEmpty do throw "ambiguous trait object witness"
  let state ← get
  let some first := state.constantBase | throw "missing trait object witness"
  -- Each open implementation has a stable ID in the caller's table. An
  -- upcast needs its own metadata conversion and cannot use this rule.
  if base matches .dynamic .. | .slice _ then throw "unsized object receiver"
  let id ← match state.tables.find? (fun use =>
      use.receiver == self && use.interface == interface) with
    | some use => pure use.entry
    | none => do
      let entry := state.nextImport first
      modify fun s => {s with tables := ⟨entry,self,interface,trait,n⟩ :: s.tables}
      pure entry
  term (.impl id (args [← ty self]))

/-- A function pointer always denotes the reporting entry. The type
    of the pointer determines both its arguments and its outcome type. -/
def importedPointer (symbol : Nat) (params : List TyId) (result : TyId) :
    M Rattle.Typed.Rvalue := do
  let some k := (← get).workers.idxOf? symbol | throw "missing pointer import"
  let entry := Translation.workerBase (← read).functions + k
  let inputs ← params.mapM ty
  let output ← outcomeTy (← ty result)
  modify fun s => {s with used := ⟨symbol,entry,inputs,output,none,none⟩ :: s.used}
  return .to_pointer (.function entry (args []))

-- Evaluate the operands once. The three logical variants have Rust
-- discriminants -1, 0 and 1 in the signed byte representation.
def compareInto (p : Place) (t : TyId) (a b : Rattle.Typed.Operand) : M Unit := do
  let .aggregate kind [] ← srcTy (← placeTy p) | throw "expected Ordering"
  unless kind == .ordering do
    throw "expected Ordering"
  unless (← srcTy t) matches .int _ | .bool do
    throw "expected ordered scalars"
  let bit ← term (.scalar .bool)
  let x ← assignTemp (← ty t) (.operand a)
  let y ← assignTemp (← ty t) (.operand b)
  let lt ← assignTemp bit (.binary .lt (.copy x) (.copy y))
  let eq ← assignTemp bit (.binary .eq (.move x) (.move y))
  write p
    fun v =>
      let variant := fun i => seq [.assign v (.construct i [])]
      .branch (.move lt) (variant 0) (seq [.branch (.move eq) (variant 1) (variant 2)])

/-- Evaluate a product once, following the only field that changes
    representation. The outer product is rebuilt with the other fields
    intact. A type change on a second field needs a separate rule,
    except for markers that both erase to unit. -/
def unsize : Nat → Rattle.Typed.Operand → TyId → TyId → M Rattle.Typed.Rvalue
  | 0,_,_,_ => throw "cyclic unsizing coercion"
  | fuel+1,a,t,dest => do
      let f := (← read).source
      if retainsTable f f.types.size t dest then
        unless (← ty t) == (← ty dest) do throw "different object representations"
        return .operand a
      if let .aggregate (.adt name [n]) xs ← srcTy t then
        let .aggregate (.adt target [m]) ys ← srcTy dest | throw "expected an unsizing product"
        unless name == target && n == m && xs.length == n && ys.length == n do
          throw "incompatible unsizing products"
        let base ← assignTemp (← ty t) (.operand a)
        let mut parts := #[]
        let mut changed := false
        for (i,k) in xs.zipIdx, j in ys do
          let child ← ty i
          let x ← assignTemp child (.take (.field (.variable base) k child))
          if i == j || (f.types[i]? == some .unit && f.types[j]? == some .unit) then
            parts := parts.push (.move x)
          else
            if changed then throw "multiple changing fields in unsizing"
            changed := true
            let value ← unsize fuel (.move x) i j
            parts := parts.push (.move (← assignTemp (← ty j) value))
        unless changed do throw "no changing field in unsizing"
        return .construct 0 parts.toList
      let (fromKind,self,toKind,inner) ←
        match ← srcTy t, ← srcTy dest with
        | .ref k a, .ref l b | .raw k a, .raw l b => pure (k,a,l,b)
        | .boxed a, .boxed b => pure (.Mut,a,.Mut,b)
        | _, _ => throw "invalid unsizing coercion"
      if (fromKind matches .Not) && (toKind matches .Mut) then
        throw "unsize increases mutability"
      let some (sourceTail,targetTail) := coercionTail f f.types.size self inner
        | throw "incompatible unsized tails"
      if targetTail != inner && ((← srcTy dest) matches .boxed _) && (← get).constantBase.isNone then
        throw "a wide Box wrapper requires an imported owner release"
      if let .dynamic trait n ← srcTy targetTail then
        -- Metadata describes the value of the tail. The data pointer
        -- continues to name the entire object, including any prefix.
        if metadataTarget f sourceTail != sourceTail ||
            ((← srcTy sourceTail) matches .slice _ | .dynamic ..) then
          throw "unsized object receiver"
        let w ← objectWitness sourceTail targetTail trait n
        let table ← assignTemp (← term (.scalar .non_null)) (.to_table w [])
        return .construct 0 [a,.move table]
      else
        let (e,count) ←
          match ← srcTy sourceTail with
          | .array e n => do pure (e,← term (.number n))
          | .arrayParam e n => do pure (e,← ty n)
          | _ => throw "expected array"
        let .slice d ← srcTy targetTail | throw "expected slice"
        unless e == d do
          throw "incompatible slice element"
        return .to_slice a count

/-- Copy the two words of the pointer to the whole unsized object.
    Tail metadata justifies the word types, never an offset to a field.
    A field projection still needs the independent zero-offset check. -/
def wideHeader (q : Place) (pointee : TyId) (exclusive : Bool) : M Rattle.Typed.Place := do
  let f := (← read).source
  if metadataTarget f pointee == pointee then
    return ← place ((Translation.tailHeader f q pointee exclusive).getD q)
  let some .Deref := q.projection.back? | throw "expected a wide pointer dereference"
  let header := {q with projection := q.projection.pop}
  match ← srcTy (← placeTy header) with
  | .raw _ t | .ref _ t =>
    unless t == pointee do throw "mismatched wide pointer target"
    place header
  | _ => throw "expected a wide pointer"

def assign (p : Place) (rv : Rvalue) : M Unit := do
  let dest ← placeTy p
  let result ← ty dest
  let first := (← get).first
  let put := fun (value : Rattle.Typed.Rvalue) => write p fun v => .assign v value
  match Translation.boxPointer (← read).source rv with
  | .ThreadLocalRef id =>
      let ctx ← read
      let (mutable,elem) ←
        match ← srcTy dest with
        | .ref .Not t => pure (false,t)
        | .raw .Mut t => pure (true,t)
        | _ => throw "thread-local reference type"
      let some initial :=
        ctx.source.types.findSome?
          fun t =>
            match t with
            | .threadLocal i m e value =>
                if i == id && m == mutable && e == elem then some value else none
            | _ => none
      | do
        let s ← get
        let some start := s.constantBase | throw "missing or incompatible thread-local"
        if ctx.functions.any (fun f => f.types.any fun t =>
            match t with | .threadLocal i .. => i == id | _ => false) then
          throw "incompatible thread-local declaration"
        let entry ← match s.threads.find? (·.1.definition == id) with
          | some (d,_) => do
            unless d.mutable == mutable && d.element == elem && d.slot == dest do
              throw "incompatible thread-local access"
            pure d.entry
          | none => do
            let entry := s.nextImport start
            let use : ThreadUse := ⟨entry,id,dest,mutable,elem⟩
            modify fun st => {st with threads := (use,result) :: st.threads}
            pure entry
        return ← write p fun v => .call v (.function entry (args [])) []
      let layouts := (← get).layouts
      let firstStatic := implBase first + (← get).instances.length
      let .ok entries :=
        threadLocals firstStatic (first - layouts.size) layouts ctx.functions
      | throw "invalid thread-local table"
      let some k := (entries.map Prod.fst).idxOf? id | throw "unlinked thread-local"
      let base := traitBase ctx.functions first (← get).instances.length
      let start := base + (Translation.implementations ctx.functions).length
      if initial.zero then return ← put (.thread_local (start + k))
      -- Rattle supplies zeroed thread-local memory. A private per-thread
      -- flag distinguishes the first access from a subsequent write of zero.
      let t ← ty elem
      let bit ← term (.scalar .bool)
      let ptr ← assignTemp (← term (.pointer true t)) (.thread_local (start + k))
      let flag ←
        assignTemp (← term (.pointer true bit))
          (.thread_local (start + entries.length + k))
      let ready := Rattle.Typed.Place.deref (.variable flag) bit
      let done ← assignTemp bit (.read ready)
      let dest := Rattle.Typed.Place.deref (.variable ptr) t
      let ops : InitOps M Rattle.Typed.Operand :=
        {
          scalar := fun id bits => do return .constant (← ty id) bits
          address :=
            fun id name => do
              let some target := namedId ctx.functions firstStatic name
              | throw "unlinked static"
              return .move (← assignTemp (← ty id) (.borrow_static target))
          construct :=
            fun id tag xs => do return .move (← assignTemp (← ty id) (.construct tag xs))
          fill :=
            fun id n x => do
              return .move (← assignTemp (← ty id) (.repeat x (← term (.number n))))
        }
      let prior := (← get).code
      modify fun s => {s with code := #[]}
      let value ← initializer ctx.source ops (ctx.source.types.size + 1) elem initial
      emit (.write dest value)
      let init := (← get).code.toList
      modify fun s => {s with code := prior}
      emit (.branch (.move done) .skip (seq (init ++ [.write ready (.constant bit 1)])))
      put (.operand (.move ptr))
  | .Reborrow target mode q =>
      -- rustc_const_eval/src/interpret/step.rs copies the operand for
      -- Reborrow, permitting an equal-layout transmute for CoerceShared.
      -- The borrow projection independently tracks any loans.
      let (a,t) ← operand (.Copy q)
      unless (← srcTy t).nominalFields.isSome && (← srcTy dest).nominalFields.isSome do
        throw "expected reborrow ADTs"
      unless target == dest && (mode == .Not || t == dest) do
        throw "invalid reborrow type"
      if t == dest then
        put (.operand a)
      else
        invoke p (first + 26) [← ty t,result] [a]
  | .Use op _ =>
      if let .Move header := op then
        if let some (.Field 0 declared) := header.projection.back? then
          let owner := {header with projection := header.projection.pop}
          if let .boxed e ← srcTy (← placeTy owner) then
            unless declared == dest && Translation.headerPointee (← read).source dest == some e do
              throw "incompatible moved Box header"
            -- Both values carry the complete address and metadata.
            -- Reinterpret the owner as a whole, never its first word.
            let (a,box) ← operand (.Move owner)
            return ← invoke p (first + 26) [← ty box,result] [a]
      put (.operand (← operand op).1)
  | .CopyForDeref q => put (.operand (← operand (.Copy q)).1)
  | .Repeat op count =>
      -- Literal counts use their value. Symbolic counts index the
      -- corresponding const parameter entry in the source type table.
      let (e,length) ←
        match ← srcTy dest with
        | .array e n => do
            unless count == n do
              throw "repeat length mismatch"
            pure (e,← term (.number n))
        | .arrayParam e n => do
            unless count == n do
              throw "repeat parameter mismatch"
            pure (e,← ty n)
        | _ => throw "expected array destination"
      let (value,t) ← operand op
      unless (← ty e) == (← ty t) do
        throw "repeat element type"
      put (.repeat value length)
  | .Ref _ kind q =>
      let access : Rattle.Typed.Access ←
        match kind with
        | .Shared => pure .shared
        | .Mut _ => pure .unique
        | .Fake _ => throw "fake borrows are removed before runtime MIR"
      let pointee ← placeTy q
      if q.projection.back? matches some (.Subslice ..) then
        let .ref _ result ← srcTy dest | throw "expected reference to subslice"
        unless result == pointee do
          throw "incompatible subslice types"
      if (← srcTy (metadataTarget (← read).source pointee)) matches .slice _ | .dynamic .. then
        put (.reborrow (← wideHeader q pointee (kind matches .Mut _)))
      else
        put (.borrow access (← place q))
  | .RawPtr kind q =>
      let .raw k e ← srcTy dest | throw "expected a raw pointer"
      unless e == (← placeTy q) && (kind == .Mut) == (k == .Mut) do
        throw "raw pointer type mismatch"
      let target := metadataTarget (← read).source e
      if (← srcTy target) matches .slice _ | .dynamic .. then
        let path ← wideHeader q e (k == .Mut)
        let (ptr,metadata) ← rawWords k target
        let data ← assignTemp ptr (.read (.field path 0 ptr))
        let word ← assignTemp metadata (.read (.field path 1 metadata))
        put (.construct 0 [.move data,.move word])
      else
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
      let e ←
        match ← srcTy t with
        | .ref _ e | .raw _ e => pure e
        | _ => throw "expected pointer metadata"
      let v ← assignTemp (← ty t) (.operand arg)
      match ← srcTy e, ← srcTy dest with
      | .slice _, .int .usize => put (.read (.field (.variable v) 1 result))
      | .dynamic .., .dynMetadata object =>
          unless object == e do
            throw "incompatible trait metadata"
          put (.read (.field (.variable v) 1 result))
      | .dynamic .., _ | .slice _, _ => throw "incompatible pointer metadata"
      | _, .unit => put (.operand (.constant result 0))
      | _, _ => throw "expected unit metadata"
  | .BinaryOp .Cmp x y =>
      let (a,t) ← operand x
      let (b,u) ← operand y
      unless t == u do
        throw "mismatched comparison operands"
      compareInto p t a b
  | .BinaryOp .Offset x y =>
      let (a,t) ← operand x
      let (b,u) ← operand y
      let .raw _ e ← srcTy t | throw "expected a raw pointer"
      let signed ← match ← srcTy u with
        | .int .isize => pure true
        | .int .usize => pure false
        | _ => throw "expected a pointer-sized offset"
      unless dest == t do
        throw "offset changes pointer type"
      put (.operand (.move (← shiftPointer a b result (some e) signed false)))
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
          | .Eq | .Ne | .Lt | .Gt | .Le | .Ge => Translation.binary op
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
      | _ => put (.binary (← Translation.binary op) a b)
  | .Cast (.PointerCoercion (.ReifyFnPointer _) _)
      (.Constant ⟨_,_,.Val .ZeroSized t⟩) _ =>
      let .fnDef (.direct id ts) ← srcTy t | throw "expected function item"
      let .fnPtr ps r ← srcTy dest | throw "expected function pointer"
      if (← get).imports.contains id then
        return ← put (← importedPointer id ps r)
      let f ← getAt (← read).functions id "functions"
      unless f.parameters == ts.length && f.body.argumentCount == ps.length do
        throw "unsupported function pointer signature"
      let s ← get
      let some k := s.workers.idxOf? id | throw "missing reified entry"
      let target := Translation.workerBase (← read).functions + k
      put (.to_pointer (.function target (args (← substitution id ts))))
  | .Cast (.PointerCoercion (.ClosureFnPointer _) _)
      (.Constant ⟨_,_,.Val .ZeroSized t⟩) _ =>
      let .aggregate (.closure id 0 ts) [] ← srcTy t
      | throw "expected captureless closure"
      let .fnPtr ps r ← srcTy dest | throw "expected function pointer"
      if let some sym := (← get).closures.lookup id then
        return ← put (← importedPointer sym ps r)
      let fs := (← read).functions
      let f ← getAt fs id "functions"
      unless f.body.argumentCount == ps.length + 1 do
        throw "closure pointer arity"
      let some k := (Translation.closureAdapters fs).idxOf? id
      | throw "missing closure adapter"
      let s ← get
      let target :=
        Translation.workerBase fs + s.workers.length + 2 * s.instances.length + k
      put (.to_pointer (.function target (args (← substitution id ts))))
  | .Cast .BoxDerefTransmute (.Copy header) _ =>
      if header.projection.isEmpty then
        let .raw _ e ← srcTy dest | throw "expected a Box data pointer"
        let slot ← slotTy header.localId
        unless Translation.headerPointee (← read).source slot == some e do
          throw "incompatible Box header"
        let (a,t) ← operand (.Copy header)
        return ← invoke p (first + 26) [← ty t,result] [a]
      -- The first field carries the pointer represented by its owner.
      -- Keep all projections up to the Box, including saved frame slots.
      let some (.Field 0 _) := header.projection.back? | throw "expected the data field of a Box"
      let owner := {header with projection := header.projection.pop}
      let .boxed e ← srcTy (← placeTy owner) | throw "expected a Box"
      let .raw _ t ← srcTy dest | throw "expected a Box data pointer"
      unless e == t do
        throw "Box payload mismatch"
      let (a,box) ← operand (.Copy owner)
      if (← srcTy (metadataTarget (← read).source e)) matches .slice _ | .dynamic .. then
        invoke p (first + 26) [← ty box,result] [a]
      else
        put (.operand a)
  | .Cast .Subtype x target =>
      let (a,t) ← operand x
      unless (← ty t) == result || (target == dest && sameSharedView (← read).source t dest) do
        throw "non-identity type adjustment"
      put (.operand a)
  | .WrapUnsafeBinder x _
  | .Cast (.PointerCoercion .UnsafeFnPointer _) x _ =>
      let (a,t) ← operand x
      unless (← ty t) == result do
        throw "non-identity type adjustment"
      put (.operand a)
  | .Cast (.PointerCoercion .ArrayToPointer _) x _ =>
      let (a,t) ← operand x
      let .raw _ array ← srcTy t | throw "expected pointer to array"
      let e ←
        match ← srcTy array with
        | .array e _ | .arrayParam e _ => pure e
        | _ => throw "expected array"
      let .raw _ d ← srcTy dest | throw "expected pointer to element"
      unless e == d do
        throw "array pointer element mismatch"
      put (.operand a)
  | .Cast .PtrToPtr x _ | .Cast (.PointerCoercion .MutToConstPointer _) x _ =>
      let (a,t) ← operand x
      put (← pointerCast a t dest)
  | .Cast .FnPtrToPtr x _ =>
      let (a,t) ← operand x
      let .fnPtr .. ← srcTy t | throw "expected function pointer"
      let .raw _ e ← srcTy dest | throw "expected raw pointer"
      let _ ← ty e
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
      put (← unsize ((← read).source.types.size + 1) a t dest)
  | .Discriminant q =>
      let t ← term (.scalar (.int .u32))
      if let .aggregate (.frame ..) _ ← srcTy (← placeTy q) then
        unless result == t do
          throw "invalid future discriminant"
        put (.read (.field (← place q) 0 t))
      else
        let v ← assignTemp t (.variant_of (← place q))
        if let .aggregate (.tagged _ _ tag values) _ ← srcTy (← placeTy q) then
          let .int k ← srcTy dest | throw "expected integer discriminant"
          unless k == tag do
            throw "discriminant type mismatch"
          -- Rattle reports the variant index even for a non-default
          -- representation. MIR Discriminant returns the declared tag.
          let modulus : Int := 2 ^ Rattle.Language.width (Translation.tagType tag)
          write p
            fun out =>
              let cases :=
                values.zipIdx.map
                  fun (value,i) =>
                    let bits := (value % modulus).toNat
                    (i,seq [.assign out (.operand (.constant result bits))])
              .switch (.variable v) (arms cases (seq [.unreachable]))
        else
          invoke p (first + 3) [t,result] [.move v]
  | .Aggregate (.RawPtr e k) xs =>
      let .raw kind elem ← srcTy dest | throw "expected a raw pointer"
      unless k == kind && e == elem do
        throw "raw pointer constructor mismatch"
      put (← pointerParts dest (← xs.toList.mapM operand))
  | .Aggregate kind xs =>
      if let .unit ← srcTy dest then
        if xs.isEmpty && (kind matches .Tuple | .Adt _ 0 _ _ none) then
          return ← put (.operand (.constant result 0))
      let tag ← Translation.aggregateTag dest kind xs.size (← get).closures
      let values ← xs.toList.mapM operand
      if let some (arities,ts) := (← srcTy dest).nominalFields then
        let fields := (ts.drop (arities.take tag).sum).take values.length
        unless fields.length == values.length &&
            (← (fields.zip values).allM fun (i,_,j) => fieldAgrees i j) do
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
  | .Cast .BoxDerefTransmute .. => throw "expected the data field of a Box"
  | .Cast (.PointerCoercion (.ClosureFnPointer _) _) .. =>
      throw "closure reification requires a captureless closure constant"
  | .Cast (.PointerCoercion (.ReifyFnPointer _) _) .. =>
      throw "function reification requires a function item constant"

end Rust.TypedBody.Emit
