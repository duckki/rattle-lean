-- Local: Instantiate outstanding call effects at their original MIR blocks.
module

public import Rust.Translation.Projection.AssertFailed

@[expose] public section
namespace Rust.Translation.Import
open Miri.MIR

/-- The resolver is scoped to one instantiated function. The caller must
    justify the selected implementation, result origins and both exit effects.
    A missing answer leaves the original request pending. -/
abbrev SiteResolver := PendingCall → Option CallSummary

/-- Keep the source block separate from the resolver answer. The
    unsplit site and both possible outcome rows have that same key.
    Computing the key does not require evaluating the route. -/
def siteRequests (f : Rust.MIR.Function) (info : BorrowInfo)
    (routes : Option (Rust.MIR.Function × Families) := routeInput f info.indices info.callReborrows) :
    List (BasicBlockId × Option PendingCall) :=
  match routes with
  | none => []
  | some (body,families) =>
    let src := f.calls
    let n := src.body.basicBlocks.size
    let split := info.splitUnwind src
    (List.range (3 * n)).map fun row =>
      let owner := if row < n then row else (row - n) / 2
      (owner,do
        let (b,_) ← Projection.sourceBlock src row split
        let block ← src.body.basicBlocks[b]?
        guard (block.terminator.kind matches .Call .. | .InlineAsm ..)
        (checkedRoutePlan body families info row).bind (·.pending))

/-- Install a scoped contract only for the block that produced the
    request. Unanswered requests remain visible to the separate
    obligation resolver. -/
def siteAnswers (f : Rust.MIR.Function) (info : BorrowInfo) (resolve : SiteResolver)
    (routes : Option (Rust.MIR.Function × Families) := routeInput f info.indices info.callReborrows) :=
  (siteRequests f info routes).map fun (owner,request) =>
    (owner,do
      let p ← request
      guard (p.block == owner)
      resolve p)

def siteAnswer {α : Type} (p : BasicBlockId × Option α) :=
  p.2.map fun answer => (p.1,answer)

/-- Preserve the holes when checking a proposed table. Only successful
    answers contribute to the ordered effect table. -/
def siteRows {α : Type} (f : Rust.MIR.Function) (info : BorrowInfo)
    (resolve : PendingCall → Option α)
    (routes : Option (Rust.MIR.Function × Families) := routeInput f info.indices info.callReborrows) :
    List (Option (BasicBlockId × α)) :=
  (siteRequests f info routes).map fun (_,request) => do
    let p ← request
    return (p.block,← resolve p)

def siteTable {α : Type} (f : Rust.MIR.Function) (info : BorrowInfo)
    (resolve : PendingCall → Option α) : Array (BasicBlockId × α) :=
  ((siteRows f info resolve).filterMap id).toArray

def siteLookup {α : Type} (rows : List (BasicBlockId × Option α)) (b : BasicBlockId) :=
  rows.findSome? fun entry => if entry.1 == b then entry.2 else none

theorem siteLookup_eq {α : Type} (rows : List (BasicBlockId × Option α)) (b : BasicBlockId) :
    siteLookup rows b =
      (((rows.map siteAnswer).filterMap id).toArray.find? (·.1 == b)).map Prod.snd := by
  simp only [List.find?_toArray]
  unfold siteLookup
  induction rows with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨i,_ | answer⟩ := entry <;>
      cases h : i == b <;>
        simp only [List.findSome?_cons,List.map_cons,List.filterMap_cons,siteAnswer,
          Option.map_some,Option.map_none,id_eq,List.find?_cons,h,ite_true,ite_false,
          Bool.false_eq_true,ih]

def supplySites (info : BorrowInfo) (lookup : BasicBlockId → Option CallSummary) : BorrowInfo :=
  {
    info with
      call := fun b id => info.call b id <|> lookup b
      method := fun b tr slot => info.method b tr slot <|> lookup b
      indirect := fun b => info.indirect b <|> lookup b
      assembly := fun b => info.assembly b <|> lookup b
  }

def applySiteContracts (info : BorrowInfo) (table : Array (BasicBlockId × CallSummary)) : BorrowInfo :=
  supplySites info (fun b => (table.find? (·.1 == b)).map Prod.snd)

/-- Kernel replay of a single block need only resolve that block. -/
def withSiteContracts (f : Rust.MIR.Function) (info : BorrowInfo) (resolve : SiteResolver)
    (routes : Option (Rust.MIR.Function × Families) := routeInput f info.indices info.callReborrows)
    : BorrowInfo :=
  supplySites info (siteLookup (siteAnswers f info resolve routes))

def compiledSites (f : Rust.MIR.Function) (info : BorrowInfo) (resolve : SiteResolver)
    (routes : Option (Rust.MIR.Function × Families) := routeInput f info.indices info.callReborrows)
    : BorrowInfo :=
  applySiteContracts info (((siteAnswers f info resolve routes).map siteAnswer).filterMap id).toArray

/-- The scanner computes all answers once. Preserve order, including
    the first successful answer when both outcomes mention a site. -/
@[csimp] theorem withSiteContracts_eq : @withSiteContracts = @compiledSites := by
  funext f info resolve routes
  exact congrArg (supplySites info) (funext (siteLookup_eq (siteAnswers f info resolve routes)))

/-- A failed dynamic type test can suggest an empty optional result.
    Trace the tested reference to a unique unsizing and compare the
    original payload slot with the requested one. Distinct slots do
    not prove a runtime mismatch. The provider must attest absence. -/
def OpenItem.failedTypeTest (item : OpenItem) (src : Rust.MIR.Function)
    (block : BasicBlock) : Option (LocalId × Nat) := do
  let .Call fn #[arg] ⟨result,#[]⟩ (some next) .. := block.terminator.kind | none
  let ref ← (← item.types[← Projection.callOperandType src fn]?).function
  guard (ref.definition >= 2 ^ 32 && !ref.hasLocalBody?.getD false &&
    ref.path == "<(dyn std::any::Any + 'static)>::downcast_ref")
  let .Move ⟨self,#[]⟩ := arg.operand | none
  let .Ref _ .Shared ⟨ptr,#[.Deref]⟩ ← localValue src self | none
  let .Cast .BoxDerefTransmute (.Copy ⟨owner,#[.Field 0 _]⟩) _ ← localValue src ptr | none
  let .Cast (.PointerCoercion .Unsize _) srcBox parent ← localValue src owner | none
  let .boxed obj ← src.types[parent]? | none
  guard ((← item.types[obj]?).objectInterface?.isSome)
  guard (src.types[← src.body.locals[self]?]? == some (.ref .Not obj))
  let .boxed actual ← src.types[← Projection.callOperandType src srcBox]? | none
  let .aggregate .option [t] ← src.types[← src.body.locals[result]?]? | none
  let .ref .Not requested ← src.types[t]? | none
  guard (actual != requested)
  return (result,next)

/-- A map can forward the empty case if it consumes the test's
    sole result binding on its success edge. Both calls must attest
    the absence of every optional reference on normal return. -/
def OpenItem.emptyOption (item : OpenItem) (src : Rust.MIR.Function)
    (j : BasicBlockId) : Bool := (do
  let block ← src.body.basicBlocks[j]?
  if (item.failedTypeTest src block).isSome then return true
  let .Call fn #[arg,_] _ (some _) .. := block.terminator.kind | none
  let ref ← (← item.types[← Projection.callOperandType src fn]?).function
  guard (ref.definition >= 2 ^ 32 && !ref.hasLocalBody?.getD false &&
    ref.path == "std::option::Option::<T>::map")
  let .Move ⟨i,#[]⟩ := arg.operand | none
  guard (i > src.body.argumentCount &&
    (localChanges src).countP (fun (x : LocalId × LocalChange) => x.1 == i) == 1)
  return src.body.basicBlocks.any fun b => item.failedTypeTest src b == some (i,j)).getD false

/-- Optional contracts for the pinned library. Selecting this resolver assumes
    that callbacks preserve projected reference cells on both exits and that
    each listed view borrows the receiver. Trait implementations requiring
    other effects must supply their own site resolver. -/
def OpenItem.libraryContract (item : OpenItem) (f : Rust.MIR.Function) (p : PendingCall)
    : Option CallSummary := do
  let t ← p.directType
  let ref ← (← item.types[t]?).function
  guard (ref.definition >= 2 ^ 32 && !ref.hasLocalBody?.getD false)
  let src := f.calls
  let block ← src.body.basicBlocks[p.block]?
  let .Call _ ops dst (some _) .. := block.terminator.kind | none
  let out ← Projection.callOperandType src (.Copy dst)
  let result ← src.types[out]?
  let receiver := do
    let op ← ops[0]?
    let ty ← Projection.callOperandType src op.operand
    src.types[ty]?
  let args := p.shape.arguments
  let results := p.shape.results
  match ref.path with
  | "std::cmp::PartialEq::eq" | "std::cmp::PartialEq::ne" =>
      guard (ops.size == 2 && result == .bool && results.isEmpty)
      for op in ops do
        let .ref .Not _ ← src.types[← Projection.callOperandType src op.operand]? | none
      return {returns := []}
  | "std::fmt::Arguments::<'a>::new"
  | "std::string::ToString::to_string"
  | "std::result::Result::<T, E>::is_ok"
  | "std::result::Result::<T, E>::is_err"
  | "std::sync::Arc::<T, A>::strong_count"
  | "std::option::Option::<T>::is_some"
  | "std::option::Option::<T>::is_none"
  | "std::cmp::PartialOrd::lt"
  | "std::cmp::PartialOrd::le"
  | "std::cmp::PartialOrd::gt"
  | "std::cmp::PartialOrd::ge"
  | "std::cmp::Ord::cmp"
  | "std::fmt::Write::write_fmt" =>
      guard results.isEmpty
      return {returns := []}
  | "std::cell::Cell::<T>::new" | "std::cell::RefCell::<T>::new" =>
      let #[arg] := ops | none
      let (index,inner) ←
        match result with
        | .aggregate (.adt "std::cell::Cell" [1]) [t] => some (0,t)
        | .aggregate (.adt "std::cell::RefCell" [2]) [_,t] => some (1,t)
        | _ => none
      let .aggregate (.adt "std::cell::UnsafeCell" [1]) [payload] ← src.types[inner]?
      | none
      guard (Projection.callOperandType src arg.operand == some payload)
      let actual ← inputSlot src .whole arg.operand
      let paths ← belowSlot src actual
      let target := fun q => Borrow.Places.field index ++ Borrow.Places.field 0 ++ q
      guard (paths.map target == results)
      return {returns := paths.map fun q => ((0,q),target q)}
  | "std::cell::Cell::<T>::get" | "std::cell::Cell::<T>::set" =>
      let .ref .Not ty ← receiver | none
      let .aggregate (.adt "std::cell::Cell" [1]) [inner] ← src.types[ty]? | none
      let .aggregate (.adt "std::cell::UnsafeCell" [1]) [payload] ← src.types[inner]?
      | none
      let fields ← shape src src.types.size payload
      guard (fields.all (·.family.isNone))
      let paths := fields.map (·.path)
      let cell :=
        fun q => .behind :: (Borrow.Places.field 0 ++ Borrow.Places.field 0 ++ q)
      let base ← inputSlot src .whole (← ops[0]?).operand
      guard ((← belowSlot src base) == [] :: paths.map cell)
      if ref.path == "std::cell::Cell::<T>::get" then
        guard (ops.size == 1 && payload == out && paths == results)
        return {returns := paths.map fun q => ((0,cell q),q)}
      guard (ops.size == 2 && result == .unit && results.isEmpty)
      let arg := (← ops[1]?).operand
      guard (Projection.callOperandType src arg == some payload)
      if paths.isEmpty then return {returns := []}
      let value ← inputSlot src .whole arg
      guard ((← belowSlot src value) == paths && base.1 != value.1)
      -- set replaces before dropping the old value. A panicking destructor
      -- can expose the same write on the cleanup edge.
      let writes := paths.map fun q => ((1,q),(0,cell q))
      return {returns := [], installs := writes, unwind := some {installs := writes}}
  | "std::ops::Deref::deref"
  | "std::ops::DerefMut::deref_mut"
  | "std::ops::Index::index"
  | "std::ops::IndexMut::index_mut" =>
      let .ref .. ← receiver | none
      let .ref .. := result | none
      guard ((← args.head?).contains [] && results == [[]])
      return {returns := [], views := [{source := (0,[]), returns := [([],[])]}]}
  | "std::boxed::Box::<T>::new_uninit" =>
      let .boxed elem := result | none
      guard (ops.isEmpty && (src.types[elem]? matches some (.maybeUninit _)))
      let fields ← registerShape src p.shape.destination.1
      for path in results do
        let c ← fields.find? (·.path == p.shape.destination.2 ++ path)
        guard (c.variants.any (p.shape.destination.2.isPrefixOf ·))
      return {returns := [], inactive := results}
  | "std::iter::Iterator::map"
  | "std::iter::Iterator::filter"
  | "std::iter::Iterator::filter_map"
  | "std::iter::Iterator::inspect" =>
      let .aggregate (.adt name [2]) [first,second] := result | none
      let #[iter,callback] := ops | none
      guard
        ([
            "std::iter::Map",
            "std::iter::Filter",
            "std::iter::FilterMap",
            "std::iter::Inspect"
          ].contains
          name)
      -- Both operands are stored, with no callback invocation at construction.
      let mut links := []
      for op in [iter,callback], ty in [first,second], i in [:2] do
        guard (Projection.callOperandType src op.operand == some ty)
        let paths ←
          match inputSlot src .whole op.operand with
          | some root => belowSlot src root
          | none => do
              guard (← shape src src.types.size ty).isEmpty
              pure []
        for q in paths do
          links := ((i,q),Borrow.Places.field i ++ q) :: links
      guard (links.reverse.map Prod.snd == results)
      return {returns := links.reverse}
  | "core::slice::<impl [T]>::iter"
  | "core::slice::<impl [T]>::iter_mut"
  | "std::iter::IntoIterator::into_iter" =>
      let #[arg] := ops | none
      if Projection.callOperandType src arg.operand == some out then
        let actual ← inputSlot src .whole arg.operand
        guard ((← belowSlot src actual) == results)
        return {returns := results.map fun path => ((0,path),path)}
      let .ref m ty ← receiver | none
      let elem ←
        match ← src.types[ty]? with
        | .slice t | .array t _ => some t
        | _ => none
      let .aggregate (.adt name [3]) [_,endPtr,marker] := result | none
      guard (name == (if m == .Mut then "std::slice::IterMut" else "std::slice::Iter"))
      guard (src.types[endPtr]? == some (.raw m elem))
      let hidden ← (← item.types[marker]?).hidden?
      guard (src.types[hidden]? == some (.ref m elem))
      -- Only an inactive marker permits this summary. For a projected
      -- shared lender require an explicit transfer from the source slice.
      let [path] := results | none
      let fields ← registerShape src p.shape.destination.1
      let c ← fields.find? (·.path == p.shape.destination.2 ++ path)
      let some (i,_) := c.family | none
      guard (i == marker && src.types[i]? == some .borrowMarker)
      return {returns := [], inactive := [path]}
  | "core::fmt::rt::Argument::<'_>::new_lower_hex"
  | "core::fmt::rt::Argument::<'_>::new_pointer"
  | "core::fmt::rt::Argument::<'_>::new_display"
  | "core::fmt::rt::Argument::<'_>::new_debug" =>
      -- The payload is a raw pointer plus an empty PhantomData marker.
      -- The external contract owns the raw pointer's lifetime obligation.
      let .ref .Not _ ← receiver | none
      guard (ops.size == 1 && !results.isEmpty)
      let fields ← registerShape src p.shape.destination.1
      for path in results do
        let c ← fields.find? (·.path == p.shape.destination.2 ++ path)
        let some (i,_) := c.family | none
        guard (src.types[i]? == some .borrowMarker)
      return {returns := [], inactive := results}
  | "std::cell::RefCell::<T>::borrow" | "std::cell::RefCell::<T>::borrow_mut" =>
      let .ref .Not ty ← receiver | none
      let .aggregate (.adt "std::cell::RefCell" _) _ ← src.types[ty]? | none
      let .aggregate (.adt name _) _ := result | none
      guard (ops.size == 1 && (name == "std::cell::Ref" || name == "std::cell::RefMut"))
      let fields ← registerShape src p.shape.destination.1
      let mut inactive := []
      let mut flags := []
      for path in results do
        let c ← fields.find? (·.path == p.shape.destination.2 ++ path)
        if let some (i,_) := c.family then
          guard (src.types[i]? == some .borrowMarker)
          inactive := path :: inactive
        else
          guard (!c.mutable)
          flags := path :: flags
      -- Ref and RefMut both hold a shared reference to the borrow flag.
      let [flag] := flags | none
      return {
        returns := [], inactive, views := [{source := (0,[]), returns := [(flag,[])]}]
      }
  | "std::clone::Clone::clone" =>
      let .ref .Not ty ← receiver | none
      guard (ops.size == 1 && ty == out)
      if results.isEmpty then return {returns := []}
      let .ref .Not _ := result | none
      guard (results == [[]] && (← args.head?).contains [.behind])
      return {returns := [((0,[.behind]),[])]}
  | "std::option::Option::<T>::unwrap"
  | "std::result::Result::<T, E>::unwrap"
  | "std::option::Option::<T>::expect"
  | "std::result::Result::<T, E>::expect" =>
      let root ←
        match ← receiver with
        | .aggregate .option [ty] => do
            guard (ty == out)
            pure (.right :: Borrow.Places.field 0)
        | .aggregate .result [ty,_] => do
            guard (ty == out)
            pure (Borrow.Places.field 0)
        | _ => none
      -- Only the successful variant reaches the normal successor.
      let actual ← inputSlot src .whole (← ops[0]?).operand
      let fields ← belowSlot src actual
      guard (results.all fun path => fields.contains (root ++ path))
      return {returns := results.map fun path => ((0,root ++ path),path)}
  | "std::future::IntoFuture::into_future"
  | "std::convert::Into::into"
  | "std::convert::From::from" =>
      let #[arg] := ops | none
      guard (Projection.callOperandType src arg.operand == some out)
      let actual ← inputSlot src .whole arg.operand
      guard ((← belowSlot src actual) == results)
      return {returns := results.map fun path => ((0,path),path)}
  | _ => none

/-- A separate opt-in scope assumption for calls that have neither a projected
    return component nor a cell under a dereference to install into. The
    caller must exclude escapes into external storage or retained views.
    No implementation identity is inferred from a trait name. -/
def OpenDocument.scopedCall (doc : OpenDocument) (item : OpenItem)
    (f : Rust.MIR.Function) (p : PendingCall)
    : Option CallSummary := do
  let t ← p.directType
  let ref ← (← item.types[t]?).function
  guard (ref.definition >= 2 ^ 32 || (doc.localBody item t).isSome)
  let src := f.calls
  let .fnDef (.direct ..) ← src.types[t]? | none
  guard (p.shape.results.isEmpty)
  let block ← src.body.basicBlocks[p.block]?
  let .Call _ ops _ _ .. := block.terminator.kind | none
  -- Check the actual formal operands, including constants. Input events
  -- alone omit constants and can include reads of index expressions.
  for arg in ops do
    let ty ← Projection.callOperandType src arg.operand
    let fields ← shape src src.types.size ty
    guard (fields.all fun c => c.family.isNone && !c.path.contains .behind)
  guard (p.shape.arguments.flatten.all fun path => !path.contains .behind)
  return {returns := []}

open Rust.Borrow.Places Rust.Borrow.Flow in
/-- Follow an individual result through uniquely assigned temporaries.
    Resolve each step using the projected component links. Ambiguous
    writes, reassignment of a formal or a call on this chain fail. -/
def OpenItem.resultSource (callee : OpenItem) (body : Rust.MIR.Function) (path : Path) :
    Option Slot := do
  let count := body.body.argumentCount
  let mut slot : Slot := (count,path)
  for _ in [:body.body.locals.size] do
    if slot.1 < count then
      -- A reassigned formal no longer names the entry origin.
      for bb in body.body.basicBlocks do
        if let .Call _ _ dst .. := bb.terminator.kind then
          guard (dst.localId != slot.1 + 1)
        for st in bb.statements do
          if let .Assign dst _ := st.kind then guard (dst.localId != slot.1 + 1)
      return slot
    let localId := Rust.MIR.sourceLocal count slot.1
    let mut origin := none
    for bb in body.body.basicBlocks, i in [:body.body.basicBlocks.size] do
      match bb.terminator.kind with
      | .Call _ _ dst .. => guard (dst.localId != localId)
      | .InlineAsm .. | .TailCall .. | .Yield .. => none
      | _ => pure ()
      for st in bb.statements do
        let .Assign dst value := st.kind | continue
        if dst.localId != localId then continue
        guard (dst.projection.isEmpty && origin.isNone)
        guard (value matches .Use .. | .Aggregate ..)
        let routes ← assignment body callee.borrowInfo i 0 dst value
        let [source] :=
          (routes.flatMap fun (_,r) => r.links).filterMap
            (fun (s,d) => if d == slot then some s else none)
        | none
        origin := some source
    slot ← origin
  none
open Rust.Borrow.Places Rust.Borrow.Flow in
/-- Trace a single returned component backwards through uniquely assigned
    whole locals. Calls may compute unrelated fields. A call result, ambiguous
    assignment or missing input origin on this chain leaves the site open.
    As for scopedCall, absence of alias writes and escapes is a premise. -/
def OpenDocument.capturedOrigin (doc : OpenDocument) (item : OpenItem)
    (f : Rust.MIR.Function) (p : PendingCall)
    : Option CallSummary := do
  let [path] := p.shape.results | none
  let callee ← doc.localBody item (← p.directType)
  let body ← callee.borrowFunction.toOption
  let count := body.body.argumentCount
  let src := f.calls
  let block ← src.body.basicBlocks[p.block]?
  let .Call _ args _ (some _) .. := block.terminator.kind | none
  guard
    (args.size == count && body.body.basicBlocks.any (·.terminator.kind matches .Return))
  guard (p.shape.arguments.flatten.all fun q => !q.contains .behind)
  let slot ← callee.resultSource body path
  let arg ← args[slot.1]?
  let input ← inputSlot src .whole arg.operand
  guard ((← belowSlot src input).contains slot.2)
  guard (slot.2.isEmpty)
  let .ref .Not _ ← src.types[← Projection.callOperandType src arg.operand]? | none
  let .ref .Not _ ← body.types[← body.body.locals[slot.1 + 1]?]? | none
  return {returns := [(slot,path)]}

end Rust.Translation.Import
