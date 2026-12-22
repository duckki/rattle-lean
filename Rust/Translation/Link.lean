-- Local: Link lowered typed bodies and generated declarations into executable Rattle MIR.
module

public import Rust.Translation.Emit.TypedBody
public import Rust.Translation.Emit.InlineAsm
public import Rust.Translation.Emit.Iterators
public import Rattle.Tools.MIR.Link

@[expose] public section
namespace Rust.TypedBody

/-- Link only successfully lowered functions, keeping the adapter's declaration IDs. -/
def assemble (crate : MIR.Crate) (items : List (Option Rattle.Language.Function))
    : Except String Rattle.MIR := do
  let workers := Translation.workers crate
  let (needs,instances) ← Emit.signatures crate
  let adapters := Translation.closureAdapters crate
  let owned := Translation.ownedTraits crate
  let extra := (!owned.isEmpty).toNat
  unless items.length
          == crate.size
              + workers.length
              + 2 * instances.length
              + adapters.length
              + extra do
    throw "wrong number of lowered functions"
  let mut functions := #[]
  for src in crate, item in items, id in [:crate.size] do
    let some f := item | throw s!"{src.name}: lowering rejected function {id}"
    functions := functions.push (Rattle.Named.mk id src.name f)
  let layouts := Emit.layouts crate (!workers.isEmpty)
  let glue := Translation.workerBase crate + workers.length
  let shims := glue + 2 * instances.length
  let release := shims + adapters.length
  let base := release + extra
  if crate.any (fun f => f.types.any (fun t => t matches .fnDef (.rangeNext _))) then
    let some r := layouts.idxOf? .range | throw "missing range type"
    let some o := layouts.idxOf? .option | throw "missing option type"
    functions :=
      functions.push
        ⟨crate.size, "Range::next", Translation.rangeNext (base + r) (base + o)⟩
  for id in workers, item in items.drop crate.size, k in [:workers.length] do
    let some src := crate[id]? | throw "missing unwind source"
    let some f := item | throw s!"{src.name}: lowering rejected unwind entry"
    functions :=
      functions.push ⟨Translation.workerBase crate + k,s!"{src.name}::unwind",f⟩
  let first := base + layouts.size
  let mut decls :=
    (typeDefinitions crate layouts base).map
      fun (id,name,defn) =>
        Rattle.Named.mk id name (Rattle.Codec.Declaration.type_definition defn)
  let mut rest := items.drop (crate.size + workers.length)
  for k in [:instances.length] do
    let some a :: some b :: tail := rest | throw "lowering rejected drop implementation"
    rest := tail
    let id := glue + 2 * k
    let count := a.generics.parameter_count
    let ps := List.range count
    let impl : Rattle.Language.Impl :=
      ⟨(languageItems first).drop,⟨count + 1,[]⟩,[count],[],[(id,ps),(id + 1,ps)]⟩
    functions := functions.push ⟨id,s!"Drop::{k}",a⟩
    functions := functions.push ⟨id + 1,s!"Drop::{k}::unwind",b⟩
    decls := decls ++ [⟨Emit.implBase first + k,s!"Drop_impl_{k}",.impl impl⟩]
  for id in adapters, item in rest, k in [:adapters.length] do
    let some f := item | throw "lowering rejected closure adapter"
    functions := functions.push ⟨shims + k,s!"closure_adapter_{id}",f⟩
  if !owned.isEmpty then
    let some (some f) := rest[adapters.length]? | throw "lowering rejected object drop"
    functions := functions.push ⟨release,"BoxDyn::drop",f⟩
  let firstStatic := Emit.implBase first + instances.length
  let mut staticId := firstStatic
  let mut named : List (String × Rattle.Language.Static) := []
  for f in crate do
    for data in f.promotions, i in [:f.promotions.size] do
      let id := staticId
      staticId := staticId + 1
      if let .named name writable value := data.initial then
        let st ←
          Emit.promotion crate firstStatic base layouts f id {data with initial := value}
        let st := {st with writable}
        if let some old := named.lookup name then
          unless old == {st with id := old.id} do
            throw s!"conflicting static {name}"
          continue
        named := (name,st) :: named
        decls := decls ++ [⟨id,name,.static st⟩]
      else
        let st ← Emit.promotion crate firstStatic base layouts f id data
        decls := decls ++ [⟨id,s!"{f.name}::promoted[{i}]",.static st⟩]
  let traits := Translation.implementations crate
  for impl in traits, k in [:traits.length] do
    let mut methods := #[]
    let mut reporting := #[]
    let id :: _ := impl.methods | throw "empty implementation"
    let some head := crate[id]? | throw "missing trait method"
    let mut count := head.receiverParams.length
    for id in impl.methods do
      let some f := crate[id]? | throw "missing trait method"
      let some n := workers.idxOf? id | throw "missing method unwind entry"
      let base := f.receiverParams.length
      unless base == head.receiverParams.length do
        throw "inconsistent receiver parameters"
      -- Receiver arguments are shared. Each method gets exactly its own
      -- additional drop witnesses, identically for its unwinding entry.
      let some drops := needs[id]? | throw "missing method requirements"
      -- Rattle appends the method substitution at the call site.
      let nDrops := (drops.filter f.receiverParams.contains).length
      let ps := List.range base ++ List.range' count nDrops
      count := count + nDrops
      methods := methods.push (id,ps)
      reporting := reporting.push (Translation.workerBase crate + n,ps)
    if owned.contains impl.trait then
      -- The final two arguments are the drop witness and Self. The
      -- shared release method receives them in the opposite order.
      reporting := reporting.push (release,[count + 1,count])
      count := count + 1
    -- The observable parts are Self, the associated types in declaration
    -- order, their drop witnesses and their bounds. Receiver substitutions
    -- belong only to the implementation's method entries.
    let parts := 1 + 2 * impl.associated + impl.bounds
    let decl : Rattle.Language.Impl :=
      ⟨
        impl.trait,
        ⟨count + parts,[]⟩,
        List.range' count parts,[],(methods ++ reporting).toList
      ⟩
    decls := decls ++ [⟨staticId + k,s!"Trait_impl_{k}",.impl decl⟩]
  let locals ← Emit.threadLocals firstStatic base layouts crate
  let start := staticId + traits.length
  for ((id,_,t,_),k) in locals.zipIdx do
    decls := decls ++ [⟨start + k,s!"thread_local_{id}",.thread_local t⟩]
  for ((id,_,_,initial),k) in locals.zipIdx do
    if !initial.zero then
      decls :=
        decls ++ [⟨start + locals.length + k,s!"ready_{id}",.thread_local ⟨[],.bool⟩⟩]
  -- IDs are allocated in increasing order, with gaps for optional items.
  -- Checking adjacent IDs is linear and reduces in kernel proofs about crates.
  let ids := functions.toList.map (·.id) ++ decls.map (·.id)
  for a in ids, b in ids.tail do
    unless a < b do
      throw s!"expected increasing item IDs, got {a} then {b}"
  return ⟨none, ⟨128⟩, none, functions.toList, decls, []⟩

/-- Keep the source correspondence alongside the linked output for path proofs. -/
def translateWithBodies (crate : MIR.Crate) : Except String (Rattle.MIR × Module) := do
  let m ← ofCrate crate
  return (← assemble crate m.lower, m)

def translate (crate : MIR.Crate) : Except String Rattle.MIR :=
  Prod.fst <$> translateWithBodies crate

end Rust.TypedBody

/-- Rust runtime MIR goes through Rattle typed bodies and the ordinary Rattle lowerer. -/
abbrev Rust.translate := Rust.TypedBody.translate
