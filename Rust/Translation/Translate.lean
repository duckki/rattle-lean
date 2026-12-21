-- Local: Translation from lean-miri syntax to Rattle typed bodies.
module

public import Rust.Translation.TypedBody
public import Rattle.Tools.MIR.Link

@[expose] public section
namespace Rust.TypedBody

def promotion (f : MIR.Function) (id : Nat) (data : MIR.Promotion)
    : Except String Rattle.Language.Static := do
  let scalar :=
    fun (t : Nat) => do
      match f.types[t]? with
      | some .bool => pure Rattle.Language.Ty.bool
      | some (.int k) => pure (Translate.integer k)
      | some (.float fmt) => pure (.float fmt)
      | _ => throw "unsupported promoted scalar"
  let check :=
    fun (t : Rattle.Language.Ty) (n : Nat) => do
      match t with
      | .bool =>
          unless n < 2 do
            throw "invalid promoted bool"
      | .float fmt =>
          unless Rattle.Language.is_pattern fmt n do
            throw "invalid promoted float"
      | .int k =>
          unless n < 2 ^ Rattle.Language.width k do
            throw "invalid promoted integer"
      | .usize | .isize =>
          unless n < 2 ^ 64 do
            throw "invalid promoted word"
      | _ => throw "invalid promoted scalar"
  if let .scalar bits := data.initial then
    let t ← scalar data.pointee
    check t bits
    return ⟨id,[],t,.scalar_constant t bits,false⟩
  let some (.array e n) := f.types[data.pointee]? | throw "expected promoted array"
  let elem ← scalar e
  let ty := Rattle.Language.Ty.array elem n
  match data.initial with
  | .array values =>
      unless n == values.length do
        throw "inconsistent promoted array length"
      let mut xs := Rattle.Language.Constants.no_constants
      for v in values.reverse do
        check elem v
        xs := .next_constant (.scalar_constant elem v) xs
      return ⟨id,[],ty,.aggregate_constant ty 0 xs,false⟩
  | .repeat bits =>
      check elem bits
      return ⟨id,[],ty,.repeat_constant ty n (.scalar_constant elem bits),false⟩
  | .scalar _ => throw "expected array initializer"

/-- Link only successfully lowered functions, keeping the adapter's declaration IDs. -/
def assemble (crate : MIR.Crate) (items : List (Option Rattle.Language.Function))
    : Except String Rattle.MIR := do
  let workers := Translate.workers crate
  let (needs,instances) ← Emit.signatures crate
  unless items.length == crate.size + workers.length + 2 * instances.length do
    throw "wrong number of lowered functions"
  let mut functions := #[]
  for src in crate, item in items, id in [:crate.size] do
    let some f := item | throw s!"{src.name}: lowering rejected function {id}"
    functions := functions.push (Rattle.Named.mk id src.name f)
  let layouts := Emit.layouts crate (!workers.isEmpty)
  let glue := Translate.workerBase crate + workers.length
  let base := glue + 2 * instances.length
  if crate.any (fun f => f.types.any (fun t => t matches .fnDef (.rangeNext _))) then
    let some r := layouts.idxOf? .range | throw "missing range type"
    let some o := layouts.idxOf? .option | throw "missing option type"
    functions :=
      functions.push ⟨crate.size, "Range::next", rangeNext (base + r) (base + o)⟩
  for id in workers, item in items.drop crate.size, k in [:workers.length] do
    let some src := crate[id]? | throw "missing unwind source"
    let some f := item | throw s!"{src.name}: lowering rejected unwind entry"
    functions := functions.push ⟨Translate.workerBase crate + k,s!"{src.name}::unwind",f⟩
  let mut decls :=
    layouts.toList.zipIdx.map
      fun (kind, i) =>
        Rattle.Named.mk (base + i) s!"type_{i}"
          (Rattle.Codec.Declaration.type_definition (Translate.layout kind))
  if crate.any (fun f => f.types.any (· matches .slice _)) then
    let lang := languageItems (base + layouts.size)
    let slice := {Rust.sliceRef with generics := ⟨1,[]⟩}
    decls :=
      decls
      ++ [
        ⟨lang.ref_slice,"RefSlice",.type_definition slice⟩,
        ⟨lang.mut_slice,"MutSlice",.type_definition slice⟩
      ]
  let first := base + layouts.size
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
  let mut staticId := Emit.implBase first + instances.length
  for f in crate do
    for data in f.promotions, i in [:f.promotions.size] do
      let st ← promotion f staticId data
      decls := decls ++ [⟨staticId,s!"{f.name}::promoted[{i}]",.static st⟩]
      staticId := staticId + 1
  let traits := Translate.implementations crate
  for impl in traits, k in [:traits.length] do
    let mut methods := #[]
    let mut reporting := #[]
    let id :: _ := impl.methods | throw "empty implementation"
    let some head := crate[id]? | throw "missing trait method"
    let mut count := head.parameters
    for id in impl.methods do
      let some f := crate[id]? | throw "missing trait method"
      let some n := workers.idxOf? id | throw "missing method unwind entry"
      unless f.parameters == head.parameters do
        throw "inconsistent receiver parameters"
      -- Receiver arguments are shared. Each method gets exactly its own
      -- additional drop witnesses, identically for its unwinding entry.
      let some drops := needs[id]? | throw "missing method requirements"
      let ps := List.range f.parameters ++ List.range' count drops.length
      count := count + drops.length
      methods := methods.push (id,ps)
      reporting := reporting.push (Translate.workerBase crate + n,ps)
    let decl : Rattle.Language.Impl :=
      ⟨impl.trait,⟨count + 1,[]⟩,[count],[],(methods ++ reporting).toList⟩
    decls := decls ++ [⟨staticId + k,s!"Trait_impl_{k}",.impl decl⟩]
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
