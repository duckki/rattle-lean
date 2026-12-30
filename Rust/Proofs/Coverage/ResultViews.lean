-- Local: Propose read shares for pointer fields reached through a result.
module

public import Rust.Proofs.Coverage.ParameterFields
public import Rust.Proofs.Coverage.Positions

@[expose] public section
namespace Rust.Coverage.ResultViews
open Rattle.Language Rattle.Sep.Statements Rust.Storage.Linear Rust.References

variable {D : Declarations}

abbrev Reads := List (Nat × Trail × Ty × Bool)

/-- Follow copies and nested field addresses to a single result.
    A displacement through a dynamic index is not a field projection. -/
def fromResult (defs : List (Local × Statement)) : Nat → Local → Option (Nat × Trail)
  | 0,_ => none
  | fuel+1,x => do
    let [(_,st)] := defs.filter (·.1 == x) | none
    match st with
    | .call _ (.function id []) _ => return (id,[])
    | .assign _ (.operand (.copy y)) => fromResult defs fuel y
    | .assign _ (.address_of p) =>
      let (y,_,_) ← Symbolic.Positions.name p
      let (id,trail) ← fromResult defs fuel y
      return (id,trail ++ VariantCells.trail p)
    | _ => none

/-- An induction variable can start at one provider and advance to
    a field of its current node. Require every assignment to be a
    unique copy chain from that provider or a load through this same
    variable. A recursive edge is a contract on the returned graph.
    The dispatcher must still prove that the root invariant holds on
    entry and after every update. -/
def repeated (defs : List (Local × Statement)) (x : Local) : Option Reads := do
  let writes := defs.filter (·.1 == x)
  guard (writes.length > 1)
  let mut inputs := []
  let mut steps := []
  for (_,st) in writes do
    let value ← match st with
      | .assign _ (.operand (.copy y)) => do
        let source ← ParameterFields.producer defs (defs.length + 1) y
        defs.lookup source
      | other => some other
    match value with
    | .call _ (.function id []) _ => inputs := id :: inputs
    | .assign _ (.load slot) =>
      let (a,ty,_) ← Symbolic.Positions.name slot
      guard (a = x)
      steps := (VariantCells.trail slot,ty) :: steps
    | _ => failure
  let [id] := inputs.eraseDups | none
  return steps.eraseDups.map fun (path,t) => (id,path,t,true)

/-- The two actual dereferences suggest a parent edge and a target
    type. A copy with competing definitions supplies no evidence.
    The dispatcher must independently establish both loads. -/
def propose (f : Rattle.Language.Function) : Reads := Id.run do
  let defs := Footprints.gather Control.definitions f.body
  let get := fun i => do
    let x ← ParameterFields.producer defs (defs.length + 1) i
    defs.lookup x
  let places := Footprints.gather (fun s => match s with
    | .assign _ (.load p) | .assign _ (.address_of p) | .assign _ (.variant_at p) => [p]
    | _ => []) f.body
  let loops := (places.filterMap fun p => (Control.componentPath p).map Prod.fst).eraseDups.flatMap
    fun x => (repeated defs x).getD []
  return (loops ++ places.filterMap fun p => do
    let (i,ty,_) ← Symbolic.Positions.name p
    let .assign _ (.load slot) ← get i | none
    let (a,_,_) ← Symbolic.Positions.name slot
    let (id,trail) ← fromResult defs (defs.length+1) a
    return (id,trail ++ VariantCells.trail slot,ty,false)).eraseDups

/-- A root view can contain several pointers. Choose the target variant
    separately for every active field. Reloading the same pointer now
    refers to the same alternative. A different edge can select another
    variant, including when the two children have identical types. -/
def children (cell : ReadCell) (targets : List (Trail × List Nat)) :
    Option (List ReadCell) := do
  let mut choices := [{cell with edges := []}]
  for (path,keys) in targets do
    if (cell.edges.lookup path).isSome then
      guard (!keys.isEmpty && choices.length * keys.length ≤ 16)
      choices := choices.flatMap fun alt => keys.map fun key =>
        {alt with edges := (path,key) :: alt.edges}
  return choices

def shared : ResultRule → Option (Concrete × List (Trail × Nat))
  | .alternatives [cell] false [] _ =>
    if cell.offset == 0 && cell.domain.isNone && cell.fields.isEmpty then
      some (cell.ty,cell.tags) else none
  | .readable t false => some (t,[])
  | _ => none

/-- Resolve an ordinary product path to the actual byte offset of
    a pointer slot. A variant needs separate evidence of its tag. -/
def slotOffset (D : Declarations) : Concrete → Trail → Option Nat
  | .scalar .non_null,[] => some 0
  | parent,(0,j) :: rest => do
    let part ← Products.lookup D parent j
    return part.offset + (← slotOffset D part.child rest)
  | _,_ => none

/-- Each target needs its own protected cell. Only the requested
    projections acquire edges. An unobserved non-null pointer does
    not by itself imply a readable referent. -/
def build (F : Frame D) (uses : Reads) (base : RegisterTypes) : Option RegisterTypes := do
  guard (!uses.isEmpty && (uses.map fun (i,p,_) => (i,p)).Nodup)
  let mut graph := base.readGraph
  let mut fresh := (base.roots ++ graph.map Prod.fst).foldl max 0 + 1
  let mut roots : List (Nat × Nat) := []
  let mut slots : List (Nat × Concrete × PointerFields) := []
  let mut slotViews : List (Nat × Bool × Concrete) := []
  for id in (uses.map Prod.fst).eraseDups do
    if let .readable parent true := base.returns ⟨id,[]⟩ then
      let mut fields : PointerFields := []
      guard (!base.roots.contains F.locals.length)
      for (owner,path,ty,again) in uses do
        unless id == owner do continue
        guard (!again)
        let offset ← slotOffset D parent path
        let c ← concrete_type D.target F.environment ty
        let key := Linear.fieldKey id offset
        guard ((fields.lookup offset).isNone && (slotViews.lookup key).isNone &&
          (base.nested F.locals.length key).isNone)
        fields := (offset,c,false) :: fields
        slotViews := (key,false,c) :: slotViews
      slots := (id,parent,fields) :: slots
      continue
    let (t,tags) ← shared (base.returns ⟨id,[]⟩)
    let cells ← ParameterFields.readChoices D 0 true (D.limits.max_type_depth+1) t []
    let active := cells.filter fun cell => tags.all cell.tags.contains
    let root := fresh
    fresh := fresh + 1
    let mut targets := []
    for (owner,path,ty,again) in uses do
      unless id == owner do continue
      guard (active.any fun cell => (cell.edges.lookup path).isSome)
      let c ← concrete_type D.target F.environment ty
      if again then
        guard (c = t)
        targets := (path,[root]) :: targets
        continue
      let choices ← ParameterFields.readChoices D fresh false (D.limits.max_type_depth+1) c []
      let keys := (List.range choices.length).map (fresh + ·)
      for (key,choice) in keys.zip choices do
        graph := (key,[{choice with edges := []}]) :: graph
      targets := (path,keys) :: targets
      fresh := fresh + keys.length
    let alternatives := (← active.mapM (children · targets)).flatten
    guard (!alternatives.isEmpty && alternatives.length ≤ 16)
    graph := (root,alternatives) :: graph
    roots := (id,root) :: roots
  let returns := fun (entry : Callee) =>
    match entry.generic_args,roots.lookup entry.id,slots.lookup entry.id with
    | [],some key,_ => ResultRule.graph graph key []
    | [],_,some (parent,fields) => ResultRule.slots parent fields
    | _,_,_ => base.returns entry
  let nested := fun a d =>
    if a == F.locals.length then slotViews.lookup d <|> base.nested a d
    else base.nested a d
  return {base with readGraph := graph,returns,nested}

end Rust.Coverage.ResultViews
