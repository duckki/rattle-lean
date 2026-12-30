-- Local: Check a Rattle entry with a finite table of projected source accesses.
module

public import Rust.Proofs.Coverage.Callers

@[expose] public section
namespace Rust.Coverage.SourceRows
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places
open Rattle.Language (Function)

/-- Information attached to one source control-flow point. A row contains
    no proposed loan ends, inferred register facts or proof results. -/
structure Row where
  arm : Nat
  returning : Bool
  events : List Event
  next : List Nat
  routes : List (Nat × Route)

abbrev Table := List (Nat × Row)

section
open Rust.Translation Rust.Translation.Import

/-- The two original computations have distinct failure conditions.
    In particular, having a normalized body need not imply success of
    the family analysis. Check both results before replaying any row. -/
abbrev Inputs := Option MIR.Function × Option (MIR.Function × Families)

def inputs (root : LinkedRoot) : Inputs :=
  let src := root.projected[0]?
  let info := root.info
  (src.bind fun m => eventInput m info,
   src.bind fun m => routeInput m info.indices info.callReborrows)

/-- Use the same block checks on a shared body. The only changes to
    the base projection are the two precomputed inputs to the row
    functions. Original arm mapping and return facts remain in force. -/
def replayBase (split : Bool) (root : LinkedRoot) (mode : Modes)
    (out : OutlivesResult) (omitted : Control.Omissions) (data : Inputs) : Translation.Projection :=
  let evidence : BorrowEvidence := {
    permissions := permissions mode, outlives := out, info := root.info }
  let raw := evidence.project root.projected 0
  let metadata := {raw.metadata with routes := routesFrom data.2 root.info}
  let rows := eventsFrom root.info.splitUnwind data.1 root.info
  let width := 3 * ((root.projected[0]?).map (·.calls.body.basicBlocks.size)).getD 0
  let p : Translation.Projection := if split then
      -- No flags have been introduced at this point.
      let count := width * 3 ^ evidence.flags.length
      ⟨metadata.distinguish count,metadata.alternatives count rows⟩
    else ⟨metadata,rows⟩
  Scan.restrictEdges p omitted

theorem replayBase_eq (split : Bool) (root : LinkedRoot) (mode : Modes)
    (out : OutlivesResult) (omitted : Control.Omissions) :
    replayBase split root mode out omitted (inputs root) =
      Scan.baseProjection split root mode out omitted := by
  have route : routesFrom (inputs root).2 root.info =
      (Translation.Projection.routeRows root.projected[0]? root.info).lookup := by
    unfold inputs
    cases root.projected[0]? <;> rfl
  have events : eventsFrom root.info.splitUnwind (inputs root).1 root.info =
      fun b => root.projected[0]?.bind (fun src => sourceEvents src root.info b) := by
    unfold inputs
    cases root.projected[0]? <;> rfl
  unfold replayBase
  rw [route,events]
  cases split <;> rfl

end

/-- A replay hint may replace a computation only after the kernel
    has compared the entire row, including its logical arm, return
    marker, all successors and the ordered routing table. -/
def checks (p : Translation.Projection) (rows : Table) : List Bool :=
  rows.map fun (i,r) => decide (
    p.metadata.arm i = r.arm ∧ p.metadata.returnsAt i = r.returning ∧
    p.rows i = some (r.events,r.next) ∧ p.metadata.routes i = some r.routes)

def read {α : Type} (rows : Table) (get : Row → α) (fallback : Nat → α) (i : Nat) : α :=
  match rows.lookup i with
  | some r => get r
  | none => fallback i

/-- Unlisted queries use the original projection. This matters for
    unreachable arms, partial candidate tables and copied loan rows. -/
def cache (p : Translation.Projection) (rows : Table) : Translation.Projection :=
  ⟨{p.metadata with
    arm := read rows Row.arm p.metadata.arm
    returnsAt := read rows Row.returning p.metadata.returnsAt
    routes := read rows (fun r => some r.routes) p.metadata.routes},
    read rows (fun r => some (r.events,r.next)) p.rows⟩

private theorem read_eq {α : Type} {rows : Table} {get : Row → α} {fallback : Nat → α}
    (ok : ∀ i r, (i,r) ∈ rows → fallback i = get r) : read rows get fallback = fallback := by
  funext i
  unfold read
  split
  · next r hit =>
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
    exact (ok i r (by simp [eq])).symm
  · rfl

/-- Transport both judgments back to the projection computed from the
    imported caller. The supplied table is absent from the conclusion. -/
theorem cache_eq {p : Translation.Projection} {rows : Table}
    (ok : (checks p rows).all id = true) : cache p rows = p := by
  simp only [checks,List.all_map,List.all_eq_true,Function.comp_apply,
    id_eq,decide_eq_true_eq,Prod.forall] at ok
  unfold cache
  rw [read_eq (fun i r h => (ok i r h).1),
      read_eq (fun i r h => (ok i r h).2.1),
      read_eq (fun i r h => (ok i r h).2.2.2),
      read_eq (fun i r h => (ok i r h).2.2.1)]

/-- The driver supplies the projection as data for a single Rattle entry.
    A missing row has no events or routes available to either checker. -/
def bind (rows : Table) (metaData : Source) (p : Modes) (out : OutlivesResult)
    (f : Function) : Source :=
  {metaData with
    accesses := fun g i => do
      letI := Rust.Translation.Projection.sameEntry f g
      guard (f = g)
      let r ← rows.lookup i
      return (r.events,r.next)
    arm := fun i => ((rows.lookup i).map Row.arm).getD i
    returnsAt := fun i => (rows.lookup i).any Row.returning
    routes := fun i => (rows.lookup i).map Row.routes
    permissions := permissions p
    outlivesResult := out}

/-- Missing edges, proposed ends and all route annotations are checked
    against the same input rows used by the typing proof. -/
def bounds (rows : Table) (metaData : Source) (p : Modes) (f : Function)
    (out : OutlivesResult) (plan : LoanPaths.Plan) (graph : Bool) : Option (List Nat) :=
  let s := bind rows metaData p out f
  let fuel := 3 * (rows.length + 1)
  let result := if graph then FlowCheck.check s f p rfl fuel (some plan) (compact := true)
    else LoanPaths.confirm s f p rfl fuel plan
  result.map (·.inputs.eraseDups)

theorem sound {rows metaData p f plan graph needed}
    (checked : bounds rows metaData p f (fun i => i ∈ needed) plan graph = some needed)
    (out : OutlivesResult) (ok : ∀ i ∈ needed, out i) :
    BorrowSafe (bind rows metaData p out f) f := by
  obtain ⟨proof,_,eq⟩ := Option.map_eq_some_iff.mp checked
  exact LoanPaths.widen (out := out) (proof.proof fun i h => eq ▸ List.mem_eraseDups.mpr h) ok

theorem closed {rows metaData p f plan graph}
    (checked : bounds rows metaData p f (fun _ => False) plan graph = some []) :
    BorrowSafe (bind rows metaData p (fun _ => False) f) f := by
  obtain ⟨proof,_,empty⟩ := Option.map_eq_some_iff.mp checked
  exact proof.proof fun i h => by
    have mem := List.mem_eraseDups.mpr h
    rw [empty] at mem
    contradiction

end Rust.Coverage.SourceRows
