-- Local: Reindex the proposed graph walk without repeating path search.
module

public import Rust.Proofs.Coverage.IndexedReplay
public meta import Lean.Elab.Command
public meta import Lean.Elab.Term
public meta import Lean.Meta.Reduce

public meta section
namespace Rust.Tools.IndexReplay
open Lean Lean.Meta Lean.Elab Rust.Coverage.FlowCheck.Replay Rust.Coverage.FlowCheck.Replay.Indexed

private def items (e : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  let mut tail := e
  repeat
    unless tail.isAppOf ``List.cons do
      tail ← whnf tail
      if tail.isAppOf ``List.nil then return out
      unless tail.isAppOf ``List.cons do throwError "expected a list of graph hints"
    out := out.push tail.appFn!.appArg!
    tail := tail.appArg!
  return out

private def pair (e : Expr) : MetaM (Expr × Expr) := do
  let v ← if e.isAppOf ``Prod.mk then pure e else whnf e
  unless v.isAppOf ``Prod.mk do throwError "expected paired graph hints"
  return (v.appFn!.appArg!,v.appArg!)

private def number (e : Expr) : MetaM Nat := do
  let some i ← getNatValue? e | throwError "expected a graph index"
  return i

private partial def tree (ty : Expr) (entries : Array (Nat × Expr)) (lo hi : Nat) : Expr :=
  if hi ≤ lo+1 then mkApp2 (mkConst ``Index.leaf) ty entries[lo]!.2 else
    let k := (lo + hi) / 2
    mkApp4 (mkConst ``Index.fork) ty (mkRawNatLit entries[k]!.1)
      (tree ty entries lo k) (tree ty entries k hi)

private def codes (plan : Expr) : MetaM Expr := do
  let table ← (← items plan).mapM fun e => do
    let (pc,xs) ← pair e
    return (← number pc,xs)
  if table.isEmpty then throwError "empty schedule"
  let ty := mkApp (mkConst ``List [.zero]) (mkConst ``Rust.Borrow.Flow.Step)
  return tree ty (table.qsort fun a b => a.1 < b.1) 0 table.size

private def grants (plan : Expr) (seen : Std.HashSet Nat) : MetaM Expr := do
  let nat := mkConst ``Nat
  let path := mkConst ``Rust.Borrow.Places.Path
  let pairTy := mkApp2 (mkConst ``Prod [.zero,.zero]) path nat
  let ty := mkApp2 (mkConst ``Prod [.zero,.zero]) nat pairTy
  let mut hints : Array Expr := #[]
  let mut keys : Std.HashSet Expr := {}
  for row in ← items plan do
    let (pc,steps) ← pair row
    unless seen.contains (← number pc) do continue
    for step in ← items steps do
      for event in ← items (mkApp (mkConst ``Rust.Borrow.Flow.Step.events) step) do
        let (i,u) ← pair event
        let u ← whnf u
        unless u.isAppOf ``Rust.Borrow.Places.Use.mk do throwError "expected a place use"
        let a ← whnf u.appArg!
        unless a.isAppOf ``Rust.Borrow.Access.lend do continue
        let slot ← reduce u.appFn!.appArg!
        let pk := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) path nat slot (← reduce a.appArg!)
        let hint := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) nat pairTy (← reduce i) pk
        unless keys.contains hint do
          hints := hints.push hint
          keys := keys.insert hint
  mkListLit ty hints.toList

/-- Worklist entries use permanent visit numbers. The original guide
    uses offsets into a reverse list, before any edges of this row are
    added. Keep each sibling's reference relative to that same list. -/
private def reindex (steps plan : Expr) : MetaM Expr := do
  let nat := mkConst ``Nat
  let dest := mkConst ``Destination
  let edge := mkApp2 (mkConst ``Prod [.zero,.zero]) nat dest
  let mut entries := #[]
  let mut reps : Array (Nat × Nat) := #[]
  let mut pending := [(0,0,mkApp (mkConst ``List.nil [.zero]) nat)]
  let mut count := 1
  for hint in ← items steps do
    let (i,pc,history) :: rest := pending | throwError "excess graph hint"
    pending := rest
    let (edges,cut) ← pair hint
    let path := mkApp3 (mkConst ``List.cons [.zero]) nat (mkRawNatLit i) history
    let base := count
    let mut next := #[]
    for e in ← items edges do
      let (j,joins) ← pair e
      let hits ← (← items joins).mapM number
      let mut target := mkApp (mkConst ``Destination.fresh) (mkRawNatLit count)
      if hits.isEmpty then
        pending := (count,← number j,path) :: pending
        count := count+1
      else
        unless hits.all (· < base) do throwError "unknown graph predecessor"
        target := mkApp (mkConst ``Destination.join) (toExpr (hits.toList.map fun k => base-1-k))
      next := next.push (mkApp4 (mkConst ``Prod.mk [.zero,.zero]) nat dest j target)
    let v := mkApp4 (mkConst ``Visit.mk) (mkRawNatLit pc) history (← mkListLit edge next.toList) cut
    entries := entries.push (i,v)
    reps := reps.push (pc,i)
  unless pending.isEmpty do throwError "incomplete graph traversal"
  let visits := tree (mkConst ``Visit) (entries.qsort fun a b => a.1 < b.1) 0 count
  let pcs := reps.qsort fun a b => a.1 < b.1 || a.1 == b.1 && b.2 < a.2
  let representatives := tree nat (pcs.map fun (pc,i) => (pc,mkRawNatLit i)) 0 count
  let loans ← grants plan (reps.foldl (fun set x => set.insert x.1) {})
  return mkApp5 (mkConst ``Witness.mk) (mkRawNatLit count) visits (← codes plan) representatives loans

elab "rattle_index% " steps:term "," plan:term : term => do
  let s ← instantiateMVars (← Term.elabTermEnsuringType steps (mkConst ``Steps))
  let p ← instantiateMVars (← Term.elabTermEnsuringType plan (mkConst ``Rust.Coverage.LoanPaths.Plan))
  reindex s p

open Lean.Elab.Command in
/-- A row range can be verified without replaying the prefix of the
    worklist. The last check uses the actual remaining width. -/
elab "rattle_visits " cert:ident " := " input:ident visits:ident " [" width:num "]" : command => do
  let stride := width.getNat
  if stride == 0 then throwErrorAt width "expected a positive batch size"
  let total ← liftTermElabM do
    let e ← Term.elabTermEnsuringType visits (mkConst ``Witness)
    number (← whnf (mkApp (mkConst ``Witness.size) (← instantiateMVars e)))
  let mut pieces := #[]
  for i in [:((total + stride - 1) / stride)] do
    let part := mkIdent (cert.getId.appendAfter s!"Part{i}")
    let start := Syntax.mkNumLit (toString (i*stride))
    let size := Syntax.mkNumLit (toString (min stride (total-i*stride)))
    elabCommand (← `(theorem $part : batch $input $visits $start $size = true := by decide +kernel))
    if (← get).messages.hasErrors then return
    pieces := pieces.push (start,size,part)
  let stop := Syntax.mkNumLit (toString total)
  let mut proof ← `(done (input := $input) (w := $visits) $stop (by decide +kernel))
  for (start,size,part) in pieces.reverse do
    proof ← `(batchAt (input := $input) (w := $visits) $start $size $part $proof)
  elabCommand (← `(theorem $cert : CheckedFrom $input $visits 0 := $proof))

end Rust.Tools.IndexReplay
