-- Local: Check every local shape of a normalized body in separate kernel batches.
module

public import Rust.Translation.Projection.Routes

@[expose] public section
namespace Rust.Coverage.FamilyRows

open Rust.Translation

/-- One local contributes a contiguous group, in field order before
    the final reversal. Empty groups still require a successful layout. -/
def group (m : MIR.Function) (i : Nat) (cs : List Component) : Families :=
  cs.filterMap fun c => c.family.map fun id => ((register m i,c.path),id)

def expected (m : MIR.Function) (table : Families) (i : Nat) :=
  table.reverse.filter fun x => x.1.1 == register m i

def check (m : MIR.Function) (plan : SliceIndices) (table : Families) (entry : Nat × Nat) :=
  (localShape m entry.2 entry.1 plan).any fun cs =>
    decide (group m entry.2 cs = expected m table entry.2)

/-- The extra test checks the order and all keys, including any
    entry for a local that does not occur in the function. -/
def tasks (body : MIR.Function) (plan : SliceIndices) (table : Families) : List Bool :=
  let m := body.calls
  let items := m.body.locals.toList.zipIdx
  decide ((items.flatMap fun x => expected m table x.2).reverse = table) ::
    items.map (check m plan table)

private theorem groups (m : MIR.Function) (plan : SliceIndices) (table : Families)
    (ts : List Nat) (n : Nat)
    (all : ∀ x ∈ ts.zipIdx n, check m plan table x = true) :
    ∃ shapes : List (List Component),
      (ts.zipIdx n).mapM (fun (t,i) => localShape m i t plan) = some shapes ∧
      (shapes.zipIdx n).flatMap (fun (cs,i) => group m i cs) =
        (ts.zipIdx n).flatMap (fun x => expected m table x.2) := by
  induction ts generalizing n with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons t ts ih =>
    rw [List.zipIdx_cons] at all ⊢
    have first := all (t,n) (by simp)
    unfold check at first
    cases h : localShape m n t plan with
    | none => simp [h] at first
    | some cs =>
      simp [h] at first
      obtain ⟨rest,ok,eq⟩ := ih (n+1) (fun x mem => all x (.tail _ mem))
      refine ⟨cs :: rest,?_,?_⟩
      · simp [List.mapM_cons,h,ok]
      · simp only [List.zipIdx_cons,List.flatMap_cons,first,eq]

theorem sound {m body : MIR.Function} {plan : SliceIndices} {calls} {table : Families}
    (access : checkedAccessBody m plan calls = some body)
    (passed : (tasks body plan table).all id = true) :
    routeInput m plan calls = some (body,table) := by
  simp only [tasks,List.all_cons,Bool.and_eq_true,id_eq,decide_eq_true_eq] at passed
  obtain ⟨shapes,ok,eq⟩ := groups body.calls plan table body.calls.body.locals.toList 0
    (fun x mem => List.all_eq_true.mp passed.2 _ (List.mem_map_of_mem mem))
  unfold routeInput
  rw [access]
  simp only [bind,pure,Option.bind,ok]
  exact congrArg (fun fs => some (body,fs)) ((congrArg List.reverse eq).trans passed.1)

end Rust.Coverage.FamilyRows
