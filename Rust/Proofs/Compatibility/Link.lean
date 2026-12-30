-- Local: Link typed Rust bodies and foreign contracts using Rattle's function rule.
module

public import Rattle.Logic.Sep.Adequate.Start
public import Rust.Logic.Typing.Link
public import Rust.Proofs.Compatibility.Boundary
public import Rust.Proofs.Adequacy

@[expose] public section
namespace Rust.Compatibility
open Rattle Rattle.Checker Rattle.Denotation Rattle.Triples Rattle.Triples.State
open Rattle.Sep.Adequate Rust.Boundary

variable {C : Type} {interpret : C → Pred C} {claims : RunClaims}
  {api : Interface} {p : Program}

/-- The function lookup used by Rattle's denotation decides which
    obligation applies. Internal recursion uses the same partial contracts. -/
theorem linked_bodies (platform : p.system_calls = claims.system_calls)
    (localEntries : InternalEntries interpret claims api p)
    (external : ExternalContractsSound interpret claims api p)
    : Bodies (setting interpret claims api p).logic p where
  target := rfl
  platform := platform
  meets := by
    rintro ⟨callee,vs,result⟩ me row
    rw [enter]
    cases found : p.functions callee.id with
    | some f =>
        obtain ⟨base,laws,s,around,goal,src,inputs,⟨entry⟩,typed,borrow,valid,uses⟩ :=
          localEntries callee vs result me row f found
        have safe := safety_compatibility (Z := base) (laws := {laws with}) src f inputs
          typed valid (sound_calls uses) borrow
        exact safe.call entry
    | none =>
        exact Triple.reserve (room := .for_frame) (next := fun _ => p.foreign callee.id vs result)
          (Triples.Bind.root_node _) (external callee vs result me row found)

/-- Once the initial resources are supplied, the linked program cannot
    fault. Neither the main invocation nor its callees have to terminate. -/
theorem linked_no_fault {support : Support (setting interpret claims api p).logic}
    {main : Invocation} (platform : p.system_calls = claims.system_calls)
    (localEntries : InternalEntries interpret claims api p)
    (external : ExternalContractsSound interpret claims api p)
    (init : Initialized support p main)
    : NoFault p main :=
  Rust.Proofs.no_fault (linked_bodies platform localEntries external) init

open Rattle.Assertions Rattle.Language Rattle.Sep.Statements

/-- Start an argument-free entry without statics. Pass the empty ledger
    to the callee and recover it on return alongside the main thread's
    private rights. The final condition may depend on the reporting ABI. -/
theorem start_main {callee : Callee} {result : Concrete} {payload : Option Concrete}
    (declared : api callee ⟨[],result,payload,[]⟩)
    (partialClaim : claims.fold = partial_fold)
    (noStatics : p.statics = []) (static : ∀ j, claims.static_pointer j = none)
    (allowed : claims.Allowed [])
    (final
      : ∀ w,
          HasType p.declarations result w
          → (resultRule payload).Holds p.declarations result [] w
          → ∀ events, claims.Final (.with_result w) events)
    : Initialized
        (support interpret p.declarations claims (contracts C p.declarations api)) p
        (.call callee [] result) := by
  apply Started.initialized
  apply Sep.Adequate.started noStatics static allowed
  let L := (setting interpret claims api p).logic
  let ledger := L.obligations 0 []
  let rest := L.all_joined ∗ var C .locals 0 (.half .whole) [] ∗ L.vacant_stake 0
  have split : main_rights L = ledger ∗ rest := by
    change L.all_joined ∗ (ledger ∗ var C .locals 0 (.half .whole) []) ∗ L.vacant_stake 0 = _
    unfold rest
    ac_rfl
  let i := Invocation.call callee [] result
  let row : Row p.declarations api callee [] result := ⟨[],payload,[],declared,.nil⟩
  have can : CanCall L.program_fold partial_fold := by
    change CanCall claims.fold _
    rw [partialClaim]
    exact ⟨fun _ => rfl,.inl trivial⟩
  rw [split]
  refine fun v r h => ⟨row,can,?_⟩
  change (free L 0 (meets_row L 0 i row (finishes L ⟨0,claims.fold⟩))).holds v r
  refine under_free 0 ?_ v r (Rust.Proofs.empty_obligations L 0 rest v r h)
  unfold meets_row
  apply Assertions.frame
  · change Entails ledger (emp ∗ ledger)
    rw [emp_sep]
    exact entails_refl _
  intro view bank kept w u grow a total join post
  obtain ⟨⟨typed,report⟩,returned⟩ := post
  apply main_finishes (D := p.declarations) (interpret := interpret)
    (contracts := contracts C p.declarations api) (final w typed report)
  rw [split]
  change (emp ∗ ledger).holds u a at returned
  rw [emp_sep] at returned
  exact ⟨a,bank,(space C).comm join,returned,rest.mono grow ((space C).right_unit _) kept⟩

end Rust.Compatibility
