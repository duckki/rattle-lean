-- Local: Correctness statements for the Rust adaptation of Rattle.
module

public import Rattle.Logic.Semantics.Machine.World
public import Rust.Logic.Storage
public import Rust.Correctness.Coverage

@[expose] public section
namespace Rust.Correctness
open Rattle Rattle.Language Rattle.Machine Rattle.Memory

/-- The executing thread has seen all earlier accesses, as in a
    single-threaded execution starting with the empty history. -/
def Seen (me : ThreadId) (w : World) :=
  ∀ k, k < w.history.accesses.length → w.history.views me k = true

/-- All allocator choices, including impossible placements. Successful
    choices produce fresh provenance, support a full initialization and
    load, and leave the old blocks in place when the scope ends. -/
def StackRoundTrip :=
  ∀ (t : Target) (me : ThreadId) (w : World) (addr size align : Nat) (xs : Bytes),
    Seen me w
    → let begin := perform t me (.plain (.allocate_stack size align)) addr w
      begin = .impossible
      ∨ ∃ p allocated written loaded freed block,
          begin = .done (p,allocated)
          ∧ p = pointer_into w.memory.length addr
          ∧ 0 < addr
          ∧ addr + size < address_space t
          ∧ addr % align = 0
          ∧ perform t me (.plain (.store p size align xs)) () allocated
            = .done ((),written)
          ∧ perform t me (.plain (.load p size align)) () written
            = .done (overwrite (range 0 size) xs (fun _ => .uninit),loaded)
          ∧ perform t me (.plain (.free_stack p size)) () loaded = .done ((),freed)
          ∧ Seen me freed
          ∧ freed.memory = w.memory ++ [block]
          ∧ block.live = false
          ∧ (0 < size → perform t me (.plain (.load p size align)) () freed = .undefined)

open Rattle.Ownership Rattle.Triples.State Rattle.Checker Rattle.Typing
open Rust.Borrow Rust.Borrow.Places Rust.Transfers

/-- Parameters already have typed values. A spill may read a parameter
    where the source took its address. For every other register, including
    generated temporaries, check the accesses used to justify initialization. -/
def StackSafety {C : Type} {D : Declarations} {interpret : C → Pred C} {m : RunClaims}
    {contracts : Contracts C} {Z : Scene D (Stored.setting interpret D m contracts)}
    (laws : HolderLaws Z) (s : Checker.State) (around : Around)
    (goal : Ends → Models → Prop) (f : Language.Function) (xs : Traces)
    (desc : Describes Use) (permissions : Local → Path → Permissions) :=
  Entry laws s around goal f → Storage.Scoped C Z.typing.frame f.body xs
  → (∀ i, f.parameters.length ≤ i → i < (local_types f).length → desc f.body i (xs i))
  → Covered (some f) desc permissions
  → Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function))

end Rust.Correctness
