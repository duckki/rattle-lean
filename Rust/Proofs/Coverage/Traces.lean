-- Local: Relate projected source events to local traces and initialization.
module

public import Rust.Logic.BorrowSafety.Analysis.Paths
public import Rust.Logic.BorrowSafety.Analysis.LocalCoverage

@[expose] public section
namespace Rust.Coverage
open Rattle.Language (Function Local local_types)
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places

/-- Once a whole binding loses its value, its next use (if any)
    must initialize it. Loan ends and further storage boundaries
    between value accesses cannot restore initialization. -/
def NeedsInitialization (action : Borrow.Access) : Prop :=
  ∀ src f traces,
    SourcePath src f traces
    → Rust.BorrowSafe src f
    → ∀ i,
        i < (local_types f).length
        → ∀ pre rest u post,
            traces i = pre ++ ⟨[],action⟩ :: rest
            → rest.filter (·.action != .deinit) = u :: post
            → u = ⟨[],.write⟩

/-- Each crossed reference must come from an input. Stores require
    exclusive access through every enclosing reference. -/
def inputPath (src : Source) (f : Function) (i : Nat) (exclusive : Bool)
    (pre path : Path) :=
  (dereferences i pre path).all
    fun s =>
      decide (s.1 < f.parameters.length) && (src.kind s).any (fun m => !exclusive || m)

/-- Access a value through any number of stable input references.
    Moving or replacing a reference component still requires a route. -/
def ValueEvent (src : Source) (f : Function) (e : Event) :=
  e.1 < (local_types f).length
  ∧ src.contains e.1 e.2.path = false
  ∧ inputPath src f e.1 (e.2.action == .write) [] e.2.path = true
  ∧ (e.2.action = .copy
      ∨ (e.2.action = .move ∧ e.2.path.contains .behind = false)
      ∨ e.2.action = .write
      ∨ e.2.action = .inspect
      ∨ e.2 = ⟨[],.deinit⟩)

/-- This fragment is defined on the original projection. It imposes no
    shape or finiteness restriction on walks through the graph. -/
def ValueBody (src : Source) (f : Function) :=
  src.contains f.parameters.length [] = false
  ∧ ∃ live : Nat → Prop,
      live 0
      ∧ ∀ b,
          live b
          → ∃ xs next,
              src.accesses f b = some (xs,next)
              ∧ src.routes b = some []
              ∧ (∀ j ∈ next, live j)
              ∧ ∀ e ∈ xs, ValueEvent src f e

def ValueTraces (src : Source) (f : Function) :=
  ∀ xs,
    Walk (src.accesses f) 0 xs
    → ∀ i,
        i < (local_types f).length
        → TraceConditions (src.permissions i) (decide (i < f.parameters.length))
            (onLocal i xs)

/-- Bounds on the original projected events, before any annotation
    inserts synthetic loan ends. Ignore unreachable rows. -/
def SourceSlots (src : Source) (f : Rattle.Language.Function) (count : Nat) :=
  ∀ i prior,
    Reaches (src.accesses f) i prior
    → ∀ xs next, src.accesses f i = some (xs,next) → ∀ j u, (j,u) ∈ xs → j < count

end Rust.Coverage
