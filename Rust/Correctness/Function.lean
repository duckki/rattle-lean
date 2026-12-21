-- Local: Relationship between function-wide Rust borrow safety and Rattle.
module

public import Rust.BorrowSafety.Function
public import Rust.Correctness.Transfers
public import Rust.Correctness.References

@[expose] public section
namespace Rust.Correctness
open Borrow.Places Borrow.Flow Rust.Transfers
open Rattle.Language (Function Local local_types)
open Rattle.Checker Rattle.Assertions Rattle.Ownership

/-- The part of function-wide borrow safety determined by Rattle loan
    guards. Cross-local reference flow and source permissions stay explicit. -/
def FunctionCharacterization : Prop :=
  ∀ src f,
    Rust.BorrowSafe src f
    ↔ ∃ g,
        Coherent src f g
        ∧ ∀ i,
            i < (local_types f).length
            → let ready := decide (i < f.parameters.length)
              LoanSafe (projection f g) f.body i ready
              ∧ ∀ xs, projection f g f.body i xs → Permitted (src.permissions i) ready xs

/-- Expiring a loan invalidates all aliases that depend on it. The check
    also applies to descendants that do not refer to the owner directly. -/
def Expiry : Prop :=
  ∀ src (env : Environment) i k o,
    env.origins i = some o
    → k ∈ o.keys
    → ∀ exclusive, ¬ Via src (expire env k) i exclusive

def FieldExpiry : Prop :=
  ∀ src (env : Environment) slot k o,
    env.lookup slot = some o
    → k ∈ o.keys
    → ∀ exclusive, ¬ ViaSlot src (expire env k) slot exclusive

/-- A fresh loan bound into a field has precisely the owner's
    dependencies. A disjoint sibling retains its origin and presence. -/
def FieldIssue : Prop :=
  ∀ (env : Environment) (a : Loan) head tail,
    let dest := (a.child,head :: tail)
    let next := Borrow.Flow.update env (.borrowField a head tail)
    next.lookup dest = some (originOf env a)
    ∧ next.absent dest = false
    ∧ (∀ s, ¬ under dest s → next.lookup s = env.lookup s ∧ next.absent s = env.absent s)
    ∧ ∀ src exclusive, ¬ ViaSlot src (expire next a.key) dest exclusive

/-- A reserved borrow cannot be used via any alias carrying its key. -/
def PendingLoan : Prop :=
  ∀ src (env : Environment) (a : Loan) s o,
    env.active a.key = some ⟨a,true⟩
    → env.lookup s = some o
    → a.key ∈ o.keys
    → ∀ exclusive, ¬ ViaSlot src env s exclusive

/-- A finite walk up to a block boundary, including repeated visits. -/
inductive Walk (blocks : Graph Event) : Nat → List Event → Prop where
  | stop {i xs next} : blocks i = some (xs,next) → Walk blocks i xs
  | edge {i j xs next rest}
    : blocks i = some (xs,next) → j ∈ next → Walk blocks j rest
      → Walk blocks i (xs ++ rest)

/-- Reach a return block after finitely many edges. A loop that never
    reaches a return imposes no result-lifetime obligation. -/
inductive Returns (blocks : Graph Event) (normal : Nat → Bool) : Nat → Prop where
  | here {i xs} : blocks i = some (xs,[]) → normal i = true → Returns blocks normal i
  | next {i j xs edges}
    : blocks i = some (xs,edges) → j ∈ edges → Returns blocks normal j
      → Returns blocks normal i

/-- On each returning path, a reference component is either absent
    in this variant or has a live external origin that may escape. -/
def ReturnedOrigin : Prop :=
  ∀ src f g xs,
    Checks src f g
    → PrefixOf g 0 (xs ++ [.giveBack f.parameters.length])
    → ∀ p m,
        let slot := (f.parameters.length,p)
        let env := xs.foldl Borrow.Flow.update (Borrow.Flow.initial src f)
        src.kind slot = some m
        → (src.conditional (slot.1,[]) slot = true
            ∧ env.absent slot = true
            ∧ env.lookup slot = none)
          ∨ Escapes src f env slot

/-- A shared result component with no permitted input lifetime has
    a static origin on every return. Inactive payloads are excluded. -/
def StaticSummary : Prop :=
  ∀ src f g p,
    Checks src f g
    → (∀ i, i < f.parameters.length → ¬ src.outlivesResult i)
    → src.kind (f.parameters.length,p) = some false
    → src.conditional (f.parameters.length,[]) (f.parameters.length,p) = false
    → ReturnsStatic src f g p

/-- A zero-argument body that writes an immutable promotion to its
    result and returns needs no permissions or lifetime bounds. -/
def StaticReturn : Prop :=
  ∀ src f,
    f.parameters.length = 0
    → 0 < (local_types f).length
    → src.reference 0 = some false
    → src.fields 0 = []
    → src.accesses f 0 = some ([(0,⟨[],.write⟩),(0,⟨[],.move⟩)],[])
    → src.routes 0 = some [(0,Route.promote 0)]
    → Rust.BorrowSafe src f

/-- A use behind any chain of references requires a live slot at
    every intervening dereference, with exclusivity for writes. -/
def DerefChain : Prop :=
  ∀ src env i pre post exclusive,
    through src env i exclusive [] (pre ++ .behind :: post)
    → ViaSlot src env (i,pre) exclusive

/-- Source reachability includes the empty path and any finite number
    of traversals of a loop. -/
inductive Reaches (blocks : Graph Event) : Nat → List Event → Prop where
  | entry : Reaches blocks 0 []
  | edge {i j prior xs next}
    : Reaches blocks i prior → blocks i = some (xs,next) → j ∈ next
      → Reaches blocks j (prior ++ xs)

/-- Returning a static requires evidence in the original source graph.
    A proposed placement of loan ends cannot introduce such evidence. -/
def StaticRoute (src : Source) (f : Function) :=
  ∃ b prior routes n r,
    Reaches (src.accesses f) b prior
    ∧ src.routes b = some routes
    ∧ (n,r) ∈ routes
    ∧ r.statics ≠ []

def LifetimeBound (src : Source) (f : Function) (p : Path) (m : Bool) :=
  (∃ root : Slot,
    root.1 < f.parameters.length
    ∧ src.outlivesResult root.1
    ∧ src.regions.Satisfies (some (.input root))
        (src.regions.region (f.parameters.length,p)))
  ∨ (m = false ∧ StaticRoute src f)

/-- Each unconditional reference in a returned product must independently satisfy
    its own lifetime, even when the fields have different sources. -/
def ComponentLifetime : Prop :=
  ∀ src f,
    Rust.BorrowSafe src f
    → Returns (src.accesses f) src.returnsAt 0
    → ∀ p m,
        src.kind (f.parameters.length,p) = some m
        → src.conditional (f.parameters.length,[]) (f.parameters.length,p) = false
        → LifetimeBound src f p m

/-- No placement of ends can bypass an assignment or call summary
    in the entry block, even by changing the grouping of raw accesses. -/
def EntryRoute : Prop :=
  ∀ src f,
    Rust.BorrowSafe src f
    → ∀ routes,
        src.routes 0 = some routes → ∀ n r, (n,r) ∈ routes → ∃ env, CanRoute src env r

/-- A transfer must be legal in the environment reached by the exact
    preceding source events, including its offset within the last block. -/
def ReachableRoute : Prop :=
  ∀ src f,
    Rust.BorrowSafe src f
    → ∀ b prior,
        Reaches (src.accesses f) b prior
        → ∀ routes,
            src.routes b = some routes
            → ∀ n r,
                (n,r) ∈ routes
                → ∃ xs next before,
                    src.accesses f b = some (xs,next)
                    ∧ before.flatMap Step.source = prior ++ xs.take n
                    ∧ Follows src f (Borrow.Flow.initial src f) before
                    ∧ CanRoute src
                        (before.foldl Borrow.Flow.update (Borrow.Flow.initial src f)) r

/-- A prefix consisting only of copies cannot install a different
    reference origin before the first transfer. -/
def CopiesPreserveOrigins : Prop :=
  ∀ src f xs,
    Follows src f (Borrow.Flow.initial src f) xs
    → (∀ e ∈ xs.flatMap Step.source, e.2.action = .copy)
    → xs.foldl Borrow.Flow.update (Borrow.Flow.initial src f) = Borrow.Flow.initial src f

/-- When the first access belongs to a transfer, every borrow-safety
    witness must justify that transfer with the original input origins. -/
def FirstRoute : Prop :=
  ∀ src f,
    Rust.BorrowSafe src f
    → ∀ routes,
        src.routes 0 = some routes
        → ∀ r, (0,r) ∈ routes → CanRoute src (Borrow.Flow.initial src f) r

/-- Every parent view of an exclusive reborrow sees the same component
    and the same absence flag after a store, including after expiry. -/
def StoreWriteback : Prop :=
  ∀ (env : Environment) (r : Route) j p,
    r.dest.2.head? = some Rattle.Typing.Side.behind
    → r.dest.2 <+: p
    → j ∈ owners env r.dest.1
    → ∀ key,
        let next := expire (Borrow.Flow.update env (.route r)) key
        next.lookup (j,p) = next.lookup (r.dest.1,p)
        ∧ next.absent (j,p) = next.absent (r.dest.1,p)

/-- A present reference stored through an exclusive input must have
    an origin outside this frame and outlive the target's named region. -/
def StoreLifetime : Prop :=
  ∀ src env r,
    CanRoute src env r
    → Rattle.Typing.Side.behind ∈ r.dest.2
    → src.contains r.dest.1 r.dest.2 = true
    → ∀ s d,
        (s,d) ∈ r.links
        → env.absent s = false
        → ∃ o b,
            env.lookup s = some o
            ∧ o.keys = []
            ∧ src.regions.region d = some b
            ∧ (o.root = some .static
                ∨ ∃ root a,
                    o.root = some (.input root)
                    ∧ src.regions.region root = some a
                    ∧ Outlives src.regions a b)

/-- If a routed result escapes, every source that can supply it has
    a live external origin that satisfies the result lifetime. -/
def AlternativeEscape : Prop :=
  ∀ src f env r,
    CanRoute src env r
    → ∀ s d,
        (s,d) ∈ r.links
        → Escapes src f (route env r) d
        → ∃ o root,
            env.lookup s = some o
            ∧ Ready env o
            ∧ o.root = some root
            ∧ Root.inScope f root
            ∧ Root.mayReturn src d root
            ∧ src.regions.Satisfies (some root) (src.regions.region d)

def ResultLifetime : Prop :=
  ∀ src f,
    Rust.BorrowSafe src f
    → Returns (src.accesses f) src.returnsAt 0
    → (src.reference f.parameters.length).isSome
    → (∃ root, root < f.parameters.length ∧ src.outlivesResult root)
      ∨ (src.reference f.parameters.length = some false ∧ StaticRoute src f)

/-- Without input lifetimes, only a shared reference with a static source can escape. -/
def NoInputReference : Prop :=
  ∀ (src : Source) (f : Function),
    f.parameters.length = 0
    → Returns (src.accesses f) src.returnsAt 0
    → (src.reference 0).isSome
    → Rust.BorrowSafe src f
    → src.reference 0 = some false ∧ StaticRoute src f

/-- The source correspondence mentions only original events. Compiler
    temporaries must be accounted for when the body uses them. -/
def SourcePath (src : Source) (f : Function) (traces : Traces) :=
  ∃ raw,
    Walk (src.accesses f) 0 raw
    ∧ ∀ i, i < (local_types f).length → onLocal i raw = traces i

/-- Moving a local (including its implicit drop) makes every field inaccessible
    until the binding receives a new value. This concerns actual source events,
    independent of where a witness ends its loans. -/
def AfterMove : Prop :=
  ∀ src f traces,
    SourcePath src f traces
    → Rust.BorrowSafe src f
    → ∀ i,
        i < (local_types f).length
        → ∀ pre u post, traces i = pre ++ ⟨[],.move⟩ :: u :: post → u = ⟨[],.write⟩

def FunctionInitialization : Prop :=
  ∀ src f traces,
    SourcePath src f traces
    → Rust.BorrowSafe src f
    → ∀ i,
        i < (local_types f).length
        → (fromEntry (decide (i < f.parameters.length)) (traces i)).isSome = true

/-- A shared reborrow is still needed at the read. No placement of ends
    can authorize a write to that same owner place in between. -/
def WriteBeforeRead : Prop :=
  ∀ (src : Source) (f : Function) owner child k path tail rest next,
    owner < f.parameters.length
    → src.reference child = some false
    → src.accesses f 0
      = some
          (
            [
              (owner,⟨path,.share k⟩),(child,⟨[],.write⟩),
              (owner,⟨path,.write⟩),(child,⟨.behind :: tail,.copy⟩)
            ]
            ++ rest,
            next
          )
    → ¬ Rust.BorrowSafe src f

/-- An immediate mutable loan prevents reading the same place to
    compute a second argument. Ending it before the read invalidates
    the first argument of the subsequent transfer. -/
def ReadDuringExclusive : Prop :=
  ∀ (src : Source) (f : Function) owner child k path tmp rest next r more,
    owner < f.parameters.length
    → tmp ≠ child
    → src.accesses f 0
      = some
          (
            [
              (owner,⟨path,.lend k⟩),(child,⟨[],.write⟩),
              (owner,⟨path,.copy⟩),(tmp,⟨[],.write⟩)
            ]
            ++ rest,
            next
          )
    → src.routes 0 = some ((4,r) :: more)
    → ⟨(child,[]),true⟩ ∈ r.inputs
    → ¬ Rust.BorrowSafe src f

universe u
variable {D : Rattle.Language.Declarations} {R : Resources.{u}}
  {S : Rattle.Typing.Setting R}
  {Z : Scene D S} (laws : HolderLaws Z) (s : Rattle.Checker.State) (around : Around)
  (goal : Ends → Models → Prop) (f : Function) (traces : Traces) (src : Source)

/-- No particular placement of ends, per-local description or execution
    proof is assumed of the borrow-safety witness. -/
def FunctionSafety : Prop :=
  Entry laws s around goal f
  → TypedBody Z.typing.frame f.body traces
  → SourcePath src f traces
  → Rust.BorrowSafe src f
  → Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function))

open Rattle.Triples.State Rattle.Ownership

/-- Connecting the same function-wide predicate to a reference contract
    requires the actual ownership and layout facts for memory operations. -/
def FunctionReferenceSafety {C : Type} {D : Rattle.Language.Declarations}
    {interpret : C → Pred C} {m : RunClaims} {contracts : Contracts C}
    {Z : Scene D (Stored.setting interpret D m contracts)} (laws : HolderLaws Z)
    (s : Rattle.Checker.State) (around : Around) (goal : Ends → Models → Prop)
    (f : Function) (traces : Traces) (src : Source)
    (i : Local) (P : Rattle.Language.Value → Pred C)
    : Prop :=
  FrameMatches Z s around f
  → i < f.parameters.length
  → Rattle.Sep.Statements.local_type Z.typing.frame i = some (.scalar .non_null)
  → References.ReferenceTo Z s i P
  → References.Using Z P [i] f.body traces
  → SourcePath src f traces
  → Rust.BorrowSafe src f
  → Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function))

end Rust.Correctness
