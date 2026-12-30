-- Local: Check a storage prologue and mixed register and stack control flow.
module

public import Rust.Logic.Typing.Storage.Linear
public import Rust.Logic.Typing.Storage.Dispatch
public import Rust.Logic.Typing.Blocks

@[expose] public section
namespace Rust
open Borrow.Flow Borrow.Places References Transfers Rattle Rattle.Language

/-- All paths through a straight-line region have the same source events.
    Separate origin choices can share one Rattle instruction sequence. -/
inductive SameTrace (rows : Graph Event) : Nat → List Event → Prop where
  | last {b xs} : rows b = some (xs,[]) → SameTrace rows b xs
  | split {b xs js ys} : rows b = some (xs,js) → js ≠ [] →
      (∀ j ∈ js, SameTrace rows j ys) → SameTrace rows b (xs ++ ys)

/-- The rank alternative of dispatch progress is impossible once a
    reachable source cycle has been exhibited. -/
def Ranked (src : Source) (f : Language.Function) :=
  ∃ rank : Nat → Nat, ∀ j prior events next,
    Reaches (src.accesses f) j prior → src.accesses f j = some (events,next) →
    ∀ k ∈ next, rank (src.arm k) < rank (src.arm j)

/-- Either every path consumes the same trace, or the derivation
    follows the actual dispatcher through the source graph. The latter
    starts with all events of the entry row and its exact successors. -/
inductive InitialTrace (src : Source) (f : Language.Function) :
    Option Storage.Linear.Cursor → List Event → Bool → Prop where
  | flat {xs} : SameTrace (src.accesses f) 0 xs → InitialTrace src f none xs false
  | dispatch {pc xs js arms cycles}
    : Storage.dispatchBody f.body = .seq (toBlock pc 0) (.seq (.loop (Transfers.dispatch pc arms)) .skip) →
      f.parameters.length ≤ pc → src.arm 0 = 0 → src.accesses f 0 = some (xs,js) →
      (cycles = true → ¬Ranked src f) →
      InitialTrace src f (some ⟨pc,src.accesses f,src.arm,js⟩) xs cycles

end Rust

namespace Rust.Storage.Linear
open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Denotation
open Rust.References Rust.Transfers Rust.Borrow.Places Rust.Borrow.Flow

def midRow (s : Source) (f : Language.Function) (count : Nat)
    (next : List Nat) (mid : Nat) :=
  if mid ∈ next ∧ count ≤ s.arm mid then s.accesses f mid else none

def targets (s : Source) (f : Language.Function) (count : Nat) (next : List Nat) :
    Option Nat → List Nat
  | none => next
  | some mid => ((midRow s f count next mid).map Prod.snd).getD []

def successor (hs : Homes) (s : Source) (f : Language.Function) (pc count : Nat)
    (next : List Nat) (incoming : Nat → List State) (enabled : Nat → Bool := fun _ => true) : Edge where
  exits := next.filterMap fun mid => (midRow s f count next mid).map fun r => (mid,r.1)
  accepts atRow reg k out :=
    reg = pc ∧ ∃ j ∈ targets s f count next atRow, s.arm j = k ∧ k < count ∧ enabled j = true ∧
      ∃ state ∈ incoming j, Provides hs out state

variable {D : Declarations}

/-- Each block has a finite set of possible incoming states. Entry and
    every edge, including backward edges, must establish one of them.
    The block proof must cover all of them. This allows a join to keep
    correlated facts even when no single one holds on every path. -/
inductive Dispatcher (F : Frame D) (args : RegisterTypes) (f : Language.Function)
    (src : Source) (count : Nat) : Homes → State → Body → Prop where
  /-- A finite program can carry all the facts from its entry state
      through nested storage scopes. Its trace is either common to
      every path or checked against the dispatch edges as they occur. -/
  | trace {homes q cursor events b cycles}
    : InitialTrace src f cursor events cycles →
      Program F args f.parameters.length homes {q with tracing := cursor} events b cycles →
      Dispatcher F args f src count homes q b
  /-- A finite cover of the runtime values of a live register can be
      verified independently. Each part checks the same body and graph. -/
  | partition {homes q b x c} (groups : List (List Value))
    : q.live x = true → local_type F x = some c →
      (∀ v, HasType D c v → ∃ vs ∈ groups, v ∈ vs) →
      (∀ vs ∈ groups, Dispatcher F args f src count homes (q.note x (some vs)) b) →
      Dispatcher F args f src count homes q b
  | stack {homes q a ty c b}
    : Preserves homes a → (∀ i r d, (i,r,d) ∈ homes ++ variantKeys args.variants → a ≠ i) →
      q.clearFor a (homes ++ variantKeys args.variants) = true → f.parameters.length ≤ a → q.live a = false → q.filled a = false →
      local_type F a = some (.scalar .non_null) →
      concrete (context_for F) ty = some c → HasLayout D c →
      Dispatcher F args f src count ((a,a,c) :: homes) q b →
      Dispatcher F args f src count homes q (.with_storage a ty b ⨾ .skip)
  | spill {homes q i a ty c o b}
    : (a,a,c) ∈ homes → i < f.parameters.length → q.live i = true → q.filled a = false →
      local_type F i = some c → concrete (context_for F) ty = some c → HasLayout D c → Storable D c →
      (o = .plain .value ∨
        (c = .scalar .non_null ∧ i ∈ args.roots ∧ q.original i = true ∧ o = .plain (.root i)) ∨
        ∃ fields, o = .saved fields ∧ Write.RoundTrip (layout_for D c) ∧ q.records i fields) →
      Dispatcher F args f src count homes (q.spillAs a i o) b →
      Dispatcher F args f src count homes q (.store (.deref (.copy a) ty) (.copy i) ⨾ b)
  | loop {homes q pc arms} (incoming : Nat → List State) (enabled : Nat → Bool)
    : enabled 0 = true → 0 < count → src.arm 0 = 0 → local_type F pc = some (.scalar (.int .u32)) →
      Preserves homes pc → q.live pc = false → (∃ state ∈ incoming 0, Provides (homes ++ variantKeys args.variants) q state) →
      (∀ j prior events next, enabled j = true → src.arm j < count → Reaches (src.accesses f) j prior →
        src.accesses f j = some (events,next) → ∀ state ∈ incoming j,
        Segment F args f.parameters.length (successor (homes ++ variantKeys args.variants) src f pc count next incoming enabled)
          homes state.discard events (blockAt (src.arm j) arms)) →
      Dispatcher F args f src count homes q (toBlock pc 0 ⨾ .loop (dispatch pc arms) ⨾ .skip)

end Rust.Storage.Linear
