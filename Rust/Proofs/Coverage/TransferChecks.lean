-- Local: Replay whole-input transfers and validate linked frames against their source projections.
module

public import Rust.Logic.BorrowSafety.Analysis.Diagnostics
public import Rust.Translation.Projection.Borrow
public import Rust.Translation.Structural

@[expose] public section
namespace Rust.Borrow.Flow.Owned
open Places

-- Check each component of the actual projection. Variant payloads can
-- be absent. Every incoming reference must keep its own region and kind.
def transferTo (s : Source) (n dest : Nat) (r : Route) : Bool :=
  decide
    (r.writesResult = true
      ∧ r.dest = (dest,[])
      ∧ r.constants = []
      ∧ r.requires = []
      ∧ (r.links.map Prod.snd).Nodup
      ∧ (∀ a ∈ r.inputs,
          (a.move && a.slot.2.contains .behind) = false
          ∧ (a.move = true ∨ ∀ v ∈ s.components a.slot, v.2 = false)
          ∧ (∀ d ∈ dereferences a.slot.1 [] a.slot.2, d.1 < n ∧ (s.kind d).isSome = true)
          ∧ a.slot.1 < n
          ∧ ∀ v ∈ s.components a.slot, v.1.1 < n ∧ s.kind v.1 = some v.2)
      ∧ (∀ v ∈ s.components r.dest,
          if v.1 ∈ r.inactive then
            s.conditional r.dest v.1 = true
          else
            ∃ l ∈ r.links, l.2 = v.1)
      ∧ (∀ l ∈ r.links,
          (∃ a ∈ r.inputs, Under a.slot l.1)
          ∧ Under r.dest l.2
          ∧ l.1.1 < n
          ∧ (s.kind l.1).isSome = true
          ∧ s.kind l.1 = s.kind l.2
          ∧ s.regions.region l.1 = s.regions.region l.2
          -- A single read of a shared reference may initialize several
          -- elements. Only an exclusive origin requires a unique target.
          ∧ (s.kind l.1 = some true → DirectTransfer r l.1 l.2)))

def transfer (s : Source) (n : Nat) (r : Route) : Bool :=
  transferTo s n n r

def plan (n : Nat) (r : Route) (call : Bool) : Plan :=
  fun b =>
    if b = 0 then
      if call then [.route r] else [.route r,.giveBack n]
    else
      [.giveBack n]

def prior (r : Route) (b : Nat) : List Step :=
  if b = 0 then [] else [.route r]

def successors (call : Bool) (b : Nat) : List Nat :=
  if b == 0 && call then [1] else []

def row (s : Source) (rows : Graph Event) (n slots : Nat) (r : Route)
    (call : Bool) (b : Nat) (copies : List Slot)
    : Bool :=
  let steps := plan n r call b
  decide
    (rows b = some (steps.flatMap Step.source,successors call b)
      ∧ s.routes b = some (routing steps 0)
      ∧ (∀ e ∈ steps.flatMap Step.events, e.1 < slots)
      ∧ (∀ i ∈ List.range slots,
          let uses := uses (prior r b ++ steps) i
          fromEntry (decide (i < n)) uses = some [⟨[],.move⟩]
          ∨ fromEntry (decide (i < n)) uses = some []
          ∨ (∃ d ∈ copies, d.1 = i ∧ fromEntry (decide (i < n)) uses = some [⟨d.2,.copy⟩])))

-- Obtain the route and call edge from the source itself. Failure to
-- project either one fails the check, including for an unused function.
def test (s : Source) (rows : Graph Event) (n slots : Nat) (copies : List Slot := [])
    : Bool :=
  match s.routes 0,rows 0 with
  | some [(0,r)],some (_,js) =>
      let call := !js.isEmpty
      (transfer s n r
        || decide (r = Route.promote n ∧ s.reference n = some false ∧ s.fields n = []))
      && row s rows n slots r call 0 copies
      && (!call || row s rows n slots r call 1 copies)
  | _,_ => false

end Rust.Borrow.Flow.Owned

namespace Rust.Translation
open Borrow.Flow
open Rattle.Language (local_types)

def checkTransfers (c : MIR.Crate) (facts : Nat → BorrowEvidence) : Bool :=
  (List.range c.size).all
    fun i =>
      match c[i]? with
      | none => false
      | some mir =>
          let p := (facts i).project c i
          Structural.runtime mir.body
          && Owned.test p.metadata p.rows mir.body.argumentCount mir.body.locals.size

def checkFrames (c : MIR.Crate) : Bool :=
  (Rust.translate c).isOk
  && (List.range c.size).all
      fun i =>
        match c[i]?,linkedFunction c i with
        | some mir,some f =>
            f.parameters.length == mir.body.argumentCount
            && decide (mir.body.locals.size ≤ (local_types f).length)
        | _,_ => false

end Rust.Translation
