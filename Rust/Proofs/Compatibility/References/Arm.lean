-- Local: Recover outcome-specific initialization and resources across cleanup edges.
module

public import Rust.Proofs.Compatibility.References.Index
public import Rust.Proofs.Compatibility.Control.Calls
public import Rust.Logic.Typing.References.Dispatch

@[expose] public section
namespace Rust.References

open Rattle Rattle.Language Rattle.Assertions Rattle.Denotation Rattle.Triples
open Rattle.Triples.State Rattle.Sep.Statements Rust.Proofs Rust.Transfers
open Rust.Borrow.Places Rust.Borrow.Flow Rust.Compatibility Rust.Storage

variable {C : Type} {D : Declarations} {F : Frame D} {f : Language.Function}
  {src : Source} {args : RegisterTypes} {starts : Locations} {count pc : Nat}
  {xs : List Action} {body : Body} {s : Point} {next : List Nat}
  {offsets : Nat → Locations → Prop} {l : Locals} {base : Local → Pointer}
  {P : Local → Value → Pred C} {L : Logic (space C)} {m : RunClaims}
  {claim : Claim} {carry : Pred C} {post : Flow → Pred C}

theorem Arm.run (arm : Arm F f src args count pc offsets next starts xs body)
    (machine : L.machine_state = machine_state C m)
    (own : ∀ i ∈ args.roots, Footprint D (P i) (args.cap i) (args.fields i))
    (typed : ∀ i ∈ args.roots, HasType D (.scalar .non_null) (.ptr (base i)))
    (calls : CallContracts D L claim args carry)
    (pending : Pending F src f args.cap base s starts l xs)
    (result
      : ∀ w,
          HasType D F.result w
          → Entails (bundle P base args.roots ∗ carry) (post (.returning w)))
    (jump
      : Continue F src args.cap base (edgeTo src count pc offsets next)
          s (bundle P base args.roots ∗ carry) post)
    (via
      : ∀ {ys targets},
          OnEdge src f count next ys targets
          → Views src s.env args.cap base starts l
          → Transfers.Ready F (written s) l
          → ∃ q,
              Pending F src f args.cap base q starts l ys
              ∧ Continue F src args.cap base (edgeTo src count pc offsets targets)
                  q (bundle P base args.roots ∗ carry) post)
    : Triple L claim (bundle P base args.roots ∗ carry)
        (run_body (context_for F) F.locals body l) post := by
  cases arm with
  | ordinary ops => exact ops.run machine own typed calls pending result jump
  | @indexed index keys _ _ _ _ _ _ bound idx yes no access fallback =>
      obtain ⟨v,get,hv,done⟩ := pending.register (mode := false) bound idx
      obtain ⟨n,bits,word⟩ := usize_index (F := F) hv
      obtain ⟨views,ready⟩ := done.done
      apply dispatch_step get bits
      rw [blockAt]
      cases hit : is_some (Language.find (eqb n) keys) with
      | true =>
          obtain ⟨_,read,success⟩ := via yes views ready
          exact access.run machine own typed calls read result success bound idx get word
            (by assumption)
      | false =>
          obtain ⟨_,other,fail⟩ := via no views ready
          exact fallback.run machine own typed calls other result fail
  | @report dst tag x name callee params status payload ops reads normal unwind success panic yes no
      early depth resolve declared rule inputs dest plain disc temp keep value out good bad ok fail
    =>
      obtain ⟨views,ready⟩ := pending.done
      obtain ⟨_,passed,returning⟩ := via good views ready
      obtain ⟨_,failed,cleanup⟩ := via bad views ready
      obtain ⟨vs,read,types,write⟩ := inputs.read passed
      obtain ⟨_,_,_,skip⟩ := inputs.read failed
      obtain ⟨z,rest,can,pre,ledger,after⟩ :=
        (calls.frame (B := bundle P base args.roots) _ _ _ declared vs types).release
      let A := bundle P base args.roots ∗ carry
      apply call_report (after := fun r => given (HasType D status (outcome status r)) A)
        early (depth l) (resolve l) read dest disc keep value z can pre ledger
      · intro w view bank h
        obtain ⟨⟨hw,reported⟩,kept⟩ := after w view bank h
        rw [rule] at reported
        obtain ⟨r,rfl,ht⟩ := reported
        exact ⟨hw,r,⟨rfl,ht⟩,hw,kept⟩
      · intro a ha
        apply with_fact
        intro hs
        have reg := (write.scratch plain dest hs).scratch temp disc
          (block_number (F := F) (n := 1) (by decide)).2
        exact ok.run machine own typed calls (reg.assign out value ha) result returning
      · intro hs
        apply with_fact
        intro _
        have reg := (skip.scratch plain dest hs).scratch temp disc
          (block_number (F := F) (n := 0) (by decide)).2
        exact fail.run machine own typed calls reg result cleanup

end Rust.References
