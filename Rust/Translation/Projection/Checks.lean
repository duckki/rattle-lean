-- Local: Finite checks on source transfers and linked frame sizes.
module

public import Rust.Translation.Projection.Borrow
public import Rust.Translation.Structural
public import Rust.BorrowSafety.Analysis.Owned

@[expose] public section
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
