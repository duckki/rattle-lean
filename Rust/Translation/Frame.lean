-- Local: read the physical frame of the open Rust embedding using Rattle's type erasure.
module

public import Rust.Translation.Structural
public import Rust.Translation.Readback

@[expose] public section
namespace Rust.Structural.Frame
open Rattle Typed
open Rust.Embedding (Dispatch)
open Miri.MIR (BasicBlock)

variable (s : Frame) (bbs : List BasicBlock)

def ctx : Typed.Lowering :=
  {lang := TypedBody.languageItems s.env.first, f := s.function bbs, convention := plain}

def slotTy (i : Nat) :=
  (s.ctx bbs).mir_ty (s.localType (min i (s.locals - 1)))

def spills (xs : List Nat) (arms : Language.Arms) : Dispatch :=
  xs.foldr
    (fun i rest =>
      .store (.deref (.copy (s.home (i + 1))) (s.slotTy bbs (i + 1))) (.copy i) rest)
    (.start s.pc arms)

def scopes (xs : List Nat) (inner : Dispatch) : Dispatch :=
  xs.foldr (fun i rest => .stack (s.home i) (s.slotTy bbs i) rest) inner

/-- The result occupies MIR local zero. Only the subsequent parameter
    slots receive values before the program counter is initialized. -/
def plan (arms : Language.Arms) : Dispatch :=
  s.scopes bbs (List.range (max 1 s.locals)) (s.spills bbs (List.range s.arity) arms)

end Rust.Structural.Frame
