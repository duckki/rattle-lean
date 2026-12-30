-- Local: Run the executable premises of the judgment tactics across open captures.
module

public import Rust.Proofs.Coverage.Dispatch
public import Rust.Proofs.Coverage.LinkedFrame
public import Rust.Proofs.Coverage.Cells
public import Rust.Proofs.Coverage.Linear
public import Rust.Proofs.Coverage.OriginRows
public import Rust.Proofs.Coverage.Generic
public import Rust.Proofs.Coverage.Permissions
public import Rust.Proofs.Coverage.Loops
public import Rust.Translation.Projection.LinkOpen

@[expose] public section
open Rust Rust.Coverage Rust.Translation Rust.Translation.Import
open Rattle.Language Rattle.Sep.Statements

namespace Scan

/-- Read the compiled signature in the callee's own type environment. -/
def signature (out : Rattle.MIR) (id : Nat) : Option (List Concrete × Concrete) := do
  let item ← out.functions[id]?
  guard (item.id == id)
  let f := item.item
  let env ← instantiate (Linked.declarations out) f.generics []
  let ps ← f.parameters.mapM (concrete_type x86_64 env)
  let c ← concrete_type x86_64 env f.result
  return (ps,c)

def localTy (m : Rust.MIR.Function) (i : Nat) : Option Rust.MIR.Ty := do
  let slot := Rust.MIR.sourceLocal m.body.argumentCount i
  m.types[← m.body.locals[slot]?]?

def scalar : Rust.MIR.Ty → Option Concrete
  | .unit => some (.scalar .unit)
  | .bool => some (.scalar .bool)
  | .int k => some (.scalar (.int (tagType k)))
  | _ => none

def cell (m : Rust.MIR.Function) (i : Nat) : Option Concrete := do
  let some (.ref _ t) := localTy m i | none
  scalar (← m.types[t]?)

/-- A loaded owner header names the payload in the projected source
    layout. A raw pointer without such a declaration gets no name. -/
def contents (m : Rust.MIR.Function) (i offset : Nat) : Option Borrow.Places.Path := do
  guard (offset == 0)
  if let some path := ownedPath m i then return path
  let .ref _ t ← localTy m i | none
  match ← m.types[t]? with
  | .boxed _ => return .behind :: Borrow.Places.field 1
  | .borrowAllocated .. => return .behind :: Borrow.Places.field 2
  | _ => none

def inputs (m : Rust.MIR.Function) (f : Rattle.Language.Function) : Inputs :=
  let roots := (List.range f.parameters.length).filter fun i => (referenceKind m i).isSome
  if roots.isEmpty && (control f).isNone then
    .values
  else
    .registers
      {
        roots,
        contents := contents m
        cap := fun i => referenceKind m i == some true
        fields := fun i => (cell m i).toList.map fun ty => (0,ty)
      }

def typed {D : Declarations} (m : Rust.MIR.Function) (s : Borrow.Flow.Source) (f : Rattle.Language.Function)
    (F : Frame D)
    : Inputs → Bool
  | .values =>
      (follow (s.accesses f) 0 []).any
        (checkTransfers (noFields D) F f.body)
  | .registers args =>
      checkDispatch F s f args m.body.basicBlocks.size
      || (rootsMatch F s f args
          && (s.accesses f 0).any
              fun (events,next) =>
                next.isEmpty
                && (s.routes 0).any
                    fun table =>
                      checkRegisters F s f args Rust.References.initialLocations
                        (Rust.References.actions 0 events table) f.body)
  | _ => false

def check {D : Declarations} (out : Rattle.MIR) (m : Rust.MIR.Function)
    (s : Borrow.Flow.Source) (f : Rattle.Language.Function) (F : Frame D) :=
  let args := (inputs m f).args
  typed m s f F (inputs m f) || checkStraight F s f args ||
    checkDispatch F s f (withCalls args (signature out))
      m.body.basicBlocks.size (signatures args (signature out)) ||
    ((List.range f.parameters.length).any fun i =>
      checkCell F s f i || checkIndirect F s f i) || Linear.check F s f

def typing (out : Rattle.MIR) (m : Rust.MIR.Function) (s : Borrow.Flow.Source)
    (f : Rattle.Language.Function) :=
  Linked.checkFrame out f (check out m s f)

theorem typing_sound {out m s f} (ok : typing out m s f) : Linked.Typed out f s := by
  apply Linked.checkFrame_sound ok
  intro F passed
  simp only [check,Bool.or_eq_true] at passed
  rcases passed with (((ok | checked) | calls) | cells) | linear
  · refine ⟨inputs m f,?_⟩
    generalize inputs m f = args at ok ⊢
    cases args <;> simp only [typed] at ok <;> try contradiction
    · exact typedFromMIR [] (noFields _) ok
    · rw [Bool.or_eq_true,Bool.and_eq_true] at ok
      exact ok.elim dispatch_sound (fun h => registeredFromMIR h.1 h.2)
  · exact ⟨_,straight_sound checked⟩
  · exact ⟨_,dispatchWithCalls_sound calls⟩
  · obtain ⟨_,_,valid⟩ := List.any_eq_true.mp cells
    simp only [Bool.or_eq_true] at valid
    rcases valid with cell | indirect
    · exact ⟨_,cell_sound cell⟩
    · exact ⟨_,indirect_sound indirect⟩
  · exact ⟨_,Linear.sound linear⟩

def borrow (s : Borrow.Flow.Source) (f : Rattle.Language.Function) (p : Modes)
    (n : Nat) :=
  (valueRows s f (List.range n)
  && ((n ≤ 5
        && checkPaths (s.accesses f) p f.parameters.length (local_types f).length n 0 [])
      || Loops.verify s f p (min n 16))) ||
    (n ≤ 5 && (OriginRows.verify none s f (List.range n) ||
      OriginRows.verify ((s.routes 0).bind fun xs => xs.head?.map Prod.snd) s f (List.range n)) &&
      checkPaths (s.accesses f) p f.parameters.length (local_types f).length n 0 [])

theorem borrow_sound {s : Borrow.Flow.Source} {f p n}
    (perms : s.permissions = permissions p) (ok : borrow s f p n)
    : Rust.BorrowSafe s f := by
  simp only [borrow,Bool.and_eq_true,Bool.or_eq_true] at ok
  rcases ok with ⟨shape,⟨_,paths⟩ | inv⟩ | ⟨⟨_,rows | rows⟩,paths⟩
  · exact checkedPaths _ _ _ perms shape paths
  · exact Loops.sound _ _ _ perms shape inv
  · exact OriginRows.sound perms rows paths
  · exact OriginRows.sound perms rows paths

end Scan
