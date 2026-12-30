-- Local: Relate dispatch arms to source rows, including split call outcomes.
module

public import Rust.Logic.Typing.References.Operations

@[expose] public section
namespace Rust.References
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.Borrow.Places Rust.Borrow.Flow Rust.Transfers

/-- An intermediate source row records the accesses on one edge of a
    call. It has no program counter of its own in the emitted body. -/
def OnEdge (src : Source) (f : Language.Function) (count : Nat) (next : List Nat)
    (xs : List Action) (targets : List Nat) :=
  ∃ k ∈ next,
    count ≤ src.arm k
    ∧ ∃ raw table,
        src.accesses f k = some (raw,targets)
        ∧ src.routes k = some table
        ∧ actions 0 raw table = xs

/-- Every index selected by the switch must designate a field of the
    declared array and a cell in the original argument's footprint. -/
def ArrayCells {D : Declarations} (F : Frame D) (args : RegisterTypes)
    (starts : Locations) (keys : List Nat) (i : Local) (place : Place) (path : Path)
    (c : Concrete) :=
  ∃ count off shape fields types,
    Projection F i place (.behind :: path) (.array_of c count) off
    ∧ HasLayout D (.array_of c count)
    ∧ shape_of D (.array_of c count) = some shape
    ∧ shape.variants = [fields]
    ∧ variants_of D (.array_of c count) = some [types]
    ∧ ∀ n,
        is_some (Language.find (eqb n) keys) = true
        → n < count
          ∧ ∃ part,
              fields[n]? = some part
              ∧ types[n]? = some c
              ∧ ((starts i).2 + off + part.offset,c) ∈ args.cellsAt (starts i).1

/-- A checked access on the selected edge. Source paths conservatively
    overlap at the array element even when runtime offsets differ. -/
inductive Indexed {D : Declarations} (F : Frame D) (f : Language.Function) (src : Source)
    (args : RegisterTypes) (edge : Locations → Local → Nat → Prop) (starts : Locations)
    (index : Local) (keys : List Nat)
    : List Action → Body → Prop where
  | load {i j t place path c xs tail}
    : ArrayCells F args starts keys i place path c → HasLayout D c
      → local_type F t = some c → local_type F j = some c → src.reference t = none
      → src.reference j = none → Operations F f src args edge starts xs tail
      → Indexed F f src args edge starts index keys
          (.inl (index,⟨[],.copy⟩)
            :: .inl (i,⟨.behind :: (path ++ [.left]),.copy⟩)
            :: .inl (j,⟨[],.write⟩)
            :: xs)
          (.assign t (.load (.element_of place (.copy index)))
            ⨾ .assign j (.operand (.copy t))
            ⨾ tail)
  | store {i place path c op reads xs tail}
    : ArrayCells F args starts keys i place path c → HasLayout D c → Storable D c
      → TypedOperand F f c op reads → Operations F f src args edge starts xs tail
      → Indexed F f src args edge starts index keys
          (reads.map Sum.inl
            ++ .inl (index,⟨[],.copy⟩)
                :: .inl (i,⟨.behind :: (path ++ [.left]),.write⟩)
                :: xs)
          (.store (.element_of place (.copy index)) op ⨾ tail)

/-- Match the body of a dispatch arm. A call with cleanup reads the same
    arguments on both edges and assigns the payload only on success. -/
inductive Arm {D : Declarations} (F : Frame D) (f : Language.Function) (src : Source)
    (args : RegisterTypes) (count pc : Nat) (offsets : Nat → Locations → Prop)
    (next : List Nat) (starts : Locations)
    : List Action → Body → Prop where
  | ordinary {xs b}
    : Operations F f src args (edgeTo src count pc offsets next) starts xs b
      → Arm F f src args count pc offsets next starts xs b
  | indexed {index keys hit miss access fallback yes no}
    : index < (local_types f).length
      → local_type F index = some (.scalar (.int (unsigned_word D.target)))
      → OnEdge src f count next access yes → OnEdge src f count next fallback no
      → Indexed F f src args (edgeTo src count pc offsets yes) starts index keys access
          hit
      → Operations F f src args (edgeTo src count pc offsets no) starts fallback miss
      → Arm F f src args count pc offsets next starts [.inl (index,⟨[],.copy⟩)]
          (dispatch index (.arm keys hit (.otherwise miss)))
  | report
    {dst tag x name callee params status payload ops reads normal unwind
      success panic yes no}
    : if_late name = none → (∀ l, callee_too_deep (context_for F) l name = false)
      → (∀ l, read_callee (context_for F) l name = some callee)
      → args.calls callee params status → args.returns callee = .report payload
      → Arguments F f params ops reads → local_type F dst = some status
      → src.reference dst = none → local_type F tag = some (.scalar (.int .u32))
      → src.reference tag = none → dst ≠ tag → local_type F x = some payload
      → src.reference x = none
      → OnEdge src f count next (reads.map Sum.inl ++ .inl (x,⟨[],.write⟩) :: success) yes
      → OnEdge src f count next (reads.map Sum.inl ++ panic) no
      → Operations F f src args (edgeTo src count pc offsets yes) starts success normal
      → Operations F f src args (edgeTo src count pc offsets no) starts panic unwind
      → Arm F f src args count pc offsets next starts []
          (callReport dst tag x name ops normal unwind)

end Rust.References
