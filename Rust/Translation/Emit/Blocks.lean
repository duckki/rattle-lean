-- Local: Emit statements, discriminant writes and dispatch loops for nested storage scopes.
module

public import Rust.Translation.Emit.Terminators
public import Rust.Translation.Emit.Storage
public import Rattle.Logic.Semantics.Language.Layout

@[expose] public section
namespace Rust.TypedBody.Emit

open Miri.MIR
open Rust.Translation (getAt slotTy srcTy placeTy)

-- Ask Rattle's own erasure and layout rules which bytes a tag occupies.
-- Uninstantiated parameters have no entry. Erased pointers to them still
-- have their usual layout. This uses the same target as MIR.interpret.
def enumShape (s : State) (crate : MIR.Crate) (dest : Nat)
    : Option Rattle.Language.Shape := do
  let table : Rattle.Typed.Table := ⟨[],s.params.toList,[],s.terms.toList,s.terms.size⟩
  let lang := languageItems s.first
  let g := Rattle.Typed.erase_table lang table
  let defs := typeDefinitions crate s.layouts (s.first - s.layouts.size)
  let d : Rattle.Language.Declarations :=
    ⟨
      Rattle.Language.x86_64,
      ⟨128⟩,
      fun i => (defs.lookup i).map Prod.snd,
      fun _ => none,
      0,
      fun _ => none
    ⟩
  let env :=
    Rattle.Language.add_terms d.target (fun _ _ => none) g.terms
      (List.replicate g.parameter_count none)
  let c ← Rattle.Language.concrete_type d.target env (Rattle.Typed.erase lang table dest)
  Rattle.Language.shape_of d c

def writeTag (base : Rattle.Typed.Place) (start size bits : Nat) : M Unit := do
  let k : Rattle.Language.IntTy ←
    match size with
    | 1 => pure .u8
    | 2 => pure .u16
    | 4 => pure .u32
    | 8 => pure .u64
    | _ => throw "invalid discriminant width"
  let t ← term (.scalar (.int k))
  let ptr ← term (.pointer true t)
  let address ← assignTemp ptr (.address base)
  let atTag ←
    if start == 0 then
      pure address
    else do
      let bytes := Rattle.Typed.Operand.constant (← term (.scalar .usize)) start
      shiftPointer (.move address) bytes ptr none false false
  emit (.write (.deref (.variable atTag) t) (.constant t bits))

def statement (st : StatementKind) : M Unit := do
  match st with
  | .StorageLive _ | .StorageDead _ => throw "unhandled storage boundary"
  | .PlaceMention p =>
      -- Evaluate the place, including projections, without loading it.
      let elem ← placeTy p
      let path ← place p
      if (← srcTy elem) matches .slice _ | .dynamic .. then
        -- The address of an unsized place is the wide pointer itself.
        let (ptr,metadata) ← rawWords .Not elem
        let _ ← assignTemp ptr (.read (.field path 0 ptr))
        let _ ← assignTemp metadata (.read (.field path 1 metadata))
      else
        let _ ← assignTemp (← term (.pointer false (← ty elem))) (.address path)
  | .Assign p x => assign p x
  | .SetDiscriminant p tag =>
      let dest ← placeTy p
      let .aggregate kind _ ← srcTy dest | throw "expected an enum"
      unless kind matches .frame .. do
        let defn := representation (fixedTags (← read).functions) kind
        unless tag < defn.variants.length do
          throw "unknown enum variant"
        let base ← place p
        let t ← ty dest
        if let some shape := enumShape (← get) (← read).functions t then
          if let some bits := Rattle.Language.tag_of_variant shape tag then
            return ← writeTag base shape.tag.start shape.tag.size bits
          unless shape.untagged == some tag do
            throw "uninhabited variant"
          -- The payload itself selects this variant. Evaluate the place,
          -- including any bounds checks, but do not touch its bytes.
          let _ ← assignTemp (← term (.pointer true t)) (.address base)
          return
        -- Explicit and inferred integer representations both put the tag
        -- at offset zero. A single untagged variant has no tag bytes.
        if let some repr := defn.repr.tag then
          let value ←
            match kind with
            | .tagged _ _ _ values => do
                let some n := values[tag]? | throw "missing enum tag"
                pure n
            | _ => pure (Int.ofNat tag)
          let width := Rattle.Language.width repr
          return ← writeTag base 0 (width / 8) (value % (2 ^ width : Int)).toNat
        unless defn.variants.length == 1 do
          throw "could not resolve enum tag"
        let _ ← assignTemp (← term (.pointer true t)) (.address base)
        return
      let .aggregate (.frame _ _ saved) (state :: _) ← srcTy dest
      | throw "expected an async state transition"
      unless tag > 0 && tag < saved.length + 3 do
        throw "unsupported async state"
      let t ← ty state
      let v ← assignTemp t (.operand (.constant t tag))
      emit (.write (.field (← place p) 0 t) (.move v))
  | .Intrinsic (.Assume condition) => assumeTrue (← operand condition)
  | .Intrinsic (.CopyNonOverlapping a) =>
      let _ ← bulk "copy_nonoverlapping" (← [a.source,a.destination,a.count].mapM operand)
  | .FakeRead ..
  | .AscribeUserType ..
  | .Coverage ..
  | .ConstEvalCounter
  | .BackwardIncompatibleDropHint ..
  | .Nop => pure ()

-- The first piece of a block uses its storage entry label. Every storage
-- boundary gets a fresh continuation number above the original blocks.
structure Piece where
  label : Nat
  stack : Translation.Storage.Stack
  entering : Bool
  body : Rattle.Typed.Body

def pieces (b : BasicBlock) (start freshId : Nat) (entry : Translation.Storage.Entry)
    (managed hidden : List LocalId)
    : M (List Piece × Nat) := do
  let mapped := (← get).mapped
  let inactive := (managed ++ hidden ++ mapped).filter (!entry.live.contains ·)
  modify
    fun s => {s with code := #[],cleanup := b.cleanup,inactive,redirects := entry.targets}
  let mut stack := entry.live.filter managed.contains
  let mut label := start
  let mut next := freshId
  let mut entering := false
  let mut rows := #[]
  for st in b.statements do
    match st.kind with
    | .StorageLive x | .StorageDead x =>
        if mapped.contains x && !(← get).inactive.contains x then
          for release in ← releaseMapped x do
            emit release
        if st.kind matches .StorageLive _ then
          modify fun s => {s with inactive := s.inactive.erase x}
        else
          modify fun s => {s with inactive := s.inactive.insert x}
        if hidden.contains x || mapped.contains x then
          if st.kind matches .StorageLive _ then
            -- A constant of type MaybeUninit<T> writes uninitialized
            -- bytes, including padding, without decoding an old T.
            let bytes ← term (.maybe_uninit (← ty (← slotTy x)))
            let var ← variableOf x
            let ptr ←
              if mapped.contains x then do
                let size ← fresh (← term (.scalar .usize))
                emit (← slotSize x size)
                mapStorage var size
                pure var
              else
                assignTemp (← term (.pointer true bytes)) (.address (.variable var))
            emit (.write (.deref (.variable ptr) bytes) (.constant bytes 0))
          continue
        for action in Translation.Storage.actions stack st.kind do
          let .ok after := Translation.Storage.next stack action
          | throw "unbalanced storage"
          emit (← setPc next)
          -- Leave exactly the inner loop and its enclosing block. The
          -- enclosing scope frees storage before the outer loop resumes.
          if action matches .StorageDead _ then emit (.exit 1)
          rows := rows.push (Piece.mk label stack entering (seq (← get).code.toList))
          modify fun s => {s with code := #[]}
          stack := after
          entering := action matches .StorageLive _
          label := next
          next := next + 1
    | _ => statement st.kind
  let original ← getAt (← read).functions (← get).caller
  match original.body.basicBlocks[entry.source]?.map
          (fun (b : BasicBlock) => b.terminator.kind) with
  | some (.TailCall fn xs _) =>
      if (← get).stack.isEmpty then
        terminator b.terminator.kind
      else
        tailCall start stack.length fn xs
  | _ => terminator b.terminator.kind
  return ((rows.push ⟨label,stack,entering,seq (← get).code.toList⟩).toList,next)

-- One dispatch loop per distinct stack, shared by all its entry sites.
-- An entry label occurs at both levels. Its parent allocates the local,
-- then the child executes the actual continuation on that same label.
def dispatchScopes (rows : List Piece) (pc : Nat)
    : Nat → Translation.Storage.Stack → Except String Rattle.Typed.Statement
  | 0,_ => throw "storage scope depth exceeded"
  | fuel + 1,path => do
      let cases := (rows.filter (·.stack == path)).map (fun r => (r.label,r.body))
      let children := rows.filter (fun r => r.entering && r.stack.tail == path)
      let mut choices := arms cases (seq [.unreachable])
      for i in (children.filterMap (·.stack.head?)).eraseDups do
        let labels := (children.filter (·.stack.head? == some i)).map (·.label)
        let inner ← dispatchScopes rows pc fuel (i :: path)
        choices := .arm labels (seq [.scope [i] (seq [.block (seq [inner])])]) choices
      return .loop (seq [.switch (.variable pc) choices])

def compileBlocks (b : Body) (managed hidden : List Nat)
    (entries : Array Translation.Storage.Entry)
    : M Rattle.Typed.Body := do
  let count := if entries.isEmpty then b.basicBlocks.size else entries.size
  let mut freshId := count
  let mut rows := #[]
  for label in [:count] do
    let entry := (entries[label]?).getD ⟨label,[],[]⟩
    let i := entry.source
    let bb ← getAt b.basicBlocks i "basic blocks"
    try
      let (parts,next) ← pieces bb label freshId entry managed hidden
      rows := rows ++ parts.toArray
      freshId := next
    catch e =>
      throw s!"bb{i}: {e}"
  modify fun s => {s with cleanup := false,redirects := [],inactive := []}
  let some start := rows[0]? | throw "missing entry block"
  let some (pc,_) := (← get).pc | return start.body
  let .ok loop := dispatchScopes rows.toList pc (managed.length + 1) []
  | throw "invalid storage nesting"
  return seq [← jump 0,loop]

end Rust.TypedBody.Emit
