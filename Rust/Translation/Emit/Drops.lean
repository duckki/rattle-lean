-- Local: Emit structural and user-defined destructors, including cleanup after a panic.
module

public import Rust.Translation.Emit.Signatures
public import Rust.Translation.Emit.Memory

@[expose] public section
namespace Rust.TypedBody.Emit

open Miri.MIR
open Rust.Translation (getAt srcTy)

-- Structural glue can also be required without a generic parameter.
def needsDrop : Nat → TyId → M Bool
  | 0,_ => throw "recursive drop type"
  | fuel + 1,t => do
      match ← srcTy t with
      | .param _ | .associated .. | .boxed _ => return true
      | .array _ 0 | .aggregate .sliceRef _ => return false
      | .array e _ | .arrayParam e _ | .slice e => needsDrop fuel e
      | .aggregate kind ts =>
          if (Translation.destructor (← read).functions kind).isSome then return true
          ts.anyM (needsDrop fuel)
      | _ => return false

-- A second panic while destroying fields aborts immediately. The first
-- is propagated only after the remaining fields and storage are released.
def rememberPanic (flag : Nat) : M Rattle.Typed.Body := do
  let bit ← term (.scalar .bool)
  return seq
    [.branch (.copy flag) (seq [.abort])
      (seq [.assign flag (.operand (.constant bit 1))])]

def userDrop (failed : Option Nat) (kind : MIR.Aggregate) (t : TyId)
    (p : Rattle.Typed.Place)
    : M (List Rattle.Typed.Statement) := do
  let fs := (← read).functions
  let some id := Translation.destructor fs kind | return []
  let f ← getAt fs id "functions"
  let .ref .Mut self ← getAt f.types (← getAt f.body.locals 1)
  | throw "expected &mut self"
  let .aggregate k _ ← getAt f.types self | throw "expected nominal self"
  let .unit ← getAt f.types (← getAt f.body.locals 0) | throw "drop must return unit"
  unless f.body.argumentCount == 1 && kind == k do
    throw "invalid destructor signature"
  let ts ← destructorArgs t id
  let subst := args (← substitution id ts)
  let ptr ← fresh (← term (.reference .inferred .unique (← ty t)))
  let unit ← term (.scalar .unit)
  let borrow := Rattle.Typed.Statement.assign ptr (.borrow .unique p)
  let some flag := failed | return [
                              borrow,
                              .call (← fresh unit) (.function id subst) [.move ptr]
                            ]
  let some n := (← get).workers.idxOf? id | throw "missing destructor unwind entry"
  let result ← fresh (← outcomeTy unit)
  return [
    borrow,
    .call result (.function (Translation.workerBase fs + n) subst) [.move ptr],
    .switch (.variable result) (arms [(1,.skip)] (← rememberPanic flag))
  ]

-- Arrays use a loop so the size of the body is independent of the
-- array length. Exit 1 leaves the surrounding block, exit 0 continues.
def dropLoop (index : Nat) (limit : Rattle.Typed.Operand)
    (element : List Rattle.Typed.Statement) (start : Option Rattle.Typed.Rvalue := none)
    : M (List Rattle.Typed.Statement) := do
  let usize ← term (.scalar .usize)
  let done ← fresh (← term (.scalar .bool))
  let test := Rattle.Typed.Statement.assign done (.binary .eq (.copy index) limit)
  let next :=
    Rattle.Typed.Statement.assign index
      (.binary (.add .strict) (.copy index) (.constant usize 1))
  let body := seq ([test,.branch (.copy done) (seq [.exit 1]) .skip] ++ element ++ [next])
  return [
    .assign index (start.getD (.operand (.constant usize 0))),
    .block (seq [.loop body])
  ]

/-- The open caller imports the allocator's release entry. Its provider
    must run the payload destructor and free the allocation on both exits.
    Preserve the complete owner as a moved argument. In a linked program
    the driver still emits the table dispatch or explicit unmapping. -/
def importedRelease (first t e : Nat) (p : Rattle.Typed.Place) (failed : Option Nat) :
    M (List Rattle.Typed.Statement) := do
  let owner ← ty t
  let state ← get
  let entry ← match state.releases.find? (fun (use,_) =>
      use.owner == t && use.reporting == failed.isSome) with
    | some (use,_) => pure use.entry
    | none => do
      let id := state.nextImport first
      modify fun s => {s with releases := (⟨id,t,e,failed.isSome⟩,owner) :: s.releases}
      pure id
  let arg ← fresh owner
  let result ← fresh (← term (if failed.isSome then .scalar .bool else .scalar .unit))
  let code := [Rattle.Typed.Statement.assign arg (.take p),
               .call result (.function entry (args [])) [.move arg]]
  let some flag := failed | return code
  return code ++ [.branch (.move result) (← rememberPanic flag) .skip]

def dropCode (failed : Option Nat)
    : Nat → TyId → Rattle.Typed.Place → M (List Rattle.Typed.Statement)
  | 0, _, _ => throw "recursive by-value drop"
  | fuel + 1, t, p => do
      unless ← needsDrop (fuel + 1) t do
        return []
      match ← srcTy t with
      | .boxed e =>
          if let some first := (← get).constantBase then
            return ← importedRelease first t e p failed
          if let .dynamic trait n ← srcTy e then
            let lang := languageItems (← get).first
            -- The release slot owns the allocation. Pass the two words as
            -- a borrow to avoid the implicit free after a by-value method.
            let receiver ← fresh (← objectType lang.mut_dyn trait n)
            let raised ← fresh (← term (.scalar .bool))
            let panic ←
              match failed with
              | some flag => rememberPanic flag
              | none => pure (seq [.abort])
            return [
              .assign receiver (.reborrow p),
              .call raised (.dyn_method none trait (2 * n) (args [])) [.move receiver],
              .branch (.move raised) panic .skip
            ]
          let ptr ← fresh (← ty t)
          let mut code := [Rattle.Typed.Statement.assign ptr (.take p)]
          if let .slice elem ← srcTy e then
            let usize ← term (.scalar .usize)
            let length ← fresh usize
            let dataTy ← term (.pointer true (← ty elem))
            let data ← fresh dataTy
            code :=
              code
              ++ [
                .assign length (.read (.field (.variable ptr) 1 usize)),
                .assign data (.read (.field (.variable ptr) 0 dataTy))
              ]
            if ← needsDrop fuel elem then
              let index ← fresh usize
              let element ←
                dropCode failed fuel elem (.element (.variable ptr) index (← ty elem))
              code := code ++ (← dropLoop index (.copy length) element)
            return code ++ (← freeBox elem (.move data) (some length))
          unless (← srcTy e) matches .bool | .int _ | .float _ do
            let s ← get
            let some k := s.instances.idxOf? (s.caller,e) | throw "missing Box drop glue"
            let base :=
              Translation.workerBase (← read).functions + s.workers.length + 2 * k
            let arg ← fresh (← term (.reference .inferred .unique (← ty e)))
            code :=
              code ++ [.assign arg (.borrow .unique (.deref (.variable ptr) (← ty e)))]
            let target :=
              Rattle.Typed.Callee.function (base + failed.isSome.toNat)
                (args (List.range s.params.size))
            if let some flag := failed then
              let raised ← fresh (← term (.scalar .bool))
              code :=
                code
                ++ [
                  .call raised target [.move arg],
                  .branch (.move raised) (← rememberPanic flag) .skip
                ]
            else
              code :=
                code ++ [.call (← fresh (← term (.scalar .unit))) target [.move arg]]
          return code ++ (← freeBox e (.move ptr))
      | .param _ | .associated .. =>
          let w ← dropWitness t
          let some flag := failed | return [.drop p w]
          -- Method one borrows the same address as ordinary drop glue.
          -- True reports a Rust panic. Finish the remaining fields after
          -- the first panic, abort immediately on a second one.
          let ptr ← fresh (← term (.reference .inferred .unique (← ty t)))
          let bit ← term (.scalar .bool)
          let raised ← fresh bit
          let lang := languageItems (← get).first
          let panic ← rememberPanic flag
          return [
            .assign ptr (.borrow .unique p),
            .call raised (.method w lang.drop 1 (args [])) [.move ptr],
            .branch (.move raised) panic .skip
          ]
      | .slice elem =>
          -- Borrow only the live interval. Its owner releases the backing
          -- allocation separately, also when an element destructor panics.
          let usize ← term (.scalar .usize)
          let view ← fresh (← slice .Mut elem)
          let length ← fresh usize
          let index ← fresh usize
          let element ←
            dropCode failed fuel elem (.element (.variable view) index (← ty elem))
          return [
            .assign view (.reborrow p),
            .assign length (.read (.field (.variable view) 1 usize))
          ]
          ++ (← dropLoop index (.copy length) element)
      | .array e n | .arrayParam e n =>
          let usize ← term (.scalar .usize)
          let mut init := []
          let mut limit := Rattle.Typed.Operand.constant usize n
          if (← srcTy t) matches .arrayParam .. then
            let length ← fresh usize
            init := [Rattle.Typed.Statement.assign length (.const_value (← ty n))]
            limit := .copy length
          let index ← fresh usize
          let element ← dropCode failed fuel e (.element p index (← ty e))
          return init ++ (← dropLoop index limit element)
      | .aggregate .arrayIter [array] =>
          -- An early exit or panic drops only the still-live middle in
          -- ascending index order, with the same unwind flag as an array.
          let e ←
            match ← srcTy array with
            | .array e _ | .arrayParam e _ => pure e
            | _ => throw "invalid iteration storage"
          let word ← term (.scalar .usize)
          let index ← fresh word
          let limit ← fresh word
          let data := Rattle.Typed.Place.field p 0 (← ty array)
          let element ← dropCode failed fuel e (.element data index (← ty e))
          let loop ← dropLoop index (.copy limit) element (some (.read (.field p 1 word)))
          return .assign limit (.read (.field p 2 word)) :: loop
      | .aggregate (kind@(.frame _ captures states)) (state :: fields) =>
          -- A linked rustc coroutine_drop is the whole drop shim. It
          -- handles the unpolled state, flags and all unwind edges.
          if (Translation.destructor (← read).functions kind).isSome then
            return ← userDrop failed kind t p
          for capture in fields.take captures do
            if ← needsDrop fuel capture then
              throw "missing coroutine drop body for owned capture"
          -- Returned and panicked frames have already run the explicit MIR
          -- drops. A suspended frame owns only that variant's saved locals.
          let tag ← fresh (← ty state)
          let mut branches := #[]
          for variant in states, j in [:states.length] do
            let mut actions := #[]
            let mut count := 0
            for slot in variant.dropOrder.getD variant.fields do
              let some e := fields[captures + slot]? | throw "missing saved local"
              if ← needsDrop fuel e then
                count := count + 1
                let child := Rattle.Typed.Place.field p (1 + captures + slot) (← ty e)
                actions := actions ++ (← dropCode failed fuel e child).toArray
            if count > 1 && variant.dropOrder.isNone then
              throw "multiple saved destructors require a cancellation order"
            branches := branches.push (3 + j, seq actions.toList)
          return [
            .assign tag (.read (.field p 0 (← ty state))),
            .switch (.variable tag) (arms branches.toList .skip)
          ]
      | .aggregate kind ts =>
          let before ← userDrop failed kind t p
          let variants := (Translation.layout kind).variants
          let mut branches := #[]
          for fields in variants, tag in [:variants.length] do
            let mut actions := #[]
            for field in fields, i in [:fields.length] do
              let .generic k := field | throw "unsupported drop field"
              let some child := ts[k]? | throw "missing drop field type"
              let id ← ty child
              let slot :=
                if variants.length = 1 then
                  Rattle.Typed.Place.field p i id
                else
                  .payload p tag i id
              actions := actions ++ (← dropCode failed fuel child slot).toArray
            if variants.length = 1 then return before ++ actions.toList
            branches := branches.push (tag,seq actions.toList)
          return before ++ [.switch p (arms branches.toList (seq [.unreachable]))]
      | _ => throw "missing structural drop glue"

end Rust.TypedBody.Emit
