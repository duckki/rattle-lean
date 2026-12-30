-- Local: Use explicit values for constant imports in finite dispatch proofs.
module

public import Rust.Proofs.Coverage.Callers
public import Rust.Proofs.Coverage.Finite

@[expose] public section
namespace Scan
open Rust Rust.Coverage Rust.Translation Rust.Translation.Import
open Rattle.Language Rattle.Sep.Statements

def decimalDigits (digits : List Char) (limit : Nat) : Option Nat := do
  guard (!digits.isEmpty)
  let mut k := 0
  for digit in digits.reverse do
    guard ('0'.toNat ≤ digit.toNat && digit.toNat ≤ '9'.toNat)
    k := 10 * k + (digit.toNat - '0'.toNat)
    guard (k ≤ limit)
  return k

/-- Source labels only suggest a postcondition. The report and the
    reflected theorem record the exact obligation for the provider. -/
def suggestedByte (s : String) : Option Nat := do
  if s == "u8::MIN" then return 0
  if s == "u8::MAX" then return 255
  let '8' :: 'u' :: '_' :: digits := s.toList.reverse | none
  guard (digits.length ≤ 3)
  decimalDigits digits 255

def suggestedWord (s : String) : Option Nat := do
  let 'e' :: 'z' :: 'i' :: 's' :: 'u' :: '_' :: digits := s.toList.reverse | none
  decimalDigits digits 64

def byteValues (item : OpenItem) (c : Caller) : List (Nat × Nat) :=
  c.constants.filterMap fun d => do
    let .typeConstant n := d.storage | none
    guard (d.result = .int .u8)
    let k ← suggestedByte (← item.constants[n]?)
    return (d.entry,k)

def scalarRules (values : List (Nat × Nat)) (id : Callee) : Rust.References.ResultRule :=
  match id.generic_args,values.lookup id.id with
  | [],some n => .known (.int .u8 (.pos n))
  | _,_ => .value

/-- Comparisons propose cuts. A mistaken association between a register
    and an import only changes the search, since every case checks all
    assignments and branches on the original Rattle instructions. -/
def comparisonCuts (values : List (Nat × Nat)) (f : Function) (i : Option Local) :=
  let outputs := Footprints.gather (fun stmt => match stmt with
    | .call x (.function id []) [] => (values.lookup id).toList.map (x,·)
    | _ => []) f.body
  let points := Footprints.gather (fun stmt => match stmt with
    | .assign _ (.binary op _ (.copy x) (.copy y)) =>
      let left := i.elim (outputs.lookup y).isSome (x == ·)
      if left || i.all (y == ·) then
        match outputs.lookup (if left then y else x) with
        | none => []
        | some k => match op with
          | .le => [if left then k+1 else k]
          | .lt => [if left then k else k+1]
          | _ => [k,k+1]
      else []
    | _ => []) f.body
  (List.range 256).filter fun n => 0 < n && points.contains n

def cutPoints (values : List (Nat × Nat)) (f : Function) (i : Local) :=
  comparisonCuts values f (some i)

/- A stable provider can protect a byte at a fixed displacement for
    the duration of a call. Split its possible values into intervals.
    All observations of that byte use the same interval. The provider
    supplies the read share and must justify the selected case. -/
namespace ByteProvider

abbrev Site := Nat × Nat

def suggestions (item : OpenItem) (c : Caller) : List Site := Id.run do
  if (byteValues item c).isEmpty then return []
  let constants := c.constants.filterMap fun d => if d.pointee.isSome then some d.entry else none
  if constants.isEmpty then return []
  let indices := Footprints.gather (fun st => match st with
    | .assign _ (.address_of (.further _ (.copy i)))
    | .assign _ (.address_of (.element_of _ (.copy i))) => [i]
    | _ => []) c.target.body
  if indices.isEmpty then return []
  let offsets := Footprints.gather (fun st => match st with
    | .assign i (.operand (.constant .usize n)) => if indices.contains i then [n] else []
    | _ => []) c.target.body
  return constants.flatMap fun id => offsets.eraseDups.map (id,·)

def cuts (item : OpenItem) (c : Caller) :=
  comparisonCuts (byteValues item c) c.target none

def domains (cuts : List Nat) := Control.chunks cuts (List.range 256)

/-- In particular a heuristic cut cannot rule out any source byte. -/
theorem complete {v : Nat} (lt : v < 256) (cuts : List Nat) :
    ∃ xs ∈ domains cuts, v ∈ xs := by
  apply List.mem_flatten.mp
  simpa [domains,Control.chunks_flatten] using lt

def certify (item : OpenItem) (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source)
    (site : Site) (hints : Control.Hints) (F : Frame (Linked.declarations c.image)) :
    Option (Σ inputs, PLift (WellTyped F s c.target inputs)) := do
  let ordinary := resultRules c false F
  let .readable (.array_of (.scalar (.int .u8)) n) false := ordinary ⟨site.1,[]⟩ | none
  guard (site.2 < n)
  let values := byteValues item c
  let base := declaredFootprints F m c
  let layout := (ParameterFields.infer F s c.target).getD {slots := [],bindings := [],cells := []}
  let proofs ← (domains (cuts item c)).mapM fun vs =>
    let returns := fun (id : Callee) =>
      if id = ⟨site.1,[]⟩ then
        Rust.References.ResultRule.refined ⟨site.2,.scalar (.int .u8),some (.u8,vs),[],[]⟩ false []
      else match scalarRules values id with
        | .value => ordinary id
        | rule => rule
    ParameterFields.certifyLayout F s c.target {base with returns} (importedSignature c F)
      m.body.basicBlocks.size hints layout
  ParameterFields.family proofs

def check (item : OpenItem) (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source)
    (site : Site) (hints : Control.Hints := {}) : Bool :=
  (suggestions item c).contains site &&
    Linked.checkFrame c.image c.target fun F => (certify item c m s site hints F).isSome

theorem sound {item c m s site hints} (ok : check item c m s site hints) :
    Linked.Typed c.image c.target s := by
  apply Linked.checkFrame_sound (Bool.and_eq_true_iff.mp ok).2
  intro F h
  obtain ⟨⟨inputs,p⟩,_⟩ := Option.isSome_iff_exists.mp h
  exact ⟨inputs,p.down⟩

end ByteProvider

def scalarCheck (item : OpenItem) (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source)
    (hints : Control.Hints := {}) : Bool :=
  let values := byteValues item c
  !values.isEmpty && Linked.checkFrame c.image c.target fun F =>
    let sig := importedSignature c F
    let cells := declaredFootprints F m c
    let calls := signatures {cells with returns := scalarRules values} sig
    c.target.parameters.zipIdx.any fun (ty,i) =>
      ty == .int .u8 && Control.checkFinite F s c.target calls m.body.basicBlocks.size hints i .u8
        (cutPoints values c.target i)

theorem scalarCheck_sound {item c m s hints} (ok : scalarCheck item c m s hints) :
    Linked.Typed c.image c.target s := by
  apply Linked.checkFrame_sound (Bool.and_eq_true_iff.mp ok).2
  intro F parts
  obtain ⟨⟨ty,i⟩,_,checked⟩ := List.any_eq_true.mp parts
  exact ⟨_,Control.finite_sound (Bool.and_eq_true_iff.mp checked).2⟩

/-- A printed length suggests a provider obligation. No fact about
    the caller follows from the spelling of a source constant. -/
def wordValues (item : OpenItem) (c : Caller) : List (Nat × Nat) :=
  c.constants.filterMap fun d => do
    let .typeConstant n := d.storage | none
    guard (d.result = .usize)
    let k ← suggestedWord (← item.constants[n]?)
    return (d.entry,k)

def indexDomains {D : Declarations} (F : Frame D) (s : Borrow.Flow.Source)
    (f : Function) (j : Nat) : Control.Domains := Id.run do
  let .seq _ (.seq (.loop (.seq (.switch _ arms) _)) _) := Storage.dispatchBody f.body | return []
  let code := Rust.Transfers.blockAt (s.arm j) arms
  return Footprints.gather (fun stmt => match stmt with
    | .assign _ (.address_of (.element_of p (.copy i))) =>
      match Footprints.select F p with
      | some ⟨_,_,.array_of _ n,_,_⟩ =>
        if n ≤ 64 then [(i,Results.below (unsigned_word D.target) n)] else []
      | _ => []
    | _ => []) code

/-- Request a domain on the way to a dynamic index. Stop at definitions
    and comparisons. This is a search heuristic only, since a comparison
    can constrain the index on just one of the outgoing branches. -/
def indexPlan {D : Declarations} (F : Frame D) (s : Borrow.Flow.Source)
    (f : Function) (n : Nat) (hints : Control.Hints) : List (Nat × Local × List Value) := Id.run do
  let .seq _ (.seq (.loop (.seq (.switch _ arms) _)) _) := Storage.dispatchBody f.body
    | return []
  let keys := (Control.initial s f n hints).keys
  let uses := keys.map fun j => (j,indexDomains F s f j)
  if uses.all (·.2.isEmpty) then return []
  let rows := keys.filterMap fun j => do
    let (events,next) ← s.accesses f j
    let code := Rust.Transfers.blockAt (s.arm j) arms
    let checks := Footprints.gather (fun st => match st with
      | .assign _ (.binary .lt _ (.copy i) _) => [i]
      | _ => []) code
    return (j,next,Control.writes events ++ checks)
  let mut proposed : List (Nat × Local × List Value) := []
  for (j,domains) in uses do
    for (i,vs) in domains do
      let mut needed := [j]
      for _ in [:keys.length] do
        let old := needed.length
        for (k,next,stop) in rows do
          if !needed.contains k && !stop.contains i && next.any needed.contains then
            needed := k :: needed
        if needed.length == old then break
      proposed := (needed.map fun row => (row,i,vs)) ++ proposed
  return proposed

/-- Propose bounded indices at array accesses. The dispatcher checks
    every proposed bound on all incoming edges, including loop edges. -/
def wordCheck (item : OpenItem) (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source)
    (hints : Control.Hints := {}) : Bool :=
  let values := wordValues item c
  !values.isEmpty && Linked.checkFrame c.image c.target fun F =>
    let sig := importedSignature c F
    let cells := declaredFootprints F m c
    let args := {cells with returns := fun id =>
      match id.generic_args,values.lookup id.id with
      | [],some k => .known (.int (unsigned_word (Linked.declarations c.image).target) (.pos k))
      | _,_ => resultRules c false F id}
    let calls := signatures args sig
    let n := m.body.basicBlocks.size
    let plan := indexPlan F s c.target n hints
    let localDomains := fun j => plan.filterMap fun (k,v) => if k == j then some v else none
    let hints := {hints with localDomains}
    let links := Control.linksFor F (withCalls args sig) c.target
    (([] :: Control.proposals links).any fun ls =>
      let h := {hints with links := ls}
      Control.check F s c.target calls n h ||
      Control.check F s c.target calls n (Control.compact s c.target n h)) ||
    ((ParameterFields.infer F s c.target).bind fun layout =>
      ParameterFields.certifyLayout F s c.target args sig n hints layout).isSome

theorem wordCheck_sound {item c m s hints} (ok : wordCheck item c m s hints) :
    Linked.Typed c.image c.target s := by
  apply Linked.checkFrame_sound (Bool.and_eq_true_iff.mp ok).2
  intro F parts
  rcases Bool.or_eq_true_iff.mp parts with direct | fields
  · obtain ⟨_,_,checked⟩ := List.any_eq_true.mp direct
    rcases Bool.or_eq_true_iff.mp checked with full | compact
    · exact ⟨_,Control.sound full⟩
    · exact ⟨_,Control.sound compact⟩
  · obtain ⟨⟨_,proof⟩,_⟩ := Option.isSome_iff_exists.mp fields
    exact ⟨_,proof.down⟩

/-- Propose an explicit input contract for a length that cannot be
    positive. The source type suggests the condition. Typing relies on
    the actual length field of the Rattle value at function entry. -/
def inputWords (m : Rust.MIR.Function) : List (Local × Storage.Linear.Trail × Nat) :=
  (List.range m.body.argumentCount).filterMap fun i => do
    let t ← m.body.locals[MIR.sourceLocal m.body.argumentCount i]?
    let .ref _ slice ← m.types[t]? | none
    let .slice elem ← m.types[slice]? | none
    guard (emptyType m (m.types.size + 1) elem)
    return (i,[(0,1)],0)

open Miri.MIR in
/-- A word observation belongs to a parameter, never to the contents
    of an address. Follow unique register copies through ordinary
    fields. The typing proof rechecks the actual Rattle projections. -/
def wordParameter (m : Rust.MIR.Function) :
    Nat → Miri.MIR.Operand → Option (Local × Storage.Linear.Trail)
  | 0,_ => none
  | fuel + 1,op => do
    let p ← match op with
      | .Copy p | .Move p => some p
      | _ => none
    guard (p.localId != 0)
    let t ← Projection.ownerType m p
    guard (m.types[t]? == some (.int .usize))
    if p.localId > m.body.argumentCount then
      guard p.projection.isEmpty
      let .Use fromOp _ ← localValue m p.localId | none
      wordParameter m fuel fromOp
    else
      let trail ← p.projection.toList.mapM fun step => do
        let .Field i _ := step | none
        some (0,i)
      return (register m p.localId,trail)

open Miri.MIR in
/-- Propose bounds from comparisons in the initial straight-line
    prefix. Stop at the first possible mutation or effect. Assume is
    not a proof of the comparison. The *caller* must supply the bound
    on the exact field at entry, and the guard is checked again. -/
def inputLimits (m : Rust.MIR.Function) : List (Local × Storage.Linear.Trail × Nat) := Id.run do
  let some entry := m.body.basicBlocks[0]? | return []
  unless entry.statements.any (·.kind matches .Intrinsic (.Assume ..)) do return []
  let mut limits := []
  for st in entry.statements do
    match st.kind with
    | .StorageLive _ | .StorageDead _ | .Nop => continue
    | .Assign ⟨i,#[]⟩ (.Use ..) | .Assign ⟨i,#[]⟩ (.BinaryOp ..) =>
      if i ≤ m.body.argumentCount then break
    | .Intrinsic (.Assume op) =>
      let some candidate := (do
        let test ← match op with
          | .Copy ⟨x,#[]⟩ | .Move ⟨x,#[]⟩ => some x
          | _ => none
        let .BinaryOp cmp lhs rhs ← localValue m test | none
        let (val,lit,strict) ← match cmp with
          | .Le => some (lhs,rhs,false)
          | .Lt => some (lhs,rhs,true)
          | .Ge => some (rhs,lhs,false)
          | .Gt => some (rhs,lhs,true)
          | _ => none
        let (i,p) ← wordParameter m (m.body.locals.size + 1) val
        let .Constant ⟨_,_,.Val (.Scalar (.Int n 8)) ty⟩ := lit | none
        guard (m.types[ty]? == some (.int .usize) && n < 2 ^ 64 && (!strict || n > 0))
        some (i,p,if strict then n - 1 else n)) | continue
      limits := candidate :: limits
    | _ => break
  return limits.reverse.eraseDups

/-- Recover the field required by a conversion through a unique
    chain of copies. This is a request for an entry condition. Only the
    checked load and intervening register transfers can establish it. -/
def observedPointers {D : Declarations} (F : Frame D) (f : Function)
    (defs : List (Local × Statement)) (uses : List Local) (a : ParameterFields.Layout) :
    Option ParameterFields.Layout := do
  let links := Control.linksFor F (a.inputs f.parameters.length .empty) f (ParameterFields.seed a.bindings)
  let cells ← uses.mapM fun x => do
    let i ← ParameterFields.producer defs (defs.length + 1) x
    let [(_, .assign _ (.load p))] := defs.filter (·.1 == i) | none
    let part ← Products.select F p
    guard (part.child = .scalar .raw_pointer)
    let .captured _ h ← links.lookup (part.root,[]) | none
    guard (h ∈ a.roots ∧ a.whole h = some part.parent)
    return (h,part.offset)
  ParameterFields.observeFields F f links a (cells.map fun key => (key,.scalar .raw_pointer,.nonzero))

def nonzeroCells (a : ParameterFields.Layout) : List (Borrow.Flow.Slot × Nat) :=
  a.domains.flatMap fun (r,cells) => cells.filterMap fun cell =>
    if cell.fact matches some .nonzero then some (a.slot r,cell.offset) else none

/-- Propose exact observations on values and cells separately. The
    replay reports both sets and checks the same component layout. -/
def argumentPlan (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source) :
    Option ParameterFields.Layout := do
  let f := c.target
  let words := inputWords m
  let limits := inputLimits m
  let defs := Footprints.gather Control.definitions f.body
  let uses := defs.filterMap fun (_,st) => match st with
    | .assign _ (.intrinsic (.transmute .raw_pointer .non_null) [.copy x]) => some x
    | _ => none
  guard (!words.isEmpty || !limits.isEmpty || !uses.isEmpty)
  let D := Linked.declarations c.image
  let env ← instantiate D f.generics []
  let result ← concrete_type D.target env f.result
  let F := Linked.frame c.image f env result
  let a := (ParameterFields.infer F s f).getD (ParameterFields.named F s f)
  let layout ← if uses.isEmpty then some a else observedPointers F f defs uses a
  let observed : Storage.Linear.Observations := words.map fun (i,path,n) =>
    ((i,path),.exactValue (.int (unsigned_word D.target) (.pos n)))
  let bounded : Storage.Linear.Observations := limits.map fun (i,path,n) =>
    ((i,path),.atMost (unsigned_word D.target) n)
  let observed := observed ++ bounded
  guard (observed.map Prod.fst).Nodup
  return {layout with observed}

def argumentCheck (c : Caller) (m : Rust.MIR.Function) (s : Borrow.Flow.Source)
    (hints : Control.Hints := {}) : Bool :=
  (argumentPlan c m s).any fun a =>
    Linked.checkFrame c.image c.target fun F =>
      (ParameterFields.certifyLayout F s c.target (declaredFootprints F m c)
        (importedSignature c F) m.body.basicBlocks.size {hints with trackBounds := true} a).isSome

theorem argumentCheck_sound {c m s hints} (ok : argumentCheck c m s hints) :
    Linked.Typed c.image c.target s := by
  simp only [argumentCheck,Option.any_eq_true] at ok
  obtain ⟨_,_,proof⟩ := ok
  apply Linked.checkFrame_sound proof
  intro F checked
  obtain ⟨⟨_,proof⟩,_⟩ := Option.isSome_iff_exists.mp checked
  exact ⟨_,proof.down⟩

end Scan
