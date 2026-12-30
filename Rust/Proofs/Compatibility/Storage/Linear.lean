-- Local: Execute mixed register and stack programs with an explicit storage invariant.
module

public import Rust.Proofs.Compatibility.Storage.Allocations
public import Rust.Proofs.Compatibility.Storage.Addresses
public import Rust.Proofs.Compatibility.Storage.Variants
public import Rust.Proofs.Compatibility.Storage.Updates
public import Rust.Proofs.Compatibility.Storage.Aliases
public import Rust.Proofs.Compatibility.Transfers.Safety
public import Rust.Proofs.Compatibility.Storage.Tags
public import Rust.Proofs.Compatibility.Control.Scopes
public import Rust.Proofs.Compatibility.Control.Loops
public import Rust.Logic.Typing.Instructions.Entry
public import Rust.Proofs.Compatibility.Storage.References
public import Rust.Proofs.Compatibility.Instructions.Ownership
public import Rust.Proofs.Compatibility.References.Operations
public import Rust.Proofs.Compatibility.References.Bounds
public import Rust.Proofs.Compatibility.References.Scalars
public import Rust.Proofs.Typing.References.Contracts

@[expose] public section
namespace Rust.Storage.Linear
open Rattle Rattle.Language Rattle.Assertions Rattle.Sep.Statements Rattle.Denotation
open Rattle.Triples Rattle.Triples.State Rust.References Rust.Transfers Rust.Proofs

variable {D : Declarations} {F : Frame D} {C : Type} {L : Logic (space C)}
  {claim : Claim} {m : RunClaims} {l : Locals} {slots : Slots C} {homes : Homes}
  {q : Linear.State} {post : Flow → Pred C} {code : Body}

theorem Operands.evaluate {pending live hidden cs ops xs}
    (args : Operands F live hidden pending cs ops xs) (ready : Ready F live l) :
    ∃ vs, Language.traverse (Denotation.read (context_for F) l) ops = some vs ∧
      ArgumentTypes D cs vs := by
  induction args with
  | nil => exact ⟨[],rfl,.nil⟩
  | constant h ty _ ih =>
    obtain ⟨vs,more,types⟩ := ih
    exact ⟨_,by simp [Language.traverse,Denotation.read,h,more,Language.bind],.cons ty types⟩
  | read ty ok _ _ ih | temporary ty ok _ _ ih =>
    obtain ⟨_,h,typed⟩ := ready _ _ ty ok
    obtain ⟨vs,more,types⟩ := ih
    exact ⟨_,by simp [Language.traverse,Denotation.read,h,more,Language.bind],.cons typed types⟩

/-- The layout transports the chosen origin through a whole-cell store.
    Ownership of any external referent remains a separate resource. -/
theorem write_home {a : Local} {o : Origin} {base : Local → Pointer} {p : Pointer}
    {place : Place} {src : Operand} {c : Concrete} {v : Value} {init : Local → Bool} {sources : Sources}
    (machine : L.machine_state = machine_state C m)
    (home : Home D base slots a c p) (loc : Located F l place p c)
    (layout : HasLayout D c) (can : Stores D c o)
    (read : Denotation.read (context_for F) l src = some v) (typed : HasType D c v)
    (holds : o.Holds base v)
    (next : Triple L claim (slots (replace sources a o) (enable init a))
      (run_body (context_for F) F.locals code l) post) :
    Triple L claim (slots sources init)
      (run_body (context_for F) F.locals (.store place src ⨾ code) l) post := by
  obtain ⟨rest,before,after⟩ := home sources init
  specialize after o
  rw [run_body]
  apply bind_when (valid := (· = .normally l)) (Q := fun _ => slots (replace sources a o) (enable init a))
  · change Triple _ _ _ _ (fun flow => given _ (slots (replace sources a o) (Transfers.set init a)))
    rw [before,after]
    exact (writeStack machine loc layout
      (encode_home (o := o) can typed holds) read release_contents).sound
  · rintro _ rfl
    exact next

/-- Reset an owned slot through a different byte representation of
    identical size and alignment. Only the storage assertion survives. -/
private theorem reset_slot {base a c p t v x ty sources} {init : Local → Bool}
    (machine : L.machine_state = machine_state C m)
    (home : Home D base slots a c p) (vacant : init a = false)
    (address : l x = some (.ptr p)) (resolve : concrete (context_for F) ty = some t)
    (layout : HasLayout D t) (size : (layout_for D t).size = (layout_for D c).size)
    (align : (layout_for D t).align = (layout_for D c).align)
    (roundTrip : Write.RoundTrip (layout_for D t))
    (read : scalar_value (context_for F) ty 0 = some v) (typed : HasType D t v)
    (next : Triple L claim (slots sources init) (run_body (context_for F) F.locals code l) post) :
    Triple L claim (slots sources init)
      (run_body (context_for F) F.locals
        (.store (.deref (.copy x) ty) (.constant ty 0) ⨾ code) l) post := by
  obtain ⟨rest,before,_⟩ := home sources init
  have loc : Located F l (.deref (.copy x) ty) p t := by
    simpa [offset_by] using (Projection.base (i := x) resolve).locate address
  rw [run_body]
  apply bind_when (valid := (· = .normally l)) (Q := fun _ => slots sources init)
  · change Triple _ _ _ _ (fun flow => given _ (slots sources init))
    apply Instructions.Effects.sound
    apply Write.store_into (src := .constant ty 0) (x := v) (accept := fun _ => True) machine loc layout _ read
    · rw [before]
      simp only [contents,vacant,Bool.false_eq_true,ite_false]
      rintro view r ⟨left,right,together,⟨aligned,bytes,owns⟩,carried⟩
      rw [size,align]
      refine ⟨bytes,rest,aligned,⟨left,right,together,owns,carried⟩,?_⟩
      rintro ys _ _ _ _ ⟨a,b,j,stored,carry⟩
      exact ⟨a,b,j,⟨aligned,ys,stored⟩,carry⟩
    · intro nans
      obtain ⟨xs,enc⟩ := typed.2
      obtain ⟨ys,encoded,decode⟩ := roundTrip v xs enc nans
      exact ⟨ys,encoded,v,decode _ (fun _ => Write.overwritten),trivial⟩
  · rintro _ rfl
    exact next

private theorem write_slot {a i : Local} {o : Origin} {q : State} {base : Local → Pointer} {p : Pointer}
    {ty : Ty} {c : Concrete} {v : Value} {init : Local → Bool} {sources : Sources}
    (machine : L.machine_state = machine_state C m)
    (home : Home D base slots a c p) (address : l a = some (.ptr p))
    (resolve : concrete (context_for F) ty = some c) (layout : HasLayout D c)
    (can : SpillOrigin D q i c o) (facts : q.Facts l) (read : l i = some v) (typed : HasType D c v)
    (next : Triple L claim (slots (replace sources a o) (enable init a))
      (run_body (context_for F) F.locals code l) post) :
    Triple L claim (slots sources init)
      (run_body (context_for F) F.locals
        (.store (.deref (.copy a) ty) (.copy i) ⨾ code) l) post :=
  write_home (src := .copy i) machine home ((Projection.base resolve).locate address)
    layout can.1 read typed (can.2 facts read typed base) next

/-- The holder pool is fixed across all states of the stack. A nested
    access selects a reference slot and its referent from this pool. -/
structure Resources (D : Declarations) (args : RegisterTypes) (base : Local → Pointer)
    (slots : Slots C) (carry pool : Pred C) : Prop where
  cells : Cells D args base slots carry
  nested : NestedCells D args base pool
  frame : ∀ s u, ∃ rest, slots s u = pool ∗ rest
  guards : Guarded D args.variants base slots
  carried : ∃ rest, pool = carry ∗ rest

theorem Resources.stack {args base carry pool}
    (h : Resources D args base slots carry pool) (a : Local) (c : Concrete) (p : Pointer)
    (fresh : ∀ i ∈ args.variants.flatMap VariantCell.keys, a ≠ i) :
    Resources D args base (extend D base slots a c p) carry pool := by
  refine ⟨?_,h.nested,?_,?_,h.carried⟩
  · intro s u
    obtain ⟨P,rest,own,split⟩ := h.cells s u
    refine ⟨P,contents C D base (s a) c p (u a) ∗ allocation C .stack p
      (layout_for D c).size ∗ rest,own,?_⟩
    rw [extend,split]
    ac_rfl
  · intro s u
    obtain ⟨rest,split⟩ := h.frame s u
    refine ⟨contents C D base (s a) c p (u a) ∗ allocation C .stack p
      (layout_for D c).size ∗ rest,?_⟩
    rw [extend,split]
    ac_rfl
  · exact h.guards.extend fresh

/-- An invocation can supply additional storage. Keep this separate
    from the fixed inputs and the stack slots that change on writes. -/
def packed (bank : Pred C) (slots : Slots C) : Slots C :=
  fun sources init => bank ∗ slots sources init

theorem Resources.pack {args base carry pool}
    (h : Resources D args base slots carry pool) (bank : Pred C) :
    Resources D args base (packed bank slots) carry pool := by
  refine ⟨?_,h.nested,?_,?_,h.carried⟩
  · intro s u
    obtain ⟨P,rest,own,split⟩ := h.cells s u
    refine ⟨P,bank ∗ rest,own,?_⟩
    rw [packed,split]
    ac_rfl
  · intro s u
    obtain ⟨rest,split⟩ := h.frame s u
    refine ⟨bank ∗ rest,?_⟩
    rw [packed,split]
    ac_rfl
  · exact h.guards.frame bank

theorem installed_pack {base} (inv : Installed D base homes slots l) (bank : Pred C) :
    Installed D base homes (packed bank slots) l := by
  intro i a c mem
  obtain ⟨p,read,ok,home⟩ := inv i a c mem
  refine ⟨p,read,ok,?_⟩
  intro s u
  obtain ⟨rest,before,after⟩ := home s u
  refine ⟨bank ∗ rest,?_,?_⟩
  · rw [packed,before]
    ac_rfl
  · intro o
    rw [packed,after]
    ac_rfl

/-- Returned references use the callee's protected resources. Captured
    references are backed by the original input holders. A result can
    also carry a storage token. A region can identify the actual input
    value as well as supplying its access contract. -/
abbrev Publications := (Nat × Bool) ⊕ ((Local × Nat) ⊕ ((Local × Bool) ⊕ ((CellView × Bool) ⊕ (Nat × Option ReadCell)))) →
  Option Value → Prop

variable {entryRegs : Locals}

/-- An exact publication denotes one value for this opening of the
    pool. Sharing the chosen witness across proofs is sound because
    each protected read must decode to that very witness. -/
noncomputable def entryValue (D : Declarations) (args : RegisterTypes) (base : Local → Pointer)
    (pool : Pred C) (initial : Locals) (i : Local) : Option Value := by
  classical
  exact match args.fixedCells.lookup i with
    | none => initial i
    | some cell =>
      if h : ∃ v, cell.protects D args base pool i v then some h.choose else none

/-- Keep the original arguments separate from the local state used to
    install stack homes. A derived header may share the same publication
    key as an input without being equal to that argument. -/
def published (D : Declarations) (imports : RegisterTypes) (base : Local → Pointer) (entryRegs : Locals)
    (reserve pool : Pred C) (bank : Supply C) : Publications
  | .inl (id,owned),value =>
    (∀ c cap, (imports.returns ⟨id,[]⟩).readableCell = some (c,cap) →
      ∃ v, value = some v ∧ Published D reserve c v cap) ∧
    (∀ fact trail, imports.returns ⟨id,[]⟩ = .observed fact trail →
      ∀ v, follow value trail = some v → fact.accept v) ∧
    (∀ c path trail nz bounded, imports.returns ⟨id,[]⟩ = .storage c path trail nz bounded →
      bank.issued id value ∧ (owned = true →
      ∀ v, follow value trail = some v → ∃ p rest, v = .ptr p ∧ StorageAddresses D c p nz bounded ∧
        bank.raw = StorageFor C D c p ∗ rest)) ∧
    (∀ fields, imports.returns ⟨id,[]⟩ = .views fields →
      ∀ path c cap, (path,c,cap) ∈ fields → ∀ v, follow value path = some v → Published D reserve c v cap) ∧
    (∀ r count, imports.returns ⟨id,[]⟩ = .indexed r count → PublishedIndex D reserve r value count) ∧
    (∀ cell, imports.returns ⟨id,[]⟩ = .indirect cell → ∀ v, follow value cell.path = some v →
      PublishedCell D reserve cell v) ∧
    (∀ choices cap trail extent, imports.returns ⟨id,[]⟩ = .alternatives choices cap trail extent →
      ∀ v, follow value trail = some v → ProtectedResult D reserve choices cap extent v) ∧
    (∀ t cap parent trail, imports.returns ⟨id,[]⟩ = .pointer t cap parent trail →
      ∀ v, follow value trail = some v → PublishedPointer D reserve t v cap) ∧
    (∀ key trail, imports.returns ⟨id,[]⟩ = .graph imports.readGraph key trail →
      ∀ v, follow value trail = some v → ReadGraph.Holds imports.readGraph D reserve key none v) ∧
    (∀ parent fields trail, imports.returns ⟨id,[]⟩ = .slots parent fields trail →
      ∀ v, follow value trail = some v → PublishedSlots D reserve parent fields v)
  | .inr (.inr (.inr (.inr (key,selected)))),value =>
    ∃ v, value = some v ∧ ReadGraph.Holds imports.readGraph D pool key selected v
  | .inr (.inr (.inr (.inl (cell,cap)))),value =>
    ∃ p rest, value = some (.ptr p) ∧ cell.extent D p ∧
      reserve = ReferentAs C D cell.ty (cell.accept D) cap (.ptr (offset_by p cell.offset)) ∗ rest
  | .inr (.inr (.inl (i,exact))),value =>
    (∀ r, (i,r) ∈ imports.regions → PublishedRegion D pool r value) ∧
    (exact = true → value = entryValue D imports base pool entryRegs i)
  | .inr (.inl (a,d)),value =>
    CapturedCell D imports base pool a d value

def Announces (pub : Publications) (x : Local) (stmt : Statement) (v : Value) :=
  (∀ id ops, stmt = .call x (.function id []) ops → ∀ owned, pub (.inl (id,owned)) (some v)) ∧
  (∀ id, stmt = .assign x (.function_pointer (.function id [])) → as_callee v = some ⟨id,[]⟩)

open Rattle.Trees Rust.Instructions in
theorem AllValues.run {action valid} {P : Pred C} (h : AllValues valid action) :
    Triple L claim P (run_action action) (fun v => given (valid v) P) := by
  apply Effects.sound
  cases h with
  | @single v ok => exact .returns (a := v) rfl (fun _ _ h => ⟨ok,h⟩)
  | @choice arity values all =>
    let next := fun i : Choice arity => Trees.pure (E := Op ⊕ₛ Call) (values i)
    refine .choice (k := next) ?_ ?_
    · simp only [run_action,map_children,Bind.root_node]; rfl
    exact fun i => .returns (a := values i) rfl (fun _ _ h => ⟨all i,h⟩)

theorem AllValues.assign {x rv ops c fact} {P : Pred C}
    (h : AllValues (ValuePost D c fact) (evaluate (context_for F) l rv))
    (shape : pureOperands rv = some ops) (dest : local_type F x = some c)
    (done : ∀ v, ValuePost D c fact v →
      Triple L claim P (run_body (context_for F) F.locals code (Denotation.update l x v)) post) :
    Triple L claim P (run_body (context_for F) F.locals (.assign x rv ⨾ code) l) post := by
  have early : late_method (.assign x rv) = none := by
    cases rv <;> first | rfl | contradiction
  have direct (a : Option Denotation.Action) :
      run_rvalue (context_for F).declarations.target rv a = run_action a := by
    cases rv <;> first | rfl | contradiction | skip
    case intrinsic name _ => cases name <;> first | rfl | contradiction
  rw [run_body]
  simp only [early,is_some,reserving,run_statement,direct]
  apply bind_when (Q := fun _ => P)
    (valid := fun result => ∃ v, ValuePost D c fact v ∧
      result = Flow.normally (Denotation.update l x v))
  · apply bind_when h.run
    intro v ok
    simp only [finish_with,write_ok dest ok.1,Language.bind,or_fault]
    exact Triple.ret (fun _ _ h => ⟨⟨v,ok,rfl⟩,h⟩)
  rintro _ ⟨v,ok,rfl⟩
  exact done _ ok

/-- Local slots and resources acquired since entry frame the same
    primitive-operation contract at each program point. -/
theorem Resources.preserves {args base carry pool} (h : Resources D args base slots carry pool)
    (rules : OperationContracts L claim args carry) (s u) : PreservesResources L claim args (slots s u) := by
  obtain ⟨rest,eq⟩ := h.cells.carried (sources := s) u
  rw [eq]
  exact rules.frame rest

private theorem readable_of_backed {reserve : Pred C} {rule : ResultRule} {c cap result vs w}
    (givenCell : rule.readableCell = some (c,cap))
    (contract : (rule.backed D reserve).Holds D result vs w) : Published D reserve c w cap := by
  cases rule <;> simp only [ResultRule.readableCell] at givenCell <;> try contradiction
  case readable =>
    cases givenCell
    exact contract
  case pointer parent trail =>
    cases parent <;> cases trail <;> cases givenCell
    exact (contract w rfl).2 _ rfl

theorem Computation.run {imports x stmt ops params c vs} {P reserve : Pred C} {base : Local → Pointer}
    (op : Computation F imports q x stmt ops params c) (bank : Supply C) (facts : q.Facts l)
    (read : Language.traverse (Denotation.read (context_for F) l) ops = some vs)
    (typed : ArgumentTypes D params vs) (dest : local_type F x = some c)
    (calls : CallContracts D L claim imports P reserve)
    (operations : PreservesResources L claim imports P)
    (done : ∀ (extra : Pred C) v, HasType D c v → Contributes D imports stmt extra v →
      (∀ rv, stmt = .assign x rv → pureOperands rv = some ops →
        evaluate (context_for F) l rv = gives v) →
      (∀ id, stmt = .call x (.function id []) ops → (imports.returns ⟨id,[]⟩).Holds D c vs v) →
      Announces (published D imports base entryRegs reserve reserve (bank.grow extra stmt v)) x stmt v →
      Triple L claim (extra ∗ P) (run_body (context_for F) F.locals code (Denotation.update l x v)) post) :
    Triple L claim P (run_body (context_for F) F.locals (stmt ⨾ code) l) post := by
  cases op with
  | @expression rv _ _ _ shape total =>
    obtain ⟨v,hv,value⟩ := total l vs facts read typed
    have early : late_method (.assign x rv) = none := by
      cases rv <;> first | rfl | contradiction
    have assign := assign_value dest hv value (run_pure shape v)
    rw [run_body]
    simp only [early,is_some,reserving,bind_return assign,and_then]
    simpa only [emp_sep] using done emp v hv (by intro _ _ _ h; cases h) (by rintro _ eq _; cases eq; exact value) (by intros; contradiction)
      ⟨by intro _ _ h; contradiction,by intro id h; cases h; contradiction⟩
  | @primitive name _ _ _ impure _ spec =>
    obtain ⟨o,permitted,reply,eq,each⟩ := spec l vs read typed
    have executes : Triple L claim P (run_action (performs o fun a => some (reply a)))
        (fun v => given (HasType D c v) P) := by
      apply Rust.Instructions.Effects.sound
      refine .operation (o := .inl o) (k := fun a => Trees.pure (reply a))
        (fun _ => P) ?_ (operations o permitted) ?_
      · simp only [run_action,Denotation.performs,Trees.map_children,Bind.root_node]; rfl
      intro a
      exact .returns (a := reply a) rfl fun _ _ h => ⟨each a,h⟩
    rw [run_body]
    simp only [late_method,is_some,reserving,run_statement,show (context_for F).declarations = D from rfl,eq]
    apply bind_when (Q := fun _ => P)
      (valid := fun result => ∃ v, HasType D c v ∧ result = Flow.normally (Denotation.update l x v))
    · apply bind_when executes
      intro v hv
      simp only [finish_with,write_ok dest hv,Language.bind,or_fault]
      exact Triple.ret fun _ _ h => ⟨⟨v,hv,rfl⟩,h⟩
    rintro _ ⟨v,hv,rfl⟩
    rw [← emp_sep P]
    refine done emp v hv (by intro _ _ _ h; cases h) ?_ (by intros; contradiction) ⟨by intro _ _ h; contradiction,by intro id h; cases h⟩
    intro rv assigned pure
    cases assigned
    rw [impure] at pure
    contradiction
  | symbol addr =>
    apply addr.run dest
    rintro v hv resolve
    rw [← emp_sep P]
    refine done emp v hv (by intro _ _ _ h; cases h) ?_ (by intros; contradiction) ⟨by intro _ _ h; contradiction,?_⟩
    · rintro rv eq pure
      cases eq
      cases addr <;> contradiction
    intro id h
    cases h
    exact resolve id rfl
  | @indirect i ids ops params c link declared =>
    obtain ⟨id,mem,hit⟩ := facts.function i ids link
    have target : read_callee (context_for F) l (.indirect (.copy i)) = some ⟨id,[]⟩ := by
      cases h : l i <;> simp [h,read_callee,Denotation.read,Language.bind] at hit ⊢
      exact hit
    cases typed with
    | cons fn args =>
      cases head : l i <;>
        cases tail : Language.traverse (Denotation.read (context_for F) l) ops <;>
        simp [Language.traverse,Denotation.read,Language.bind,head,tail] at read
      obtain ⟨rfl,rfl⟩ := read
      exact invoke_declared calls rfl rfl target (declared id mem) tail args dest
        (fun v ty _ => by
          simpa only [emp_sep] using done emp v ty (by intro _ _ _ h; cases h) (by intros; contradiction) (by intro _ h; cases h)
            ⟨(by intro _ _ h; cases h),by intros; contradiction⟩)
  | invoke link declared =>
    cases link with
    | direct =>
      apply invoke_transfer (args := {imports with returns :=
        fun callee => (imports.returns callee).backed D reserve})
        (calls _ _ _ declared _ typed) rfl rfl rfl read dest
      intro v ty result
      refine done _ v ty ?_ (by intros; contradiction) ?_ ⟨?_,by intros; contradiction⟩
      · rintro id cell trail call ⟨path,nz,bounded,rule⟩
        cases call
        simp only [rule,ResultRule.backed,ResultRule.Holds] at result
        cases hit : follow (some v) trail with
        | none => exact ⟨none,rfl,by simp [rule,ResultRule.resources,hit,reserved]⟩
        | some u =>
          obtain ⟨p,rfl,_⟩ := result u hit
          exact ⟨some p,rfl,by simp [rule,ResultRule.resources,hit,reserved]⟩
      · rintro _ eq
        cases eq
        exact ResultRule.of_backed result
      rintro id _ eq owned
      cases eq
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · intro cell cap rule
        exact ⟨v,rfl,readable_of_backed rule result⟩
      · intro fact trail rule
        simp only [rule,ResultRule.backed,ResultRule.Holds] at result
        exact result
      · intro cell path trail nz bounded rule
        refine ⟨.inr ⟨rfl,rfl⟩,?_⟩
        intro _ w present
        simp only [rule,ResultRule.backed,ResultRule.Holds] at result
        obtain ⟨p,rfl,valid⟩ := result w present
        exact ⟨p,bank.raw,rfl,valid,by simp [Supply.grow,rule,ResultRule.resources,present]⟩
      · intro fields rule
        simp only [rule,ResultRule.backed,ResultRule.Holds] at result
        exact result
      · intro r count rule
        simp only [rule,ResultRule.backed,ResultRule.Holds] at result
        exact result
      · intro cell rule
        simp only [rule,ResultRule.backed,ResultRule.Holds] at result
        exact result
      · intro choices cap trail extent rule
        simp only [rule,ResultRule.backed,ResultRule.Holds] at result
        exact result
      · rintro t cap parent trail rule w eq
        simp only [rule,ResultRule.backed,ResultRule.Holds] at result
        exact (result w eq).1
      · intro key trail rule
        simp only [rule,ResultRule.backed,ResultRule.Holds] at result
        exact result
      · intro parent fields trail rule
        simp only [rule,ResultRule.backed,ResultRule.Holds] at result
        exact result
    | @method m _ hit =>
      rename_i callee
      have depth : callee_too_deep (context_for F) l m.ref = false := by
        cases h : lookup F.environment m.witness <;>
          simp [Method.resolve,h,Language.bind] at hit
        simp [callee_too_deep,part_too_deep,Method.ref,read_generic,context_for,h,holds_of,hit,is_some]
      have target : read_callee (context_for F) l m.ref = some callee := by
        cases h : lookup F.environment m.witness <;>
          simp [Method.resolve,h,Language.bind] at hit
        simp [read_callee,Method.ref,read_generic,context_for,h,hit,Language.traverse]
      exact invoke_declared calls rfl depth target declared read typed dest
        (fun v ty _ => by
          simpa only [emp_sep] using done emp v ty (by intro _ _ _ h; cases h) (by intros; contradiction) (by intro _ h; cases h)
            ⟨(by intro _ _ h; cases h),by intros; contradiction⟩)

theorem Operands.single {pending live hidden op c xs}
    (args : Operands F live hidden pending [c] [op] xs) (ready : Ready F live l) :
    ∃ v, Denotation.read (context_for F) l op = some v ∧ HasType D c v := by
  obtain ⟨vs,reads,typed⟩ := args.evaluate ready
  cases typed with
  | cons hv tail =>
    cases tail
    refine ⟨_,?_,hv⟩
    cases h : Denotation.read (context_for F) l op <;>
      simp [Language.traverse,h,Language.bind] at reads
    exact congrArg some reads

theorem Operands.one {pending live hidden x c xs}
    (args : Operands F live hidden pending [c] [.copy x] xs) (ready : Ready F live l) :
    ∃ v, l x = some v ∧ HasType D c v := by
  cases args with
  | temporary ty alive _ _ | read ty alive _ _ => exact ready _ _ ty alive

/-- An address equality relates two live registers, or a live register and
    a protected stack address. It includes the pointer's provenance. -/
def AddressOf (hs : Homes) (live : Local → Bool) (l : Locals) (ref : Alias) (p : Pointer) :=
  (live ref.root = true ∨ ∃ c, (ref.root,ref.root,c) ∈ hs) ∧
  ∀ r, l ref.root = some (.ptr r) → p = offset_by r ref.offset

/-- A captured pointer below a variant is available when that
    projection exists. A root link must always supply its pointer,
    including when a field is copied or reloaded as a whole value. -/
def Capture (nested : Bool) (value : Option Value) (fact : Prop) : Prop :=
  if nested then value ≠ none → fact else fact

def Means (pub : Publications) (hs : Homes) (live : Local → Bool) (l : Locals)
    (value : Option Value) (link : Link) (nested : Bool := false) : Prop :=
  match link with
  | .address ref => ∃ p, value = some (.ptr p) ∧ AddressOf hs live l ref p
  | .returned id owner trail =>
    (∃ w, (∀ owned, pub (.inl (id,owned)) (some w)) ∧ follow (some w) trail = value) ∧ (live owner → value = l owner)
  | .interior id start nz =>
    ∃ w, pub (.inl (id,false)) (some w) ∧ ∃ p, value = some (.ptr p) ∧
      (nz → p.address ≠ 0) ∧ ∀ r, w = .ptr r → p = offset_by r start
  | .projected id path | .stored id path .. => ∃ w, (∀ own, pub (.inl (id,own)) (some w)) ∧ follow (some w) path = value
  | .literal v => value = some v
  | .lower k m => ∃ n, m ≤ n ∧ value = some (.int k (.pos n))
  | .upper k m => ∃ n, n ≤ m ∧ value = some (.int k (.pos n))
  | .excludes vs => ∀ v ∈ vs, value ≠ some v
  | .same i path => live i → value = follow (l i) path
  | .advanced i path off =>
    (∃ p, value = some (.ptr p) ∧ p.address ≠ 0) ∧
    (live i → ∃ p, follow (l i) path = some (.ptr p) ∧ value = some (.ptr (offset_by p off)))
  | .element i r kind stride pos => live i → ∃ p k n,
      follow (l i) r.data = some (.ptr p) ∧
      follow (l i) r.length = some (.int kind (.pos n)) ∧ k < n ∧
      value = some (.ptr (offset_by p (k * stride))) ∧
      ∀ t, pos = some t → t.matchesIndex n k = true
  | .distance i path k d => live i → AtDistance k d value (follow (l i) path)
  | .nonzero | .inspected .. => ∃ p, value = some (.ptr p) ∧ p.address ≠ 0
  | .functions ids => ∃ id ∈ ids, value.bind as_callee = some ⟨id,[]⟩
  | .parameter i exact => pub (.inr (.inr (.inl (i,exact)))) value
  | .protectedResult cell cap _ => pub (.inr (.inr (.inr (.inl (cell,cap))))) value
  | .graph key cell _ => pub (.inr (.inr (.inr (.inr (key,cell))))) value
  | .captured a d _ => Capture nested value (pub (.inr (.inl (a,d))) value)
  | .inputAddress i r ref =>
    ∃ w, pub (.inr (.inl (i,r))) w ∧ ∃ p, value = some (.ptr p) ∧
      ∀ b, w = some (.ptr b) → p = offset_by b ref.offset
  | .discriminant i => live i → Tagged l i value
  | .variant bits => ∃ c k fs, value = some (.aggregate c k fs) ∧ to_bits .u32 (.pos k) = bits

/-- Slot registers are fixed for the lifetime of their allocation.
    The same map of initial addresses is used on every loop edge. -/
structure Fixed (D : Declarations) (base : Local → Pointer) (hs : Homes) (slots : Slots C)
    (initial l : Locals) : Prop where
  installed : Installed D base hs slots l
  same : ∀ i a c, (i,a,c) ∈ hs → l a = initial a

variable {initial : Locals}

theorem Fixed.preserve {x : Local} {v : Value} {base : Local → Pointer}
    (h : Fixed D base homes slots initial l) (keep : Preserves homes x) :
    Fixed D base homes slots initial (Denotation.update l x v) := by
  refine ⟨h.installed.preserve keep,?_⟩
  intro i a c mem
  simpa [Denotation.update,eqb,keep _ _ _ mem] using h.same i a c mem

theorem Fixed.stack {a c p} {extra : Homes} {base : Local → Pointer}
    (h : Fixed D base homes slots initial l)
    (constant : LocalTo (homes ++ extra) slots) (fresh : ∀ i r d, (i,r,d) ∈ homes ++ extra → a ≠ i)
    (keep : Preserves homes a)
    (bounds : 0 < p.address ∧ p.address + (layout_for D c).size < address_space D.target) :
    Fixed D base ((a,a,c) :: homes) (extend D base slots a c p)
      (Denotation.update initial a (.ptr p)) (Denotation.update l a (.ptr p)) := by
  refine ⟨h.installed.stack (fun _ m => List.mem_append_left _ m) constant fresh keep bounds,?_⟩
  intro j b d mem
  rcases List.mem_cons.mp mem with eq | old
  · simp at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    simp [Denotation.update,eqb]
  · simp [Denotation.update,eqb,keep _ _ _ old,h.same _ _ _ old]

section
variable {base : Local → Pointer}

/-- The snapshot records the initial address of each installed home.
    A private read can also reserve a free index for a decoded value.
    Only registers still carrying their recorded value can use it. -/
structure Tracked (D : Declarations) (base : Local → Pointer) (hs : Homes) (slots : Slots C)
    (initial l : Locals) (live remembered : Local → Bool) : Prop extends
    Fixed D base hs slots initial l where
  agrees : ∀ i, live i → remembered i → l i = initial i

def AgreesOn (hs : Homes) (first second : Locals) :=
  ∀ i a c, (i,a,c) ∈ hs → first a = second a

theorem AgreesOn.refl (hs : Homes) (l : Locals) : AgreesOn hs l l :=
  fun _ _ _ _ => rfl

theorem AgreesOn.trans {a b c} (ab : AgreesOn homes a b) (bc : AgreesOn homes b c) :
    AgreesOn homes a c :=
  fun i x t mem => (ab i x t mem).trans (bc i x t mem)

theorem AgreesOn.update {x : Local} (keep : Preserves homes x) (v : Value) :
    AgreesOn homes initial (Denotation.update initial x v) := by
  intro i a c mem
  simp [Denotation.update,eqb,keep _ _ _ mem]

variable {live remembered : Local → Bool}

theorem Tracked.preserve {x : Local} {v : Value}
    (inv : Tracked D base homes slots initial l live remembered) (keep : Preserves homes x) :
    Tracked D base homes slots initial (Denotation.update l x v) (enable live x)
      (fun i => decide (i ≠ x) && remembered i) := by
  refine ⟨inv.toFixed.preserve keep,?_⟩
  intro i alive ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨ne,was⟩ := ok
  simpa [Denotation.update,eqb,ne] using inv.agrees i (by simpa [enable,ne] using alive) was

theorem Tracked.dead {x : Local} {v : Value}
    (inv : Tracked D base homes slots initial l live remembered) (keep : Preserves homes x)
    (free : live x = false) :
    Tracked D base homes slots initial (Denotation.update l x v) live remembered := by
  refine ⟨inv.toFixed.preserve keep,?_⟩
  intro i alive ok
  have ne : i ≠ x := by rintro rfl; simp [free] at alive
  simpa [Denotation.update,eqb,ne] using inv.agrees i alive ok

theorem Tracked.stack {a c p} {extra : Homes}
    (inv : Tracked D base homes slots initial l live remembered)
    (constant : LocalTo (homes ++ extra) slots) (fresh : ∀ i r d, (i,r,d) ∈ homes ++ extra → a ≠ i)
    (keep : Preserves homes a)
    (bounds : 0 < p.address ∧ p.address + (layout_for D c).size < address_space D.target) :
    Tracked D base ((a,a,c) :: homes) (extend D base slots a c p)
      (Denotation.update initial a (.ptr p)) (Denotation.update l a (.ptr p)) live remembered := by
  refine ⟨inv.toFixed.stack constant fresh keep bounds,?_⟩
  intro i alive ok
  simp [Denotation.update,inv.agrees i alive ok]

theorem Tracked.read {x : Local} {v : Value}
    (inv : Tracked D base homes slots initial l live remembered) (keep : Preserves homes x) :
    Tracked D base homes slots (Denotation.update initial x v) (Denotation.update l x v)
      (enable live x) (enable remembered x) := by
  refine ⟨⟨inv.installed.preserve keep,?_⟩,?_⟩
  · intro i a c mem
    simp [Denotation.update,inv.same i a c mem]
  · intro i alive ok
    by_cases e : i = x
    · simp [Denotation.update,eqb,e]
    simpa [Denotation.update,eqb,e] using
      inv.agrees i (by simpa [enable,e] using alive) (by simpa [enable,e] using ok)

end

/-- An address is relative to a fixed slot. Saved publications refer to
    the resources already acquired from calls and are independent of the
    current registers. Later calls extend this pool via `Forgetful.grow`. -/
def stableFact (pub : Publications) (initial : Locals) : LinkMeaning
  | .address ref,v => ∃ p, v = some (.ptr p) ∧
      ∀ r, initial ref.root = some (.ptr r) → p = offset_by r ref.offset
  | .same i path,v => v = follow (initial i) path
  | link,v => ∀ hs live l, Means pub hs live l v link true

theorem SlotOrigin.avoids_update {pub : Publications} {a : Local} {v : Value}
    {o : SlotOrigin} (clear : o.avoids a) :
    o.render (stableFact pub (Denotation.update initial a v)) = o.render (stableFact pub initial) := by
  cases o with
  | plain => rfl
  | saved fields marks =>
    apply congrArg Origin.refined
    funext base w
    apply propext
    refine and_congr ?_ Iff.rfl
    apply forall_congr'
    rintro ⟨path,ref⟩
    apply forall_congr'
    intro mem
    have clean := List.all_eq_true.mp (show fields.all _ = true from clear) (path,ref) mem
    cases ref <;> try rfl
    case address alias =>
      have ne : alias.root ≠ a := by simpa using clean
      simp [stableFact,Denotation.update,eqb,ne]
    case same i path =>
      have ne : i ≠ a := by simpa using clean
      simp [stableFact,Denotation.update,eqb,ne]

abbrev State.backing (q : Linear.State) (D : Declarations) (args : RegisterTypes) (base : Local → Pointer)
    (entryRegs : Locals) (carry pool : Pred C) (bank : Supply C) (initial : Locals) : Sources :=
  q.memory.realize (stableFact (published D args base entryRegs carry pool bank) initial)

theorem State.fresh_backing {args base a v} {carry pool : Pred C} {bank : Supply C} {q : Linear.State}
    (constant : LocalTo homes slots) (clear : q.clearFor a homes) :
    slots (q.backing D args base entryRegs carry pool bank (Denotation.update initial a v)) q.filled =
      slots (q.backing D args base entryRegs carry pool bank initial) q.filled := by
  apply constant
  intro j b t mem
  refine ⟨?_,rfl⟩
  unfold State.backing
  rw [q.memory.valid,q.memory.valid]
  exact SlotOrigin.avoids_update (List.all_eq_true.mp clear (j,b,t) mem)


/-- Registers naming outer homes remain installed when a nested
    allocation is released. The stack register itself is private. -/
theorem Tracked.outer {live remembered : Local → Bool} {a c p} {base : Local → Pointer} {regs snap : Locals}
    (before : Fixed D base homes slots initial l) (same : AgreesOn homes initial snap)
    (inside : Tracked D base ((a,a,c) :: homes) (extend D base slots a c p)
      snap regs live remembered) :
    Tracked D base homes slots snap regs live remembered := by
  refine ⟨⟨?_,fun i b t h => inside.same i b t (.tail _ h)⟩,inside.agrees⟩
  intro i b t h
  obtain ⟨v,get,bounds,cell⟩ := before.installed _ _ _ h
  have eq := (before.same i b t h).trans (same i b t h)
  exact ⟨v,(inside.same i b t (.tail _ h)).trans (eq.symm.trans get),bounds,cell⟩

/-- Forgetting the contents of a home retains its storage and allocation. -/
def Forgetful (homes : Homes) (slots : Slots C) :=
  ∀ (s t : Sources) u v, (∀ h ∈ homes,
    (v h.1 = true → u h.1 = true) ∧ (s h.1).Implies (t h.1)) →
    Entails (slots s u) (slots t v)

theorem Forgetful.stack {base : Local → Pointer} {a : Local} {c : Concrete} {p : Pointer}
    (forget : Forgetful homes slots) :
    Forgetful ((a,a,c) :: homes) (extend D base slots a c p) := by
  intro s t u v each
  apply Assertions.frame _ (Assertions.frame (entails_refl _) (forget s t u v
    (fun h mem => each h (.tail _ mem))))
  obtain ⟨ready,source⟩ := each (a,a,c) (.head _)
  cases h : v a
  · exact release_contents
  · rw [show u a = true from ready h]
    rintro _ _ ⟨xs,⟨aligned,wf,w,dec,ty,fact⟩,heap⟩
    exact ⟨xs,⟨aligned,wf,w,dec,ty,source _ _ fact⟩,heap⟩

theorem SlotOrigin.release_avoids (o : SlotOrigin) (a : Local) : (o.release a).avoids a := by
  cases o with
  | plain => rfl
  | saved fields marks =>
    apply List.all_eq_true.mpr
    rintro ⟨trail,link⟩ h
    have ok := (List.mem_filter.mp h).2
    cases link <;> first | rfl | exact ok

theorem SlotOrigin.release_valid {o : SlotOrigin} {ctx : LinkMeaning} {a : Local} :
    (o.render ctx).Implies ((o.release a).render ctx) := by
  intro base v h
  cases o with
  | plain => exact h
  | saved fields marks => exact ⟨fun item mem => h.1 item (List.mem_filter.mp mem).1,h.2⟩

/-- Retain the enclosing storage, weakening saved facts exactly where
    the old address interpretation depends on the released slot. -/
theorem State.released_backing {a} {pub : Publications} {s : Linear.State}
    (forget : Forgetful homes slots) (fresh : ∀ i r d, (i,r,d) ∈ homes → a ≠ i) :
    Entails (slots (s.memory.realize (stableFact pub initial)) s.filled)
      (slots ((s.release a).memory.realize (stableFact pub initial)) (s.release a).filled) := by
  apply forget
  rintro ⟨i,b,t⟩ mem
  have ne := (fresh _ _ _ mem).symm
  refine ⟨by simp [State.release,ne],?_⟩
  rw [s.memory.valid,(s.release a).memory.valid]
  simp only [State.release,State.forgetHome,HomeOrigins.ofEntries,HomeOrigins.update,ne,ite_false]
  exact SlotOrigin.release_valid

theorem HomeOrigins.part {parent off c o a} {q : Linear.State}
    (part : PartOf D parent (q.sources a) off c o) (ctx : LinkMeaning) :
    PartOf D parent (q.memory.realize ctx a) off c o := by
  refine ⟨part.fits,part.aligned,?_⟩
  rintro base xs ⟨v,read,ty,valid⟩
  exact part.decode base xs ⟨v,read,ty,HomeOrigins.forget valid⟩

theorem HomeOrigins.stackPart {parent off c o a} {q : Linear.State}
    (part : StackPart D parent (q.sources a) off c o) (ctx : LinkMeaning) :
    StackPart D parent (q.memory.realize ctx a) off c o := by
  refine ⟨part.fits,part.aligned,?_⟩
  rintro base xs wf ⟨v,read,ty,valid⟩
  exact part.decode base xs wf ⟨v,read,ty,HomeOrigins.forget valid⟩

theorem HomeOrigins.writable {parent off c a} {q : Linear.State}
    (part : StackWritable D parent off c (q.sources a)) (ctx : LinkMeaning) :
    StackWritable D parent off c (q.memory.realize ctx a) := by
  refine ⟨HomeOrigins.stackPart part.read ctx,?_⟩
  rintro base old new a b ⟨v,read,ty,valid⟩
  exact part.replace base old new a b ⟨v,read,ty,HomeOrigins.forget valid⟩

variable {pub : Publications}

def Anchored (pub : Publications) (args : RegisterTypes) (hs : Homes) (q : Linear.State) (base : Local → Pointer) (l : Locals) :=
  (∀ i ∈ args.roots, q.live i → q.original i → l i = some (.ptr (base i))) ∧
  (∀ i path ref, q.links i path = some ref → q.live i = true ∧
    Means pub hs q.live l (follow (l i) path) ref (!path.isEmpty)) ∧ q.knows l

variable {args : RegisterTypes} {base : Local → Pointer} {x : Local} {v : Value}

theorem Anchored.withPending (h : Anchored pub args homes q base l) (xs : Pending) :
    Anchored pub args homes {q with pending := xs} base l := h

theorem Anchored.facts (h : Anchored pub args homes q base l) : q.Facts l :=
  ⟨h.2.2,fun i path _ _ link => (h.2.1 i path _ link).2,fun i path link => by
      simp only [Option.any_eq_true] at link
      obtain ⟨r,hit,ok⟩ := link
      have means := (h.2.1 i path r hit).2
      cases r <;> first | contradiction | exact means | exact means.1 | skip
      obtain ⟨_,_,p,get,ne,_⟩ := means
      exact ⟨p,get,ne ok⟩,
    fun i _ link => (h.2.1 i [] _ link).2,fun i _ link => (h.2.1 i [] _ link).2,
    fun i path _ _ link => (h.2.1 i path _ link).2,
    fun i path _ _ link => (h.2.1 i path _ link).2,
    fun i path _ link => (h.2.1 i path _ link).2,
    fun i path _ _ link => (h.2.1 i path _ link).2,
    fun i path _ _ _ _ link => (h.2.1 i path _ link).2⟩

theorem Anchored.forgetHome (h : Anchored pub args homes q base l) (a : Local) :
    Anchored pub args homes (q.forgetHome a) base l := by
  refine ⟨h.1,?_,h.2.2⟩
  intro i p ref eq
  exact h.2.1 _ _ _ (Option.filter_eq_some_iff.mp eq).1

/-- A returned pointer can refer to storage acquired earlier.
    Adding another resource preserves the *same* decomposition,
    with the extra resource framed outside the allocation. -/
theorem Means.grow {carry pool : Pred C} {bank : Supply C} {live value nested ref}
    (sem : Means (published D args base entryRegs carry pool bank) homes live l value ref nested)
    (extra : Pred C) (stmt : Statement) (result : Value) :
    Means (published D args base entryRegs carry pool (bank.grow extra stmt result)) homes live l value ref nested := by
  have lift {id v owned} (prior : published D args base entryRegs carry pool bank (.inl (id,owned)) v) :
      published D args base entryRegs carry pool (bank.grow extra stmt result) (.inl (id,owned)) v := by
    refine ⟨prior.1,prior.2.1,?_,prior.2.2.2⟩
    intro c path trail nz bounded rule
    have ok := prior.2.2.1 c path trail nz bounded rule
    refine ⟨.inl ok.1,?_⟩
    intro own w present
    obtain ⟨p,rest,get,ok,split⟩ := ok.2 own w present
    exact ⟨p,extra ∗ rest,get,ok,by simp only [Supply.grow,split]; ac_rfl⟩
  cases ref <;> try exact sem
  case returned =>
    obtain ⟨⟨w,prior,get⟩,same⟩ := sem
    exact ⟨⟨w,fun own => lift (prior own),get⟩,same⟩
  case interior =>
    obtain ⟨w,prior,get⟩ := sem
    exact ⟨w,lift prior,get⟩
  all_goals
    obtain ⟨w,prior,get⟩ := sem
    exact ⟨w,fun own => lift (prior own),get⟩

theorem Anchored.grow {carry pool : Pred C} {bank : Supply C}
    (h : Anchored (published D args base entryRegs carry pool bank) args homes q base l) (extra : Pred C) (stmt : Statement) (result : Value) :
    Anchored (published D args base entryRegs carry pool (bank.grow extra stmt result)) args homes q base l := by
  refine ⟨h.1,?_,h.2.2⟩
  intro i path ref eq
  obtain ⟨live,sem⟩ := h.2.1 i path ref eq
  exact ⟨live,sem.grow extra stmt result⟩

/-- Spilled facts hold in the current pool of acquired resources.
    Extending that pool weakens the required origins for each live slot,
    without changing any bytes, source names or initialization flags. -/
theorem Forgetful.grow {carry pool : Pred C} {bank : Supply C}
    (forget : Forgetful homes slots) (extra : Pred C) (stmt : Statement) (result : Value) (q : Linear.State) :
    Entails (slots (q.backing D args base entryRegs carry pool bank initial) q.filled)
      (slots (q.backing D args base entryRegs carry pool (bank.grow extra stmt result) initial) q.filled) := by
  apply forget
  intro h _
  refine ⟨id,?_⟩
  unfold State.backing
  rw [q.memory.valid,q.memory.valid]
  cases q.memory.entry h.1 with
  | plain => exact fun _ _ h => h
  | saved fields tags =>
    rintro _ _ ⟨links,marks⟩
    refine ⟨?_,marks⟩
    rintro ⟨path,ref⟩ mem
    have prior := links (path,ref) mem
    cases ref <;> first | exact prior | exact fun hs live l => (prior hs live l).grow extra stmt result

theorem AddressOf.write {p : Pointer} {ref : Alias} {live live' : Local → Bool}
    (h : AddressOf homes live l ref p) (ne : ref.root ≠ x)
    (ok : live ref.root → live' ref.root) :
    AddressOf homes live' (Denotation.update l x v) ref p :=
  ⟨h.1.imp_left ok,fun r eq => h.2 r (by simpa [Denotation.update,eqb,ne] using eq)⟩

theorem Anchored.extend {a : Local} {ty : Concrete} (h : Anchored pub args homes q base l) :
    Anchored pub args ((a,a,ty) :: homes) q base l := by
  refine ⟨h.1,?_,h.2.2⟩
  intro i path ref eq
  obtain ⟨live,get⟩ := h.2.1 i path ref eq
  refine ⟨live,?_⟩
  cases ref with
  | graph | protectedResult | returned | stored | projected | interior | inputAddress | literal | lower | upper | excludes | nonzero | inspected | functions | parameter | captured | variant | discriminant | same | advanced | distance | element => exact get
  | address =>
    obtain ⟨p,get,root,atRoot⟩ := get
    refine ⟨p,get,root.imp_right ?_,atRoot⟩
    rintro ⟨c,mem⟩
    exact ⟨c,.tail _ mem⟩

theorem Anchored.release {a : Local} {ty : Concrete}
    (h : Anchored pub args ((a,a,ty) :: homes) q base l) :
    Anchored pub args homes (q.release a) base l := by
  refine ⟨h.1,?_,h.2.2⟩
  intro i path ref eq
  obtain ⟨old,safe⟩ := Option.filter_eq_some_iff.mp eq
  obtain ⟨live,get⟩ := (h.forgetHome a).2.1 _ _ _ old
  refine ⟨live,?_⟩
  cases ref <;> try exact get
  case address r =>
    obtain ⟨p,value,root,atRoot⟩ := get
    refine ⟨p,value,root.imp_right ?_,atRoot⟩
    rintro ⟨c,mem⟩
    rcases List.mem_cons.mp mem with head | tail
    · have ne : r.root ≠ a := by simpa [Link.survives] using safe
      exact False.elim (ne (Prod.mk.inj head).1)
    · exact ⟨c,tail⟩

theorem Anchored.preserve (h : Anchored pub args homes q base l) (free : q.live x = false)
    (keep : Preserves homes x) :
    Anchored pub args homes q base (Denotation.update l x v) := by
  have other : ∀ i, q.live i → i ≠ x := by
    intro i live
    rintro rfl
    simp [free] at live
  refine ⟨?_,?_,?_⟩
  · intro i mem live orig
    simpa [Denotation.update,eqb,other _ live] using h.1 i mem live orig
  · intro i path ref eq
    obtain ⟨live,get⟩ := h.2.1 i path ref eq
    refine ⟨live,?_⟩
    rw [show Denotation.update l x v i = l i by simp [Denotation.update,eqb,other _ live]]
    cases ref with
    | graph | protectedResult | parameter | captured | stored | projected | interior | inputAddress | literal | lower | upper | excludes | nonzero | inspected | functions | variant => exact get
    | returned id owner =>
      exact ⟨get.1,fun alive => by
        simpa [Denotation.update,eqb,other _ alive] using get.2 alive⟩
    | discriminant r | same r _ | distance r _ _ _ | element r _ _ _ _ =>
      intro alive
      simpa [Tagged,Denotation.update,eqb,other _ alive] using get alive
    | advanced r _ _ =>
      refine ⟨get.1,fun alive => ?_⟩
      simpa [Denotation.update,eqb,other _ alive] using get.2 alive
    | address ref =>
      obtain ⟨p,get,root⟩ := get
      have ne : ref.root ≠ x := by
        rcases root.1 with ok | ⟨_,mem⟩
        · exact other _ ok
        · exact keep _ _ _ mem
      exact ⟨p,get,root.write ne id⟩

  · intro i vs eq
    obtain ⟨live,v,mem,read⟩ := h.2.2 i vs eq
    exact ⟨live,v,mem,by simpa [Denotation.update,eqb,other _ live] using read⟩

/-- Before writing x, its new value need not equal the old one.
    All other owners must still agree with the copied pointer. -/
def BeforeInstall (pub : Publications) (hs : Homes) (live : Local → Bool) (l : Locals)
    (x : Local) (value : Option Value) (link : Link) (nested : Bool := false) : Prop :=
  match link with
  | .returned id owner trail =>
    (∃ w, (∀ owned, pub (.inl (id,owned)) (some w)) ∧ follow (some w) trail = value) ∧ (owner ≠ x → live owner → value = l owner)
  | ref => Means pub hs live l value ref nested

theorem Means.detached {live value ref nested} (h : Means pub homes live l value ref nested) :
    Means pub homes live l value ref.detached nested := by
  cases ref <;> try exact h
  obtain ⟨⟨w,held,get⟩,_⟩ := h
  exact ⟨w,held,get⟩

theorem Means.optional {live value ref nested} (h : Means pub homes live l value ref nested) :
    Means pub homes live l value ref true := by
  cases ref <;> try exact h
  cases nested
  · exact fun _ => h
  · exact h

theorem Means.atPath {live v path ref nested}
    (h : Means pub homes live l (follow (some v) path) ref nested) :
    Means pub homes live l (follow (some v) path) ref (!path.isEmpty) := by
  cases path
  · cases ref <;> try exact h
    cases nested
    · exact h
    · exact h (by simp [follow])
  · exact h.optional

theorem Means.before {live value ref nested} (h : Means pub homes live l value ref nested) (x : Local) :
    BeforeInstall pub homes live l x value ref nested := by
  cases ref <;> try exact h
  exact ⟨h.1,fun _ => h.2⟩

/-- Invalidate stale links on both sides of an assignment. The new
    value may contribute a pointer at any depth in its product tree. -/
theorem Anchored.install {refs : Aliases} (h : Anchored pub args homes q base l) (x : Local)
    (new : ∀ path ref, refs path = some ref →
      BeforeInstall pub homes q.live l x (follow (some v) path) ref (!path.isEmpty)) :
    Anchored pub args homes (q.put x refs) base (Denotation.update l x v) := by
  refine ⟨?_,?_,?_⟩
  · intro i mem live orig
    simp only [State.put,Bool.and_eq_true,decide_eq_true_eq] at orig
    simp [State.put,enable,orig.1] at live
    simpa [Denotation.update,eqb,orig.1] using h.1 i mem live orig.2
  · intro i path wanted eq
    simp only [State.put,State.install,Option.bind_eq_some_iff] at eq
    obtain ⟨ref,eq,kept⟩ := eq
    have valid : (q.put x refs).live i = true ∧
        BeforeInstall pub homes q.live l x (follow (Denotation.update l x v i) path) ref (!path.isEmpty) := by
      by_cases ix : i = x
      · subst i
        rw [show Denotation.update l x v x = some v by simp [Denotation.update,eqb]]
        exact ⟨by simp [State.put,enable],new _ _ (by simpa using eq)⟩
      obtain ⟨live,get⟩ := h.2.1 i path ref (by simpa [ix] using eq)
      exact ⟨by simpa [State.put,enable,ix] using live,
        by simpa [Denotation.update,eqb,ix] using get.before x⟩
    refine ⟨valid.1,?_⟩
    unfold Link.afterWrite at kept
    split at kept
    case isFalse =>
      cases ref <;> try contradiction
      cases kept
      obtain ⟨w,held,get⟩ := valid.2.1
      exact ⟨w,held,get⟩
    rename_i ne
    cases kept
    cases wanted with
    | graph | protectedResult | parameter | captured | stored | projected | interior | inputAddress | literal | lower | upper | excludes | nonzero | inspected | functions | variant => exact valid.2
    | returned id owner =>
      refine ⟨valid.2.1,?_⟩
      intro alive
      by_cases same : owner = x
      · subst owner
        obtain ⟨rfl,rfl⟩ : i = x ∧ path = [] := by simpa [Link.retained] using ne
        rfl
      · have prior : q.live owner := by simpa [State.put,enable,same] using alive
        simpa [Denotation.update,eqb,same] using valid.2.2 same prior
    | discriminant r | same r _ | distance r _ _ _ | element r _ _ _ _ =>
      have other : r ≠ x := by simpa [Link.retained,Link.preserves] using ne
      intro alive
      have prior : q.live r := by simpa [State.put,enable,other] using alive
      simpa [Tagged,Denotation.update,eqb,other] using valid.2 prior
    | advanced r _ _ =>
      have other : r ≠ x := by simpa [Link.retained,Link.preserves] using ne
      refine ⟨valid.2.1,fun alive => ?_⟩
      have prior : q.live r := by simpa [State.put,enable,other] using alive
      simpa [Denotation.update,eqb,other] using valid.2.2 prior
    | address ref =>
      obtain ⟨p,get,root⟩ := valid.2
      have other : ref.root ≠ x := by simpa [Link.retained,Link.preserves] using ne
      exact ⟨p,get,root.write other (by simp [State.put,enable,other])⟩

  · intro i vs eq
    by_cases same : i = x
    · simp [State.put,same] at eq
    obtain ⟨live,w,mem,read⟩ := h.2.2 i vs (by simpa [State.put,same] using eq)
    exact ⟨by simpa [State.put,enable,same] using live,w,mem,by simpa [Denotation.update,eqb,same] using read⟩

theorem Anchored.copyValue {refs : Aliases} (h : Anchored pub args homes q base l) (x : Local)
    (copied : Copied q l refs v) :
    Anchored pub args homes (q.put x refs) base (Denotation.update l x v) := by
  apply h.install
  intro path ref eq
  rcases copied path ref eq with ⟨i,src,link,same⟩ | ⟨c,k,fs,same,rfl⟩ | ⟨w,same,rfl⟩
  · have get := (h.2.1 i src ref link).2
    rw [same] at get
    exact get.atPath.before x
  · exact ⟨c,k,fs,same,rfl⟩
  · exact same

theorem Means.fromSlot {a off name path v p ref nested} {refs : Aliases}
    {carry pool : Pred C} {bank : Supply C}
    (h : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (valid : ∀ link, refs p = some link →
      Means (published D args base entryRegs carry pool bank) homes q.live l v link nested)
    (eq : q.fromSlot args a off name path refs p = some ref) :
    Means (published D args base entryRegs carry pool bank) homes q.live l v ref nested := by
  unfold State.fromSlot at eq
  split at eq
  · obtain ⟨link,found,rfl⟩ := Option.map_eq_some_iff.mp eq
    have ok := valid link found
    have rel : Means (published D args base entryRegs carry pool bank) homes q.live l v
        (q.relocated args a name path link) nested := by
      cases link <;> try exact ok
      case captured i r src =>
        cases src <;> exact ok
    generalize q.relocated args a name path link = saved at rel ⊢
    split
    · cases saved <;> try exact rel
      case projected =>
        simp only [Link.inSlot]
        split
        · split <;> exact rel
        · exact rel
      case protectedResult cell cap source =>
        cases source
        · simp only [Link.inSlot]
          split
          · split <;> exact rel
          · exact rel
        · exact rel
      case inputAddress i r alias =>
        simp only [Link.inSlot,State.reconnect]
        split
        · next site =>
            obtain ⟨w,held,b,ptr,shift⟩ := rel
            obtain ⟨live,get⟩ := h.2.1 _ [] _ site.2
            have atRoot : published D args base entryRegs carry pool bank (.inr (.inl (i,r))) (l alias.root) := get
            refine ⟨b,ptr,.inl live,?_⟩
            intro t read
            exact shift t (((held.2 site.1).1.trans (atRoot.2 site.1).1.symm).trans read)
        · exact rel
    · exact rel
  · exact valid ref eq

theorem Anchored.reload {w a off name path y trail} {carry pool : Pred C} {bank : Supply C}
    (h : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (x : Local) (same : ∀ p, follow (l y) (trail ++ p) = follow (some w) p) :
    Anchored (published D args base entryRegs carry pool bank) args homes (q.put x (q.reloaded args a off name path y trail))
      base (Denotation.update l x w) := by
  apply h.install
  intro p ref eq
  have get := Means.fromSlot (refs := fun t => q.links y (trail ++ t)) (p := p) h
    (fun link hit => (h.2.1 y (trail ++ p) link hit).2) eq
  rw [same] at get
  exact get.atPath.before x

theorem Anchored.write (h : Anchored pub args homes q base l) (x : Local) (v : Value) :
    Anchored pub args homes (q.put x) base (Denotation.update l x v) :=
  h.copyValue x Copied.none

theorem Anchored.point {ref : Alias} {p : Pointer} (h : Anchored pub args homes q base l)
    (x : Local) (loc : AddressOf homes q.live l ref p) :
    Anchored pub args homes (q.point x ref) base (Denotation.update l x (.ptr p)) := by
  apply h.install (refs := addressLink ref)
  rintro (_ | ⟨a,as⟩) r eq
  · cases Option.some.inj eq
    exact ⟨_,rfl,loc⟩
  · contradiction

theorem Anchored.noted {options : Results} (h : Anchored pub args homes q base l)
    (live : q.live x = true) (get : l x = some v) (ok : admits options v) :
    Anchored pub args homes (q.note x options) base l := by
  refine ⟨h.1,?_,?_⟩
  · intro i path ref eq
    change (if i = x then q.links i path <|> resultObservation options path else q.links i path) = some ref at eq
    split at eq
    · next hit =>
        subst i
        cases prev : q.links x path with
        | some prior =>
          rw [prev] at eq
          exact h.2.1 x path ref (prev.trans eq)
        | none =>
          rw [prev] at eq
          change resultObservation options path = some ref at eq
          refine ⟨live,?_⟩
          cases path with
          | nil =>
            change numberLink options = some ref at eq
            unfold numberLink at eq
            split at eq <;> try contradiction
            cases Option.some.inj eq
            simp [admits] at ok
            subst v
            exact get
          | cons head tail =>
            rw [resultObservation] at eq <;> try exact List.cons_ne_nil _ _
            obtain ⟨w,single,eq⟩ := Option.bind_eq_some_iff.mp eq
            unfold exactAggregate at single
            split at single <;> try contradiction
            cases Option.some.inj single
            simp [admits] at ok
            subst v
            obtain ⟨val,read,rfl⟩ := Option.map_eq_some_iff.mp eq
            rw [get]
            exact read
    · exact h.2.1 i path ref eq
  intro i vs eq
  by_cases same : i = x
  · subst i
    have fact : options = some vs := by simpa [State.note] using eq
    subst options
    exact ⟨live,v,ok,get⟩
  exact h.2.2 i vs (by simpa only [State.note,ite_eq_right same] using eq)

theorem note_after {options : Results} {refs : Aliases}
    (x : Local) (after : Anchored pub args homes (q.put x refs) base (Denotation.update l x v)) (ok : admits options v) :
    Anchored pub args homes ((q.put x refs).note x options) base (Denotation.update l x v) :=
  after.noted (by simp [State.put,enable]) (by simp [Denotation.update,eqb]) ok

theorem Anchored.note {vs : List Value} (h : Anchored pub args homes q base l)
    (live : q.live x = true) (get : l x = some v) (mem : v ∈ vs) :
    Anchored pub args homes (q.note x (some vs)) base l :=
  h.noted live get mem

theorem Anchored.fact {i path link} (h : Anchored pub args homes q base l)
    (live : q.live i) (valid : Means pub homes q.live l (follow (l i) path) link) :
    Anchored pub args homes (q.record i path link) base l := by
  refine ⟨h.1,?_,h.2.2⟩
  intro j p ref eq
  simp only [State.record] at eq
  split at eq
  · next same =>
      obtain ⟨rfl,rfl⟩ := same
      cases Option.some.inj eq
      exact ⟨live,by cases p; exact valid; exact valid.optional⟩
  · exact h.2.1 j p ref eq

/-- A pointer advanced by the size of a prefix and a length reduced
    by at least that prefix describe a subregion of the same pool.
    Neither the empty interval nor a prefix-only provider gives a
    new element permission. -/
theorem Anchored.restrictRegion {carry pool : Pred C} {bank : Supply C}
    {x i a data size off start cut bound}
    (h : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (view : Subregion D args q x i a data size off start cut bound) :
    Anchored (published D args base entryRegs carry pool bank) args homes
      (q.restrictRegion x a size (unsigned_word D.target) (bound.shorten cut)) base l := by
  obtain ⟨live,addr⟩ := h.2.1 x data _ view.pointer
  obtain ⟨p,old,ptr⟩ := addr.2 view.live
  obtain ⟨n,d,len,total,same⟩ := (h.2.1 x size _ view.length).2 view.live
  change d = cut at same
  subst d
  obtain ⟨_,origin⟩ := view.origin
  have source : ∀ r, (a,r) ∈ args.regions → PublishedRegion D pool r (l i) :=
    (h.2.1 i [] _ origin).2.1
  refine (h.fact (i := x) (path := []) (link := .parameter a) live ?_).fact
    (i := x) (path := size) (link := (bound.shorten cut).link (unsigned_word D.target)) live ?_
  · refine ⟨?_,by simp⟩
    intro r mem v m get sizeGet
    obtain ⟨hd,hl,access,unmarked,shift⟩ := view.views r mem
    rw [hd] at get
    rw [hl] at sizeGet
    cases Option.some.inj (get.symm.trans ptr)
    cases Option.some.inj (sizeGet.symm.trans len)
    have each := source r mem (.ptr p) (n + cut) (hd.symm ▸ old) (hl.symm ▸ total)
    unfold PublishedElements at each ⊢
    cases cap : r.elementAccess with
    | none => simp [cap] at access
    | some permission =>
      rw [cap] at each
      intro j small
      obtain ⟨basePtr,eq,granted⟩ := each (start+j) (by have := view.within; omega)
      cases Value.ptr.inj eq
      refine ⟨_,rfl,?_⟩
      simpa only [IndexedElement,unmarked,ite_true,shift,offset_by,Nat.add_mul,Nat.add_assoc] using granted
  · have exactBound := (h.2.1 i size _ view.known).2
    cases bound with
    | exact k =>
      change follow (l i) size = some (.int _ (.pos k)) at exactBound
      cases Option.some.inj (exactBound.symm.trans total)
      simpa [Distance.shorten,Distance.link,Link.number,Means] using len
    | atLeast k =>
      obtain ⟨m,le,get⟩ := exactBound
      cases Option.some.inj (get.symm.trans total)
      exact ⟨n,by omega,len⟩

theorem Anchored.learn {options : Results} {fact : Option ValueFact}
    (h : Anchored pub args homes q base l) (live : q.live x = true) (get : l x = some v)
    (ok : admits options v) (accepted : ∀ f, fact = some f → f.accept v) :
    Anchored pub args homes (q.learn x fact options) base l := by
  cases fact with
  | none => exact h.noted live get ok
  | some f =>
    have valid := accepted f rfl
    cases f with
    | exactValue w =>
      change v = w at valid
      subst w
      exact h.note live get (.head _)
    | atMost k n =>
      refine (h.noted live get ok).fact (path := []) (link := .upper k n) live ?_
      obtain ⟨a,le,rfl⟩ := valid
      exact ⟨a,le,get⟩
    | nonzero =>
      refine (h.noted live get ok).fact (path := []) (link := .nonzero) live ?_
      obtain ⟨ptr,rfl,ne⟩ := valid
      exact ⟨ptr,get,ne⟩
    | functions ids =>
      refine (h.noted live get ok).fact (path := []) (link := .functions ids) live ?_
      rw [get]
      exact valid

theorem Anchored.refineCases (h : Anchored pub args homes q base l) {r : Refinements}
    (ok : Observed q.live l r) : Anchored pub args homes (q.refined r) base l := by
  induction r with
  | nil => exact h
  | cons p rest ih =>
    have prior := ih fun x m => ok x (.tail _ m)
    have head := ok p (.head _)
    cases p with
    | values i vs =>
      obtain ⟨live,v,mem,read⟩ := head
      exact prior.note (by rw [State.refined_live]; exact live) read mem
    | literal i path v | number i path k n | lower i path k n | upper i path k n | excludes i path vs | nonzero i path =>
      exact prior.fact (by rw [State.refined_live]; exact head.1) head.2
    | distance i a trail k d =>
      exact prior.fact (path := []) (link := .distance a trail k d)
        (by rw [State.refined_live]; exact head.1) (by rw [State.refined_live]; exact head.2)
    | same i path a trail =>
      exact prior.fact (by rw [State.refined_live]; exact head.1)
        (by rw [State.refined_live]; exact head.2)

theorem Anchored.record {options : Results} {stmt : Statement}
    (h : Anchored pub args homes q base l) (x : Local)
    (origin : Produced q l x stmt v) (fact : Announces pub x stmt v) (ok : admits options v) :
    Anchored pub args homes ((q.put x (q.resultLinks stmt)).note x options) base (Denotation.update l x v) := by
  refine note_after x ?_ ok
  rcases origin with copied | ⟨id,ops,rfl⟩ | ⟨i,eq,tag⟩ | ⟨id,rfl⟩
  · exact h.copyValue x copied
  · apply h.install
    rintro (_ | ⟨a,as⟩) ref eq
    · cases Option.some.inj eq
      exact ⟨⟨v,fact.1 id ops rfl,rfl⟩,fun ne => (ne rfl).elim⟩
    · cases Option.some.inj eq
      exact ⟨v,fact.1 id ops rfl,rfl⟩
  · rw [eq]
    apply h.install
    rintro (_ | ⟨a,as⟩) ref hit
    · cases Option.some.inj hit
      exact tag
    · contradiction
  · apply h.install
    rintro (_ | ⟨a,as⟩) ref hit
    · cases Option.some.inj hit
      exact ⟨id,by simp,fact.2 id rfl⟩
    · contradiction

theorem Anchored.tracks (h : Anchored pub args homes q base l) : TracksTags q l :=
  fun x _ link => (h.2.1 x [] _ link).2

theorem Anchored.chosen {k : Nat} (h : Anchored pub args homes q base l)
    (get : l x = some v) (bits : as_bits v = some k) :
    Anchored pub args homes (q.chosen x k) base l := by
  refine ⟨h.1,?_,h.2.2⟩
  intro j path ref eq
  simp only [State.chosen] at eq
  split at eq <;> try exact h.2.1 _ _ _ eq
  cases link : q.links x [] with
  | none => simp only [link] at eq; exact h.2.1 _ _ _ eq
  | some a =>
    cases a <;> simp only [link] at eq <;> try exact h.2.1 _ _ _ eq
    rename_i i
    split at eq <;> try exact h.2.1 _ _ _ eq
    rename_i alive
    dsimp only at eq
    split at eq <;> try exact h.2.1 _ _ _ eq
    rename_i sel
    obtain ⟨rfl,rfl⟩ := sel
    cases Option.some.inj eq
    obtain ⟨c,tag,fs,w,val,read,known⟩ := h.tracks x j link alive
    cases Option.some.inj (get.symm.trans read)
    exact ⟨alive,c,tag,fs,val,Option.some.inj (known.symm.trans bits)⟩

theorem Anchored.takes {b : Bool} (h : Anchored pub args homes q base l)
    (get : l x = some (.bool b)) : q.takes x b := by
  unfold State.takes
  cases eq : q.possible x with
  | none => trivial
  | some vs =>
    obtain ⟨_,w,mem,value⟩ := h.2.2 _ _ eq
    cases Option.some.inj (get.symm.trans value)
    exact List.mem_filterMap.mpr ⟨_,mem,rfl⟩

theorem Anchored.site {i path} (h : Anchored pub args homes q base l)
    (eq : q.testSite x = (i,path)) (get : l x = some v) (live : q.live i) :
    follow (l i) path = some v := by
  unfold State.testSite at eq
  split at eq
  · next a p link =>
      cases eq
      exact (h.facts.same _ _ _ _ link live).symm.trans get
  · cases eq
    exact get

theorem Anchored.agrees (h : Anchored pub args homes q base l) (get : l x = some v) :
    q.agrees x v = true := by
  unfold State.agrees
  obtain ⟨i,path,site⟩ : ∃ i path, q.testSite x = (i,path) := ⟨_,_,rfl⟩
  rw [site]
  simp only
  split
  · next w link =>
      obtain ⟨live,exactValue⟩ := h.2.1 _ _ _ link
      exact decide_eq_true (Option.some.inj ((h.site site get live).symm.trans exactValue))
  · next vs link =>
      obtain ⟨live,excluded⟩ := h.2.1 _ _ _ link
      exact List.all_eq_true.mpr fun w mem =>
        decide_eq_true fun eq => excluded w mem ((h.site site get live).trans (congrArg some eq))
  · rfl

theorem Anchored.selects {k : Nat} (h : Anchored pub args homes q base l)
    (get : l x = some v) (bits : as_bits v = some k) : q.selects x k := by
  unfold State.selects State.switchDomain
  cases eq : q.possible x with
  | some vs =>
    obtain ⟨_,w,mem,value⟩ := h.2.2 _ _ eq
    cases Option.some.inj (get.symm.trans value)
    exact List.mem_filterMap.mpr ⟨v,List.mem_filter.mpr ⟨mem,h.agrees get⟩,bits⟩
  | none =>
    obtain ⟨i,path,site⟩ : ∃ i path, q.testSite x = (i,path) := ⟨_,_,rfl⟩
    rw [site]
    simp only
    cases link : q.links i path with
    | none => trivial
    | some ref =>
      cases ref <;> try trivial
      obtain ⟨live,exactValue⟩ := h.2.1 _ _ _ link
      have eq := Option.some.inj ((h.site site get live).symm.trans exactValue)
      exact List.mem_filterMap.mpr ⟨v,List.mem_singleton.mpr eq,bits⟩

theorem Anchored.tested {op b} (h : Anchored pub args homes q base l)
    (get : Denotation.read (context_for F) l op = some (.bool b)) :
    Anchored pub args homes (q.tested op b) base l := by
  cases op with
  | constant => exact h
  | copy i =>
    change l i = some (.bool b) at get
    obtain ⟨a,path,site⟩ : ∃ a path, q.testSite i = (a,path) := ⟨_,_,rfl⟩
    simp only [State.tested,site]
    split
    · next alive =>
        exact h.fact (path := path) (link := .literal (.bool b)) alive (h.site site get alive)
    · exact h

theorem Anchored.allowsBool {op b} (h : Anchored pub args homes q base l)
    (get : Denotation.read (context_for F) l op = some (.bool b)) : q.allowsBool op b := by
  cases op with
  | copy i => exact ⟨h.takes (x := i) get,h.agrees (x := i) get⟩
  | constant ty bits =>
    cases ty <;> try exact True.intro
    simp only [Denotation.read,scalar_value,concrete,context_for,concrete_type,
      constant_value,Language.bind,only_if] at get
    cases hbit : ltb bits 2 <;> simp [hbit] at get
    exact get.2

theorem tag_admitted {k n : Nat} (h : k < n) : admits (some (indices n)) (.int .u32 (.pos k)) :=
  List.mem_map.mpr ⟨k,List.mem_range.mpr h,rfl⟩

theorem Location.locate {stack place a off i path c p}
    (loc : Location F q stack place a off i path c)
    (anchor : Anchored pub args homes q base l) (get : l a = some (.ptr p)) :
    Located F l place (offset_by p off) c := by
  cases loc with
  | direct proj => exact proj.locate get
  | derived link proj =>
    obtain ⟨_,v,ptr,_,eq⟩ := anchor.2.1 _ [] _ (State.address_link link)
    change l _ = some (.ptr v) at ptr
    rw [eq _ get] at ptr
    simpa [offset_by,Nat.add_assoc] using proj.locate ptr

theorem StackLocation.locate {place a off i path c p}
    (loc : StackLocation F args q place a off i path c)
    (anchor : Anchored pub args homes q base l) (get : l a = some (.ptr p)) :
    Located F l place (offset_by p off) c := by
  cases loc with
  | ordinary loc | view loc => exact loc.locate anchor get

theorem HolderBase.address {carry pool : Pred C} {bank : Supply C} {i r}
    (origin : HolderBase args q i r) (root : r ∈ args.roots)
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l) :
    l i = some (.ptr (base r)) := by
  cases origin with
  | original live orig => exact anchor.1 _ root live orig
  | component link rule =>
    have held := (anchor.2.1 _ [] _ link).2
    exact (held.2 rule).1

theorem input_cell {carry i off c} (sources : Sources) (cells : Cells D args base slots carry)
    (mem : (off,c) ∈ args.cellsAt i) (init : Local → Bool) :
    ∃ rest, slots sources init =
      Referent C D c (args.cap i) (.ptr (offset_by (base i) off)) ∗ rest := by
  obtain ⟨root,field⟩ := cell_member mem
  obtain ⟨P,frame,own,split⟩ := cells sources init
  obtain ⟨rest,part⟩ := bundle_part (base := base) (own i root) root field
  refine ⟨frame ∗ rest ∗ carry,?_⟩
  rw [split,part]
  ac_rfl

/-- Retain both the value description and any storage returned for
    the exact projection. Omitting a register equality does not
    manufacture a different allocation. -/
theorem PublicationAt.all {i field id path} (p : PublicationAt q i field id path)
    (anchor : Anchored pub args homes q base l)
    : ∃ w,
        (∀ own, pub (.inl (id,own)) (some w))
        ∧ follow (some w) path = follow (l i) field := by
  cases p with
  | direct link => exact (anchor.2.1 i field _ link).2.1
  | component link | saved link => exact (anchor.2.1 i field _ link).2

theorem Publication.all {i id path} (p : Publication q i id path)
    (anchor : Anchored pub args homes q base l)
    : ∃ w, (∀ own, pub (.inl (id,own)) (some w)) ∧ follow (some w) path = l i :=
  PublicationAt.all p anchor
theorem StorageOwner.source {i owner id trail path} (h : StorageOwner q i owner id trail path) :
    Publication q i id trail := by
  cases h with
  | original link _ => exact .direct link
  | saved link _ _ _ => exact .saved link

theorem StorageTarget.view {i owner path c} (h : StorageTarget F args q i owner path c)
    : (∃ id trail result nz bounded,
        AllocationAddress F q i id trail
        ∧ args.returns ⟨id,[]⟩ = .storage c result trail nz bounded)
      ∨ (∃ key off src,
          q.links i [] = some (.captured key off src)
          ∧ args.nested key off = some (true,.maybe_uninit_of c)
          ∧ HasLayout D (.maybe_uninit_of c)
          ∧ layout_for D (.maybe_uninit_of c)
            = maybe_uninit_layout c (layout_for D c)) := by
  cases h with
  | published source rule => exact .inl ⟨_,_,_,_,_,.direct source.source,rule⟩
  | alias same zero ty source rule =>
      exact .inl ⟨_,_,_,_,_,.alias same zero ty source.source,rule⟩
  | installed link _ _ _ rule => exact .inl ⟨_,_,_,_,_,.direct (.saved link),rule⟩
  | uninit link _ _ _ rule ok layout => exact .inr ⟨_,_,_,link,rule,ok,layout⟩

theorem OperandView.valid {i arg src fact} {carry pool : Pred C} {bank : Supply C}
    (h : OperandView args q i arg src fact)
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (read : l i = some v) (typed : HasType D arg v)
    : HasType D src v ∧ AddressFacts fact v := by
  cases h with
  | exact => exact ⟨typed,by simp [AddressFacts]⟩
  | nonzero link =>
    obtain ⟨p,ptr,nz⟩ := anchor.facts.nonzero i [] link
    cases Option.some.inj (ptr.symm.trans read)
    exact ⟨restoreNonNull nz typed,by simp [AddressFacts]⟩
  | @allocated id trail c path bounded link rule =>
    obtain ⟨w,held,get⟩ := link.all anchor
    obtain ⟨p,_,rfl,nz,_⟩ := ((held true).2.2.1 c path trail true bounded rule).2 rfl v (get.trans read)
    exact ⟨restoreNonNull (nz.1 rfl) typed,by simp [AddressFacts]⟩
  | nonzeroField link =>
      refine ⟨typed,?_⟩
      intro field mem p value
      simp only [Option.mem_some_iff] at mem
      subst field
      obtain ⟨ptr,stored,nz⟩ := anchor.facts.nonzero i _ link
      rw [read,value] at stored
      cases Option.some.inj stored
      exact nz
  | @allocatedField _ field id trail c path bounded link rule =>
      refine ⟨typed,?_⟩
      intro selected mem p value
      simp only [Option.mem_some_iff] at mem
      subst selected
      obtain ⟨w,held,get⟩ := link.all anchor
      rw [read,value] at get
      obtain ⟨ptr,_,eq,nz,_⟩ :=
        ((held true).2.2.1 c path trail true bounded rule).2 rfl (.ptr p) get
      cases Value.ptr.inj eq
      exact nz.1 rfl
/-- The component of an external result still denotes the value supplied by its contract. -/
theorem PublicationAt.originAt {i field id path} (source : PublicationAt q i field id path)
    (anchor : Anchored pub args homes q base l) :
    q.live i = true ∧ ∃ w, pub (.inl (id,false)) (some w) ∧ follow (some w) path = follow (l i) field := by
  cases source with
  | direct link =>
    obtain ⟨live,⟨w,held,get⟩,_⟩ := anchor.2.1 i field _ link
    exact ⟨live,w,held false,get⟩
  | component link | saved link =>
    obtain ⟨live,w,held,get⟩ := anchor.2.1 i field _ link
    exact ⟨live,w,held false,get⟩

theorem Publication.origin {i id path} (source : Publication q i id path)
    (anchor : Anchored pub args homes q base l) :
    q.live i = true ∧ ∃ w, pub (.inl (id,false)) (some w) ∧ follow (some w) path = l i :=
  source.originAt anchor

theorem AllocationAddress.origin {i id trail ty c path nz bounded} {carry pool : Pred C}
    {bank : Supply C} (addr : AllocationAddress F q i id trail) (ready : Ready F q.live l)
    (tyAt : local_type F i = some ty)
    (anchor
      : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (rule : args.returns ⟨id,[]⟩ = .storage c path trail nz bounded)
    : ∃ w v,
        (∀ owned,
          published D args base entryRegs carry pool bank (.inl (id,owned)) (some w))
        ∧ follow (some w) trail = some v
        ∧ l i = some v := by
  cases addr with
  | direct source =>
      obtain ⟨w,held,get⟩ := source.all anchor
      obtain ⟨v,value,_⟩ := ready _ _ tyAt (source.origin anchor).1
      exact ⟨w,v,held,get.trans value,value⟩
  | alias aliasAt zero rootTy source =>
      obtain ⟨w,held,get⟩ := source.all anchor
      obtain ⟨v,value,_⟩ := ready _ _ rootTy (source.origin anchor).1
      obtain ⟨p,_,rfl,_,_⟩ := ((held true).2.2.1 _ _ _ _ _ rule).2 rfl v (get.trans value)
      obtain ⟨pointer,read,loc⟩ := (anchor.2.1 _ _ _ aliasAt).2
      rw [loc.2 p value,zero,show offset_by p 0 = p by cases p; rfl] at read
      exact ⟨w,.ptr p,held,get.trans value,read⟩

theorem PublishedAddress.origin {i id path start}
    (source : PublishedAddress F q i id path start)
    (anchor : Anchored pub args homes q base l) (ready : Ready F q.live l)
    : ∃ w v,
        pub (.inl (id,false)) (some w)
        ∧ follow (some w) path = some v
        ∧ ∀ p, v = .ptr p → l i = some (.ptr (offset_by p start)) := by
  cases source with
  | component result ty =>
      obtain ⟨live,w,held,eq⟩ := result.origin anchor
      obtain ⟨v,get,_⟩ := ready _ _ ty live
      refine ⟨w,v,held,eq.trans get,?_⟩
      rintro p rfl
      cases p
      exact get
  | interior link =>
      obtain ⟨w,held,p,get,_,atBase⟩ := (anchor.2.1 i [] _ link).2
      exact ⟨w,w,held,rfl,fun r ptr => (atBase r ptr) ▸ get⟩

theorem Prediction.sound {imports x stmt ops params options c vs v base} {carry pool : Pred C} {previous : Supply C}
    (h : Prediction F imports q x stmt ops params options)
    (anchor : Anchored (published D imports base entryRegs carry pool previous) imports homes q base l)
    (ready : Ready F q.live l) (funds : previous.Covers D imports q.deposits)
    (read : Language.traverse (Denotation.read (context_for F) l) ops = some vs)
    (typed : ArgumentTypes D params vs)
    (result : ∀ rv, stmt = .assign x rv → pureOperands rv = some ops →
      evaluate (context_for F) l rv = gives v)
    (returned : ∀ id, stmt = .call x (.function id []) ops → (imports.returns ⟨id,[]⟩).Holds D c vs v) :
    admits options v := by
  cases h with
  | localResult predict => exact predict _ _ _ anchor.facts read typed result
  | provider stmt post => exact post l vs c v anchor.facts read (returned _ stmt)
  | usingValue source ty rule predict =>
    obtain ⟨live,_,held,get⟩ := source.origin anchor
    obtain ⟨v,readValue,_⟩ := ready _ _ ty live
    have eq : v = _ := held.2.1 _ _ rule v (get.trans readValue)
    subst v
    exact predict _ _ _ (anchor.note live readValue (.head _)).facts read typed result

  | allocationEquality shape operands comparison slot rule left right =>
      rename_i op lhs rhs id start stop cell path nz bounded
      obtain ⟨a,va,pa,ha,ra⟩ := left.origin anchor ready
      obtain ⟨b,vb,pb,hb,rb⟩ := right.origin anchor ready
      obtain ⟨p,ea,eb⟩ := funds.sameRoot slot ⟨_,_,_,rule⟩
        (pa.2.2.1 _ _ _ _ _ rule).1 (pb.2.2.1 _ _ _ _ _ rule).1
      have aGet := ra p ((Option.some.inj ha).symm.trans ea)
      have bGet := rb p ((Option.some.inj hb).symm.trans eb)
      have evaluated := result _ shape (by rw [operands]; rfl)
      have visible
          : has_type (context_for F) (.ptr (offset_by p start)) .raw_pointer = true := by
        cases check
              : has_type (context_for F) (.ptr (offset_by p start)) .raw_pointer with
        | false =>
            simp [evaluate,read_as,Denotation.read,aGet,only_if,Language.bind,check,gives]
              at evaluated
        | true => rfl
      have addr (a b : Nat) : Integers.eqb_ℤ (.pos a) (.pos b) = decide (a = b) := by
        apply Bool.eq_iff_iff.mpr
        simp [Integers.eqb_ℤ,Integers.positive_part,Integers.negative_part,eqb,Nat.beq_eq]
      simp only [evaluate,read_as,Denotation.read,aGet,bGet,Language.bind,only_if,visible]
        at evaluated
      rcases comparison with rfl | rfl <;>
        simp [binary_value,Language.comparison,addr,binary_mode,gives_in,gives,
          offset_by] at evaluated <;>
        subst v <;> simp [admits]
theorem follow_prefix (v : Option Value) (path rest : Trail) :
    follow v (path ++ rest) = follow (follow v path) rest := by
  have empty : follow none rest = none := by cases rest <;> rfl
  induction path generalizing v with
  | nil => rfl
  | cons step path ih =>
    obtain ⟨k,j⟩ := step
    cases v with
    | none => simp [follow,empty]
    | some v =>
      cases v <;> simp [follow,empty]
      split <;> simp [ih,empty]

theorem RegionSource.origin {carry pool : Pred C} {bank : Supply C} {i r}
    (source : RegionSource args q i r)
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l) :
    q.live i = true ∧ ∃ input : Bool, PublishedRegion D (if input then pool else carry) r (l i) := by
  cases source with
  | @result id path r link rule =>
    obtain ⟨live,w,held,get⟩ := link.origin anchor
    refine ⟨live,false,?_⟩
    have region := held.2.2.2.2.1 _ none rule
    cases cap : r.elementAccess <;>
      simpa only [PublishedIndex,PublishedRegion,PublishedElements,IndexedElement,RegionView.cell,PublishedElement,regionAt,cap,
        follow_prefix,get,↓reduceIte,Bool.false_eq_true] using region
  | input link mem =>
    obtain ⟨live,held⟩ := anchor.2.1 i [] _ link
    exact ⟨live,true,held.1 r mem⟩

/-- Relate an extracted data register to the same header that carries
    a lower bound on its length. Both observations must still be live. -/
theorem RegionSource.prefix {carry pool : Pred C} {bank : Supply C} {i j r ty count}
    (source : RegionSource args q j r) (ready : Ready F q.live l)
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (link : q.links i [] = some (.same j r.data)) (localTy : local_type F i = some ty)
    (lower : q.atLeast j r.length (unsigned_word D.target) count) :
    q.live i = true ∧ ∃ v n, ∃ input : Bool, l i = some v ∧ count ≤ n ∧
      PublishedRegion D (if input then pool else carry) r (l j) ∧ follow (l j) r.data = some v ∧
      follow (l j) r.length = some (.int (unsigned_word D.target) (.pos n)) := by
  obtain ⟨active,input,held⟩ := source.origin anchor
  have live := (anchor.2.1 i [] _ link).1
  obtain ⟨v,get,_⟩ := ready i _ localTy live
  have data := (anchor.facts.same i [] j r.data link active).symm.trans get
  obtain ⟨n,bound,len⟩ := lower l anchor.facts
  exact ⟨live,v,n,input,get,bound,held,data,len⟩

private theorem element_extent {pool : Pred C} {r p cap}
    (h : PublishedElement D pool r (.ptr p) cap) : Extent D r.element p := by
  unfold PublishedElement at h
  split at h
  · obtain ⟨_,_,eq,_,bound⟩ := h
    cases Value.ptr.inj eq
    exact bound
  · obtain ⟨_,ty,_,_,eq,bound,_⟩ := h
    cases Value.ptr.inj eq
    rw [ty]
    exact bound

private theorem indexed_extent {pool : Pred C} {r p cap n j}
    (h : IndexedElement D pool r (.ptr p) cap n j) : Extent D r.element p := by
  unfold IndexedElement at h
  split at h
  · exact element_extent h
  · obtain ⟨_,_,_,_,eq,_,extent⟩ := h
    cases Value.ptr.inj eq
    exact extent

theorem State.regionPosition_valid {q : Linear.State} {i idx k n word} {r : RegionView}
    (facts : q.Facts l) (active : q.live i)
    (number : l idx = some (.int word (.pos k)))
    (length : follow (l i) r.length = some (.int word (.pos n))) :
    ∀ t, q.regionPosition i idx r = some t → t.matchesIndex n k = true := by
  intro t found
  unfold State.regionPosition at found
  split at found
  · contradiction
  split at found
  next _ j link =>
    cases Option.some.inj found
    have num := facts.number _ _ _ _ link
    cases Option.some.inj (num.symm.trans number)
    simp [ElementPosition.matchesIndex]
  next a trail _ d link =>
    split at found
    next same =>
      obtain ⟨rfl,rfl⟩ := same
      cases Option.some.inj found
      obtain ⟨u,v,h,lens,diff⟩ := facts.distance _ _ _ _ _ _ link active
      change v = d at diff
      subst v
      cases Option.some.inj (h.symm.trans number)
      cases Option.some.inj (lens.symm.trans length)
      simp [ElementPosition.matchesIndex]
    · contradiction
  · contradiction

theorem RegionSource.indexed {carry pool : Pred C} {bank : Supply C} {i j r cap pos}
    (source : RegionSource args q j r) (each : r.elementAccess = some cap)
    (link : q.links i [] = some (.element j r (unsigned_word D.target) (layout_for D r.element).size pos))
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l) :
    q.live i = true ∧ ∃ v, ∃ input : Bool, l i = some v ∧ ∃ n k,
      (∀ t, pos = some t → t.matchesIndex n k = true) ∧
      IndexedElement D (if input then pool else carry) r v cap n k := by
  obtain ⟨active,input,held⟩ := source.origin anchor
  obtain ⟨live,selected⟩ := anchor.2.1 i [] _ link
  obtain ⟨p,k,n,data,len,lt,value,same⟩ := selected active
  have access := held _ _ data len
  unfold PublishedElements at access
  rw [each] at access
  obtain ⟨ptr,eq,cell⟩ := access k lt
  cases Value.ptr.inj eq
  exact ⟨live,_,input,value,n,k,same,cell⟩

theorem RegionSource.element {carry pool : Pred C} {bank : Supply C} {i j r cap}
    (source : RegionSource args q j r) (each : r.elementAccess = some cap) (unmarked : r.tags = [])
    (link : q.links i [] = some (.element j r (unsigned_word D.target) (layout_for D r.element).size))
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l) :
    q.live i = true ∧ ∃ v, ∃ input : Bool, l i = some v ∧
      PublishedElement D (if input then pool else carry) r v cap := by
  obtain ⟨live,w,input,value,_,_,_,cell⟩ := source.indexed each link anchor
  exact ⟨live,w,input,value,by simpa only [IndexedElement,unmarked,ite_true] using cell⟩

theorem SharedResult.origin {carry pool : Pred C} {bank : Supply C} {i c cap}
    (source : SharedResult F args q i c cap) (ready : Ready F q.live l)
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l) :
    q.live i = true ∧ ∃ v, ∃ input : Bool, l i = some v ∧
      Published D (if input then pool else carry) c v cap := by
  cases source with
  | @element j r _ source each plain unmarked link =>
    simpa only [PublishedElement,plain] using source.element each unmarked link anchor
  | @indexed j r count _ source prefixRule link ty lower pos layout =>
    obtain ⟨live,v,n,input,get,bound,held,data,len⟩ := source.prefix ready anchor link ty lower
    have access := held v n data len
    unfold PublishedElements at access
    rw [prefixRule] at access
    exact ⟨live,v,input,get,access count pos bound layout⟩
  | whole source rule =>
    obtain ⟨live,w,held,get⟩ := source.origin anchor
    change some w = l i at get
    rw [get] at held
    obtain ⟨v,get,cell⟩ := held.1 c _ rule
    exact ⟨live,v,false,get,cell⟩
  | field source rule mem ty =>
    obtain ⟨live,w,held,part⟩ := source.origin anchor
    obtain ⟨v,get,_⟩ := ready i _ ty live
    exact ⟨live,v,false,get,held.2.2.2.1 _ rule _ c _ mem v (part.trans get)⟩

theorem returned_cell {carry pool bank i c cap}
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (cells : Resources D args base slots carry pool) (ready : Ready F q.live l)
    (source : SharedResult F args q i c cap) :
    ∃ p rest, l i = some (.ptr p) ∧ slots (q.backing D args base entryRegs carry pool bank initial) q.filled =
      Referent C D c cap (.ptr (offset_by p 0)) ∗ rest := by
  obtain ⟨_,v,input,get,p,rest,rfl,eq,_⟩ := source.origin ready anchor
  cases input <;> simp only [Bool.false_eq_true,ite_true,ite_false] at eq
  case true =>
    obtain ⟨more,split⟩ := cells.frame (q.backing D args base entryRegs carry pool bank initial) q.filled
    exact ⟨p,rest ∗ more,get,by rw [split,eq,show offset_by p 0 = p by cases p; rfl,sep_assoc]⟩
  obtain ⟨frame,split⟩ := cells.cells.carried (sources := (q.backing D args base entryRegs carry pool bank initial)) q.filled
  refine ⟨p,frame ∗ rest,get,?_⟩
  rw [split,eq,show offset_by p 0 = p by cases p; rfl]
  ac_rfl

/-- Frame a read at a displacement against the same complete
    published referent. No separation or new permission is inferred. -/
theorem ReadBase.locate {carry pool bank i c cap start place off name path ty}
    (source : ReadBase F args q i c cap start)
    (loc : Location F q false place i off name path ty)
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (cells : Resources D args base slots carry pool) (ready : Ready F q.live l) :
    ∃ p rest, Located F l place (offset_by p (start + off)) ty ∧
      slots (q.backing D args base entryRegs carry pool bank initial) q.filled =
        Referent C D c cap (.ptr p) ∗ rest := by
  cases source with
  | direct src =>
    obtain ⟨p,rest,ptr,eq⟩ := returned_cell (initial := initial) anchor cells ready src
    rw [show offset_by p 0 = p by cases p; rfl] at eq
    exact ⟨_,_,by simpa using loc.locate anchor ptr,eq⟩
  | interior link rule =>
    obtain ⟨w,held,ptr,get,_,atBase⟩ := (anchor.2.1 i [] _ link).2
    obtain ⟨_,same,p,rest,rfl,eq,_⟩ := held.1 _ _ rule
    rw [atBase p (Option.some.inj same)] at get
    obtain ⟨frame,split⟩ := cells.cells.carried
      (sources := q.backing D args base entryRegs carry pool bank initial) q.filled
    refine ⟨p,frame ∗ rest,?_,?_⟩
    · simpa [offset_by,Nat.add_assoc] using loc.locate anchor get
    · rw [split,eq]
      ac_rfl

theorem inner_cell {carry pool bank i a d cap t source}
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (h : Resources D args base slots carry pool)
    (link : q.links i [] = some (.captured a d source))
    (rule : args.nested a d = some (cap,t)) :
    ∃ p rest valid, l i = some (.ptr p) ∧ slots (q.backing D args base entryRegs carry pool bank initial) q.filled =
      ReferentAs C D t valid cap (.ptr (offset_by p 0)) ∗ rest ∧
      CellInvariant D args pool a d cap t valid := by
  have origin : published D args base entryRegs carry pool bank (.inr (.inl (a,d))) (l i) := (anchor.2.1 _ [] _ link).2
  obtain ⟨p,rest,valid,read,eq,_,ok⟩ := origin.1 cap t rule
  obtain ⟨more,split⟩ := h.frame (q.backing D args base entryRegs carry pool bank initial) q.filled
  exact ⟨p,rest ∗ more,valid,read,by rw [split,eq,show offset_by p 0 = p by cases p; rfl,sep_assoc],ok⟩

theorem captured_base {carry pool : Pred C} {bank : Supply C} {i a d}
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (link : q.links i [] = some (.captured a d)) (rule : args.nested a d = none) :
    l i = some (.ptr (base d)) := by
  have origin : published D args base entryRegs carry pool bank (.inr (.inl (a,d))) (l i) := (anchor.2.1 _ [] _ link).2
  exact (origin.2 rule).1

theorem view_cell {carry pool bank i a d cell}
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (h : Resources D args base slots carry pool)
    (link : q.links i [] = some (.captured a d))
    (rule : args.nested a d = none) (member : cell ∈ args.views d) :
    ∃ p rest, l i = some (.ptr p) ∧ slots (q.backing D args base entryRegs carry pool bank initial) q.filled =
      ReferentAs C D cell.ty (cell.accept D) (args.cap d) (.ptr (offset_by p cell.offset)) ∗ rest := by
  have origin : published D args base entryRegs carry pool bank (.inr (.inl (a,d))) (l i) := (anchor.2.1 _ [] _ link).2
  obtain ⟨p,rest,read,eq,_⟩ := (origin.2 rule).2 cell member
  obtain ⟨more,split⟩ := h.frame (q.backing D args base entryRegs carry pool bank initial) q.filled
  exact ⟨p,rest ∗ more,read,by rw [split,eq,sep_assoc]⟩

theorem Publication.refinedCell {carry pool bank i id trail ty cap cell}
    (src : Publication q i id trail) (typed : local_type F i = some ty)
    (rule : args.returns ⟨id,[]⟩ = .refined cell cap trail)
    (ready : Ready F q.live l)
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (cells : Resources D args base slots carry pool) :
    ∃ p rest, l i = some (.ptr p) ∧
      slots (q.backing D args base entryRegs carry pool bank initial) q.filled =
        ReferentAs C D cell.ty (cell.accept D) cap (.ptr (offset_by p cell.offset)) ∗ rest := by
  obtain ⟨live,w,held,atBase⟩ := src.origin anchor
  obtain ⟨v,read,_⟩ := ready _ _ typed live
  obtain ⟨p,ptr,cell,mem,_,rest,eq⟩ := held.2.2.2.2.2.2.1 _ _ _ _ rule v (atBase.trans read)
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨frame,split⟩ := cells.cells.carried
    (sources := q.backing D args base entryRegs carry pool bank initial) q.filled
  exact ⟨p,frame ∗ rest,read.trans (congrArg some ptr),by rw [split,eq]; ac_rfl⟩

theorem ViewSource.locate {carry pool bank name path place cell cap}
    (source : ViewSource F args q place name path cell cap) (ready : Ready F q.live l)
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (cells : Resources D args base slots carry pool) :
    ∃ p rest, Located F l place p cell.ty ∧
      slots (q.backing D args base entryRegs carry pool bank initial) q.filled =
        ReferentAs C D cell.ty (cell.accept D) cap (.ptr p) ∗ rest := by
  cases source with
  | holder link rule mem loc =>
    obtain ⟨p,rest,ptr,eq⟩ := view_cell (initial := initial) anchor cells link rule mem
    exact ⟨_,rest,loc.locate anchor ptr,eq⟩
  | result fromCall ty rule loc =>
    obtain ⟨p,rest,ptr,eq⟩ := fromCall.refinedCell (initial := initial) ty rule ready anchor cells
    exact ⟨_,rest,loc.locate anchor ptr,eq⟩

theorem view_valid {cell : CellView} (base : Local → Pointer) (v : Value)
    (ok : cell.accept D v) : HoldsValue D base (.tags cell.tags) cell.ty v :=
  ⟨ok.1,fun t mem => hasTag_iff.mpr (ok.2.2.1 t mem)⟩

theorem GraphSource.origin {carry pool : Pred C} {bank : Supply C} {i key origin choices}
    (src : GraphSource F args q i key origin)
    (lookup : args.readGraph.lookup key = some choices)
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (cells : Resources D args base slots carry pool) (ready : Ready F q.live l) :
    q.live i = true ∧ ∃ v, l i = some v ∧ ReadGraph.Holds args.readGraph D pool key none v := by
  cases src with
  | input link rule root =>
    exact ⟨(anchor.2.1 _ [] _ link).1,_,captured_base anchor link rule,
      cells.nested.2.2 _ root (by simp [lookup])⟩
  | child link => exact anchor.2.1 _ [] _ link
  | result src ty rule =>
    obtain ⟨live,w,held,atBase⟩ := src.origin anchor
    obtain ⟨v,read,_⟩ := ready _ _ ty live
    obtain ⟨rel,closed,hit,_⟩ := held.2.2.2.2.2.2.2.2.1 _ _ rule v (atBase.trans read)
    refine ⟨live,v,read,rel,?_,hit,by simp⟩
    obtain ⟨frame,split⟩ := cells.carried
    intro k a h
    obtain ⟨cell,mem,p,rest,valid,ptr,extent,eq,ok⟩ := closed _ _ h
    exact ⟨cell,mem,p,rest ∗ frame,valid,ptr,extent,by rw [split,eq,sep_assoc],ok⟩

theorem GraphView.holds {carry pool : Pred C} {bank : Supply C} {i cell}
    (view : GraphView F args q i cell)
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (cells : Resources D args base slots carry pool) (ready : Ready F q.live l) :
    ∃ key v, l i = some v ∧ ReadGraph.Holds args.readGraph D pool key (some cell) v := by
  cases view with
  | selected link => exact ⟨_,(anchor.2.1 _ [] _ link).2⟩
  | unique src lookup =>
    obtain ⟨_,v,get,rel,closed,hit,_⟩ := src.origin lookup anchor cells ready
    obtain ⟨c,mem,ok⟩ := closed _ _ hit
    have eq : c = cell := by simpa [lookup] using mem
    subst c
    exact ⟨_,v,get,rel,closed,hit,by rintro _ h; cases h; exact ⟨mem,ok⟩⟩

theorem readGraphCell {pool : Pred C} {i key cell}
    (view : ∃ v, l i = some v ∧ ReadGraph.Holds args.readGraph D pool key (some cell) v) :
    ∃ p rest valid, l i = some (.ptr p) ∧ Extent D cell.ty p ∧
      pool = ReferentAs C D cell.ty valid false (.ptr p) ∗ rest ∧
      ∀ w, valid w → cell.view.accept D w ∧ ∀ edge ∈ cell.edges, ∃ v,
        follow (some w) edge.1 = some v ∧ ReadGraph.Holds args.readGraph D pool edge.2 none v := by
  obtain ⟨v,get,rel,closed,_,selected⟩ := view
  obtain ⟨p,rest,valid,rfl,extent,eq,ok⟩ := (selected cell rfl).2
  refine ⟨p,rest,valid,get,extent,eq,?_⟩
  intro w hw
  refine ⟨(ok w hw).1,?_⟩
  intro edge mem
  obtain ⟨v,read,hit⟩ := (ok w hw).2 edge mem
  exact ⟨v,read,rel,closed,hit,by simp⟩

theorem graphCell {carry pool : Pred C} {bank : Supply C} {i key cell origin}
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (link : q.links i [] = some (.graph key (some cell) origin)) :
    ∃ p rest valid, l i = some (.ptr p) ∧ Extent D cell.ty p ∧
      pool = ReferentAs C D cell.ty valid false (.ptr p) ∗ rest ∧
      ∀ w, valid w → cell.view.accept D w ∧ ∀ edge ∈ cell.edges, ∃ v,
        follow (some w) edge.1 = some v ∧ ReadGraph.Holds args.readGraph D pool edge.2 none v := by
  exact readGraphCell (args := args) (anchor.2.1 _ [] _ link).2

theorem inspectedLinks_cases (q : State) (y : Local) (origin : Option (Local × Local × Borrow.Places.Path)) :
    q.inspectedLinks y origin = erasedLink origin ∨
    (∃ key selected old src, q.links y [] = some (.graph key selected old) ∧
      q.inspectedLinks y origin = (fun | [] => some (.graph key selected (some src)) | _ => none)) ∨
    (∃ id trail home owner, q.links y [] = some (.projected id trail) ∧
      q.inspectedLinks y origin = (fun | [] => some (.stored id trail home owner) | _ => none)) ∨
    ∃ a d old src, q.links y [] = some (.captured a d old) ∧
      q.inspectedLinks y origin = captureLink a d (some src) := by
  cases origin with
  | none => exact .inl rfl
  | some src =>
    unfold State.inspectedLinks
    cases q.links y [] with
    | none => exact .inl rfl
    | some link =>
      cases link <;> first | exact .inl rfl | exact .inr (.inl ⟨_,_,_,src,rfl,rfl⟩) | skip
      case projected => exact .inr (.inr (.inl ⟨_,_,src.1,src.2,rfl,rfl⟩))
      dsimp only
      split <;> split <;> first | exact .inl rfl | exact .inr (.inr (.inr ⟨_,_,_,src,rfl,rfl⟩))

theorem protected_result {carry pool bank i cell cap source}
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (cells : Resources D args base slots carry pool)
    (link : q.links i [] = some (.protectedResult cell cap source)) :
    ∃ p rest, l i = some (.ptr p) ∧
      slots (q.backing D args base entryRegs carry pool bank initial) q.filled =
        ReferentAs C D cell.ty (cell.accept D) cap (.ptr (offset_by p cell.offset)) ∗ rest := by
  obtain ⟨_,p,rest,ptr,_,eq⟩ := anchor.2.1 _ [] _ link
  obtain ⟨frame,split⟩ := cells.cells.carried
    (sources := q.backing D args base entryRegs carry pool bank initial) q.filled
  exact ⟨p,frame ∗ rest,ptr,by rw [split,eq]; ac_rfl⟩

theorem UpdateBase.locate {carry pool bank i start parent o valid}
    (source : UpdateBase F args q i start parent o valid) (ready : Ready F q.live l)
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (cells : Resources D args base slots carry pool) :
    ∃ p rest, l i = some (.ptr p) ∧
      slots (q.backing D args base entryRegs carry pool bank initial) q.filled =
        ReferentAs C D parent valid true (.ptr (offset_by p start)) ∗ rest ∧
      (∀ v, valid v → HoldsValue D base o parent v) := by
  cases source with
  | plain access =>
    obtain ⟨p,rest,ptr,eq⟩ := returned_cell (initial := initial) anchor cells ready access
    exact ⟨p,rest,ptr,eq,fun _ h => ⟨h,trivial⟩⟩
  | holder link rule member cap =>
    obtain ⟨p,rest,ptr,eq⟩ := view_cell (initial := initial) anchor cells link rule member
    rw [cap] at eq
    exact ⟨p,rest,ptr,eq,fun _ h => ⟨h.1,h⟩⟩
  | selected link =>
    obtain ⟨p,rest,ptr,eq⟩ := protected_result (initial := initial) anchor cells link
    exact ⟨p,rest,ptr,eq,fun _ h => ⟨h.1,h⟩⟩

theorem view_address {p : Pointer} {start off c place}
    (loc : Located F l place (offset_by p (start + off)) c) :
    Located F l place (offset_by (offset_by p start) off) c := by
  simpa [offset_by,Nat.add_assoc] using loc

theorem active_payload {carry pool : Pred C} {g : VariantCell} {x : VariantPayload} {s : Sources}
    {u : Local → Bool} (cells : Resources D args base slots carry pool)
    (mem : g ∈ args.variants) (member : x ∈ g.payloads) (active : u x.key = true) :
    ∃ rest, slots s u = payloadCell C D (base g.holder) x true (s x.key) ∗ rest ∧
      ∀ o, slots (replace s x.key o) u = payloadCell C D (base g.holder) x true o ∗ rest := by
  obtain ⟨rest,keys,eq,after⟩ := (cells.guards g mem).2 s u
  obtain ⟨others,focus⟩ := variantShare_active (C := C) (D := D) (base := base) (s := s) keys member active
  rw [focus s (fun _ _ => rfl),sep_assoc] at eq
  refine ⟨_,eq,?_⟩
  intro o
  have same (i) (ne : i ≠ x.key) : s i = replace s x.key o i := by simp [replace,ne]
  rw [after _ _ (fun i h => ⟨same i fun e => h (e.symm ▸ List.mem_map_of_mem member),rfl⟩),
    focus _ same,sep_assoc]
  simp [replace]

theorem payload_accepted (base : Local → Pointer) {field : VariantPayload} {ctx}
    (h : payloadValid D field true (q.memory.realize ctx field.key) v) :
    (q.payloadView field).accept D v := by
  refine ⟨h.1.1,h.1.2.1,?_,h.1.2.2.2⟩
  intro t mem
  rcases List.mem_cons.mp mem with rfl | seen
  · exact h.1.2.2.1 _ (List.mem_singleton.mpr rfl)
  · exact hasTag_iff.mp (Origin.observed (HomeOrigins.forget (h.2 base)) _ seen)

theorem SavedSite.focus {carry pool bank a parent place off i path c src ctx}
    (site : SavedSite F args homes q false a parent place off i path c src)
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (inv : Installed D base homes slots l)
    (cells : Resources D args base slots carry pool) :
    ∃ p, Located F l place (offset_by p off) c ∧
      Observable D base slots q.memory ctx q.filled a parent src p := by
  cases site with
  | @home _ a _ _ _ _ _ _ mem filled loc =>
    obtain ⟨p,addr,_,home⟩ := inv _ _ _ mem
    obtain ⟨rest,eq,after⟩ := home (q.memory.realize ctx) q.filled
    have unchanged : Transfers.set q.filled a = q.filled := by
      funext j
      by_cases e : j = a <;> simp [Transfers.set,e,filled]
    rw [unchanged] at after
    rw [filled] at eq
    refine ⟨p,loc.locate anchor addr,fun o => HoldsValue D base o _,?_,
      fun _ h => ⟨h.1,HomeOrigins.forget h.2,h.2⟩,?_⟩
    · rw [eq]
      rintro view r ⟨l,r,j,⟨bytes,⟨aligned,wf,decoded⟩,owned⟩,other⟩
      refine ⟨bytes,rest,aligned,decoded,⟨l,r,j,owned,other⟩,?_⟩
      intro o dec
      rw [after]
      rintro _ _ ⟨x,y,h,hx,hy⟩
      exact ⟨x,y,h,⟨bytes,⟨aligned,wf,dec⟩,hx⟩,hy⟩
    rintro _ _ _ ⟨typed,prior⟩ seen
    rw [q.memory.valid] at prior
    exact ⟨typed,SlotOrigin.observe_valid prior seen⟩
  | @guarded _ _ _ _ _ _ _ g x link rule mem member _ active loc =>
    obtain ⟨rest,eq,after⟩ := active_payload (s := q.memory.realize ctx) cells mem member active
    refine ⟨_,view_address (loc.locate anchor (captured_base anchor link rule)),
      payloadValid D x true,?_,?_,?_⟩
    · rw [eq]
      rintro view r ⟨l,r,j,⟨p,q,bytes,⟨same,aligned,decoded⟩,owned⟩,other⟩
      cases same
      refine ⟨bytes,rest,aligned,decoded,⟨l,r,j,owned,other⟩,?_⟩
      intro o dec
      rw [after]
      rintro _ _ ⟨x,y,h,hx,hy⟩
      exact ⟨x,y,h,⟨_,q,bytes,⟨rfl,aligned,dec⟩,hx⟩,hy⟩
    · exact fun v h => ⟨h.1.1,(view_valid base v (payload_accepted base h)).2,h.2 base⟩
    · intro v trail k old seen
      refine ⟨old.1,fun b => ?_⟩
      have prior := old.2 b
      rw [q.memory.valid] at prior
      exact SlotOrigin.observe_valid prior seen

theorem RegionView.cell_subset {r : RegionView} {n k pos v}
    (same : ∀ t, pos = some t → ElementPosition.matchesIndex n k t = true)
    (valid : (r.cell (ElementPosition.matchesIndex n k)).accept D v) :
    (r.cell fun t => decide (pos = some t)).accept D v := by
  refine ⟨valid.1,valid.2.1,?_,valid.2.2.2⟩
  intro mark mem
  apply valid.2.2.1
  obtain ⟨⟨p,tag⟩,inside,eq⟩ := List.mem_filterMap.mp mem
  by_cases chosen : pos = some p
  · exact List.mem_filterMap.mpr ⟨(p,tag),inside,by simpa [chosen,same p chosen] using eq⟩
  · simp [chosen] at eq

/-- Select the protected interval once for both value and tag reads.
    The view remains framed with the same permission and tag. -/
theorem ProtectedView.locate {carry pool bank place name path c cell off}
    (source : ProtectedView F args q place name path c cell off)
    (ready : Ready F q.live l)
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (cells : Resources D args base slots carry pool) :
    ∃ p cap rest valid, Located F l place (offset_by p off) c ∧
      slots (q.backing D args base entryRegs carry pool bank initial) q.filled =
        ReferentAs C D cell.ty valid cap (.ptr p) ∗ rest ∧
      (∀ v, valid v → cell.accept D v) := by
  cases source with
  | whole link rule loc =>
    obtain ⟨p,rest,valid,ptr,eq,ok⟩ := inner_cell (initial := initial) anchor cells link rule
    rw [show offset_by p 0 = p by cases p; rfl] at eq
    exact ⟨p,_,rest,valid,loc.locate anchor ptr,eq,ok.read⟩
  | field link rule mem loc =>
    obtain ⟨p,rest,ptr,eq⟩ := view_cell (initial := initial) anchor cells link rule mem
    exact ⟨_,_,rest,_,view_address (loc.locate anchor ptr),eq,fun _ h => h⟩
  | graph link loc =>
    obtain ⟨p,rest,valid,ptr,_,eq,ok⟩ := graphCell anchor link
    obtain ⟨more,split⟩ := cells.frame (q.backing D args base entryRegs carry pool bank initial) q.filled
    exact ⟨p,false,rest ∗ more,valid,loc.locate anchor ptr,by rw [split,eq,sep_assoc]; rfl,
      fun v h => (ok v h).1⟩
  | publication pub ty rule loc =>
    obtain ⟨p,rest,ptr,eq⟩ := pub.refinedCell (initial := initial) ty rule ready anchor cells
    exact ⟨_,_,rest,_,view_address (loc.locate anchor ptr),eq,fun _ h => h⟩
  | protectedResult link loc =>
    obtain ⟨p,rest,ptr,eq⟩ := protected_result (initial := initial) anchor cells link
    exact ⟨_,_,rest,_,view_address (loc.locate anchor ptr),eq,fun _ h => h⟩
  | @indexed _ _ _ _ _ _ _ _ r source each marked link loc =>
    obtain ⟨_,w,input,get,n,k,same,cell⟩ := source.indexed each link anchor
    simp only [IndexedElement,marked,ite_false] at cell
    obtain ⟨_,_,p,more,rfl,eq,_⟩ := cell
    have frame : ∃ rest, slots (q.backing D args base entryRegs carry pool bank initial) q.filled =
        (if input then pool else carry) ∗ rest := by
      cases input
      · obtain ⟨rest,split⟩ := cells.cells.carried
          (sources := q.backing D args base entryRegs carry pool bank initial) q.filled
        exact ⟨rest,by rw [split,sep_comm]; rfl⟩
      · exact cells.frame _ _
    obtain ⟨rest,split⟩ := frame
    rw [eq,sep_assoc] at split
    exact ⟨_,_,_,_,loc.locate anchor get,split,fun _ h => RegionView.cell_subset same h⟩
  | @guarded _ _ _ _ _ _ _ g x link rule mem member _ active loc =>
    have ptr := captured_base anchor link rule
    obtain ⟨_,eq,_⟩ := active_payload (s := q.backing D args base entryRegs carry pool bank initial)
      (u := q.filled) cells mem member active
    exact ⟨_,true,_,_,view_address (loc.locate anchor ptr),eq,fun _ h => payload_accepted base h⟩

private theorem framePublished {carry pool : Pred C} {c w cap}
    (larger : ∃ rest, pool = carry ∗ rest) (h : Published D carry c w cap) :
    Published D pool c w cap := by
  obtain ⟨rest,rfl⟩ := larger
  obtain ⟨p,more,rfl,eq,extent⟩ := h
  exact ⟨p,more ∗ rest,rfl,by rw [eq,sep_assoc],extent⟩

theorem framePointer {carry pool : Pred C} {t v cap}
    (larger : ∃ rest, pool = carry ∗ rest) (h : PublishedPointer D carry t v cap) :
    PublishedPointer D pool t v cap := by
  obtain ⟨p,more,rfl,bound,valid,eq,ok⟩ := h
  obtain ⟨rest,split⟩ := larger
  refine ⟨p,more ∗ rest,rfl,bound,valid,by rw [split,eq,sep_assoc],?_⟩
  exact fun w hw => ⟨(ok w hw).1,framePublished ⟨rest,split⟩ (ok w hw).2⟩

theorem SlotObject.origin {carry pool : Pred C} {bank : Supply C} {i parent fields}
    (source : SlotObject F args q i parent fields) (ready : Ready F q.live l)
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l) :
    ∃ v, l i = some v ∧ PublishedSlots D carry parent fields v := by
  cases source with
  | result link ty rule =>
    obtain ⟨live,_,held,part⟩ := link.origin anchor
    obtain ⟨w,get,_⟩ := ready i _ ty live
    exact ⟨w,get,held.2.2.2.2.2.2.2.2.2 _ _ _ rule w (part.trans get)⟩

theorem PublishedTarget.origin {carry pool : Pred C} {bank : Supply C} {i t cap}
    (source : PublishedTarget F args q i t cap) (ready : Ready F q.live l)
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l) :
    ∃ v, l i = some v ∧ Published D carry t v cap := by
  induction source with
  | whole link rule =>
    obtain ⟨_,_,held,part⟩ := link.origin anchor
    obtain ⟨v,get,h⟩ := held.1 _ _ rule
    exact ⟨v,part.symm.trans get,h⟩
  | field link ty rule mem =>
    obtain ⟨live,_,held,part⟩ := link.origin anchor
    obtain ⟨v,get,_⟩ := ready _ _ ty live
    exact ⟨v,get,held.2.2.2.1 _ rule _ _ _ mem v (part.trans get)⟩
  | address link zero _ ih =>
    obtain ⟨v,get,valid⟩ := ih
    obtain ⟨p,rest,rfl,hold⟩ := valid
    obtain ⟨_,r,ptr,_,eq⟩ := anchor.2.1 _ [] _ (State.address_link link)
    rw [eq _ get,zero,show offset_by p 0 = p by cases p; rfl] at ptr
    exact ⟨_,ptr,p,rest,rfl,hold⟩

theorem PointerSlot.origin {carry pool : Pred C} {bank : Supply C} {i t cap off full}
    (source : PointerSlot F args q i t cap off full) (ready : Ready F q.live l)
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (larger : ∃ rest, pool = carry ∗ rest) :
    ∃ p valid rest, l i = some (.ptr p) ∧
      pool = ReferentAs C D (.scalar .non_null) valid full (.ptr (offset_by p off)) ∗ rest ∧
      ∀ v, valid v → HasType D (.scalar .non_null) v ∧ Published D pool t v cap := by
  have shared : (∃ v, l i = some v ∧ PublishedPointer D pool t v cap) →
      ∃ p valid rest, l i = some (.ptr p) ∧
        pool = ReferentAs C D (.scalar .non_null) valid false (.ptr (offset_by p 0)) ∗ rest ∧
        ∀ v, valid v → HasType D (.scalar .non_null) v ∧ Published D pool t v cap := by
    rintro ⟨_,get,p,rest,rfl,_,valid,eq,ok⟩
    exact ⟨p,valid,rest,get,by rw [show offset_by p 0 = p by cases p; rfl,eq],ok⟩
  cases source with
  | field obj mem =>
    obtain ⟨_,get,p,rfl,_,slots⟩ := obj.origin ready anchor
    obtain ⟨rest,eq⟩ := slots _ _ _ mem
    obtain ⟨more,split⟩ := larger
    refine ⟨p,fun w => HasType D (.scalar .non_null) w ∧ Published D carry t w cap,rest ∗ more,get,?_,?_⟩
    · exact split.trans ((congrArg (· ∗ more) eq).trans (sep_assoc _ _ _))
    · exact fun w h => ⟨h.1,framePublished ⟨more,split⟩ h.2⟩
  | direct link ty rule =>
    obtain ⟨live,_,held,part⟩ := link.origin anchor
    obtain ⟨w,get,_⟩ := ready i _ ty live
    exact shared ⟨w,get,framePointer larger (held.2.2.2.2.2.2.2.1 _ _ _ _ rule w (part.trans get))⟩
  | element source each target unmarked link =>
    obtain ⟨_,w,input,get,cell⟩ := source.element each unmarked link anchor
    simp only [PublishedElement,target] at cell
    refine shared ⟨w,get,?_⟩
    cases input
    · exact framePointer larger cell.2.2
    · exact cell.2.2

/-- The carrier is part of the fixed holder pool. Framing the pointer
    preserves every element permission and every valid prefix. -/
private theorem frameRegion {carry pool : Pred C} {r value}
    (larger : ∃ rest, pool = carry ∗ rest) (h : PublishedRegion D carry r value) :
    PublishedRegion D pool r value := by
  intro w n data len
  specialize h w n data len
  unfold PublishedElements at h ⊢
  cases cap : r.elementAccess <;> rw [cap] at h
  · intro m pos le layout
    exact framePublished larger (h m pos le layout)
  · intro j lt
    obtain ⟨p,eq,read⟩ := h j lt
    refine ⟨p,eq,?_⟩
    unfold IndexedElement at read ⊢
    by_cases empty : r.tags = []
    · simp only [empty,ite_true] at read ⊢
      unfold PublishedElement at read ⊢
      cases step : r.referent <;> rw [step] at read
      · exact framePublished larger read
      · exact ⟨read.1,read.2.1,framePointer larger read.2.2⟩
    · simp only [empty,ite_false] at read ⊢
      obtain ⟨cap,plain,ptr,more,same,split,bound⟩ := read
      obtain ⟨rest,eq⟩ := larger
      exact ⟨cap,plain,ptr,more ∗ rest,same,by rw [eq,split,sep_assoc],bound⟩

/-- Assemble the same protected region from a returned data pointer
    and a proved count. Only the non-exact publication is installed.
    No equality with an incoming register is asserted. -/
theorem Anchored.assembleRegion {carry pool : Pred C} {bank : Supply C} {x a id count r}
    (h : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (larger : ∃ rest, pool = carry ∗ rest)
    (view : AssembledRegion D args q x a id count r) :
    Anchored (published D args base entryRegs carry pool bank) args homes
      (q.record x [] (.parameter a)) base l := by
  obtain ⟨live,w,pub,ptr⟩ := view.source.originAt h
  have len : follow (l x) r.length = some (.int (unsigned_word D.target) (.pos count)) :=
    (h.2.1 x r.length _ view.size).2
  refine h.fact (i := x) (path := []) (link := .parameter a) live ⟨?_,by simp⟩
  intro v mem
  cases view.views v mem
  apply frameRegion larger
  intro data n get size
  cases Option.some.inj (len.symm.trans size)
  exact pub.2.2.2.2.1 r (some count) view.contract data (ptr.trans get)

private theorem headerFacts {carry pool : Pred C} {bank : Supply C} {v : Value} {h : HeaderView}
    (region : ∀ r, (h.publication,r) ∈ args.regions → PublishedRegion D pool r (some v))
    (length : ∃ n, h.bound.contains n ∧
      follow (some v) h.length = some (.int (unsigned_word D.target) (.pos n))) :
    ∀ trail ref, headerLinks D h trail = some ref →
      Means (published D args base entryRegs carry pool bank) homes q.live l (follow (some v) trail) ref := by
  intro trail ref hit
  unfold headerLinks at hit
  split at hit
  · next empty =>
      subst trail
      cases Option.some.inj hit
      exact ⟨region,by simp⟩
  split at hit
  · next same =>
      subst trail
      cases Option.some.inj hit
      obtain ⟨n,within,get⟩ := length
      cases bound : h.bound with
      | exact k =>
        rw [bound] at within
        change n = k at within
        subst n
        exact get
      | atLeast k =>
        rw [bound] at within
        exact ⟨n,within,get⟩
  · contradiction

/-- A protected pointer can be read at either pointer type. Both
    decoders read the same address and provenance. The invariant rules
    out exactly the extra address accepted by the raw decoder. -/
private theorem pointerDecode (D : Declarations) (xs : Bytes) {v : Value}
    (typed : HasType D (.scalar .non_null) v) :
    (pointer_layout D.target 1).decode xs = some v ↔
    (pointer_layout D.target 0).decode xs = some v := by
  cases h : read_number D.target.endianness (word_bytes D.target) xs with
  | none => simp [pointer_layout,h,Language.bind]
  | some n =>
    cases n with
    | succ n => simp [pointer_layout,h,Language.bind,only_if,leb]
    | zero =>
      simp [pointer_layout,h,Language.bind,only_if,leb]
      intro eq
      subst v
      obtain ⟨_,_,encoded⟩ := typed
      contradiction

theorem protectedPointerSlot (D : Declarations) (cap : Bool) (val : Value) (accept : Value → Prop)
    (t : Concrete) (ptr : t = .scalar .non_null ∨ t = .scalar .raw_pointer) :
    ReferentAs C D (.scalar .non_null)
      (fun v => HasType D (.scalar .non_null) v ∧ accept v) cap val =
    ReferentAs C D t (fun v => HasType D (.scalar .non_null) v ∧ accept v) cap val := by
  rcases ptr with rfl | rfl
  · rfl
  have eq (bs : Bytes) :
      DecodesAs D (.scalar .non_null) (fun v => HasType D (.scalar .non_null) v ∧ accept v) bs =
      DecodesAs D (.scalar .raw_pointer) (fun v => HasType D (.scalar .non_null) v ∧ accept v) bs := by
    apply propext
    constructor
    · rintro ⟨v,h,typed,hit⟩
      exact ⟨v,(pointerDecode D _ typed).mp h,typed,hit⟩
    · rintro ⟨v,h,typed,hit⟩
      exact ⟨v,(pointerDecode D _ typed).mpr h,typed,hit⟩
  unfold ReferentAs
  simp only [eq]
  rfl

private theorem capturePublished {pool : Pred C} {a key t access w}
    (fresh : a ∉ args.roots ∨ access = true)
    (lookup : args.nested a key = some (access,t))
    (pub : Published D pool t w access) : CapturedCell D args base pool a key (some w) := by
  obtain ⟨ptr,frame,atPtr,share,extent⟩ := pub
  refine ⟨?_,by simp [lookup]⟩
  intro cap ty mem
  cases Option.some.inj (lookup.symm.trans mem)
  refine ⟨ptr,frame,HasType D t,congrArg some atPtr,share,extent,?_,?_,?_⟩
  · intro v hv
    rcases fresh with fresh | full
    · simpa [RegisterTypes.nestedView,fresh,CellView.plain_accept] using hv
    · simpa [RegisterTypes.nestedView,full,CellView.plain_accept] using hv
  · intro full
    simp [RegisterTypes.nestedView,full,CellView.plain_accept]
  · intro root shared
    rcases fresh with fresh | full
    · exact (fresh root).elim
    · exact (Bool.noConfusion (full.symm.trans shared))

private theorem HeaderField.sound {carry pool : Pred C} {bank : Supply C} {h t v c w trail path ref}
    (field : HeaderField D args h c trail path ref)
    (ok : h.accept D args pool t v) (typed : HasType D c w)
    (same : ∀ p, follow (some v) (trail ++ p) = follow (some w) p) :
    Means (published D args base entryRegs carry pool bank) homes q.live l
      (follow (some w) path) ref := by
  obtain ⟨_,regions,n,bound,len⟩ := ok
  cases field with
  | length eq =>
    rw [eq,same] at len
    cases size : h.bound with
    | exact m =>
      rw [size] at bound
      change n = m at bound
      subst n
      exact len
    | atLeast m =>
      rw [size] at bound
      exact ⟨n,bound,len⟩
  | @data r cap off ty member size data pos each plain tags fresh lookup part =>
    obtain ⟨u,_,hit,_⟩ := part base w typed trivial
    have get : follow (some w) path = some u := by
      simpa only [List.append_nil,follow] using hit []
    have held := regions r member u n (by rw [data,same,get]) (by rw [size,len])
    simp only [PublishedElements,each] at held
    obtain ⟨ptr,rfl,cell⟩ := held 0 (Nat.lt_of_lt_of_le pos (Distance.bound bound))
    rw [get]
    apply capturePublished (.inl fresh) lookup
    simpa [IndexedElement,tags,PublishedElement,plain,offset_by] using cell

/-- Every published fact is about the value decoded from this very
    share. The proof restores the complete pool before continuing. -/
theorem ProtectedRead.locate {carry pool bank place name path c refs}
    (source : ProtectedRead F args q place name path c refs)
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (cells : Resources D args base slots carry pool) (ready : Ready F q.live l) :
    ∃ p valid, Located F l place p c ∧
      Read.Exposes D c valid p (slots (q.backing D args base entryRegs carry pool bank initial) q.filled) ∧
      (∀ v, valid v → HasType D c v) ∧
      ∀ v, valid v → ∀ trail ref, refs trail = some ref →
        Means (published D args base entryRegs carry pool bank) homes q.live l (follow (some v) trail) ref := by
  cases source with
  | @observed _ _ _ _ off trail fact cell source part mem =>
    obtain ⟨p,cap,rest,valid,loc,eq,read⟩ := source.locate (initial := initial) ready anchor cells
    refine ⟨_,fun v => HasType D c v ∧ fact.accept v,loc,?_,fun _ h => h.1,?_⟩
    · rw [eq]
      apply PartOf.exposeWith
      intro w hw
      have accepted := read w hw
      obtain ⟨v,typed,same,atField⟩ := part base w accepted.1 (view_valid base w accepted).2
      obtain ⟨v',found,known⟩ := accepted.2.2.2 _ mem
      have get : follow (some w) trail = some v := by
        simpa only [List.append_nil,follow] using same []
      cases Option.some.inj (get.symm.trans found)
      refine ⟨_,_,atField,⟨accepted.1,rfl⟩,?_⟩
      intro y h
      have : y = v := h.2
      exact this.symm ▸ And.intro typed known
    rintro v ⟨_,hit⟩ (_ | ⟨b,path⟩) ref found
    · cases Option.some.inj found
      cases fact with
      | exactValue w => exact congrArg some hit
      | atMost k n =>
        obtain ⟨m,h,rfl⟩ := hit
        exact ⟨m,h,rfl⟩
      | functions ids => exact hit
      | nonzero =>
        obtain ⟨p,rfl,h⟩ := hit
        exact ⟨p,rfl,h⟩
    · contradiction
  | @graph i _ off _ _ trail child _ cell view loc _ part edge =>
    obtain ⟨_,held⟩ := view.holds anchor cells ready
    obtain ⟨p,rest,valid,ptr,_,eq,ok⟩ := readGraphCell (args := args) held
    obtain ⟨more,split⟩ := cells.frame (q.backing D args base entryRegs carry pool bank initial) q.filled
    refine ⟨_,fun v => HasType D c v ∧
      ReadGraph.Holds args.readGraph D pool child none v,loc.locate anchor ptr,?_,fun _ h => h.1,?_⟩
    · rw [split.trans (congrArg (· ∗ more) eq),sep_assoc]
      apply PartOf.exposeWith
      intro w hw
      obtain ⟨accepted,edges⟩ := ok w hw
      obtain ⟨v,typed,same,atField⟩ := part base w accepted.1 (view_valid base w accepted).2
      obtain ⟨v',read,hit⟩ := edges _ edge
      have get : follow (some w) trail = some v := by
        simpa only [List.append_nil,follow] using same []
      cases Option.some.inj (get.symm.trans read)
      refine ⟨_,_,atField,⟨accepted.1,rfl⟩,?_⟩
      intro y h
      have : y = v := h.2
      exact this.symm ▸ And.intro typed hit
    rintro v ⟨_,hit⟩ (_ | ⟨b,path⟩) ref found
    · cases Option.some.inj found
      exact ⟨v,rfl,hit⟩
    · contradiction
  | @reference i _ _ _ key t a access off full source fresh lookup loc =>
    obtain ⟨p,valid,rest,get,eq,ok⟩ := source.origin ready anchor cells.carried
    obtain ⟨more,split⟩ := cells.frame (q.backing D args base entryRegs carry pool bank initial) q.filled
    refine ⟨_,valid,loc.locate anchor get,Read.exposes (exclusive := full) (carry := rest ∗ more) ?_,
      fun w h => (ok w h).1,?_⟩
    · rw [split,eq,sep_assoc]
    rintro w hw (_ | ⟨b,path⟩) ref found
    · cases Option.some.inj found
      exact capturePublished fresh lookup (ok w hw).2
    · contradiction
  | @pointer a r _ off j d _ _ t origin root loc rule ptr =>
    obtain ⟨accept,rest,slot,held,_⟩ := cells.nested.1 r root off j d rule
    rw [protectedPointerSlot D _ _ _ _ ptr] at slot
    obtain ⟨more,split⟩ := cells.frame (q.backing D args base entryRegs carry pool bank initial) q.filled
    refine ⟨_,fun v => HasType D (.scalar .non_null) v ∧ accept v,
      loc.locate anchor (origin.address root anchor),
      Read.exposes (exclusive := args.cap r) (carry := rest ∗ more) (by rw [split,slot,sep_assoc]),?_,?_⟩
    · intro v h
      rcases ptr with rfl | rfl
      · exact h.1
      · exact eraseNonNull h.1
    rintro v ⟨typed,hit⟩ (_ | ⟨b,path⟩) ref found
    · cases Option.some.inj found
      exact held v typed hit
    · contradiction
  | @fixed i _ _ _ k cell origin root readOnly lookup loc =>
    have present := cells.nested.2.1 _ _ lookup
    obtain ⟨typed,regions,rest,split⟩ := present.choose_spec
    obtain ⟨more,eq⟩ := cells.frame (q.backing D args base entryRegs carry pool bank initial) q.filled
    refine ⟨_,(fun w => w = present.choose),loc.locate anchor (origin.address root anchor),
      Read.exposes (exclusive := false) (carry := rest ∗ more) (by
        rw [eq,← sep_assoc]
        exact congrArg (· ∗ more) split),?_,?_⟩
    · exact fun _ hit => hit.symm ▸ typed
    rintro _ rfl (_ | ⟨b,path⟩) ref found
    · cases Option.some.inj found
      refine ⟨regions,fun _ => ?_⟩
      simp [entryValue,lookup,present,follow]
    · contradiction
  | @projection i a d _ _ _ _ t h off _ trail suffix ref link root rule found loc part field =>
    obtain ⟨p,rest,valid,ptr,eq,ok⟩ := inner_cell (initial := initial) anchor cells link rule
    let known := fun w => Means (published D args base entryRegs carry pool bank) homes q.live l
      (follow (some w) suffix) ref
    refine ⟨_,fun w => HasType D c w ∧ known w,loc.locate anchor ptr,?_,fun _ h => h.1,?_⟩
    · rw [eq,show offset_by p 0 = p by cases p; rfl]
      apply PartOf.exposeWith
      intro v hv
      have header := ok.region root rfl _ found v hv
      obtain ⟨w,typed,same,atField⟩ := part base v header.1 trivial
      refine ⟨_,_,atField,⟨header.1,rfl⟩,?_⟩
      intro y hy
      have : y = w := hy.2
      subst y
      exact ⟨typed,field.sound header typed same⟩
    · intro w hw path link hit
      simp only [fieldLink] at hit
      split at hit
      · next same => subst path; cases Option.some.inj hit; exact hw.2
      · contradiction
  | header link root rule found loc =>
    obtain ⟨p,rest,valid,ptr,eq,ok⟩ := inner_cell (initial := initial) anchor cells link rule
    refine ⟨_,valid,loc.locate anchor ptr,Read.exposes eq,fun v h => (ok.read v h).1,?_⟩
    intro v hv
    obtain ⟨_,region,len⟩ := ok.region root rfl _ found v hv
    exact headerFacts region len
  | @indirect i id start off _ _ _ key cell source rule offset loc unique =>
    obtain ⟨w,v,held,hit,get⟩ := source.origin anchor ready
    obtain ⟨p,rest,ptr,valid,eq,ok⟩ := held.2.2.2.2.2.1 _ rule v hit
    obtain ⟨frame,split⟩ := cells.cells.carried
      (sources := q.backing D args base entryRegs carry pool bank initial) q.filled
    refine ⟨offset_by p cell.offset,valid,?_,Read.exposes (exclusive := false) (carry := frame ∗ rest) ?_,
      fun v h => (ok v h).1,?_⟩
    · rw [← offset]
      simpa [offset_by,Nat.add_assoc] using loc.locate anchor (get p ptr)
    · rw [split,eq]
      ac_rfl
    intro v hv
    obtain ⟨_,region,len⟩ := ok v hv
    refine headerFacts (h := cell.header key) ?_ len
    intro r mem
    rw [unique r mem]
    exact frameRegion cells.carried region

theorem store_view {valid : Value → Prop} {p : Pointer} {ty : Concrete} {prior : Value → Prop} {src place x} {carry : Pred C}
    (machine : L.machine_state = machine_state C m)
    (whereAt : Located F l place p ty) (layout : HasLayout D ty)
    (can : Write.RoundTrip (layout_for D ty))
    (read : Denotation.read (context_for F) l src = some x)
    (typed : HasType D ty x) (good : valid x) :
    Triple L claim (ReferentAs C D ty prior true (.ptr p) ∗ carry)
      (run_statement (context_for F) F.locals (.store place src) l)
      (fun flow => given (flow = .normally l)
        (ReferentAs C D ty valid true (.ptr p) ∗ carry)) := by
  apply (Write.initialize_as (accept := valid) machine whereAt layout _ read _).sound
  · intro nans
    obtain ⟨bytes,enc⟩ := typed.2
    obtain ⟨xs,encoded,decode⟩ := can x bytes enc nans
    exact ⟨xs,encoded,x,decode _ (fun _ => Write.overwritten),good⟩
  · rintro _ _ ⟨_,_,xs,⟨eq,aligned,_⟩,bytes⟩
    cases eq
    exact ⟨aligned,xs,bytes⟩

theorem Link.fixed_address {ref : Alias} {hs : Homes}
    (h : Link.fixed hs (.address ref)) : ∃ c, (ref.root,ref.root,c) ∈ hs := by
  obtain ⟨⟨i,a,c⟩,mem,test⟩ := List.any_eq_true.mp h
  simp at test
  obtain ⟨rfl,rfl⟩ := test
  exact ⟨_,mem⟩

theorem captured_pointer {pool : Pred C} {i d value}
    (held : CapturedCell D args base pool i d value) : ∃ p, value = some (.ptr p) := by
  cases rule : args.nested i d with
  | none => exact ⟨_,(held.2 rule).1⟩
  | some c =>
    obtain ⟨ptr,_,_,get,_⟩ := held.1 _ _ rule
    exact ⟨ptr,get⟩

/-- A location link alone only gives an implication about the base.
    First obtain a pointer from the protected fact, then transport that
    fact across the zero displacement. -/
theorem Anchored.samePointerLink {pub : Publications} {args : RegisterTypes} {base : Local → Pointer} {i ref}
    (anchor : Anchored pub args homes q base l)
    (hit : q.samePointerLink i = some ref)
    (ptr : ∀ value, Means pub homes q.live l value ref → ∃ p, value = some (.ptr p)) :
    Means pub homes q.live l (l i) ref := by
  unfold State.samePointerLink at hit
  split at hit
  · next addr link =>
      obtain ⟨_,p,get,_,same⟩ := anchor.2.1 _ [] _ link
      split at hit <;> try contradiction
      next zero =>
        have known : Means pub homes q.live l (l addr.root) ref :=
          (anchor.2.1 _ [] _ hit).2
        obtain ⟨r,read⟩ := ptr _ known
        rw [same _ read,zero] at get
        have eq : l i = l addr.root := by simpa [offset_by,follow,read] using get
        rw [eq]
        exact known
  · exact (anchor.2.1 _ [] _ hit).2

theorem Anchored.captureKey {args : RegisterTypes} {base : Local → Pointer}
    {entryRegs : Locals} {carry pool : Pred C} {bank : Supply C} {i a d}
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (hit : q.captureKey i = some (a,d)) :
    CapturedCell D args base pool a d (l i) := by
  unfold State.captureKey at hit
  split at hit <;> try contradiction
  next link =>
    cases Option.some.inj hit
    apply anchor.samePointerLink link
    change ∀ v, CapturedCell D args base pool _ _ v → ∃ p, v = some (.ptr p)
    exact fun _ h => captured_pointer h

theorem Anchored.snapshot {ref value nested} {carry pool : Pred C} {bank : Supply C}
    (h : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (origin : Means (published D args base entryRegs carry pool bank) homes q.live l value ref nested) :
    Means (published D args base entryRegs carry pool bank) homes q.live l value (q.snapshot ref) nested := by
  cases ref <;> try exact origin.detached
  case address alias =>
    obtain ⟨p,get,hbase,atBase⟩ := origin
    simp only [State.snapshot]
    split
    · rename_i id eq
      obtain ⟨link,hit,same⟩ := Option.map_eq_some_iff.mp eq
      have held := (h.2.1 _ [] _ hit).2.detached
      rw [same] at held
      obtain ⟨w,access,ptr⟩ := held
      change some w = l _ at ptr
      exact ⟨w,access false,p,get,by simp,fun r hva => atBase r (ptr.symm.trans (congrArg some hva))⟩
    · rename_i id start nz eq
      obtain ⟨link,hit,same⟩ := Option.map_eq_some_iff.mp eq
      have held := (h.2.1 _ [] _ hit).2.detached
      rw [same] at held
      obtain ⟨w,access,ptr,root,_,disp⟩ := held
      refine ⟨w,access,p,get,by simp,fun r hva => ?_⟩
      rw [atBase _ root,disp _ hva]
      simp [offset_by,Nat.add_assoc]
    · rename_i i r src eq
      obtain ⟨link,hit,same⟩ := Option.map_eq_some_iff.mp eq
      have held := (h.2.1 _ [] _ hit).2.detached
      rw [same] at held
      change CapturedCell D args base pool i r (l alias.root) at held
      split
      · next zero =>
        obtain ⟨ptr,read⟩ := captured_pointer held
        have eq : value = l alias.root := by rw [get,atBase ptr read,zero,read]; simp [offset_by]
        rw [eq]
        cases nested
        · exact held
        · exact fun _ => held
      · exact ⟨l alias.root,held,p,get,atBase⟩
    · exact ⟨p,get,hbase,atBase⟩

theorem Anchored.shift {a off p}
    (h : Anchored pub args homes q base l)
    (read : l a = some (.ptr p)) (nonzero : (offset_by p off).address ≠ 0) :
    Anchored pub args homes (q.put x (q.shiftLinks a off)) base
      (Denotation.update l x (.ptr (offset_by p off))) := by
  apply h.install
  rintro (_ | ⟨_,_⟩) r eq
  · rw [State.shiftLinks] at eq
    cases Option.some.inj eq
    split
    · rename_i id matchLink
      obtain ⟨link,hit,same⟩ := Option.map_eq_some_iff.mp matchLink
      have held := (h.2.1 a [] _ hit).2.detached
      rw [same] at held
      obtain ⟨w,access,ptr⟩ := held
      change some w = l a at ptr
      refine ⟨w,access false,_,rfl,fun _ => nonzero,?_⟩
      intro r eq
      cases Value.ptr.inj (eq.symm.trans (Option.some.inj (ptr.trans read)))
      rfl
    · rename_i id start nz matchLink
      obtain ⟨link,hit,same⟩ := Option.map_eq_some_iff.mp matchLink
      have held := (h.2.1 a [] _ hit).2.detached
      rw [same] at held
      obtain ⟨w,access,v,value,_,disp⟩ := held
      change l a = some (.ptr v) at value
      cases Option.some.inj (value.symm.trans read)
      refine ⟨w,access,_,rfl,fun _ => nonzero,fun r eq => ?_⟩
      simp [disp r eq,offset_by,Nat.add_assoc]
    · rename_i ref matchLink
      obtain ⟨link,hit,same⟩ := Option.map_eq_some_iff.mp matchLink
      have held := (h.2.1 a [] _ hit).2.detached
      rw [same] at held
      obtain ⟨v,value,root,disp⟩ := held
      change l a = some (.ptr v) at value
      cases Option.some.inj (value.symm.trans read)
      refine ⟨_,rfl,root,fun r eq => ?_⟩
      simp [disp r eq,offset_by,Nat.add_assoc]
    · exact ⟨_,rfl,nonzero⟩
  · contradiction

theorem Anchored.save {fields i} {carry pool : Pred C} {bank : Supply C}
    (h : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (fixed : Fixed D base homes slots initial l)
    (read : l i = some v) (links : q.records i fields homes) :
    ((SlotOrigin.saved fields).render (stableFact (published D args base entryRegs carry pool bank) initial)).Holds base v := by
  refine ⟨?_,fun _ h => False.elim (List.not_mem_nil h)⟩
  rintro ⟨path,ref⟩ mem
  obtain ⟨link,stable⟩ := links (path,ref) mem
  have origin : Means (published D args base entryRegs carry pool bank) homes q.live l
      (follow (some v) path) ref true := by
    rw [← read]
    rcases link with detached | snap
    · obtain ⟨src,eq,rfl⟩ := Option.map_eq_some_iff.mp detached
      exact (h.2.1 i path src eq).2.detached.optional
    · obtain ⟨src,eq,rfl⟩ := Option.map_eq_some_iff.mp snap
      exact (h.snapshot (h.2.1 i path src eq).2).optional
  change ref.fixed homes = true at stable
  cases ref <;> try exact fun _ _ _ => origin
  all_goals try contradiction
  case address alias =>
    obtain ⟨p,ptr,_,same⟩ := origin
    obtain ⟨_,member⟩ := Link.fixed_address stable
    exact ⟨p,ptr,fun r eq => same r ((fixed.same _ _ _ member).trans eq)⟩

theorem Fixed.recover {ref v} {pub : Publications} {live}
    (fixed : Fixed D base homes slots initial l)
    (support : Link.fixed homes ref) (proof : stableFact pub initial ref v) :
    Means pub homes live l v ref true := by
  cases ref <;> try exact proof _ _ _
  case same => contradiction
  case address alias =>
    obtain ⟨_,member⟩ := Link.fixed_address support
    obtain ⟨p,ptr,same⟩ := proof
    exact ⟨p,ptr,.inr ⟨_,member⟩,fun r eq => same r ((fixed.same _ _ _ member).symm.trans eq)⟩

private theorem write_saved {a i : Local} {o : SlotOrigin} {q : State} {base : Local → Pointer}
    {p : Pointer} {ty : Ty} {c : Concrete} {v : Value} {init : Local → Bool} {sources : Sources}
    {carry pool : Pred C} {bank : Supply C} {other : Slots C}
    (machine : L.machine_state = machine_state C m)
    (home : Home D base slots a c p) (address : l a = some (.ptr p))
    (resolve : concrete (context_for F) ty = some c) (layout : HasLayout D c)
    (can : SavedValue D homes q i c o) (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (fixed : Fixed D base homes other initial l) (read : l i = some v) (typed : HasType D c v)
    (next : Triple L claim (slots (replace sources a (o.render (stableFact (published D args base entryRegs carry pool bank) initial))) (enable init a))
      (run_body (context_for F) F.locals code l) post) :
    Triple L claim (slots sources init)
      (run_body (context_for F) F.locals
        (.store (.deref (.copy a) ty) (.copy i) ⨾ code) l) post := by
  cases can with
  | plain valid => exact write_slot machine home address resolve layout valid anchor.facts read typed next
  | @fields xs marks valid links =>
    exact write_home (o := (SlotOrigin.saved xs marks).render (stableFact (published D args base entryRegs carry pool bank) initial))
      (src := .copy i) machine home ((Projection.base resolve).locate address)
      layout valid.1 read typed ⟨(anchor.save fixed read links).1,valid.2 anchor.facts read typed base⟩ next


/-- The field decoder is the same one used for a store followed
    immediately by a load. Here the assertion on the bytes retains
    just those links that remain valid between instructions. -/
theorem RestoreType.valid {o src dst refs} {carry pool : Pred C} {bank : Supply C}
    (rule : RestoreType args refs src dst)
    (links : ∀ v, Origin.Holds base v o → ∀ path ref, refs path = some ref →
      Means (Rust.Storage.Linear.published D args base entryRegs carry pool bank) homes q.live l (follow (some v) path) ref (!path.isEmpty)) :
    ∀ v, HoldsValue D base o src v → HasType D dst v := by
  rintro v ⟨typed,held⟩
  have root := fun ref h => links v held [] ref h
  cases rule with
  | same => exact typed
  | erase => exact eraseNonNull typed
  | nonzero link =>
    obtain ⟨p,eq,nz⟩ := root _ link
    cases Option.some.inj eq
    exact restoreNonNull nz typed
  | @allocation id trail c path bounded link rule =>
    obtain ⟨_,held,get⟩ := root _ link
    obtain ⟨p,_,rfl,bounds,_⟩ := ((held true).2.2.1 c path trail true bounded rule).2 rfl v get
    exact restoreNonNull (bounds.1 rfl) typed
  | @captured a d _ cap t link lookup =>
    have saved : CapturedCell D args base pool a d (some v) := root _ link
    obtain ⟨p,_,_,eq,_,bounds,_⟩ := saved.1 cap t lookup
    cases Option.some.inj eq
    exact bounds 0 (Nat.zero_le _)
  | published link =>
    obtain ⟨p,_,eq,bounds,_⟩ := root _ link
    cases Option.some.inj eq
    exact bounds 0 (Nat.zero_le _)

theorem Recovery.read {a parent off c refs src} {input : Origin} {carry pool : Pred C} {bank : Supply C}
    (recover : Recovery D args homes q a parent off src c refs)
    (h : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (fixed : Tracked D base homes slots initial l q.live q.remembered)
    (prior : input.Implies (q.backing D args base entryRegs carry pool bank initial a))
    (view : input.Implies src) :
    ∃ o, PartOf D parent input off c o ∧
      ∀ v, o.Holds base v → ∀ path ref, refs path = some ref →
        Means (published D args base entryRegs carry pool bank) homes q.live l (follow (some v) path) ref (!path.isEmpty) := by
  cases recover with
  | @repeated r entry remembered live zero =>
    subst off
    refine ⟨input,PartOf.refl,?_⟩
    rintro v stored (_ | ⟨j,path⟩) ref hit
    · cases Option.some.inj hit
      have eq := prior base v stored
      unfold State.backing at eq
      rw [q.memory.valid,entry] at eq
      have value : some v = initial r := eq.1 ([],.same r []) (.head _)
      exact fun _ => value.trans (fixed.agrees r live remembered).symm
    · contradiction
  | original part root live orig =>
    refine ⟨_,(HomeOrigins.part part _).weaken prior,?_⟩
    rintro v eq (_ | ⟨j,path⟩) ref hit
    · cases Option.some.inj hit
      change v = .ptr _ at eq
      subst v
      refine ⟨_,rfl,.inl live,?_⟩
      intro p ptr
      cases Option.some.inj ((h.1 _ root live orig).symm.trans ptr)
      rfl
    · contradiction
  | @component fields marks trail c entry supported part precise =>
    let ctx := stableFact (published D args base entryRegs carry pool bank) initial
    let result := Origin.refined fun _ w =>
      ∀ path ref, fields.atPart trail path = some ref → ctx ref (follow (some w) path)
    have support : ∀ p ref, fields.atPart trail p = some ref → ref.fixed homes = true := by
      intro p ref hit
      obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp hit
      exact supported (trail ++ p,ref) (by simp [eq])
    refine ⟨result,⟨part.fits,part.aligned,?_⟩,fun v valid p r hit =>
      (fixed.toFixed.recover (support p r hit) (valid p r hit)).atPath⟩
    rintro pointers bytes ⟨v,read,typed,stored⟩
    have seen := view pointers v stored
    have stored := prior pointers v stored
    change (q.memory.realize ctx a).Holds pointers v at stored
    obtain ⟨w,_,same,sub⟩ := precise pointers v typed seen
    obtain ⟨u,dec,good,eq⟩ := sub.decode pointers bytes ⟨v,read,typed,rfl⟩
    change u = w at eq
    subst u
    rw [q.memory.valid,entry] at stored
    refine ⟨w,dec,good,?_⟩
    intro path ref hit
    rw [← same]
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp hit
    exact stored.1 (trail ++ path,ref) (by simp [eq])

  | @argument fields marks trail c i entry member link part precise =>
    let ctx := stableFact (published D args base entryRegs carry pool bank) initial
    let result := Origin.refined fun _ w => some w = follow (l i) trail
    refine ⟨result,⟨part.fits,part.aligned,?_⟩,?_⟩
    · rintro pointers bytes ⟨v,read,typed,stored⟩
      have seen := view pointers v stored
      have stored := prior pointers v stored
      change (q.memory.realize ctx a).Holds pointers v at stored
      obtain ⟨w,_,same,sub⟩ := precise pointers v typed seen
      obtain ⟨u,dec,good,eq⟩ := sub.decode pointers bytes ⟨v,read,typed,rfl⟩
      change u = w at eq
      subst u
      rw [q.memory.valid,entry] at stored
      have saved : some v = entryValue D args base pool entryRegs i := (stored.1 _ member homes q.live l).2 rfl
      have current : l i = entryValue D args base pool entryRegs i := (h.2.1 i [] _ link).2.2 rfl
      exact ⟨w,dec,good,by
        change some w = _
        rw [current,← saved]
        simpa only [List.append_nil,follow] using (same []).symm⟩
    · intro w valid path ref hit
      cases Option.some.inj hit
      change some w = follow (l i) trail at valid
      intro _
      rw [valid,follow_prefix]

private theorem projected_type {a place path c off}
    (pr : Projection F a place path c off)
    (k j : Pointer → Concrete → Option Denotation.Action) (agree : ∀ p, k p c = j p c) :
    with_place (context_for F) l place k = with_place (context_for F) l place j := by
  induction pr generalizing k j with
  | @base ty c tyEq =>
    simp only [with_place,tyEq]
    cases Language.bind (Denotation.read (context_for F) l (.copy a)) as_pointer <;>
      simp [Language.bind,agree]
  | @member place path parent start tag n shape fields part variants types c _ layout sh fs index ts variant child ih =>
    simp only [with_place]
    apply ih
    intro p
    unfold HasLayout at layout
    simp [with_field,with_layout,context_for,layout,sh,fs,index,ts,variant,child,Language.bind,agree]

theorem WithinAllocation.prefix {i off}
    (bound : WithinAllocation F args homes q i off) {n} (le : n ≤ off) :
    WithinAllocation F args homes q i n := by
  induction bound generalizing n with
  | unchanged live ty =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact .unchanged live ty
  | base live ty field link =>
    have : n = 0 := Nat.eq_zero_of_le_zero le
    subst n
    exact .base live ty field link
  | elements src each link ty lower pos fit => exact .elements src each link ty lower pos (Nat.le_trans le fit)
  | slots src fit => exact .slots src (Nat.le_trans le fit)
  | allocation src rule live ty fit => exact .allocation src rule live ty (Nat.le_trans le fit)
  | published src fit => exact .published src (Nat.le_trans (Nat.add_le_add_left le _) fit)
  | captured link cell fit => exact .captured link cell (Nat.le_trans le fit)
  | graph link fit => exact .graph link (Nat.le_trans le fit)
  | protectedResult link fit => exact .protectedResult link (Nat.le_trans le fit)
  | view link rule mem fit => exact .view link rule mem (Nat.le_trans le fit)
  | guarded link rule mem member fit => exact .guarded link rule mem member (Nat.le_trans le fit)
  | home mem fit => exact .home mem (Nat.le_trans le fit)
  | derived alias _ ih => exact .derived alias (ih (Nat.add_le_add_left le _))

private theorem pointer_bounds {p : Pointer} (typed : HasType D (.scalar .non_null) (.ptr p)) :
    p.address ≠ 0 ∧ p.address < address_space D.target := by
  obtain ⟨_,_,enc⟩ := typed
  change only_if (leb 1 p.address && ltb p.address (address_space D.target)) _ = some _ at enc
  by_cases good : (leb 1 p.address && ltb p.address (address_space D.target)) = true
  · obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp good
    simp [leb,ltb,Nat.blt_eq] at lo hi
    omega
  · simp [only_if,good] at enc

theorem WithinAllocation.pointer {i off} {carry pool : Pred C} {bank : Supply C}
    (bound : WithinAllocation F args homes q i off) (ready : Ready F q.live l)
    (anchor : Anchored (Rust.Storage.Linear.published D args base entryRegs carry pool bank) args homes q base l)
    (installed : Installed D base homes slots l) (guards : Guarded D args.variants base slots) :
    ∃ p, l i = some (.ptr p) ∧ HasType D (.scalar .non_null) (.ptr (offset_by p off)) := by
  induction bound with
  | @unchanged i live ty =>
    obtain ⟨v,read,typed⟩ := ready i _ ty live
    obtain ⟨p,rfl⟩ := pointer_of_non_null typed
    exact ⟨p,read,typed⟩
  | @base i j parent k live ty field link =>
    obtain ⟨v,get,typed⟩ := ready j _ ty live
    obtain ⟨fields,w,rfl,atField,hw⟩ := field_value field typed
    have atReg : l i = some w := by
      have eq := anchor.facts.same _ _ _ _ link live
      simpa [follow,get,atField] using eq
    have ⟨_,_,enc⟩ := hw
    cases w <;> try contradiction
    exact ⟨_,atReg,hw⟩
  | @allocation i off id trail c path nz actual link rule live ty fits =>
    obtain ⟨v,read,_⟩ := ready i actual ty live
    obtain ⟨_,held,get⟩ := link.all anchor
    obtain ⟨p,_,rfl,bounds,_⟩ := ((held true).2.2.1 c path trail nz true rule).2 rfl v (get.trans read)
    exact ⟨p,read,bounds.2 rfl off fits⟩
  | @elements i j r cap ty count off source each link localTy lower pos fits =>
    obtain ⟨_,v,n,_,get,bound,held,data,len⟩ := source.prefix ready anchor link localTy lower
    have access := held v n data len
    unfold PublishedElements at access
    rw [each] at access
    cases count with
    | zero => contradiction
    | succ m =>
      obtain ⟨p,rfl,head⟩ := access 0 (by omega)
      obtain ⟨b,eq,last⟩ := access m bound
      cases Value.ptr.inj eq
      have first := indexed_extent head
      have extent := indexed_extent last
      have lo := (pointer_bounds (first 0 (Nat.zero_le _))).1
      have hi := (pointer_bounds (extent _ (Nat.le_refl _))).2
      simp only [offset_by,Nat.zero_mul,Nat.add_zero] at lo hi
      rw [Nat.succ_mul] at fits
      exact ⟨p,get,address_type (by simp only [offset_by]; omega) (by simp only [offset_by]; omega)⟩
  | graph link fit =>
    obtain ⟨p,_,_,ptr,extent,_⟩ := graphCell anchor link
    exact ⟨p,ptr,extent _ fit⟩
  | protectedResult link fit =>
    obtain ⟨_,p,_,ptr,extent,_⟩ := anchor.2.1 _ [] _ link
    exact ⟨p,ptr,extent _ fit⟩
  | slots obj fits =>
    obtain ⟨_,get,p,rfl,extent,_⟩ := obj.origin ready anchor
    exact ⟨p,get,extent _ fits⟩
  | published source fits =>
    cases source with
    | direct source =>
      obtain ⟨_,_,_,get,p,_,rfl,_,extent⟩ := source.origin ready anchor
      exact ⟨p,get,extent _ (by simpa using fits)⟩
    | interior link rule =>
      obtain ⟨w,held,ptr,get,_,atBase⟩ := (anchor.2.1 _ [] _ link).2
      obtain ⟨_,same,p,_,rfl,_,extent⟩ := held.1 _ _ rule
      rw [atBase p (Option.some.inj same)] at get
      exact ⟨_,get,by simpa [offset_by,Nat.add_assoc] using extent _ fits⟩
  | @captured i a d cap c _ _ link rule fits =>
    have held : Rust.Storage.Linear.published D args base entryRegs carry pool bank (.inr (.inl (a,d))) (l i) :=
      (anchor.2.1 _ [] _ link).2
    obtain ⟨p,_,_,read,_,extent,_⟩ := held.1 cap c rule
    exact ⟨p,read,extent _ fits⟩
  | @view i a d _ cell link rule mem fits =>
    have held : Rust.Storage.Linear.published D args base entryRegs carry pool bank (.inr (.inl (a,d))) (l i) :=
      (anchor.2.1 _ [] _ link).2
    obtain ⟨p,_,read,_,extent⟩ := (held.2 rule).2 cell mem
    exact ⟨p,read,extent _ fits⟩
  | guarded link rule mem member fits =>
    exact ⟨_,captured_base anchor link rule,(guards _ mem).1 _ member _ fits⟩
  | @home a c off mem fits =>
    obtain ⟨p,read,⟨pos,space⟩,_⟩ := installed _ _ _ mem
    refine ⟨p,read,address_type ?_ ?_⟩
    · change 0 < p.address + off
      omega
    · change p.address + off < address_space D.target
      omega
  | derived link _ ih =>
    obtain ⟨p,get,ty⟩ := ih
    obtain ⟨_,v,ptr,_,eq⟩ := anchor.2.1 _ [] _ (State.address_link link)
    refine ⟨v,ptr,?_⟩
    simpa [eq p get,offset_by,Nat.add_assoc] using ty

theorem Anchored.displaced {a p} (anchor : Anchored pub args homes q base l)
    (live : q.live a = true) (read : l a = some (.ptr p)) (off : Nat) (place : Place) :
    AddressOf homes q.live l (q.displaced a off place) (offset_by p off) := by
  unfold State.displaced
  split
  next ref link =>
    obtain ⟨_,v,ptr,root,eq⟩ := anchor.2.1 _ [] _ (State.address_link link)
    change l a = some (.ptr v) at ptr
    cases Option.some.inj (ptr.symm.trans read)
    refine ⟨root,fun r get => ?_⟩
    simp [eq r get,offset_by,Nat.add_assoc]
  next =>
    exact ⟨.inl live,fun r eq => by
      change l a = some (.ptr r) at eq
      cases Option.some.inj (read.symm.trans eq)
      rfl⟩

theorem Address.use {i path place carry pool bank ref}
    (adr : Address F args homes q place i path ref) (ready : Ready F q.live l)
    (anchor : Anchored (Rust.Storage.Linear.published D args base entryRegs carry pool bank) args homes q base l) (cells : Cells D args base slots carry)
    (installed : Installed D base homes slots l) (guards : Guarded D args.variants base slots)
    (next : ∀ p c, AddressOf homes q.live l ref p → Located F l place p c → HasType D (.scalar .non_null) (.ptr p) →
      Triple L claim (slots (q.backing D args base entryRegs carry pool bank initial) q.filled) (run_body (context_for F) F.locals code l) post) :
    Triple L claim (slots (q.backing D args base entryRegs carry pool bank initial) q.filled) (run_body (context_for F) F.locals code l) post := by
  induction adr with
  | @home a _ _ c off storage member _ proj bound =>
    obtain ⟨p,read,⟨pos,fit⟩,_⟩ := installed _ _ _ member
    apply next _ _ ⟨.inr ⟨_,member⟩,fun r eq => by
      change l a = some (.ptr r) at eq
      cases Option.some.inj (read.symm.trans eq)
      rfl⟩ (proj.locate read)
    apply address_type
    · change 0 < p.address + off
      omega
    · change p.address + off < address_space D.target
      omega
  | @unchanged i p path c _ _ live _ _ ty proj =>
    have valid : ∃ ptr, l i = some (.ptr ptr) ∧ HasType D (.scalar .non_null) (.ptr ptr) := by
      rcases ty with ty | ⟨ty,link⟩
      · obtain ⟨v,read,typed⟩ := ready i _ ty live
        obtain ⟨ptr,rfl⟩ := pointer_of_non_null typed
        exact ⟨ptr,read,typed⟩
      · obtain ⟨v,read,typed⟩ := ready i _ ty live
        obtain ⟨ptr,held,ne⟩ := anchor.facts.nonzero i [] link
        cases Option.some.inj (read.symm.trans held)
        exact ⟨ptr,held,restoreNonNull ne typed⟩
    obtain ⟨ptr,read,typed⟩ := valid
    exact next _ _ ⟨.inl live,fun r eq => by
      cases Option.some.inj (read.symm.trans eq)
      rfl⟩ (proj.locate read) (by simpa [offset_by] using typed)
  | @input i _ _ _ c off _ _ live orig ty proj _ bound =>
    obtain ⟨v,read,typed⟩ := ready i _ ty live
    obtain ⟨p,rfl⟩ := pointer_of_non_null typed
    have use : HasType D (.scalar .non_null) (.ptr (offset_by p off)) →
        Triple L claim (slots (q.backing D args base entryRegs carry pool bank initial) q.filled)
          (run_body (context_for F) F.locals code l) post := by
      intro fits
      exact next _ _ ⟨.inl live,fun r eq => by
        change l i = some (.ptr r) at eq
        cases Option.some.inj (read.symm.trans eq)
        rfl⟩ (proj.locate anchor read) fits
    simp only [coversOffset,List.any_eq_true,decide_eq_true_eq] at bound
    obtain ⟨⟨d,t⟩,mem,le⟩ := bound
    obtain ⟨root,field⟩ := cell_member mem
    cases Option.some.inj (read.symm.trans (anchor.1 i root live orig))
    obtain ⟨P,frame,own,split⟩ := cells (q.backing D args base entryRegs carry pool bank initial) q.filled
    have eq : slots (q.backing D args base entryRegs carry pool bank initial) q.filled =
        P i (.ptr (base i)) ∗ (frame ∗ bundle P base (args.roots.erase i) ∗ carry) := by
      rw [split,bundle_erase root]
      ac_rfl
    rw [eq]
    apply with_owned_fact ((own i root).fits d t field (base i) typed)
    intro fits
    rw [← eq]
    apply use
    have pos := (pointer_bounds typed).1
    have high := (pointer_bounds fits).2
    change off ≤ d at le
    exact address_type (by simp only [offset_by]; omega) (by simp only [offset_by] at high ⊢; omega)

  | @bounded root i _ _ c off _ _ live proj _ bound =>
    have held : q.live root = true ∨ ∃ t, (root,root,t) ∈ homes := by
      cases proj with
      | direct => exact .inl live
      | derived alias _ =>
        obtain ⟨_,_,_,stable,_⟩ := anchor.2.1 _ [] _ (State.address_link alias)
        exact stable
    obtain ⟨p,read,valid⟩ := (bound.prefix (Nat.le_add_right off _)).pointer ready anchor installed guards
    exact next _ _ ⟨held,fun r eq => by
      cases Option.some.inj (read.symm.trans eq)
      rfl⟩ (proj.locate anchor read) valid
  | @captured i a d _ _ c off _ link proj bound =>
    have live := (anchor.2.1 i [] _ link).1
    obtain ⟨p,read,valid⟩ := (bound.prefix (Nat.le_add_right off _)).pointer ready anchor installed guards
    exact next _ _ ⟨.inl live,fun r eq => by
      cases Option.some.inj (read.symm.trans eq)
      rfl⟩ (proj.locate read) valid
  | @through i path x ty c ref _ alias reg tyEq =>
    obtain ⟨live,p,read,loc⟩ := anchor.2.1 x [] _ (State.address_link alias)
    change l x = some (.ptr p) at read
    obtain ⟨v,found,valid⟩ := ready x _ reg live
    cases Option.some.inj (found.symm.trans read)
    have base := (Projection.base (F := F) tyEq).locate read
    rw [show offset_by p 0 = p by cases p; rfl] at base
    exact next p c loc base valid
  | @element a place pre start elem count idx v k i path name label ref pr known word _ _ ih =>
    apply ih
    intro p c loc atField typed
    refine next p c loc ?_ typed
    have read := known l anchor.facts
    refine ⟨?_,atField.align⟩
    intro next
    rw [← atField.resolve next]
    simp only [with_place,Denotation.read,read,Language.bind,word]
    apply projected_type pr
    intro ptr
    rfl
  | @cursor a i idx k ty elem count path _ _ live source known _ res layout bound _ =>
    obtain ⟨p,read,fits⟩ := source.pointer ready anchor installed guards
    have pos : l idx = some (usize_value (context_for F) k) := anchor.facts.number _ _ _ _ known
    exact next _ _ (anchor.displaced live read _ _) (locate_slice read pos res layout fits) fits

theorem Provides.ready {F : Frame D} {r : Linear.State} (ok : Provides homes q r)
    (ready : Ready F q.live l) : Ready F r.live l :=
  fun i c ty h => ready i c ty (ok.1 i h).1

theorem Anchored.graphKey {args : RegisterTypes} {base : Local → Pointer}
    {entryRegs : Locals} {carry pool : Pred C} {bank : Supply C} {i key}
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (hit : q.graphKey i = some key) :
    ∃ v, l i = some v ∧ ReadGraph.Holds args.readGraph D pool key none v := by
  unfold State.graphKey at hit
  split at hit <;> try contradiction
  next link =>
    cases Option.some.inj hit
    obtain ⟨v,get,rel,closed,reached,_⟩ := anchor.samePointerLink link (by
      rintro value ⟨w,read,_,valid,member,_⟩
      obtain ⟨_,_,_,_,_,rfl,_⟩ := valid _ _ member
      exact ⟨_,read⟩)
    exact ⟨v,get,rel,closed,reached,by simp⟩

theorem Provides.anchored {tracked : Homes} {r : Linear.State} {args : RegisterTypes} {base : Local → Pointer}
    {entryRegs : Locals} {carry pool : Pred C} {bank : Supply C}
    (ok : Provides tracked q r)
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l) :
    Anchored (published D args base entryRegs carry pool bank) args homes r base l := by
  let pub := published D args base entryRegs carry pool bank
  have known : r.knows l := by
    intro i vs eq
    obtain ⟨live,us,prev,sub⟩ := ok.2.2.2.2.2.2 i vs eq
    obtain ⟨_,v,mem,get⟩ := anchor.2.2 i us prev
    exact ⟨live,v,sub mem,get⟩
  refine ⟨fun i mem live orig => anchor.1 i mem (ok.1 i live).1 ((ok.1 i live).2 orig),?_,known⟩
  intro i path link eq
  obtain ⟨live,supplied,kept⟩ := ok.2.2.2.2.2.1 i path link eq
  have means : Means pub homes q.live l (follow (l i) path) link (!path.isEmpty) := by
    rcases Bool.or_eq_true_iff.mp supplied with prior | graph <;> clear supplied
    case inr =>
      split at graph <;> try contradiction
      · obtain ⟨rfl,key⟩ := of_decide_eq_true graph
        exact anchor.graphKey key
      · obtain ⟨rfl,key⟩ := of_decide_eq_true graph
        exact anchor.captureKey key
    rcases Bool.or_eq_true_iff.mp prior with same | wider
    · rcases of_decide_eq_true same with found | detached
      · exact (anchor.2.1 i path link found).2
      obtain ⟨src,found,rfl⟩ := Option.map_eq_some_iff.mp detached
      exact (anchor.2.1 i path src found).2.detached
    split at wider
    · next ref old => exact anchor.facts.nonzero i path (by rw [old]; exact wider)
    · next _ _ _ _ _ old =>
        obtain ⟨rfl,rfl⟩ := of_decide_eq_true wider
        obtain ⟨w,access,p,get,_,same⟩ := (anchor.2.1 i path _ old).2
        exact ⟨w,access,p,get,by simp,same⟩
    · next ids xs old =>
        obtain ⟨id,mem,hit⟩ := (anchor.2.1 i path _ old).2
        exact ⟨id,List.contains_iff_mem.mp (List.all_eq_true.mp wider id mem),hit⟩
    · next vs xs old =>
        exact fun v mem => (anchor.2.1 i path _ old).2 v (ScalarValues.includes_sound wider mem)
    · next k m t n old =>
        obtain ⟨rfl,le⟩ := of_decide_eq_true wider
        obtain ⟨a,lo,known⟩ := (anchor.2.1 i path _ old).2
        exact ⟨a,Nat.le_trans le lo,known⟩
    · next k m t n old =>
        obtain ⟨rfl,le⟩ := of_decide_eq_true wider
        exact ⟨n,le,(anchor.2.1 i path _ old).2⟩
    · contradiction
  refine ⟨live,?_⟩
  cases link with
  | graph | protectedResult | parameter | captured | stored | projected | interior | inputAddress | literal | lower | upper | excludes | nonzero | inspected | functions | variant => exact means
  | returned _ owner => exact ⟨means.1,fun alive => means.2 (ok.1 owner alive).1⟩
  | discriminant i | same i _ | distance i _ _ _ | element i _ _ _ _ =>
    intro alive
    exact means (ok.1 i alive).1
  | advanced i _ _ => exact ⟨means.1,fun live => means.2 (ok.1 i live).1⟩
  | address a =>
    obtain ⟨p,found,root,same⟩ := means
    exact ⟨p,found,root.imp_left (fun was => by simpa [Link.supported,was] using kept),same⟩

theorem Provides.kept {r : Linear.State} (ok : Provides homes q r)
    (forget : Forgetful homes slots) {ctx : LinkMeaning} :
    Entails (slots (q.memory.realize ctx) q.filled) (slots (r.memory.realize ctx) r.filled) := by
  apply forget
  intro h mem
  refine ⟨(ok.2.1 h mem).1,?_⟩
  rw [r.memory.valid,q.memory.valid]
  exact (ok.2.1 h mem).2.2 ctx

/-- The dispatcher restarts with explicit incoming facts. It can carry
    a snapshot of the slots across an edge without retaining the identity
    of a scratch register used only by its predecessor. -/
theorem Provides.tracked {r : Linear.State} {tracked : Homes} (ok : Provides tracked q r)
    {initial : Locals} {base : Local → Pointer}
    (inv : Fixed D base homes slots initial l) :
    Tracked D base homes slots initial l r.live r.remembered :=
  ⟨inv, by simp [ok.2.2.1.2]⟩

def leaving (depth : Option Nat) (regs : Locals) : Flow :=
  match depth with
  | none => .normally regs
  | some k => .exiting k regs

def CyclePermission (L : Logic (space C)) (claim : Claim) (carry : Pred C) :=
  ¬ IsTotal claim.fold ∧ ∃ rest, carry = L.obligations claim.thread [] ∗ rest

structure TransfersTo (permit : Prop) (pub : Supply C → Publications) (F : Frame D) (args : RegisterTypes) (base : Local → Pointer) (homes : Homes) (slots : Slots C) (initial : Locals)
    (post : Flow → Pred C) (edge : Edge) : Prop where
  transfer : ∀ (bank : Supply C) atRow pc k q regs, edge.accepts atRow pc k q →
    ∀ snap, AgreesOn homes initial snap → bank.Covers D args q.deposits → Ready F q.live regs →
    Tracked D base homes slots snap regs q.live q.remembered →
    Anchored (pub bank) args homes q base regs → Compatibility.Selected pc regs k →
      Entails (packed bank.stock slots (q.memory.realize (stableFact (pub bank) snap)) q.filled) (post (.normally regs))
  leave : ∀ (bank : Supply C) depth q xs regs, edge.leaves depth q xs →
    ∀ snap, AgreesOn homes initial snap → bank.Covers D args q.deposits → Ready F q.live regs →
    Tracked D base homes slots snap regs q.live q.remembered →
    Anchored (pub bank) args homes q base regs →
      Entails (packed bank.stock slots (q.memory.realize (stableFact (pub bank) snap)) q.filled)
        (post (leaving depth regs))
  cycles : edge.cycles = true → permit

variable {permit : Prop}

theorem TransfersTo.rebase {pub : Supply C → Publications} {edge snap}
    (h : TransfersTo permit pub F args base homes slots initial post edge)
    (same : AgreesOn homes initial snap) :
    TransfersTo permit pub F args base homes slots snap post edge :=
  ⟨fun bank row pc k q regs ok t eq => h.1 bank row pc k q regs ok t (same.trans eq),
    fun bank depth q xs regs ok t eq => h.2 bank depth q xs regs ok t (same.trans eq),h.cycles⟩

theorem noTransfers {pub : Supply C → Publications} {base : Local → Pointer} {cycles}
    (allow : cycles = true → permit) :
    TransfersTo permit pub F args base homes slots initial post (closedEdge cycles) :=
  ⟨fun _ _ _ _ _ _ h => False.elim h, fun _ _ _ _ _ h => False.elim h,allow⟩

theorem TransfersTo.after {pub : Supply C → Publications} {edge mid} (h : TransfersTo permit pub F args base homes slots initial post edge) :
    TransfersTo permit pub F args base homes slots initial post (edge.after mid) := by
  refine ⟨?_,fun _ _ _ _ _ h => False.elim h,by simp [Edge.after]⟩
  rintro bank (_ | other) pc k q regs ok
  · exact h.1 bank (some mid) pc k q regs ok
  · contradiction

theorem TransfersTo.report {pub : Supply C → Publications} {edge cursor xs ys yes no a b}
    (h : TransfersTo permit pub F args base homes slots initial post edge)
    (rows : ReportRows edge cursor xs ys yes no a b) :
    TransfersTo permit pub F args base homes slots initial post yes ∧
    TransfersTo permit pub F args base homes slots initial post no := by
  cases rows with
  | exits => exact ⟨h.after,h.after⟩
  | traced => exact ⟨h,h⟩

theorem AddressUse.typed {names base i path c a reads p}
    (use : AddressUse names q base i path c a reads)
    (nonnull : HasType D (.scalar .non_null) (.ptr p)) : HasType D c (.ptr p) := by
  cases use with
  | reference => exact nonnull
  | pointer | stack => exact eraseNonNull nonnull

theorem LoanUse.typed {names ref place i path c a reads p}
    (use : LoanUse F names q ref place i path c a reads)
    (nonnull : HasType D (.scalar .non_null) (.ptr p)) : HasType D c (.ptr p) := by
  cases use with
  | single use => exact use.typed nonnull
  | interval => exact nonnull

theorem run_abort {P : Pred C} {kind tail} (allowed : Allows claim.fold (.abort kind)) :
    Triple L claim P (run_body (context_for F) F.locals (.seq (.abort kind) tail) l) post := by
  rw [run_body]
  constructor
  apply Leads.by_step
  rintro _ _ _ ⟨rfl,_⟩
  simp only [tree_rule,late_method,is_some,reserving,run_statement,Denotation.aborting,
    Bind.root_bind,Bind.root_node,Trees.graft]
  exact ⟨allowed,allowed,trivial⟩

theorem ReloadPath.run {a y off child place j path after events setup}
    {p : Pointer} {P : Pred C}
    (via : ReloadPath F homes q a y off child place j path after events setup)
    (address : l a = some (.ptr p)) (ready : Ready F q.live l)
    (inv : Tracked D base homes slots initial l q.live q.remembered) (anchor : Anchored pub args homes q base l)
    (next : ∀ l', l' y = l y → Ready F after.live l' → Tracked D base homes slots initial l' after.live after.remembered →
      Anchored pub args homes after base l' → after.memory = q.memory → after.filled = q.filled →
      Located F l' place (offset_by p off) child →
      Triple L claim P (run_body (context_for F) F.locals code l') post) :
    Triple L claim P (run_body (context_for F) F.locals (setup code) l) post := by
  cases via with
  | direct loc => exact next l rfl ready inv anchor rfl rfl (loc.locate anchor address)
  | @borrow ptr path j ty mode parent member proj bound _ _ _ diff keep dest solve =>
    obtain ⟨ptr',get,⟨pos,fit⟩,_⟩ := inv.installed _ _ _ member
    cases Option.some.inj (get.symm.trans address)
    have typed : HasType D (.scalar .non_null) (.ptr (offset_by p off)) := by
      apply address_type
      · change 0 < p.address + off
        omega
      · change p.address + off < address_space D.target
        omega
    have loc : AddressOf homes q.live l ⟨a,off,ptr⟩ (offset_by p off) := by
      refine ⟨.inr ⟨_,member⟩,fun r eq => ?_⟩
      cases Option.some.inj (address.symm.trans eq)
      rfl
    have step := borrow_statement (proj.locate address) typed dest
    rw [run_body]
    simp only [late_method,is_some,reserving,bind_return step,and_then]
    refine next _ (by simp [Denotation.update,eqb,Ne.symm diff]) (write_ready dest typed ready)
      (inv.preserve keep) (anchor.point _ loc) rfl rfl ?_
    have direct := (Projection.base (i := j) solve).locate (l := Denotation.update l j (.ptr (offset_by p off)))
      (p := offset_by p off) (by simp [Denotation.update,eqb])
    simpa [offset_by] using direct

theorem stableObservation {pub : Publications} {v ref}
    (h : Link.describes v ref) : stableFact pub initial ref v := by
  cases ref <;> try contradiction
  all_goals exact fun _ _ _ => h

/-- Split the assertion of an initialized slot by its decoded contents.
    The proof repacks the same bytes, pointer, permissions and frame. -/
theorem splitContents {base a c groups} {pub : Publications}
    (inv : Installed D base homes slots l)
    (mem : (a,a,c) ∈ homes) (filled : q.filled a = true)
    (cover : SavedLinks.Cover D c groups) :
    Entails (slots (q.memory.realize (stableFact pub initial)) q.filled)
      (someA fun fields => given (fields ∈ groups)
        (slots ((q.observeFields a fields).memory.realize (stableFact pub initial)) q.filled)) := by
  obtain ⟨p,_,_,home⟩ := inv _ _ _ mem
  obtain ⟨rest,before,after⟩ := home (q.memory.realize (stableFact pub initial)) q.filled
  have same : Transfers.set q.filled a = q.filled := by
    funext j
    by_cases e : j = a <;> simp [Transfers.set,e,filled]
  rw [same] at after
  intro view bank own
  rw [before,filled] at own
  obtain ⟨left,right,join,⟨bytes,⟨aligned,wf,v,dec,typed,prior⟩,owns⟩,carried⟩ := own
  obtain ⟨fields,hit,valid⟩ := cover v typed
  refine ⟨fields,hit,?_⟩
  simp only [State.observeFields,HomeOrigins.update,after]
  refine ⟨left,right,join,⟨bytes,⟨aligned,wf,v,dec,typed,?_⟩,owns⟩,carried⟩
  refine ⟨?_,Origin.observed (HomeOrigins.forget prior)⟩
  intro item seen
  rcases List.mem_append.mp seen with new | old
  · exact stableObservation (valid item new)
  · rw [q.memory.valid] at prior
    cases h : q.memory.entry a with
    | plain o => simp [h,SlotOrigin.fields] at old
    | saved xs _ =>
      rw [h] at prior old
      exact prior.1 item old

/-- Name the decoded value of a private slot before reading it. The
    new snapshot cannot change the meaning of any earlier observation.
    The same bytes and permissions are returned to the proof. -/
theorem rememberContents {base a c x pending} {pub : Publications} {extra : Homes}
    (inv : Installed D base homes slots l)
    (constant : LocalTo (homes ++ extra) slots)
    (mem : (a,a,c) ∈ homes) (filled : q.filled a = true)
    (clear : q.clearFor x (homes ++ extra)) :
    Entails (slots (q.memory.realize (stableFact pub initial)) q.filled)
      (someA fun v => slots ((q.rememberRead a x pending).memory.realize
        (stableFact pub (Denotation.update initial x v))) q.filled) := by
  obtain ⟨p,_,_,home⟩ := inv _ _ _ mem
  obtain ⟨rest,before,after⟩ := home (q.memory.realize (stableFact pub initial)) q.filled
  have same : Transfers.set q.filled a = q.filled := by
    funext j
    by_cases e : j = a <;> simp [Transfers.set,e,filled]
  rw [same] at after
  intro view bank own
  rw [before,filled] at own
  obtain ⟨left,right,join,⟨bytes,⟨aligned,wf,v,dec,typed,_⟩,owns⟩,carried⟩ := own
  refine ⟨v,?_⟩
  let ctx := stableFact pub (Denotation.update initial x v)
  let saved := SlotOrigin.saved [([],Link.same x [])]
  have eq : slots ((q.rememberRead a x pending).memory.realize ctx) q.filled =
      slots (replace (q.memory.realize (stableFact pub initial)) a (saved.render ctx)) q.filled := by
    apply constant
    intro j b t h
    refine ⟨?_,rfl⟩
    simp only [State.rememberRead,HomeOrigins.update,replace,saved]
    split
    · rfl
    · rw [q.memory.valid,q.memory.valid]
      exact SlotOrigin.avoids_update (List.all_eq_true.mp clear (j,b,t) h)
  change (slots ((q.rememberRead a x pending).memory.realize ctx) q.filled).holds view bank
  rw [eq,after]
  refine ⟨left,right,join,⟨bytes,⟨aligned,wf,v,dec,typed,?_⟩,owns⟩,carried⟩
  refine ⟨?_,fun _ h => False.elim (List.not_mem_nil h)⟩
  intro item hit
  obtain rfl := List.mem_singleton.mp hit
  simp [ctx,stableFact,follow,Denotation.update,eqb]

theorem WholeCell.focus {carry pool bank i c}
    (src : WholeCell F args q i c) (ready : Ready F q.live l)
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (cells : Resources D args base slots carry pool) :
    ∃ p rest valid cap, l i = some (.ptr p) ∧ slots (q.backing D args base entryRegs carry pool bank initial) q.filled =
      ReferentAs C D c valid cap (.ptr p) ∗ rest ∧ (∀ v, valid v → HasType D c v) := by
  cases src with
  | captured link rule _ =>
    obtain ⟨p,rest,valid,ptr,eq,ok⟩ := inner_cell (initial := initial) anchor cells link rule
    rw [show offset_by p 0 = p by cases p; rfl] at eq
    exact ⟨p,rest,valid,_,ptr,eq,fun v h => (ok.read v h).1⟩
  | result value _ =>
    obtain ⟨p,rest,ptr,eq⟩ := returned_cell (initial := initial) anchor cells ready value
    rw [show offset_by p 0 = p by cases p; rfl] at eq
    exact ⟨p,rest,HasType D c,_,ptr,eq,fun _ h => h⟩

theorem ReadPrefix.run {i c o raw out ys rest} {args : RegisterTypes}
    {pub : Publications} {initial : Locals} {base : Local → Pointer}
    {valid : Value → Prop} {cap : Bool} {more : Pred C} {p : Pointer}
    (work : ReadPrefix F homes i c o q raw code out ys rest)
    (machine : L.machine_state = machine_state C m)
    (read : ∀ base v, valid v → HoldsValue D base o c v)
    (ptr : l i = some (.ptr p))
    (ready : Ready F q.live l) (inv : Tracked D base homes slots initial l q.live q.remembered)
    (anchor : Anchored pub args homes q base l)
    (next : ∀ l, Ready F out.live l → Tracked D base homes slots initial l out.live out.remembered →
      Anchored pub args homes out base l →
      Triple L claim (ReferentAs C D c valid cap (.ptr p) ∗ more)
        (run_body (context_for F) F.locals rest l) post) :
    Triple L claim (ReferentAs C D c valid cap (.ptr p) ∗ more)
      (run_body (context_for F) F.locals code l) post := by
  induction work generalizing l with
  | done => exact next l ready inv anchor
  | load proj part ne keep _ dest layout _ _ ih =>
    rw [run_body]
    apply bind_when (Read.load_from (accept := HasType D _) (fun _ h => h) machine
      (proj.locate ptr) layout dest (part.exposeAs read (fun _ _ h => h.1))).sound
    rintro _ ⟨v,typed,rfl⟩
    exact ih (by simp [Denotation.update,ne.symm,ptr]) (write_ready dest typed ready)
      (inv.preserve keep) (anchor.write _ _) next
  | @choose _ _ _ _ _ index _ _ _ _ _ operands only _ ih =>
    obtain ⟨v,get,_,_,enc⟩ := operands.one ready
    have bits : ∃ n, as_bits v = some n := by
      cases v <;> first | exact ⟨_,rfl⟩ | contradiction
    obtain ⟨k,hk⟩ := bits
    have eq := only k (anchor.selects get hk)
    subst k
    rw [run_body]
    simp only [late_method,is_some,reserving,run_statement,Denotation.read,get,Language.bind,hk]
    rw [bind_return (a := index) rfl,select_block]
    exact run_append (ih ptr ready inv (anchor.chosen get hk) next)

theorem ReadPrefix.unchanged {i c o raw out ys rest}
    (work : ReadPrefix F homes i c o q raw code out ys rest) :
    out.memory = q.memory ∧ out.filled = q.filled := by
  induction work with
  | done => exact ⟨rfl,rfl⟩
  | load _ _ _ _ _ _ _ _ _ ih | choose _ _ _ ih => exact ih

theorem WholeCell.readTag {carry pool : Pred C} {bank : Supply C} {i c place s x xs tail}
    {resume : Nat → Linear.State × List Borrow.Places.Event × Body}
    (src : WholeCell F args q i c) (proj : Projection F i place [.behind] c 0)
    (tag : TagLayout D c s) (keep : Preserves homes x) (ne : x ≠ i)
    (dest : local_type F x = some (.scalar (.int .u32)))
    (reads : ∀ k, k < s.variants.length →
      ReadPrefix F homes i c (.tagged [] k) (q.observeValue x k) xs tail
        (resume k).1 (resume k).2.1 (resume k).2.2)
    (machine : L.machine_state = machine_state C m)
    (ready : Ready F q.live l) (inv : Tracked D base homes slots initial l q.live q.remembered)
    (cells : Resources D args base slots carry pool)
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (next : ∀ k, k < s.variants.length → ∀ l, Ready F (resume k).1.live l →
      Tracked D base homes slots initial l (resume k).1.live (resume k).1.remembered →
      Anchored (published D args base entryRegs carry pool bank) args homes (resume k).1 base l →
      Triple L claim (packed bank.stock slots ((resume k).1.backing D args base entryRegs carry pool bank initial)
          (resume k).1.filled)
        (run_body (context_for F) F.locals (resume k).2.2 l) post) :
    Triple L claim (packed bank.stock slots (q.backing D args base entryRegs carry pool bank initial) q.filled)
      (run_body (context_for F) F.locals (.assign x (.variant_at place) ⨾ tail) l) post := by
  obtain ⟨p,more,valid,cap,ptr,eq,ok⟩ := src.focus (initial := initial) ready anchor (cells.pack bank.stock)
  have atPlace := proj.locate ptr
  rw [show offset_by p 0 = p by cases p; rfl] at atPlace
  rw [run_body,eq]
  apply bind_triple (tag.focus machine atPlace dest)
  intro flow
  apply Rust.Proofs.unpack
  intro k
  apply with_fact
  rintro ⟨lt,rfl⟩
  have typed := (block_number (F := F) (Nat.lt_of_lt_of_le lt tag.size)).2
  have validTag : ∀ b v, SelectedValue valid c k v → HoldsValue D b (.tagged [] k) c v := by
    rintro b v ⟨valid,fs,rfl⟩
    exact ⟨ok _ valid,Origin.tagged_iff.mpr ⟨c,fs,rfl⟩⟩
  apply (reads k lt).run machine validTag _ (write_ready dest typed ready) (inv.preserve keep)
    (note_after _ (anchor.write _ _) (List.mem_singleton.mpr rfl))
  · intro current ready' fixed anchored
    have result := next k lt current ready' fixed anchored
    obtain ⟨same,live⟩ := (reads k lt).unchanged
    change (resume k).1.memory = q.memory at same
    change (resume k).1.filled = q.filled at live
    unfold State.backing at result eq
    rw [same,live,eq] at result
    exact consequence SelectedValue.forget result (fun _ => entails_refl _)
  · simp [Denotation.update,ne.symm,ptr]

theorem Anchored.matchesTags {ops tests vs}
    (anchor : Anchored pub args homes q base l)
    (checked : q.checkTags ops tests = true)
    (read : Language.traverse (Denotation.read (context_for F) l) ops = some vs) :
    MatchesTags tests vs := by
  rintro ⟨index,path,bits⟩ mem
  have hit := List.all_eq_true.mp checked _ mem
  simp only at hit
  cases atIndex : ops[index]? with
  | none => simp [atIndex] at hit
  | some op =>
    cases op <;> simp [atIndex] at hit
    rename_i i
    obtain ⟨v,found,value⟩ := Layouts.traverse_at read atIndex
    change l i = some v at value
    change ∃ c k fs, follow vs[index]? path = some (.aggregate c k fs) ∧ to_bits .u32 (.pos k) = bits
    rw [found,← value]
    exact (anchor.2.1 i path _ hit).2

theorem FieldValue.sound {i path v actual} {carry pool : Pred C} {bank : Supply C}
    (h : FieldValue args q i path v)
    (anchor : Anchored (published D args base entryRegs carry pool bank) args homes q base l)
    (present : follow (l i) path = some actual) : actual = v := by
  cases h with
  | literal link =>
    exact Option.some.inj (present.symm.trans (anchor.2.1 i path _ link).2)
  | observed pub rule =>
    obtain ⟨_,_,held,get⟩ := pub.originAt anchor
    exact held.2.1 _ _ rule _ (get.trans present)

def Allocation.accept (D : Declarations) (c : Concrete) (fields : RecordedValues) (trail : Trail) (v : Value) :=
  HasType D c v ∧ ∀ w, fields.lookup trail = some w → v = w

theorem Allocation.expose {id p parent fields off c trail} {carry : Pred C}
    (part : ExactPart D parent off c trail) :
    Read.Exposes D c (accept D c fields trail) (offset_by p off)
      (Allocation.share C D ⟨id,p,parent,some fields⟩ ∗ carry) := by
  apply PartOf.exposeWith
  rintro v ⟨typed,records⟩
  obtain ⟨w,hw,eq,sub⟩ := part v typed
  refine ⟨_,_,sub,⟨typed,rfl⟩,?_⟩
  rintro u ⟨ty,rfl⟩
  refine ⟨ty,?_⟩
  intro value hit
  obtain ⟨a,b,split,_⟩ := List.lookup_eq_some_iff.mp hit
  apply records fields rfl trail value _ (by rw [split]; simp)
  simpa [follow] using eq []

theorem Anchored.loadAllocation {fields trail child v x}
    (h : Anchored pub args homes q base l) (ok : Allocation.accept D child fields trail v) :
    Anchored pub args homes (q.put x (fromDeposit fields trail)) base (Denotation.update l x v) := by
  apply h.install
  rintro (_ | _) ref hit
  · simp only [fromDeposit,Option.map_eq_some_iff] at hit
    obtain ⟨w,found,rfl⟩ := hit
    exact congrArg some (ok.2 w found)
  · contradiction

theorem ReloadPath.deposits {a y off child p j sub after events setup}
    (h : ReloadPath F homes q a y off child p j sub after events setup) :
    after.deposits = q.deposits := by cases h <;> rfl

theorem ReadPrefix.deposits {i parent o raw b out ys rest}
    (h : ReadPrefix F homes i parent o q raw b out ys rest) : out.deposits = q.deposits := by
  induction h with
  | done => rfl
  | load _ _ _ _ _ _ _ _ _ ih | choose _ _ _ ih => exact ih

theorem Segment.run {edge imports carry pool bank} {base : Local → Pointer} {n xs}
    (program : Segment F imports n edge homes q xs code)
    (machine : L.machine_state = machine_state C m) (target : L.target = D.target)
    (allows : OperationContracts L claim imports carry)
    (ready : Ready F q.live l) (inv : Tracked D base homes slots initial l q.live q.remembered)
    (localSlots : LocalTo (homes ++ variantKeys imports.variants) slots)
    (forget : Forgetful (homes ++ variantKeys imports.variants) slots) (cells : Resources D imports base slots carry pool)
    (anchor : Anchored (published D imports base entryRegs carry pool bank) imports homes q base l)
    (calls : ∀ s u, CallContracts D L claim imports (slots s u) carry)
    (exit : ∀ s u v, HasType D F.result v → Entails (slots s u) (post (.returning v)))
    (funds : bank.Covers D imports q.deposits)
    (jump : TransfersTo (CyclePermission L claim carry) (published D imports base entryRegs carry pool) F imports base homes slots initial post edge) :
    Triple L claim (packed bank.stock slots (q.backing D imports base entryRegs carry pool bank initial) q.filled) (run_body (context_for F) F.locals code l) post := by
  induction program generalizing initial l slots post bank with
  | @openGraph _ _ q i key origin _ _ _ src lookup _ _ ih =>
    obtain ⟨live,v,get,rel,closed,hit,_⟩ := src.origin lookup anchor cells ready
    obtain ⟨cell,mem,ok⟩ := closed _ _ hit
    have member := mem
    rw [lookup] at member
    exact ih cell member ready inv localSlots forget cells
      (anchor.fact (path := []) (link := .graph key (some cell) origin) live
        ⟨v,get,rel,closed,hit,by rintro _ h; cases h; exact ⟨mem,ok⟩⟩) calls exit funds jump
  | @observeInteger _ _ q i _ _ _ k value _ _ src ty rule _ ih =>
    obtain ⟨live,w,held,atBase⟩ := src.origin anchor
    obtain ⟨v,read,_⟩ := ready _ _ ty live
    have eq : v = .int k (.pos value) := held.2.1 _ _ rule v (atBase.trans read)
    exact ih ready inv localSlots forget cells
      (anchor.fact (path := []) (link := .number k value) live
        (read.trans (congrArg some eq))) calls exit funds jump
  | @openResult _ _ q i _ _ _ _ cap _ _ src ty rule _ _ ih =>
    obtain ⟨live,w,held,atBase⟩ := src.origin anchor
    obtain ⟨v,read,_⟩ := ready _ _ ty live
    obtain ⟨p,rfl,cell,mem,extent,rest,split⟩ := held.2.2.2.2.2.2.1 _ _ _ _ rule v (atBase.trans read)
    exact ih cell mem ready inv localSlots forget cells
      (anchor.fact (path := []) (link := .protectedResult cell cap) live
        ⟨p,rest,read,extent rfl,split⟩) calls exit funds jump
  | finish accepted =>
    exact Triple.of_ret rfl (jump.2 bank none _ _ l accepted initial (.refl _ _) funds ready inv anchor)
  | @leave _ _ _ _ k _ accepted =>
    exact Triple.of_ret rfl (jump.2 bank (some k) _ _ l accepted initial (.refl _ _) funds ready inv anchor)
  | weaken _ _ _ _ eq _ ok _ ih =>
    exact consequence (Assertions.frame (entails_refl _) (ok.kept forget))
      (ih (ok.ready ready) (ok.tracked inv.toFixed) localSlots forget cells (ok.anchored anchor)
        calls exit (by rcases eq with e|e <;> rw [e]; exact Supply.idle; exact funds) jump) (fun _ => entails_refl _)
  | @cycle edge hs q xs b tail family resume enabled seed _ closed ih =>
    obtain ⟨isPartial,ledger⟩ := jump.cycles enabled
    let pub := published D imports base entryRegs carry pool
    let J := fun regs : Locals =>
      someA fun state : State => someA fun ys : List Borrow.Places.Event =>
      someA fun extra : Supply C => someA fun snap : Locals =>
        given ((∃ i, family i state ys) ∧ AgreesOn hs initial snap ∧ extra.Covers D imports state.deposits ∧ Ready F state.live regs ∧
          Tracked D base hs slots snap regs state.live state.remembered ∧
          Anchored (pub extra) imports hs state base regs)
          (packed extra.stock slots (state.backing D imports base entryRegs carry pool extra snap) state.filled)
    let done : Flow → Pred C := fun flow => match flow with
      | .normally _ => given False emp
      | other => post other
    rw [run_body,show late_method (.loop b) = none from rfl]
    refine consequence (P := J l) (fun _ _ h => ⟨q,xs,bank,initial,
      ⟨seed,.refl _ _,funds,ready,inv,anchor⟩,h⟩) ?_ (fun _ => entails_refl _)
    apply bind_triple (loop_partial (J := J) (T := done) isPartial ?_)
    · intro flow
      cases flow with
      | normally =>
        apply Rust.Proofs.with_fact
        exact False.elim
      | returning | exiting => exact Triple.ret (entails_refl _)
    intro regs
    apply Rust.Proofs.unpack
    intro state
    apply Rust.Proofs.unpack
    intro ys
    apply Rust.Proofs.unpack
    intro extra
    apply Rust.Proofs.unpack
    intro snap
    apply Rust.Proofs.with_fact
    rintro ⟨⟨i,here⟩,agree,held,live,fixed,linked⟩
    refine ih i state ys here live fixed localSlots forget cells linked calls exit held
      ⟨fun _ _ _ _ _ _ h => False.elim h,?_,jump.cycles⟩
    intro more depth next rest out ok snapshot eq passed okRegs installed same
    have compatible := agree.trans eq
    have again (back : resume i next rest) :
        Entails (packed more.stock slots (next.backing D imports base entryRegs carry pool more snapshot) next.filled)
          (free L claim.thread (J out)) := by
      have enter : Entails
          (packed more.stock slots (next.backing D imports base entryRegs carry pool more snapshot) next.filled)
          (J out) := fun _ _ own =>
        ⟨next,rest,more,snapshot,⟨closed _ _ _ back,compatible,passed,okRegs,installed,same⟩,own⟩
      obtain ⟨frame,split⟩ := (cells.pack more.stock).cells.carried
        (sources := next.backing D imports base entryRegs carry pool more snapshot) next.filled
      obtain ⟨spare,split'⟩ := ledger
      rw [split,sep_comm frame,split',sep_assoc] at enter ⊢
      exact (empty_obligations _ _ _).then' (under_free _ enter)
    cases depth with
    | none => exact again ok
    | some k =>
      cases k with
      | zero => exact again ok
      | succ k => exact jump.2 more (some k) _ _ out ok snapshot compatible passed okRegs installed same
  | @scope edge hs q xs b tail looping resume _ _ ih cont =>
    apply run_scope looping
    refine ih ready inv localSlots forget cells anchor calls exit funds ⟨fun _ _ _ _ _ _ h => False.elim h,?_,jump.cycles⟩
    intro extra depth state rest regs ok snap agree passed live installed linked
    cases depth with
    | none =>
      exact fun _ _ owned => ⟨_,cont state rest ok live installed localSlots forget cells linked calls exit passed (jump.rebase agree),owned⟩
    | some k =>
      cases k with
      | zero =>
        exact fun _ _ owned => ⟨_,cont state rest ok live installed localSlots forget cells linked calls exit passed (jump.rebase agree),owned⟩
      | succ k => exact jump.2 extra (some k) _ _ regs ok snap agree passed live installed linked
  | @casesLocal _ _ q _ _ _ _ groups live ty cover _ ih =>
    obtain ⟨v,get,typed⟩ := ready _ _ ty live
    have agree : q.Agreement l := fun i j a left right =>
      ((anchor.2.1 i [] _ left).2.2 rfl).trans ((anchor.2.1 j [] _ right).2.2 rfl).symm
    obtain ⟨r,mem,observed⟩ := cover _ _ get typed anchor.facts agree
    simp only [State.refined_live,State.refined_remembered,State.refined_filled,State.backing,State.refined_memory,State.refined_deposits] at ih
    exact ih r mem ready inv localSlots forget cells (anchor.refineCases observed) calls exit funds jump
  | casesHome groups mem filled cover _ ih =>
    refine consequence (splitContents (pub := published D imports base entryRegs carry pool bank) (initial := initial)
      (installed_pack inv.installed bank.stock) mem filled cover) ?_
      (fun _ => entails_refl _)
    apply Rust.Proofs.unpack
    intro fields
    apply with_fact
    intro hit
    exact ih fields hit ready inv localSlots forget cells anchor calls exit funds jump
  | alternatives domain _ ih =>
    obtain ⟨live,v,mem,get⟩ := anchor.2.2 _ _ domain
    exact ih v mem ready inv localSlots forget cells (anchor.note live get (.head _)) calls exit funds jump
  | assembleRegion view _ ih =>
    exact ih ready inv localSlots forget cells
      (anchor.assembleRegion cells.carried view) calls exit funds jump
  | subregion view _ ih =>
    exact ih ready inv localSlots forget cells (anchor.restrictRegion view) calls exit funds jump
  | observed link rule _ ih =>
    obtain ⟨live,⟨w,held,get⟩,_⟩ := anchor.2.1 _ [] _ link
    refine ih ready inv localSlots forget cells (anchor.learn live (v := w) get.symm trivial ?_) calls exit funds jump
    rintro _ eq
    cases Option.some.inj eq
    exact (held false).2.1 _ [] rule _ rfl
  | choice _ _ _ ih => exact ih ready inv localSlots forget cells anchor calls exit funds jump.after
  | common _ _ _ _ ih =>
    exact ih ready inv localSlots forget cells anchor calls exit funds
      ⟨fun bank row pc k q regs ok => jump.1 bank row pc k q regs ok.2,
        fun _ _ _ _ _ h => False.elim h,by simp [Edge.dropReads]⟩
  | @allocate edge hs q a ty c xs b resume keep fresh clear _ free empty _ dest resolve layout _ release ih =>
    apply trailing_skip rfl
    apply with_storage machine target dest resolve layout
    intro p bounds token
    let more := extend D base slots a c p
    have eq : packed bank.stock more (q.backing D imports base entryRegs carry pool bank (Denotation.update initial a (.ptr p))) q.filled =
        StorageFor C D c p ∗ token ∗ packed bank.stock slots (q.backing D imports base entryRegs carry pool bank initial) q.filled := by
      simp [packed,more,extend,contents,empty,token,State.fresh_backing localSlots clear]
      ac_rfl
    rw [← eq]
    refine ih (slots := more) (initial := Denotation.update initial a (.ptr p)) ?_ (inv.stack localSlots fresh keep bounds) ?_ forget.stack ?_
      (anchor.preserve free keep).extend ?_ ?_ funds ⟨fun _ _ _ _ _ _ h => False.elim h,?_,jump.cycles⟩
    · intro j t get live
      have ne : j ≠ a := by rintro rfl; simp [free] at live
      simpa [Denotation.update,eqb,ne] using ready j t get live
    · intro s t u v same
      have tail := localSlots s t u v (fun j b d h => same j b d (.tail _ h))
      simp only [more,extend,tail,(same a a c (.head _)).1,(same a a c (.head _)).2]
    · exact cells.stack a c p (fun g h => fresh _ _ _ (List.mem_append_right _
        (List.mem_map.mpr ⟨g,h,rfl⟩)))
    · exact fun s u => (calls s u).frame.frame
    · intro s u v typed
      exact Assertions.frame release_contents (Assertions.frame (entails_refl _) (exit s u v typed))
    · intro extra depth s rest regs ok snap agree passed live installed linked
      obtain ⟨_,_,out⟩ := release depth s rest ok
      have eq : AgreesOn hs initial snap :=
        (AgreesOn.update keep (.ptr p)).trans (fun i b t mem => agree i b t (.tail _ mem))
      have cont := jump.2 extra depth (s.release a) rest regs out snap eq passed live
        (Tracked.outer inv.toFixed eq installed) linked.release
      simp only [packed,more,extend] at cont ⊢
      have rotate (x y z : Pred C) : extra.stock ∗ x ∗ y ∗ z = x ∗ y ∗ extra.stock ∗ z := by ac_rfl
      rw [rotate]
      apply Assertions.frame release_contents
      apply Assertions.frame (entails_refl _)
      intro w r h
      exact cont w r (Assertions.frame (entails_refl extra.stock)
        (State.released_backing forget fresh) w r h)
  | spill member _ alive _ _ ty resolve layout can _ ih =>
    obtain ⟨_,address,_,home⟩ := installed_pack inv.installed bank.stock _ _ _ member
    obtain ⟨_,read,typed⟩ := ready _ _ ty alive
    exact write_slot machine home address resolve layout (o := .value)
      ⟨can,fun _ _ _ _ => trivial⟩ anchor.facts read typed
      (ih ready inv localSlots forget cells (anchor.forgetHome _) calls exit funds jump)
  | @writeFields _ _ q a parent _ off _ _ c _ _ _ _ new member filled loc part layout can args _ ih
    =>
      obtain ⟨_,address,_,home⟩ := installed_pack inv.installed bank.stock _ _ _ member
      obtain ⟨v,read,typed⟩ := args.single ready
      have cont :=
        ih ready inv localSlots forget cells (anchor.forgetHome a) calls exit funds jump
      rw [run_body]
      let ctx := stableFact (published D imports base entryRegs carry pool bank) initial
      cases can with
      | forget enc =>
          apply bind_when
            ((HomeOrigins.writable part _).store machine home filled
              (loc.locate anchor address) layout (input := .value) (output := .value) enc
              trivial read typed (by intros; trivial))
          rintro _ rfl
          exact cont
      | @save y trail fields kept round exactPart links frames =>
          apply bind_when
            ((HomeOrigins.writable part _).store machine home filled
              (loc.locate anchor address) layout (input := .known v)
              (output :=
                (SlotOrigin.saved
                  ((fields.map fun (path,t) => (trail ++ path,t)) ++ kept)).render
                  ctx)
              round rfl read typed ?_)
          · rintro _ rfl
            exact cont
          intro w hw old new bytes before patched decoded child
          obtain ⟨v',_,atTrail,part⟩ := exactPart base w hw trivial
          obtain ⟨v₁,decode,_,same⟩ := part.decode base bytes decoded
          obtain ⟨v₂,decode',_,same'⟩ := child
          have eq : v' = v :=
            same.symm.trans ((Option.some.inj (decode.symm.trans decode')).trans same')
          rw [eq] at atTrail
          have saved := anchor.save inv.toFixed (show l y = some v from read) links
          refine ⟨?_,fun _ h => False.elim (List.not_mem_nil h)⟩
          intro pair mem
          rcases List.mem_append.mp mem with fresh | prior
          · obtain ⟨⟨path,ref⟩,hit,rfl⟩ := List.mem_map.mp fresh
            simpa only [atTrail] using saved.1 (path,ref) hit
          · obtain ⟨oldFact,start,t,project,apart⟩ := frames pair prior
            obtain ⟨u,dec,ty,held⟩ := before
            have stable : ctx pair.2 (follow (some u) pair.1) := by
              rw [q.memory.valid] at held
              cases entry : q.memory.entry a with
              | plain =>
                  simp [entry,SlotOrigin.fields] at oldFact
              | saved fields marks =>
                  simp only [entry,SlotOrigin.render,Origin.Holds] at held
                  exact held.1 _ (by simpa [entry,SlotOrigin.fields] using oldFact)
            rw [project.unchanged ⟨u,dec,ty,rfl⟩ decoded]
            · exact stable
            · intro i hi
              rw [patched,overwrite]
              have outside
                  : in_range (range off (layout_for D c).size) (start + i) = false := by
                rw [Bool.eq_false_iff]
                simp [in_range,range,end_of,leb,ltb,Nat.ble_eq,Nat.blt_eq]
                omega
              rw [outside]
  | writeHome member loc layout can args _ ih =>
    obtain ⟨_,address,_,home⟩ := installed_pack inv.installed bank.stock _ _ _ member
    obtain ⟨v,read,typed⟩ := args.single ready
    have same := loc.locate anchor address
    simp only [offset_by,Nat.add_zero] at same
    exact write_home (o := .value) machine home same layout can read typed trivial
      (ih ready inv localSlots forget cells (anchor.forgetHome _) calls exit funds jump)
  | @saveHome _ _ q a _ _ _ _ y _ _ _ fields member loc layout can links args _ ih =>
    obtain ⟨_,address,_,home⟩ := installed_pack inv.installed bank.stock _ _ _ member
    obtain ⟨v,read,typed⟩ := args.single ready
    have same := loc.locate anchor address
    simp only [offset_by,Nat.add_zero] at same
    let ctx := stableFact (published D imports base entryRegs carry pool bank) initial
    exact write_home (o := (SlotOrigin.saved fields).render ctx)
      (src := .copy y) machine home same layout can read typed (anchor.save inv.toFixed read links)
      (ih ready inv localSlots forget cells (anchor.forgetHome _) calls exit funds jump)
  | @reload _ _ q a _ start _ _ _ c y _ _ _ _ off child trail x _ _ _ _ _ _ _
      member target loc layout can args atField exactPart keep dest childLayout _ _ ih =>
    obtain ⟨p,address,_,home⟩ := installed_pack inv.installed bank.stock _ _ _ member
    obtain ⟨v,read,typed⟩ := args.single ready
    obtain ⟨w,hw,links,part⟩ := exactPart v typed
    rw [run_body]
    apply bind_when (target.store machine home (loc.locate anchor address) layout can read typed)
    rintro _ rfl
    have linked : Anchored _ imports _ (q.flush.store a) base l := anchor.forgetHome a
    apply atField.run address ready inv linked
    intro locals orig valid installed anchors sources filled location
    rw [run_body]
    rw [show offset_by p (start + off) = offset_by (offset_by p start) off by
      simp [offset_by,Nat.add_assoc]] at location
    apply bind_when (Written.read part machine location childLayout dest)
    rintro _ ⟨z,⟨_,same⟩,rfl⟩
    change z = w at same
    subst z
    change l y = some v at read
    have same : ∀ path, follow (locals y) (trail ++ path) = follow (some w) path := by
      rw [orig,read]; exact links
    have cont := ih (write_ready dest hw valid) (installed.preserve keep) localSlots forget cells
      (anchors.reload x same) calls exit (by simp only [State.put,atField.deposits]; exact funds) jump
    refine consequence ?_ cont (fun _ => entails_refl _)
    simp only [State.put,sources,filled]
    exact Written.restore
  | @write _ _ q _ _ _ _ _ _ _ _ _ _ live orig cap loc mem layout can args _ ih =>
    obtain ⟨v,read,typed⟩ := args.single ready
    obtain ⟨rest,eq⟩ := input_cell (q.backing D imports base entryRegs carry pool bank initial) (cells.pack bank.stock).cells mem q.filled
    rw [cap] at eq
    rw [run_body,eq]
    apply bind_when (Write.store_statement (carry := rest) machine
      (loc.locate anchor (anchor.1 _ (cell_member mem).1 live orig)) layout can read typed)
    rintro _ rfl
    rw [← eq]
    exact ih ready inv localSlots forget cells anchor calls exit funds jump
  | @capture _ _ q _ _ _ _ _ x _ _ _ _ source keep _ dest layout _ _ ih =>
    obtain ⟨p,valid,address,split,typed,holds⟩ :=
      source.locate (initial := initial) anchor (cells.pack bank.stock) ready
    rw [run_body]
    apply bind_when (Read.load_from (accept := valid) typed machine address layout dest split).sound
    rintro _ ⟨v,known,rfl⟩
    refine ih (write_ready dest (typed v known) ready) (inv.preserve keep) localSlots forget cells ?_ calls exit funds jump
    apply anchor.install
    exact fun trail ref hit => (holds v known trail ref hit).atPath.before _
  | @readAllocation _ _ q i id start parent _ _ _ _ _ _ off child trail fields x _ _ _ _ slot prior src rule loc part keep _ dest layout _ _ ih =>
    obtain ⟨v,w,pub,get,whereAt⟩ := src.origin anchor ready
    have issued := (pub.2.2.1 _ _ _ _ _ rule).1
    obtain ⟨p,rest,hit,split,_⟩ := funds.locate slot ⟨_,_,_,rule⟩ issued get
    have source := whereAt p hit
    have atField := loc.locate source
    rw [show offset_by (offset_by p start) off = offset_by p (start + off) by simp [offset_by,Nat.add_assoc]] at atField
    rw [prior] at split
    rw [run_body,packed,split,sep_assoc]
    apply bind_when (Read.load_from (accept := Allocation.accept D child fields trail)
      (fun _ h => h.1) machine atField layout dest (Allocation.expose part)).sound
    rintro _ ⟨u,ok,rfl⟩
    rw [← sep_assoc,← split]
    exact ih (write_ready dest ok.1 ready) (inv.preserve keep) localSlots forget cells
      (anchor.loadAllocation ok) calls exit funds jump
  | @storeAllocation _ _ q i _ _ _ c x _ _ _ _ id _ _ _ _ slot fields _ link rule facts round ty res layout _ args _ ih =>
    obtain ⟨v,read,typed⟩ := args.single ready
    obtain ⟨_,u,pub,get,eq⟩ := link.origin ready ty anchor rule
    have issued := ((pub false).2.2.1 _ _ _ _ _ rule).1
    obtain ⟨p,rest,rfl,split,changeStock⟩ := funds.locate slot ⟨_,_,_,rule⟩ issued get
    obtain ⟨erase,record⟩ := changeStock fields
    have ptr : l i = some (.ptr p) := eq
    let a : Allocation := ⟨id,some p,c,some fields⟩
    have good : a.valid D v := by
      refine ⟨typed,?_⟩
      intro fs eq
      have same : fields = fs := Option.some.inj eq
      subst fs
      intro path value actual mem present
      change l x = some v at read
      exact (facts _ mem).sound anchor (by rw [read]; exact present)
    have stored : ∀ nans, ∃ bs, (layout_for D c).encode nans v = some bs ∧
        DecodesAs D c (a.valid D) bs := by
      intro nans
      obtain ⟨bytes,enc⟩ := typed.2
      obtain ⟨xs,encoded,decode⟩ := round v bytes enc nans
      exact ⟨xs,encoded,v,decode _ (fun _ => Write.overwritten),good⟩
    rw [run_body,packed,split,sep_assoc]
    have location := (Projection.base res).locate ptr
    rw [show offset_by p 0 = p by cases p; rfl] at location
    apply bind_when (Write.initialize_as machine location layout stored
      read (Allocation.erase ⟨id,some p,c,slot.prior⟩)).sound
    rintro _ rfl
    rw [← sep_assoc]
    exact ih (bank := bank.withStock _ erase) ready inv localSlots forget cells anchor calls exit record jump
  | @writeStorage _ _ q i owner _ _ c _ _ _ _ _ target ty res layout can args _ ih =>
    obtain ⟨v,read,typed⟩ := args.single ready
    rcases target.view with ⟨_,trail,path,nz,bounded,link,rule⟩ | ⟨_,_,_,link,rule,wrapper,bytes⟩
    case inr =>
      obtain ⟨p,rest,_,ptr,eq,ok⟩ := inner_cell (initial := initial) anchor (cells.pack bank.stock) link rule
      rw [ok.write rfl,show offset_by p 0 = p by cases p; rfl] at eq
      simp only [RegisterTypes.nestedView,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false,
        CellView.plain_accept] at eq
      rw [run_body,eq]
      apply bind_when (Write.store_uninit machine ((Projection.base res).locate ptr)
        layout can wrapper bytes read typed)
      rintro _ rfl
      rw [show offset_by p 0 = p by cases p; rfl,← eq]
      exact ih ready inv localSlots forget cells anchor calls exit Supply.idle jump
    obtain ⟨_,a,held,get,ptr⟩ := link.origin ready ty anchor rule
    obtain ⟨p,rest,rfl,_,split⟩ :=
      ((held true).2.2.1 c path trail nz bounded rule).2 rfl a get
    have eq : bank.raw ∗ slots (q.backing D imports base entryRegs carry pool bank initial) q.filled =
        StorageFor C D c p ∗ rest ∗ slots (q.backing D imports base entryRegs carry pool bank initial) q.filled := by rw [split,sep_assoc]
    refine consequence (Assertions.frame bank.erase (entails_refl _)) ?_ (fun _ => entails_refl _)
    rw [run_body,eq]
    apply bind_when (Write.store_storage machine ((Projection.base res).locate ptr) layout can read typed)
    rintro _ rfl
    rw [show offset_by p 0 = p by cases p; rfl,← eq]
    exact ih (bank := bank.forget) ready inv localSlots forget cells anchor calls exit Supply.idle jump
  | writePublished source loc part layout can args _ ih =>
    obtain ⟨v,read,typed⟩ := args.single ready
    obtain ⟨p,rest,ptr,eq,accept⟩ := source.locate (initial := initial) ready anchor (cells.pack bank.stock)
    rw [run_body,eq]
    apply bind_when (part.storeCell (rest := rest) base machine (view_address (loc.locate anchor ptr))
      layout can read typed accept (fun _ h => h))
    rintro _ rfl
    rw [← eq]
    exact ih ready inv localSlots forget cells anchor calls exit funds jump
  | @replacePointer _ _ q i parent fields off t cap place name path y _ _ _ obj mem loc target layout can args _ ih =>
    obtain ⟨v,read,typed⟩ := args.single ready
    obtain ⟨_,get,p,rfl,_,slots⟩ := obj.origin ready anchor
    obtain ⟨rest,slot⟩ := slots off t cap mem
    obtain ⟨w,atReg,held⟩ := target.origin ready anchor
    cases Option.some.inj (atReg.symm.trans (show l y = some v from read))
    obtain ⟨more,split⟩ := (cells.pack bank.stock).cells.carried
      (sources := q.backing D imports base entryRegs carry pool bank initial) q.filled
    rw [run_body,split,sep_comm more,slot,sep_assoc]
    apply bind_when (store_view
      (valid := fun w => HasType D (.scalar .non_null) w ∧ Published D carry t w cap)
      machine (loc.locate anchor get) layout can read typed ⟨typed,held⟩)
    rintro _ rfl
    rw [← sep_assoc,← slot,sep_comm carry,← split]
    exact ih ready inv localSlots forget cells anchor calls exit funds jump
  | @writeSlot _ _ q i r _ off _ _ a d y _ _ _ src root cap loc rule writable hit layout can args _ ih =>
    obtain ⟨v,read,typed⟩ := args.single ready
    have held := anchor.captureKey hit
    rw [show l y = some v from read] at held
    obtain ⟨valid,rest,slot,_,replace⟩ := cells.nested.1 r root off a d rule
    rw [cap] at slot
    obtain ⟨more,split⟩ := (cells.pack bank.stock).frame (q.backing D imports base entryRegs carry pool bank initial) q.filled
    have good := replace writable v typed held
    rw [run_body,split,slot,sep_assoc]
    apply bind_when (store_view (valid := fun w => HasType D (.scalar .non_null) w ∧ valid w)
      machine (loc.locate anchor (src.address root anchor)) layout can read typed ⟨typed,good⟩)
    rintro _ rfl
    rw [← sep_assoc,← slot,← split]
    exact ih ready inv localSlots forget cells anchor calls exit funds jump
  | writeInner link rule loc part layout can args _ ih =>
    obtain ⟨v,read,typed⟩ := args.single ready
    obtain ⟨p,rest,_,ptr,eq,ok⟩ := inner_cell (initial := initial) anchor (cells.pack bank.stock) link rule
    rw [ok.write rfl,show offset_by p 0 = p by cases p; rfl] at eq
    simp only [RegisterTypes.nestedView,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false,
      CellView.plain_accept] at eq
    rw [run_body,eq]
    apply bind_when (part.storeCell (rest := rest) base machine (loc.locate anchor ptr)
      layout can read typed (fun _ h => ⟨h,trivial⟩) (fun _ h => h))
    rintro _ rfl
    rw [← eq]
    exact ih ready inv localSlots forget cells anchor calls exit funds jump
  | writeView source cap good layout can args _ ih =>
    obtain ⟨v,read,typed⟩ := args.single ready
    obtain ⟨p,rest,whereAt,eq⟩ := source.locate (initial := initial) ready anchor (cells.pack bank.stock)
    rw [cap] at eq
    rw [run_body,eq]
    rcases good with restores | stops
    · apply bind_when (store_view (carry := rest) (valid := _) machine whereAt
        layout can read typed (restores l v anchor.facts read typed))
      rintro _ rfl
      rw [← eq]
      exact ih ready inv localSlots forget cells anchor calls exit funds jump
    · apply bind_when (store_view (carry := rest) (valid := HasType D _) machine
        whereAt layout can read typed typed)
      rintro _ rfl
      unfold abortsImmediately at stops
      split at stops
      · exact run_abort (allows.allows _ stops)
      · contradiction
  | @writeVariant _ _ q _ _ place _ _ src _ _ _ g x off c fields link rule mem member _ update loc layout args _ ih =>
    obtain ⟨v,read,typed⟩ := args.single ready
    have ptr := captured_base anchor link rule
    obtain ⟨rest,unique,before,after⟩ := ((cells.pack bank.stock).guards g mem).2
      (q.backing D imports base entryRegs carry pool bank initial) q.filled
    let ctx := stableFact (published D imports base entryRegs carry pool bank) initial
    let target := (savedPayload x.tag fields).render ctx
    let s := q.backing D imports base entryRegs carry pool bank initial
    have write (mark : Bool) (active : q.filled x.key = true → mark = true) (r : Pred C) :
        Triple L claim (payloadCell C D (base g.holder) x mark (s x.key) ∗ r)
          (run_statement (context_for F) F.locals (.store place src) l)
          (fun flow => given (flow = .normally l) (payloadCell C D (base g.holder) x true target ∗ r)) := by
      have valid (w : Value) (good : StillSelected D x.ty x.tag w) : (x.view true).accept D w := by
        refine ⟨good.1,trivial,?_,by simp [VariantPayload.view]⟩
        intro t tag
        have eq : t = ([],x.tag) := by simpa [VariantPayload.view] using tag
        obtain ⟨fs,rfl⟩ := good.2
        exact eq.symm ▸ ⟨_,fs,rfl⟩
      cases update with
      | whole snapshot good can =>
        have known := valid v ⟨typed,good l v anchor.facts read typed⟩
        have saved : payloadValid D x true target v := by
          refine ⟨known,?_⟩
          intro b
          cases fields with
          | nil => trivial
          | cons head tail =>
            obtain no | ⟨j,rfl,records⟩ := snapshot
            · contradiction
            exact ⟨(anchor.save inv.toFixed (show l j = some v from read) records).1,(view_valid b v known).2⟩
        exact store_view (ty := (x.view mark).ty) (prior := payloadValid D x mark (s x.key))
          machine (loc.locate anchor ptr) layout can read typed saved
      | component present part can =>
        rw [active present]
        exact part.storeCell (prior := payloadValid D x true (s x.key))
          (next := payloadValid D x true target) base machine (view_address (loc.locate anchor ptr))
          layout can read typed
          (fun w h => view_valid base w h.1) (fun w h => ⟨valid w h,fun _ => trivial⟩)
    let filled := Transfers.set q.filled x.key
    let next := replace s x.key target
    rw [run_body,before]
    apply variantShare_cases
    intro k allowed
    let marked := withGuards g.guards q.filled k
    let now := withGuards g.guards filled k
    have same : ∀ i, i ≠ x.key → s i = next i ∧ q.filled i = filled i := by
      intro i ne
      simp [next,replace,filled,Transfers.set,ne]
    obtain ⟨others,focus,rebuild⟩ := payloads_focus (C := C) (D := D) (p := base g.holder)
      (s := s) (u := marked) unique member
    have put := rebuild next now (fun i ne =>
      ⟨(same i ne).1,by simp only [marked,now,withGuards,(same i ne).2]⟩)
    have old : next x.key = target := by simp [next,replace]
    have on : now x.key = true := by simp [now,withGuards,filled,Transfers.set]
    rw [old,on] at put
    rw [variantBody,payloadShare,focus,sep_comm (selectorShare _ _ _ _ _),sep_assoc,sep_assoc]
    apply bind_when (write (marked x.key) (fun active => by simp [marked,withGuards,active])
      (others ∗ selectorShare C D base g k ∗ rest))
    rintro _ rfl
    change Triple _ _ (payloadCell C D (base g.holder) x true target ∗ _) _ _
    rw [← sep_assoc,← put,← sep_assoc,sep_comm (payloads _ _ _ _ _ _),sep_assoc]
    apply consequence _ (ih ready inv localSlots forget cells anchor calls exit funds jump) (fun _ => entails_refl _)
    change Entails _ (packed bank.stock slots next filled)
    rw [after next filled (fun i h => same i fun eq => h (eq.symm ▸ List.mem_map_of_mem member))]
    exact variantShare_restore allowed (fun _ _ h => h)
  | @readSelector _ _ q _ _ _ _ _ _ _ _ _ _ g link rule mem _ loc keep _ dest layout _ _ ih =>
    have ptr := captured_base anchor link rule
    obtain ⟨rest,unique,before,after⟩ := ((cells.pack bank.stock).guards g mem).2
      (q.backing D imports base entryRegs carry pool bank initial) q.filled
    rw [run_body,before]
    apply variantShare_cases
    intro k known
    rw [variantBody,sep_assoc]
    apply bind_when (Read.load_as (accept := (g.control [k]).accept D) (fun _ h => h.1) machine
      (loc.locate anchor ptr) layout dest).sound
    rintro _ ⟨v,⟨typed,good,_⟩,rfl⟩
    apply consequence _ (ih k known (write_ready dest typed ready) (inv.preserve keep) localSlots forget cells
      (note_after _ (anchor.write _ _) good) calls exit funds jump) (fun _ => entails_refl _)
    let s := q.backing D imports base entryRegs carry pool bank initial
    change Entails (selectorShare C D base g k ∗ _) (packed bank.stock slots s
      (withGuards g.guards q.filled k))
    rw [after s _ (fun i h => ⟨rfl,(withGuards_outside h).symm⟩)]
    apply variantShare_restore known
    intro i _ h
    simp only [withGuards,Bool.or_eq_true] at h ⊢
    exact h.elim id Or.inr
  | @writeSelector _ _ q _ _ _ _ _ _ _ _ _ g link rule mem _ loc good layout can args _ ih =>
    obtain ⟨v,read,typed⟩ := args.single ready
    have ptr := captured_base anchor link rule
    obtain ⟨rest,_,before,_⟩ := ((cells.pack bank.stock).guards g mem).2
      (q.backing D imports base entryRegs carry pool bank initial) q.filled
    rw [run_body,before]
    apply variantShare_cases
    intro k known
    rw [variantBody,sep_assoc]
    let s := q.backing D imports base entryRegs carry pool bank initial
    let carry := payloadShare C D base g s (withGuards g.guards q.filled k) ∗ rest
    rcases good with restores | stops
    · have offered := restores l v anchor.facts read
      simp only [VariantCell.writable,VariantCell.control,CellView.options,admits,
        Option.map_some,List.mem_map] at offered
      obtain ⟨j,allowed,rfl⟩ := offered
      have valid : (g.control [j]).accept D (.int g.kind (.pos j)) :=
        ⟨typed,by simp [VariantCell.control,CellView.options,admits],by simp [VariantCell.control]⟩
      apply bind_when (store_view (ty := (g.control [k]).ty) (carry := carry)
        (valid := (g.control [j]).accept D) machine (loc.locate anchor ptr)
        layout can read typed valid)
      rintro _ rfl
      apply consequence _ (ih ready inv localSlots forget cells anchor calls exit funds jump) (fun _ => entails_refl _)
      change Entails _ (packed bank.stock slots s q.filled)
      rw [before]
      exact variantShare_restore (List.mem_filter.mp allowed).1 fun i _ h =>
        Bool.or_eq_true_iff.mpr (.inl (withGuards_admitted allowed h))
    · apply bind_when (store_view (ty := (g.control [k]).ty) (carry := carry)
        (valid := HasType D _) machine (loc.locate anchor ptr) layout can read typed typed)
      rintro _ rfl
      unfold abortsImmediately at stops
      split at stops
      · exact run_abort (allows.allows _ stops)
      · contradiction
  | @readView _ _ q _ _ _ _ _ _ _ _ _ cell source keep _ dest layout _ _ ih =>
    obtain ⟨p,_,whereAt,eq⟩ := source.locate (initial := initial) ready anchor (cells.pack bank.stock)
    rw [run_body,eq]
    apply bind_when (Read.load_as (accept := cell.accept D) (fun _ h => h.1) machine
      whereAt layout dest).sound
    rintro _ ⟨v,⟨typed,good,_,observed⟩,rfl⟩
    rw [← eq]
    exact ih (write_ready dest typed ready) (inv.preserve keep) localSlots forget cells
      ((anchor.write _ _).learn (by simp [State.put,enable])
        (by simp [Denotation.update,eqb]) good (CellView.rootFact observed)) calls exit funds jump
  | @restoreUsing _ _ q a parent _ off _ _ c _ _ _ _ _ _ _ _ _ named site recover asType keep _ dest layout _ _ ih =>
    rw [run_body]
    cases site with
    | home mem filled loc =>
      obtain ⟨o,part,valid⟩ := recover.read anchor inv (fun _ _ h => h)
        (fun _ _ h => HomeOrigins.forget h)
      have fits := asType.valid valid
      apply bind_when (part.stack.readInto mem (fun _ h => loc.locate anchor h) machine
        (installed_pack inv.installed bank.stock) filled layout dest fits)
      rintro _ ⟨v,⟨typed,links⟩,rfl⟩
      refine ih (write_ready dest (fits v ⟨typed,links⟩) ready) (inv.preserve keep) localSlots forget cells
        (anchor.install _ ?_) calls exit funds jump
      intro path ref hit
      split at hit
      · exact (Means.fromSlot anchor (valid v links path) hit).before _
      · exact (valid v links path ref hit).before _
    | @guarded _ _ _ _ _ _ _ g x link rule mem member _ active loc =>
      let s := q.backing D imports base entryRegs carry pool bank initial
      let input := Origin.refined fun b v =>
        (s x.key).Holds b v ∧ (Origin.tags (q.payloadView x).tags).Holds b v
      obtain ⟨o,part,valid⟩ := recover.read (input := input) anchor inv
        (fun _ _ h => h.1) (fun _ _ h => h.2)
      have actual : PartOf D x.ty (.refined fun _ v => input.Holds base v) off c
          (.refined fun _ v => o.Holds base v) := ⟨part.fits,part.aligned,fun _ => part.decode base⟩
      obtain ⟨_,eq,_⟩ := active_payload (s := s) (u := q.filled) (cells.pack bank.stock) mem member active
      unfold payloadCell at eq
      have address := view_address (loc.locate anchor (captured_base anchor link rule))
      rw [eq]
      have fits := asType.valid valid
      apply bind_when (Read.load_into (accept := HoldsValue D base o c) fits machine
        address layout dest (actual.exposeAs (accept := payloadValid D x true (s x.key))
          (fun _ v h => ⟨h.1.1,h.2 base,(view_valid base v (payload_accepted base h)).2⟩)
          (fun _ _ h => h))).sound
      rintro _ ⟨v,⟨typed,links⟩,rfl⟩
      rw [← eq]
      exact ih (write_ready dest (fits v ⟨typed,links⟩) ready) (inv.preserve keep) localSlots forget cells
        (anchor.install _ (fun path ref hit => (valid v links path ref hit).before _)) calls exit funds jump
  | @remember _ hs q a ty c x _ _ pending _ mem full resolve keep clear _ dest layout _ _ ih =>
    rw [run_body]
    refine consequence (rememberContents (pending := pending)
      (pub := published D imports base entryRegs carry pool bank) (initial := initial)
      (installed_pack inv.installed bank.stock) (fun _ _ _ _ h => congrArg _ (localSlots _ _ _ _ h))
      mem full clear) ?_ (fun _ => entails_refl _)
    apply Rust.Proofs.unpack
    intro v
    let snap := Denotation.update initial x v
    let ctx := stableFact (published D imports base entryRegs carry pool bank) snap
    let s := (q.rememberRead a x pending).memory.realize ctx
    have part : StackPart D c (s a) 0 c (s a) := PartOf.refl.stack
    apply bind_when (part.readInto mem (fun _ h => (Projection.base resolve).locate h)
      machine (installed_pack inv.installed bank.stock) full layout dest (fun _ h => h.1))
    rintro _ ⟨w,⟨typed,held⟩,rfl⟩
    have same : some w = snap x := by
      unfold s at held
      rw [HomeOrigins.valid] at held
      simp only [State.rememberRead,HomeOrigins.update,ite_true] at held
      exact held.1 ([],.same x []) (.head _)
    simp [snap,Denotation.update,eqb] at same
    subst w
    exact ih (write_ready dest typed ready) (inv.read keep) localSlots forget cells
      ((anchor.write x v).fact (path := []) (i := x) (link := .same x [])
        (by simp [State.put,enable]) (fun _ => rfl)) calls exit funds (jump.rebase (.update keep v))
  | @load _ _ q _ _ _ _ _ _ _ _ _ _ src keep _ dest layout _ _ ih =>
    rw [run_body]
    cases src with
    | protectedCell source part =>
      obtain ⟨p,_,_,_,address,eq,allowed⟩ := source.locate (initial := initial) ready anchor (cells.pack bank.stock)
      rw [eq]
      apply bind_when (Read.load_from (accept := HasType D _) (fun _ h => h) machine
        address layout dest
        (part.exposeAs (fun b v h => view_valid b v (allowed v h)) (fun _ _ h => h.1))).sound
      rintro _ ⟨v,typed,rfl⟩
      rw [← eq]
      exact ih (write_ready dest typed ready) (inv.preserve keep) localSlots forget cells
        (anchor.write _ _) calls exit funds jump
    | home mem filled loc part =>
      apply bind_when ((HomeOrigins.stackPart part _).read mem (fun _ h => loc.locate anchor h) machine (installed_pack inv.installed bank.stock) filled layout dest)
      rintro _ ⟨v,typed,rfl⟩
      exact ih (write_ready dest typed.1 ready) (inv.preserve keep) localSlots forget cells
        (anchor.write _ _) calls exit funds jump
    | input live orig proj mem =>
      obtain ⟨_,eq⟩ := input_cell (q.backing D imports base entryRegs carry pool bank initial) (cells.pack bank.stock).cells mem q.filled
      rw [eq]
      apply bind_when (Read.load_statement machine (proj.locate anchor (anchor.1 _ (cell_member mem).1 live orig)) layout dest)
      rintro _ ⟨v,typed,rfl⟩
      rw [← eq]
      exact ih (write_ready dest typed ready) (inv.preserve keep) localSlots forget cells
        (anchor.write _ _) calls exit funds jump
    | published source loc part =>
      obtain ⟨p,_,address,eq⟩ := source.locate (initial := initial) loc anchor (cells.pack bank.stock) ready
      rw [eq]
      apply bind_when (Read.load_from (accept := HasType D _) (fun _ h => h) machine
        address layout dest part.expose).sound
      rintro _ ⟨v,typed,rfl⟩
      rw [← eq]
      exact ih (write_ready dest typed ready) (inv.preserve keep) localSlots forget cells
        (anchor.write _ _) calls exit funds jump
  | observeCell src proj tag keep ne _ dest _ _ _ reads _ ih =>
    apply src.readTag proj tag keep ne dest reads machine ready inv cells anchor
    intro k lt current ready' fixed anchored
    exact ih k lt ready' fixed localSlots forget cells anchored calls exit (by rw [(reads k lt).deposits]; exact funds) jump
  | @observeTag _ _ q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ site precise tag keep _ dest _ _ _ _ ih =>
    obtain ⟨p,atPlace,obs⟩ := site.focus
      (ctx := stableFact (published D imports base entryRegs carry pool bank) initial)
      anchor (installed_pack inv.installed bank.stock) (cells.pack bank.stock)
    rw [run_body]
    apply bind_triple (tag.observe obs atPlace precise
      (fun _ _ h => h [] (fun _ => false) initial) machine dest)
    intro flow
    apply Rust.Proofs.unpack
    intro k
    apply with_fact
    rintro ⟨lt,same,actual,rfl⟩
    have typed := (block_number (F := F) (Nat.lt_of_lt_of_le lt tag.size)).2
    exact ih k lt same actual (write_ready dest typed ready) (inv.preserve keep) localSlots forget cells
      (note_after _ (anchor.write _ _) (List.mem_singleton.mpr rfl)) calls exit funds jump
  | @tag _ hs q i place path c s _ _ _ _ chosen _ _ src tag keep _ dest _ _ _ _ ih =>
    rw [run_body]
    cases src
    case word root a d off delta t cell link rule mem loc same part word _ =>
      obtain ⟨p,_,ptr,eq⟩ := view_cell (initial := initial) anchor (cells.pack bank.stock) link rule mem
      rw [eq]
      have atTag : offset_by (offset_by p off) s.tag.start = offset_by (offset_by p cell.offset) delta := by
        simp only [offset_by,Nat.add_assoc,same]
      apply bind_when (tag.loadWord (valid := HasType D t) word machine (loc.locate anchor ptr) dest
        (by rw [atTag]; exact part.exposeAs view_valid (fun _ _ h => h.1)))
      rintro _ ⟨k,lt,rfl⟩
      rw [← eq]
      have typed := (block_number (F := F) (Nat.lt_of_lt_of_le lt tag.size)).2
      exact ih (write_ready dest typed ready) (inv.preserve keep) localSlots forget cells
        (note_after _ (anchor.write _ _) (tag_admitted lt)) calls exit funds jump
    have source : CellSource F imports hs q place i path c chosen := by assumption
    cases source with
    | protectedCell source part =>
      obtain ⟨p,_,_,_,address,eq,allowed⟩ := source.locate (initial := initial) ready anchor (cells.pack bank.stock)
      rw [eq]
      apply bind_when (tag.loadFrom (valid := HoldsValue D (fun _ => p) (viewOrigin chosen) _)
        machine address dest
        (part.exposeAs (fun b v h => view_valid b v (allowed v h)) (fun _ _ h => by cases chosen <;> exact h)))
      rintro _ ⟨k,lt,⟨fs,_,seen⟩,rfl⟩
      rw [← eq]
      have typed := (block_number (F := F) (Nat.lt_of_lt_of_le lt tag.size)).2
      apply ih (write_ready dest typed ready) (inv.preserve keep) localSlots forget cells _ calls exit funds jump
      apply note_after _ (anchor.write _ _)
      cases chosen with
      | none => exact tag_admitted lt
      | some j =>
        obtain ⟨_,_,same⟩ := Origin.tagged_iff.mp seen
        cases same
        exact List.mem_singleton.mpr rfl
    | home mem filled loc part =>
      apply bind_when (tag.home (HomeOrigins.stackPart part _) mem (fun _ h => loc.locate anchor h) machine (installed_pack inv.installed bank.stock) filled dest)
      rintro _ ⟨k,lt,_,rfl⟩
      have typed := (block_number (F := F) (Nat.lt_of_lt_of_le lt tag.size)).2
      exact ih (write_ready dest typed ready) (inv.preserve keep) localSlots forget cells
        (note_after _ (anchor.write _ _) (tag_admitted lt)) calls exit funds jump
    | input live orig proj mem =>
      obtain ⟨_,eq⟩ := input_cell (q.backing D imports base entryRegs carry pool bank initial) (cells.pack bank.stock).cells mem q.filled
      rw [eq]
      apply bind_when (tag.load (valid := HasType D _) machine
        (proj.locate anchor (anchor.1 _ (cell_member mem).1 live orig)) dest)
      rintro _ ⟨k,lt,_,rfl⟩
      rw [← eq]
      have typed := (block_number (F := F) (Nat.lt_of_lt_of_le lt tag.size)).2
      exact ih (write_ready dest typed ready) (inv.preserve keep) localSlots forget cells
        (note_after _ (anchor.write _ _) (tag_admitted lt)) calls exit funds jump
    | published source loc part =>
      obtain ⟨p,_,address,eq⟩ := source.locate (initial := initial) loc anchor (cells.pack bank.stock) ready
      rw [eq]
      apply bind_when (tag.loadFrom (valid := HasType D _) machine address dest part.expose)
      rintro _ ⟨k,lt,_,rfl⟩
      rw [← eq]
      have typed := (block_number (F := F) (Nat.lt_of_lt_of_le lt tag.size)).2
      exact ih (write_ready dest typed ready) (inv.preserve keep) localSlots forget cells
        (note_after _ (anchor.write _ _) (tag_admitted lt)) calls exit funds jump
  | @extract edge hs q i k j parent c x xs tail remember live _ src shape dest keep _ _ ih =>
    obtain ⟨v,val,typed⟩ := ready _ _ src live
    obtain ⟨fields,w,rfl,get,hw⟩ := shape.value typed val anchor.facts
    have step := assign_value (l := l) (rv := .extract (.copy i) k j) dest hw
      (by simp [evaluate,Denotation.read,val,Language.bind,eqb,get]) (fun _ => rfl)
    rw [run_body]
    simp only [late_method,is_some,reserving,bind_return step,and_then]
    have copied := anchor.copyValue x (Copied.field val get)
    have admitted : admits (q.projectedValues i k j) w := by
      unfold State.projectedValues
      cases values : q.possible i with
      | none => trivial
      | some vs =>
        obtain ⟨_,v,mem,eq⟩ := anchor.facts.known _ _ values
        cases Option.some.inj (eq.symm.trans val)
        exact List.mem_filterMap.mpr ⟨_,mem,by simp [follow,get]⟩
    unfold State.extract at ih
    split at ih
    · next h =>
        refine ih (write_ready dest hw ready) (inv.preserve keep) localSlots forget cells ?_ calls exit funds jump
        apply Anchored.noted _ (by simp [State.record,State.rawExtract,State.readAt,enable])
          (by simp [Denotation.update,eqb]) admitted
        apply copied.fact (by simp [State.put,enable])
        intro _
        simp [Denotation.update,eqb,h.2,follow,val,get]
    · exact ih (write_ready dest hw ready) (inv.preserve keep) localSlots forget cells
        (note_after _ copied admitted) calls exit funds jump
  | @shift _ _ _ x a d off _ _ _ _ usage source delta _ dest keep _ _ _ _ ih =>
    obtain ⟨p,read,typed⟩ := source.pointer ready anchor inv.installed cells.guards
    have pos : l d = some (.int (signed_word D.target) (.pos off)) :=
      anchor.facts.number _ _ _ _ delta
    have bounds : (offset_by p off).address ≠ 0 ∧ p.address + off < address_space D.target :=
      pointer_bounds typed
    have moved : moved_by (context_for F) p (.pos off) = offset_by p off := by
      simp [moved_by,offset_by,context_for,Integers.add,Integers.modulo,Nat.mod_eq_of_lt bounds.2]
    have step := assign_value (l := l) (rv := .intrinsic .offset [.copy a,.copy d]) dest
      (eraseNonNull typed) (by
        simp only [evaluate,Language.traverse,Denotation.read,read,pos,Language.bind]
        change intrinsic_action (context_for F) .offset [.ptr p,.int (signed_word D.target) (.pos off)] = _
        simp only [intrinsic_action,moved]
        change cond (eqb_IntTy (signed_word D.target) (signed_word D.target)) _ _ = _
        unfold signed_word; split <;> rfl) (fun _ => rfl)
    rw [run_body]
    simp only [late_method,is_some,reserving,bind_return step,and_then]
    cases usage with
    | value retain =>
      apply ih (write_ready dest (eraseNonNull typed) ready) (inv.preserve keep) localSlots forget cells _ calls exit funds jump
      cases retain
      · apply anchor.install (refs := nonzeroLink)
        rintro (_ | ⟨_,_⟩) r eq
        · cases Option.some.inj eq
          exact ⟨_,rfl,bounds.1⟩
        · contradiction
      · exact anchor.shift read bounds.1
    | share =>
      apply ih (write_ready dest (eraseNonNull typed) ready) (inv.preserve keep) localSlots forget cells _ calls exit funds jump
      apply anchor.install (refs := nonzeroLink)
      rintro (_ | ⟨_,_⟩) r eq
      · cases Option.some.inj eq
        exact ⟨_,rfl,bounds.1⟩
      · contradiction
    | @interval i path len cut h t rest act xs live _ link _ _ _ _ _ _ _ =>
      apply ih (write_ready dest (eraseNonNull typed) ready) (inv.preserve keep) localSlots forget cells _ calls exit funds jump
      apply anchor.install (refs := advancedLink i [(0,0)] off)
      rintro (_ | ⟨_,_⟩) r eq
      · cases Option.some.inj eq
        exact ⟨⟨_,rfl,bounds.1⟩,fun _ => ⟨p,(anchor.facts.same _ _ _ _ link live).symm.trans read,rfl⟩⟩
      · contradiction
    | @derived i path ref alias _ =>
      apply ih (write_ready dest (eraseNonNull typed) ready) (inv.preserve keep) localSlots forget cells _ calls exit funds jump
      obtain ⟨_,v,ptr,root,eq⟩ := anchor.2.1 _ [] _ (State.address_link (State.placeAlias_alias alias))
      change l a = some (.ptr v) at ptr
      cases Option.some.inj (ptr.symm.trans read)
      apply anchor.point (ref := {ref with offset := ref.offset + off})
      refine ⟨root,fun r get => ?_⟩
      simp [eq r get,offset_by,Nat.add_assoc]
  | @cursor _ _ q i r a idx x ty c _ _ _ _ region each data position _ _ slot res layout dest keep _ ih =>
    obtain ⟨active,input,held⟩ := region.origin anchor
    obtain ⟨v,read,_⟩ := ready a _ slot (anchor.2.1 _ _ _ data).1
    have head := (anchor.facts.same _ _ _ _ data active).symm.trans read
    obtain ⟨k,n,bound,number,len,_⟩ := position l anchor.facts active
    have valid := held v n head len
    unfold PublishedElements at valid
    rw [each] at valid
    obtain ⟨p,rfl,element⟩ := valid k bound
    have extent := indexed_extent element
    let stride := (layout_for D r.element).size
    have ptr : HasType D (.scalar .non_null) (.ptr (offset_by p (k * stride))) := by
      simpa [offset_by] using extent 0 (Nat.zero_le _)
    have atIndex : l idx = some (usize_value (context_for F) k) := number
    have step := borrow_statement (locate_slice read atIndex res layout ptr) ptr dest
    rw [run_body]
    simp only [late_method,is_some,reserving,bind_return step,and_then]
    apply ih (write_ready dest ptr ready) (inv.preserve keep) localSlots forget cells _ calls exit funds jump
    apply anchor.install (refs := elementLink i r (unsigned_word D.target) stride (q.regionPosition i idx r))
    rintro (_ | ⟨b,path⟩) link found
    · cases Option.some.inj found
      exact fun _ => ⟨p,k,n,head,len,bound,rfl,State.regionPosition_valid anchor.facts active number len⟩
    · contradiction
  | @recode _ _ _ i x _ _ rv _ refs _ _ _ _ _ _ _ shape view args checked dest keep output _ ih
    =>
    obtain ⟨v,read,input⟩ := args.one ready
    obtain ⟨typed,facts⟩ := view.valid anchor read input
    obtain ⟨w,typed,eq,transport⟩ := checked l v read typed facts
    have early : late_method (.assign x rv) = none := by
      cases rv <;> first | rfl | contradiction
    have step := assign_value (rv := rv) dest typed eq (run_pure shape w)
    rw [run_body]
    simp only [early,is_some,reserving,bind_return step,and_then]
    have after := write_ready dest typed ready
    have installed := inv.preserve (v := w) keep
    have linked := anchor.copyValue (v := w) (refs := refs) x (by
      intro p ref hit
      obtain ⟨old,prior,same⟩ := transport p ref hit
      exact .inl ⟨i,old,prior,by rw [read]; exact same⟩)
    cases output with
    | scratch => exact ih after installed localSlots forget cells linked calls exit funds jump
    | visible target =>
      cases target with
      | register => exact ih after installed localSlots forget cells linked calls exit funds jump
      | home mem resolve layout can =>
        obtain ⟨_,address,_,home⟩ := installed_pack installed.installed bank.stock _ _ _ mem
        exact write_saved machine home address resolve layout can linked installed.toFixed
          (by simp [Denotation.update,eqb]) typed
          (ih after installed localSlots forget cells (linked.forgetHome _) calls exit funds jump)
  | @reset _ homes q x a c _ _ addr _ _ _ mem _ _ keep _ src dest kind resolve layout size align spill read typed _ ih =>
    obtain ⟨p,loc,⟨pos,bound⟩,home⟩ := installed_pack inv.installed bank.stock _ _ _ mem
    have valid : HasType D (.scalar .non_null) (.ptr p) := address_type pos (by omega)
    have ptr : HasType D addr (.ptr p) := by
      rcases kind with rfl | rfl
      · exact eraseNonNull valid
      · exact valid
    have step := borrow_statement ((Projection.base (i := a) src).locate loc) ptr dest
    rw [run_body]
    simp only [late_method,is_some,reserving,bind_return step,and_then]
    have weaker : Entails
        (slots (q.backing D imports base entryRegs carry pool bank initial) q.filled)
        (slots ((q.vacate a x).backing D imports base entryRegs carry pool bank initial) (q.vacate a x).filled) := by
      apply forget
      intro h _
      constructor
      · exact fun ok => (Bool.and_eq_true_iff.mp ok).2
      · change Origin.Implies _ (replace _ a .value h.1)
        unfold replace
        split
        · exact fun _ _ _ => trivial
        · exact fun _ _ ok => ok
    refine consequence (Assertions.frame (entails_refl bank.stock) weaker) ?_ (fun _ => entails_refl _)
    apply reset_slot machine home (by simp [State.vacate]) (by simp [Denotation.update,eqb,offset_by])
      resolve layout size align spill read typed
    have saved := anchor.install (refs := untracked) (v := .ptr p) x (fun _ _ h => nomatch h)
    exact ih (write_ready dest ptr ready) (inv.preserve keep) localSlots forget cells
      (saved.forgetHome a) calls exit funds jump
  | @address _ _ _ _ _ _ _ _ _ _ c _ adr _ _ dest kind keep _ ih =>
    apply adr.use (initial := initial) ready anchor (cells.pack bank.stock).cells (installed_pack inv.installed bank.stock) (cells.pack bank.stock).guards
    intro p _ loc located nonnull
    have typed : HasType D c (.ptr p) := by
      rcases kind with rfl | rfl
      · exact nonnull
      · exact eraseNonNull nonnull
    have step := borrow_statement located typed dest
    rw [run_body]
    simp only [late_method,is_some,reserving,bind_return step,and_then]
    exact ih (write_ready dest typed ready) (inv.preserve keep) localSlots forget cells
      (anchor.point _ loc) calls exit funds jump
  | @borrow _ _ q x i path a _ _ _ _ _ _ ref _ _ label adr _ use _ dest keep output _ ih =>
    apply adr.use (initial := initial) ready anchor (cells.pack bank.stock).cells (installed_pack inv.installed bank.stock) (cells.pack bank.stock).guards
    intro p _ loc located nonnull
    have typed := use.typed nonnull
    have step := borrow_statement located typed dest
    rw [run_body]
    simp only [late_method,is_some,reserving,bind_return step,and_then]
    have after := write_ready dest typed ready
    have installed := inv.preserve (v := .ptr p) keep
    cases output with
    | register => exact ih after installed localSlots forget cells (anchor.point _ loc) calls exit funds jump
    | home member resolve layout can =>
      obtain ⟨_,address,_,home⟩ := installed_pack installed.installed bank.stock _ _ _ member
      exact write_saved machine home address resolve layout can
        (anchor.point x loc) installed.toFixed
        (by simp [Denotation.update,eqb]) typed
        (ih after installed localSlots forget cells ((anchor.point _ loc).forgetHome _) calls exit funds jump)
  | @pointerCopy _ _ q _ _ x y _ _ _ identity origin _ _ _ _ live src dest keep _ ih =>
    obtain ⟨v,val,typed⟩ := ready _ _ src live
    obtain ⟨ptr,rfl⟩ := pointer_of_non_null typed
    obtain ⟨t,dst,ok⟩ : ∃ t, local_type F x = some t ∧ HasType D t (.ptr ptr) :=
      dest.elim (fun h => ⟨_,h,eraseNonNull typed⟩) (fun h => ⟨_,h,typed⟩)
    have step := assign_value (l := l) (rv := .operand (.copy y)) dst ok
      (by simp [evaluate,Denotation.read,val]) (fun _ => rfl)
    rw [run_body]
    simp only [late_method,is_some,reserving,bind_return step,and_then]
    apply ih (write_ready dst ok ready) (inv.preserve keep) localSlots forget cells _ calls exit funds jump
    cases identity with
    | true =>
      apply anchor.point
      refine ⟨.inl live,?_⟩
      intro r get
      cases Option.some.inj (val.symm.trans get)
      rfl
    | false =>
      apply anchor.install (refs := q.inspectedLinks y origin)
      rcases inspectedLinks_cases q y origin with erase | saved
      case inr =>
        rcases saved with ⟨_,_,_,_,old,links⟩ | ⟨_,_,_,_,old,links⟩ | ⟨_,_,_,_,old,links⟩
        all_goals
          rw [links]
          rintro (_ | ⟨_,_⟩) r eq
          · cases Option.some.inj eq
            have known := (anchor.2.1 _ [] _ old).2
            rw [val] at known
            exact known
          · contradiction
      rw [erase]
      rintro (_ | ⟨_,_⟩) r eq
      · have nz : ptr.address ≠ 0 := by
          obtain ⟨_,_,enc⟩ := typed
          change only_if (leb 1 ptr.address && ltb ptr.address (address_space D.target)) _ = some _ at enc
          intro zero
          simp [zero,only_if,leb] at enc
        cases origin with
        | none => cases Option.some.inj eq; exact ⟨ptr,rfl,nz⟩
        | some a =>
          obtain ⟨i,r,path⟩ := a
          cases Option.some.inj eq
          exact ⟨ptr,rfl,nz⟩
      · contradiction
  | viaOwner _ _ ih | payloadWrite _ _ _ _ ih => exact ih ready inv localSlots forget cells anchor calls exit funds jump
  | weakenFacts weaker _ ih =>
    refine ih ready inv localSlots forget cells ⟨anchor.1,?_,anchor.2.2⟩ calls exit funds jump
    intro i path ref h
    rcases weaker i path ref h with same | ⟨rfl,nonzero⟩
    · exact anchor.2.1 i path ref same
    · have val := anchor.facts.nonzero i path nonzero
      simp only [Option.any_eq_true] at nonzero
      obtain ⟨old,get,_⟩ := nonzero
      exact ⟨(anchor.2.1 i path old get).1,val⟩
  | activate _ _ ih => exact ih ready inv localSlots forget cells anchor calls exit funds jump
  | @relay _ _ _ x y _ _ _ _ _ _ _ live src dest keep _ _ _ ih =>
    obtain ⟨v,val,typed⟩ := ready _ _ src live
    have step := assign_value (l := l) (rv := .operand (.copy y)) dest typed
      (by simp [evaluate,Denotation.read,val]) (fun _ => rfl)
    rw [run_body]
    simp only [late_method,is_some,reserving,bind_return step,and_then]
    exact ih (write_ready dest typed ready) (inv.preserve keep) localSlots forget cells
      (anchor.copyValue x (fun path _ eq => .inl ⟨y,path,eq,by rw [val]⟩)) calls exit funds jump
  | @value _ _ _ x rv _ _ _ c fact _ _ _ _ _ shape verified args dest keep commit _ ih =>
    obtain ⟨vs,read,typed⟩ := args.evaluate ready
    apply (verified l vs anchor.facts read typed).assign shape dest
    intro v ok
    have installed := anchor.install (v := v) (refs := valueLinks fact) x (by
      intro p ref eq
      cases fact with
      | none => contradiction
      | some path =>
        simp [valueLinks,nonzeroAt] at eq
        obtain ⟨rfl,rfl⟩ := eq
        exact ok.2 p rfl)
    cases commit <;>
      exact ih (write_ready dest ok.1 ready) (inv.preserve keep) localSlots forget cells installed calls exit funds jump
  | observe _ _ _ ih => exact ih ready inv localSlots forget cells anchor calls exit funds jump
  | diverge declared args dest excluded =>
    obtain ⟨vs,read,typed⟩ := args.evaluate ready
    apply invoke_transfer (args := {imports with returns :=
      fun callee => (imports.returns callee).backed D carry})
      ((calls _ _).frame (B := bank.stock) _ _ _ declared _ typed) rfl rfl rfl read dest
    exact fun v ty ok => False.elim (excluded _ _ _ anchor.facts read typed ty (ResultRule.of_backed ok))
  | @guarded _ _ q _ x _ id _ _ _ c _ _ _ tests cell cap declared rule checked args dest keep output _ ih =>
    obtain ⟨vs,read,typed⟩ := args.evaluate ready
    apply invoke_transfer (args := {imports with returns :=
      fun callee => (imports.returns callee).backed D carry})
      ((calls _ _).frame (B := bank.stock) _ _ _ declared _ typed) rfl rfl rfl read dest
    intro v hv result
    change ((imports.returns ⟨id,[]⟩).backed D carry).Holds D c vs v at result
    rw [rule] at result
    obtain ⟨p,ptr,g,mem,extent,rest,split⟩ := result (anchor.matchesTags checked read)
    cases List.mem_singleton.mp mem
    simp only [rule,ResultRule.resources,emp_sep]
    have linked := anchor.install (v := v) (refs := protectedLink cell cap) x (by
      rintro (_ | ⟨_,_⟩) ref eq
      · cases Option.some.inj eq
        exact ⟨p,rest,congrArg some ptr,extent rfl,split⟩
      · contradiction)
    have after := write_ready dest hv ready
    have installed := inv.preserve (v := v) keep
    cases output with
    | register => exact ih after installed localSlots forget cells linked calls exit funds jump
    | home member resolve layout can =>
      obtain ⟨_,address,_,home⟩ := installed_pack installed.installed bank.stock _ _ _ member
      exact write_saved machine home address resolve layout can linked installed.toFixed
        (by simp [Denotation.update,eqb]) hv
        (ih after installed localSlots forget cells (linked.forgetHome _) calls exit funds jump)
  | @prepareCases _ _ _ _ stmt _ _ _ _ _ _ _ _ _ _ _ op predict args dest keep _ _ split _ ih =>
    obtain ⟨vs,read,typed⟩ := args.evaluate ready
    apply op.run (entryRegs := entryRegs) (base := base) bank anchor.facts read typed dest ((calls _ _).frame (B := bank.stock)) ((cells.pack bank.stock).preserves allows _ _)
    intro extra v hv provided result returned announced
    rw [← sep_assoc]
    refine consequence (Assertions.frame (entails_refl (extra ∗ bank.stock)) (forget.grow extra stmt v _))
      ?_ (fun _ => entails_refl _)
    have linked := ((anchor.grow extra stmt v).record _ (op.produced read result anchor.2.2 anchor.tracks)
      announced (predict.sound anchor ready funds read typed result returned))
    obtain ⟨r,mem,observed⟩ := split _ _ _ anchor.facts read typed result
    simp only [State.refined_live,State.refined_remembered,State.refined_filled,State.backing,State.refined_memory,State.refined_deposits] at ih
    apply ih r mem (bank := bank.grow extra stmt v) (write_ready dest hv ready) (inv.preserve keep) localSlots forget cells _ calls exit (funds.grow provided) jump
    apply Anchored.refineCases _ observed
    exact linked
  | @classify _ _ _ _ _ _ stmt _ _ _ _ _ _ _ _ _ _ waiting op predict _ args dest keep output split _ ih =>
    obtain ⟨vs,read,typed⟩ := args.evaluate ready
    apply op.run (entryRegs := entryRegs) (base := base) bank anchor.facts read typed dest ((calls _ _).frame (B := bank.stock)) ((cells.pack bank.stock).preserves allows _ _)
    intro extra v hv provided result returned announced
    rw [← sep_assoc]
    refine consequence (Assertions.frame (entails_refl (extra ∗ bank.stock)) (forget.grow extra stmt v _))
      ?_ (fun _ => entails_refl _)
    have after := write_ready dest hv ready
    have installed := inv.preserve (v := v) keep
    have linked := ((anchor.grow extra stmt v).record _ (op.produced read result anchor.2.2 anchor.tracks)
      announced (predict.sound anchor ready funds read typed result returned))
    obtain ⟨r,mem,observed⟩ := split _ _ _ anchor.facts read typed result
    simp only [State.refined_live,State.refined_remembered,State.refined_filled,State.backing,State.refined_memory,State.refined_deposits] at ih
    cases output with
    | register => exact ih r mem after installed localSlots forget cells (by refine Anchored.refineCases ?_ observed; exact linked.withPending waiting) calls exit (funds.grow provided) jump
    | home member resolve layout can =>
      obtain ⟨_,address,_,home⟩ := installed_pack installed.installed (extra ∗ bank.stock) _ _ _ member
      exact write_saved machine home address resolve layout can linked installed.toFixed
        (by simp [Denotation.update,eqb]) hv
        (ih r mem after installed localSlots forget cells (by refine Anchored.refineCases ?_ observed; exact linked.forgetHome _) calls exit (funds.grow provided) jump)
  | @report edge homes q dst tag x callee ops inputs params status payload reads success q' normal afterStore
      unwind xs ys onSuccess onFailure a b owned op args decode dest disc value keep kd kt kx rows output _ _ yes no =>
    obtain ⟨normalJump,unwindJump⟩ := jump.report rows
    obtain ⟨vs,read,typed⟩ := args.evaluate ready
    rw [callReport]
    apply op.run (entryRegs := entryRegs) (base := base) bank anchor.facts read typed dest ((calls _ _).frame (B := bank.stock)) ((cells.pack bank.stock).preserves allows _ _)
    intro extra v hv provided _ _ origin
    rw [← sep_assoc]
    refine consequence (Assertions.frame (entails_refl (extra ∗ bank.stock)) (forget.grow extra (.call dst callee ops) v _))
      ?_ (fun _ => entails_refl _)
    obtain ⟨r,rfl,payloadType⟩ := decode v hv
    have bits : (if r.isSome then 1 else 0) < 2^32 := by split <;> decide
    have tagType := (block_number (F := F) bits).2
    have test := assign_value (l := Denotation.update l dst (outcome status r))
      (rv := .variant_of (.copy dst)) disc tagType
      (by cases r <;> simp [evaluate,Denotation.read,Denotation.update,eqb,outcome,Language.bind])
      (fun _ => rfl)
    have live := write_ready disc tagType (write_ready dest hv ready)
    have installed := (inv.preserve (v := outcome status r) kd).preserve
      (v := .int .u32 (.pos (if r.isSome then 1 else 0))) kt
    have same := ((anchor.grow extra (.call dst callee ops) (outcome status r)).write dst (outcome status r)).write tag
      (.int .u32 (.pos (if r.isSome then 1 else 0)))
    rw [run_body]
    simp only [late_method,is_some,reserving,bind_return test,and_then]
    cases r with
    | none =>
      apply dispatch_step (v := .int .u32 (.pos 0)) (k := 0)
        (by simp [Denotation.update,eqb]) rfl
      exact no live installed localSlots forget cells same calls exit (funds.grow provided) unwindJump
    | some w =>
      apply dispatch_step (v := .int .u32 (.pos 1)) (k := 1)
        (by simp [Denotation.update,eqb]) rfl
      let y := outcomeLocals l dst tag status (some w)
      have hw := payloadType w rfl
      have take := assign_value (l := y) (rv := .extract (.copy dst) 1 0) value hw
        (by simp [evaluate,Denotation.read,y,outcomeLocals,Denotation.update,eqb,keep,outcome,
          Language.bind,to_values,from_values]) (fun _ => rfl)
      change Triple _ _ _ (run_body _ _ (.assign x (.extract (.copy dst) 1 0) ⨾ afterStore) y) _
      rw [run_body]
      simp only [late_method,is_some,reserving,bind_return take,and_then]
      have after := write_ready value hw live
      have saved := installed.preserve (v := w) kx
      have linked := same.install (x := x) (v := w) (refs := outcomeLinks callee (if owned then some x else none)) (by
        intro path ref eq
        cases callee with
        | function id gs =>
          cases gs <;> try contradiction
          cases owned <;> cases path <;> cases Option.some.inj eq
          · exact ⟨_,origin.1 id ops rfl,by simp [follow,outcome,to_values,from_values]⟩
          · exact ⟨_,origin.1 id ops rfl,by simp [follow,outcome,to_values,from_values]⟩
          · exact ⟨⟨_,origin.1 id ops rfl,by simp [follow,outcome,to_values,from_values]⟩,
              fun ne => (ne rfl).elim⟩
          · exact ⟨_,origin.1 id ops rfl,by simp [follow,outcome,to_values,from_values]⟩
        | _ => contradiction)
      cases output with
      | scratch => exact yes after saved localSlots forget cells linked calls exit (funds.grow provided) normalJump
      | visible bound =>
        cases bound with
        | register => exact yes after saved localSlots forget cells linked calls exit (funds.grow provided) normalJump
        | home member resolve layout can =>
          obtain ⟨_,address,_,home⟩ := installed_pack saved.installed (extra ∗ bank.stock) _ _ _ member
          exact write_saved machine home address resolve layout can linked saved.toFixed
            (by simp [Denotation.update,eqb]) hw
            (yes after saved localSlots forget cells (linked.forgetHome _) calls exit (funds.grow provided) normalJump)
  | eliminate op args dest empty =>
    obtain ⟨vs,read,typed⟩ := args.evaluate ready
    exact op.run (entryRegs := entryRegs) (base := base) bank anchor.facts read typed dest ((calls _ _).frame (B := bank.stock)) ((cells.pack bank.stock).preserves allows _ _) fun _ v hv _ _ _ _ => (empty v hv).elim
  | @ret _ _ _ op _ _ args =>
    obtain ⟨vs,read,typed⟩ := args.evaluate ready
    cases typed with
    | cons hv tail =>
      cases tail
      apply Instructions.body_sound
      apply Instructions.body_return (op := op) _ (by
        rw [packed,sep_comm]
        exact Assertions.discard.then' (exit _ _ _ hv))
      cases h : Denotation.read (context_for F) l op <;>
        simp [Language.traverse,h,Language.bind] at read
      exact congrArg some read

  | expand _ _ ih => exact ih ready inv localSlots forget cells anchor calls exit funds jump
  | discard _ _ _ ih => exact ih ready inv localSlots forget cells anchor calls exit funds jump
  | @inconsistent _ _ q _ _ i _ _ mem filled conflict =>
    obtain ⟨_,_,_,home⟩ := installed_pack inv.installed bank.stock _ _ _ mem
    let pub := published D imports base entryRegs carry pool bank
    obtain ⟨_,before,_⟩ := home (q.memory.realize (stableFact pub initial)) q.filled
    rw [before,filled]
    refine consequence (Q := post) (P := given False emp) ?_ ?_ (fun _ => entails_refl _)
    · intro view heap own
      obtain ⟨_,_,_,⟨_,⟨_,_,v,_,_,prior⟩,_⟩,_⟩ := own
      rw [q.memory.valid] at prior
      have consistent : (q.memory.entry i).consistent = true := by
        apply List.all_eq_true.mpr
        rintro ⟨trail,k⟩ seen
        exact SlotOrigin.admits_of_seen (fun _ _ h => h [] (fun _ => false) initial)
          prior (Origin.observed (SlotOrigin.forget prior) _ seen)
      exact Bool.noConfusion (conflict.symm.trans consistent)
    · apply with_fact
      exact False.elim
  | @impossible _ _ q _ required empty =>
    cases required with
    | register live ty =>
      obtain ⟨v,_,typed⟩ := ready _ _ ty live
      exact (empty v typed).elim
    | cell mem =>
      obtain ⟨rest,eq⟩ := input_cell (q.backing D imports base entryRegs carry pool bank initial)
        (cells.pack bank.stock).cells mem q.filled
      rw [eq]
      refine consequence (Q := post) (P := given False emp) ?_ ?_ (fun _ => entails_refl _)
      · intro view heap own
        obtain ⟨_,_,_,⟨_,_,_,⟨_,_,v,_,typed⟩,_⟩,_⟩ := own
        exact (empty v typed).elim
      · apply with_fact
        exact False.elim
  | @branch edge hs q x reads xs yes no tail args _ _ hit miss =>
    obtain ⟨v,get,_,_,enc⟩ := args.single ready
    obtain ⟨bit,rfl⟩ : ∃ bit, v = .bool bit := by
      cases v <;> first | exact ⟨_,rfl⟩ | contradiction
    rw [run_body]
    simp only [late_method,is_some,reserving,run_statement,get,Language.bind,as_bool]
    rw [bind_return (a := bit) rfl]
    cases bit
    · exact run_append (miss (anchor.allowsBool get) ready inv localSlots forget cells (anchor.tested get) calls exit funds jump)
    · exact run_append (hit (anchor.allowsBool get) ready inv localSlots forget cells (anchor.tested get) calls exit funds jump)
  | choose args _ ih =>
    obtain ⟨v,get,_,_,enc⟩ := args.one ready
    have bits : ∃ n, as_bits v = some n := by
      cases v <;> first | exact ⟨_,rfl⟩ | contradiction
    obtain ⟨k,hk⟩ := bits
    rw [run_body]
    simp only [late_method,is_some,reserving,run_statement,Denotation.read,get,Language.bind,hk]
    rw [bind_return (a := k) rfl,select_block]
    exact run_append (ih k (anchor.selects get hk) ready inv localSlots forget cells
      (anchor.chosen get hk) calls exit funds jump)
  | @abort _ _ _ kind _ _ permitted _ _ =>
    exact run_abort (allows.allows (.abort kind) permitted)
  | @jump edge hs q pc k reg keep free _ bound ok =>
    apply trailing_skip rfl
    apply Triple.of_ret (run_toBlock reg bound)
    apply jump.1 bank none _ _ _ _ ok initial (.refl _ _) funds _ (inv.dead keep free) (anchor.preserve free keep)
    · exact ⟨.int .u32 (.pos k),by simp [Denotation.update,eqb],
        congrArg some (Nat.mod_eq_of_lt bound)⟩
    · intro i c t h
      have ne : i ≠ pc := by rintro rfl; simp [free] at h
      simpa [Denotation.update,eqb,ne] using ready i c t h

theorem executeWith {imports n xs cursor cycles} {P carry : Pred C}
    (program : Linear.Program F imports n [] (startWith n cursor) xs code cycles)
    (machine : L.machine_state = machine_state C m) (target : L.target = D.target)
    (allow : cycles = true → CyclePermission L claim carry)
    (allows : OperationContracts L claim imports carry)
    (ready : Ready F (start n).live l) (calls : CallContracts D L claim imports P carry)
    (cells : Cells D imports base (fun _ _ => P) carry)
    (nested : NestedCells D imports base P) (fixed : imports.variants = [])
    (anchor : ∀ i ∈ imports.roots, (start n).live i → (start n).original i → l i = some (.ptr (base i))) :
    Triple L claim P (run_body (context_for F) F.locals code l)
      (fun flow => given (∃ v, HasType D F.result v ∧ flow = .returning v) P) := by
  have same : packed emp (fun _ _ => P) values (start n).filled = P := emp_sep _
  conv => arg 3; rw [← same]
  obtain ⟨rest,split⟩ := cells.carried (sources := values) (start n).filled
  apply Segment.run (entryRegs := l) (initial := l) program (bank := .empty) (base := base) (slots := fun _ _ => P)
    machine target allows ready ⟨⟨by simp [Installed],by simp⟩,fun _ _ _ => rfl⟩ (by intro s t u v h; rfl)
    (fun _ _ _ _ _ => entails_refl _)
    ⟨cells,nested,(fun _ _ => ⟨emp,(sep_emp _).symm⟩),by simp [fixed,Guarded],
      ⟨rest,split.trans (sep_comm _ _)⟩⟩
    ⟨anchor,by simp [State.begin,startWith,start,State.knows,untracked]⟩ (fun _ _ => calls) _ (Supply.start cycles) (noTransfers allow)
  exact fun _ _ v ty _ _ h => ⟨⟨v,ty,rfl⟩,h⟩

theorem execute {n xs cursor cycles} {P : Pred C}
    (program : Linear.Program F .empty n [] (startWith n cursor) xs code cycles)
    (machine : L.machine_state = machine_state C m) (target : L.target = D.target)
    (allow : cycles = true → CyclePermission L claim P)
    (ready : Ready F (start n).live l) :
    Triple L claim P (run_body (context_for F) F.locals code l)
      (fun flow => given (∃ v, HasType D F.result v ∧ flow = .returning v) P) := by
  refine executeWith (base := fun _ => ⟨0,.no_provenance⟩) (carry := P) program machine target allow
    (.empty rfl (fun _ => rfl)) ready (fun _ _ _ h => False.elim h) ?_ (by simp [NestedCells,RegisterTypes.empty]) rfl (by simp [RegisterTypes.empty])
  exact fun _ _ => ⟨fun _ _ => emp,emp,by simp [RegisterTypes.empty],
    by simp [RegisterTypes.empty,bundle]⟩

end Rust.Storage.Linear
