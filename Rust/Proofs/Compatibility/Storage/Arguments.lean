-- Local: recover typed arguments in order from checked reads of physical stack homes.
module

public import Rust.Proofs.Compatibility.Storage.Slices
public import Rust.Proofs.Compatibility.Control.Calls
public import Rust.Logic.Typing.Storage.Arguments

@[expose] public section
namespace Rust.Storage
open Rattle Rattle.Language Rattle.Assertions Rattle.Denotation Rattle.Triples
open Rattle.Triples.State Rattle.Sep.Statements Rust.References Rust.Transfers Rust.Proofs
open Rust.Borrow.Flow Rust.Borrow.Places Rust.Compatibility

variable {base : Local → Pointer} {origins : List Origin} {used : List Local}
  {C : Type} {carry : Pred C} {D : Declarations} {F : Frame D} {L : Logic (space C)}
  {m : RunClaims} {claim : Claim} {args : RegisterTypes} {homes : Homes}
  {sources : Sources} {slots : Slots C} {init : Local → Bool} {l : Locals}
  {post : Flow → Pred C} {params : List Concrete} {regs : List Local}
  {events rest : List Borrow.Places.Event} {prep : Body → Body} {tail : Body}

/-- Moves and copies are ordinary observations of the selected stack bytes. -/
theorem Gather.select {i place path x c o move cs xs before}
    (bound : i < F.locals.length) (sel : Selection F homes sources i place path c o)
    (keep : Preserves homes x) (fresh : x ∉ used) (layout : HasLayout D c)
    (dest : local_type F x = some c)
    (rest : Gather F args homes sources (x :: used) cs regs origins xs before)
    : Gather F args homes sources used (c :: cs) (x :: regs) (o :: origins)
        ((i,⟨path,readMode move⟩) :: xs)
        (fun tail => .assign x (.load place) ⨾ before tail) :=
  .observe (.inl (by cases move <;> simp [ReadMode,readMode])) bound sel keep fresh layout
    dest rest

/-- Specialize the projection rule to a whole home. -/
theorem Gather.load {i a x c ty move cs xs before}
    (bound : i < F.locals.length) (home : (i,a,c) ∈ homes)
    (keep : Preserves homes x) (fresh : x ∉ used)
    (typeOf : concrete (context_for F) ty = some c)
    (layout : HasLayout D c) (dest : local_type F x = some c)
    (rest : Gather F args homes sources (x :: used) cs regs origins xs before)
    : Gather F args homes sources used (c :: cs) (x :: regs) (sources i :: origins)
        ((i,⟨[],readMode move⟩) :: xs)
        (fun tail => .assign x (.load (.deref (.copy a) ty)) ⨾ before tail) :=
  .select bound (.whole home typeOf) keep fresh layout dest rest

theorem Gather.writes
    (gather : Gather F args homes sources used params regs origins events prep)
    (init : Local → Bool) (xs : List Borrow.Places.Event)
    : Storage.writes init (events ++ xs) = Storage.writes init xs := by
  have read (i : Local) (path : Path) (move : Bool) (ys : List Borrow.Places.Event)
      : Storage.writes init ((i,⟨path,readMode move⟩) :: ys) = Storage.writes init ys := by
    funext k
    by_cases eq : i = k <;> cases move <;>
      simp [Storage.writes,onLocal,eq,readMode,wholeWrite]
  induction gather with
  | nil => rfl
  | literal => assumption
  | slice _ _ _ _ _ _ ih =>
      erw [List.cons_append,List.cons_append,read _ _ false,read,ih]
  | observe mode _ _ _ _ _ _ _ ih =>
      rw [List.cons_append,← ih]
      funext k
      rcases mode with (rfl | rfl) | rfl | ⟨rfl,_⟩ <;> simp [Storage.writes,onLocal,wholeWrite]
  | through _ _ _ _ _ _ ih =>
      rw [List.cons_append,read,ih]

theorem Gather.run
    (gather : Gather F args homes sources used params regs origins events prep)
    (machine : L.machine_state = machine_state C m)
    (cells : Cells D args base slots carry) (inv : Installed D base homes slots l)
    (valid : Initialized F init (reads (events ++ rest)))
    (next
      : ∀ l',
          Installed D base homes slots l'
          → (∀ x, x ∈ used → l' x = l x)
          → ∀ vs,
              Language.traverse (Denotation.read (context_for F) l')
                  (regs.map Operand.copy)
                = some vs
              → ArgumentTypes D params vs
              → Origins base origins vs
              → Initialized F init (reads rest)
              → Triple L claim (slots sources init)
                  (run_body (context_for F) F.locals tail l') post)
    : Triple L claim (slots sources init)
        (run_body (context_for F) F.locals (prep tail) l) post := by
  induction gather generalizing l with
  | nil =>
      exact next _ inv (fun _ _ => rfl) [] rfl .nil (by intro n i get; simp at get) valid
  | @observe i place path x c o action cs regs xs pre used origins mode bound sel keep fresh layout dest _ ih
    =>
      rw [List.cons_append,reads_cons] at valid
      obtain ⟨ready,more⟩ := (on_observe (mode.imp_right (fun h => h.imp_right And.left)) bound).mp valid
      rw [run_body]
      apply bind_when (sel.read machine inv ready layout dest)
      rintro _ ⟨v,hv,rfl⟩
      apply ih (inv.preserve keep) more
      intro l' saved stays vs read types actual valid'
      refine next _ saved ?_ (v::vs) ?_ (.cons hv.1 types) (actual.cons ?_) valid'
      · intro j hj
        have ne : j ≠ x := fun h => fresh (h ▸ hj)
        simp [stays j (.tail _ hj),Denotation.update,eqb,ne]
      · simp [Language.traverse,Language.bind,Denotation.read,stays x (.head _),
          Denotation.update,eqb,read]
      · exact hv.2
  | @literal x c ty bits v cs regs xs pre used origins keep fresh dest value hv _ ih =>
      have copied := assign_value (l := l) (rv := .operand (.constant ty bits)) dest hv
        (by simp [evaluate,Denotation.read,value]) (fun _ => rfl)
      rw [run_body]
      simp only [late_method,is_some,reserving,bind_return copied,and_then]
      apply ih (inv.preserve keep) valid
      intro l' saved stays vs read types actual valid'
      refine next _ saved ?_ (v::vs) ?_ (.cons hv types) (actual.cons ?_) valid'
      · intro j hj
        have ne : j ≠ x := fun h => fresh (h ▸ hj)
        simp [stays j (.tail _ hj),Denotation.update,eqb,ne]
      · simp [Language.traverse,Language.bind,Denotation.read,stays x (.head _),
          Denotation.update,eqb,read]
      · rfl
  | @slice s r c idx len x move cs regs xs pre used origins ref free keep fresh dest _ ih
    =>
      rw [List.cons_append,List.cons_append,reads_cons,reads_cons] at valid
      obtain ⟨indexReady,more⟩ := (on_read (a := .copy) (.inl rfl) ref.indexSlot).mp valid
      have mode : ReadMode (readMode move) := by cases move <;> simp [ReadMode,readMode]
      obtain ⟨sliceReady,rest⟩ := (on_read mode ref.receiverSlot).mp more
      apply ref.locate machine cells inv indexReady sliceReady
      intro p rest' l₁ saved untouched loc split
      rw [run_body,split]
      apply bind_when
        (Read.load_statement (exclusive := args.cap r) machine loc ref.layout dest)
      rintro _ ⟨v,hv,rfl⟩
      rw [← split]
      apply ih (saved.preserve keep) rest
      intro l' stored stays vs read types actual valid'
      refine next _ stored ?_ (v::vs) ?_ (.cons hv types) (actual.cons ?_) valid'
      · intro j hj
        have ne : j ≠ x := fun h => fresh (h ▸ hj)
        simp [stays j (.tail _ hj),Denotation.update,eqb,ne,untouched j (free j hj)]
      · simp [Language.traverse,Language.bind,Denotation.read,stays x (.head _),
          Denotation.update,eqb,read]
      · trivial
  | @through r i cursor address prefixPath place path c x move cs regs xs pre used origins ref cursorFree keep fresh dest _ ih
    =>
      rw [List.cons_append,reads_cons] at valid
      have mode : ReadMode (readMode move) := by cases move <;> simp [ReadMode,readMode]
      obtain ⟨ready,more⟩ := (on_read mode ref.bound).mp valid
      apply ref.locate machine cells inv ready
      intro p rest l₁ loc split
      rw [run_body,split]
      apply bind_when
        (Read.load_statement (exclusive := args.cap r) machine loc ref.layout dest)
      rintro _ ⟨v,hv,rfl⟩
      rw [← split]
      apply ih ((inv.preserve ref.keep).preserve keep) more
      intro l' saved stays vs read types actual valid'
      refine next _ saved ?_ (v::vs) ?_ (.cons hv types) (actual.cons ?_) valid'
      · intro j hj
        have ne : j ≠ x := fun h => fresh (h ▸ hj)
        have nc : j ≠ cursor := fun h => cursorFree (h ▸ hj)
        simp [stays j (.tail _ hj),Denotation.update,eqb,ne,nc]
      · simp [Language.traverse,Language.bind,Denotation.read,stays x (.head _),
          Denotation.update,eqb,read]
      · trivial

theorem Origins.atArgument {vs : List Value} {o : Origin} {n : Nat} {w : Value}
    (actual : Origins base origins vs) (known : origins[n]? = some o)
    (equal : vs[n]? = some w)
    : o.Holds base w := by
  obtain ⟨_,get,h⟩ := actual _ _ known
  cases Option.some.inj (get.symm.trans equal)
  exact h

theorem Returned.holds {rule : ResultRule} {o : Origin} {vs w output}
    (ruleOk : Returned origins rule o) (actual : Origins base origins vs)
    (post : rule.Holds D output vs w)
    : o.Holds base w := by
  cases ruleOk with
  | value => trivial
  | related prove => exact prove _ _ _ actual post
  | alias atIndex => exact actual.atArgument atIndex post
  | component atArg atField =>
      obtain ⟨c,fields,arg,get⟩ := post
      obtain ⟨values,eq,_,facts⟩ := actual.atArgument atArg arg
      cases eq
      have roundtrip (xs : List Value) : from_values (to_values xs) = xs := by
        induction xs with
        | nil => rfl
        | cons _ _ ih => simp only [from_values,to_values,ih]
      rw [roundtrip] at get
      exact facts.atArgument atField get

theorem Returned.project {n i : Nat} (off : Nat) (atRoot : origins[n]? = some (.root i))
    : Returned origins (.project n off)
        (.refined fun base w => w = .ptr (offset_by (base i) off)) := by
  apply Returned.related
  rintro base vs w actual ⟨p,arg,rfl⟩
  have eq : Value.ptr p = .ptr (base i) := actual.atArgument atRoot arg
  cases eq
  rfl

theorem Returned.variant {parent : Concrete} {tag : Nat}
    {fields : List (Concrete × ResultRule)} {os : List Origin}
    (arity : os.length = fields.length)
    (parts
      : ∀ (n : Nat) (f : Concrete × ResultRule) o,
          fields[n]? = some f → os[n]? = some o → Returned origins f.2 o)
    : Returned origins (.variant D parent tag fields)
        (.variant D parent tag (fields.map Prod.fst) os) := by
  apply Returned.related
  rintro base vs w actual ⟨ws,rfl,typed,all⟩
  refine ⟨ws,rfl,typed,?_⟩
  intro n o h
  have lt : n < fields.length := arity ▸ (List.getElem?_eq_some_iff.mp h).choose
  have atField := List.getElem?_eq_getElem lt
  obtain ⟨v,atValue,via⟩ := all _ _ atField
  exact ⟨v,atValue,(parts _ _ _ atField h).holds actual via⟩

theorem Returned.product {parent : Concrete} {fields : List (Concrete × ResultRule)}
    {os : List Origin} (arity : os.length = fields.length)
    (parts
      : ∀ (n : Nat) (f : Concrete × ResultRule) o,
          fields[n]? = some f → os[n]? = some o → Returned origins f.2 o)
    : Returned origins (.product D parent fields)
        (.product D parent (fields.map Prod.fst) os) :=
  Returned.variant arity parts

theorem Returned.choice {output : Concrete} {rules : List ResultRule} {o : Origin}
    (all : ∀ rule ∈ rules, Returned origins rule o)
    : Returned origins (.choice D output rules) o := by
  apply Returned.related
  rintro base vs w actual ⟨rule,mem,post⟩
  exact (all rule mem).holds actual post

theorem Reported.holds {rule : ResultRule} {o : Origin} {vs w status payload}
    (ruleOk : Reported origins payload rule o) (actual : Origins base origins vs)
    (post : rule.Holds D status vs w)
    : ∃ r,
        w = outcome status r
        ∧ (∀ a, r = some a → HasType D payload a)
        ∧ (∀ a, r = some a → o.Holds base a) := by
  cases ruleOk with
  | success ok =>
      obtain ⟨r,eq,typed⟩ := post
      exact ⟨r,eq,fun a h => (typed a h).1,
        fun a h => ok.holds actual (typed a h).2⟩
  | value =>
      obtain ⟨r,eq,typed⟩ := post
      exact ⟨r,eq,typed,fun _ _ => trivial⟩
  | alias atIndex =>
      obtain ⟨r,eq,typed⟩ := post
      exact ⟨r,eq,fun a h => (typed a h).1,
        fun a h => actual.atArgument atIndex (typed a h).2⟩

theorem ReportCall.run {o : Origin} {name : FunctionRef} {dst tag y : Local}
    {status output : Concrete} {vs : List Value} {normal unwind : Body}
    (site : ReportCall F args homes origins params output status name dst tag o)
    (calls : Invocations D L claim args base (slots sources init))
    (installed : Installed D base homes slots l)
    (read
      : Language.traverse (Denotation.read (context_for F) l) (regs.map Operand.copy)
        = some vs)
    (typed : ArgumentTypes D params vs) (actual : Origins base origins vs)
    (dest : local_type F y = some output) (keep : Preserves homes y)
    (ok
      : ∀ l',
          Installed D base homes slots l'
          → ∀ w,
              HasType D output w
              → o.Holds base w
              → l' y = some w
              → Triple L claim (slots sources init)
                  (run_body (context_for F) F.locals normal l') post)
    (fail
      : ∀ l',
          Installed D base homes slots l'
          → HasType D status (outcome status none)
          → Triple L claim (slots sources init)
              (run_body (context_for F) F.locals unwind l') post)
    : Triple L claim (slots sources init)
        (run_body (context_for F) F.locals
          (callReport dst tag y name (regs.map Operand.copy) normal unwind) l)
        post := by
  obtain ⟨early,depth,resolve,declared,rule,statusReg,keepStatus,tagReg,keepTag,diff⟩ := site
  obtain ⟨z,rest,can,pre,ledger,after⟩ := calls declared typed actual
  apply call_report (after := fun r => given (∀ a, r = some a → o.Holds base a) (slots sources init))
    early (depth l) (resolve l) read statusReg tagReg diff dest z can pre ledger
  · intro w view bank h
    obtain ⟨⟨hw,reported⟩,kept⟩ := after w view bank h
    obtain ⟨r,rfl,ht,origin⟩ := rule.holds actual reported
    exact ⟨hw,r,⟨rfl,ht⟩,origin,kept⟩
  · intro w hw
    apply Rust.Proofs.with_fact
    intro origin
    apply ok _ (((installed.preserve keepStatus).preserve keepTag).preserve keep) w hw (origin w rfl)
    simp [Denotation.update,eqb]
  · intro failed
    apply Rust.Proofs.with_fact
    exact fun _ => fail _ ((installed.preserve keepStatus).preserve keepTag) failed

end Rust.Storage
