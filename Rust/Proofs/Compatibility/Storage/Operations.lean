-- Local: compose stack loads, calls, stores and returns using the source write history.
module

public import Rust.Proofs.Compatibility.Storage.Arguments
public import Rust.Proofs.Compatibility.References.Dispatch

@[expose] public section
namespace Rust.Storage
open Rattle Rattle.Language Rattle.Assertions Rattle.Denotation Rattle.Triples
open Rattle.Triples.State Rattle.Sep.Statements Rust.References Rust.Transfers Rust.Proofs
open Rust.Borrow.Places Rust.Borrow.Flow Rust.Compatibility

variable {C : Type} {D : Declarations} {F : Frame D} {L : Logic (space C)}
  {m : RunClaims} {claim : Claim} {args : RegisterTypes} {homes : Homes}
  {base : Local → Pointer} {origins : List Origin} {carry : Pred C}
  {sources : Sources} {slots : Slots C} {init : Local → Bool} {l : Locals}
  {post : Flow → Pred C} {x y : Local} {input output : Concrete} {op : Body → Body}

/-- The failure path returns the caller's outcome without running the store. -/
theorem propagate_safe {tmp : Local} {result : Ty} {P : Pred C}
    (resolve : concrete (context_for F) result = some F.result)
    (dest : local_type F tmp = some F.result)
    (typed : HasType D F.result (outcome F.result none))
    (exit : Entails P (post (.returning (outcome F.result none))))
    : Triple L claim P (run_body (context_for F) F.locals (propagate tmp result) l)
        post := by
  have fail := assign_value (l := l) (rv := .construct result 0 []) dest
    (v := outcome F.result none) typed
    (by simp [evaluate,Language.traverse,resolve,outcome]) (fun _ => rfl)
  rw [propagate,run_body]
  simp only [late_method,is_some,reserving,bind_return fail,and_then]
  apply Triple.of_ret _ exit
  simp only [run_body,late_method,is_some,reserving,run_statement,Denotation.read,
    Denotation.update,eqb,Nat.beq_refl,Bool.cond_true]
  rfl

variable {params : List Concrete} {regs : List Local}

private theorem single_argument {c : Concrete} {vs : List Value}
    (read
      : Language.traverse (Denotation.read (context_for F) l) ([x].map Operand.copy)
        = some vs) (typed : ArgumentTypes D [c] vs)
    : ∃ v, vs = [v] ∧ HasType D c v ∧ l x = some v := by
  cases typed with
  | @cons _ v _ _ hv more =>
      cases more
      refine ⟨v,rfl,hv,?_⟩
      cases h : l x <;> simp [Language.traverse,Denotation.read,Language.bind,h] at read
      rw [read]

/-- An ordinary move or copy has one argument and preserves its representation. -/
theorem Compute.copy {c : Concrete}
    : Compute F args homes origins [x] y [c] c .value
        (fun tail => .assign y (.operand (.copy x)) ⨾ tail) := by
  refine .pure trivial rfl ?_
  intro l vs base read typed _
  obtain ⟨v,_,hv,get⟩ := single_argument read typed
  exact ⟨v,hv,trivial,by simp [evaluate,Denotation.read,get]⟩

/-- A copy or move can retain the source fact, including its exact pointer. -/
theorem Compute.copyFrom {c : Concrete} {o : Origin}
    : Compute F args homes [o] [x] y [c] c o
        (fun tail => .assign y (.operand (.copy x)) ⨾ tail) := by
  refine .pure trivial rfl ?_
  intro l vs base read typed actual
  obtain ⟨w,get,holds⟩ := actual 0 o rfl
  cases typed with
  | cons hv more =>
      cases more
      cases Option.some.inj get
      refine ⟨_,hv,holds,?_⟩
      cases h : l x <;> simp [Language.traverse,Denotation.read,Language.bind,h] at read
      simp [evaluate,Denotation.read,h,read]

/-- The constructor rule also covers aggregates carrying reference values. -/
theorem Compute.construct {ty : Ty} {variant : Nat}
    (resolve : concrete (context_for F) ty = some output)
    (build
      : ∀ vs,
          ArgumentTypes D params vs
          → HasType D output (.aggregate output variant (to_values vs)))
    : Compute F args homes origins regs y params output .value
        (fun tail =>
          .assign y (.construct ty variant (regs.map Operand.copy)) ⨾ tail) := by
  refine .pure trivial rfl ?_
  intro l vs base read typed _
  exact ⟨_,build vs typed,trivial,by simp [evaluate,resolve,read]⟩

/-- Assemble an untagged product while retaining the origins of its fields. -/
theorem Compute.product {ty : Ty}
    (resolve : concrete (context_for F) ty = some output)
    (build
      : ∀ vs,
          ArgumentTypes D params vs
          → HasType D output (.aggregate output 0 (to_values vs)))
    : Compute F args homes origins regs y params output (.product D output params origins)
        (fun tail => .assign y (.construct ty 0 (regs.map Operand.copy)) ⨾ tail) := by
  refine .pure trivial rfl ?_
  intro l vs base read typed actual
  exact ⟨_,build vs typed,⟨vs,rfl,typed,actual⟩,by simp [evaluate,resolve,read]⟩

theorem Compute.run {o : Origin} {vs : List Value} {tail : Body}
    (compute : Compute F args homes origins regs y params output o op)
    (calls : Invocations D L claim args base (slots sources init))
    (installed : Installed D base homes slots l)
    (read
      : Language.traverse (Denotation.read (context_for F) l) (regs.map Operand.copy)
        = some vs)
    (typed : ArgumentTypes D params vs) (actual : Origins base origins vs)
    (dest : local_type F y = some output) (keep : Preserves homes y)
    (next
      : ∀ l',
          Installed D base homes slots l'
          → ∀ w,
              HasType D output w
              → o.Holds base w
              → l' y = some w
              → Triple L claim (slots sources init)
                  (run_body (context_for F) F.locals tail l') post)
    (exit
      : ∀ w, HasType D F.result w → Entails (slots sources init) (post (.returning w)))
    : Triple L claim (slots sources init) (run_body (context_for F) F.locals (op tail) l)
        post := by
  cases compute with
  | @pure rv o simple early eval =>
      obtain ⟨v,hv,same,value⟩ := eval l vs base read typed actual
      have pureValue : ∀ t, (run_rvalue t rv (gives v)).raw.out.1 = .ret v := by
        cases rv <;> first | exact fun _ => rfl | contradiction
      have copied := assign_value dest hv value pureValue
      rw [run_body]
      simp only [early,is_some,reserving,bind_return copied,and_then]
      exact next _ (installed.preserve keep) v hv same (by simp [Denotation.update,eqb])
  | invoke early depth resolve declared rule =>
      exact invoke_at (args := args) (calls declared typed actual) early (depth l)
        (resolve l) read dest
        (fun v hv h =>
          next _ (installed.preserve keep) v hv (rule.holds actual h)
            (by simp [Denotation.update,eqb]))
  | call site resultTy errorReg wrap =>
      apply site.run calls installed read typed actual dest keep next
      intro _ _ failed
      exact propagate_safe resultTy errorReg (wrap failed) (exit _ (wrap failed))

/-- The Rattle comparison computes exactly the strict bound used by slice indexing. -/
theorem Compute.usizeLt {i n : Nat} {dst : Local}
    : Compute F args homes
        [.known (usize_value (context_for F) i),.known (usize_value (context_for F) n)]
        [x,y] dst [SliceAccess.word D,SliceAccess.word D] (.scalar .bool)
        (.known (.bool (decide (i < n))))
        (fun tail => .assign dst (.binary .lt .usize (.copy x) (.copy y)) ⨾ tail) := by
  refine .pure trivial rfl ?_
  intro l vs base read typed actual
  obtain ⟨v,first,hv⟩ := actual 0 _ rfl
  obtain ⟨w,second,hw⟩ := actual 1 _ rfl
  change v = usize_value (context_for F) i at hv
  change w = usize_value (context_for F) n at hw
  subst v w
  cases typed with
  | cons h more =>
      cases more with
      | cons _ done =>
          cases done
          cases Option.some.inj first
          cases Option.some.inj second
          cases a : l x <;> cases b : l y <;>
            simp [Language.traverse,Language.bind,Denotation.read,a,b] at read
          obtain ⟨rfl,rfl⟩ := read
          have left : read_as (context_for F) l .usize (.copy x) =
              some (usize_value (context_for F) i) := by
            rw [read_as,Denotation.read,a]
            obtain ⟨_,_,enc⟩ := h
            change only_if (is_some ((layout_for D (SliceAccess.word D)).encode 0
              (usize_value (context_for F) i))) _ = _
            rw [enc]; rfl
          refine ⟨.bool (decide (i < n)),⟨rfl,_,rfl⟩,rfl,?_⟩
          have eq
              : eqb_IntTy (unsigned_word D.target) (unsigned_word D.target) = true := by
            unfold unsigned_word; split <;> rfl
          simp only [evaluate,left,Denotation.read,b,Option.bind_eq_bind,Option.bind_some]
          simp [usize_value,context_for,binary_value,is_shift,eq,int_binary,comparison,
            Integers.ltb_ℤ,Integers.positive_part,Integers.negative_part,ltb,
            binary_mode,gives_in]
          rw [show i.blt n = decide (i < n) by
                apply Bool.eq_iff_iff.mpr; simp [Nat.blt_eq]]

variable {pc ret : Local}
  {edge : Option (List Borrow.Places.Event) → Nat → Sources → Prop}
  {events : List Borrow.Places.Event} {body : Body}

/-- Unrestricted branch and switch rules need no information about the selector. -/
theorem StackOps.branch {yes no before}
    (test : Gather F args homes sources [] [.scalar .bool] [x] origins events before)
    (good : StackOps F args homes pc edge ret sources [] yes)
    (bad : StackOps F args homes pc edge ret sources [] no)
    : StackOps F args homes pc edge ret sources events
        (before (.cond (.copy x) yes no ⨾ .skip)) := by
  refine .test test .direct ?_
  rintro (_|_) _
  · exact bad
  · exact good

/-- Transfer the comparison to the success edge and its negation to unwinding. -/
theorem StackOps.assertLt {yes no before} {i n : Nat}
    (test
      : Gather F args homes sources [] [.scalar .bool] [x]
          [.known (.bool (decide (i < n)))] events before)
    (good : i < n → StackOps F args homes pc edge ret sources [] yes)
    (bad : n ≤ i → StackOps F args homes pc edge ret sources [] no)
    : StackOps F args homes pc edge ret sources events
        (before (.cond (.copy x) yes no ⨾ .skip)) := by
  refine .test test .direct ?_
  rintro b ⟨base,actual⟩
  obtain ⟨v,get,h⟩ := actual 0 _ rfl
  cases Option.some.inj get
  change Value.bool b = .bool (decide (i < n)) at h
  cases b
  · exact bad (by simpa using h)
  · exact good (by simpa using h)

theorem StackOps.switch {kind cases before}
    (test
      : Gather F args homes sources [] [.scalar (.int kind)] [x] origins events before)
    (arms : ∀ bits, StackOps F args homes pc edge ret sources [] (blockAt bits cases))
    : StackOps F args homes pc edge ret sources events (before (dispatch x cases)) :=
  .switchOn test fun bits _ => arms bits

private theorem branch_step {yes no : Body} {bit : Bool} {P : Pred C}
    (get : l x = some (.bool bit))
    (selected
      : Triple L claim P (run_body (context_for F) F.locals (cond bit yes no) l) post)
    : Triple L claim P
        (run_body (context_for F) F.locals (.cond (.copy x) yes no ⨾ .skip) l) post := by
  apply trailing_skip rfl
  simp only [run_statement,Denotation.read,get,Language.bind,as_bool]
  rw [bind_return (a := bit) rfl]
  cases bit <;> exact selected

theorem BoolTest.run {arm : Bool → Body} {bit : Bool} {P : Pred C}
    (test : BoolTest F homes pc x body arm)
    (reg : local_type F pc = some (.scalar (.int .u32))) (keep : Preserves homes pc)
    (saved : Installed D base homes slots l) (get : l x = some (.bool bit))
    (selected
      : ∀ l',
          Installed D base homes slots l'
          → Triple L claim P (run_body (context_for F) F.locals (arm bit) l') post)
    : Triple L claim P (run_body (context_for F) F.locals body l) post := by
  have read : read_as (context_for F) l .bool (.copy x) = some (.bool bit) := by
    rw [read_as,Denotation.read,get]
    cases bit <;> rfl
  cases test with
  | direct => exact branch_step get (selected _ saved)
  | @negated y yes no dest safe =>
      have step := assign_value (l := l) (rv := .unary .not .bool (.copy x)) dest
        (v := .bool (!bit)) ⟨rfl,_,rfl⟩
        (by rw [evaluate,read]; cases bit <;> rfl) (fun _ => rfl)
      rw [run_body]
      simp only [late_method,is_some,reserving,bind_return step,and_then]
      apply branch_step (bit := !bit) (by simp [Denotation.update,eqb])
      cases bit <;> exact selected _ (saved.preserve safe)
  | @switch cs =>
      have typed := (block_number (F := F) (n := bit.toNat) (by cases bit <;> decide)).2
      have step := assign_value (l := l) (rv := .cast .bool (.int .u32) (.copy x))
        reg typed (by rw [evaluate,cast_by,read]; cases bit <;> rfl) (fun _ => rfl)
      rw [run_body]
      simp only [late_method,is_some,reserving,bind_return step,and_then]
      apply dispatch_step (v := .int .u32 (.pos bit.toNat)) (k := bit.toNat)
        (by simp [Denotation.update,eqb]) (by cases bit <;> rfl)
      exact selected _ (saved.preserve keep)

/-- Success and cleanup paths may visit a different source point before
    jumping. Each path takes its own write history to the next arm. -/
def Jump (D : Declarations) (base : Local → Pointer)
    (homes : Homes) (slots : Slots C) (pc : Local) (post : Flow → Pred C)
    (sources : Sources) (init : Local → Bool) (n : Nat) :=
  ∀ l',
    Selected pc l' n
    → Installed D base homes slots l'
    → Entails (slots sources init) (post (.normally l'))

structure Exits (F : Frame D) (base : Local → Pointer) (homes : Homes) (slots : Slots C)
    (pc : Local) (edge : Option (List Borrow.Places.Event) → Nat → Sources → Prop)
    (post : Flow → Pred C) (init : Local → Bool)
    : Prop where
  direct
    : ∀ n sources, edge none n sources → Jump D base homes slots pc post sources init n
  via
    : ∀ xs n sources,
        edge (some xs) n sources
        → Initialized F init (reads xs)
          ∧ Jump D base homes slots pc post sources (writes init xs) n

private theorem jump_to {n : Nat}
    (reg : local_type F pc = some (.scalar (.int .u32))) (keep : Preserves homes pc)
    (installed : Installed D base homes slots l) (bound : n < 2 ^ 32)
    (jump : Jump D base homes slots pc post sources init n)
    : Triple L claim (slots sources init)
        (run_body (context_for F) F.locals (toBlock pc n ⨾ .skip) l) post := by
  apply trailing_skip rfl
  apply Triple.of_ret (run_toBlock reg bound)
  exact jump _
    ⟨
      .int .u32 (.pos n),
      by simp [Denotation.update,eqb],
      congrArg some (Nat.mod_eq_of_lt bound)
    ⟩
    (installed.preserve keep)

private theorem store_at {o : Origin} {j b : Local} {ty : Ty} {w : Value} {tail : Body}
    (machine : L.machine_state = machine_state C m)
    (installed : Installed D base homes slots l)
    (slot : (j,b,output) ∈ homes) (typeOf : concrete (context_for F) ty = some output)
    (layout : HasLayout D output) (storable : Stores D output o)
    (typed : HasType D output w) (same : o.Holds base w) (read : l y = some w)
    (rest
      : Triple L claim (slots (replace sources j o) (set init j))
          (run_body (context_for F) F.locals tail l) post)
    : Triple L claim (slots sources init)
        (run_body (context_for F) F.locals (.store (.deref (.copy b) ty) (.copy y) ⨾ tail)
          l) post := by
  obtain ⟨q,there,_,slot⟩ := installed _ _ _ slot
  have target : Located F l (.deref (.copy b) ty) q output :=
    (Projection.base typeOf).locate there
  obtain ⟨_,before,after⟩ := slot sources init
  specialize after o
  rw [run_body,before]
  apply bind_when
    (Write.initialize_as (src := .copy y) machine target layout
      (encode_home storable typed same)
      read release_contents).sound
  rintro _ rfl
  rw [← after]
  exact rest

private theorem DropCalls.run {i a c code tail}
    (typed : DropCalls F args homes a c code) (member : (i,a,c) ∈ homes)
    (calls : Invocations D L claim args base (slots sources init))
    (installed : Installed D base homes slots l)
    (restSafe
      : ∀ l',
          Installed D base homes slots l'
          → Triple L claim (slots sources init)
              (run_body (context_for F) F.locals tail l') post)
    : Triple L claim (slots sources init)
        (run_body (context_for F) F.locals (code tail) l) post := by
  induction typed generalizing l with
  | done => exact restSafe l installed
  | @call place path component off ptr dst callee name rest proj within ptrTy keepPtr
      dstTy keepDst early depth resolve declared _ ih =>
      obtain ⟨p,addr,⟨pos,fit⟩,_⟩ := installed _ _ _ member
      let q := offset_by p off
      have ptrType : HasType D (.scalar .non_null) (.ptr q) := by
        apply address_type
        · change 0 < p.address + off
          omega
        · change p.address + off < address_space D.target
          omega
      let next := Denotation.update l ptr (.ptr q)
      have address := borrow_statement (proj.locate addr) ptrType ptrTy
      rw [run_body]
      simp only [late_method,is_some,reserving,bind_return address,and_then]
      have actual : Origins base [.value] [.ptr q] := by
        intro n o get
        cases n with
        | zero => obtain rfl := Option.some.inj get; exact ⟨_,rfl,trivial⟩
        | succ n => simp at get
      have contract := calls (CallSite.plain declared) (.cons ptrType .nil) actual
      have read : Language.traverse (Denotation.read (context_for F) next) [.copy ptr] =
          some [.ptr q] := by
        simp [next,Language.traverse,Language.bind,Denotation.read,Denotation.update,eqb]
      exact invoke_at (args := args) contract early (depth next) (resolve next) read dstTy
        (fun _ _ _ => ih ((installed.preserve keepPtr).preserve keepDst))

/-- Derive a whole stack arm by induction on its typed instructions.
    Only a successful result updates the destination's initialization bit. -/
theorem StackOps.run (ops : StackOps F args homes pc edge ret sources events body)
    (machine : L.machine_state = machine_state C m)
    (cells : Cells D args base slots carry)
    (calls : ∀ s u, Invocations D L claim args base (slots s u))
    (reg : local_type F pc = some (.scalar (.int .u32))) (keep : Preserves homes pc)
    (installed : Installed D base homes slots l)
    (valid : Initialized F init (reads events))
    (jump : Exits F base homes slots pc edge post (writes init events))
    (exit : ∀ s u w, HasType D F.result w → Entails (slots s u) (post (.returning w)))
    : Triple L claim (slots sources init) (run_body (context_for F) F.locals body l)
        post := by
  induction ops generalizing l init with
  | @assign sources j xs b y ty tail d op params regs events prep origins gather o output keepY typeOf
      layout storable dest compute _ ih =>
      rw [gather.writes,writes_set] at jump
      apply gather.run machine cells installed valid
      intro l' saved _ vs read types actual more
      rw [reads_cons] at more
      apply compute.run (calls sources init) saved read types actual dest keepY _ (exit sources init)
      intro l'' saved' w hw same hw'
      exact store_at machine saved' output typeOf layout storable hw same hw'
        (ih saved' (on_write.mp more) jump)
  | @storeThrough sources root i cursor address prefixPath place path d y xs tail op params regs events prep origins
      gather ref exclusive keepY diff dest storable compute _ ih =>
      rw [gather.writes,ref.written] at jump
      apply gather.run machine cells installed valid
      intro l' saved _ vs read types actual more
      rw [reads_cons] at more
      obtain ⟨ready,rest⟩ := ref.initialized more
      apply compute.run (calls sources init) saved read types actual dest keepY _
        (exit sources init)
      intro l'' saved' w hw _ hw'
      apply ref.locate machine cells saved' ready
      intro p other l₁ loc split
      rw [exclusive] at split
      have source : l₁ y = some w := by
        simp [l₁,Denotation.update,eqb,Ne.symm diff,hw']
      rw [run_body,split]
      apply bind_when
        (Write.store_statement (src := .copy y) machine loc ref.layout storable source hw)
      rintro _ rfl
      rw [← split]
      exact ih (saved'.preserve ref.keep) rest jump
  | @storeSlice sources s root d idx len y xs tail op params regs events prep origins
      gather ref exclusive keepY diff dest storable compute _ ih =>
      rw [gather.writes,s.written] at jump
      apply gather.run machine cells installed valid
      intro l' saved _ vs read types actual more
      rw [reads_cons,reads_cons] at more
      obtain ⟨indexReady,more⟩ := (on_read (a := .copy) (.inl rfl) ref.indexSlot).mp more
      obtain ⟨ready,rest⟩ := ref.initialized more
      apply compute.run (calls sources init) saved read types actual dest keepY _ (exit sources init)
      intro l'' saved' w hw _ hw'
      apply ref.locate machine cells saved' indexReady ready
      intro p other l₁ stored untouched loc split
      rw [exclusive] at split
      have source : l₁ y = some w := (untouched _ diff).trans hw'
      rw [run_body,split]
      apply bind_when
        (Write.store_statement (src := .copy y) machine loc ref.layout storable source hw)
      rintro _ rfl
      rw [← split]
      exact ih stored rest jump
  | @cleanup sources j b y ty d params regs events prep name status dst tag good bad origins o
      gather output keepY typeOf layout storable dest site bound yes unwind no =>
      rw [writes_nil] at jump
      obtain ⟨readable,normal⟩ := jump.via _ _ _ yes
      obtain ⟨_,panic⟩ := jump.via _ _ _ no
      rw [gather.writes,writes_set,writes_nil] at normal
      rw [← List.append_nil events,gather.writes,writes_nil] at panic
      apply gather.run machine cells installed readable
      intro l' saved _ vs read types actual _
      apply site.run (calls sources init) saved read types actual dest keepY
      · intro l'' saved' w hw same hw'
        exact store_at machine saved' output typeOf layout storable hw same hw'
          (jump_to reg keep saved' bound normal)
      · intro l'' saved' _
        exact jump_to reg keep saved' unwind panic
  | @diverge sources params regs events prep name callee dst result origins tail
      gather early depth resolve site never dest =>
      rw [← List.append_nil events] at valid
      apply gather.run machine cells installed valid
      intro l' _ _ vs read types actual _
      apply invoke_at (args := args) (calls sources init site types actual) early
        (depth l') (resolve l') read dest
      intro v _ returns
      rw [never] at returns
      exact False.elim returns
  | @dropCalls sources i a c code xs tail slot member steps _ ih =>
      rw [reads_cons] at valid
      obtain ⟨_,ready⟩ := (on_read (.inr rfl) slot).mp valid
      have history : writes init ((i,⟨[],.move⟩) :: xs) = writes init xs := by
        funext j
        by_cases h : i = j <;> simp [writes,onLocal,h,wholeWrite]
      rw [history] at jump
      exact steps.run member (calls sources init) installed
        (fun _ saved => ih saved ready jump)
  | @resume sources _ _ typeOf dest typed =>
      exact propagate_safe typeOf dest typed (exit sources init _ typed)
  | @returnValue sources y params regs events prep op origins gather dest safe compute =>
      rw [← List.append_nil events] at valid
      apply gather.run machine cells installed valid
      intro l' saved _ vs get types actual _
      apply compute.run (calls sources init) saved get types actual dest safe _ (exit sources init)
      intro l'' _ w hw _ read
      apply Triple.of_ret _ (exit sources init w hw)
      simp only [run_body,late_method,is_some,reserving,run_statement,Denotation.read,
        read,Language.bind]
      rfl
  | @returnUnit sources result =>
      have typed : HasType D F.result .unit := by rw [result]; exact ⟨rfl,_,rfl⟩
      exact Triple.of_ret rfl (exit sources init .unit typed)
  | @test sources x events prep code arm origins gather test _ ih =>
      rw [← List.append_nil events] at valid jump
      rw [gather.writes] at jump
      apply gather.run machine cells installed valid
      intro l' saved _ vs read types actual empty
      obtain ⟨v,rfl,⟨_,_,enc⟩,get⟩ := single_argument read types
      obtain ⟨bit,rfl⟩ : ∃ bit, v = .bool bit := by
        cases v <;> first | exact ⟨_,rfl⟩ | contradiction
      exact test.run reg keep saved get fun _ saved' =>
        ih bit ⟨base,actual⟩ saved' empty jump
  | @switchOn sources x events prep kind cases origins gather _ ih =>
      rw [← List.append_nil events] at valid jump
      rw [gather.writes] at jump
      apply gather.run machine cells installed valid
      intro l' saved _ vs read types actual empty
      obtain ⟨v,rfl,typed,get⟩ := single_argument read types
      have bits : ∃ n, as_bits v = some n := by
        obtain ⟨_,_,enc⟩ := typed
        cases v <;> first | exact ⟨_,rfl⟩ | contradiction
      obtain ⟨n,bits⟩ := bits
      exact dispatch_step get bits (ih n ⟨base,v,typed,actual,bits⟩ saved empty jump)
  | @jump sources n bound edge =>
      rw [writes_nil] at jump
      exact jump_to reg keep installed bound (jump.direct _ _ edge)
  | @finish sources a x y ty result c bound slot typeOf layout tx resultTy dest wrap =>
      rw [reads_cons] at valid
      have ready := ((on_read (a := .move) (.inr rfl) bound).mp valid).1
      obtain ⟨p,addr,_,home⟩ := installed _ _ _ slot
      have loc : Located F l (.deref (.copy a) ty) p c := (Projection.base typeOf).locate addr
      rw [report,run_body]
      apply bind_when (read_home machine ready home loc layout tx)
      rintro _ ⟨v,hv,rfl⟩
      let l₁ := Denotation.update l x v
      have read : l₁ x = some v := by simp [l₁,Denotation.update,eqb]
      have wrapStep := assign_value (l := l₁) (rv := .construct result 1 [.copy x])
        dest (wrap v hv.1) (by simp [evaluate,resultTy,Language.traverse,Language.bind,Denotation.read,read,success,outcome])
        (fun _ => rfl)
      change Triple _ _ _ (run_body _ _ (.assign y (.construct result 1 [.copy x]) ⨾ _) l₁) _
      rw [run_body]
      simp only [late_method,is_some,reserving,bind_return wrapStep,and_then]
      apply Triple.of_ret _ (exit sources init _ (wrap v hv.1))
      simp only [run_body,late_method,is_some,reserving,run_statement,Denotation.read,
        Denotation.update,eqb,Nat.beq_refl,Bool.cond_true]
      rfl

end Rust.Storage
