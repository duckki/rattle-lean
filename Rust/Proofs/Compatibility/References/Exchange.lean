-- Local: Ownership transfer for typed exchanges, with a contract for unresolved calls.
module

public import Rust.Logic.Typing.References.Exchange
public import Rust.Proofs.Compatibility.Instructions.Ownership
public import Rust.Proofs.Compatibility.References.Safety
public import Rust.Proofs.Compatibility.References.Bounds
public import Rattle.Logic.Checker.Function

@[expose] public section
namespace Rust.References

open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rattle.Assertions Rattle.Triples Rattle.Triples.State Rattle.Checker
open Rattle.Ownership Rattle.Typing Rust.Proofs Rust.Transfers Rust.Instructions

variable {C : Type} {D : Declarations} {F : Frame D} {L : Logic (space C)}
  {claim : Claim} {l : Locals} {Q : Flow → Pred C} {carry : Pred C}
  {machineClaims : RunClaims} {e : Exchange} {left right old oldRight : Pointer}

private theorem copy_run {i j : Local} {p : Pointer}
    (dest : local_type F j = some pointerType) (get : l i = some (.ptr p))
    (typed : HasType D pointerType (.ptr p))
    : (run_statement (context_for F) F.locals (copyPointer j i) l).raw.out.1
      = .ret (.normally (Denotation.update l j (.ptr p))) :=
  assign_value dest typed (by simp [evaluate,Denotation.read,get]) (fun _ => rfl)

private theorem locate_cell {i : Local} {p : Pointer} (get : l i = some (.ptr p))
    : Located F l (cellPlace i) p pointerType := by
  refine ⟨?_, fun _ => rfl⟩
  intro k
  simp [cellPlace,with_place,Denotation.read,get,as_pointer,Language.bind,concrete,
    pointerType]
  rfl

private theorem unit_type : HasType D (.scalar .unit) .unit := ⟨rfl,_,rfl⟩

private def jumped (pc : Local) (K : Locals → Pred C) : Flow → Pred C
  | .normally regs => given (regs pc = some (.int .u32 (.pos 1))) (K regs)
  | _ => never

/-- The dispatch visits arm zero once, then finishes at arm one. The
    caller supplies the resources preserved across this single jump. -/
private theorem dispatch_exchange {pc : Local} {first : Body → Body} {ret : Operand}
    {P : Pred C} {K : Locals → Pred C}
    (slot : local_type F pc = some (.scalar (.int .u32)))
    (enter
      : body L claim (context_for F) F.locals (first (toBlock pc 1 ⨾ .skip))
          (Denotation.update l pc (.int .u32 (.pos 0))) P (jumped pc K))
    (finish
      : ∀ regs out,
          (∀ w, Entails (Q (.returning w)) (out (.returning w)))
          → Triple L claim (K regs)
              (run_body (context_for F) F.locals (.return ret ⨾ .skip) regs) out)
    : Triple L claim P
        (run_body (context_for F) F.locals (exchangeDispatch pc first ret) l) Q := by
  classical
  let zero := Value.int .u32 (.pos 0)
  let one := Value.int .u32 (.pos 1)
  let initial := Denotation.update l pc zero
  let rank (regs : Locals) := if regs pc = some zero then 1 else 0
  let I (regs : Locals) :=
    if regs pc = some zero then given (regs = initial) P
    else given (regs pc = some one) (K regs)
  rw [exchangeDispatch,run_body]
  change Triple _ _ _ (run_statement _ _ _ _ >>= _) _
  rw [bind_return (run_toBlock slot (n := 0) (by decide)),and_then]
  apply trailing_skip rfl
  apply consequence (P := I initial) ?_ (loop_wf (measure rank).wf ?_)
    (fun _ => entails_refl _)
  · intro _ _ h
    have atZero : initial pc = some zero := by simp [initial,Denotation.update,eqb]
    rw [show I initial = given (initial = initial) P by simp [I,atZero]]
    exact ⟨rfl,h⟩
  intro regs
  by_cases atZero : regs pc = some zero
  · rw [show I regs = given (regs = initial) P by simp [I,atZero]]
    apply Rust.Proofs.with_fact
    intro eq
    subst regs
    apply dispatch_step (k := 0) atZero (by decide)
    apply consequence (entails_refl _) (body_sound _ _ _ _ _ _ enter)
    intro r view bank h
    cases r with
    | normally regs =>
        obtain ⟨atOne,owns⟩ := h
        have diff : regs pc ≠ some zero := by
          rw [atOne]
          change some (Value.int .u32 (.pos 1)) ≠ some (Value.int .u32 (.pos 0))
          intro h; cases h
        refine ⟨?_,?_⟩
        · change rank regs < rank initial
          simp [rank,atZero,diff]
        · rw [show I regs = given (regs pc = some one) (K regs) by simp [I,diff]]
          exact ⟨atOne,owns⟩
    | _ => exact False.elim h
  · rw [show I regs = given (regs pc = some one) (K regs) by simp [I,atZero]]
    apply Rust.Proofs.with_fact
    intro atOne
    apply dispatch_step (k := 1) atOne (by decide)
    apply finish
    exact fun _ => entails_refl _

/-- Replacement needs only the two pointer values and the cell's old bytes.
    The receiver can be an address computed by an earlier instruction. -/
theorem replace_from {receiver incoming a b x dst : Local} {tail : Body} {K : Pred C}
    (machine : L.machine_state = machine_state C machineClaims)
    (slots : ∀ i ∈ [a,b,x,dst], local_type F i = some pointerType) (a1 : a ≠ incoming)
    (distinct : [a,b,x].Nodup) (haveLeft : l receiver = some (.ptr left))
    (haveRight : l incoming = some (.ptr right))
    (leftTy : HasType D pointerType (.ptr left))
    (rightTy : HasType D pointerType (.ptr right))
    (next
      : ∀ regs,
          regs dst = some (.ptr old)
          → HasType D pointerType (.ptr old)
          → body L claim (context_for F) F.locals tail regs
              (ReferenceCell C D left right ∗ K) Q)
    : body L claim (context_for F) F.locals (replaceFrom receiver incoming a b x dst tail)
        l (ReferenceCell C D left old ∗ K) Q := by
  have ab : a ≠ b := fun eq => (List.nodup_cons.mp distinct).1 (by simp [eq])
  have ax : a ≠ x := fun eq => (List.nodup_cons.mp distinct).1 (by simp [eq])
  have bx : b ≠ x := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp distinct).2).1 (by simp [eq])
  unfold replaceFrom
  apply body_assign (copy_run (slots a (by simp)) haveLeft leftTy)
  apply body_assign
    (copy_run (slots b (by simp)) (by simpa [Denotation.update,eqb,Ne.symm a1]) rightTy)
  apply body_replace machine
    (locate_cell (by simp [Denotation.update,eqb,ab])) (slots x (by simp))
    (locate_cell (by simp [Denotation.update,eqb,ab,ax]))
    (by simp [Denotation.read,Denotation.update,eqb,bx]) rightTy
  intro oldTy
  apply body_assign
    (copy_run (slots dst (by simp)) (by simp [Denotation.update,eqb]) oldTy)
  exact next _ (by simp [Denotation.update,eqb]) oldTy

/-- On the in-bounds edge, the replacement receiver is the exact slice
    element address. The address computation leaves the memory frame intact. -/
theorem SliceReceiver.Typed.run {s : SliceReceiver} {p : Pointer} {i n : Nat}
    {headerType : Concrete} {tail : Body} {P : Pred C}
    (typed : s.Typed F)
    (header
      : l s.header
        = some
            (.aggregate headerType 0 (to_values [.ptr p,usize_value (context_for F) n])))
    (position : l s.index = some (usize_value (context_for F) i))
    (len : n < address_space D.target) (bound : i < n)
    (dataTy : HasType D pointerType (.ptr p))
    (fits
      : HasType D pointerType (.ptr (offset_by p (i * (layout_for D pointerType).size))))
    (next
      : ∀ regs,
          regs s.receiver
            = some (.ptr (offset_by p (i * (layout_for D pointerType).size)))
          → (∀ x, x ∉ s.scratch → regs x = l x)
          → Triple L claim P (run_body (context_for F) F.locals tail regs) Q)
    : Triple L claim P (run_body (context_for F) F.locals (s.prepare tail) l) Q := by
  let count := usize_value (context_for F) n
  let a := Denotation.update l s.count count
  let b := Denotation.update a s.data (.ptr p)
  have first := assign_value (l := l) (rv := .extract (.copy s.header) 0 1)
    typed.countType (word_typed (F := F) len)
    (by simp [evaluate,Denotation.read,header,Language.bind,to_values,from_values,eqb])
    (fun _ => rfl)
  have stillHeader : a s.header = l s.header := by
    simp [a,Denotation.update,eqb,Ne.symm typed.countKeeps.1]
  have second := assign_value (l := a) (rv := .extract (.copy s.header) 0 0)
    typed.dataType dataTy
    (by simp [evaluate,Denotation.read,stillHeader,header,Language.bind,to_values,from_values,eqb])
    (fun _ => rfl)
  rw [SliceReceiver.prepare,run_body]
  simp only [late_method,is_some,reserving,bind_return first,and_then]
  change Triple L claim P (run_body _ _
    (.assign s.data (.extract (.copy s.header) 0 0) ⨾ _) a) Q
  rw [run_body]
  simp only [late_method,is_some,reserving,bind_return second,and_then]
  have getCount : b s.count = some count := by
    simp [b,a,Denotation.update,eqb,Ne.symm typed.dataKeeps.1]
  have getIndex : b s.index = some (usize_value (context_for F) i) := by
    simp [b,a,Denotation.update,eqb,Ne.symm typed.countKeeps.2,Ne.symm typed.dataKeeps.2,
      position]
  change Triple L claim P (run_body _ _ (Rust.Storage.checkIndex s.count s.index _) b) Q
  apply checkIndex_run (count := s.count) (index := s.index) len bound typed.countType
    getCount getIndex
  intro regs keep
  have getData : regs s.data = some (.ptr p) := by
    rw [keep _ typed.dataKeeps.1]
    simp [b,Denotation.update,eqb]
  have getIdx : regs s.index = some (usize_value (context_for F) i) :=
    (keep _ (Ne.symm typed.countKeeps.2)).trans getIndex
  let value := offset_by p (i * (layout_for D pointerType).size)
  let place := Place.further (cellPlace s.data) (.copy s.index)
  have located := locate_slice (ty := Ty.non_null) getData getIdx rfl dataTy.1 fits
  have addr := borrow_statement (j := s.address) (place := place) located fits typed.addressType
  let address := Statement.assign s.address (.address_of place)
  let bindReceiver := Statement.assign s.receiver (.address_of (cellPlace s.address))
  change Triple L claim P (run_body _ _ (address ⨾ bindReceiver ⨾ tail) regs) Q
  rw [run_body]
  change Triple L claim P
    (run_statement (context_for F) F.locals address regs >>=
      and_then (run_body (context_for F) F.locals (bindReceiver ⨾ tail))) Q
  rw [bind_return addr,and_then]
  let addressed := Denotation.update regs s.address (.ptr value)
  have addrRead : addressed s.address = some (.ptr value) := by simp [addressed,Denotation.update,eqb]
  have receiver := borrow_statement (locate_cell addrRead) fits typed.receiverType
  change Triple L claim P (run_body _ _ (bindReceiver ⨾ tail) addressed) Q
  rw [run_body]
  change Triple L claim P
    (run_statement (context_for F) F.locals bindReceiver addressed >>=
      and_then (run_body (context_for F) F.locals tail)) Q
  rw [bind_return receiver,and_then]
  apply next _ (by simp [Denotation.update,eqb,value])
  intro x hx
  simp only [SliceReceiver.scratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hx
  simp [addressed,Denotation.update,eqb,hx,keep x hx.1,b,a]

private theorem swap_step {a b x y dst : Local} {tail : Body} {K : Pred C}
    (machine : L.machine_state = machine_state C machineClaims)
    (slots : ∀ i ∈ [a,b,x,y], local_type F i = some pointerType)
    (unitSlot : local_type F dst = some (.scalar .unit)) (a1 : a ≠ 1)
    (distinct : [a,b,x,y].Nodup) (haveLeft : l 0 = some (.ptr left))
    (haveRight : l 1 = some (.ptr right)) (leftTy : HasType D pointerType (.ptr left))
    (rightTy : HasType D pointerType (.ptr right))
    (next
      : ∀ regs,
          body L claim (context_for F) F.locals tail regs
            (ReferenceCell C D left oldRight ∗ ReferenceCell C D right old ∗ K) Q)
    : body L claim (context_for F) F.locals (swapCode a b x y dst tail) l
        (ReferenceCell C D left old ∗ ReferenceCell C D right oldRight ∗ K) Q := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil, and_true]
    at distinct
  obtain ⟨⟨ab,ax,ay⟩,⟨bx,by'⟩,xy⟩ := distinct
  unfold swapCode
  apply body_assign (copy_run (slots a (by simp)) haveLeft leftTy)
  apply body_assign
    (copy_run (slots b (by simp)) (by simpa [Denotation.update,eqb,Ne.symm a1]) rightTy)
  apply body_load_cell machine (locate_cell (by simp [Denotation.update,eqb,ab]))
    (slots x (by simp))
  intro hx
  rw [← sep_assoc,sep_comm (ReferenceCell C D left old),sep_assoc]
  apply body_load_cell machine (locate_cell (by simp [Denotation.update,eqb,bx]))
    (slots y (by simp))
  intro hy
  rw [← sep_assoc,sep_comm (ReferenceCell C D right oldRight),sep_assoc]
  apply body_store_cell machine (locate_cell (by simp [Denotation.update,eqb,ab,ax,ay]))
    (by simp [Denotation.read,Denotation.update,eqb]) hy
  rw [← sep_assoc,sep_comm (ReferenceCell C D left oldRight),sep_assoc]
  apply body_store_cell machine (locate_cell (by simp [Denotation.update,eqb,bx,by']))
    (by simp [Denotation.read,Denotation.update,eqb,xy]) hx
  rw [← sep_assoc,sep_comm (ReferenceCell C D right old),sep_assoc]
  exact body_assign (assign_value unitSlot unit_type rfl (fun _ => rfl)) (next _)

private theorem open_cells {base : Local → Pointer} {t : Code Flow}
    (step
      : ∀ old oldRight,
          Triple L claim
            (e.before (D := D) (base 0) (base 1) old oldRight
              ∗ e.frame (D := D) (base 1) old oldRight carry)
            t Q)
    : Triple L claim (bundle (e.argument (D := D)) base [0,1] ∗ carry) t Q := by
  cases kind : e.kind
  · simp [bundle,sep_assoc,Exchange.argument,kind]
    rw [NestedReference.frame]
    apply unpack
    intro old
    simpa [Exchange.before,Exchange.frame,Exchange.rightValue,kind] using step old (base 1)
  · simp [bundle,sep_assoc,Exchange.argument,kind]
    rw [NestedReference.frame]
    apply unpack
    intro old
    let pre := ReferenceCell C D (base 0) old
    let P : Pred C := e.referent (D := D) (.ptr old)
    let Y := NestedReference D (e.referent (C := C) (D := D)) (.ptr (base 1))
    change Triple L claim (pre ∗ P ∗ Y ∗ carry) t Q
    rw [show pre ∗ P ∗ Y ∗ carry = Y ∗ pre ∗ P ∗ carry by ac_rfl]
    rw [NestedReference.frame]
    apply unpack
    intro oldRight
    have running := step old oldRight
    simp only [Exchange.before,Exchange.frame,Exchange.rightValue,kind] at running
    apply consequence _ running (fun _ => entails_refl _)
    unfold pre P
    rw [show ReferenceCell C D (base 1) oldRight ∗ e.referent (D := D) (.ptr oldRight)
        ∗ ReferenceCell C D (base 0) old ∗ e.referent (D := D) (.ptr old) ∗ carry =
      (ReferenceCell C D (base 0) old ∗ ReferenceCell C D (base 1) oldRight)
        ∗ e.referent (D := D) (.ptr old) ∗ e.referent (D := D) (.ptr oldRight) ∗ carry by ac_rfl]
    exact entails_refl _

/-- Execute a checked exchange with an arbitrary private frame. A callee
    can use the empty frame because its contract lends only the pointer cells. -/
theorem ExchangeBody.run {src : Borrow.Flow.Source} {f : Language.Function}
    {extra : Pred C} (typed : ExchangeBody F src f e)
    (machine : L.machine_state = machine_state C machineClaims)
    (calls : e.contract (D := D) L claim carry) (haveLeft : l 0 = some (.ptr left))
    (haveRight : l 1 = some (.ptr right)) (leftTy : HasType D pointerType (.ptr left))
    (rightTy : HasType D pointerType (.ptr right))
    (result
      : HasType D e.resultType (e.resultValue old)
        → Entails
            (e.after (D := D) left right old oldRight ∗ (extra ∗ carry))
            (Q (.returning (e.resultValue old))))
    : Triple L claim
        (e.before (D := D) left right old oldRight ∗ (extra ∗ carry))
        (run_body (context_for F) F.locals f.body l) Q := by
  cases typed with
  | @call name target dst pc found early depth resolve dest pc0 pc1 pcDst pcTy _ code =>
      rw [code]
      have before : e.before (C := C) (D := D) left right old oldRight
          ∗ (extra ∗ carry) =
            extra ∗ (e.before (D := D) left right old oldRight ∗ carry) := by
        ac_rfl
      have after : extra ∗ (e.after (D := D) left right old oldRight ∗ carry)
          = e.after (D := D) left right old oldRight ∗ (extra ∗ carry) := by
        ac_rfl
      have contract := (calls target found left right old oldRight leftTy rightTy).frame (B := extra)
      rw [← before] at contract
      let initial := Denotation.update l pc (.int .u32 (.pos 0))
      let K (regs : Locals) := given
        (regs dst = some (e.resultValue old) ∧ HasType D e.resultType (e.resultValue old))
        (e.after (D := D) left right old oldRight ∗ (extra ∗ carry))
      have read0 : initial 0 = some (.ptr left) := by
        simp [initial,Denotation.update,eqb,Ne.symm pc0,haveLeft]
      have read1 : initial 1 = some (.ptr right) := by
        simp [initial,Denotation.update,eqb,Ne.symm pc1,haveRight]
      apply dispatch_exchange (K := K) pcTy
      · apply body_call (l := initial) (depth initial) (resolve initial)
          (by simp [Language.traverse,Language.bind,Denotation.read,read0,read1]) dest contract
        rintro _ ht rfl
        rw [after]
        apply jump _ _ pcTy (by decide)
        intro _ _ h
        exact ⟨by simp [Denotation.update,eqb],
          ⟨by simp [Denotation.update,eqb,Ne.symm pcDst],ht⟩,h⟩
      · intro regs out mono
        apply Rust.Proofs.with_fact
        rintro ⟨found,ht⟩
        apply body_sound
        have ret : Denotation.read (context_for F) regs (e.returnOperand dst)
            = some (e.resultValue old) := by
          cases kind : e.kind
          · simpa [Exchange.returnOperand,kind,Denotation.read] using found
          · simp [Exchange.returnOperand,Exchange.resultValue,kind]; rfl
        exact body_return ret ((result ht).then' (mono _))
  | @replace a b x dst pc kind _ a1 distinct pc0 pc1 pcDst pcTy slots _ code =>
      rw [code]
      simp only [Exchange.before,Exchange.after,Exchange.resultType,Exchange.resultValue,
        kind]
        at result ⊢
      let A := ReferenceCell C D left right ∗ (extra ∗ carry)
      let K (regs : Locals) := given (regs dst = some (.ptr old) ∧ HasType D pointerType (.ptr old)) A
      apply dispatch_exchange (K := K) pcTy
      · apply replace_from machine slots a1 distinct
          (by simpa [Denotation.update,eqb,Ne.symm pc0]) (by simpa [Denotation.update,eqb,Ne.symm pc1])
          leftTy rightTy
        intro regs found typedOld
        apply jump _ _ pcTy (by decide)
        intro _ _ h
        exact ⟨by simp [Denotation.update,eqb],
          ⟨by simpa [Denotation.update,eqb,Ne.symm pcDst] using found,typedOld⟩,h⟩
      · intro regs out mono
        apply Rust.Proofs.with_fact
        rintro ⟨found,typedOld⟩
        apply body_sound
        exact body_return found ((result typedOld).then' (mono _))
  | @swap a b x y dst pc k j kind _ a1 distinct pc0 pc1 pcTy slots unitSlot _ code =>
      rw [code]
      simp only [Exchange.before,Exchange.after,Exchange.resultType,Exchange.resultValue,
        kind]
        at result ⊢
      let A := (ReferenceCell C D left oldRight ∗ ReferenceCell C D right old)
        ∗ (extra ∗ carry)
      apply dispatch_exchange (K := fun _ => A) pcTy
      · rw [sep_assoc]
        apply swap_step machine slots unitSlot a1 distinct
          (by simpa [Denotation.update,eqb,Ne.symm pc0]) (by simpa [Denotation.update,eqb,Ne.symm pc1])
          leftTy rightTy
        intro regs
        apply jump _ _ pcTy (by decide)
        intro _ _ h
        exact ⟨by simp [Denotation.update,eqb],by simpa only [A,sep_assoc] using h⟩
      · intro regs out mono
        apply body_sound
        exact body_return (v := .unit) rfl ((result unit_type).then' (mono _))

/-- Check the actual invocation, including the frame reservation and the
    return type check, against the cell update and exact returned value. -/
theorem ExchangeBody.denotes {src : Borrow.Flow.Source} {f : Language.Function}
    {generics : List Concrete} (typed : ExchangeBody F src f e)
    (machine : L.machine_state = machine_state C machineClaims)
    (calls : e.contract (D := D) L claim carry)
    (env : Denotation.context_of D f generics = some (context_for F))
    (locals : F.locals = local_types f) (params : f.parameters = [.non_null,.non_null])
    (result : concrete (context_for F) f.result = some F.result)
    (out : F.result = e.resultType) (leftTy : HasType D pointerType (.ptr left))
    (rightTy : HasType D pointerType (.ptr right))
    : Triple L claim (e.before (D := D) left right old oldRight ∗ carry)
        (denotation D f generics [.ptr left,.ptr right] e.resultType)
        (fun v =>
          given (HasType D e.resultType v ∧ v = e.resultValue old)
            (e.after (D := D) left right old oldRight ∗ carry)) := by
  rw [← out]
  let post := fun v => given (v = e.resultValue old) (e.after (D := D) left right old oldRight ∗ carry)
  refine function_rule (X := ⟨F,claim,post⟩) env locals ?_ result (fun v hv _ _ h => ?_)
    ?_
  · rw [params]
    have lp := (has_type_iff (F := F) (ty := .non_null) rfl).mpr leftTy
    have rp := (has_type_iff (F := F) (ty := .non_null) rfl).mpr rightTy
    simp [have_types,lp,rp]
  · exact ⟨⟨hv,h.1⟩,h.2⟩
  · intro _
    have run := typed.run (extra := emp) (Q := post_of ⟨F,claim,post⟩ .in_function)
      (l := fun i => ([.ptr left,.ptr right] : List Value)[i]?)
      machine calls rfl rfl leftTy rightTy (by
        intro hv view bank h
        exact ⟨out.symm ▸ hv,rfl,by simpa only [emp_sep] using h⟩)
    simp only [code_at,resume,and_then]
    apply bind_triple (by simpa only [emp_sep] using run)
    exact fun _ => Triple.ret (entails_refl _)

variable {interpret : C → Pred C} {claims : RunClaims} {contracts : Contracts C}
  {Z : Scene D (Stored.setting interpret D claims contracts)}
  {laws : HolderLaws Z} {s : Checker.State} {around : Around}
  {goal : Ends → Models → Prop} {f : Language.Function}

/-- The caller opens the two holders once. Either implementation of an
    exchange preserves the referents and establishes the same result ownership. -/
theorem ExchangeInput.safe {src : Borrow.Flow.Source}
    (input : ExchangeInput Z s around f e) (arity : f.parameters.length = 2)
    (leftTy : local_type Z.typing.frame 0 = some pointerType)
    (rightTy : local_type Z.typing.frame 1 = some pointerType)
    (result : Z.typing.frame.result = e.resultType)
    (typed : ExchangeBody Z.typing.frame src f e)
    (calls
      : e.contract (D := D) (Stored.setting interpret D claims contracts).logic
          (activation (Stored.setting interpret D claims contracts) Z.typing).claim
          Z.typing.carried)
    : Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function)) := by
  apply safe_iff.mpr
  intro W holds _ ended _ l knows _
  obtain ⟨base,read,types,openHolders⟩ := prepare_registers
    (roots := [0,1]) (P := e.argument (D := D)) input.frame (by decide)
    (by
      intro i mem
      rw [arity]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl
      · exact ⟨by decide,leftTy⟩
      · exact ⟨by decide,rightTy⟩)
    input.holder holds knows ended
  apply openHolders
  apply open_cells
  intro old oldRight
  have run :=
    typed.run (machineClaims := claims)
      (extra := e.referent (D := D) (.ptr old) ∗
        e.referent (D := D) (.ptr (e.rightValue (base 1) oldRight)))
      rfl calls (read 0 (by decide))
      (read 1 (by decide)) (types 0 (by decide)) (types 1 (by decide))
      (Q := post_of (activation _ Z.typing) .in_function)
      (old := old) (oldRight := oldRight) (by
        intro hv view bank resources
        exact ⟨result.symm ▸ hv,input.result (base 0) (base 1) old oldRight hv view bank
          (by simpa only [Exchange.frame,sep_assoc] using resources)⟩)
  simp only [code_at,resume,and_then]
  apply bind_triple (by simpa only [Exchange.frame,sep_assoc] using run)
  exact fun _ => Triple.ret (entails_refl _)

end Rust.References
