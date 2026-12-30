-- Local: Combine independent incoming holders, two-phase borrowing and a conditional call.
import Checks.RustControl
import Checks.RustRoutes

namespace Tests.Rust.Control.Mixed
open Rattle Rattle.Language Rattle.Triples Rattle.Assertions Rattle.Sep.Statements
open Rattle.Checker Rattle.Ownership Rattle.Typing Rattle.Triples.State
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow Rust.References Rust.Transfers

-- The two alternatives have the same reads and writes. Only one invokes echo.
private def finish : Body := .return (.copy 2) ⨾ .skip
private def yes : Body := .call 2 (.function 18 []) [.copy 4] ⨾ finish
private def no : Body := .assign 2 (.operand (.copy 4)) ⨾ finish

private def target : Language.Function :=
  ⟨
    ⟨0,[]⟩,[.non_null,.non_null],
    .bool,[.bool,.non_null,.bool,.bool],
    .assign 3 (.address_of (.deref (.copy 1) .bool))
    ⨾ .assign 5 (.load (.deref (.copy 0) .bool))
    ⨾ .assign 4 (.operand (.copy 5))
    ⨾ .assign 5 (.operand (.copy 4))
    ⨾ .store (.deref (.copy 3) .bool) (.copy 5)
    ⨾ .cond (.copy 4) yes no
    ⨾ .skip
  ⟩

private def raw : List Rust.Borrow.Places.Event :=
  [
    (1,⟨[.behind],.share 7⟩),(3,⟨[],.write⟩),
    (0,⟨[.behind],.copy⟩),(4,⟨[],.write⟩),(1,⟨[.behind],.lend 7⟩),
    (4,⟨[],.copy⟩),(3,⟨[.behind],.write⟩),(4,⟨[],.copy⟩),
    (4,⟨[],.copy⟩),(2,⟨[],.write⟩),(2,⟨[],.move⟩)
  ]

private def src : Source where
  accesses _ i := if i = 0 then some (raw,[]) else none
  permissions _ _ := ⟨True,True⟩
  reference
    | 0 => some false
    | 1 | 3 => some true
    | _ => none
  outlivesResult _ := False

private def loan : Loan := ⟨1,3,7,[.behind],true⟩

private def steps : List Step :=
  [
    .reserve loan,
    .read 0 [.behind] false,
    .write 4 [],
    .activate loan,
    .read 4 [] false,
    .write 3 [.behind],
    .finish 1 7,
    .read 4 [] false,
    .read 4 [] false,
    .write 2 [],
    .read 2 [] true
  ]

-- The pointer is already computed, but an access through it still requires activation.
theorem reservation_blocks_store
    : ¬ Via src (update (initial src target) (.reserve loan)) 3 true := by
  rintro ⟨o,_,eq,h,_⟩
  change some ⟨some (.input (1,[])),[7],true⟩ = some o at eq
  cases eq
  obtain ⟨a,ha⟩ := h.2 7 (.head _)
  exact Bool.false_ne_true (congrArg Active.reserved (Option.some.inj ha).symm)

theorem borrow : Rust.BorrowSafe src target := by
  refine ⟨single steps,single_checks ?_ ?_ ?_⟩
  · refine ⟨(· = 0),rfl,?_⟩
    rintro _ rfl
    refine ⟨steps,[],rfl,rfl,by simp,?_,by simp [steps],rfl,?_⟩
    · intro i u h
      simp [steps,Step.events,loan,Loan.finish,Loan.issue,Loan.bindChild,release] at h
      rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
    · intro _ h; contradiction
  · refine ⟨⟨rfl,rfl,by decide,rfl,⟨?_,trivial⟩,trivial⟩,
      ⟨rfl,?_,trivial⟩,⟨rfl,trivial⟩,⟨rfl,rfl,?_,trivial⟩,
      ⟨rfl,trivial⟩,⟨rfl,?_,trivial⟩,⟨loan,false,rfl,rfl,by decide⟩,
      ⟨rfl,trivial⟩,⟨rfl,trivial⟩,⟨rfl,trivial⟩,⟨rfl,trivial⟩,trivial⟩
    · exact ⟨⟨some (.input (1,[])),[],true⟩,true,rfl,⟨rfl,by simp⟩,rfl,id⟩
    · exact ⟨⟨some (.input (0,[])),[],true⟩,false,rfl,⟨rfl,by simp⟩,rfl,id⟩
    · exact ⟨⟨some (.input (1,[])),[],true⟩,true,rfl,⟨rfl,by simp⟩,rfl,id⟩
    · refine ⟨⟨some (.input (1,[])),[7],true⟩,true,rfl,⟨rfl,?_⟩,rfl,id⟩
      intro k hk
      obtain rfl := List.mem_singleton.mp hk
      exact ⟨loan,rfl⟩
  · intro i _
    match i with
    | 0 | 1 | 2 | 3 | 4 =>
        simp [uses,onLocal,steps,Step.events,loan,Loan.issue,Loan.bindChild,Loan.finish,
          release,readMode,target,src,AcceptsFrom,fromEntry,afterInitialization,
          Places.Accepts,Places.Typed,Authorized,Places.Allowed,Accessible,available,
          CanRead,CanWrite,Places.advance]
        all_goals intro pre _ _; split <;> simp
    | _ + 5 => trivial

private def args : RegisterTypes where
  roots := [0,1]
  cap i := i == 1
  fields _ := [(0,.scalar .bool)]
  calls callee params result :=
    callee = ⟨18,[]⟩ ∧ params = [.scalar .bool] ∧ result = .scalar .bool

variable {D : Declarations} {F : Frame D}

private theorem typed (locals : F.locals = local_types target)
    (result : F.result = .scalar .bool)
    : Rust.WellTyped F src target (.registers args) := by
  have ptr (i) (hi : i = 0 ∨ i = 1 ∨ i = 3) : local_type F i = some (.scalar .non_null) := by
    rw [local_type,locals]; rcases hi with rfl|rfl|rfl <;> rfl
  have flag (i) (hi : i = 2 ∨ i = 4 ∨ i = 5) : local_type F i = some (.scalar .bool) := by
    rw [local_type,locals]; rcases hi with rfl|rfl|rfl <;> rfl
  refine .direct (events := raw) ⟨rfl,by decide,?_,?_,rfl⟩ rfl rfl ?_
  · intro i hi
    change i ∈ [0,1] at hi
    simp at hi
    rcases hi with rfl|rfl <;> exact ⟨by decide,ptr _ (by decide),rfl⟩
  · intro i hi _
    change i < 2 at hi
    match i with
    | 0 | 1 => decide
  refine .borrow (m := false) (.base (ty := .bool) (c := .scalar .bool) rfl)
    (ptr 1 (by decide)) (.head _) rfl (ptr 3 (by decide)) ?_
  refine .load (.base (ty := .bool) (c := .scalar .bool) rfl)
    (ptr 0 (by decide)) (.head _) rfl (flag 5 (by decide)) (flag 4 (by decide)) rfl rfl ?_
  refine .activate rfl ?_
  have read : TypedOperand F target (.scalar .bool) (.copy 4) [(4,⟨[],.copy⟩)] :=
    .register (move := false) (by decide) (flag 4 (by decide))
  refine .store (reads := [(4,⟨[],.copy⟩)]) (.base (ty := .bool) (c := .scalar .bool) rfl)
    (ptr 3 (by decide)) (.head _) rfl Write.bool_storable read (flag 5 (by decide)) rfl ?_
  refine .branch (reads := [(4,⟨[],.copy⟩)]) read ?_ ?_
  · refine .call (callee := ⟨18,[]⟩) (params := [.scalar .bool]) (result := .scalar .bool)
      (reads := [(4,⟨[],.copy⟩)]) rfl (fun _ => rfl) (fun _ => rfl)
      ⟨rfl,rfl,rfl⟩ (.cons read .nil) (flag 2 (by decide)) rfl ?_
    exact .ret (move := true) (by decide) (result.symm ▸ flag 2 (by decide))
  · refine .assign (reads := [(4,⟨[],.copy⟩)]) read (flag 2 (by decide)) rfl ?_
    exact .ret (move := true) (by decide) (result.symm ▸ flag 2 (by decide))

variable {C : Type} {interpret : C → Pred C} {m : RunClaims}
  {Z : Scene D (Stored.setting interpret D m (contracts C))}
  {laws : HolderLaws Z} {s : Checker.State} {around : Around}
  {goal : Ends → Models → Prop}

-- The actual echo contract is available only for a Boolean argument.
-- The callee returns the same Boolean and consumes none of the frame.
private theorem echoCalls (A : Pred C) (fold : Z.typing.fold = caller)
    : CallContracts D (Stored.setting interpret D m (contracts C)).logic
        (activation (Stored.setting interpret D m (contracts C)) Z.typing).claim args
        A := by
  rintro _ _ _ ⟨rfl,rfl,rfl⟩ vs types
  cases types with
  | @cons _ v _ _ hv more =>
      cases more
      obtain ⟨b,rfl⟩ : ∃ b, v = .bool b := by
        obtain ⟨_,_,enc⟩ := hv
        cases v <;> first | exact ⟨_,rfl⟩ | contradiction
      let row := rows interpret D m Z.typing.thread.id b
      refine ⟨row.z,A,?_,?_,?_,?_⟩
      · change CanCall Z.typing.fold _
        erw [fold,row.fold]
        exact ⟨id,.inl ⟨.first_below,id⟩⟩
      · erw [row.pre,emp_sep]
        exact entails_refl _
      · erw [row.fold]
        intro bad; contradiction
      intro v
      erw [row.post]
      rintro _ _ ⟨a,d,j,⟨rfl,_⟩,p⟩
      refine ⟨⟨⟨rfl,_,rfl⟩,trivial⟩,?_⟩
      change (emp ∗ A).holds _ _
      rw [emp_sep]
      exact A.mono (fun _ => id) ((space C).comm j) p

-- Removing the echo row cannot be repaired by choosing a different loan schedule.
theorem missing_contract {other : Contracts C}
    {scene : Scene D (Stored.setting interpret D m other)}
    (absent : ¬ Nonempty (other.Ghost (.call ⟨18,[]⟩ [.bool true] (.scalar .bool))))
    : ¬ Rust.SoundCalls scene (.registers args) := by
  intro calls
  obtain ⟨z,_⟩ := calls.1 ⟨18,[]⟩ [.scalar .bool] (.scalar .bool) ⟨rfl,rfl,rfl⟩
    [.bool true] (.cons ⟨rfl,_,rfl⟩ .nil)
  exact absent ⟨z⟩

private def own (C : Type) (D : Declarations) (i : Local) :=
  Referent C D (.scalar .bool) (args.cap i)

/-- The remaining assumptions concern the caller's frame, two input
    holders, the call measure and the result contract. -/
theorem safe (entry : FrameMatches Z s around target)
    (read : ReferenceTo Z s 0 (Readable C D (.scalar .bool)))
    (write : ReferenceTo Z s 1 (Writable C D (.scalar .bool)))
    (fold : Z.typing.fold = caller)
    (result
      : ∀ base w,
          HasType D Z.typing.frame.result w
          → Entails (bundle (own C D) base [0,1] ∗ Z.typing.carried)
              ((activation (Stored.setting interpret D m (contracts C)) Z.typing).post w))
    : Safe laws s around goal
        (.about .to_go_on (.before_body target.body .in_function)) := by
  refine Rust.Compatibility.type_soundness _ _ _
    (typed entry.locals (Option.some.inj entry.result.symm))
    (.registers (P := own C D) ⟨⟨entry,?_,fun _ _ => .whole,rfl,by simp [NestedCells,args]⟩,result⟩)
    ⟨echoCalls _ fold, (fun _ h => nomatch h), .empty rfl (fun _ => rfl)⟩ borrow (by intro _ _ h; cases h)
  intro i hi
  change i ∈ [0,1] at hi
  simp at hi
  rcases hi with rfl|rfl
  · exact read
  exact write

-- With the typed Boolean signature only, neither an echo equation nor
-- the callee's position in a well-founded order is an input.
private def api : Rust.Boundary.Interface :=
  fun callee sig => callee = ⟨18,[]⟩ ∧ sig = ⟨[.scalar .bool],.scalar .bool,none,[]⟩

theorem memory_safe
    {base : Scene D (Stored.setting interpret D m (Rust.Boundary.contracts C D api))}
    {rules : HolderLaws (Rust.Boundary.scene base)}
    (entry : FrameMatches (Rust.Boundary.scene base) s around target)
    (read : ReferenceTo (Rust.Boundary.scene base) s 0 (Readable C D (.scalar .bool)))
    (write : ReferenceTo (Rust.Boundary.scene base) s 1 (Writable C D (.scalar .bool)))
    : Safe rules s around goal
        (.about .to_go_on (.before_body target.body .in_function)) := by
  refine Rust.Compatibility.memory_type_soundness
    (typed entry.locals (Option.some.inj entry.result.symm)) borrow
    (.registers (P := own C D) ⟨entry,?_,fun _ _ => .whole,rfl,by simp [NestedCells,args]⟩) ?_
  · intro i hi
    change i ∈ [0,1] at hi
    simp at hi
    rcases hi with rfl|rfl
    · exact read
    exact write
  · refine ⟨?_,by simp [Rust.Inputs.args,args]⟩
    rintro _ _ _ ⟨rfl,rfl,rfl⟩
    exact ⟨none,⟨rfl,rfl⟩,rfl⟩

end Tests.Rust.Control.Mixed

namespace Tests.Rust.Control.Forward
open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Triples.State Rattle.Checker
open Rattle.Typing Rattle.Ownership
open Rust.Borrow.Flow Rust.Borrow.Places Rust.References Rust.Transfers
open Tests.Rust.Routes.Call

-- Use the MIR projection for forward_ref with a register implementation.
-- The result carries the input region past the dispatch edge.
private def arms : Arms :=
  .arm [0] (.call 1 (.function 10 []) [.copy 0] ⨾ toBlock 2 1 ⨾ .skip)
    (.otherwise (.return (.copy 1) ⨾ .skip))

private def target : Language.Function :=
  ⟨
    ⟨0,[]⟩,[.non_null],
    .non_null,[.non_null,.int .u32],
    toBlock 2 0 ⨾ .loop (dispatch 2 arms) ⨾ .skip
  ⟩

private def src := fromCrate #[Tests.Rust.Routes.Call.forward 10] 0 10 (some target)

private def ptr := Concrete.scalar .non_null

private def args : RegisterTypes where
  roots := [0]
  cap _ := false
  fields _ := [(0,.scalar .bool)]
  calls c ps t := c = ⟨10,[]⟩ ∧ ps = [ptr] ∧ t = ptr
  returns _ := .alias 0

-- A signature alone cannot authorize the caller to reuse the input
-- address as the result, even if every signature is declared.
example (api : Rust.Boundary.Interface) : ¬ Rust.Boundary.Uses api (.registers args) := by
  intro use
  obtain ⟨payload,_,eq⟩ := use.1 ⟨10,[]⟩ [ptr] ptr ⟨rfl,rfl,rfl⟩
  cases payload <;> cases eq

private def offsets (i : Nat) :=
  if i = 0 then initialLocations else focus initialLocations 1 (0,0)

set_option maxHeartbeats 1000000

private theorem first : src.accesses target 0 = some (pass.events,[1]) := by
  decide +kernel

private theorem last : src.accesses target 1 = some ([(1,⟨[],.move⟩)],[]) := by
  decide +kernel

theorem borrow : Rust.BorrowSafe src target :=
  safeTarget #[Tests.Rust.Routes.Call.forward 10] 0 10 target (some target) rfl rfl
    (by decide) (by decide +kernel) first last

variable {D : Declarations} {F : Frame D}

theorem typed (locals : F.locals = local_types target) (result : F.result = ptr)
    : Rust.WellTyped F src target (.registers args) := by
  have a : local_type F 0 = some ptr := by rw [local_type,locals]; rfl
  have b : local_type F 1 = some ptr := by rw [local_type,locals]; rfl
  have pc : local_type F 2 = some (.scalar (.int .u32)) := by rw [local_type,locals]; rfl
  refine .dispatch (pc := 2) (arms := arms) (count := 2)
    (offsets := fun j => Eq (offsets j)) ⟨rfl,by decide,?_,?_,rfl⟩ rfl (by decide) rfl rfl
    pc rfl ?_
  · intro i h
    obtain rfl : i = 0 := List.mem_singleton.mp h
    exact ⟨by decide,a,rfl⟩
  · intro i h _
    change i < 1 at h
    obtain rfl : i = 0 := by omega
    decide
  rintro j _ _ _ _ bound _ row rfl
  change j < 2 at bound
  match j with
  | 0 =>
      cases Option.some.inj (first.symm.trans row)
      refine ⟨[(0,pass)],by decide +kernel,.ordinary ?_⟩
      refine .routedCall (inputs := [⟨(0,[]),false⟩]) (links := [((0,[]),(1,[]))])
        (req := pass.requires) (callee := ⟨10,[]⟩) (params := [ptr]) (result := ptr)
        rfl (fun _ => rfl) (fun _ => rfl) ⟨rfl,rfl,rfl⟩
        (.cons (.register (move := false) (by decide) a) .nil) b
        (.alias (n := 0) (m := false) rfl rfl rfl) ?_
      exact .jump pc rfl (by decide) ⟨rfl,1,by simp,rfl,by decide,rfl⟩
  | 1 =>
      cases Option.some.inj (last.symm.trans row)
      exact ⟨
        [],
        by decide +kernel,
        .ordinary <| .ret (move := true) (by decide) (result.symm ▸ b)
      ⟩
  | _ + 2 => omega

-- Returning a different pointer of the right type violates the alias rule.
example (p q : Pointer) (different : p ≠ q)
    : ¬ (args.returns ⟨10,[]⟩).Holds D ptr [.ptr p] (.ptr q) := by
  intro h
  exact different (Value.ptr.inj (Option.some.inj h))

end Tests.Rust.Control.Forward
