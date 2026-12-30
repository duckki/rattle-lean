-- Local: Recover register operations from any checked placement of loan ends.
module

public import Rust.Proofs.Compatibility.References.Views
public import Rust.Proofs.Compatibility.References.Actions
public import Rust.Proofs.Compatibility.Storage.Transfers

@[expose] public section
namespace Rust.References

open Rattle Rattle.Language Rattle.Assertions Rattle.Denotation Rattle.Triples
open Rattle.Triples.State Rattle.Sep.Statements Rust.Proofs Rust.Transfers
open Rust.Borrow.Places Rust.Borrow.Flow Rust.Compatibility
open Rust.Storage (written)
open Rattle.Typing (Side)

variable {C : Type} {D : Declarations} {F : Frame D} {f : Language.Function}
  {src : Source} {fields : List (Nat × Concrete)} {starts : Locations}
  {xs : List Step} {body : Body} {s : Point} {i j : Local} {path : Path}
  {l : Locals} {base : Local → Pointer} {cap : Local → Bool} {P : Value → Pred C}

private theorem written_borrow {k : Rattle.Typing.Key} {m : Bool}
    : written (s.after [.borrow ⟨i,j,k,.behind :: path,m⟩]) = set (written s) j := by
  funext a
  by_cases owner : i = a <;> by_cases child : j = a <;> cases h : s.locals a <;>
    simp [written,Point.after,uses,onLocal,Step.events,Loan.issue,Loan.bindChild,
      Transfers.set,owner,child,show (a = j) = (j = a) from propext eq_comm,h,afterUse]

private theorem written_reserve {k : Rattle.Typing.Key}
    : written (s.after [.reserve ⟨i,j,k,.behind :: path,true⟩]) = set (written s) j :=
  written_borrow (m := false)

private theorem written_activate {a : Loan}
    : written (s.after [.activate a]) = written s := by
  funext r
  by_cases owner : a.owner = r <;> cases h : s.locals r <;> cases m : a.mutable <;> cases pp : a.path <;>
    simp [written,Point.after,uses,onLocal,Step.events,Loan.finish,Loan.issue,owner,m,pp,
      release,h,afterUse]

private theorem written_retain {a : Loan}
    : written (s.after [.retain a]) = written s := by
  funext r
  by_cases owner : a.owner = r <;> cases h : s.locals r <;> cases pp : a.path <;>
    simp [written,Point.after,uses,onLocal,Step.events,Loan.finish,owner,pp,
      release,h,afterUse]

private theorem written_finish {k : Rattle.Typing.Key}
    : written (s.after [.finish i k]) = written s := by
  funext a
  by_cases owner : i = a <;> cases h : s.locals a <;>
    simp [written,Point.after,uses,onLocal,Step.events,owner,release,h,afterUse]

private theorem written_write : written (s.after [.write j []]) = set (written s) j := by
  funext a
  by_cases dest : j = a <;> cases h : s.locals a <;>
    simp [written,Point.after,uses,onLocal,Step.events,Transfers.set,dest,
      show (a = j) = (j = a) from propext eq_comm,h,afterUse]

private theorem written_store
    : written (s.after [.write i (.behind :: path)]) = written s := by
  funext a
  by_cases owner : i = a <;> cases h : s.locals a <;>
    simp [written,Point.after,uses,onLocal,Step.events,owner,h,afterUse]

theorem scratch_ready {v : Value} {c : Concrete} {init : Local → Bool}
    (ty : local_type F j = some c) (has : HasType D c v)
    (ready : Transfers.Ready F init l)
    : Transfers.Ready F init (Denotation.update l j v) := by
  intro i t get ok
  apply write_ready ty has ready i t get
  simp [Transfers.set,ok]

variable {stop : Point} {raw : List Action} {event : Action}
  {mode : Bool} {c : Concrete} {v : Value}

/-- An unconsumed source suffix and its checked realization, with the
    original row's final point fixed. The length of the schedule may differ
    from the number of source events. -/
def Pending (F : Frame D) (src : Source) (f : Language.Function) (cap : Local → Bool)
    (base : Local → Pointer) (stop : Point) (starts : Locations) (l : Locals)
    (raw : List Action) :=
  ∃ s xs,
    ValidBlock src f s xs
    ∧ xs.flatMap visibleActions = raw
    ∧ s.after xs = stop
    ∧ Views src s.env cap base starts l
    ∧ Transfers.Ready F (written s) l

-- Both reservation and activation remain visible in the source row.
def Visible : Step → Prop
  | .finish .. | .retain _ => False
  | _ => True

private theorem Pending.expose (h : Pending F src f cap base stop starts l raw)
    : ∃ s xs,
        ValidBlock src f s xs
        ∧ xs.flatMap visibleActions = raw
        ∧ s.after xs = stop
        ∧ Views src s.env cap base starts l
        ∧ Transfers.Ready F (written s) l
        ∧ ∀ e tail, xs = e :: tail → Visible e := by
  obtain ⟨s,xs,valid,eq,last,views,ready⟩ := h
  induction xs generalizing s with
  | nil => exact ⟨_,_,valid,eq,last,views,ready,by simp⟩
  | cons e xs ih =>
      cases e with
      | finish i k =>
          apply ih (s := s.after [.finish i k])
          · exact ((valid_append _ _ _ [.finish i k] xs).mp valid).2
          · exact eq
          · rw [Point.after_append]; exact last
          · exact views.finish
          rw [written_finish]; exact ready
      | retain a =>
          apply ih (s := s.after [.retain a])
          · exact ((valid_append _ _ _ [.retain a] xs).mp valid).2
          · exact eq
          · rw [Point.after_append]; exact last
          · exact ⟨views.referencesOnly,views.live⟩
          rw [written_retain]; exact ready
      | _ =>
          exact ⟨_,_,valid,eq,last,views,ready,by rintro _ _ h; cases h; trivial⟩

theorem Pending.pop (h : Pending F src f cap base stop starts l (event :: raw))
    : ∃ s e xs,
        Visible e
        ∧ visibleActions e ++ xs.flatMap visibleActions = event :: raw
        ∧ ValidBlock src f s (e :: xs)
        ∧ Views src s.env cap base starts l
        ∧ Transfers.Ready F (written s) l
        ∧ ∀ {starts' l'},
            Views src (s.after [e]).env cap base starts' l'
            → Transfers.Ready F (written (s.after [e])) l'
            → Pending F src f cap base stop starts' l' (xs.flatMap visibleActions) := by
  obtain ⟨s,ys,valid,eq,last,views,ready,visible⟩ := h.expose
  cases ys with
  | nil => contradiction
  | cons e xs =>
      refine ⟨s,e,xs,visible _ _ rfl,eq,valid,views,ready,?_⟩
      intro _ _ next regs
      refine ⟨s.after [e],xs,
        ((valid_append _ _ _ [e] xs).mp valid).2,rfl,?_,next,regs⟩
      rw [Point.after_append]; exact last

theorem Pending.done (h : Pending F src f cap base stop starts l [])
    : Views src stop.env cap base starts l ∧ Transfers.Ready F (written stop) l := by
  obtain ⟨s,ys,_,eq,last,views,ready,visible⟩ := h.expose
  cases ys with
  | nil => subst stop; exact ⟨views,ready⟩
  | cons e xs =>
      have clear := visible _ _ rfl
      cases e <;> contradiction

theorem Pending.scratch (h : Pending F src f cap base stop starts l raw)
    (plain : src.reference j = none) (ty : local_type F j = some c) (has : HasType D c v)
    : Pending F src f cap base stop starts (Denotation.update l j v) raw := by
  obtain ⟨_,_,valid,eq,last,views,ready⟩ := h
  exact ⟨_,_,valid,eq,last,views.overwrite plain,scratch_ready ty has ready⟩

private theorem write_head {e : Step} (visible : Visible e)
    (eq : visibleActions e ++ xs.flatMap visibleActions = .inl (i,⟨path,.write⟩) :: raw)
    : e = .write i path ∧ xs.flatMap visibleActions = raw := by
  cases e with
  | write =>
      simp [visibleActions,Step.source,Step.events] at eq
      obtain ⟨⟨rfl,rfl⟩,rest⟩ := eq
      exact ⟨rfl,rest⟩
  | read _ _ m => cases m <;> simp [visibleActions,Step.source,Step.events,readMode] at eq
  | borrow a | borrowParts a _ _ | borrowField a _ _ | activate a =>
      cases m : a.mutable <;> simp [visibleActions,Step.source,Step.events,Loan.issue,m] at eq
  | _ => first | contradiction | simp [visibleActions,Step.source,Step.events] at eq

private theorem Pending.no_binding
    (h : Pending F src f cap base stop starts l (.inl (j,⟨[],.write⟩) :: raw))
    (child : (src.reference j).isSome)
    : False := by
  obtain ⟨_,_,_,visible,eq,valid,_⟩ := h.pop
  obtain ⟨rfl,_⟩ := write_head visible eq
  have plain : src.contains j [] = false := valid.1.valid.1
  simp [Source.contains,child] at plain

-- A reference binding is the second event of an address assignment.
-- No independently typed continuation can start with that event.
private def NoBinding (src : Source) (raw : List Action) :=
  ∀ j p rest, raw = .inl (j,⟨p,.write⟩) :: rest → Side.behind ∉ p → src.kind (j,p) = none

private theorem TypedOperand.no_binding {op reads}
    (input : TypedOperand F f c op reads) (tail : NoBinding src raw)
    : NoBinding src (reads.map Sum.inl ++ raw) := by
  cases input with
  | constant => exact tail
  | @register _ m => intro _ _ _ h; cases m <;> cases h

private theorem Arguments.no_binding {cs ops reads}
    (inputs : Arguments F f cs ops reads) (tail : NoBinding src raw)
    : NoBinding src (reads.map Sum.inl ++ raw) := by
  induction inputs with
  | nil => exact tail
  | cons input _ ih => rw [List.map_append,List.append_assoc]; exact input.no_binding ih

private theorem Operations.no_binding {args edge}
    (ops : Operations F f src args edge starts raw body)
    : NoBinding src raw := by
  induction ops with
  | @borrow _ _ _ _ m => intro _ _ _ h; cases m <;> cases h
  | returnOperand arg =>
      simpa using arg.no_binding (src := src) (raw := []) (by intro _ _ _ h; cases h)
  | activate | load | jump | forward | routedCall | diverge => intro _ _ _ h; cases h
  | compute _ input _ _ plain _ _ | call _ _ _ _ input _ plain _ _ =>
      apply input.no_binding
      intro _ _ _ h _; cases h; exact plain
  | store _ _ _ _ _ input _ _ _ _ =>
      apply input.no_binding
      intro _ _ _ h no; cases h; exact False.elim (no (.head _))
  | branch input _ _ ih _ => exact input.no_binding ih

theorem Pending.activate {k : Rattle.Typing.Key} {args edge}
    (h : Pending F src f cap base stop starts l (.inl (i,⟨path,.lend k⟩) :: raw))
    (separate : separateActivation k raw = true)
    (ops : Operations F f src args edge starts raw body)
    : Pending F src f cap base stop starts l raw := by
  obtain ⟨s,e,xs,visible,eq,valid,views,ready,next⟩ := h.pop
  cases e with
  | activate a =>
      cases m : a.mutable <;> simp [visibleActions,Step.source,Loan.issue,m] at eq
      rw [← eq.2]
      apply next views.activate
      rw [written_activate]; exact ready
  | borrow a =>
      cases m : a.mutable <;> simp [visibleActions,Step.source,Step.events,Loan.issue,Loan.bindChild,m] at eq
      have child : src.kind (a.child,[]) = some a.mutable := valid.1.valid.2.2.1
      rw [ops.no_binding _ _ _ eq.2.symm List.not_mem_nil] at child
      contradiction
  | read _ _ m => cases m <;> simp [visibleActions,Step.source,Step.events,readMode] at eq
  | borrowParts a p ps =>
      cases m : a.mutable <;> simp [visibleActions,Step.source,Step.events,Loan.issue,m] at eq
      simp [← eq.2,← eq.1.2.2,separateActivation] at separate
  | borrowField a _ _ =>
      cases m : a.mutable <;> simp [visibleActions,Step.source,Step.events,Loan.issue,m] at eq
      have ty := valid.1.valid.2.2.2.1
      rw [ops.no_binding _ _ _ eq.2.symm valid.1.valid.2.1] at ty
      contradiction
  | _ => first | contradiction | simp [visibleActions,Step.source,Step.events] at eq

theorem Pending.borrow {k : Rattle.Typing.Key} {off : Nat}
    (h
      : Pending F src f cap base stop starts l
          (.inl (i,⟨.behind :: path,if mode then .lend k else .share k⟩)
            :: .inl (j,⟨[],.write⟩)
            :: raw))
    (child : (src.reference j).isSome)
    : l i = some (.ptr (offset_by (base (starts i).1) (starts i).2))
      ∧ (local_type F j = some (.scalar .non_null)
          → HasType D (.scalar .non_null)
              (.ptr (offset_by (base (starts i).1) ((starts i).2 + off)))
          → Pending F src f cap base stop
              (focus starts j ((starts i).1,(starts i).2 + off))
              (Denotation.update l j
                (.ptr (offset_by (base (starts i).1) ((starts i).2 + off))))
              raw) := by
  obtain ⟨s,e,xs,visible,eq,valid,views,ready,next⟩ := h.pop
  cases e with
  | borrow a =>
      obtain ⟨o,b,key,p,m⟩ := a
      cases mode <;> cases m <;>
        simp [visibleActions,Step.source,Step.events,Loan.issue,Loan.bindChild] at eq
      all_goals
        obtain ⟨⟨rfl,rfl,rfl⟩,rfl,rest⟩ := eq
        refine ⟨(views.via valid.1.valid.2.2.2.1.1).1,?_⟩
        intro dest has
        rw [← rest]
        apply next (views.borrow valid.1.valid)
        rw [written_borrow]
        exact write_ready dest has ready
  | reserve a =>
      obtain ⟨o,b,key,p,m⟩ := a
      have mutable : m = true := valid.1.valid.1
      subst m
      cases mode <;> simp [visibleActions,Step.source,Step.events,Loan.bindChild] at eq
      obtain ⟨⟨rfl,rfl,rfl⟩,rfl,rest⟩ := eq
      refine ⟨(views.via valid.1.valid.2.2.2.2.1.1).1,?_⟩
      intro dest has
      rw [← rest]
      apply next (views.borrow valid.1.valid.2)
      rw [written_reserve]
      exact write_ready dest has ready
  | activate a =>
      have tail := next (l' := l) views.activate (by rw [written_activate]; exact ready)
      cases mode <;> cases m : a.mutable <;> simp [visibleActions,Step.source,Loan.issue,m] at eq
      all_goals rw [eq.2] at tail; exact False.elim (tail.no_binding child)
  | read _ _ m =>
      cases m <;> cases mode <;> simp [visibleActions,Step.source,Step.events,readMode] at eq
  | borrowParts a _ _ | borrowField a _ _ =>
      cases mode <;> cases m : a.mutable <;> simp [visibleActions,Step.source,Step.events,Loan.issue,m] at eq
  | _ =>
      first | contradiction | cases mode <;> simp [visibleActions,Step.source,Step.events] at eq

theorem Pending.assign
    (h : Pending F src f cap base stop starts l (.inl (j,⟨[],.write⟩) :: raw))
    (plain : src.reference j = none) (ty : local_type F j = some c) (has : HasType D c v)
    : Pending F src f cap base stop starts (Denotation.update l j v) raw := by
  obtain ⟨s,e,xs,visible,eq,_,views,ready,next⟩ := h.pop
  obtain ⟨rfl,rest⟩ := write_head visible eq
  rw [← rest]
  have kept := views.overwrite (v := v) plain
  apply next ⟨kept.referencesOnly,?_⟩
  · rw [written_write]
    exact write_ready ty has ready
  intro i o m hit valid ref
  have other : i ≠ j := by rintro rfl; simp [plain] at ref
  apply kept.live i o m _ valid ref
  change renew s.env j [] (i,[]) = some o at hit
  simpa [renew,other,Environment.origins] using hit

theorem Pending.store
    (h
      : Pending F src f cap base stop starts l (.inl (i,⟨.behind :: path,.write⟩) :: raw))
    : l i = some (.ptr (offset_by (base (starts i).1) (starts i).2))
      ∧ cap (starts i).1 = true
      ∧ Pending F src f cap base stop starts l raw := by
  obtain ⟨s,e,xs,visible,eq,valid,views,ready,next⟩ := h.pop
  obtain ⟨rfl,rest⟩ := write_head visible eq
  obtain ⟨ptr,mode⟩ := views.store (i := i) (path := path) valid.1.valid
  rw [← rest]
  exact ⟨ptr,mode,next ⟨views.referencesOnly,views.live⟩ (by rw [written_store]; exact ready)⟩

theorem Pending.load
    (h : Pending F src f cap base stop starts l (.inl (i,⟨.behind :: path,.copy⟩) :: raw))
    : l i = some (.ptr (offset_by (base (starts i).1) (starts i).2))
      ∧ Pending F src f cap base stop starts l raw := by
  obtain ⟨s,e,xs,visible,eq,valid,views,ready,next⟩ := h.pop
  cases e with
  | read owner _ m =>
      cases m <;> simp [visibleActions,Step.source,Step.events,readMode] at eq
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
      refine ⟨views.read valid.1.valid,next views ?_⟩
      have same : written (s.after [.read owner (.behind :: path) false]) = written s := by
        funext a
        by_cases own : owner = a <;> cases h : s.locals a <;>
          simp [written,Point.after,uses,onLocal,Step.events,own,h,afterUse]
      rw [same]; exact ready
  | borrow a | borrowParts a _ _ | borrowField a _ _ | activate a =>
      cases m : a.mutable <;> simp [visibleActions,Step.source,Step.events,Loan.issue,m] at eq
  | _ => first | contradiction | simp [visibleActions,Step.source,Step.events] at eq

-- A terminal giveBack and a plain move have the same source event.
-- Either needs a written register. Only the latter consumes its origin.
theorem Pending.register
    (h : Pending F src f cap base stop starts l (.inl (i,⟨[],readMode mode⟩) :: raw))
    (bound : i < (local_types f).length) (ty : local_type F i = some c)
    : ∃ v, l i = some v ∧ HasType D c v ∧ Pending F src f cap base stop starts l raw := by
  obtain ⟨s,e,xs,visible,eq,valid,views,ready,next⟩ := h.pop
  have origin
      : (e = .read i [] mode ∨ e = .giveBack i ∧ mode = true)
        ∧ xs.flatMap visibleActions = raw := by
    cases e with
    | read _ _ m =>
        cases m <;> cases mode <;> simp [visibleActions,Step.source,Step.events,readMode] at eq
        all_goals obtain ⟨⟨rfl,rfl⟩,rest⟩ := eq; exact ⟨.inl rfl,rest⟩
    | giveBack =>
        cases mode <;> simp [visibleActions,Step.source,Step.events,readMode] at eq
        obtain ⟨rfl,rest⟩ := eq
        exact ⟨.inr ⟨rfl,rfl⟩,rest⟩
    | borrow a | borrowParts a _ _ | borrowField a _ _ | activate a =>
        cases mode <;> cases m : a.mutable <;> simp [visibleActions,Step.source,Step.events,Loan.issue,m,readMode] at eq
    | _ =>
        first | contradiction | cases mode <;> simp [visibleActions,Step.source,Step.events,readMode] at eq
  obtain ⟨which,rest⟩ := origin
  have events : e.events = [(i,⟨[],readMode mode⟩)] := by
    rcases which with rfl | ⟨rfl,rfl⟩ <;> rfl
  have init : written s i = true := by
    have ok := ((valid_append _ _ _ [e] xs).mp valid).1.2 i bound
    unfold written
    cases hs : s.locals i with
    | some => rfl
    | none =>
        rw [hs] at ok
        cases mode <;> simp [CheckAt,uses,onLocal,events,readMode,AcceptsFrom,fromEntry,
          afterInitialization] at ok
  obtain ⟨w,get,typed⟩ := ready i _ ty init
  refine ⟨w,get,typed,?_⟩
  rw [← rest]
  apply next
  · rcases which with rfl | ⟨rfl,rfl⟩
    · cases mode
      · exact views
      exact ⟨views.referencesOnly,(views.removed (slot := (i,[]))).live⟩
    exact views
  have same : written (s.after [e]) = written s := by
    funext a
    by_cases own : i = a <;> cases hs : s.locals a <;> cases mode <;>
      simp [written,Point.after,uses,onLocal,events,own,hs,afterUse,readMode]
  rw [same]; exact ready

end Rust.References
