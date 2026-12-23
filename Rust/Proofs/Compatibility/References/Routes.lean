-- Local: Type simultaneous reads against the old environment and install the result once.
module

public import Rust.Proofs.Compatibility.References.Schedule

@[expose] public section
namespace Rust.References
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.Borrow.Places Rust.Borrow.Flow Rust.Transfers Rust.Proofs
open Rust.Storage (written)

variable {D : Declarations} {F : Frame D} {f : Language.Function}
  {src : Source} {starts next : Locations} {l : Locals} {i j : Local}
  {base : Local → Pointer} {cap : Local → Bool} {s stop : Point}
  {ins : List Borrow.Flow.Input} {links req} {raw : List Action}
  {cs ops} {result : Concrete} {vs : List Value} {v : Value} {rule : ResultRule}

private theorem before_write {u : Use} {tail : List Use}
    (mem : (i,u) ∈ ins.map Borrow.Flow.Input.event)
    : afterInitialization (onLocal i (ins.map Borrow.Flow.Input.event) ++ tail)
      = none := by
  induction ins with
  | nil => contradiction
  | cons a ins ih =>
      by_cases owner : a.slot.1 = i
      · cases mode : a.move
        <;> cases path : a.slot.2
        <;> simp [onLocal,Borrow.Flow.Input.event,owner,mode,path,readMode,
              afterInitialization]
      have later := (List.mem_cons.mp mem).resolve_left (fun h => owner (congrArg Prod.fst h).symm)
      simpa [onLocal,Borrow.Flow.Input.event,owner] using ih later

private theorem written_route
    : written (s.after [.route ⟨ins,(j,[]),links,req,[],[],none⟩])
      = set (written s) j := by
  funext i
  have reads (st : Option Rust.Borrow.Places.State)
      : ((onLocal i (ins.map Borrow.Flow.Input.event)).foldl afterUse st).isSome
        = st.isSome := by
    induction ins generalizing st with
    | nil => rfl
    | cons a ins ih =>
        by_cases owner : a.slot.1 = i
        · simp only [List.map_cons,onLocal,List.filter_cons,Borrow.Flow.Input.event,
            owner,beq_self_eq_true,↓reduceIte,List.map_cons,List.foldl_cons]
          refine (ih _).trans ?_
          cases st <;> cases mode : a.move <;> cases path : a.slot.2 <;> rfl
        simpa [onLocal,Borrow.Flow.Input.event,owner] using ih st
  simp only [written,Point.after,uses,List.flatMap_cons,Step.events,Route.events,
    List.flatMap_nil,List.append_nil,onLocal,List.filter_append,List.map_append,
    List.foldl_append]
  by_cases dest : j = i
  · subst i
    simp [Transfers.set]
    cases List.foldl _ _ _ <;> rfl
  simpa [written,Transfers.set,dest,Ne.symm dest,onLocal] using reads (s.locals i)

private theorem Arguments.from_ready {events : List Rust.Borrow.Places.Event}
    (args : Arguments F f cs ops events)
    (init : ∀ i u, (i,u) ∈ events → i < (local_types f).length → written s i = true)
    (ready : Transfers.Ready F (written s) l)
    : ∃ vs,
        Language.traverse (Denotation.read (context_for F) l) ops = some vs
        ∧ ArgumentTypes D cs vs := by
  induction args with
  | nil => exact ⟨[],rfl,.nil⟩
  | @cons c op es cs ops rest arg _ ih =>
      obtain ⟨vs,read,hvs⟩ := ih (fun i u h => init i u (List.mem_append_right _ h))
      have one : ∃ w, Denotation.read (context_for F) l op = some w ∧ HasType D c w := by
        cases arg with
        | constant value typed => exact ⟨_,value,typed⟩
        | register bound ty => exact ready _ _ ty (init _ _ (.head _) bound)
      obtain ⟨v,get,hv⟩ := one
      exact ⟨v :: vs,by simp [Language.traverse,Language.bind,read,get],.cons hv hvs⟩

private theorem Arguments.atRoute {r : Route}
    (args : Arguments F f cs ops (r.inputs.map Borrow.Flow.Input.event))
    (checked
      : ∀ i,
          i < (local_types f).length
          → CheckAt (src.permissions i) (s.locals i) (uses [.route r] i))
    (ready : Transfers.Ready F (written s) l)
    : ∃ vs,
        Language.traverse (Denotation.read (context_for F) l) ops = some vs
        ∧ ArgumentTypes D cs vs := by
  apply args.from_ready _ ready
  intro i u mem bound
  have ok := checked i bound
  unfold written
  cases h : s.locals i with
  | some => rfl
  | none =>
      rw [h] at ok
      simp only [uses,List.flatMap_cons,Step.events,Route.events,List.flatMap_nil,
        List.append_nil,onLocal,List.filter_append,List.map_append,CheckAt,AcceptsFrom,
        fromEntry,Bool.false_eq_true,↓reduceIte] at ok
      erw [before_write (tail := _) mem] at ok
      contradiction

private theorem read_index {n : Nat} {ops : List Operand}
    (read : Language.traverse (Denotation.read (context_for F) l) ops = some vs)
    (op : ops[n]? = some (.copy i)) (slot : vs[n]? = some v)
    : l i = some v := by
  induction ops generalizing n vs with
  | nil => simp at op
  | cons a ops ih =>
      cases h : Denotation.read (context_for F) l a <;>
        cases t : Language.traverse (Denotation.read (context_for F) l) ops <;>
        simp [Language.traverse,Language.bind,h,t] at read
      subst vs
      cases n with
      | zero =>
          simp at op slot
          subst_vars
          exact h
      | succ n => exact ih t op slot

private theorem Binding.install {env : Borrow.Flow.Environment}
    (binds : Binding src starts j ops links rule next)
    (views : Views src env cap base starts l)
    (read : Language.traverse (Denotation.read (context_for F) l) ops = some vs)
    (alias : rule.Holds D result vs v)
    : Views src (writeThrough env ⟨ins,(j,[]),links,req,[],[],none⟩) cap base next
        (Denotation.update l j v) := by
  constructor
  intro r o m origin valid ty
  by_cases same : r = j
  · subst r
    cases binds with
    | value plain => simp [plain] at ty
    | @alias n i t op input dest =>
        cases Option.some.inj (dest.symm.trans ty)
        have old : env.origins i = some o := by
          simpa [Environment.origins,writeThrough,installedFrom,guard,failure,view,
            Borrow.Flow.route]
            using origin
        have eq := read_index read op alias
        simpa [Denotation.update,eqb,focus,eq] using views.live i o _ old valid input
    | @project n i a b off op input dest weaken =>
        cases Option.some.inj (dest.symm.trans ty)
        have old : env.origins i = some o := by
          simpa [Environment.origins,writeThrough,installedFrom,guard,failure,view,
            Borrow.Flow.route]
            using origin
        obtain ⟨p,arg,rfl⟩ := alias
        have eq := read_index read op arg
        obtain ⟨h,owned⟩ := views.live i o _ old valid input
        cases Value.ptr.inj (Option.some.inj (eq.symm.trans h))
        simp [Denotation.update,eqb,focus,offset_by,Nat.add_assoc]
        exact owned ∘ weaken
  have old : env.origins r = some o := by
    cases binds
    <;> simp [Environment.origins,writeThrough,installedFrom,guard,failure,view,Borrow.Flow.route,Under,Ne.symm same]
          at origin
    all_goals exact origin.2
  cases binds <;>
    simpa [Denotation.update,eqb,focus,same] using views.live r o m old valid ty

theorem Pending.route
    (pending
      : Pending F src f cap base stop starts l
          (.inr ⟨ins,(j,[]),links,req,[],[],none⟩ :: raw))
    (inputs : Arguments F f cs ops (ins.map Borrow.Flow.Input.event))
    (dest : local_type F j = some result)
    (binds : Binding src starts j ops links rule next)
    : ∃ vs,
        Language.traverse (Denotation.read (context_for F) l) ops = some vs
        ∧ ArgumentTypes D cs vs
        ∧ ∀ w,
            HasType D result w
            → rule.Holds D result vs w
            → Pending F src f cap base stop next (Denotation.update l j w) raw := by
  obtain ⟨s,e,xs,visible,eq,valid,views,ready,more⟩ := pending.pop
  cases e <;> first | contradiction | simp [visibleActions,Step.source,Step.events] at eq
  obtain ⟨rfl,rfl⟩ := eq
  have checked := ((valid_append _ _ _ [_] xs).mp valid).1.2
  obtain ⟨vs,read,typed⟩ := inputs.atRoute (s := s) checked ready
  refine ⟨vs,read,typed,?_⟩
  intro w hw rule
  apply more (binds.install views read rule)
  rw [written_route]
  exact write_ready dest hw ready

theorem Pending.routeReads {r : Route}
    (pending : Pending F src f cap base stop starts l (.inr r :: raw))
    (inputs : Arguments F f cs ops (r.inputs.map Borrow.Flow.Input.event))
    : ∃ vs,
        Language.traverse (Denotation.read (context_for F) l) ops = some vs
        ∧ ArgumentTypes D cs vs := by
  obtain ⟨s,e,xs,visible,eq,valid,_,ready,_⟩ := pending.pop
  cases e <;> first | contradiction | simp [visibleActions,Step.source,Step.events] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact inputs.atRoute (s := s) ((valid_append _ _ _ [_] xs).mp valid).1.2 ready

end Rust.References
