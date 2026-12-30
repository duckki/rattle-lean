-- Local: Rust reference liveness forbids an intervening owner write.
module

public import Rust.Proofs.BorrowSafety.Origins
public import Rust.Proofs.BorrowSafety.Routes

@[expose] public section
namespace Rust.Borrow.Flow
open Places
open Rattle.Language (Function Local)
open Rattle.Typing (Key Side)

variable {src : Source} {f : Function} {env : Environment} {xs : List Step}
  {i j : Local} {k : Key} {p q : Path} {tail : List Event}

private def Unprojected (env : Environment) :=
  ∀ a, env.active a.key = some ⟨a,false⟩ → env.recent.any (narrowerThan a) ≠ true

private theorem Unprojected.empty (idle : ∀ k, env.active k = none) : Unprojected env := by
  intro a hit
  rw [idle] at hit
  contradiction

private theorem unprojected_issue (e : Environment) (b : Loan) :
    Unprojected (issue e b false) := by
  intro a active
  by_cases key : a.key = b.key
  · simp only [issue,key,ite_true,Option.some.injEq,Active.mk.injEq] at active
    have same : b = a := active.1
    subst b
    cases m : a.mutable <;> simp [issue,m,narrowerThan]
  · cases m : b.mutable <;> simp [issue,m,narrowerThan,Ne.symm key]

private theorem loan_or_finish (m : Bool) (ok : Follows src f env xs)
    (clean : Unprojected env)
    (pending : ∀ key a, env.active key ≠ some ⟨a,true⟩)
    (shared : m = false → src.reference j = some false)
    (eq
      : xs.flatMap Step.source
        = (i,⟨p,if m then .lend k else .share k⟩) :: (j,⟨[],.write⟩) :: tail)
    : (∃ rest, xs = .borrow ⟨i,j,k,p,m⟩ :: rest ∧ rest.flatMap Step.source = tail)
      ∨ ∃ owner key rest, xs = .finish owner key :: rest := by
  cases xs with
  | nil => contradiction
  | cons e xs =>
      have h := ok.valid
      cases e with
      | finish _ _ => exact .inr ⟨_,_,_,rfl⟩
      | activate => exact False.elim (pending _ _ h.1)
      | retain a => exact False.elim (clean a h.1 h.2.2)
      | read _ _ b =>
          cases m <;> cases b <;> simp [Step.source,Step.events,readMode] at eq
      | borrowParts a _ _ | borrowField a _ _ =>
          cases m <;> cases b : a.mutable <;> simp [Step.source,Step.events,Loan.issue,b] at eq
      | borrow a =>
          obtain ⟨owner,child,key,path,b⟩ := a
          cases m <;> cases b <;> simp [Step.source,Step.events,Loan.issue,Loan.bindChild] at eq
          all_goals
            obtain ⟨⟨rfl,rfl,rfl⟩,rfl,rest⟩ := eq
            exact .inl ⟨xs,rfl,rest⟩
      | reserve a =>
          have typed := h.2.2.2.1
          rw [h.1] at typed
          cases m <;> simp [Step.source,Step.events,Loan.bindChild] at eq
          rw [eq.2.1,shared rfl] at typed
          contradiction
      | route r =>
          cases t : r.inputs with
          | nil =>
              cases m <;> simp [Step.source,Step.events,Route.events,t,Route.writes_of_inputs_nil t] at eq
          | cons op _ =>
              cases m <;> cases g : op.move <;>
                simp [Step.source,Step.events,Route.events,t,Input.event,readMode,g] at eq
      | _ => cases m <;> simp [Step.source,Step.events] at eq

private theorem starts_loan (m : Bool) (ok : Follows src f env xs)
    (shared : m = false → src.reference j = some false)
    (eq
      : xs.flatMap Step.source
        = (i,⟨p,if m then .lend k else .share k⟩) :: (j,⟨[],.write⟩) :: tail)
    (empty : ∀ key, env.active key = none := by intro; rfl)
    : ∃ rest, xs = .borrow ⟨i,j,k,p,m⟩ :: rest ∧ rest.flatMap Step.source = tail := by
  rcases loan_or_finish m ok (.empty empty) (by simp [empty]) shared eq with found | ⟨_,key,_,rfl⟩
  · exact found
  · obtain ⟨_,_,bad,_⟩ := ok.valid
    rw [empty] at bad
    contradiction

/-- A leading exclusive borrow with no active loans must be legal in
    the environment before its two source events. -/
theorem leading_exclusive (ok : Follows src f env xs)
    (raw : xs.flatMap Step.source = (i,⟨p,.lend k⟩) :: (j,⟨[],.write⟩) :: tail)
    (empty : ∀ key, env.active key = none)
    : CanIssue src env ⟨i,j,k,p,true⟩ := by
  obtain ⟨_,rfl,_⟩ := starts_loan true ok (by simp) raw empty
  exact ok.valid

/-- A leading exclusive borrow must meet its lifetime at issue.
    No placement of loan ends can change the initial origins. -/
theorem first_loan (ok : Rust.BorrowSafe src f) {next}
    (raw : src.accesses f 0 = some ((i,⟨p,.lend k⟩) :: (j,⟨[],.write⟩) :: tail,next))
    : CanIssue src (initial src f) ⟨i,j,k,p,true⟩ := by
  obtain ⟨_,⟨⟨_,start,rows⟩,flow⟩,_⟩ := ok
  obtain ⟨xs,edges,found,source,_⟩ := rows 0 start
  have eq := (Prod.mk.inj (Option.some.inj (source.symm.trans raw))).1
  have follows := flow _ (.stop found (List.prefix_refl _))
  exact leading_exclusive follows eq (fun _ => rfl)

/-- Two consecutive exclusive borrows through a fresh temporary
    require the second lifetime with the first loan still active. -/
theorem first_reborrow (ok : Rust.BorrowSafe src f) {next child key}
    (raw
      : src.accesses f 0
        = some
            (
              (i,⟨p,.lend k⟩)
              :: (j,⟨[],.write⟩)
              :: (j,⟨.behind :: q,.lend key⟩)
              :: (child,⟨[],.write⟩)
              :: tail,
              next
            ))
    : CanIssue src (issue (initial src f) ⟨i,j,k,p,true⟩ false)
        ⟨j,child,key,.behind :: q,true⟩ := by
  obtain ⟨_,⟨⟨_,start,rows⟩,flow⟩,_⟩ := ok
  obtain ⟨xs,_,found,source,_⟩ := rows 0 start
  have eq := (Prod.mk.inj (Option.some.inj (source.symm.trans raw))).1
  have follows := flow _ (.stop found (List.prefix_refl _))
  obtain ⟨rest,rfl,inside⟩ := starts_loan true follows (by simp) eq
  let a : Loan := ⟨i,j,k,p,true⟩
  let e := issue (initial src f) a false
  have more : Follows src f e rest := follows.2
  have pending : ∀ n v, e.active n ≠ some ⟨v,true⟩ := by
    intro n v
    by_cases same : n = k <;> simp [e,issue,a,same,initial,initialAt]
  rcases loan_or_finish true more (unprojected_issue _ _) pending (by simp) inside with ⟨_,rfl,_⟩ | ⟨_,n,_,rfl⟩
  · exact more.valid
  obtain ⟨_,_,active,_⟩ := more.valid
  have same : n = k := by
    by_cases diff : n = k
    · exact diff
    simp [e,issue,a,diff,initial,initialAt] at active
  subst n
  have none : ∀ n, (expire e k).active n = none := by
    intro n
    by_cases same : n = k <;> simp [expire,e,issue,a,same,initial,initialAt]
  obtain ⟨_,rfl,_⟩ := starts_loan true more.2 (by simp) inside none
  exact False.elim
    (expiry src e j k (originOf (initial src f) a)
      (by simp [e,Environment.origins,issue,a]) (.head _) true more.2.valid.2.2.2.1.1)

-- A nullary constructor (e.g. None) is also a write. With no
-- operands or active loans it cannot supply a reference to a
-- different local. A live borrower could update its parent.
private theorem starts_write (ok : Follows src f env xs) (clean : Unprojected env)
    (eq : xs.flatMap Step.source = (i,⟨p,.write⟩) :: tail)
    : (∃ e rest,
        xs = e :: rest
        ∧ rest.flatMap Step.source = tail
        ∧ e.events = [(i,⟨p,.write⟩)]
        ∧ (update env e).active = env.active
        ∧ ∀ j, i ≠ j → (∀ k, env.active k = none) → (update env e).origins j = env.origins j)
      ∨ ∃ owner key rest, xs = .finish owner key :: rest := by
  cases xs with
  | nil => contradiction
  | cons e xs =>
      cases e with
      | finish => exact .inr ⟨_,_,_,rfl⟩
      | retain a => exact False.elim (clean a ok.valid.1 ok.valid.2.2)
      | write =>
          simp [Step.source,Step.events] at eq
          obtain ⟨⟨rfl,rfl⟩,rest⟩ := eq
          refine .inl ⟨_,xs,rfl,rest,rfl,rfl,?_⟩
          intro j diff _
          simp [update,Environment.origins,renew,beq_iff_eq,Ne.symm diff]
      | read _ _ m =>
          cases m <;> simp [Step.source,Step.events,readMode] at eq
      | borrow a | borrowParts a _ _ | borrowField a _ _ | activate a =>
          cases b : a.mutable <;> simp [Step.source,Step.events,Loan.issue,b] at eq
      | route r =>
          cases t : r.inputs with
          | nil =>
              have writes := Route.writes_of_inputs_nil t
              simp [Step.source,Step.events,Route.events,t,writes] at eq
              obtain ⟨⟨rfl,rfl⟩,rest⟩ := eq
              have empty : r.links = [] := by
                cases g : r.links with
                | nil => rfl
                | cons pair _ =>
                    obtain ⟨a,mem,_⟩ := (ok.valid.2.2.2.2.1 pair.1 pair.2 (by rw [g]; exact .head _)).1
                    simp [t] at mem
              refine .inl
                ⟨_,xs,rfl,rest,by simp [Step.events,Route.events,t,writes],
                  by simp [update,writeThrough,transferActive,t],?_⟩
              intro j diff idle
              have retired : owners env r.dest.1 = [] := by
                simp [owners,idle]
              simp [update,Environment.origins,writeThrough,changedOwner.inactive idle,replacedKeys.inactive idle,installedFrom,guard,failure,
                view,route,retiredBy,empty,t,Under,diff,writes,retired]
          | cons op _ =>
              cases g : op.move <;>
                simp [Step.source,Step.events,Route.events,t,Input.event,readMode,g] at eq
      | _ => simp [Step.source,Step.events] at eq

private theorem deref (h : Reachable src env j (.behind :: q) false)
    : Via src env j false :=
  h.2.1

private theorem starts_read (empty : ∀ key, env.active key = none)
    (ok : Follows src f env xs)
    (eq : xs.flatMap Step.source = (j,⟨.behind :: q,.copy⟩) :: tail)
    : Via src env j false := by
  cases xs with
  | nil => contradiction
  | cons e xs =>
      have h := ok.valid
      cases e with
      | retain a => exact False.elim (Unprojected.empty empty a h.1 h.2.2)
      | finish =>
          obtain ⟨_,_,bad,_⟩ := h
          rw [empty] at bad
          contradiction
      | read _ _ m =>
          cases m <;> simp [Step.source,Step.events,readMode] at eq
          obtain ⟨⟨rfl,rfl⟩,_⟩ := eq
          simp only [AllowedAt] at h
          have h := h.operand
          unfold OperandOk at h
          split at h
          · exact h.1.1
          · exact deref h
      | route r =>
          obtain ⟨first,rest,t⟩ := List.exists_cons_of_ne_nil (show r.inputs ≠ [] from by
            intro t; simp [Step.source,Step.events,Route.events,t,Route.writes_of_inputs_nil t] at eq)
          have ok := (h.1 first (by rw [t]; exact .head _)).operand
          simp only [Step.source,Step.events,Route.events,t,List.flatMap_cons,
            List.map_cons,List.cons_append,List.cons.injEq,Input.event,Prod.mk.injEq,
            Use.mk.injEq] at eq
          unfold OperandOk at ok
          rw [eq.1.1,eq.1.2.1] at ok
          split at ok
          · exact ok.1.1
          · exact deref ok
      | borrow a | borrowParts a _ _ | borrowField a _ _ | activate a =>
          cases b : a.mutable <;> simp [Step.source,Step.events,Loan.issue,b] at eq
      | _ => simp [Step.source,Step.events] at eq

/-- Entry references and address contracts never grant the independent
    protection of a program or thread constant. -/
theorem initial_loan_key (s : Source) (f : Function) (a : Loan) :
    a.key ∈ (originOf (initial s f) a).keys := by
  by_cases direct : a.path = [.behind]
  · let slot := (a.owner,([] : Path))
    have atSlot : parents (initial s f) a.owner [] a.path =
        ((initial s f).lookup slot).toList := by
      simp only [direct,parents,dereferences,slot]
      cases h : (initial s f).lookup (a.owner,[]) <;> simp [List.filterMap,h]
    simp only [originOf,atSlot,loanKeys]
    by_cases inArgs : slot.1 < f.parameters.length <;>
      cases hs : s.kind slot <;> cases hb : s.addressOrigin f.parameters.length slot with
      | none => simp [initial,initialAt,inArgs,hs,hb]
      | some bound =>
        cases bound <;> simp [initial,initialAt,inArgs,hs,hb,Source.bindingRoot] <;>
          split <;> simp
  · simp [originOf,loanKeys,direct]

/-- A shared reborrow is still needed at the read. No placement of ends
    can authorize a write to that same owner place in between. -/
theorem write_before_read
    : ∀ (src : Source) (f : Function) owner child k path tail rest next,
        owner < f.parameters.length
        → src.reference child = some false
        → src.accesses f 0
          = some
              (
                [
                  (owner,⟨path,.share k⟩),(child,⟨[],.write⟩),
                  (owner,⟨path,.write⟩),(child,⟨.behind :: tail,.copy⟩)
                ]
                ++ rest,
                next
              )
        → ¬ Rust.BorrowSafe src f := by
  rintro src f owner child k path q tail next param shared raw ⟨g,⟨⟨_,start,rows⟩,flow⟩,access⟩
  obtain ⟨xs,edges,found,source,_,bounds,_⟩ := rows 0 start
  rw [raw] at source
  obtain ⟨eq,_⟩ := Prod.mk.inj (Option.some.inj source)
  have full := PrefixOf.stop found (List.prefix_refl _)
  obtain ⟨rest,rfl,inside⟩ := starts_loan false (flow _ full) (fun _ => shared) eq.symm
  let a : Loan := ⟨owner,child,k,path,false⟩
  obtain ⟨issueOk,follows⟩ := flow _ full
  have diff : owner ≠ child := (jointStep_iff.mp issueOk).1.2.1
  rcases starts_write follows (unprojected_issue _ _) inside with ⟨e,rest,rfl,_,events,_⟩ | ⟨i,key,rest,rfl⟩
  · have take := access [.borrow a,e] (.stop found ⟨rest,rfl⟩)
      owner (bounds _ _ (.head _))
    have ownerUses : uses [.borrow a,e] owner =
        [⟨path,.share k⟩,⟨path,.write⟩] := by
      simp only [uses,List.flatMap_cons,events]
      simp [Step.events,a,Loan.issue,Loan.bindChild,onLocal,Ne.symm diff]
    rw [ownerUses,decide_eq_true param] at take
    have free := (take.2.2.2.1.2 [] (by simp)).2
    simp [advance,available] at free
  · obtain ⟨loan,reserved,active,_⟩ := follows.valid
    have ok := follows.2
    by_cases keyEq : key = k
    case neg =>
      simp [update,issue,keyEq,initial,initialAt] at active
    subst key
    change rest.flatMap Step.source = _ at inside
    have none : ∀ key, (expire (issue (initial src f) a false) k).active key = Option.none := by
      intro key
      by_cases same : key = k <;> simp [expire,issue,a,initial,initialAt,same]
    rcases starts_write ok (.empty none) inside with ⟨e,rest,rfl,reads,_,active,same⟩ | ⟨_,_,rest,rfl⟩
    · change (update (expire (issue (initial src f) a false) k) e).active = (expire (issue (initial src f) a false) k).active at active
      have via := starts_read (env := update (expire (issue (initial src f) a false) k) e)
        (by rw [active]; exact none) ok.2 reads
      have before : Via src (expire (issue (initial src f) a false) k) child false := by
        obtain ⟨o,b,get,ready,kind,mutable⟩ := via
        refine ⟨o,b,(same child diff none).symm.trans get,?_,kind,mutable⟩
        exact ⟨ready.1,fun n h => by rw [← active]; exact ready.2 n h⟩
      apply expiry src (issue (initial src f) a false) child k
        (originOf (initial src f) a) (by simp [issue,Environment.origins,a]) _ false before
      exact initial_loan_key src f a
    · obtain ⟨_,_,bad,_⟩ := ok.valid
      simp [update,expire,issue,initial,initialAt] at bad
      exact bad.1 bad.2.1

-- A transfer at position four cannot supply any of the first four
-- events. Before projection the only invisible step is a loan end.
private theorem before_call {suffix : List Step} {r : Route} {more}
    (ok : Follows src f env xs) (clean : Unprojected env)
    (plan : routing (xs ++ suffix) 2 = (4,r) :: more)
    (eq : xs.flatMap Step.source = (i,⟨p,.copy⟩) :: tail)
    : (∃ rest, xs = .read i p false :: rest ∧ rest.flatMap Step.source = tail)
      ∨ ∃ owner key rest, xs = .finish owner key :: rest := by
  cases xs with
  | nil => contradiction
  | cons e xs =>
      cases e with
      | finish => exact .inr ⟨_,_,_,rfl⟩
      | read _ _ m =>
          cases m <;> simp [Step.source,Step.events,readMode] at eq
          obtain ⟨⟨rfl,rfl⟩,rest⟩ := eq
          exact .inl ⟨_,rfl,rest⟩
      | retain a => exact False.elim (clean a ok.valid.1 ok.valid.2.2)
      | route => simp [routing] at plan
      | borrow a | borrowParts a _ _ | borrowField a _ _ | activate a =>
          cases b : a.mutable <;> simp [Step.source,Step.events,Loan.issue,b] at eq
      | _ => simp [Step.source,Step.events] at eq

private theorem no_steps (none : ∀ key, env.active key = Option.none)
    (ok : Follows src f env xs) (eq : xs.flatMap Step.source = [])
    : xs = [] := by
  cases xs with
  | nil => rfl
  | cons e xs =>
      cases e with
      | retain a => exact False.elim (Unprojected.empty none a ok.valid.1 ok.valid.2.2)
      | finish =>
          obtain ⟨_,_,bad,_⟩ := ok.valid
          rw [none] at bad
          contradiction
      | route r =>
          exact (r.events_ne_nil (List.append_eq_nil_iff.mp eq).1).elim
      | _ => simp [Step.source,Step.events] at eq

-- An inserted loan end can invalidate an origin but cannot turn a
-- reference into a local into an external reference.
private theorem local_origin {s : Slot}
    (empty : xs.flatMap Step.source = [])
    (localRef : ∃ o, env.lookup s = some o ∧ o.root = none)
    : ∃ o, (xs.foldl update env).lookup s = some o ∧ o.root = none := by
  induction xs generalizing env with
  | nil => exact localRef
  | cons e xs ih =>
      cases e with
      | retain a => exact ih (env := update env (.retain a)) empty localRef
      | finish i k =>
          apply ih empty
          obtain ⟨o,found,root⟩ := localRef
          simp only [update,expire,found,Option.map_some,Option.some.injEq]
          split <;> exact ⟨_,rfl,root⟩
      | route r =>
          exact (r.events_ne_nil (List.append_eq_nil_iff.mp empty).1).elim
      | _ => simp [Step.source,Step.events] at empty

/-- An entry block cannot take a shared reference to its own local
    and immediately pass it as a tail argument. The result need not
    contain any references. -/
theorem local_tail
    : ∀ (src : Source) f owner child key rest next r routes,
        src.reference child = some false
        → src.accesses f 0
          = some ((owner,⟨[],.share key⟩) :: (child,⟨[],.write⟩) :: rest,next)
        → src.routes 0 = some routes
        → (2,r) ∈ routes
        → ((child,[]),Requirement.outsideFrame) ∈ r.requires
        → ¬ Rust.BorrowSafe src f := by
  intro src f owner child key rest next r routes shared row plan hit bound safe
  obtain ⟨xs,_,past,get,history,flow,call⟩ :=
    reachable_route src f safe 0 [] .entry routes plan 2 r hit
  cases Option.some.inj (get.symm.trans row)
  obtain ⟨tail,rfl,empty⟩ := starts_loan (i := owner) (j := child) (p := []) (k := key)
    (tail := []) false flow (fun _ => shared) history
  let a : Loan := ⟨owner,child,key,[],false⟩
  have born : ∃ o, (issue (initial src f) a false).lookup (child,[]) = some o ∧ o.root = none :=
    ⟨originOf (initial src f) a,by simp [issue,a],rfl⟩
  obtain ⟨o,found,root⟩ := local_origin empty born
  rcases (call.2.2.2.2.2.2 _ _ bound).2 with ⟨_,absent⟩ | ⟨v,w,look,_,outside⟩
  · cases absent.symm.trans found
  · cases Option.some.inj (look.symm.trans found)
    cases outside.symm.trans root

/-- An immediate mutable loan prevents reading the same place to
    compute a second argument. Ending it before the read invalidates
    the first argument of the subsequent transfer. -/
theorem read_during_exclusive
    : ∀ (src : Source) (f : Function) owner child k path tmp rest next r more,
        owner < f.parameters.length
        → tmp ≠ child
        → src.accesses f 0
          = some
              (
                [
                  (owner,⟨path,.lend k⟩),(child,⟨[],.write⟩),
                  (owner,⟨path,.copy⟩),(tmp,⟨[],.write⟩)
                ]
                ++ rest,
                next
              )
        → src.routes 0 = some ((4,r) :: more)
        → ⟨(child,[]),true⟩ ∈ r.inputs
        → ¬ Rust.BorrowSafe src f := by
  rintro src f owner child k path tmp rest next r more param diff raw plan moved
    ⟨g,⟨⟨_,start,rows⟩,flow⟩,access⟩
  obtain ⟨xs,edges,found,source,_,bounds,_,routes,_⟩ := rows 0 start
  have schedule := Option.some.inj (routes.symm.trans plan)
  obtain ⟨pre,post,rfl,count⟩ := routed (n := 4) (r := r) (by rw [schedule]; exact .head _)
    (xs := xs) (offset := 0)
  have eq := (Prod.mk.inj (Option.some.inj (source.symm.trans raw))).1
  rw [List.flatMap_append] at eq
  have four : (pre.flatMap Step.source).length = 4 := by omega
  have first := congrArg (List.take 4) eq
  rw [List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)] at first
  have full := PrefixOf.stop found (List.prefix_refl _)
  have follows := flow _ full
  rw [follows_append] at follows
  let a : Loan := ⟨owner,child,k,path,true⟩
  obtain ⟨pre,rfl,inside⟩ := starts_loan true follows.1 (by simp)
    (tail := [(owner,⟨path,.copy⟩),(tmp,⟨[],.write⟩)]) first
  have distinct : owner ≠ child := follows.1.valid.2.1
  change routing (pre ++ Step.route r :: post) 2 = _ at schedule
  rcases before_call follows.1.2 (unprojected_issue _ _) schedule inside with ⟨xs,rfl,_⟩ | ⟨i,key,xs,rfl⟩
  · have take := access [.borrow a,.read owner path false]
      (.stop found ⟨xs ++ Step.route r :: post,rfl⟩) owner (bounds _ _ (.head _))
    have ownerUses
        : uses [.borrow a,.read owner path false] owner
          = [⟨path,.lend k⟩,⟨path,.copy⟩] := by
      simp [uses,Step.events,a,Loan.issue,Loan.bindChild,onLocal,Ne.symm distinct,
        readMode]
    rw [ownerUses,decide_eq_true param] at take
    have bad := (take.2.2.2.1.2 []).2
    simp [advance] at bad
  · obtain ⟨loan,reserved,active,_⟩ := follows.1.2.valid
    have ok := follows.1.2.2
    by_cases keyEq : key = k
    case neg => simp [update,issue,keyEq,initial,initialAt] at active
    subst key
    let expired := expire (issue (initial src f) a false) k
    have none : ∀ key, expired.active key = Option.none := by
      intro key
      by_cases same : key = k <;> simp [expired,expire,issue,a,initial,initialAt,same]
    change routing (xs ++ Step.route r :: post) 2 = _ at schedule
    change xs.flatMap Step.source = _ at inside
    rcases before_call ok (.empty none) schedule inside with ⟨xs,rfl,write⟩ | ⟨_,key,xs,rfl⟩
    case inr =>
      obtain ⟨_,_,bad,_⟩ := ok.valid
      cases (none key).symm.trans bad
    rcases starts_write ok.2 (.empty none) write with ⟨e,xs,rfl,empty,_,active,same⟩ | ⟨_,key,xs,rfl⟩
    case inr =>
      obtain ⟨_,_,bad,_⟩ := ok.2.valid
      cases (none key).symm.trans bad
    obtain rfl := no_steps (fun key => by rw [active]; exact none key) ok.2.2 empty
    have call : CanRoute src (update expired e) r := follows.2.valid
    have arg := (call.1 _ moved).operand
    have mutableChild : src.reference child = some true := follows.1.valid.2.2.1
    have contains : src.contains child [] = true := by simp [Source.contains,mutableChild]
    simp only [OperandOk,contains,ite_true] at arg
    have present := (arg.2 ((child,[]),true) (by
      cases r.unread <;> simp [Source.observed,Source.components,mutableChild,Under])).1
    split at present
    · simp [Source.conditional] at present
    obtain ⟨o,b,get,ready,kind,mutable⟩ := present
    change (update expired e).active = expired.active at active
    have before : Via src expired child false := by
      refine ⟨o,b,(same child diff none).symm.trans get,?_,kind,mutable⟩
      exact ⟨ready.1,fun n h => by rw [← active]; exact ready.2 n h⟩
    apply expiry src (issue (initial src f) a false) child k
      (originOf (initial src f) a) (by simp [issue,Environment.origins,a]) _ false before
    exact .head _

end Rust.Borrow.Flow
