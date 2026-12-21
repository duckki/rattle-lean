-- Local: Rust reference liveness forbids an intervening owner write.
module

public import Rust.Proofs.Function

@[expose] public section
namespace Rust.Borrow.Flow
open Places Rust.Correctness
open Rattle.Language (Function Local)
open Rattle.Typing (Key Side)

variable {src : Source} {f : Function} {env : Environment} {xs : List Step}
  {i j : Local} {k : Key} {p q : Path} {tail : List Event}

private theorem starts_loan (m : Bool) (ok : Follows src f (initial src f) xs)
    (shared : m = false → src.reference j = some false)
    (eq
      : xs.flatMap Step.source
        = (i,⟨p,if m then .lend k else .share k⟩) :: (j,⟨[],.write⟩) :: tail)
    : ∃ rest, xs = .borrow ⟨i,j,k,p,m⟩ :: rest ∧ rest.flatMap Step.source = tail := by
  cases xs with
  | nil => contradiction
  | cons e xs =>
      obtain ⟨h,_⟩ := ok
      cases e with
      | finish _ _ => obtain ⟨_,_,bad,_⟩ := h; contradiction
      | activate => have bad := h.1; contradiction
      | read _ _ b =>
          cases m <;> cases b <;> simp [Step.source,Step.events,readMode] at eq
      | borrowField a _ _ =>
          cases m <;> cases b : a.mutable <;> simp [Step.source,Step.events,Loan.issue,b] at eq
      | borrow a =>
          obtain ⟨owner,child,key,path,b⟩ := a
          cases m <;> cases b <;> simp [Step.source,Step.events,Loan.issue,Loan.bindChild] at eq
          all_goals
            obtain ⟨⟨rfl,rfl,rfl⟩,rfl,rest⟩ := eq
            exact ⟨xs,rfl,rest⟩
      | reserve a =>
          have typed := h.2.2.2.1
          rw [h.1] at typed
          cases m <;> simp [Step.source,Step.events,Loan.bindChild] at eq
          rw [eq.2.1,shared rfl] at typed
          contradiction
      | route r =>
          cases t : r.inputs with
          | nil => cases m <;> simp [Step.source,Step.events,Route.events,t] at eq
          | cons op _ =>
              cases m <;> cases g : op.move <;>
                simp [Step.source,Step.events,Route.events,t,Input.event,readMode,g] at eq
      | _ => cases m <;> simp [Step.source,Step.events] at eq

-- A nullary constructor (e.g. None) is also a write. With no
-- operands it cannot supply a reference to a different local.
private theorem starts_write (ok : Follows src f env xs)
    (eq : xs.flatMap Step.source = (i,⟨p,.write⟩) :: tail)
    : (∃ e rest,
        xs = e :: rest
        ∧ rest.flatMap Step.source = tail
        ∧ e.events = [(i,⟨p,.write⟩)]
        ∧ (update env e).active = env.active
        ∧ ∀ j, i ≠ j → (update env e).origins j = env.origins j)
      ∨ ∃ owner key rest, xs = .finish owner key :: rest := by
  cases xs with
  | nil => contradiction
  | cons e xs =>
      cases e with
      | finish => exact .inr ⟨_,_,_,rfl⟩
      | write =>
          simp [Step.source,Step.events] at eq
          obtain ⟨⟨rfl,rfl⟩,rest⟩ := eq
          exact .inl ⟨_,xs,rfl,rest,rfl,rfl,fun _ _ => rfl⟩
      | read _ _ m =>
          cases m <;> simp [Step.source,Step.events,readMode] at eq
      | borrow a | borrowField a _ _ | activate a =>
          cases b : a.mutable <;> simp [Step.source,Step.events,Loan.issue,b] at eq
      | route r =>
          cases t : r.inputs with
          | nil =>
              simp [Step.source,Step.events,Route.events,t] at eq
              obtain ⟨⟨rfl,rfl⟩,rest⟩ := eq
              have empty : r.links = [] := by
                cases g : r.links with
                | nil => rfl
                | cons pair _ =>
                    obtain ⟨a,mem,_⟩ := (ok.1.2.2.2.2.1 pair.1 pair.2 (by rw [g]; exact .head _)).1
                    simp [t] at mem
              refine .inl ⟨_,xs,rfl,rest,by simp [Step.events,Route.events,t],rfl,?_⟩
              intro j diff
              simp [update,Environment.origins,writeThrough,view,route,empty,t,under,diff]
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
      obtain ⟨h,_⟩ := ok
      cases e with
      | finish =>
          obtain ⟨_,_,bad,_⟩ := h
          rw [empty] at bad
          contradiction
      | read _ _ m =>
          cases m <;> simp [Step.source,Step.events,readMode] at eq
          obtain ⟨⟨rfl,rfl⟩,_⟩ := eq
          simp only [Allowed,OperandOk] at h
          split at h
          · exact h.1.1
          · exact deref h
      | route r =>
          obtain ⟨first,rest,t⟩ := List.exists_cons_of_ne_nil (show r.inputs ≠ [] from by
            intro t; simp [Step.source,Step.events,Route.events,t] at eq)
          have ok := h.1 first (by rw [t]; exact .head _)
          simp only [Step.source,Step.events,Route.events,t,List.flatMap_cons,
            List.map_cons,List.cons_append,List.cons.injEq,Input.event,Prod.mk.injEq,
            Use.mk.injEq] at eq
          unfold OperandOk at ok
          rw [eq.1.1,eq.1.2.1] at ok
          split at ok
          · exact ok.1.1
          · exact deref ok
      | borrow a | borrowField a _ _ | activate a =>
          cases b : a.mutable <;> simp [Step.source,Step.events,Loan.issue,b] at eq
      | _ => simp [Step.source,Step.events] at eq

theorem write_before_read : WriteBeforeRead := by
  rintro src f owner child k path q tail next param shared raw ⟨g,⟨⟨_,start,rows⟩,flow⟩,access⟩
  obtain ⟨xs,edges,found,source,_,bounds,_⟩ := rows 0 start
  rw [raw] at source
  obtain ⟨eq,_⟩ := Prod.mk.inj (Option.some.inj source)
  have full := PrefixOf.stop found (List.prefix_refl _)
  obtain ⟨rest,rfl,inside⟩ := starts_loan false (flow _ full) (fun _ => shared) eq.symm
  let a : Loan := ⟨owner,child,k,path,false⟩
  obtain ⟨issueOk,follows⟩ := flow _ full
  have diff : owner ≠ child := issueOk.2.1
  rcases starts_write follows inside with ⟨e,rest,rfl,_,events,_⟩ | ⟨i,key,rest,rfl⟩
  · have take := access [.borrow a,e] (.stop found ⟨rest,rfl⟩)
      owner (bounds _ _ (.head _))
    have ownerUses : Uses [.borrow a,e] owner =
        [⟨path,.share k⟩,⟨path,.write⟩] := by
      simp only [Uses,List.flatMap_cons,events]
      simp [Step.events,a,Loan.issue,Loan.bindChild,onLocal,Ne.symm diff]
    rw [ownerUses,decide_eq_true param] at take
    have free := (take.2.2.2.1.2 [] (by simp)).2
    simp [advance,available] at free
  · obtain ⟨⟨loan,reserved,active,_⟩,ok⟩ := follows
    by_cases keyEq : key = k
    case neg =>
      simp [update,issue,keyEq,initial] at active
    subst key
    change rest.flatMap Step.source = _ at inside
    rcases starts_write ok inside with ⟨e,rest,rfl,reads,_,active,same⟩ | ⟨_,_,rest,rfl⟩
    · have none : ∀ key, (expire (issue (initial src f) a false) k).active key = Option.none := by
        intro key
        by_cases same : key = k <;> simp [expire,issue,a,initial,same]
      change (update (expire (issue (initial src f) a false) k) e).active = (expire (issue (initial src f) a false) k).active at active
      have via := starts_read (env := update (expire (issue (initial src f) a false) k) e)
        (by rw [active]; exact none) ok.2 reads
      have before : Via src (expire (issue (initial src f) a false) k) child false := by
        obtain ⟨o,b,get,ready,kind,mutable⟩ := via
        refine ⟨o,b,(same child diff).symm.trans get,?_,kind,mutable⟩
        exact ⟨ready.1,fun n h => by rw [← active]; exact ready.2 n h⟩
      apply expiry src (issue (initial src f) a false) child k
        (originOf (initial src f) a) (by simp [issue,Environment.origins,a]) _ false before
      exact .head _
    · obtain ⟨_,_,bad,_⟩ := ok.1
      simp [update,expire,issue,initial] at bad
      exact bad.1 bad.2.1

-- A transfer at position four cannot supply any of the first four
-- events. The only invisible step available there is a loan end.
private theorem before_call {suffix : List Step} {r : Route} {more}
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
      | route => simp [routing] at plan
      | borrow a | borrowField a _ _ | activate a =>
          cases b : a.mutable <;> simp [Step.source,Step.events,Loan.issue,b] at eq
      | _ => simp [Step.source,Step.events] at eq

private theorem no_steps (none : ∀ key, env.active key = Option.none)
    (ok : Follows src f env xs) (eq : xs.flatMap Step.source = [])
    : xs = [] := by
  cases xs with
  | nil => rfl
  | cons e xs =>
      cases e with
      | finish =>
          obtain ⟨_,_,bad,_⟩ := ok.1
          rw [none] at bad
          contradiction
      | _ => simp [Step.source,Step.events,Route.events] at eq

theorem read_during_exclusive : ReadDuringExclusive := by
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
  have distinct : owner ≠ child := follows.1.1.2.1
  change routing (pre ++ Step.route r :: post) 2 = _ at schedule
  rcases before_call schedule inside with ⟨xs,rfl,_⟩ | ⟨i,key,xs,rfl⟩
  · have take := access [.borrow a,.read owner path false]
      (.stop found ⟨xs ++ Step.route r :: post,rfl⟩) owner (bounds _ _ (.head _))
    have ownerUses
        : Uses [.borrow a,.read owner path false] owner
          = [⟨path,.lend k⟩,⟨path,.copy⟩] := by
      simp [Uses,Step.events,a,Loan.issue,Loan.bindChild,onLocal,Ne.symm distinct,
        readMode]
    rw [ownerUses,decide_eq_true param] at take
    have bad := (take.2.2.2.1.2 []).2
    simp [advance] at bad
  · obtain ⟨⟨loan,reserved,active,_⟩,ok⟩ := follows.1.2
    by_cases keyEq : key = k
    case neg => simp [update,issue,keyEq,initial] at active
    subst key
    let expired := expire (issue (initial src f) a false) k
    have none : ∀ key, expired.active key = Option.none := by
      intro key
      by_cases same : key = k <;> simp [expired,expire,issue,a,initial,same]
    change routing (xs ++ Step.route r :: post) 2 = _ at schedule
    change xs.flatMap Step.source = _ at inside
    rcases before_call schedule inside with ⟨xs,rfl,write⟩ | ⟨_,key,xs,rfl⟩
    case inr =>
      obtain ⟨_,_,bad,_⟩ := ok.1
      cases (none key).symm.trans bad
    rcases starts_write ok.2 write with ⟨e,xs,rfl,empty,_,active,same⟩ | ⟨_,key,xs,rfl⟩
    case inr =>
      obtain ⟨_,_,bad,_⟩ := ok.2.1
      cases (none key).symm.trans bad
    obtain rfl := no_steps (fun key => by rw [active]; exact none key) ok.2.2 empty
    have call : CanRoute src (update expired e) r := follows.2.1
    have arg := call.1 _ moved
    have mutableChild : src.reference child = some true := follows.1.1.2.2.1
    have contains : src.contains child [] = true := by simp [Source.contains,mutableChild]
    simp only [OperandOk,contains,ite_true] at arg
    have present := (arg.2 ((child,[]),true) (by simp [Source.components,mutableChild,under])).1
    split at present
    · simp [Source.conditional] at present
    obtain ⟨o,b,get,ready,kind,mutable⟩ := present
    change (update expired e).active = expired.active at active
    have before : Via src expired child false := by
      refine ⟨o,b,(same child diff).symm.trans get,?_,kind,mutable⟩
      exact ⟨ready.1,fun n h => by rw [← active]; exact ready.2 n h⟩
    apply expiry src (issue (initial src f) a false) child k
      (originOf (initial src f) a) (by simp [issue,Environment.origins,a]) _ false before
    exact .head _

end Rust.Borrow.Flow
