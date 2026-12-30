-- Local: Reachable transfers, writeback and lifetime requirements for escaping routes.
module

public import Rust.Logic.BorrowSafety.Analysis.Paths
public import Rust.Proofs.BorrowSafety.Function

@[expose] public section
namespace Rust.Borrow.Flow
open Places
open Rattle.Language (Function local_types)

variable {src : Source} {f : Function} {g : Graph Step}

theorem CanInstall.input_of_exclusive_receiver {env : Environment} {r : Route} {s cell : Slot}
    (install : CanInstall src env r s cell) (exclusive : src.reference cell.1 = some true)
    : InputInstall src env r s cell := by
  rcases install with input | ⟨_,a,_,target,_⟩ | enclosed
  · exact input
  · have shared : src.reference cell.1 = some false := target.2.1
    simp [exclusive] at shared
  · have shared := enclosed.2.2.2.1
    simp [exclusive] at shared

@[simp]
theorem single_parent (env : Environment) (i : Rattle.Language.Local)
    : (parents env i [] [.behind]).tail = [] := by
  simp only [parents,dereferences,List.filterMap_cons]
  cases env.lookup (i,[]) <;> rfl

theorem no_install_without_loan {env : Environment} (empty : ∀ k, env.active k = none)
    (r : Route) (s : Slot)
    : installedFrom env r s = none := by
  have noWrite (w : Slot × Requirement) : writeBack env s w = none := by
    rcases w with ⟨a,(_|_|_|_|⟨i,(_|⟨b,bs⟩)⟩|_)⟩ <;> try rfl
    cases b <;> try rfl
    simp [writeBack]
    split <;> simp [empty]
  have absent (xs : List (Slot × Requirement))
      : xs.findSome? (writeBack env s) = none := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [List.findSome?,noWrite,ih]
  simp [installedFrom,absent,guard]

/-- The parent's original view receives the new reference even after the
    temporary loan expires. The result read the old value before the write. -/
theorem installed_after_expiry {env : Environment} {r : Route} {target input : Slot}
    {o : Origin} (hit : installedFrom env r target = some input)
    (get : env.lookup input = some o) (independent : o.keys = []) (k : Rattle.Typing.Key)
    : (expire (update env (.route r)) k).lookup target = some o := by
  cases h : changedOwner env r <;>
    simp [expire,update,writeThrough,hit,get,h,refresh,Origin.invalidate,independent]

/-- A checked effect through a live receiver puts the pre-call origin
    into the parent's selected slot. The write survives all allowed loan
    ends, including when one call updates several receivers. -/
theorem checked_writeback {env : Environment} {r : Route} {input p : Slot}
    {owner child : Rattle.Language.Local} {key : Rattle.Typing.Key} {path rest : Path}
    (legal : CanRoute src env r)
    (effect : (input,Requirement.install (child,.behind :: rest)) ∈ r.requires)
    (bound : env.origins child = some ⟨some (.input p),[key],true⟩)
    (active : env.active key = some ⟨⟨owner,child,key,path,true⟩,false⟩)
    (ends : List Rattle.Typing.Key) (localEnds : ∀ k ∈ ends, k ∉ src.regions.lasting)
    : (ends.foldl expire (update env (.route r))).lookup (owner,path ++ rest)
      = env.lookup input := by
  have no : localReceiver env child = none := by simp [localReceiver,bound]
  have stable : changedOwner env r = none := by
    unfold changedOwner
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    next h =>
      have same := List.all_eq_true.mp h _ effect
      simp [writesReceiver] at same
      rw [← same,no]
      rfl
  have inputOk : InputInstall src env r input (child,.behind :: rest) := by
    rcases (legal.2.2.2.2.2.2 _ _ effect).2 with ok | ⟨_,a,h,_⟩ | enclosed
    · exact ok
    · change localReceiver env child = some a at h
      rw [no] at h
      contradiction
    · have origin := enclosed.2.2.2.2.2.2.1
      simp [bound] at origin
  obtain ⟨_,_,_,_,_,receiver,_,_,root,_,_,_,⟨deps,get,lasts⟩,_⟩ := inputOk
  rcases receiver with ⟨_,h⟩ | ⟨_,i,q,k,_,ref,loan,_,_,_,_,_,_,_,hit⟩
  · change env.origins child = _ at h
    rw [bound] at h
    cases h
  change env.origins child = _ at ref
  rw [bound] at ref
  cases ref
  rw [active] at loan
  cases loan
  rw [get]
  suffices ∀ e : Environment, e.lookup (owner,path ++ rest) = some ⟨some root,deps,true⟩ →
      (ends.foldl expire e).lookup (owner,path ++ rest) = some ⟨some root,deps,true⟩ by
    apply this
    change installedFrom env r (owner,path ++ rest) = some input at hit
    simp [update,writeThrough,hit,get,stable]
  induction ends with
  | nil => exact fun _ h => h
  | cons k ks ih =>
      intro e h
      have free : k ∉ deps := fun mem => localEnds k (.head _)
        (List.contains_iff_mem.mp (List.all_eq_true.mp lasts k mem))
      exact ih (fun j mem => localEnds j (.tail _ mem)) (expire e k)
        (by simp [expire,h,free])

theorem routed {xs : List Step} {n offset : Nat} {r : Route}
    (h : (n,r) ∈ routing xs offset)
    : ∃ pre post,
        xs = pre ++ .route r :: post ∧ n = offset + (pre.flatMap Step.source).length := by
  induction xs generalizing offset with
  | nil => contradiction
  | cons e es ih =>
      have later (h : (n,r) ∈ routing es (offset + e.source.length)) :
          ∃ pre post, e :: es = pre ++ .route r :: post
            ∧ n = offset + (pre.flatMap Step.source).length := by
        obtain ⟨pre,post,eq,count⟩ := ih h
        exact ⟨e :: pre,post,by rw [eq,List.cons_append],by simp [count,Nat.add_assoc]⟩
      cases e <;> try exact later h
      simp only [routing,List.mem_cons,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩|h
      · exact ⟨[],es,rfl,by simp⟩
      · exact later h

/-- A transfer must be legal in the environment reached by the exact
    preceding source events, including its offset within the last block. -/
theorem reachable_route
    : ∀ src f,
        Rust.BorrowSafe src f
        → ∀ b prior,
            Reaches (src.accesses f) b prior
            → ∀ routes,
                src.routes b = some routes
                → ∀ n r,
                    (n,r) ∈ routes
                    → ∃ xs next before,
                        src.accesses f b = some (xs,next)
                        ∧ before.flatMap Step.source = prior ++ xs.take n
                        ∧ Follows src f (Borrow.Flow.initial src f) before
                        ∧ CanRoute src
                            (before.foldl Borrow.Flow.update (Borrow.Flow.initial src f))
                            r := by
  rintro src f ⟨g,⟨⟨live,start,rows⟩,flow⟩,_⟩ b prior path routes eq n r h
  have atBlock
      : live b
        ∧ ∃ past,
            past.flatMap Step.source = prior
            ∧ ∀ ys, PrefixOf g b ys → PrefixOf g 0 (past ++ ys) := by
    clear eq
    induction path with
    | entry => exact ⟨start,[],rfl,fun _ h => h⟩
    | edge _ row edge ih =>
        obtain ⟨hi,past,history,ok⟩ := ih
        obtain ⟨xs,next,get,raw,edges,_⟩ := rows _ hi
        cases Option.some.inj (row.symm.trans raw)
        refine ⟨edges _ edge,past ++ xs,by rw [List.flatMap_append,history],?_⟩
        intro ys rest
        rw [List.append_assoc]
        exact ok _ (.edge get edge rest)
  obtain ⟨hb,past,history,ok⟩ := atBlock
  obtain ⟨xs,next,found,raw,_,_,_,actual,_⟩ := rows b hb
  rw [actual] at eq
  cases eq
  obtain ⟨pre,post,rfl,count⟩ := routed h
  have full := flow _ (ok _ (.stop found (List.prefix_refl _)))
  rw [← List.append_assoc,follows_append] at full
  refine ⟨_,_,past ++ pre,raw,?_,full.1,full.2.valid⟩
  simp [List.flatMap_append,history,count]

/-- No placement of ends can bypass an assignment or call summary
    in the entry block, even by changing the grouping of raw accesses. -/
theorem entry_route
    : ∀ src f,
        Rust.BorrowSafe src f
        → ∀ routes,
            src.routes 0 = some routes
            → ∀ n r, (n,r) ∈ routes → ∃ env, CanRoute src env r := by
  intro src f safe routes get n r h
  obtain ⟨_,_,_,_,_,_,allowed⟩ := reachable_route src f safe 0 [] .entry routes get n r h
  exact ⟨_,allowed⟩

theorem copies_preserve_route {src : Source} {env : Environment} {r : Route}
    (legal : CanRoute src env r) (copies : ∀ e ∈ r.events, e.2.action = .copy)
    : writeThrough env r = env := by
  have noResult : r.writesResult = false := by
    cases w : r.writesResult
    · rfl
    · have member : (r.dest.1,⟨r.dest.2,.write⟩) ∈ r.events := by
        simp [Route.events,w]
      cases copies _ member
  have copyInput (a : Input) (ha : a ∈ r.inputs) : a.move = false := by
    have event := copies a.event (List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
    cases m : a.move <;> simp_all [Input.event,readMode]
  have noMoves (s : Slot) : (r.inputs.any fun a => a.move && decide (Under a.slot s)) = false :=
    List.any_eq_false.mpr fun a m => by simp [copyInput a m]
  have noLinks : r.links = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨s,d⟩ h
    have under := (legal.2.2.2.2.1 s d h).2.1
    simp [noResult] at under
  have noWrites (slot : Slot) : r.requires.findSome? (writeBack env slot) = none := by
    apply List.findSome?_eq_none_iff.mpr
    rintro ⟨s,req⟩ mem
    cases req with
    | install cell =>
        have install := (legal.2.2.2.2.2.2 s (.install cell) mem).2
        rcases install with i | i | i
        · cases copyInput ⟨(cell.1,[]),true⟩ i.2.1
        · cases copyInput ⟨(cell.1,[]),true⟩ i.1
        · obtain ⟨x,h,move⟩ := List.any_eq_true.mp i.1
          simp [copyInput x h] at move
    | _ => rfl
  have noneInstalled (slot : Slot) : installedFrom env r slot = none := by
    simp [installedFrom,noWrites,guard]
  have noRetired (e : Environment) (i) : retiredBy e r i = false :=
    List.any_eq_false.mpr fun a m => by simp [copyInput a m]
  have onlyCopies : r.inputs.any Input.move = false :=
    List.any_eq_false.mpr fun a h => by simp [copyInput a h]
  have retained : r.afterTransfer env.recent = env.recent := by
    cases h : env.recent <;> simp [Route.afterTransfer,onlyCopies,noResult]
  cases env <;> simp only [writeThrough,transferActive,changedOwner,refresh.unchanged,Bool.and_false,replacedKeys.effect _ noResult,Origin.rebind_empty,afterStore,afterWrite,onlyCopies,noneInstalled,noResult,route,noMoves,noLinks,noRetired,
    Route.underResult,↓reduceIte,Bool.false_eq_true,Bool.or_false,decide_false,List.find?_nil,id]
  simpa using retained

/-- A prefix consisting only of copies cannot install a different
    reference origin before the first transfer. -/
theorem copies_preserve_origins
    : ∀ src f xs,
        Follows src f (Borrow.Flow.initial src f) xs
        → (∀ e ∈ xs.flatMap Step.source, e.2.action = .copy)
        → xs.foldl Borrow.Flow.update (Borrow.Flow.initial src f)
          = Borrow.Flow.initial src f := by
  intro src f xs
  induction xs with
  | nil => intros; rfl
  | cons e es ih =>
      intro ok all
      have rest := fun a ha => all a (List.mem_append_right e.source ha)
      cases e with
      | read i p move =>
          cases move
          · exact ih ok.2 rest
          · have bad := all _ (.head _)
            contradiction
      | borrowProduct a pre dest =>
          have bad := all a.issue (List.mem_append_left _ (Step.product_issue a pre dest))
          cases m : a.mutable <;> simp [Loan.issue,m] at bad
      | borrow a | borrowParts a _ _ | borrowField a _ _ =>
          have bad := all a.issue (.head _)
          cases he : a.mutable <;> simp [Loan.issue,he] at bad
      | retain a | activate a =>
          have bad := ok.valid.1
          contradiction
      | finish i k =>
          obtain ⟨_,_,bad,_⟩ := ok.valid
          contradiction
      | route r =>
          have keep := copies_preserve_route ok.valid
            (fun a h => all a (List.mem_append_left _ h))
          have restFlow := ok.2
          change Follows src f (writeThrough (Borrow.Flow.initial src f) r) es at restFlow
          rw [keep] at restFlow
          change (es.foldl update (writeThrough _ r)) = _
          rw [keep]
          exact ih restFlow rest
      | _ =>
          have bad := all _ (.head _)
          contradiction

/-- When the first access belongs to a transfer, every borrow-safety
    witness must justify that transfer with the original input origins. -/
theorem first_route
    : ∀ src f,
        Rust.BorrowSafe src f
        → ∀ routes,
            src.routes 0 = some routes
            → ∀ r, (0,r) ∈ routes → CanRoute src (Borrow.Flow.initial src f) r := by
  intro src f safe routes get r mem
  obtain ⟨_,_,steps,_,order,ok,allowed⟩ :=
    reachable_route src f safe 0 [] .entry routes get 0 r mem
  rw [copies_preserve_origins src f steps ok (by simp [order])] at allowed
  exact allowed

/-- Writeback follows the borrowed place in the parent. The owner
    and child agree on every updated suffix even after loan expiry. -/
theorem store_writeback (env : Environment) (r : Route) (j : Rattle.Language.Local)
    (path : Path) (writes : r.writesResult = true)
    (behind : r.dest.2.head? = some Rattle.Typing.Side.behind)
    (sub : r.dest.2.drop 1 <+: path)
    (owner : j ∈ owners env r.dest.1) (different : j ≠ r.dest.1)
    (inlineView : privateView env r.dest.1 = false) (key : Rattle.Typing.Key) :
    let next := expire (Borrow.Flow.update env (.route r)) key
    let parent := (j,ownerPath env r.dest.1 j ++ path)
    let child := (r.dest.1,.behind :: path)
    next.lookup parent = next.lookup child ∧ next.absent parent = next.absent child ∧
      next.lenders parent = next.lenders child := by
  have selected : view env r.dest (j,ownerPath env r.dest.1 j ++ path) =
      (r.dest.1,.behind :: path) := by
    simp [view,different,behind,owner,inlineView]
    simpa using sub
  have direct : view env r.dest (r.dest.1,.behind :: path) =
      (r.dest.1,.behind :: path) := by simp [view]
  have blocked (x) : installedFrom env r x = none := by
    have h : r.dest.2.isEmpty = false := by
      cases e : r.dest.2 <;> simp_all
    simp [installedFrom,writes,h,guard]
  simp only [expire,update,writeThrough,replacedKeys.store _ behind,Origin.rebind_empty,blocked,writes,↓reduceIte,selected,direct,
    and_self]

/-- Each key of a checked chain identifies the actual parent and its
    layout at the path used by the update. -/
theorem StoreChain.owner {src : Source} {env : Environment} {dest : Slot}
    {i : Rattle.Language.Local} {ks : List Rattle.Typing.Key}
    (chain : StoreChain src env dest i ks) {k : Rattle.Typing.Key} (mem : k ∈ ks) :
    ∃ a, env.active k = some ⟨a,false⟩ ∧ a.owner ≠ dest.1 ∧
      storedComponents src (a.owner,ownerPath env dest.1 a.owner ++ dest.2.drop 1) =
        storedComponents src dest := by
  induction ks generalizing i with
  | nil => cases mem
  | cons key ks ih =>
    obtain ⟨a,_,active,_,_,_,_,diff,_,_,_,_,_,_,_,_,layout,rest⟩ := chain
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨a,active,diff,layout⟩
    · exact ih rest later

/-- Ending any loan of the chain leaves its parent in agreement with
    the writing child at every component of the overwritten subtree. -/
theorem ProjectedStore.writeback {src : Source} {env : Environment} {r : Route} {o : Origin}
    (stored : ProjectedStore src env r.dest o) (writes : r.writesResult = true)
    (behind : r.dest.2.head? = some Rattle.Typing.Side.behind)
    {k : Rattle.Typing.Key} (mem : k ∈ o.keys) :
    ∃ a, env.active k = some ⟨a,false⟩ ∧
      ∀ path, r.dest.2.drop 1 <+: path →
        let next := expire (Borrow.Flow.update env (.route r)) k
        let parent := (a.owner,ownerPath env r.dest.1 a.owner ++ path)
        let child := (r.dest.1,.behind :: path)
        next.lookup parent = next.lookup child ∧ next.absent parent = next.absent child ∧
          next.lenders parent = next.lenders child := by
  obtain ⟨a,active,diff,_⟩ := stored.2.2.owner mem
  have owns : a.owner ∈ owners env r.dest.1 := by
    simp only [owners,stored.2.1,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
      List.append_nil]
    exact List.mem_filterMap.mpr ⟨k,mem,by simp [active]⟩
  have inlineView : privateView env r.dest.1 = false := by
    have chain := stored.2.2
    cases keys : o.keys with
    | nil => exact False.elim (stored.1 keys)
    | cons k ks =>
      rw [keys] at chain
      obtain ⟨_,⟨root,_,_⟩,_,lookup,_,_,_,_,_,_,_,named,_⟩ := chain
      cases root <;> first | contradiction | simp [privateView,detachedReceiver,lookup]
  exact ⟨a,active,fun path sub => store_writeback env r a.owner path writes behind sub owns diff inlineView k⟩

/-- The actual loan justifying a local store also locates the updated
    parent. All tracked information agrees on the entire written subtree
    after this loan ends, including a replacement of the whole binding. -/
theorem LocalStore.writeback {src : Source} {env : Environment} {r : Route}
    (stored : LocalStore src env r.dest) (writes : r.writesResult = true) :
    ∃ k a, env.active k = some ⟨a,false⟩ ∧ a.key = k ∧ a.child = r.dest.1 ∧
      Rattle.Typing.Side.behind ∉ a.path ∧
      ∀ path, r.dest.2.drop 1 <+: path →
        let next := expire (Borrow.Flow.update env (.route r)) k
        let parent := (a.owner,a.path ++ path)
        let child := (r.dest.1,.behind :: path)
        next.lookup parent = next.lookup child ∧ next.absent parent = next.absent child ∧
          next.lenders parent = next.lenders child := by
  obtain ⟨k,a,get,active,key,child,diff,_,direct,behind,_⟩ := stored
  have owns : a.owner ∈ owners env r.dest.1 := by simp [owners,get,active]
  have pre : ownerPath env r.dest.1 a.owner = a.path := by
    simp [ownerPath,ownerPrefix,get,active]
  refine ⟨k,a,active,key,child,direct,?_⟩
  intro path sub
  have inlineView : privateView env r.dest.1 = false := by
    simp [privateView,detachedReceiver,get,active,child]
  simpa only [pre] using store_writeback env r a.owner path writes behind sub owns diff inlineView k

/-- A lasting key remains active until function exit. -/
theorem no_early_finish {env : Environment} {xs : List Step} {k : Rattle.Typing.Key}
    (lasting : k ∈ src.regions.lasting) (flow : Follows src f env xs)
    (i : Rattle.Language.Local)
    : Step.finish i k ∉ xs := by
  induction xs generalizing env with
  | nil => simp
  | cons x xs ih =>
      intro h
      rcases List.mem_cons.mp h with rfl | later
      · obtain ⟨_,_,_,release,_⟩ := flow.valid
        simp [lasting] at release
      · exact ih flow.2 later

private theorem scope_mono (env : Environment) (x : Step) :
    (update env x).scope = env.scope ∨ (update env x).scope = none := by
  cases x <;> try exact .inl rfl
  case read move => cases move <;> exact .inl rfl
  case finish i k =>
    cases eq : env.scope with
    | none => simp [update,expire,eq]
    | some keys => by_cases h : k ∈ keys.guards <;> simp [update,expire,eq,h]

theorem Follows.retiring_only {env : Environment} {xs : List Step}
    (flow : Follows src f env xs) (closed : env.scope = none) :
    ∀ x ∈ xs, retiring src x = true := by
  induction xs generalizing env with
  | nil => simp
  | cons x xs ih =>
    have next : (update env x).scope = none :=
      (scope_mono env x).elim (·.trans closed) id
    intro y mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact (jointStep_iff.mp flow.1).2.2 closed
    · exact ih flow.2 next _ later

/-- Every scheduled end of an enclosure guard, including one on an
    unwind or loop edge, precludes observing any subsequent reference.
    This is a property of all finite executions of the checked graph. -/
theorem Checks.after_guard {before after : List Step} {i k}
    (ok : Checks src f g) (protects : k ∈ src.regions.enclosure.guards)
    (path : PrefixOf g 0 (before ++ Step.finish i k :: after)) :
    ∀ x ∈ after, retiring src x = true := by
  have flow := ((follows_append ..).mp (ok.1.2 _ path)).2
  apply Follows.retiring_only flow.2
  have states (xs : List Step) (env : Environment)
      (initialScope : env.scope = some src.regions.enclosure ∨ env.scope = none) :
      (xs.foldl update env).scope = some src.regions.enclosure ∨
      (xs.foldl update env).scope = none := by
    induction xs generalizing env with
    | nil => exact initialScope
    | cons x xs ih =>
      apply ih
      rcases scope_mono env x with same | ended
      · rw [same]; exact initialScope
      · exact .inr ended
  rcases states before (initial src f) (.inl rfl) with open_ | closed
  · simp [update,expire,open_,protects]
  · simp [update,expire,closed]

/-- A stored dependency remains tied to its receiver, or the receiver
    has lost its name and the key must stay live through exit. -/
def ProtectedBy (pins : List (Rattle.Typing.Key × Option Slot)) (k : Rattle.Typing.Key) (d : Slot) :=
  (k,some d) ∈ pins ∨ (k,none) ∈ pins

theorem ProtectedBy.lose {pins k d} (h : ProtectedBy pins k d) (changed) :
    ProtectedBy (loseNames changed pins) k d := by
  rcases h with here | lost
  · cases test : changed d.1
    · left
      exact List.mem_map.mpr ⟨_,here,by simp [Option.filter,test]⟩
    · right
      exact List.mem_map.mpr ⟨_,here,by simp [Option.filter,test]⟩
  · exact .inr (List.mem_map.mpr ⟨_,lost,rfl⟩)

theorem ProtectedBy.detach {pins k d} (h : ProtectedBy pins k d) (i) :
    ProtectedBy (Flow.detach i pins) k d := h.lose _

/-- A successful removal needs permission to take the enclosing
    subobject through an exclusive path. A bare link or a copy is
    insufficient, even if the destination will immediately be dropped. -/
theorem Route.TakesField.authorized {env : Environment} {r : Route} {d : Slot}
    (h : r.TakesField d) (ok : CanRoute src env r) :
    ∃ a ∈ r.inputs, a.move = true ∧ Under a.slot d ∧
      (src.permissions a.slot.1 a.slot.2).mutation.take = true ∧
      Through src env a.slot.1 true [] a.slot.2 ∧
      ∃ p, a.slot.2 = .behind :: p ∧ p ≠ [] ∧ Rattle.Typing.Side.behind ∉ p := by
  obtain ⟨_,_,_,_,a,mem,moved,ptr,under⟩ := h
  have move := ok.1 a mem
  simp only [Moving,moved,List.contains_iff_mem.mpr ptr,Bool.and_self,↓reduceIte] at move
  obtain ⟨_,take,access,p,_,_,path,ne,single,_⟩ := move
  exact ⟨a,mem,moved,under,take,access,p,path,ne,single⟩

/-- An indirect move can remove a named protection only by
    establishing the same protection on every receiving component. -/
theorem transferred.protected {env : Environment} {r : Route} {d q : Slot} {k}
    (taken : transferred r (publications env r) k d)
    (pointer : Rattle.Typing.Side.behind ∈ r.dest.2) (link : (d,q) ∈ r.links) :
    (k,some q) ∈ (update env (.route r)).pins := by
  change (k,some q) ∈ afterStore env r
  simp only [afterStore,taken.1.1,Bool.true_or,↓reduceIte]
  exact List.mem_eraseDups.mpr (List.mem_append_left _ (taken.2 pointer (d,q) link rfl))

theorem ProtectedBy.after {env : Environment} {k d} (h : ProtectedBy env.pins k d)
    (x : Step) (kept : ¬ x.Removes d) :
    ProtectedBy (update env x).pins k d := by
  cases x <;> try exact h
  case read i path moved =>
    cases moved
    · exact h
    cases path
    · exact h.detach _
    · exact h
  case route r =>
    change ProtectedBy (afterStore env r) k d
    unfold afterStore
    split
    case isFalse => exact h
    have saved : ProtectedBy (retainedPins r (publications env r) env.pins) k d := by
      have kept : ¬ transferred r (publications env r) k d := fun t => kept t.1
      rcases h with t | t
      · exact .inl (List.mem_filter.mpr ⟨t,by simp [kept]⟩)
      · exact .inr (List.mem_filter.mpr ⟨t,rfl⟩)
    rcases saved.lose (writesHolder r) with t | t
    · exact .inl (List.mem_eraseDups.mpr (List.mem_append_right _ t))
    · exact .inr (List.mem_eraseDups.mpr (List.mem_append_right _ t))
  case destroy i path =>
    change ¬ Under (i,path) d at kept
    change ProtectedBy (withdraw env (i,path)) k d
    rcases h with t | t
    · exact .inl (List.mem_filter.mpr ⟨t,by simp [kept]⟩)
    · exact .inr (List.mem_filter.mpr ⟨t,rfl⟩)
  all_goals exact h.detach _

/-- Across every accepted trace, finishing this loan requires a prior
    destruction or by-value removal of the field. This applies separately
    to every destination of the loan. -/
theorem protected_until_drop {env : Environment} {k d xs}
    (h : ProtectedBy env.pins k d) (flow : Follows src f env xs)
    (kept : ∀ x ∈ xs, ¬ x.Removes d) :
    ProtectedBy (xs.foldl update env).pins k d ∧
    ∀ i, Step.finish i k ∉ xs := by
  induction xs generalizing env with
  | nil => exact ⟨h,by simp⟩
  | cons x xs ih =>
    have later := ih (h.after x (kept x (.head _))) flow.2
      (fun y mem => kept y (.tail _ mem))
    refine ⟨later.1,?_⟩
    intro i mem
    rcases List.mem_cons.mp mem with rfl | back
    · obtain ⟨_,_,_,_,free,_⟩ := flow.valid
      rcases h with t | t <;> exact free (List.mem_map.mpr ⟨_,t,rfl⟩)
    · exact later.2 i back

/-- Only an actual write to this same place can restore a suspended
    local loan. Effects on a call's failure path never do so. -/
def Replaces (d : Slot) : Step → Prop
  | .write i p => (i,p) = d
  | .route r => r.writesResult = true ∧ r.dest = d
  | _ => False

private theorem ProtectedBy.fillOther {gaps k d s} (h : ProtectedBy gaps k d)
    (other : s ≠ d) : ProtectedBy (Flow.fill s gaps) k d := by
  rcases h with t | t
  · exact .inl (List.mem_filter.mpr ⟨t,by simp [Ne.symm other]⟩)
  · exact .inr (List.mem_filter.mpr ⟨t,rfl⟩)

theorem ProtectedBy.unfilled {env : Environment} {k d} (h : ProtectedBy env.holes k d)
    (x : Step) (kept : ¬ Replaces d x) :
    ProtectedBy (update env x).holes k d := by
  cases x <;> try exact h
  case read i path moved =>
    cases moved
    · exact h
    cases path
    · exact h.detach _
    · exact h
  case write i path =>
    cases path
    · exact h.detach _
    · exact h.fillOther kept
  case route r =>
    change ProtectedBy (afterWrite r env.holes) k d
    unfold afterWrite
    split
    · have held := h.lose (writesHolder r)
      dsimp only
      split
      · rename_i wrote
        exact held.fillOther (fun eq => kept ⟨wrote,eq⟩)
      · exact held
    · exact h
  case destroy i path =>
    change ProtectedBy (suspend env (i,path)) k d
    unfold suspend
    split
    · rcases h with t | t
      · exact .inl (List.mem_append_right _ t)
      · exact .inr (List.mem_append_right _ t)
    · exact h
  all_goals exact h.detach _

/-- A destroyed local value cannot become accessible again at a
    lender by expiring a loan, even across unrelated routes, further
    destruction, or loss of the original holder. -/
theorem destroy_until_replaced {env : Environment} {xs i path ks k}
    (localLoan : env.origins i = some ⟨none,ks,true⟩) (key : k ∈ ks)
    (flow : Follows src f env (.destroy i path :: xs))
    (unfilled : ∀ x ∈ xs, ¬ Replaces (i,path) x) :
    ∀ owner, Step.finish owner k ∉ xs := by
  have held : ProtectedBy (update env (.destroy i path)).holes k (i,path) := by
    left
    simp only [update,suspend,localLoan]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨k,key,rfl⟩)
  suffices general : ∀ (e : Environment) ys, ProtectedBy e.holes k (i,path) →
      Follows src f e ys → (∀ x ∈ ys, ¬ Replaces (i,path) x) →
      ∀ owner, Step.finish owner k ∉ ys from general _ xs held flow.2 unfilled
  intro e ys
  induction ys generalizing e with
  | nil => simp
  | cons x ys ih =>
    intro blocked valid keep owner mem
    rcases List.mem_cons.mp mem with rfl | back
    · obtain ⟨_,_,_,_,_,full⟩ := valid.valid
      rcases blocked with t | t <;> exact full (List.mem_map.mpr ⟨_,t,rfl⟩)
    · exact ih _ (blocked.unfilled x (keep x (.head _))) valid.2
        (fun y m => keep y (.tail _ m)) owner back

theorem StoreLifetime.protected {env : Environment} {r : Route} {s d o}
    (life : StoreLifetime src env r d o) (get : env.lookup s = some o) (member : (s,d) ∈ r.links)
    {k} (uses : k ∈ o.keys) :
    k ∈ src.regions.lasting ∨ ProtectedBy (update env (.route r)).pins k d := by
  rcases life with all | ⟨writes,start,_,_,marked,tail⟩
  · exact .inl (List.contains_iff_mem.mp (List.all_eq_true.mp all k uses))
  obtain ⟨entry,found⟩ := Option.isSome_iff_exists.mp marked
  unfold publication at found
  cases row : o.keys with
  | nil => simp [row] at uses
  | cons head rest =>
    rw [row] at uses tail found
    rcases List.mem_cons.mp uses with rfl | rem
    · have chosen : publication env d o = some (k,some d) := by
        unfold publication
        rw [row]
        simp only [List.head?_cons] at found ⊢
        cases h : sameHolder env d o k <;> simp [h] at found ⊢
      right
      left
      change _ ∈ afterStore env r
      simp only [afterStore,writes,Bool.true_or,ite_true]
      apply List.mem_eraseDups.mpr
      apply List.mem_append_left
      simp only [publications,start,beq_self_eq_true,ite_true]
      exact List.mem_filterMap.mpr ⟨_,member,by simp [get,chosen]⟩
    · exact .inl (List.contains_iff_mem.mp (List.all_eq_true.mp tail k rem))

/-- A frame-local store either has a tracked owner (see `LocalStore.writeback`)
    or stays inside a private collection protected through teardown.
    Every other store must be durable for every possible input component.
    With slot bounds, every enclosing lender must independently
    permit the store. Independent storage has no input components. -/
theorem store_lifetime
    : ∀ src env r,
        CanRoute src env r
        → Rattle.Typing.Side.behind ∈ r.dest.2
        → src.contains r.dest.1 r.dest.2 = true
        → ∀ s d,
            (s,d) ∈ r.links
            → env.absent s = false
            → LocalStore src env r.dest ∨ EnclosedStore src env r ∨ ∃ o,
                env.lookup s = some o
                ∧ StoreLifetime src env r d o
                ∧ ∃ root, o.root = some root ∧ root ≠ .thread ∧
                    ∀ slot, root.Covers (.input slot) →
                      ((slot,d) ∈ src.regions.stores ∧ ∀ u ∈ transferBounds env r s src.kind,
                          src.regions.permitsStore d u)
                      ∨ ∃ a b, src.regions.region slot = some a
                        ∧ src.regions.region d = some b
                        ∧ Outlives src.regions a b := by
  rintro src env r ⟨_,dest,_,_,links,_⟩ behind refs s d link present
  have writes := Route.writes_of_underResult (links s d link).2.1
  have through := dest.resolve_left (fun h => h (by simpa [writes] using behind))
  rcases through.2 refs with owned | enclosed | outside
  · exact .inl owned
  · exact .inr (.inl enclosed)
  right; right
  obtain ⟨o,lookup,keys,lifetime⟩ := outside.2 s d link present
  refine ⟨o,lookup,keys,?_⟩
  rcases lifetime with named | allRoots
  · obtain ⟨b,region⟩ := Option.isSome_iff_exists.mp named
    have linked := (links s d link).2.2
    rw [Environment.inactive_of_lookup lookup,present,ite_eq_right (by decide : ¬ false = true)] at linked
    obtain ⟨v,_,get,_,_,_,fits,_⟩ := linked
    have bound := fits.primary
    cases Option.some.inj (lookup.symm.trans get)
    rw [region] at bound
    cases eq : o.root with
    | none => rw [eq] at bound; exact False.elim bound
    | some root =>
      rw [eq] at bound
      refine ⟨root,rfl,by rintro rfl; exact bound,?_⟩
      intro slot covered
      obtain ⟨a,name,outlives⟩ := covered.satisfies bound
      exact .inr ⟨a,b,name,region,outlives⟩
  · have durable := allRoots _ (List.mem_cons_self ..)
    have independent := fun u h => allRoots u (List.mem_cons_of_mem _ h)
    cases eq : o.root with
    | none => rw [eq] at durable; exact False.elim durable
    | some root =>
      rw [eq] at durable
      refine ⟨root,rfl,by rintro rfl; exact durable,?_⟩
      intro slot covered
      exact .inl ⟨covered.permitsStore durable,independent⟩

/-- A nonlocal write protects every loan from each present link until
    the destination is destroyed or moved out. This covers joined sources and
    keys that must stay live for the rest of the function. -/
theorem stored_until_destroyed {env : Environment} {r : Route} {xs s d o k}
    (flow : Follows src f env (.route r :: xs)) (through : Rattle.Typing.Side.behind ∈ r.dest.2)
    (refs : src.contains r.dest.1 r.dest.2 = true) (outside : ¬ LocalStore src env r.dest) (published : ¬ EnclosedStore src env r)
    (link : (s,d) ∈ r.links) (present : env.absent s = false) (get : env.lookup s = some o)
    (key : k ∈ o.keys) (kept : ∀ x ∈ xs, ¬ x.Removes d) :
    ∀ i, Step.finish i k ∉ xs := by
  obtain ⟨v,lookup,life,_⟩ :=
    ((store_lifetime src env r flow.valid through refs s d link present).resolve_left outside).resolve_left published
  cases Option.some.inj (lookup.symm.trans get)
  rcases life.protected get link key with lasting | pins
  · exact no_early_finish lasting flow.2
  · exact (protected_until_drop pins flow.2 kept).2

private theorem unique_link {pairs : List (Slot × Slot)} {s t d : Slot}
    (unique : (pairs.map Prod.snd).Nodup) (a : (s,d) ∈ pairs) (b : (t,d) ∈ pairs)
    : s = t := by
  induction pairs with
  | nil => contradiction
  | cons pair rest ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
      rcases List.mem_cons.mp a with rfl|ha <;> rcases List.mem_cons.mp b with eq|b
      · exact (Prod.mk.inj eq).1.symm
      · exact False.elim (fresh (List.mem_map.mpr ⟨(t,d),b,rfl⟩))
      · subst pair
        exact False.elim (fresh (List.mem_map.mpr ⟨(s,d),ha,rfl⟩))
      · exact ih tail ha b

theorem Route.otherInputs_nil {r : Route} {s d : Slot}
    (unique : (r.links.map Prod.snd).Nodup) (link : (s,d) ∈ r.links) :
    r.otherInputs s d = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t found
  obtain ⟨⟨u,v⟩,mem,hit⟩ := List.mem_filterMap.mp found
  by_cases eq : v = d
  · subst v
    have same := unique_link unique mem link
    simp [same] at hit
  · simp [eq] at hit

/-- If a routed result escapes, every source that can supply it has
    a live external origin that satisfies the result lifetime. -/
theorem alternative_escape
    : ∀ src f env r,
        CanRoute src env r
        → ∀ s d,
            (s,d) ∈ r.links
            → Escapes src f (route env r) d
            → (env.absent s = true ∧ env.lookup s = none) ∨ ∃ o root,
                env.lookup s = some o
                ∧ Ready env o
                ∧ o.root = some root
                ∧ Root.InScope f root
                ∧ Root.MayReturn src d root
                ∧ src.regions.Satisfies (some root) (src.regions.region d) := by
  rintro src f env r _ s d link ⟨o,root,get,ready,parent,bound,allowed,fit⟩
  rcases route.source get link with missing | ⟨v,source,valid,keys,roots⟩
  · exact .inl missing
  right
  obtain ⟨other,origin,covered⟩ := roots root parent
  have live : Ready env v := ⟨valid ready.1,fun k mem => ready.2 k (keys k mem)⟩
  refine ⟨_,_,source,live,origin,?_,?_,covered.satisfies fit.primary⟩
  · exact covered.within bound
  · exact covered.mayReturn allowed

end Rust.Borrow.Flow
