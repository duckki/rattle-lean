-- Local: Determine which earlier origins can affect a transfer.
module

public import Rust.Proofs.Coverage.LiveOrigins
import Rust.Proofs.BorrowSafety.Routes

@[expose] public section
namespace Rust.Coverage.FlowCheck.Live
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow
open Rattle.Language (Function Local)
open Rattle.Typing (Side Key)

variable {s : Source} {a b : Environment} {i : Local}

variable {r : Route} {live : List Local}

/-- All inputs, including the receivers of interior writes and
    additional lifetime bounds on views, remain visible at a join. -/
def receiver (req : Requirement) : List Local :=
  match req with
  | .views v => v.retained.toList.map (·.1)
  | .install cell => [cell.1]
  | _ => []

def sources (r : Route) : List Local :=
  r.inputs.map (·.slot.1) ++ r.links.map (·.1.1) ++
    r.requires.flatMap fun pair => pair.1.1 :: receiver pair.2

/-- Track the original holder and each receiving component when the
    route updates an existing object. They can supply parent origins
    and new publications even if the result itself is never read. -/
def inputs (r : Route) : List Local :=
  sources r ++ (if r.dest.2.isEmpty then [] else r.dest.1 :: r.links.map (·.2.1))

structure Transfer (s : Source) (a b : Environment) (r : Route) : Prop extends Common a b where
  atInput : ∀ x ∈ r.inputs, At s a b x.slot.1
  atLink : ∀ t d, (t,d) ∈ r.links → At s a b t.1
  atReq : ∀ t x, (t,x) ∈ r.requires → At s a b t.1
  retained : ∀ t v, (t,.views v) ∈ r.requires → ∀ u ∈ v.retained.toList, At s a b u.1
  onLoan : ∀ k u, a.active k = some u → At s a b u.loan.owner
  destination : r.dest.2 ≠ [] → At s a b r.dest.1
  receiving : r.dest.2 ≠ [] → ∀ t d, (t,d) ∈ r.links → At s a b d.1
  atInstall : ∀ t cell, (t,.install cell) ∈ r.requires → At s a b cell.1

theorem Related.transfer (h : Related s a b live)
    (all : inputs r ⊆ live) : Transfer s a b r := by
  have sub : sources r ⊆ live := fun _ hm => all (List.mem_append_left _ hm)
  refine ⟨h.toCommon,?_,?_,?_,?_,h.onLoan,?_,?_,?_⟩
  · intro x mem
    exact h.localAt _ (sub (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem mem))))
  · intro t d mem
    exact h.localAt _ (sub (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(t,d),mem,rfl⟩))))
  · intro t x mem
    exact h.localAt _ (sub (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(t,x),mem,.head _⟩)))
  · intro t v mem u seen
    exact h.localAt _ (sub (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(t,.views v),mem,.tail _ (List.mem_map_of_mem seen)⟩)))
  · intro ptr
    exact h.localAt _ (all (List.mem_append_right _ (by simp [ptr])))
  · intro ptr t d mem
    apply h.localAt _ (all (List.mem_append_right _ ?_))
    simp only [List.isEmpty_iff,ptr,ite_false]
    exact .tail _ (List.mem_map.mpr ⟨(t,d),mem,rfl⟩)
  · intro t cell mem
    exact h.localAt _ (sub (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(t,.install cell),mem,.tail _ (.head _)⟩)))

theorem At.path {p path} (h : At s a b i) :
    protectedPath s a r (i,p) path = protectedPath s b r (i,p) path := by
  apply all_eq
  rintro ⟨j,q⟩ mem
  have eq : j = i := derefs mem
  subst j
  simp only [h.lenders,h.lookup]

theorem At.canView {p v} (h : At s a b i) (keys : Common a b)
    (hold : ∀ t ∈ v.retained.toList, At s a b t.1) :
    CanView s a r (i,p) v ↔ CanView s b r (i,p) v := by
  unfold CanView
  simp only [Reborrows.guarded,h.path,h.through keys,holder,h.lookup,h.absent]
  cases eq : v.retained with
  | none => rfl
  | some t =>
    have same := hold t (by simp [eq])
    simp only [same.lookup]

theorem Transfer.supplied {d} (h : Transfer s a b r) : r.supplied a d = r.supplied b d := by
  apply any_eq
  rintro ⟨⟨i,p⟩,t⟩ mem
  have seen := h.atLink _ _ mem
  simp only [seen.inactive,seen.lookup]

theorem Transfer.limits (h : Transfer s a b r) {t v} (eq : r.views t = some v) :
    ∀ u ∈ v.retained.toList, At s a b u.1 := by
  obtain ⟨⟨x,what⟩,mem,hit⟩ := List.exists_of_findSome?_eq_some eq
  cases what <;> simp only at hit <;> try contradiction
  split at hit <;> try contradiction
  cases hit
  exact h.retained _ _ mem

theorem Transfer.boundsAt {t} (h : Transfer s a b r) (source : At s a b t.1) :
    transferBounds a r t s.kind = transferBounds b r t s.kind := by
  unfold transferBounds
  simp only [source.lenders,holder]
  cases eq : r.views t with
  | none => rfl
  | some v =>
    simp only
    cases held : v.retained with
    | none => rfl
    | some u =>
      have atReceiver := h.limits eq u (by simp [held])
      simp only [atReceiver.lenders]
      rfl

theorem Transfer.bounds {t d} (h : Transfer s a b r) (mem : (t,d) ∈ r.links) :
    transferBounds a r t s.kind = transferBounds b r t s.kind :=
  h.boundsAt (h.atLink _ _ mem)

theorem At.ownerPaths (h : At s a b i) (keys : Common a b) :
    ownerPath a i = ownerPath b i := by
  funext j
  simp only [ownerPath,Environment.origins,h.lookup,keys.active]

theorem At.publication {p o} (h : At s a b i) (keys : Common a b) :
    Flow.publication a (i,p) o = Flow.publication b (i,p) o := by
  simp only [Flow.publication,sameHolder,Environment.origins,h.lookup,keys.active]
  rfl

theorem Transfer.chain (h : Transfer s a b r) (dst : At s a b r.dest.1)
    {child ks} (seen : At s a b child) (ok : StoreChain s a r.dest child ks) :
    StoreChain s b r.dest child ks := by
  induction ks generalizing child with
  | nil => trivial
  | cons k ks ih =>
    rw [StoreChain] at ok ⊢
    obtain ⟨loan,o,hit,value,own,ident,other,distinct,exclusive,ptr,next,root,keys,valid,access,pre,shape,rest⟩ := ok
    have parent : At s a b loan.owner := h.onLoan k ⟨loan,false⟩ hit
    refine ⟨loan,o,h.active ▸ hit,?_,own,ident,other,distinct,exclusive,ptr,next,root,keys,valid,
      ?_,?_,?_,ih parent rest⟩
    · simpa only [Environment.origins,seen.lookup] using value
    · simpa only [parent.orig,parent.through h.toCommon,RetiredInput,parent.lookup] using access
    · simpa only [dst.ownerPaths h.toCommon] using pre
    · simpa only [dst.ownerPaths h.toCommon] using shape

theorem Transfer.store (h : Transfer s a b r) (ok : StoreThrough s a r)
    (ptr : r.dest.2 ≠ []) : StoreThrough s b r := by
  have dst := h.destination ptr
  refine ⟨(dst.through h.toCommon).mp ok.1,fun refs => ?_⟩
  rcases ok.2 refs with localStore | enclosed | ⟨parents,links⟩
  · left
    simpa only [LocalStore,Environment.origins,dst.lookup,h.active] using localStore
  · refine .inr (.inl ?_)
    obtain ⟨holder,kind,head,tail,origin,constants,effects,active,links⟩ := enclosed
    refine ⟨holder,kind,head,tail,by simpa only [privateView,detachedReceiver,Environment.origins,dst.lookup,h.active,h.scope] using origin,
      constants,effects,active,?_⟩
    rintro ⟨⟨i,p⟩,⟨j,q⟩⟩ mem
    have src := h.atLink _ _ mem
    have target := h.receiving ptr _ _ mem
    simpa only [EnclosedLink,h.active,src.lookup,target.lookup,src.absent,target.lenders,src.lenders]
      using links _ mem
  right; right
  constructor
  · intro o mem
    rw [← dst.parents] at mem
    exact (parents o mem).imp_right fun ⟨head,tail,ne,orig,chain⟩ =>
      ⟨head,tail,ne,by simpa only [Environment.origins,dst.lookup] using orig,h.chain dst dst chain⟩
  · rintro ⟨i,p⟩ ⟨j,q⟩ mem present
    have src := h.atLink _ _ mem
    have target := h.receiving ptr _ _ mem
    obtain ⟨o,get,life,bound⟩ := links _ _ mem ((src.absent p).trans present)
    refine ⟨o,(src.lookup p).symm.trans get,?_,?_⟩
    · simpa only [StoreLifetime,target.publication h.toCommon] using life
    · simpa only [h.bounds mem] using bound

private theorem findSome_eq {α β : Type} {xs : List α} {p q : α → Option β}
    (h : ∀ x ∈ xs, p x = q x) : xs.findSome? p = xs.findSome? q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findSome?_cons,h x (.head _),ih (fun _ mem => h _ (.tail _ mem))]

theorem Transfer.installed (h : Transfer s a b r) (t : Slot) :
    installedFrom a r t = installedFrom b r t := by
  have agree : r.requires.findSome? (writeBack a t) = r.requires.findSome? (writeBack b t) := by
    apply findSome_eq
    rintro ⟨u,x⟩ mem
    cases x with
    | install cell =>
      have recv := h.atInstall u cell mem
      rcases cell with ⟨i,_|⟨side,rest⟩⟩
      · rfl
      cases side <;> try rfl
      simp only [writeBack,Environment.origins,recv.lookup,h.active]
    | _ => rfl
  simp only [installedFrom,agree]

theorem Transfer.written (h : Transfer s a b r) {t u}
    (hit : installedFrom b r t = some u) : At s a b u.1 := by
  have eq : r.requires.findSome? (writeBack b t) = some u := by
    simp only [installedFrom,guard] at hit
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    exact hit
  obtain ⟨⟨x,what⟩,mem,get⟩ := List.exists_of_findSome?_eq_some eq
  suffices x = u by rw [← this]; exact h.atReq _ _ mem
  cases what with
  | install cell =>
    rcases cell with ⟨i,_|⟨side,rest⟩⟩
    · contradiction
    cases side <;> try contradiction
    simp only [writeBack,guard] at get
    split at get <;> try contradiction
    split at get <;> try contradiction
    split at get <;> try contradiction
    exact Option.some.inj get
  | _ => contradiction

theorem Transfer.changed (h : Transfer s a b r) :
    changedOwner a r = changedOwner b r := by
  unfold changedOwner
  split <;> try rfl
  split <;> try rfl
  next slot i p tail eq =>
    have recv := h.atInstall slot (i,p) (by rw [eq]; exact .head _)
    simp only [localReceiver,Environment.origins,recv.lookup,h.active]

theorem Transfer.projected (h : Transfer s a b r) {t cell}
    (recv : At s a b cell.1) (ok : ProjectedReceiver s a r t cell) :
    ProjectedReceiver s b r t cell := by
  obtain ⟨owner,path,k,p,ref,loan,orig,pass,rest⟩ := ok
  have prior := h.onLoan _ _ loan
  change At s a b owner at prior
  refine ⟨owner,path,k,p,?_,h.active ▸ loan,?_,(prior.through h.toCommon).mp pass,?_⟩
  · simpa only [Environment.origins,recv.lookup] using ref
  · simpa only [Environment.origins,recv.lookup,originOf,prior.parents] using orig
  · simpa only [h.installed] using rest

theorem Transfer.install (h : Transfer s a b r) {t cell} (mem : (t,.install cell) ∈ r.requires)
    (ok : CanInstall s a r t cell) : CanInstall s b r t cell := by
  have src := h.atReq _ _ mem
  have recv := h.atInstall _ _ mem
  rcases ok with input | localEffect | enclosed
  · obtain ⟨diff,moved,indep,parents,access,owner,shape⟩ := input
    refine .inl ⟨diff,moved,indep,?_,(recv.through h.toCommon).mp access,?_,?_⟩
    · simpa only [recv.parents] using parents
    · rcases owner with old | ⟨head,projected⟩
      · left; simpa only [holder,recv.lookup] using old
      · exact .inr ⟨head,h.projected recv projected⟩
    · simpa only [src.lookup,src.region] using shape
  · right; left
    simpa only [LocalInstall,InteriorTarget,localReceiver,Environment.origins,recv.lookup,
      h.active,h.installed,h.changed,Environment.omitted,src.lookup,src.absent,src.region,
      h.toCommon.ready] using localEffect
  · right; right
    simpa only [EnclosedInstall,EnclosedLink,detachedReceiver,Environment.origins,recv.lookup,
      h.active,src.lookup,src.absent,src.lenders,recv.lenders] using enclosed

theorem Transfer.allowed (h : Transfer s a b r) (ok : CanRoute s a r) : CanRoute s b r := by
  obtain ⟨arg,store,uniform,parts,links,constants,req⟩ := ok
  refine ⟨fun x mem => ((h.atInput _ mem).moving h.toCommon).mp (arg _ mem),
    ?_,?_,parts,?_,?_,?_⟩
  · by_cases plain : r.dest.2 = []
    · left; simp [plain]
    exact store.imp_right fun ok => h.store ok plain
  · refine uniform.imp_right fun all => ?_
    rintro ⟨i,p⟩ ⟨j,q⟩ d u v diff
    have first := h.atLink _ _ u
    have other := h.atLink _ _ v
    simpa only [CompatibleSources,Environment.omitted,first.lookup,first.absent,other.lookup,
      other.absent] using all _ _ _ u v diff
  · rintro ⟨i,p⟩ d mem
    have atSource := h.atLink _ _ mem
    simpa only [atSource.inactive,Environment.omitted,atSource.absent,atSource.lookup,h.supplied,
      h.toCommon.ready,atSource.region] using links _ _ mem
  · intro d mem
    obtain ⟨under,kind,on,valid,thread,fresh⟩ := constants _ mem
    refine ⟨under,kind,on,?_,thread,fresh⟩
    rcases valid with no | ⟨perm,shape,all⟩
    · exact .inl no
    refine .inr ⟨perm,shape,?_⟩
    rintro ⟨⟨i,p⟩,t⟩ hit eq
    simpa only [(h.atLink _ _ hit).inactive] using all _ hit eq
  · rintro ⟨i,p⟩ x mem
    have atSource := h.atReq _ _ mem
    obtain ⟨input,check⟩ := req _ _ mem
    refine ⟨input,?_⟩
    cases x with
    | install cell => exact h.install mem check
    | views v => exact (atSource.canView h.toCommon (h.retained _ v mem)).mp check
    | _ => simpa only [CanExtract,extractionOwner,h.active,atSource.absent,atSource.lookup,h.toCommon.ready,atSource.region] using check

theorem Transfer.retired (h : Transfer s a b r) (j : Local) :
    retiredBy a r j = retiredBy b r j := by
  apply any_eq
  intro x mem
  simp only [(h.atInput _ mem).owners h.toCommon]

theorem Transfer.emptied (h : Transfer s a b r) (j : Local) :
    emptiedBy a r j = emptiedBy b r j := by
  apply any_eq
  intro x mem
  simp only [extractionOwner,(h.atInput _ mem).lookup,h.active]

theorem Transfer.view (h : Transfer s a b r) :
    Flow.view a r.dest = Flow.view b r.dest := by
  funext t
  by_cases plain : r.dest.2 = []
  · simp [Flow.view,plain]
  have dst := h.destination plain
  simp only [Flow.view,dst.owners h.toCommon,dst.ownerPaths h.toCommon,
    privateView,detachedReceiver,Environment.origins,dst.lookup,h.active,h.scope]
  rfl

theorem Transfer.publications (h : Transfer s a b r) :
    Flow.publications a r = Flow.publications b r := by
  unfold Flow.publications
  split
  · rename_i head
    have ptr : r.dest.2 ≠ [] := by intro eq; simp [eq] at head
    apply filterMap_eq
    rintro ⟨⟨i,p⟩,⟨j,q⟩⟩ mem
    have src := h.atLink _ _ mem
    have target := h.receiving ptr _ _ mem
    simp only [src.lookup]
    cases b.lookup (i,p) with
    | none => rfl
    | some o => exact target.publication h.toCommon
  · rfl

theorem Transfer.keys (h : Transfer s a b r) :
    replacedKeys a r = replacedKeys b r := by
  have ret := returnsTo.congr h.active (fun _ _ eq => (h.onLoan _ _ eq).lookup)
  unfold replacedKeys
  cases step : r.replacement with
  | none => rfl
  | some src =>
    have eq : a.lookup src = b.lookup src :=
      (h.atInput _ (Route.replacement_input step)).lookup src.2
    simp only [eq,ret,h.pins,h.holes]

theorem Transfer.restrict (h : Transfer s a b r) {links} (sub : links ⊆ r.links) :
    Transfer s a b {r with links} :=
  ⟨h.toCommon,h.atInput,fun t d mem => h.atLink t d (sub mem),h.atReq,h.retained,h.onLoan,
    h.destination,fun ptr t d mem => h.receiving ptr t d (sub mem),h.atInstall⟩

private theorem lookup_all {xs : List Slot} (h : ∀ x ∈ xs, At s a b x.1) :
    xs.mapM a.lookup = xs.mapM b.lookup := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have atX := h x (.head _)
    rcases x with ⟨i,p⟩
    simp only [List.mapM_cons,atX.lookup,ih (fun _ mem => h _ (.tail _ mem))]

/-- All surviving alternatives travel together, including their lenders
    and parent keys. Inactive choices are removed identically on both sides. -/
theorem Transfer.join (h : Transfer s a b r) {t d} (mem : (t,d) ∈ r.links) :
    routedOrigin a r t d = routedOrigin b r t d ∧
    a.inactive t = b.inactive t ∧
    joinedBounds a r t d s.kind = joinedBounds b r t d s.kind := by
  have atSource := h.atLink _ _ mem
  have others (x) (hx : x ∈ r.otherInputs t d) : (x,d) ∈ r.links := by
    obtain ⟨⟨u,w⟩,hit,eq⟩ := List.mem_filterMap.mp hx
    simp only [Bool.and_eq_true,beq_iff_eq] at eq
    split at eq <;> try contradiction
    next valid =>
      cases eq
      exact valid.1 ▸ hit
  have agree := lookup_all (xs := r.otherInputs t d) fun x hx => h.atLink x d (others x hx)
  have limits :
      (r.otherInputs t d).flatMap (fun x => transferBounds a r x s.kind) =
      (r.otherInputs t d).flatMap (fun x => transferBounds b r x s.kind) := by
    rw [List.flatMap_def,List.flatMap_def]
    exact congrArg List.flatten (List.map_congr_left fun x hx => h.bounds (others x hx))
  rcases t with ⟨i,p⟩
  simp only [routedOrigin,Route.viewParents,atSource.parents,joinedOrigin,atSource.lookup,agree,
    atSource.inactive,joinedBounds,h.bounds mem,limits,and_self]

theorem Transfer.routeValues (h : Transfer s a b r) {t d} (mem : (t,d) ∈ r.links) :
    let v := r.liveSources a t d
    let w := r.liveSources b t d
    routedOrigin a v.2 v.1 d = routedOrigin b w.2 w.1 d ∧
    a.inactive v.1 = b.inactive w.1 ∧
    joinedBounds a v.2 v.1 d s.kind = joinedBounds b w.2 w.1 d s.kind := by
  have filt : r.links.filter (fun p => p.2 == d && !a.omitted p.1) =
      r.links.filter (fun p => p.2 == d && !b.omitted p.1) := by
    apply List.filter_congr
    rintro ⟨⟨i,p⟩,u⟩ hit
    have obs := h.atLink _ _ hit
    simp only [Environment.omitted,obs.absent,obs.lookup]
  simp only [Route.liveSources,filt]
  split
  · exact h.join mem
  split
  · exact h.join mem
  next p hit =>
    obtain ⟨u,q⟩ := p
    have found := List.find?_some hit
    have dst : q = d := beq_iff_eq.mp found
    subst q
    exact (h.restrict (fun _ hx => (List.mem_filter.mp hx).1)).join (List.mem_of_find?_eq_some hit)

theorem Transfer.update (h : Transfer s a b r)
    (old : (r.writesResult = false ∨ r.dest.1 ≠ i) → At s a b i) :
    At s (writeThrough a r) (writeThrough b r) i := by
  have fields (j : Local) (p : Path) (seen : ¬ r.underResult (j,p) → At s a b j) :
      (Flow.route a r).lookup (j,p) = (Flow.route b r).lookup (j,p) ∧
      (Flow.route a r).absent (j,p) = (Flow.route b r).absent (j,p) ∧
      (Flow.route a r).lenders (j,p) s.kind = (Flow.route b r).lenders (j,p) s.kind := by
    cases hit : r.links.find? (fun u => u.2 == (j,p)) with
    | none =>
      by_cases inside : r.underResult (j,p)
      · simp only [Flow.route,hit,inside,decide_true,Bool.true_or,ite_true]
        <;> simp
      have prior := seen inside
      simp only [Flow.route,hit,h.retired,h.emptied,prior.lookup,prior.absent,prior.lenders,and_self]
    | some pair =>
      obtain ⟨⟨u,q⟩,t⟩ := pair
      have found := List.find?_some hit
      have dst : t = (j,p) := beq_iff_eq.mp found
      subst t
      have mem := List.mem_of_find?_eq_some hit
      simpa only [Flow.route,hit] using h.routeValues mem
  let project := if r.writesResult then Flow.view b r.dest else id
  have query (p : Path) :
      (Flow.route a r).lookup (project (i,p)) = (Flow.route b r).lookup (project (i,p)) ∧
      (Flow.route a r).absent (project (i,p)) = (Flow.route b r).absent (project (i,p)) ∧
      (Flow.route a r).lenders (project (i,p)) s.kind =
        (Flow.route b r).lenders (project (i,p)) s.kind := by
    apply fields (project (i,p)).1 (project (i,p)).2
    intro outside
    by_cases written : r.writesResult = true
    · by_cases plain : r.dest.2 = []
      · simp [project,written,Flow.view,plain] at outside ⊢
        exact old (.inr fun eq => outside (by simp [Under,plain,eq]))
      have dst := h.destination plain
      have seen : At s a b i := by
        by_cases eq : r.dest.1 = i
        · exact eq ▸ dst
        exact old (.inr eq)
      simp only [project,written,ite_true,Flow.view]
      split
      · exact seen
      split
      · split
        · exact dst
        · exact seen
      · exact seen
    · simpa [project,written] using old (.inl (Bool.eq_false_iff.mpr written))
  have written (p : Path) :
      (writeThrough a r).lookup (i,p) = (writeThrough b r).lookup (i,p) ∧
      (writeThrough a r).absent (i,p) = (writeThrough b r).absent (i,p) ∧
      (writeThrough a r).lenders (i,p) s.kind = (writeThrough b r).lenders (i,p) s.kind := by
    simp only [writeThrough,h.installed,h.view,h.keys,h.changed,h.active]
    cases hit : installedFrom b r (i,p) with
    | none =>
      obtain ⟨look,absent,limits⟩ := query p
      simp only [project] at look absent limits
      simp only [look,absent,limits,and_self]
    | some u =>
      have seen := h.written hit
      obtain ⟨j,q⟩ := u
      simp only [seen.lookup,seen.absent,h.boundsAt (t := (j,q)) seen,and_self]
  exact ⟨fun p => (written p).1,fun p => (written p).2.1,fun p => (written p).2.2⟩

theorem Transfer.common (h : Transfer s a b r) : Common (writeThrough a r) (writeThrough b r) := by
  refine ⟨?_,?_,?_,h.layout,?_,h.scope,h.renewals⟩
  · simp only [writeThrough,h.active,h.recent]
  · simp only [writeThrough,afterStore,h.publications,h.pins]
  · simp only [writeThrough,h.holes]
  · simp only [writeThrough,h.recent]

end Rust.Coverage.FlowCheck.Live
