-- Local: Reachable transfers, writeback and lifetime requirements for escaping routes.
module

public import Rust.BorrowSafety.Analysis.Paths
public import Rust.Proofs.BorrowSafety.Function

@[expose] public section
namespace Rust.Borrow.Flow
open Places
open Rattle.Language (Function local_types)

variable {src : Source} {f : Function} {g : Graph Step}

@[simp]
theorem single_parent (env : Environment) (i : Rattle.Language.Local)
    : (parents env i [] [.behind]).tail = [] := by
  simp only [parents,dereferences,List.filterMap_cons]
  cases env.lookup (i,[]) <;> rfl

theorem no_install_without_loan {env : Environment} (empty : ∀ k, env.active k = none)
    (r : Route) (s : Slot)
    : installedFrom env r s = none := by
  have noWrite (w : Slot × Requirement) : writeBack env s w = none := by
    rcases w with ⟨a,(_|_|⟨i,(_|⟨b,bs⟩)⟩|_)⟩ <;> try rfl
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
  simp [expire,update,writeThrough,hit,get,independent]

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
  obtain ⟨_,_,_,_,_,receiver,_,_,root,_,_,_,⟨deps,get,lasts⟩,_⟩ :=
    (legal.2.2.2.2.2.2 _ _ effect).2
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
    simp [update,writeThrough,hit,get]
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
  refine ⟨_,_,past ++ pre,raw,?_,full.1,full.2.1⟩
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
        have bad := copyInput ⟨(cell.1,[]),true⟩ install.2.1
        contradiction
    | _ => rfl
  have noneInstalled (slot : Slot) : installedFrom env r slot = none := by
    simp [installedFrom,noWrites,guard]
  cases env <;> simp only [writeThrough,noneInstalled,noResult,route,noMoves,noLinks,
    Route.underResult,↓reduceIte,Bool.false_eq_true,Bool.or_false,decide_false,List.find?_nil,id]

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
      | borrow a | borrowField a _ _ =>
          have bad := all a.issue (.head _)
          cases he : a.mutable <;> simp [Loan.issue,he] at bad
      | activate a =>
          have bad := ok.1.1
          contradiction
      | finish i k =>
          obtain ⟨_,_,bad,_⟩ := ok.1
          contradiction
      | route r =>
          have keep := copies_preserve_route ok.1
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

/-- Every parent view of an exclusive reborrow sees the same component
    and the same absence flag after a store, including after expiry. -/
theorem store_writeback
    : ∀ (env : Environment) (r : Route) j p,
        r.writesResult = true
        → r.dest.2.head? = some Rattle.Typing.Side.behind
        → r.dest.2 <+: p
        → j ∈ owners env r.dest.1
        → ∀ key,
            let next := expire (Borrow.Flow.update env (.route r)) key
            next.lookup (j,p) = next.lookup (r.dest.1,p)
            ∧ next.absent (j,p) = next.absent (r.dest.1,p) := by
  intro env r j p writes behind sub owner key next
  have full : p.isEmpty = false := by
    cases p with
    | nil => simp at sub; rw [sub] at behind; contradiction
    | cons => rfl
  have selected : view env r.dest (j,p) = (r.dest.1,p) := by
    by_cases same : j = r.dest.1
    · simp [view,same]
    · simp [view,same,full,behind,sub,owner]
  have direct : view env r.dest (r.dest.1,p) = (r.dest.1,p) := by simp [view]
  have blocked (x) : installedFrom env r x = none := by
    have h : r.dest.2.isEmpty = false := by
      cases e : r.dest.2 <;> simp_all
    simp [installedFrom,writes,h,guard]
  simp only [next,expire,update,writeThrough,blocked,writes,↓reduceIte,selected,direct,
    and_self]

/-- Publishing a reborrow never allows the loan schedule to free its
    referent before the end of the function. -/
theorem no_early_finish {env : Environment} {xs : List Step} {k : Rattle.Typing.Key}
    (lasting : k ∈ src.regions.lasting) (flow : Follows src f env xs)
    (i : Rattle.Language.Local)
    : Step.finish i k ∉ xs := by
  induction xs generalizing env with
  | nil => simp
  | cons x xs ih =>
      intro h
      rcases List.mem_cons.mp h with rfl | later
      · obtain ⟨_,_,_,release⟩ := flow.1
        simp [lasting] at release
      · exact ih flow.2 later

/-- A present reference stored through an exclusive input must have
    an origin outside this frame and outlive the target's named region. -/
theorem store_lifetime
    : ∀ src env r,
        CanRoute src env r
        → Rattle.Typing.Side.behind ∈ r.dest.2
        → src.contains r.dest.1 r.dest.2 = true
        → ∀ s d,
            (s,d) ∈ r.links
            → env.absent s = false
            → ∃ o b,
                env.lookup s = some o
                ∧ o.keys.all src.regions.lasting.contains = true
                ∧ src.regions.region d = some b
                ∧ (o.root = some .static
                    ∨ o.root = some .fresh
                    ∨ ∃ root a,
                        o.root = some (.input root)
                        ∧ src.regions.region root = some a
                        ∧ Outlives src.regions a b) := by
  rintro src env r ⟨_,dest,_,_,links,_⟩ behind refs s d link present
  have writes := Route.writes_of_underResult (links s d link).2.1
  have through := dest.resolve_left (fun h => h (by simpa [writes] using behind))
  obtain ⟨named,o,lookup,keys⟩ := (through.2 refs).2 s d link present
  obtain ⟨b,region⟩ := Option.isSome_iff_exists.mp named
  have linked := (links s d link).2.2
  rw [present,ite_eq_right (by decide : ¬ false = true)] at linked
  obtain ⟨v,_,get,_,_,_,fits,_⟩ := linked
  have bound := fits.primary
  cases Option.some.inj (lookup.symm.trans get)
  rw [region] at bound
  refine ⟨_,b,lookup,keys,region,?_⟩
  cases eq : o.root with
  | none => rw [eq] at bound; exact False.elim bound
  | some root =>
      cases root with
      | thread => rw [eq] at bound; exact False.elim bound
      | static => exact .inl rfl
      | fresh => exact .inr (.inl rfl)
      | input slot =>
          rw [eq] at bound
          obtain ⟨a,name,outlives⟩ := bound
          exact .inr (.inr ⟨slot,a,rfl,name,outlives⟩)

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

/-- If a routed result escapes, every source that can supply it has
    a live external origin that satisfies the result lifetime. -/
theorem alternative_escape
    : ∀ src f env r,
        CanRoute src env r
        → ∀ s d,
            (s,d) ∈ r.links
            → Escapes src f (route env r) d
            → ∃ o root,
                env.lookup s = some o
                ∧ Ready env o
                ∧ o.root = some root
                ∧ Root.InScope f root
                ∧ Root.MayReturn src d root
                ∧ src.regions.Satisfies (some root) (src.regions.region d) := by
  rintro src f env r ok s d link ⟨o,root,get,ready,parent,bound,allowed,fit⟩
  have region := fit.primary
  obtain ⟨t,first,lookup⟩ : ∃ t, (t,d) ∈ r.links ∧ env.lookup t = some o := by
    unfold route at get
    simp only at get
    cases h : r.links.find? (fun p => p.2 == d) with
    | none => exact False.elim (List.find?_eq_none.mp h _ link (by simp))
    | some pair =>
        obtain ⟨t,u⟩ := pair
        have test := List.find?_some h
        obtain rfl : u = d := eq_of_beq test
        rw [h] at get
        exact ⟨t,List.mem_of_find?_eq_some h,get⟩
  by_cases same : s = t
  · subst t
    exact ⟨_,_,lookup,ready,parent,bound,allowed,region⟩
  have uniform := ok.2.2.1.resolve_left fun uniq => same (unique_link uniq link first)
  obtain ⟨_,present,v,w,source,stored,_,base,_⟩ := uniform s t d link first same
  cases Option.some.inj (lookup.symm.trans stored)
  rw [parent,Option.map_some] at base
  obtain ⟨other,origin,localEq⟩ := Option.map_eq_some_iff.mp base
  have checked := (ok.2.2.2.2.1 s d link).2.2
  rw [present,ite_eq_right (by decide : ¬ false = true)] at checked
  obtain ⟨v',_,get',valid,_,_,fit',_⟩ := checked
  have fits := fit'.primary
  cases Option.some.inj (source.symm.trans get')
  rw [origin] at fits
  refine ⟨_,_,source,valid,origin,?_,?_,fits⟩
  · cases other <;> cases root <;> simp [Root.group] at localEq
    · simpa only [Root.InScope,Root.Within,localEq] using bound
    · trivial
    · trivial
    · trivial
  · cases other <;> cases root <;> simp [Root.group] at localEq
    · simpa only [Root.MayReturn,localEq] using allowed
    · exact allowed
    · exact allowed
    · exact allowed

end Rust.Borrow.Flow
