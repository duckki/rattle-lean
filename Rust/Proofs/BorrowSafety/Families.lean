-- Local: Exclusive moves preserve each leaf origin independently of recursion depth.
module

public import Rust.Translation.Projection.Borrow
public import Rust.Logic.BorrowSafety.Analysis.Families
public import Rust.Proofs.BorrowSafety.Origins

@[expose] public section
namespace Rust.Borrow.Flow
open Places Rust.Translation

theorem Family.Walk.extend {layout i j path} (walk : Family.Walk layout i j path)
    {label p} (leaf : Family.Leaf layout j label p)
    : Family.Leaf layout i label (path ++ p) := by
  induction walk with
  | stop => exact leaf
  | step edge _ ih => rw [List.append_assoc]; exact .branch edge (ih leaf)

/-- A reachable nonempty cycle can be traversed arbitrarily often
    without changing the declaration of the eventual reference. -/
theorem family_unbounded
    : ∀ (layout : Family.Layout) t cycle label tail,
        Family.Walk layout t t cycle
        → cycle ≠ []
        → Family.Leaf layout t label tail
        → ∀ n : Nat, ∃ p, Family.Leaf layout t label p ∧ n ≤ p.length := by
  intro layout t cycle label tail walk ne found n
  induction n with
  | zero => exact ⟨_,found,Nat.zero_le _⟩
  | succ _ ih =>
      obtain ⟨p,leaf,len⟩ := ih
      refine ⟨_,walk.extend leaf,?_⟩
      rw [List.length_append]
      have pos := List.length_pos_iff.mpr ne
      omega

/-- Every finite path has a component, irrespective of traversal depth. -/
theorem family_total
    : ∀ (layout : Family.Layout) t label p,
        Family.Leaf layout t label p
        → (⟨layout.slot label,label.2.2,[],some (t,label),none⟩ : Component)
          ∈ familyComponents t layout := by
  intro layout t label p leaf
  have mem : label ∈ layout.fields := by
    induction leaf with
    | here member => exact member
    | branch _ _ ih => exact ih
  exact List.mem_map.mpr ⟨label,mem,rfl⟩

/-- A successful projection has checked each of its family transfers. -/
theorem projected_families
    : ∀ mir info bb rs,
        routesAt mir info bb = some rs
        → ∃ src families,
            routeInput mir info.indices info.callReborrows = some (src,families)
            ∧ ∀ n r, (n,r) ∈ rs → familyRoute families r = true := by
  intro mir info bb rs found
  unfold routesAt routesFrom at found
  cases h : routeInput mir info.indices info.callReborrows with
  | none => simp [h] at found
  | some pair =>
      obtain ⟨src,fs⟩ := pair
      cases he : blockRoutes src info bb with
      | none => simp [h,he] at found
      | some xs =>
          by_cases ok : (xs.all fun (_,r) => familyRoute fs r) = true
          · simp [h,he,guard,ok] at found
            subst rs
            exact ⟨src,fs,rfl,fun n r mem => List.all_eq_true.mp ok (n,r) mem⟩
          · simp [h,he,guard,ok] at found
            contradiction

/-- An external family contract covers exactly the advertised declaration.
    No ordinary transfer or second grant may supply the same destination. -/
theorem family_grant {fs r dst key}
    (ok : familyRoute fs r = true) (mem : (dst,.family key) ∈ r.constants) :
    fs.lookup dst = some key ∧ key.2.2.2 = true ∧
      (∀ pair ∈ r.links, pair.2 ≠ dst) ∧
      (r.constants.filter fun pair => pair.1 == dst).length = 1 := by
  have grant := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 _ mem
  simp [List.all_eq_true] at grant
  exact ⟨grant.1.1.1,grant.1.1.2,fun _ mem => grant.1.2 _ _ _ _ mem,grant.2⟩

/-- The trusted projection checks compatible family types and an
    injective correspondence before any origin selection. -/
theorem family_link
    : ∀ families r s d ty,
        familyRoute families r = true
        → families.lookup s = some ty
        → (s,d) ∈ r.links
        → families.lookup d = some ty
          ∧ r.inputs.any (fun a => a.move && decide (Under a.slot s)) = true
          ∧ ∀ u v, (u,v) ∈ r.links → (s = u ↔ d = v) := by
  intro fs r s d ty ok family link
  have nonempty : fs.isEmpty = false := by
    cases fs
    · contradiction
    rfl
  simp only [familyRoute,nonempty,Bool.false_or,Bool.and_eq_true,List.all_eq_true] at ok
  have one := ok.2 (s,d) link
  simp only [family,Option.isNone_some,Bool.false_or,Bool.and_eq_true,List.all_eq_true,
    beq_iff_eq] at one
  refine ⟨one.1.symm,one.2.1,?_⟩
  intro u v h
  have eq : (s == u) = (d == v) := one.2.2 (u,v) h
  exact ⟨fun h => eq_of_beq (eq.symm.trans (beq_iff_eq.mpr h)),
    fun h => eq_of_beq (eq.trans (beq_iff_eq.mpr h))⟩

/-- Every suffix moves from the pre-state. Overwriting a family in
    place may replace it with another, so consumption requires disjointness. -/
theorem family_move
    : ∀ families r s d ty src env,
        familyRoute families r = true
        → families.lookup s = some ty
        → (s,d) ∈ r.links
        → CanRoute src env r
        → r.dest.2.head? ≠ some .behind
        → let next := Borrow.Flow.update env (.route r)
          (∀ p leaf, Family.Owns next d p leaf ↔ Family.Owns env s p leaf)
          ∧ (¬ Under r.dest s → next.lookup s = none) := by
  intro fs r s d ty src env ok family link can direct next
  obtain ⟨_,move,unique⟩ := family_link fs r s d ty ok family link
  have writes := Route.writes_of_underResult (can.2.2.2.2.1 s d link).2.1
  have hit : r.links.find? (fun pair => pair.2 == d) = some (s,d) := by
    cases h : r.links.find? (fun pair => pair.2 == d) with
    | none => exact False.elim (List.find?_eq_none.mp h _ link (by simp))
    | some pair =>
        obtain ⟨u,v⟩ := pair
        have hit := List.find?_some h
        have vd : v = d := eq_of_beq hit
        have su := (unique u v (List.mem_of_find?_eq_some h)).mpr vd.symm
        rw [su,vd]
  have viewEq (x) : view env r.dest x = x := by simp [view,direct]
  have noSrc : installedFrom env r s = none := by
    have h : s ∈ r.links.map Prod.fst := List.mem_map.mpr ⟨_,link,rfl⟩
    simp [installedFrom,h,guard]
  have noDst : installedFrom env r d = none := by
    have h : d ∈ r.links.map Prod.snd := List.mem_map.mpr ⟨_,link,rfl⟩
    simp [installedFrom,h,guard]
  constructor
  · intro p leaf
    have only : r.otherInputs s d = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x found
      obtain ⟨⟨u,v⟩,mem,test⟩ := List.mem_filterMap.mp found
      by_cases eq : d = v
      · simp [(unique u v mem).mpr eq] at test
      · simp [Ne.symm eq] at test
    let deps := r.viewParents env s d
    have under := Route.under_of_underResult (can.2.2.2.2.1 s d link).2.1
    have same (o : Origin) : Ready next o = Ready env o := by
      simp only [Ready,next,update,writeThrough,transferActive.ready]
    have get : next.lookup d = ((env.lookup s).map (·.protect deps)).map
        (·.rebind (replacedKeys env r) r.dest d) := by
      simp only [next,update,writeThrough,changedOwner.link env link,refresh.unchanged,noDst,writes,↓reduceIte,viewEq,route,hit]
      cases old : env.lookup s <;> simp [Route.liveSources,routedOrigin.eq_map,joinedOrigin,only,old,deps]
    have absent : next.absent d = env.inactive s := by
      simp only [next,update,writeThrough,noDst,writes,↓reduceIte,viewEq,route,hit,Route.liveSources,
        only,List.isEmpty_nil,↓reduceIte]
    simp only [Family.Owns,get,absent]
    cases old : env.lookup s with
    | none => simp
    | some o =>
      simp only [Environment.inactive_of_lookup old,Option.map_some,same]
      cases root : o.root with
      | some root => simp [Origin.protect,root,Origin.rebind_ready under]
      | none => simp [(o.protect_facts deps).1,root]
  · intro apart
    have away : ¬ r.underResult s := apart ∘ Route.under_of_underResult
    have miss : r.links.find? (fun pair => pair.2 == s) = none := by
      apply List.find?_eq_none.mpr
      rintro ⟨u,v⟩ mem eq
      have same : v = s := eq_of_beq eq
      exact apart (same ▸ Route.under_of_underResult (can.2.2.2.2.1 u v mem).2.1)
    simp only [next,update,writeThrough,changedOwner.link env link,refresh.unchanged,noSrc,writes,↓reduceIte,viewEq,route,miss,
      ite_eq_right away,move,Bool.true_or,Option.map_none]

/-- A single live prefix cannot identify two independent leaves. -/
theorem family_distinct
    : ∀ env s p q leaf, Family.Owns env s p leaf → Family.Owns env s q leaf → p = q := by
  rintro env s p q leaf ⟨_,o,a,h,_,root,rfl⟩ ⟨_,o',b,h',_,root',eq⟩
  cases Option.some.inj (h.symm.trans h')
  cases Root.input.inj (Option.some.inj (root.symm.trans root'))
  exact List.append_cancel_left (congrArg Prod.snd eq)

/-- A view takes its member, bound and presence from one and the
    same source slot. This applies both to concrete paths and to
    projected members of a recursive family. A parent expiry blocks
    access through the child even if the member itself stays live. -/
theorem family_view
    : ∀ src env a path p leaf,
        CanIssue src env a
        → Family.Owns env (a.owner,Family.sourcePath env a path) p leaf
        → let next := issue env a false
          Family.Owns next (a.child,.behind :: path) p leaf
          ∧ (∀ kind, next.lenders (a.child,.behind :: path) kind =
              env.lenders (a.owner,Family.sourcePath env a path) kind)
          ∧ ∀ k ∈ (originOf env a).keys,
              ∀ exclusive,
                ¬ Through src (expire next k) a.child exclusive [] (.behind :: path) := by
  rintro src env a path p leaf can ⟨present,o,base,get,ready,root,rfl⟩ next
  have issued : next.lookup (a.child,[]) = some (originOf env a) := by simp [next,issue]
  refine ⟨⟨by simp [next,issue,present],o,base,by simp [next,issue,get],
    ⟨ready.1,?_⟩,root,rfl⟩,by simp [next,issue],?_⟩
  · intro k h
    obtain ⟨loan,active⟩ := ready.2 k h
    have diff : k ≠ a.key := by
      rintro rfl
      cases can.1.symm.trans active
    exact ⟨loan,by simp [next,issue,diff,active]⟩
  · intro k mem exclusive used
    exact field_expiry src next _ k _ issued mem exclusive used.1

/-- A concrete observation always takes precedence over a family. -/
theorem family_borrow
    : ∀ src env a path p leaf,
        CanIssue src env a
        → Family.Owns env (a.owner,a.path ++ path) p leaf
        → let next := issue env a false
          Family.Owns next (a.child,.behind :: path) p leaf
          ∧ ∀ k ∈ (originOf env a).keys,
              ∀ exclusive,
                ¬ Through src (expire next k) a.child exclusive [] (.behind :: path) := by
  intro src env a path p leaf can owned
  obtain ⟨o,_,hit,_⟩ := owned.2
  have kept := family_view src env a path p leaf can (by
    rw [Family.direct_path (a := a) hit]
    exact owned)
  exact ⟨kept.1,kept.2.2⟩

/-- Each member of a returned family comes from a permitted input
    and meets the region bound of that family. -/
theorem family_return
    : ∀ src n env dest p leaf m,
        AllowedAt src n env (.giveBack n)
        → src.kind (n,dest) = some m
        → Family.Owns env (n,dest) p leaf
        → leaf.1 < n
          ∧ src.outlivesResult leaf.1
          ∧ ∃ base,
              leaf = Family.member base p
              ∧ src.regions.Satisfies (some (.input base))
                  (src.regions.region (n,dest)) := by
  rintro src n env dest p leaf m ok kind ⟨present,o,a,h,_,root,rfl⟩
  have ret := ok.2 dest m kind
  simp only [present,Bool.and_false,Bool.false_eq_true,ite_false] at ret
  obtain ⟨v,r,lookup,_,eq,bound,allowed,region⟩ := ret
  cases Option.some.inj (h.symm.trans lookup)
  cases Option.some.inj (root.symm.trans eq)
  exact ⟨bound,allowed,a,rfl,region.primary⟩

-- A selection can remove links but cannot invent new ones.
private theorem selected {α : Type} {rows : List (List α)} {row x}
    (h : row ∈ combinations rows) (mem : x ∈ row)
    : ∃ xs ∈ rows, x ∈ xs := by
  induction rows generalizing row with
  | nil => simp [combinations] at h; subst row; contradiction
  | cons xs tail ih =>
      obtain ⟨a,head,other⟩ := List.mem_flatMap.mp h
      obtain ⟨ys,inside,rfl⟩ := List.mem_map.mp other
      rcases List.mem_cons.mp mem with rfl|rest
      · exact ⟨xs,.head _,head⟩
      obtain ⟨zs,hz,hx⟩ := ih inside rest
      exact ⟨zs,.tail _ hz,hx⟩

private theorem restrict_links {r t : Route} {fs}
    (ok : familyRoute fs r = true) (chosen : t ∈ r.choices)
    : familyRoute fs t = true := by
  obtain ⟨xs,h,rfl⟩ := List.mem_map.mp chosen
  have sub : ∀ x ∈ xs, x ∈ r.links := by
    intro x mem
    obtain ⟨cs,member,one⟩ := selected h mem
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp member
    exact (List.mem_filter.mp one).1
  simp only [familyRoute,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true] at ok ⊢
  refine ⟨?_,?_⟩
  · rintro ⟨dst,d⟩ mem
    have valid := ok.1 (dst,d) mem
    cases d <;> try exact valid
    simp only [Bool.and_eq_true,List.all_eq_true] at valid ⊢
    exact ⟨⟨valid.1.1,fun x hx => valid.1.2 x (sub x hx)⟩,valid.2⟩
  rcases ok.2 with empty|links
  · exact .inl empty
  refine .inr ?_
  rintro ⟨s,d⟩ mem
  obtain ⟨types,mode⟩ := links (s,d) (sub _ mem)
  exact ⟨types,mode.imp_right fun h => ⟨h.1,fun x hx => h.2 x (sub x hx)⟩⟩

private def Guards (fs : Families) (src : Source) :=
  ∀ b rs, src.routes b = some rs → ∀ n r, (n,r) ∈ rs → familyRoute fs r = true

private theorem distinguish {fs src} (ok : Guards fs src) (count : Nat)
    : Guards fs (src.distinguish count) := by
  intro b rs found n r h
  simp only [Source.distinguish,Source.branch,Source.selections] at found
  split at found
  · cases found; contradiction
  obtain ⟨_,projected,atIndex⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨raw,get,rfl⟩ := Option.map_eq_some_iff.mp projected
  obtain ⟨cs,member,one⟩ := selected (List.mem_iff_getElem?.mpr ⟨_,atIndex⟩) h
  obtain ⟨⟨k,t⟩,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨u,chosen,eq⟩ := List.mem_map.mp one
  cases eq
  exact restrict_links (ok _ _ get _ _ mem) chosen

private theorem guarded {c : Rust.MIR.Crate} {i mir normalized fs} (e : BorrowEvidence)
    (get : c[i]? = some mir)
    (table : routeInput mir e.info.indices e.info.callReborrows = some (normalized,fs))
    : Guards fs (e.project c i).metadata := by
  let attrs := borrowSource c i e.permissions e.outlives e.info none
  have raw : Guards fs attrs := by
    intro b rs h
    change c[i]?.bind (fun m => routesAt m e.info b) = some rs at h
    rw [get] at h
    obtain ⟨_,_,eq,good⟩ := projected_families mir e.info b rs h
    cases Option.some.inj (table.symm.trans eq)
    exact good
  have flags (n) : Guards fs (Flags.split n attrs) :=
    fun _ _ h => raw _ _ h
  cases eh : e.distinguishOrigins <;> cases ef : e.flags.isEmpty <;>
    simp only [BorrowEvidence.project,eh,ef,get,Bool.false_eq_true,ite_false,ite_true]
  all_goals first | exact raw | exact flags _ | apply distinguish; first | exact raw | exact flags _

private theorem position {r : Route} {xs : List Step} (h : .route r ∈ xs) (offset : Nat)
    : ∃ n, (n,r) ∈ routing xs offset := by
  induction xs generalizing offset with
  | nil => contradiction
  | cons x xs ih =>
      rcases List.mem_cons.mp h with rfl|tail
      · exact ⟨offset,.head _⟩
      obtain ⟨n,mem⟩ := ih tail (offset + x.source.length)
      exact ⟨n,by cases x <;> first | exact mem | exact .tail _ mem⟩

private theorem path_guard {src f g fs r}
    (ok : Matches src f g) (guarded : Guards fs src) {ys}
    (path : PrefixOf g 0 ys) (mem : .route r ∈ ys)
    : familyRoute fs r = true := by
  obtain ⟨live,start,closed⟩ := ok
  suffices ∀ j xs, PrefixOf g j xs → live j → Step.route r ∈ xs → familyRoute fs r = true from
    this 0 ys path start mem
  intro j xs walk
  induction walk with
  | stop row front =>
      intro here h
      obtain ⟨_,_,get,_,_,_,_,table,_⟩ := closed _ here
      cases Option.some.inj (get.symm.trans row)
      obtain ⟨k,hk⟩ := position (front.subset h) 0
      exact guarded _ _ table k _ hk
  | edge row edge _ ih =>
      intro here h
      obtain ⟨_,_,get,_,edges,_,_,table,_⟩ := closed _ here
      cases Option.some.inj (get.symm.trans row)
      rcases List.mem_append.mp h with now|later
      · obtain ⟨k,hk⟩ := position now 0
        exact guarded _ _ table k _ hk
      exact ih (edges _ edge) later

/-- Every actual family move on every checked prefix preserves its
    members, including on specialized paths and after origin selection.
    The traversal prefix and route come from the same checked graph. -/
theorem checked_family_move
    : ∀ (c : MIR.Crate) i mir normalized fs (e : BorrowEvidence) f g,
        c[i]? = some mir
        → routeInput mir e.info.indices e.info.callReborrows = some (normalized,fs)
        → let src := e.source c i (some f)
          Checks src f g
          → ∀ before r s d ty,
              PrefixOf g 0 (before ++ [.route r])
              → fs.lookup s = some ty
              → (s,d) ∈ r.links
              → r.dest.2.head? ≠ some .behind
              → let env := before.foldl Borrow.Flow.update (Borrow.Flow.initial src f)
                let next := Borrow.Flow.update env (.route r)
                fs.lookup d = some ty
                ∧ (∀ p leaf, Family.Owns next d p leaf ↔ Family.Owns env s p leaf)
                ∧ (¬ Under r.dest s → next.lookup s = none) := by
  intro c i mir normalized fs e f g get table src ok before r s d ty path family link direct env next
  have safe : Guards fs src := guarded e get table
  have valid := path_guard (r := r) ok.1.1 safe path (by simp)
  have can : CanRoute src env r := ((follows_append _ _ _ _ _).mp (ok.1.2 _ path)).2.valid
  exact ⟨(family_link fs r s d ty valid family link).1,
    family_move fs r s d ty src env valid family link can direct⟩

end Rust.Borrow.Flow
