-- Local: Proofs about ordered Rust borrow safety and Rattle MIR.
module

public import Rust.Correctness.Function
public import Rust.Proofs.Join
public import Rust.Proofs.Places
public import Rust.Proofs.Transfers
public import Rust.Proofs.References

@[expose] public section
namespace Rust.Borrow.Flow
open Places Rust.Correctness Rust.Transfers
open Rattle.Language (Function local_types)

variable {src : Source} {f : Function} {g : Graph Step}

theorem Matches.complete (h : Matches src f g) : CompleteBlocks g := by
  obtain ⟨live,start,closed⟩ := h
  refine ⟨live,start,?_⟩
  intro i hi
  obtain ⟨xs,next,found,_,edges,_⟩ := closed i hi
  exact ⟨xs,next,found,edges⟩

theorem checks_iff
    : Checks src f g
      ↔ Coherent src f g ∧ Covered (some f) (projection f g) src.permissions := by
  constructor
  · rintro ⟨coherent,all⟩
    obtain ⟨_,start,closed⟩ := coherent.1.complete
    obtain ⟨xs,_,get,_⟩ := closed 0 start
    refine ⟨coherent,f,rfl,fun i hi => ⟨⟨_,rfl,xs,.stop get (List.prefix_refl _),rfl⟩,?_⟩⟩
    rintro _ ⟨_,ys,path,rfl⟩
    exact all ys path i hi
  · rintro ⟨coherent,f',eq,cov⟩
    cases eq
    exact ⟨coherent,fun xs path i hi => (cov i hi).2 _ ⟨rfl,xs,path,rfl⟩⟩

theorem function_characterization : FunctionCharacterization := by
  intro src f
  apply exists_congr
  intro g
  rw [checks_iff,coverage_characterization]
  simp

theorem field_expiry : FieldExpiry := by
  intro src env i k o h mem exclusive
  rintro ⟨w,_,found,ready,_⟩
  simp only [expire,h,Option.map_some,ite_eq_left mem,Option.some.injEq] at found
  subst w
  exact Bool.false_ne_true ready.1

theorem field_issue : FieldIssue := by
  intro env a head tail dest next
  have found : next.lookup dest = some (originOf env a) := by
    simp [next,dest,update,issue]
  refine ⟨found,by simp [next,dest,update,issue],?_,?_⟩
  · intro s diff
    simp only [under,dest] at diff
    have miss : ¬ (s.1 = a.child ∧ head :: tail <+: s.2) :=
      fun h => diff ⟨h.1.symm,h.2⟩
    simp only [next,update,issue,ite_eq_right miss,and_self]
  · intro src
    exact field_expiry src next dest a.key _ found (.head _)

theorem pending_loan : PendingLoan := by
  rintro src env a s o pending found depends exclusive ⟨v,_,look,ready,_⟩
  cases Option.some.inj (found.symm.trans look)
  obtain ⟨_,bad⟩ := ready.2 a.key depends
  exact Bool.false_ne_true (congrArg Active.reserved (Option.some.inj (bad.symm.trans pending)))

theorem consumed {env : Environment} {s t : Slot} (h : under s t) (exclusive : Bool)
    : ¬ ViaSlot src (consume env s) t exclusive := by
  rintro ⟨_,_,found,_⟩
  simp [consume,h] at found

theorem expiry : Expiry :=
  fun src env i => field_expiry src env (i,[])

theorem follows_append (src : Source) (f : Function) (env : Environment)
    (xs ys : List Step)
    : Follows src f env (xs ++ ys)
      ↔ Follows src f env xs ∧ Follows src f (xs.foldl update env) ys := by
  induction xs generalizing env with
  | nil => simp [Follows]
  | cons a xs ih => simp only [List.cons_append,Follows,ih,List.foldl_cons,and_assoc]

theorem returned_origin : ReturnedOrigin := by
  intro src f g xs checks path p m slot env kind
  have last := ((follows_append _ _ _ _ _).mp (checks.1.2 _ path)).2.1.2 p m kind
  split at last
  · rename_i absent
    exact .inl ⟨(Bool.and_eq_true_iff.mp absent).1,(Bool.and_eq_true_iff.mp absent).2,last⟩
  · exact .inr last

theorem static_summary : StaticSummary := by
  intro src f g p checks noInput kind required xs path
  rcases returned_origin _ _ _ _ checks path p false kind with
    absent | ⟨o,root,found,ready,origin,bound,allowed,_⟩
  · exact Bool.noConfusion (required.symm.trans absent.1)
  cases root with
  | input s => exact (noInput s.1 bound allowed).elim
  | static => exact ⟨o,found,ready,origin⟩

theorem deref_chain : DerefChain := by
  intro src env i pre post exclusive
  suffices ∀ base, through src env i exclusive base (pre ++ .behind :: post) →
      ViaSlot src env (i,base ++ pre) exclusive by
    simpa using this []
  induction pre with
  | nil => intro base h; simpa using h.1
  | cons side rest ih =>
      intro base h
      have eq : (base ++ [side]) ++ rest = base ++ side :: rest :=
        List.append_assoc base [side] rest
      rw [← eq]
      apply ih
      cases side with
      | left | right => exact h
      | behind => exact h.2

-- In the absence of a static transfer, no operation can create a
-- static root, including reborrows through a chain of live parents.
private def NoStatic (env : Environment) :=
  ∀ s o, env.lookup s = some o → o.root ≠ some .static

private theorem no_static_issue {env : Environment} (h : NoStatic env) (a : Loan)
    (b : Bool) (dest : Path)
    : NoStatic (issue env a b dest) := by
  have inherited : ∀ i pre path, ∀ o ∈ parents env i pre path, o.root ≠ some .static := by
    intro i pre path
    induction path generalizing pre with
    | nil => simp [parents]
    | cons side path ih =>
        cases side with
        | left | right => exact ih _
        | behind =>
            intro o mem
            simp only [parents,List.mem_append,Option.mem_toList] at mem
            exact mem.elim (h _ _) (ih _ o)
  intro s o eq
  simp only [issue] at eq
  split at eq
  · split at eq
    · cases eq
      unfold originOf
      simp only
      cases last : (parents env a.owner [] a.path).getLast? with
      | none => simp
      | some v => exact inherited _ _ _ v (List.mem_of_getLast? last)
    · exact h _ _ eq
    · contradiction
  · exact h _ _ eq

private theorem no_static_steps {k : Nat} (xs : List Step) (env : Environment)
    (h : NoStatic env) (plain : ∀ n r, (n,r) ∈ routing xs k → r.statics = [])
    : NoStatic (xs.foldl update env) := by
  induction xs generalizing env k with
  | nil => exact h
  | cons e xs ih =>
      have tail : ∀ n r, (n,r) ∈ routing xs (k + e.source.length) → r.statics = [] := by
        intro n r mem
        apply plain n
        cases e with
        | route => exact .tail _ mem
        | _ => exact mem
      apply ih _ _ tail
      cases e with
      | borrow a | reserve a | borrowField a _ _ => exact no_static_issue h a _ _
      | read i p move =>
          cases move
          · exact h
          intro s o eq
          simp only [update,consume] at eq
          split at eq
          · contradiction
          · exact h _ _ eq
      | finish i key =>
          intro s o eq
          obtain ⟨v,look,rfl⟩ := Option.map_eq_some_iff.mp eq
          split <;> exact h s v look
      | route r =>
          have empty := plain k r (.head _)
          intro s o eq
          change (route env r).lookup (view env r.dest s) = some o at eq
          simp only [route,empty,List.not_mem_nil,↓reduceIte] at eq
          split at eq
          · exact h _ _ eq
          · split at eq
            · contradiction
            · split at eq
              · contradiction
              · exact h _ _ eq
      | _ => exact h

theorem component_lifetime : ComponentLifetime := by
  rintro src f ⟨g,⟨⟨reachable,start,rows⟩,flow⟩,_⟩ path p m ref required
  have contains : src.contains f.parameters.length [] := by
    cases p with
    | nil =>
        change src.reference _ = _ at ref
        simp [Source.contains,ref]
    | cons a p =>
        change (src.fields _).lookup _ = _ at ref
        unfold Source.contains
        rw [Bool.or_eq_true]
        right
        cases h : src.fields f.parameters.length with
        | nil => rw [h] at ref; contradiction
        | cons => rfl
  have init : NoStatic (initial src f) := by
    intro slot o eq
    simp only [initial] at eq
    split at eq
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp eq
      simp
    · contradiction
  have nextEnv {b prior xs} {env : Environment}
      (reach : Reaches (src.accesses f) b prior)
      (table : src.routes b = some (routing xs 0))
      (seen : NoStatic env ∨ StaticRoute src f) :
      NoStatic (xs.foldl update env) ∨ StaticRoute src f := by
    by_cases found : StaticRoute src f
    · exact .inr found
    exact .inl (no_static_steps xs env (seen.resolve_right found) (k := 0)
      fun n r mem => Classical.byContradiction fun bad =>
        found ⟨b,prior,_,n,r,reach,table,mem,bad⟩)
  suffices ∀ i, Returns (src.accesses f) src.returnsAt i → reachable i →
      ∀ prior, Reaches (src.accesses f) i prior →
      ∀ env, (NoStatic env ∨ StaticRoute src f) →
        (∀ xs, PrefixOf g i xs → Follows src f env xs) → LifetimeBound src f p m from
    this 0 path start [] .entry _ (.inl init) flow
  intro i returns
  induction returns with
  | here found normal =>
      intro atBlock prior reach env seen ok
      obtain ⟨xs,next,get,raw,_,_,_,table,last⟩ := rows _ atBlock
      rw [found] at raw
      cases raw
      obtain ⟨before,eq⟩ := List.getLast?_eq_some_iff.mp (last ⟨rfl,normal⟩ contains)
      have full := ok _ (.stop get (List.prefix_refl _))
      have after := nextEnv reach table seen
      rw [eq,List.foldl_append] at after
      rw [eq,follows_append] at full
      have esc := full.2.1.2 p m ref
      simp only [required,Bool.false_and,Bool.false_eq_true,ite_false] at esc
      obtain ⟨o,root,look,_,source,bound,allowed,fit⟩ := esc
      cases root with
      | input slot => exact .inl ⟨slot,bound,allowed,fit⟩
      | static =>
          exact .inr ⟨Option.some.inj (ref.symm.trans allowed),
            after.resolve_left (fun h => h _ _ look source)⟩
  | next found step _ ih =>
      intro atBlock prior reach env seen ok
      obtain ⟨xs,next,get,raw,edges,_,_,table,_⟩ := rows _ atBlock
      rw [found] at raw
      cases raw
      exact ih (edges _ step) _ (.edge reach found step) _ (nextEnv reach table seen) fun ys h =>
        ((follows_append _ _ _ _ _).mp (ok _ (.edge get step h))).2

theorem result_lifetime : ResultLifetime := by
  intro src f safe path ref
  obtain ⟨m,h⟩ := Option.isSome_iff_exists.mp ref
  rcases component_lifetime src f safe path [] m h (by simp [Source.conditional]) with
    ⟨root,bound,allowed,_⟩ | ⟨rfl,seen⟩
  · exact .inl ⟨root.1,bound,allowed⟩
  · exact .inr ⟨h,seen⟩

theorem no_input_reference : NoInputReference := by
  intro src f arity path ref safe
  have h := result_lifetime src f safe path (by rw [arity]; exact ref)
  rw [arity] at h
  exact h.resolve_left fun ⟨i,lt,_⟩ => Nat.not_lt_zero i lt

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

theorem reachable_route : ReachableRoute := by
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

theorem entry_route : EntryRoute := by
  intro src f safe routes get n r h
  obtain ⟨_,_,_,_,_,_,allowed⟩ := reachable_route src f safe 0 [] .entry routes get n r h
  exact ⟨_,allowed⟩

theorem copies_preserve_origins : CopiesPreserveOrigins := by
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
          have bad := all (r.dest.1,⟨r.dest.2,.write⟩)
            (List.mem_append_left _ (List.mem_append_right _ (.head _)))
          contradiction
      | _ =>
          have bad := all _ (.head _)
          contradiction

theorem first_route : FirstRoute := by
  intro src f safe routes get r mem
  obtain ⟨_,_,steps,_,order,ok,allowed⟩ :=
    reachable_route src f safe 0 [] .entry routes get 0 r mem
  rw [copies_preserve_origins src f steps ok (by simp [order])] at allowed
  exact allowed

theorem store_writeback : StoreWriteback := by
  intro env r j p behind sub owner key next
  have full : p.isEmpty = false := by
    cases p with
    | nil => simp at sub; rw [sub] at behind; contradiction
    | cons => rfl
  have selected : view env r.dest (j,p) = (r.dest.1,p) := by
    by_cases same : j = r.dest.1
    · simp [view,same]
    · simp [view,same,full,behind,sub,owner]
  have direct : view env r.dest (r.dest.1,p) = (r.dest.1,p) := by simp [view]
  simp only [next,expire,update,writeThrough,selected,direct,and_self]

theorem store_lifetime : StoreLifetime := by
  rintro src env r ⟨_,dest,_,_,links,_⟩ behind refs s d link present
  obtain ⟨named,o,lookup,keys⟩ := ((dest.resolve_left (fun h => h behind)).2 refs).2 s d link present
  obtain ⟨b,region⟩ := Option.isSome_iff_exists.mp named
  have linked := (links s d link).2.2
  rw [present,ite_eq_right (by decide : ¬ false = true)] at linked
  obtain ⟨v,_,get,_,_,_,bound,_⟩ := linked
  cases Option.some.inj (lookup.symm.trans get)
  rw [region] at bound
  refine ⟨_,b,lookup,keys,region,?_⟩
  cases eq : o.root with
  | none => rw [eq] at bound; exact False.elim bound
  | some root =>
      cases root with
      | static => exact .inl rfl
      | input slot =>
          rw [eq] at bound
          obtain ⟨a,name,outlives⟩ := bound
          exact .inr ⟨slot,a,rfl,name,outlives⟩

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

theorem alternative_escape : AlternativeEscape := by
  rintro src f env r ok s d link ⟨o,root,get,ready,parent,bound,allowed,region⟩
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
  obtain ⟨v',_,get',valid,_,_,fits,_⟩ := checked
  cases Option.some.inj (source.symm.trans get')
  rw [origin] at fits
  refine ⟨_,_,source,valid,origin,?_,?_,fits⟩
  · cases other <;> cases root <;> simp [Root.parameter] at localEq
    · simpa only [Root.inScope,localEq] using bound
    · trivial
  · cases other <;> cases root <;> simp [Root.parameter] at localEq
    · simpa only [Root.mayReturn,localEq] using allowed
    · exact allowed

def single (xs : List Step) : Graph Step
  | 0 => some (xs,[])
  | _ + 1 => none

theorem linear_checks {xs : List Step}
    (matchesGraph : Matches src f g)
    (flow : Follows src f (initial src f) xs)
    (access
      : ∀ i,
          i < (local_types f).length
          → AcceptsFrom (src.permissions i) (decide (i < f.parameters.length))
              (Uses xs i))
    (pref : ∀ ys, PrefixOf g 0 ys → ys <+: xs)
    : Checks src f g := by
  refine ⟨⟨matchesGraph,?_⟩,?_⟩
  · intro ys path
    obtain ⟨zs,rfl⟩ := pref ys path
    exact ((follows_append _ _ _ _ _).mp flow).1
  · intro ys path i hi
    obtain ⟨zs,rfl⟩ := pref ys path
    have eq : Uses (ys ++ zs) i = Uses ys i ++ Uses zs i := by
      simp [Uses,onLocal]
    have ok := access i hi
    rw [eq] at ok
    generalize decide (i < f.parameters.length) = b at ok ⊢
    cases b
    · exact ((check_append _ none _ _).mp ok).1
    · exact ((check_append _ (some (fun _ => available)) _ _).mp ok).1

theorem single_checks {xs : List Step}
    (matchesGraph : Matches src f (single xs))
    (flow : Follows src f (initial src f) xs)
    (access
      : ∀ i,
          i < (local_types f).length
          → AcceptsFrom (src.permissions i) (decide (i < f.parameters.length))
              (Uses xs i))
    : Checks src f (single xs) := by
  have pref : ∀ ys, PrefixOf (single xs) 0 ys → ys <+: xs := by
    intro ys path
    cases path with
    | stop get sub => cases get; exact sub
    | edge get mem => cases get; contradiction
  exact linear_checks matchesGraph flow access pref

theorem can_promote (src : Source) (env : Environment) (i : Nat)
    (kind : src.reference i = some false) (fields : src.fields i = [])
    : CanRoute src env (Route.promote i) := by
  refine ⟨
    by simp [Route.promote],
    .inl (by simp [Route.promote]),
    .inl (by simp [Route.promote]),?_,
    by simp [Route.promote],?_,
    by simp [Route.promote]
  ⟩
  · intro item mem
    simp [Source.components,kind,fields,Route.promote,under] at mem
    subst item
    simp [Route.promote]
  · intro slot mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨⟨rfl,List.prefix_refl _⟩,kind,List.not_mem_nil,List.not_mem_nil⟩

theorem static_return : StaticReturn := by
  intro src f arity bound kind fields events routes
  let xs : List Step := [.route (Route.promote 0),.giveBack 0]
  refine ⟨single xs,single_checks ?_ ?_ ?_⟩
  · refine ⟨fun i => i = 0,rfl,?_⟩
    rintro _ rfl
    refine ⟨xs,[],rfl,events,by simp,?_,by simp [xs],routes,fun _ _ => by rw [arity]; rfl⟩
    intro i u mem
    simp [xs,Step.events,Route.events,Route.promote] at mem
    rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact bound
  · refine ⟨can_promote _ _ _ kind fields,⟨arity.symm,?_⟩,trivial⟩
    intro p m ref
    cases p
    case cons => simp [Source.kind,fields] at ref
    have shared : src.kind (0,[]) = some false := kind
    have present : src.conditional (0,[]) (0,[]) = false := by simp [Source.conditional]
    simp only [present,Bool.false_and,Bool.false_eq_true,ite_false]
    refine ⟨⟨some .static,[],true⟩,.static,rfl,⟨rfl,by simp⟩,rfl,trivial,shared,?_⟩
    cases src.regions.region (0,[]) <;> trivial
  · intro i _
    rw [arity]
    cases i with
    | zero => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | succ => trivial

private theorem erase (xs : List Step) (i : Rattle.Language.Local)
    : (Uses xs i).filter actual = onLocal i (xs.flatMap Step.source) := by
  have commute (ys : List Event)
      : (onLocal i ys).filter actual = onLocal i (ys.filter fun e => actual e.2) := by
    induction ys with
    | nil => rfl
    | cons e es ih =>
        unfold onLocal at *
        cases h : e.1 == i <;> cases a : actual e.2 <;>
          simp only [List.filter_cons,h,a,Bool.false_eq_true,↓reduceIte,List.map_cons,ih]
  rw [Uses,commute]
  apply congrArg (onLocal i)
  induction xs with
  | nil => rfl
  | cons e xs ih =>
      rw [List.flatMap_cons,List.flatMap_cons,List.filter_append,ih]
      apply congrArg (· ++ _)
      cases e with
      | borrow a | borrowField a _ _ | activate a =>
          cases h : a.mutable
          <;> simp [Step.events,Step.source,Loan.issue,Loan.finish,Loan.bindChild,h,
                release,actual]
      | read _ _ move => cases move <;> rfl
      | route r =>
          apply List.filter_eq_self.mpr
          intro item h
          simp only [Step.events,Route.events,List.mem_append,List.mem_map,
            List.mem_singleton] at h
          rcases h with ⟨a,_,rfl⟩ | rfl
          · cases a with
            | mk slot move => cases move <;> rfl
          · rfl
      | _ => rfl

theorem lift_walk {live : Nat → Prop}
    (rows
      : ∀ b,
          live b
          → ∃ xs next,
              g b = some (xs,next)
              ∧ src.accesses f b = some (xs.flatMap Step.source,next)
              ∧ ∀ j ∈ next, live j)
    {b raw} (path : Walk (src.accesses f) b raw) (atBlock : live b)
    : ∃ xs, PrefixOf g b xs ∧ xs.flatMap Step.source = raw := by
  induction path with
  | stop found =>
      obtain ⟨xs,next,h,e,_⟩ := rows _ atBlock
      rw [found] at e
      cases e
      exact ⟨xs,.stop h (List.prefix_refl _),rfl⟩
  | edge found step _ ih =>
      obtain ⟨xs,next,h,e,closed⟩ := rows _ atBlock
      rw [found] at e
      cases e
      obtain ⟨ys,follow,rfl⟩ := ih (closed _ step)
      exact ⟨xs ++ ys,.edge h step follow,List.flatMap_append⟩

theorem same_first (ready : Bool) (xs : List Use)
    : (fromEntry ready (xs.filter actual)).isSome = (fromEntry ready xs).isSome := by
  cases ready with
  | true => rfl
  | false =>
      induction xs with
      | nil => rfl
      | cons u xs ih =>
          obtain ⟨path,action⟩ := u
          cases action <;> cases path <;> first | rfl | exact ih

private theorem projected {traces : Traces} {i : Nat} (source : SourcePath src f traces)
    (safe : Rust.BorrowSafe src f) (hi : i < (local_types f).length)
    : ∃ xs,
        AcceptsFrom (src.permissions i) (decide (i < f.parameters.length)) xs
        ∧ xs.filter actual = traces i := by
  obtain ⟨raw,path,project⟩ := source
  obtain ⟨g,checks⟩ := safe
  obtain ⟨live,start,closed⟩ := checks.1.1
  have rows : ∀ b, live b → ∃ xs next, g b = some (xs,next)
      ∧ src.accesses f b = some (xs.flatMap Step.source,next) ∧ ∀ j ∈ next, live j := by
    intro b hb
    obtain ⟨xs,next,h,e,edges,_⟩ := closed b hb
    exact ⟨xs,next,h,e,edges⟩
  obtain ⟨xs,walk,rfl⟩ := lift_walk rows path start
  exact ⟨Uses xs i,checks.2 xs walk i hi,(erase xs i).trans (project i hi)⟩

private theorem next_after_move {p : Path → Permissions} {s : State} {xs : List Use}
    {u post} (dead : (s []).initialized = false) (ok : Places.Accepts p s xs)
    (eq : xs.filter actual = u :: post)
    : u = ⟨[],.write⟩ := by
  induction xs generalizing s with
  | nil => contradiction
  | cons a xs ih =>
      obtain ⟨path,action⟩ := a
      simp only [List.filter_cons] at eq
      split at eq
      · obtain ⟨rfl,_⟩ := List.cons.inj eq
        have allowed := ok.2.1
        have root : path = [] := by
          apply Classical.byContradiction
          intro ne
          cases action
          case endLoan => contradiction
          all_goals exact Bool.noConfusion (dead.symm.trans (allowed.1 [] (by simp) (Ne.symm ne)).1)
        subst path
        cases action
        case endLoan => contradiction
        case write => rfl
        all_goals exact Bool.noConfusion (dead.symm.trans (allowed.2 []).1)
      · cases action <;> try contradiction
        case endLoan k _ => exact ih (s := advance s ⟨path,.endLoan k⟩) dead ok.2.2 eq

private theorem moved_next {p : Path → Permissions} {s : Option State} {xs pre : List Use}
    {u post} (ok : checkAt p s xs)
    (eq : xs.filter actual = pre ++ ⟨[],.move⟩ :: u :: post)
    : u = ⟨[],.write⟩ := by
  induction xs generalizing s pre with
  | nil => simp at eq
  | cons a xs ih =>
      have tail := ((check_append p s [a] xs).mp ok).2
      simp only [List.filter_cons] at eq
      split at eq
      · cases pre with
        | cons b pre => exact ih tail (List.cons.inj eq).2
        | nil =>
            obtain ⟨rfl,rest⟩ := List.cons.inj eq
            cases s with
            | none => exact False.elim ok
            | some s =>
                exact next_after_move (s := advance s ⟨[],.move⟩) rfl tail rest
      · exact ih tail eq

theorem after_move : AfterMove := by
  intro src f traces source safe i hi pre u post eq
  obtain ⟨xs,ok,project⟩ := projected source safe hi
  apply moved_next (p := src.permissions i) (s := atEntry (decide (i < f.parameters.length)))
    _ (project.trans eq)
  cases h : decide (i < f.parameters.length) <;> rw [h] at ok <;> exact ok

theorem function_initialization : FunctionInitialization := by
  intro src f traces source safe i hi
  obtain ⟨xs,ok,project⟩ := projected source safe hi
  rw [← project,same_first]
  unfold AcceptsFrom at ok
  cases h : fromEntry _ _ with
  | none => rw [h] at ok; exact False.elim ok
  | some => rfl

theorem function_safety {D : Rattle.Language.Declarations}
    {R : Rattle.Assertions.Resources} {S : Rattle.Typing.Setting R}
    {Z : Rattle.Checker.Scene D S} {laws : Rattle.Checker.HolderLaws Z}
    {s around goal traces}
    : FunctionSafety laws s around goal f traces src := by
  intro entry body path safe
  apply safe_of_initialized entry body
  rw [Initialized,entry.locals]
  exact function_initialization _ _ _ path safe

open Rattle.Triples.State Rattle.Ownership
theorem function_reference_safety {C : Type} {D : Rattle.Language.Declarations}
    {interpret : C → Pred C} {m : RunClaims} {contracts : Contracts C}
    {Z : Rattle.Checker.Scene D (Stored.setting interpret D m contracts)}
    {laws : Rattle.Checker.HolderLaws Z} {s around goal traces i P}
    : FunctionReferenceSafety laws s around goal f traces src i P := by
  intro entry param ty ref body path safe
  apply References.initialized_safety entry param ty ref body
  rw [entry.locals]
  exact function_initialization _ _ _ path safe

end Rust.Borrow.Flow
