-- Local: Loan expiry, reference origins and lifetime bounds at return and tail calls.
module

public import Rust.BorrowSafety.Analysis.Paths
public import Rust.Proofs.BorrowSafety.Function

@[expose] public section
namespace Rust.Borrow.Flow
open Places
open Rattle.Language (Function local_types)

variable {src : Source} {f : Function} {g : Graph Step}

theorem field_expiry
    : ∀ src (env : Environment) slot k o,
        env.lookup slot = some o
        → k ∈ o.keys
        → ∀ exclusive, ¬ ViaSlot src (expire env k) slot exclusive := by
  intro src env i k o h mem exclusive
  rintro ⟨w,_,found,ready,_⟩
  simp only [expire,h,Option.map_some,ite_eq_left mem,Option.some.injEq] at found
  subst w
  exact Bool.false_ne_true ready.1

/-- A fresh loan bound into a field has precisely the owner's
    dependencies. A disjoint sibling retains its origin and presence. -/
theorem field_issue
    : ∀ (env : Environment) (a : Loan) head tail,
        let dest := (a.child,head :: tail)
        let next := Borrow.Flow.update env (.borrowField a head tail)
        next.lookup dest = some (originOf env a)
        ∧ next.absent dest = false
        ∧ (∀ s,
            ¬ Under dest s → next.lookup s = env.lookup s ∧ next.absent s = env.absent s)
        ∧ ∀ src exclusive, ¬ ViaSlot src (expire next a.key) dest exclusive := by
  intro env a head tail dest next
  have found : next.lookup dest = some (originOf env a) := by
    simp [next,dest,update,issue]
  refine ⟨found,by simp [next,dest,update,issue],?_,?_⟩
  · intro s diff
    simp only [Under,dest] at diff
    have miss : ¬ (s.1 = a.child ∧ head :: tail <+: s.2) :=
      fun h => diff ⟨h.1.symm,h.2⟩
    simp only [next,update,issue,ite_eq_right miss,and_self]
  · intro src
    exact field_expiry src next dest a.key _ found (.head _)

/-- A reserved borrow cannot be used via any alias carrying its key. -/
theorem pending_loan
    : ∀ src (env : Environment) (a : Loan) s o,
        env.active a.key = some ⟨a,true⟩
        → env.lookup s = some o
        → a.key ∈ o.keys
        → ∀ exclusive, ¬ ViaSlot src env s exclusive := by
  rintro src env a s o pending found depends exclusive ⟨v,_,look,ready,_⟩
  cases Option.some.inj (found.symm.trans look)
  obtain ⟨_,bad⟩ := ready.2 a.key depends
  exact Bool.false_ne_true (congrArg Active.reserved (Option.some.inj (bad.symm.trans pending)))

theorem consumed {env : Environment} {s t : Slot} (h : Under s t) (exclusive : Bool)
    : ¬ ViaSlot src (consume env s) t exclusive := by
  rintro ⟨_,_,found,_⟩
  simp [consume,h] at found

/-- Expiring a loan invalidates all aliases that depend on it. The check
    also applies to descendants that do not refer to the owner directly. -/
theorem expiry
    : ∀ src (env : Environment) i k o,
        env.origins i = some o
        → k ∈ o.keys
        → ∀ exclusive, ¬ Via src (expire env k) i exclusive :=
  fun src env i => field_expiry src env (i,[])

/-- All present reference components passed to a tail call must
    already have a live origin outside the caller's stack frame.
    This also holds for arguments that have no link to the result. -/
theorem tail_argument
    : ∀ src f g xs r slot,
        Checks src f g
        → PrefixOf g 0 (xs ++ [.route r])
        → (slot,Requirement.outsideFrame) ∈ r.requires
        → let env := xs.foldl Borrow.Flow.update (Borrow.Flow.initial src f)
          ∀ o, env.lookup slot = some o → Ready env o ∧ ∃ root, o.root = some root := by
  intro src f g xs r slot checks path required env o found
  have ok : CanRoute src env r := ((follows_append _ _ _ _ _).mp (checks.1.2 _ path)).2.1
  rcases (ok.2.2.2.2.2.2 slot .outsideFrame required).2 with
    ⟨_,absent⟩ | ⟨w,root,look,ready,external⟩
  · cases absent.symm.trans found
  · cases Option.some.inj (look.symm.trans found)
    exact ⟨ready,root,external⟩

/-- On each returning path, a reference component is either absent
    in this variant or has a live external origin that may escape. -/
theorem returned_origin
    : ∀ src f g xs,
        Checks src f g
        → PrefixOf g 0 (xs ++ [.giveBack f.parameters.length])
        → ∀ p m,
            let slot := (f.parameters.length,p)
            let env := xs.foldl Borrow.Flow.update (Borrow.Flow.initial src f)
            src.kind slot = some m
            → (src.conditional (slot.1,[]) slot = true
                ∧ env.absent slot = true
                ∧ env.lookup slot = none)
              ∨ Escapes src f env slot := by
  intro src f g xs checks path p m slot env kind
  have last := ((follows_append _ _ _ _ _).mp (checks.1.2 _ path)).2.1.2 p m kind
  split at last
  · rename_i absent
    exact .inl ⟨(Bool.and_eq_true_iff.mp absent).1,(Bool.and_eq_true_iff.mp absent).2,last⟩
  · exact .inr last

/-- A shared result component with no permitted input lifetime has
    a static origin on every return. Inactive payloads are excluded. -/
theorem static_summary
    : ∀ src f g p,
        Checks src f g
        → (∀ i, i < f.parameters.length → ¬ src.outlivesResult i)
        → src.kind (f.parameters.length,p) = some false
        → src.conditional (f.parameters.length,[]) (f.parameters.length,p) = false
        → ReturnsStatic src f g p := by
  intro src f g p checks noInput kind required xs path
  rcases returned_origin _ _ _ _ checks path p false kind with
    absent | ⟨o,root,found,ready,origin,bound,allowed,_⟩
  · exact Bool.noConfusion (required.symm.trans absent.1)
  cases root with
  | input s => exact (noInput s.1 bound allowed).elim
  | static => exact ⟨o,found,ready,.inl origin⟩
  | fresh => exact ⟨o,found,ready,.inr origin⟩
  | thread => exact False.elim allowed

/-- A use behind any chain of references requires a live slot at
    every intervening dereference, with exclusivity for writes. -/
theorem deref_chain
    : ∀ src env i pre post exclusive,
        Through src env i exclusive [] (pre ++ .behind :: post)
        → ViaSlot src env (i,pre) exclusive := by
  intro src env i pre post exclusive
  suffices ∀ base, Through src env i exclusive base (pre ++ .behind :: post) →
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
private def NoStatic (m : Bool) (env : Environment) :=
  ∀ s o,
    env.lookup s = some o → o.root ≠ some .fresh ∧ (m = false → o.root ≠ some .static)

private theorem no_static_issue {m : Bool} {env : Environment} (h : NoStatic m env)
    (a : Loan) (b : Bool) (dest : Path)
    : NoStatic m (issue env a b dest) := by
  have inherited
      : ∀ i pre path,
          ∀ o ∈ parents env i pre path,
            o.root ≠ some .fresh ∧ (m = false → o.root ≠ some .static) := by
    intro i pre path
    intro o mem
    obtain ⟨s,_,found⟩ := List.mem_filterMap.mp mem
    exact h s o found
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

private theorem no_static_consume {m : Bool} {env : Environment} (h : NoStatic m env)
    (slot : Slot)
    : NoStatic m (consume env slot) := by
  intro s o eq
  simp only [consume] at eq
  split at eq
  · contradiction
  · exact h _ _ eq

private theorem no_static_steps {m : Bool} {k : Nat} (xs : List Step) (env : Environment)
    (h : NoStatic m env) (plain : ∀ n r, (n,r) ∈ routing xs k → r.lasting m = [])
    : NoStatic m (xs.foldl update env) := by
  induction xs generalizing env k with
  | nil => exact h
  | cons e xs ih =>
      have tail : ∀ n r, (n,r) ∈ routing xs (k + e.source.length) → r.lasting m = [] := by
        intro n r mem
        apply plain n
        cases e with
        | route => exact .tail _ mem
        | _ => exact mem
      apply ih _ _ tail
      cases e with
      | borrow a | reserve a | borrowField a _ _ => exact no_static_issue h a _ _
      | deinit i => exact no_static_consume h _
      | read i p move =>
          cases move
          · exact h
          · exact no_static_consume h _
      | finish i key =>
          intro s o eq
          obtain ⟨v,look,rfl⟩ := Option.map_eq_some_iff.mp eq
          split <;> exact h s v look
      | route r =>
          have empty := plain k r (.head _)
          intro s o eq
          change (writeThrough env r).lookup s = some o at eq
          simp only [writeThrough] at eq
          split at eq
          · exact h _ _ eq
          let slot := (if r.writesResult then view env r.dest else id) s
          change (route env r).lookup slot = some o at eq
          simp only [Route.lasting,List.append_eq_nil_iff] at empty
          simp only [route,empty.1,List.not_mem_nil,↓reduceIte] at eq
          cases found : r.links.find? (fun pair => pair.2 == slot) with
          | some pair => exact h _ _ (by simpa only [found] using eq)
          | none =>
              simp only [found] at eq
              by_cases result : r.underResult slot
              · rw [ite_eq_left result] at eq
                by_cases present : slot ∈ r.statics
                · rw [ite_eq_left present] at eq
                  cases eq
                  refine ⟨by simp,?_⟩
                  rintro rfl
                  have no : r.statics = [] := empty.2
                  rw [no] at present
                  contradiction
                · rw [ite_eq_right present] at eq
                  split at eq
                  · cases eq; simp
                  · contradiction
              · rw [ite_eq_right result] at eq
                split at eq
                · contradiction
                · exact h _ _ eq
      | _ => exact h

/-- Each unconditional reference in a returned product must independently satisfy
    its own lifetime, even when the fields have different sources. -/
theorem component_lifetime
    : ∀ src f,
        Rust.BorrowSafe src f
        → Returns (src.accesses f) src.returnsAt 0
        → ∀ p m,
            src.kind (f.parameters.length,p) = some m
            → src.conditional (f.parameters.length,[]) (f.parameters.length,p) = false
            → LifetimeBound src f p m := by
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
  have init : NoStatic m (initial src f) := by
    intro slot o eq
    simp only [initial,initialAt] at eq
    split at eq
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp eq
      simp
    · contradiction
  have nextEnv {b prior xs} {env : Environment}
      (reach : Reaches (src.accesses f) b prior)
      (table : src.routes b = some (routing xs 0))
      (seen : NoStatic m env ∨ StaticRoute src f m) :
      NoStatic m (xs.foldl update env) ∨ StaticRoute src f m := by
    by_cases found : StaticRoute src f m
    · exact .inr found
    exact .inl (no_static_steps xs env (seen.resolve_right found) (k := 0)
      fun n r mem => Classical.byContradiction fun bad =>
        found ⟨b,prior,_,n,r,reach,table,mem,bad⟩)
  suffices ∀ i, Returns (src.accesses f) src.returnsAt i → reachable i →
      ∀ prior, Reaches (src.accesses f) i prior →
      ∀ env, (NoStatic m env ∨ StaticRoute src f m) →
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
      | thread => exact False.elim allowed
      | input slot => exact .inl ⟨slot,bound,allowed,fit.primary⟩
      | static =>
          exact .inr (after.resolve_left (fun h =>
            (h _ _ look).2 (Option.some.inj (ref.symm.trans allowed)) source))
      | fresh => exact .inr (after.resolve_left (fun h => (h _ _ look).1 source))
  | next found step _ ih =>
      intro atBlock prior reach env seen ok
      obtain ⟨xs,next,get,raw,edges,_,_,table,_⟩ := rows _ atBlock
      rw [found] at raw
      cases raw
      exact ih (edges _ step) _ (.edge reach found step) _ (nextEnv reach table seen) fun ys h =>
        ((follows_append _ _ _ _ _).mp (ok _ (.edge get step h))).2

theorem result_lifetime
    : ∀ src f,
        Rust.BorrowSafe src f
        → Returns (src.accesses f) src.returnsAt 0
        → (src.reference f.parameters.length).isSome
        → (∃ root, root < f.parameters.length ∧ src.outlivesResult root)
          ∨ ∃ m, src.reference f.parameters.length = some m ∧ StaticRoute src f m := by
  intro src f safe path ref
  obtain ⟨m,h⟩ := Option.isSome_iff_exists.mp ref
  rcases component_lifetime src f safe path [] m h (by simp [Source.conditional]) with
    ⟨root,bound,allowed,_⟩ | seen
  · exact .inl ⟨root.1,bound,allowed⟩
  · exact .inr ⟨m,h,seen⟩

/-- Without input lifetimes, a mutable result requires a fresh source.
    A shared result can also come from an immutable promotion. -/
theorem no_input_reference
    : ∀ (src : Source) (f : Function),
        f.parameters.length = 0
        → Returns (src.accesses f) src.returnsAt 0
        → (src.reference 0).isSome
        → Rust.BorrowSafe src f
        → ∃ m, src.reference 0 = some m ∧ StaticRoute src f m := by
  intro src f arity path ref safe
  have h := result_lifetime src f safe path (by rw [arity]; exact ref)
  rw [arity] at h
  exact h.resolve_left fun ⟨i,lt,_⟩ => Nat.not_lt_zero i lt

end Rust.Borrow.Flow
