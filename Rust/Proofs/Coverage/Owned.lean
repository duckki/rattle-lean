-- Local: Prove source diagnostics absent for whole-input transfers read from MIR.
module

public import Rust.Proofs.Coverage.TransferChecks
public import Rust.Proofs.BorrowSafety.Routes
public import Rust.Proofs.Coverage.Diagnostics

@[expose] public section
namespace Rust.Borrow.Flow
open Rust.Coverage
open Places Rust.Translation

namespace Owned

private def input (s : Slot) : Origin := ⟨some (.input s),[],true⟩

private theorem live (e : Environment) (s : Slot) : Ready e (input s) :=
  ⟨rfl,by simp [input]⟩

private theorem incoming (s : Source) (n : Nat) (a : Slot) (lt : a.1 < n)
    {m : Bool} (k : s.kind a = some m)
    : (initialAt s n).lookup a = some (input a) := by simp [initialAt,lt,k,input]

private theorem throughInputs (s : Source) (n i : Nat) (pre path : Path)
    (ok : ∀ d ∈ dereferences i pre path, d.1 < n ∧ (s.kind d).isSome = true) :
    Through s (initialAt s n) i false pre path := by
  induction path generalizing pre with
  | nil => trivial
  | cons a path ih =>
    cases a <;> simp only [Through,dereferences] at *
    all_goals first | exact ih _ ok | skip
    obtain ⟨lt,k⟩ := ok (i,pre) (.head _)
    obtain ⟨m,kind⟩ := Option.isSome_iff_exists.mp k
    exact ⟨⟨input _,m,incoming _ _ _ lt kind,live _ _,Source.accessKind_of_kind kind,by simp⟩,
      ih _ (fun d mem => ok d (.tail _ mem))⟩

theorem canTo (s : Source) (n dst : Nat) (r : Route) (ok : transferTo s n dst r = true)
    : CanRoute s (initialAt s n) r := by
  unfold transferTo at ok
  obtain ⟨writes,dest,cst,req,nodup,args,fields,links⟩ := of_decide_eq_true ok
  refine ⟨?_,.inl (by simp [dest,writes]),.inl nodup,?_,?_,by simp [cst],by simp [req]⟩
  · intro a h
    obtain ⟨flat,moved,path,_,all⟩ := args a h
    simp only [Moving,flat,Bool.false_eq_true,ite_false]
    unfold OperandOk
    simp only [Route.unread,req,List.filterMap_nil,Source.observed]
    split
    · refine ⟨throughInputs _ _ _ _ _ path,?_⟩
      intro v mem
      obtain ⟨lt,k⟩ := all v mem
      simp only [initialAt_inactive,Bool.false_eq_true,ite_false]
      exact ⟨⟨input _,_,incoming _ _ _ lt k,live _ _,Source.accessKind_of_kind k,fun h => by contradiction⟩,
        by rcases moved with h | h; · simp [h]
           exact fun _ _ => h v mem⟩
    · rename_i miss
      exact ⟨Bool.eq_false_iff.mpr miss,throughInputs _ _ _ _ _ path⟩
  · intro item mem
    have fieldOK := fields item (by simpa only [writes,↓reduceIte] using mem)
    rw [cst]
    split
    · rename_i inactive
      rwa [ite_eq_left inactive] at fieldOK
    · rename_i active
      rw [ite_eq_right active] at fieldOK
      obtain ⟨⟨a,b⟩,pair,eq⟩ := fieldOK
      change b = item.1 at eq
      subst b
      exact ⟨a,pair⟩
  · intro a b h
    obtain ⟨fromArg,sub,lt,existsKind,kind,region,unique⟩ := links (a,b) h
    obtain ⟨m,ka⟩ := Option.isSome_iff_exists.mp existsKind
    have plain : r.views a = none := by simp [Route.views,req]
    simp only [initialAt_inactive,plain,Option.isSome_none,Bool.false_eq_true,ite_false]
    refine ⟨
      fromArg,
      by simpa [Route.underResult,writes] using sub,
      input a,
      m,
      incoming _ _ _ lt ka,
      live _ _,
      ka,
      kind.symm.trans ka,?_,?_
    ⟩
    · change s.regions.Satisfies (some (.input a)) (s.regions.region b)
      cases h : s.regions.region b with
      | none => trivial
      | some k => exact ⟨k,region.trans h,.refl _⟩
    · exact fun exclusive => .inl (unique (ka.trans (congrArg some exclusive)))

theorem can (s : Source) (n : Nat) (r : Route) (ok : transfer s n r = true)
    : CanRoute s (initialAt s n) r :=
  canTo s n n r ok

private theorem component {s : Source} {n p m} (k : s.kind (n,p) = some m)
    : ((n,p),m) ∈ s.components (n,[]) := by
  refine List.mem_filter.mpr ⟨?_,by simp [Under]⟩
  cases p with
  | nil =>
      change s.reference n = some m at k
      exact List.mem_append_left _ (by simp [k])
  | cons a p =>
      change (s.fields n).lookup (a :: p) = some m at k
      obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp k
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(a :: p,m),by rw [eq]; simp,rfl⟩)

-- The unique incoming link already determines the return origin.
-- No extra certificate for the post-state is needed.
private theorem gives (s : Source) (n : Nat) (r : Route)
    (out : ∀ l ∈ r.links, s.outlivesResult l.1.1) (ok : transfer s n r = true)
    : AllowedAt s n (Flow.update (initialAt s n) (.route r)) (.giveBack n) := by
  have permitted := can s n r ok
  unfold transfer transferTo at ok
  obtain ⟨writes,dest,cst,req,nodup,_,fields,links⟩ := of_decide_eq_true ok
  refine ⟨rfl,?_⟩
  intro p m k
  let d : Slot := (n,p)
  have absent := no_install_without_loan (env := initialAt s n) (fun _ => rfl) r d
  have same : view (initialAt s n) r.dest d = d := by simp [view,d,dest]
  change if s.conditional (n,[]) d && (Flow.update _ (.route r)).absent d then
    (Flow.update (initialAt s n) (.route r)).lookup d = none
    else EscapesAt s n (Flow.update (initialAt s n) (.route r)) d
  cases h : r.links.find? (fun pair => pair.2 == d) with
  | none =>
      have inactive : d ∈ r.inactive := by
        by_cases active : d ∈ r.inactive
        · exact active
        have v := fields (d,m) (by rw [dest]; exact component k)
        rw [ite_eq_right active] at v
        obtain ⟨l,mem,eq⟩ := v
        exact False.elim (List.find?_eq_none.mp h l mem (beq_iff_eq.mpr eq))
      have cond := fields (d,m) (by rw [dest]; exact component k)
      have cond' : s.conditional (n,[]) d = true := by simpa [inactive,dest] using cond
      have sub : Under r.dest d := by simp [dest,d,Under]
      simp [Flow.update,writeThrough,absent,writes,route,same,h,sub,inactive,cond',
        Route.fresh,Route.statics,Route.threads,cst]
  | some pair =>
      obtain ⟨a,b⟩ := pair
      have hit := List.find?_some h
      have eq : b = d := eq_of_beq hit
      subst b
      have mem := List.mem_of_find?_eq_some h
      have unique := Route.otherInputs_nil (r := r) nodup mem
      have lt : a.1 < n := (links (a,d) mem).2.2.1
      have link := (permitted.2.2.2.2.1 a d mem).2.2
      simp only [initialAt_inactive,Bool.false_eq_true,ite_false] at link
      obtain ⟨o,_,get,ready,kind,_,region,_⟩ := link
      cases Option.some.inj (get.symm.trans (incoming s n a lt kind))
      have lookup : (Flow.update (initialAt s n) (.route r)).lookup d = some (input a) := by
        simp only [Flow.update,writeThrough,changedOwner.initial,refresh.unchanged,replacedKeys.initial,Origin.rebind_empty,absent,writes,↓reduceIte,same,route,h]
        simp [Route.liveSources,routedOrigin.eq_map,joinedOrigin,unique,get,Origin.protect,input]
      have present : (Flow.update (initialAt s n) (.route r)).absent d = false := by
        simp only [Flow.update,writeThrough,absent,writes,↓reduceIte,same,route,h,initialAt_inactive]
      rw [present,Bool.and_false,ite_eq_right (by decide)]
      refine ⟨input a,.input a,lookup,live _ _,rfl,lt,out _ mem,?_⟩
      have limits : (Flow.update (initialAt s n) (.route r)).lenders d s.kind = [] := by
        simp only [Flow.update,writeThrough,changedOwner.initial,refresh.unchanged,replacedKeys.initial,Origin.rebind_empty,absent,writes,↓reduceIte,same,route,h]
        simp [Route.liveSources,joinedBounds,unique,transferBounds,Route.views,req,initialAt]
      rw [WithinRegion,limits]
      exact region.primary

private def Visits (call : Bool) (b : Nat) : Prop := b = 0 ∨ (call = true ∧ b = 1)

private theorem check (p : Rust.Translation.Projection) (n slots : Nat) (r : Route)
    (call : Bool)
    (canMove
      : CanRoute p.metadata (initialAt p.metadata n) r
        ∧ AllowedAt p.metadata n (Flow.update (initialAt p.metadata n) (.route r))
            (.giveBack n))
    (rows
      : ∀ b,
          Visits call b
          → p.rows b = some ((plan n r call b).flatMap Step.source,successors call b)
            ∧ p.metadata.routes b = some (routing (plan n r call b) 0))
    (bound
      : ∀ b, Visits call b → ∀ e ∈ (plan n r call b).flatMap Step.events, e.1 < slots)
    (traces
      : ∀ b,
          Visits call b
          → ∀ i,
              i < slots
              → let uses := uses (prior r b ++ plan n r call b) i
                fromEntry (decide (i < n)) uses = some [⟨[],.move⟩]
                ∨ fromEntry (decide (i < n)) uses = some []
                ∨ (∃ q, (p.metadata.permissions i q).copyable
                    ∧ fromEntry (decide (i < n)) uses = some [⟨q,.copy⟩]))
    : ProjectionChecked p n slots := by
  have seen {b past} (v : Flow.Visit p.rows (plan n r call) b past)
      : Visits call b ∧ past = prior r b := by
    induction v with
    | start => exact ⟨.inl rfl,rfl⟩
    | @next i j past xs js _ row edge ih =>
        cases Option.some.inj (row.symm.trans (rows i ih.1).1)
        simp [successors] at edge
        obtain ⟨⟨rfl,yes⟩,rfl⟩ := edge
        subst call
        exact ⟨.inr ⟨rfl,rfl⟩,by rw [ih.2]; rfl⟩
  refine ⟨plan n r call,?_⟩
  intro bad
  cases bad with
  | missing v none => rw [(rows _ (seen v).1).1] at none; contradiction
  | @mismatch b past xs js v found wrong =>
      have here := (seen v).1
      cases Option.some.inj (found.symm.trans (rows b here).1)
      apply wrong
      refine ⟨rfl,fun i u mem => bound _ here (i,u) mem,?_,(rows _ here).2,?_⟩
      all_goals
        rcases here with rfl|⟨yes,rfl⟩ <;> cases call <;> simp [plan,successors] at *
      all_goals intro i h; subst i; rfl
  | @origin b past pre step rest v eq wrong =>
      obtain ⟨here,rfl⟩ := seen v
      apply wrong
      rcases here with rfl|⟨yes,rfl⟩ <;> cases call <;> try contradiction
      all_goals
        simp [plan,List.cons_eq_append_iff] at eq
        have issue : JointStep p.metadata n (initialAt p.metadata n) (.route r) :=
          joint_of_open rfl (canMove.1) CompatibleStorage.idle
        have finish : JointStep p.metadata n (Flow.update (initialAt p.metadata n) (.route r)) (.giveBack n) :=
          joint_of_open rfl (canMove.2) CompatibleStorage.idle
        solve
          | obtain ⟨rfl,rfl,rfl⟩ := eq
            first | exact issue | exact finish
          | rcases eq with ⟨rfl,rfl,rfl⟩|⟨_,rfl,rfl,rfl,rfl⟩
            · exact issue
            · exact finish
  | @place b past i v lt wrong =>
      obtain ⟨here,rfl⟩ := seen v
      apply wrong
      apply (trace_characterization _ _ _).mp
      unfold AcceptsFrom
      rcases traces b here i lt with eq|eq|⟨q,perm,eq⟩ <;> rw [eq]
      · exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
      · trivial
      · exact ⟨⟨perm,by simp⟩,initial_allowed _,trivial⟩

end Owned

theorem transfer_sound
    : ∀ (p : Translation.Projection) n slots (copies : List Slot) (escapes : List Nat),
        Owned.test p.metadata p.rows n slots copies = true
        → (∀ i ∈ copies, (p.metadata.permissions i.1 i.2).copyable)
        → (∀ i ∈ escapes, p.metadata.outlivesResult i)
        → (∀ r, p.metadata.routes 0 = some [(0,r)] → ∀ l ∈ r.links, l.1.1 ∈ escapes)
        → ProjectionChecked p n slots := by
  intro p n slots copies escapes test perm out link
  unfold Owned.test at test
  split at test
  · rename_i r _ js route _
    simp only [Bool.and_eq_true,Bool.or_eq_true] at test
    obtain ⟨⟨move,first⟩,last⟩ := test
    let call := !js.isEmpty
    have rows : ∀ b, Owned.Visits call b → Owned.row p.metadata p.rows n slots r call b copies = true := by
      rintro _ (rfl|⟨yes,rfl⟩)
      · exact first
      exact last.resolve_left (by change (!call) ≠ true; simp [yes])
    have valid := fun b h => of_decide_eq_true (rows b h)
    exact Owned.check p n slots r call (by
      rcases move with move|static
      · exact ⟨Owned.can _ _ _ move,Owned.gives _ _ _ (fun l h => out _ (link r route l h)) move⟩
      · obtain ⟨rfl,kind,fields⟩ := of_decide_eq_true static
        exact static_transfer _ _ kind fields)
      (fun b h => ⟨(valid b h).1,(valid b h).2.1⟩)
      (fun b h => (valid b h).2.2.1)
      (by
        intro b h i lt
        rcases (valid b h).2.2.2 i (List.mem_range.mpr lt) with a|a|⟨d,mem,rfl,eq⟩
        · exact .inl a
        · exact .inr (.inl a)
        · exact .inr (.inr ⟨d.2,perm d mem,eq⟩))
  · contradiction

theorem owned_sound
    : ∀ (p : Translation.Projection) n slots,
        Owned.test p.metadata p.rows n slots = true
        → (∀ i, i < n → p.metadata.outlivesResult i)
        → ProjectionChecked p n slots := by
  intro p n slots test out
  apply transfer_sound p n slots [] (List.range n) test (by simp)
    (fun i h => out i (List.mem_range.mp h))
  intro r route l mem
  unfold Owned.test at test
  rw [route] at test
  split at test
  · rename_i other _ _ eq _
    simp at eq
    subst other
    simp only [Bool.and_eq_true] at test
    have ok := test.1.1
    rw [Bool.or_eq_true] at ok
    rcases ok with ok|static
    · unfold Owned.transfer Owned.transferTo at ok
      exact List.mem_range.mpr (((of_decide_eq_true ok).2.2.2.2.2.2.2 l mem).2.2.1)
    · obtain ⟨rfl,_,_⟩ := of_decide_eq_true static
      contradiction
  · contradiction

/-- Loan placement cannot repair an incompatible region at entry. -/
theorem entry_region
    : ∀ s f routes r a b,
        Rust.BorrowSafe s f
        → s.routes 0 = some routes
        → (0,r) ∈ routes
        → (a,b) ∈ r.links
        → s.regions.Satisfies (some (.input a)) (s.regions.region b) := by
  intro s f routes r a b ok get mem link
  have permitted := first_route _ _ ok _ get r mem
  have checked := (permitted.2.2.2.2.1 a b link).2.2
  simp only [initial,initialAt_inactive,Bool.false_eq_true,ite_false] at checked
  obtain ⟨o,_,found,_,kind,_,region,_⟩ := checked
  by_cases input : a.1 < f.parameters.length
  · simp [initialAt,input,kind] at found
    subst o
    exact region
  · simp [initialAt,input,Source.addressOrigin_of_kind kind] at found

end Rust.Borrow.Flow

namespace Rust.Coverage
open Rust.Borrow.Flow Rust.Translation

theorem owned_coverage
    : ∀ (c : MIR.Crate) (facts : Nat → BorrowEvidence),
        checkTransfers c facts = true
        → (∀ i mir,
            c[i]? = some mir
            → ∀ j,
                j < mir.body.argumentCount
                → ((facts i).project c i).metadata.outlivesResult j)
        → SourceChecked c facts := by
  intro c facts ok out i mir get
  have lt := (Array.getElem?_eq_some_iff.mp get).choose
  have pass := List.all_eq_true.mp ok i (List.mem_range.mpr lt)
  rw [get] at pass
  simp only [Bool.and_eq_true] at pass
  exact ⟨pass.1,owned_sound _ _ _ pass.2
    (out i mir get)⟩

theorem frame_check : ∀ c, checkFrames c = true ↔ LinkedFrames c := by
  intro c
  unfold checkFrames LinkedFrames
  rw [Bool.and_eq_true,List.all_eq_true]
  apply and_congr_right
  intro linked
  constructor
  · intro all i mir get
    have lt := (Array.getElem?_eq_some_iff.mp get).choose
    have pass := all i (List.mem_range.mpr lt)
    cases h : linkedFunction c i with
    | none => simp [get,h] at pass
    | some f => exact ⟨f,rfl,by simpa [get,h] using pass⟩
  · intro all i mem
    have get := Array.getElem?_eq_getElem (List.mem_range.mp mem)
    obtain ⟨f,found,arity,size⟩ := all i _ get
    simp [get,found,arity,size]

end Rust.Coverage
