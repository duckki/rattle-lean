-- Local: Transport initialized registers and owned stack cells across checked edges.
module

public import Rust.Proofs.Compatibility.Storage.Operations
public import Rust.Proofs.Compatibility.Storage.Linear
public import Rust.Proofs.Typing.Function

@[expose] public section
namespace Rust.Storage.Linear
open Rattle Rattle.Language Rattle.Assertions Rattle.Denotation Rattle.Triples
open Rattle.Triples.State Rattle.Sep.Statements Rust.References Rust.Transfers Rust.Proofs
open Rust.Borrow.Places Rust.Borrow.Flow Rust.Compatibility
open Rattle.Checker Rattle.Ownership Rattle.Typing

variable {C : Type} {D : Declarations} {f : Language.Function} {src : Source}
  {interpret : C → Pred C} {claims : RunClaims} {contracts : Contracts C}
  {Z : Scene D (Stored.setting interpret D claims contracts)}
  {g : Graph Step} {count : Nat} {homes : Homes} {q : Linear.State}
  {body : Body} {l : Locals} {slots : Slots C} {post : Flow → Pred C}

private theorem State.records.extend {i fields}
    (h : q.records i fields) : q.records i fields homes := by
  rintro ⟨path,ref⟩ mem
  obtain ⟨link,stable⟩ := h (path,ref) mem
  refine ⟨link,?_⟩
  change ref.fixed [] = true at stable
  cases ref <;> first | exact stable | contradiction

private theorem Dispatcher.execute {initial entryRegs : Locals} {args : RegisterTypes} {pool : Pred C} {base : Local → Pointer}
    (typed : Dispatcher Z.typing.frame args f src count homes q body)
    (calls : SoundCalls Z (.registers args)) (checked : Checks src f g)
    (control : DispatchProgress Z src f) (core : dispatchBody f.body = dispatchBody body)
    (ready : Ready Z.typing.frame q.live l)
    (anchor : Anchored (published D args base entryRegs Z.typing.carried pool Supply.empty) args homes q base l) (cells : Resources D args base slots Z.typing.carried pool)
    (inv : Tracked D base homes slots initial l q.live q.remembered) (constant : LocalTo (homes ++ variantKeys args.variants) slots)
    (forget : Forgetful (homes ++ variantKeys args.variants) slots)
    (exit : ∀ s u v, HasType D Z.typing.frame.result v → Entails (slots s u) (post (.returning v))) :
    let S := Stored.setting interpret D claims contracts
    Triple S.logic (activation S Z.typing).claim (slots (q.backing D args base entryRegs Z.typing.carried pool Supply.empty initial) q.filled)
      (run_body (context_for Z.typing.frame) Z.typing.frame.locals body l) post := by
  intro S
  induction typed generalizing initial l slots post with
  | trace trace program =>
    have run := program.run (L := S.logic) (m := claims) rfl rfl calls.2.2 ready inv
      constant forget cells anchor (fun s u => by
        obtain ⟨B,split⟩ := cells.cells.carried (sources := s) u
        rw [split]
        exact calls.1.frame) exit (Supply.start _) (noTransfers (trace.partialClaim control))
    simp only [packed,Supply.empty,emp_sep] at run
    exact run
  | partition groups live ty covers _ ih =>
    obtain ⟨v,get,typed⟩ := ready _ _ ty live
    obtain ⟨vs,mem,hit⟩ := covers v typed
    exact ih vs mem core ready (anchor.note live get hit) cells inv constant forget exit
  | @stack hs q a ty c b keep fresh clear _ free empty dest resolve layout _ ih =>
    apply trailing_skip rfl
    apply Rust.Storage.with_storage (m := claims) rfl rfl dest resolve layout
    intro p bounds
    let more := extend D base slots a c p
    have eq : more (q.backing D args base entryRegs Z.typing.carried pool Supply.empty (Denotation.update initial a (.ptr p))) q.filled =
        StorageFor C D c p ∗ allocation C .stack p (layout_for D c).size ∗ slots (q.backing D args base entryRegs Z.typing.carried pool Supply.empty initial) q.filled := by
      simp [more,extend,contents,empty,State.fresh_backing constant clear]
    dsimp only
    rw [← eq]
    refine ih (slots := more) (initial := Denotation.update initial a (.ptr p)) core ?_ (anchor.preserve free keep).extend ?_ (inv.stack constant fresh keep bounds) ?_ ?_ ?_
    · intro i t get live
      have ne : i ≠ a := by rintro rfl; simp [free] at live
      simpa [Denotation.update,eqb,ne] using ready i t get live
    · exact cells.stack a c p (fun g h => fresh _ _ _ (List.mem_append_right _
        (List.mem_map.mpr ⟨g,h,rfl⟩)))
    · intro s t u v same
      have tail := constant s t u v (fun j b d h => same j b d (.tail _ h))
      simp only [more,extend,tail,(same a a c (.head _)).1,(same a a c (.head _)).2]
    · exact forget.stack
    · intro s u v typed
      exact Assertions.frame release_contents (Assertions.frame (entails_refl _) (exit s u v typed))
  | @spill _ q i a ty c o _ member _ alive _ dest resolve layout can origin _ ih =>
    obtain ⟨_,address,_,home⟩ := inv.installed _ _ _ member
    obtain ⟨v,read,typed⟩ := ready _ _ dest alive
    let ctx := stableFact (published D args base entryRegs Z.typing.carried pool Supply.empty) initial
    have valid : Stores D c (o.render ctx) ∧ (o.render ctx).Holds base v := by
      rcases origin with rfl | ⟨eq,root,original,rfl⟩ | ⟨fields,rfl,round,links⟩
      · exact ⟨can,trivial⟩
      · exact ⟨eq,Option.some.inj (read.symm.trans (anchor.1 i root alive original))⟩
      · exact ⟨round,anchor.save inv.toFixed read links.extend⟩
    exact write_home (m := claims) (src := .copy i) rfl home ((Projection.base resolve).locate address)
      layout valid.1 read typed valid.2
      (ih core ready (anchor.forgetHome _) cells inv constant forget exit)
  | @loop hs q pc arms incoming enabled firstEnabled positive first reg keep free entry rows =>
    have loop : dispatchBody f.body = (toBlock pc 0 ⨾ .loop (Transfers.dispatch pc arms) ⨾ .skip) := core
    obtain ⟨mode,progress⟩ := progress_of_edges loop control checked.1.1 count
    apply setup_safe (claims := claims) rfl rfl checked (count := count)
    let own : OwnershipAt C := fun j _ regs => someA fun state : State => someA fun extra : Supply C =>
      someA fun snap : Locals => given (enabled j = true ∧ state ∈ incoming j ∧ Ready Z.typing.frame state.live regs ∧
        Tracked D base hs slots snap regs state.live state.remembered ∧
        Anchored (published D args base entryRegs Z.typing.carried pool extra) args hs state base regs)
        (packed extra.stock slots (state.backing D args base entryRegs Z.typing.carried pool extra snap) state.filled)
    refine .start mode own ⟨positive,first⟩ reg ?_ ?_
    · obtain ⟨state,member,entry⟩ := entry
      intro view bank h
      refine ⟨state,Supply.empty,initial,⟨firstEnabled,member,entry.ready ?_,entry.tracked (inv.toFixed.preserve keep),entry.anchored (anchor.preserve free keep)⟩,?_⟩
      · intro i c ty live
        have ne : i ≠ pc := by rintro rfl; simp [free] at live
        simpa [Denotation.update,eqb,ne] using ready i c ty live
      simpa only [packed,Supply.empty,emp_sep] using entry.kept forget view bank h
    intro j point bound here xs next row _ regs chosen
    obtain ⟨events,_,prior,visit⟩ := source_row checked.1.1 here row
    apply Rust.Proofs.unpack
    intro state
    apply Rust.Proofs.unpack
    intro bank
    apply Rust.Proofs.unpack
    intro snap
    apply Rust.Proofs.with_fact
    rintro ⟨onPath,member,live,installed,same⟩
    have block := rows j prior _ _ onPath bound visit events state member
    refine block.run (L := S.logic) (m := claims) rfl rfl calls.2.2 live installed constant forget cells same ?_ exit Supply.idle ?_
    · intro s u
      obtain ⟨B,split⟩ := cells.cells.carried (sources := s) u
      rw [split]
      exact calls.1.frame
    refine ⟨?_,fun _ _ _ _ _ h => False.elim h,by simp [successor]⟩
    rintro extra atRow pc' n out regs' ⟨eq,k,mem,arm,lt,take,state',member',ok⟩ fresh _ _ ready' saved same' selected
    subst pc' n
    have path : ∃ stop, Borrow.Flow.Destination src.arm g count next (point.after xs) k stop := by
      cases atRow with
      | none => exact ⟨_,.direct mem lt⟩
      | some mid =>
        by_cases visible : mid ∈ next ∧ count ≤ src.arm mid
        · obtain ⟨prior,hidden⟩ := visible
          have reached := Arrives.edge here row prior
          obtain ⟨steps,edges,get,_⟩ := checked.valid_at reached
          obtain ⟨actual,_⟩ := source_row checked.1.1 reached get
          exact ⟨_,.via prior hidden get
            (.direct (by simpa [targets,midRow,prior,hidden,actual] using mem) lt)⟩
        · simp [targets,midRow,visible] at mem
    obtain ⟨stop,dest⟩ := path
    have enter : Entails (packed extra.stock slots (out.backing D args base entryRegs Z.typing.carried pool extra fresh) out.filled)
        (resumeAt src.arm g count pc own next (point.after xs) regs') := by
      exact fun view r h => ⟨k,_,⟨dest,selected⟩,state',extra,fresh,⟨take,member',ok.ready ready',ok.tracked saved.toFixed,ok.anchored same'⟩,
        Assertions.frame (entails_refl extra.stock) (ok.kept forget) view r h⟩
    obtain ⟨B,parts⟩ := (cells.pack extra.stock).cells.carried (sources := (out.backing D args base entryRegs Z.typing.carried pool extra fresh)) out.filled
    rw [parts] at enter ⊢
    exact (progress B _ _ _ _ _ _ here row dest _ _ chosen selected).then'
      (again_mono mode enter)

theorem Dispatcher.safe {laws : HolderLaws Z} {s : Checker.State} {around : Around}
    {goal : Ends → Models → Prop} {args : RegisterTypes} {P : Local → Value → Pred C}
    (typed : Dispatcher Z.typing.frame args f src count [] (start f.parameters.length) f.body)
    (params : HolderParameters Z.typing.frame src f args)
    (input : RegisterInput Z s around f args P)
    (calls : SoundCalls Z (.registers args))
    (checked : Checks src f g) (control : DispatchProgress Z src f)
    : Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function)) := by
  apply safe_iff.mpr
  intro W hw _ ended _ l knows _
  obtain ⟨base,original,_,beginRun⟩ :=
    prepare_registers input.frame params.distinct
      (fun i h => ⟨(params.parameter i h).1,(params.parameter i h).2.1⟩) input.holder hw knows ended
  apply beginRun
  let S := Stored.setting interpret D claims contracts
  let Q := post_of (activation S Z.typing) .in_function
  refine bind_triple (Q := Q) ?_ (fun _ => Triple.ret (entails_refl _))
  refine typed.execute (entryRegs := l) (initial := l) (base := base) (pool := bundle P base args.roots ∗ Z.typing.carried)
    (slots := fun _ _ => bundle P base args.roots ∗ Z.typing.carried) calls checked
    control rfl (at_entry input.frame hw knows) ⟨fun i h _ _ => original i h,by simp [start,State.knows,untracked]⟩ ?_ ⟨⟨by simp [Installed],by simp⟩,fun _ _ _ => rfl⟩ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => entails_refl _) ?_
  · exact ⟨fun _ _ => ⟨P,emp,input.own,(emp_sep _).symm⟩,input.nested base,
      (fun _ _ => ⟨emp,(sep_emp _).symm⟩),by simp [Guarded,input.fixedFields],⟨_,sep_comm _ _⟩⟩
  intro _ _ v hv view bank h
  exact ⟨hv,input.result base v hv view bank h⟩

/-- Open the component holders once and retain the same pool throughout
    the dispatch loop. A projected pointer gets the resource carried by
    its own component, independent of how often that pointer is copied. -/
theorem Dispatcher.fromComponents {p : Parameters} {values : Local → Value} {bindings : Components} {observed : Observations}
    {base : Local → Pointer} {P : Local → Value → Pred C}
    (typed : Dispatcher Z.typing.frame p.args f src count []
      (componentStart f.parameters.length bindings (indexedInputs p.args p.taken) observed p.excluded p.captures) f.body)
    (params : p.Matches Z.typing.frame src f) (entry : ComponentEntry Z.typing.frame p f.parameters.length bindings observed)
    (ready : Ready Z.typing.frame (start f.parameters.length).live l)
    (origins : ∀ i ∈ p.taken, l i = some (values i) ∧ (p.sources i).Holds base (values i))
    (bounds : ∀ g ∈ p.args.variants, ∀ x ∈ g.payloads, (x.view false).extent D (base g.holder))
    (own : ∀ i ∈ p.args.roots, Footprint D (P i) (p.args.cap i) (p.args.fields i))
    (nested : NestedCells D p.args base (bundle P base p.args.roots ∗ Z.typing.carried))
    (views : ∀ i ∈ p.args.roots, p.present Z.typing.frame values i → ∀ cell ∈ p.args.views i,
      ∃ rest, bundle P base p.args.roots = ReferentAs C D cell.ty (cell.accept D) (p.args.cap i)
        (.ptr (offset_by (base i) cell.offset)) ∗ rest)
    (indexed : ∀ i ∈ p.taken, ∀ r, (i,r) ∈ p.args.regions →
      PublishedRegion D (bundle P base p.args.roots ∗ Z.typing.carried) r (l i))
    (result : ∀ w, HasType D Z.typing.frame.result w →
      Entails (variantFields C D base (fun _ => false) p.args.variants ∗ (bundle P base p.args.roots ∗ Z.typing.carried))
        ((activation (Stored.setting interpret D claims contracts) Z.typing).post w))
    (calls : SoundCalls Z (.structured p))
    (checked : Checks src f g) (control : DispatchProgress Z src f) :
    let S := Stored.setting interpret D claims contracts
    let X := activation S Z.typing
    Triple S.logic X.claim (p.inputFields C D base (bundle P base p.args.roots ∗ Z.typing.carried) ∗
      (bundle P base p.args.roots ∗ Z.typing.carried))
      (run_body (context_for Z.typing.frame) Z.typing.frame.locals f.body l) (post_of X .in_function) := by
  intro S X
  let pool := bundle P base p.args.roots ∗ Z.typing.carried
  let slots : Slots C := fun s u => variantSlots C D base s u p.args.variants ∗ pool
  let ctx := stableFact (published D p.args base l Z.typing.carried pool Supply.empty) l
  have opened : Entails (p.inputFields C D base pool ∗ pool)
      (slots ((inputOrigins p.excluded p.captures).realize ctx) (fun _ => false)) := by
    apply Assertions.frame _ (entails_refl pool)
    apply variantFields_weaken
    intro i _
    refine ⟨id,?_⟩
    rw [HomeOrigins.valid,HomeOrigins.valid]
    cases (inputOrigins p.excluded p.captures).entry i with
    | plain => exact fun _ _ h => h
    | saved =>
      intro b v h
      refine ⟨fun t mem => ?_,h.2⟩
      have valid := h.1 t mem
      cases tag : t.2 <;> rw [tag] at valid
      case captured => exact fun _ _ _ => valid
      all_goals exact stableObservation valid
  apply consequence opened _ (fun _ => entails_refl _)
  refine typed.execute (entryRegs := l) (initial := l) (base := base) (pool := pool) (slots := slots) calls checked
    control rfl ready ?_ ?_ ⟨⟨by simp [Installed],by simp⟩,fun _ _ _ => rfl⟩ (variantFields_local pool) ?_ ?_
  · refine ⟨fun i h live _ => False.elim ((Nat.not_lt.mpr (entry.fresh i h)) (of_decide_eq_true live)),
      ?_,by simp [componentStart,start,State.knows]⟩
    intro i path link eq
    simp only [componentStart] at eq
    split at eq
    · next selected =>
        obtain ⟨rfl,take⟩ := selected
        cases Option.some.inj eq
        have both : i ∈ p.taken ∧ p.args.fixedCells.lookup i = none := by
          unfold indexedInputs at take
          split at take
          · contradiction
          · obtain ⟨mem,checks⟩ := List.mem_filter.mp take
            exact ⟨mem,Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp checks).2⟩
        exact ⟨decide_eq_true (params.bound _ both.1),indexed i both.1,
          fun _ => by simp [entryValue,both.2,follow]⟩
    split at eq
    · obtain ⟨fact,hit,rfl⟩ := Option.map_eq_some_iff.mp eq
      obtain ⟨taken,accepts⟩ := entry.accepts i path fact hit
      obtain ⟨read,known⟩ := origins i taken
      obtain ⟨w,get,holds⟩ := accepts base _ known
      refine ⟨decide_eq_true (params.bound _ taken),?_⟩
      rw [read,get]
      cases fact with
      | exactValue v => exact congrArg some holds
      | atMost k n =>
        obtain ⟨a,le,rfl⟩ := holds
        exact ⟨a,le,rfl⟩
      | functions ids => exact holds
      | nonzero =>
        obtain ⟨ptr,rfl,ne⟩ := holds
        exact ⟨ptr,rfl,ne⟩
    obtain ⟨r,hit,rfl⟩ := Option.map_eq_some_iff.mp eq
    have member : ((i,path),r) ∈ bindings := by
      obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp hit
      simp [eq]
    obtain ⟨take,root,name,slot⟩ := entry.slots _ member
    obtain ⟨read,known⟩ := origins i take
    refine ⟨decide_eq_true (params.bound i take),?_⟩
    rw [read]
    apply Means.atPath (nested := true)
    intro present
    obtain ⟨get,extent,ranges⟩ := entry.origin i take base _ known path r member present
    constructor
    case right =>
      intro _
      refine ⟨get,?_⟩
      intro cell mem
      obtain ⟨rest,split⟩ := views r root ⟨i,take,path,name,present⟩ cell mem
      refine ⟨base r,rest ∗ Z.typing.carried,get,?_,ranges cell mem⟩
      rw [show pool = _ from congrArg (fun a => a ∗ Z.typing.carried) split,sep_assoc]
    intro cap t rule
    obtain ⟨same,field⟩ := slot cap t rule
    obtain ⟨rest,split⟩ := bundle_part (base := base) (own r root) root field
    have outside : i ∉ p.args.roots := fun mem => (Nat.not_lt.mpr (entry.fresh i mem)) (params.bound _ take)
    refine ⟨base r,rest ∗ Z.typing.carried,(p.args.nestedView i r cap t).accept D,get,?_,
      extent cap t rule,⟨fun _ h => h,fun _ => rfl,fun mem => (outside mem).elim⟩⟩
    change p.args.cap r = cap at same
    simp only [RegisterTypes.nestedView,decide_eq_false outside,Bool.and_false,Bool.false_eq_true,
      ite_false,CellView.plain_accept]
    rw [same,show offset_by (base r) 0 = base r by cases base r; rfl] at split
    rw [show pool = _ from congrArg (fun a => a ∗ Z.typing.carried) split,sep_assoc]
  · exact ⟨(fun _ _ => ⟨P,_,own,rfl⟩),nested,(fun _ _ => ⟨_,sep_comm _ _⟩),
      Guarded.initial params.keys bounds pool,⟨_,sep_comm _ _⟩⟩
  · intro s t u v kept
    apply Assertions.frame _ (entails_refl pool)
    apply variantFields_weaken
    exact fun i h => kept (i,i,.scalar .non_null) (List.mem_map.mpr ⟨i,h,rfl⟩)
  intro s u v hv view bank h
  exact ⟨hv,result v hv view bank
    (Assertions.frame (variantFields_weaken (u := u) (s := s) (t := fun _ => .value)
      (fun _ _ => ⟨by simp,fun _ _ _ => trivial⟩))
      (entails_refl pool) view bank h)⟩

end Rust.Storage.Linear
