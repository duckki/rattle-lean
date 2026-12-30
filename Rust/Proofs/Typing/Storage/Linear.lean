-- Local: Derived instruction rules and state lemmas for linear storage typing.
module

public import Rust.Logic.Typing.Storage.Linear
public import Rust.Proofs.Typing.Storage.Homes
public import Rust.Proofs.Typing.Storage.Origins

@[expose] public section
namespace Rust.Storage.Linear
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.References Rust.Transfers Rust.Borrow.Places

theorem SlotOrigin.forget {image : SlotOrigin} {ctx base v} (h : (image.render ctx).Holds base v) :
    image.view.Holds base v := by
  cases image with
  | plain => exact h
  | saved => exact h.2

theorem SlotOrigin.observe_valid {o : SlotOrigin} {ctx base v trail k}
    (prior : (o.render ctx).Holds base v) (seen : HasTag v k trail) :
    ((o.observe trail k).render ctx).Holds base v := by
  cases o with
  | plain => exact Origin.observe_valid prior seen
  | saved _ marks =>
    exact ⟨prior.1,Origin.observe_valid (o := .tags marks) prior.2 seen⟩

theorem HomeOrigins.forget {m : HomeOrigins} {ctx a base v} (h : (m.realize ctx a).Holds base v) :
    (m.entry a).view.Holds base v := by
  rw [m.valid] at h
  exact SlotOrigin.forget h

theorem State.placeAlias_alias {q : State} {i ref} (ok : q.placeAlias i = some ref) :
    q.alias i = some ref := by
  unfold State.placeAlias at ok
  split at ok <;> simp_all

theorem State.address_link {q : State} {i ref} (ok : q.alias i = some ref) :
    q.links i [] = some (.address ref) := by
  unfold State.alias at ok
  cases h : q.links i [] with
  | none => simp [h] at ok
  | some link => cases link <;> simp [h] at ok; rw [ok]

variable {D : Declarations}

/-- Extra register information cannot invalidate a saved observation.
    A projection onto a temporary only uses an existing fact about its
    base. A fixed address can be saved without consulting that fact. -/
theorem State.records.mono {q r : State} {i fields hs} (h : r.records i fields hs)
    (sub : ∀ x path v, r.links x path = some v → q.links x path = some v) :
    q.records i fields hs := by
  intro item mem
  obtain ⟨link,stable⟩ := h item mem
  refine ⟨?_,stable⟩
  rcases link with detached | snap
  · obtain ⟨src,get,eq⟩ := Option.map_eq_some_iff.mp detached
    exact .inl (Option.map_eq_some_iff.mpr ⟨src,sub _ _ _ get,eq⟩)
  obtain ⟨src,get,eq⟩ := Option.map_eq_some_iff.mp snap
  rw [sub _ _ _ get]
  simp only [Option.map_some,Option.some.injEq]
  cases src <;> try exact .inl eq
  case address ref =>
    cases root : r.links ref.root [] with
    | none => left; simpa [snapshot,root,Link.detached] using eq
    | some t => right; simpa only [snapshot,root,sub _ _ _ root] using eq

theorem Computation.pure {F : Frame D} {imports q x rv ops params c}
    (shape : pureOperands rv = some ops) (total : TotalExpression F rv ops params c) :
    Computation F imports q x (.assign x rv) ops params c :=
  .expression shape (fun l vs _ => total l vs)

theorem Predicts.unknown {F : Frame D} {q x stmt ops params} :
    Predicts F q x stmt ops params none := fun _ _ _ _ _ _ _ => trivial

@[simp] theorem State.refined_live (q : State) (r : Refinements) :
    (q.refined r).live = q.live := by
  induction r with
  | nil => rfl
  | cons p _ ih => cases p <;> exact ih

@[simp] theorem State.refined_remembered (q : State) (r : Refinements) :
    (q.refined r).remembered = q.remembered := by
  induction r with
  | nil => rfl
  | cons p _ ih => cases p <;> exact ih

@[simp] theorem State.refined_memory (q : State) (r : Refinements) :
    (q.refined r).memory = q.memory := by
  induction r with
  | nil => rfl
  | cons p _ ih => cases p <;> exact ih

@[simp] theorem State.refined_filled (q : State) (r : Refinements) :
    (q.refined r).filled = q.filled := by
  induction r with
  | nil => rfl
  | cons p _ ih => cases p <;> exact ih

theorem ObjectAt.within {F : Frame D} {args homes q a c}
    (h : ObjectAt F args homes q a c) :
    WithinAllocation F args homes q a (layout_for D c).size := by
  cases h with
  | whole share => exact .published share (by simp)
  | home link mem _ part => exact .derived link (.home mem part.fits)
  | window src _ _ fit =>
    cases src with
    | published share => exact .published share fit
    | home link mem _ => exact .derived link (.home mem fit)

theorem viewSelected (cell : CellView) :
    (Origin.tags cell.tags).Implies (viewOrigin cell.variant) := by
  intro base v seen
  cases h : cell.variant with
  | none => trivial
  | some k =>
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp h
    exact Origin.tagged_iff.mpr (seen ([],k) (by simp [eq]))

theorem State.payloadDeclared (q : State) (x : VariantPayload) :
    (Origin.tags (q.payloadView x).tags).Implies (.tags (x.view true).tags) :=
  Origin.requires (List.mem_cons_self ..)

theorem CellSource.inner {F : Frame D} {args : RegisterTypes} {homes} {q : State} {i a d cap parent p off name path c}
    {source} (link : q.links i [] = some (.captured a d source)) (rule : args.nested a d = some (cap,parent))
    (loc : Location F q false p i off name path c) (part : PartOf D parent .value off c .value) :
    CellSource F args homes q p (q.protectedName args i name a d path).1
      (q.protectedName args i name a d path).2 c none :=
  .protectedCell (.whole link rule loc) part.forget

theorem CellSource.view {F : Frame D} {args : RegisterTypes} {homes} {q : State} {i a d p name path off c chosen} {cell : CellView}
    (link : q.links i [] = some (.captured a d)) (rule : args.nested a d = none)
    (mem : cell ∈ args.views d) (loc : Location F q false p i (cell.offset + off) name path c)
    (part : PartOf D cell.ty (.tags cell.tags) off c (viewOrigin chosen)) :
    CellSource F args homes q p name path c chosen :=
  .protectedCell (.field link rule mem loc) part

theorem CellSource.returned {F : Frame D} {args q i parent cap p off name path c homes}
    (source : SharedResult F args q i parent cap)
    (loc : Location F q false p i off name path c)
    (part : PartOf D parent .value off c .value) :
    CellSource F args homes q p (q.publishedName args i name path).1 (q.publishedName args i name path).2 c none :=
  .published (.direct source) loc (by simpa using part)

theorem ExitTrace.weaken {ends stops : Nat → Prop} {xs r} (h : ExitTrace ends xs r)
    (sound : ∀ i, ends i → stops i) : ExitTrace stops xs r :=
  h.imp_right fun ⟨pre,writes,stop⟩ => ⟨pre,writes,sound _ stop⟩

namespace ScalarValues

theorem sameValues_sound {xs ys : List Value} (ok : sameValues xs ys) : xs = ys :=
  of_decide_eq_true ok

theorem includes_sound {vs us} (ok : includes vs us) : us ⊆ vs := by
  rcases Bool.or_eq_true_iff.mp ok with eq | each
  · rw [sameValues_sound eq]
    exact fun _ h => h
  intro u mem
  obtain ⟨v,hit,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp each u mem)
  cases sameValues_sound eq
  exact hit

end ScalarValues

/-- A store may always forget the previous links of the entire home. -/
theorem Segment.writePart {F : Frame D} {imports n edge homes a parent place off i path c src reads xs tail}
    {q : State} (mem : (a,a,parent) ∈ homes) (filled : q.filled a = true)
    (loc : StackLocation F imports q place a off i path c)
    (part : StackWritable D parent off c (q.sources a)) (layout : HasLayout D c)
    (can : Storable D c) (args : Operands F q.live q.hidden (q.storeAccess i path).1 [c] [src] reads)
    (cont : Segment F imports n edge homes (q.flush.forgetHome a) xs tail) :
    Segment F imports n edge homes q (reads ++ (q.storeAccess i path).2 :: xs) (.store place src ⨾ tail) :=
  .writeFields mem filled loc part layout (.forget can) args cont

/-- A terminal body has no continuation to justify on release. -/
theorem Segment.stack {F : Frame D} {imports n homes q a ty c xs b}
    (keep : Preserves homes a)
    (fresh : ∀ i r d, (i,r,d) ∈ homes ++ variantKeys imports.variants → a ≠ i)
    (clear : q.clearFor a (homes ++ variantKeys imports.variants) = true)
    (bound : n ≤ a) (free : q.live a = false) (empty : q.filled a = false) (pending : q.pending = [])
    (dest : local_type F a = some (.scalar .non_null))
    (resolve : concrete (context_for F) ty = some c) (layout : HasLayout D c)
    (body : Segment F imports n terminal ((a,a,c) :: homes) q xs b) :
    Segment F imports n terminal homes q xs (.with_storage a ty b ⨾ .skip) :=
  .allocate (resume := terminal.leaves) keep fresh clear bound free empty pending dest resolve layout
    body (fun _ _ _ h => False.elim h)

/-- Ordinary saved reads use the same event rules as every other load. -/
theorem Segment.restore {F : Frame D} {imports n edge homes q a parent place off i path c refs x xs tail pending raw src}
    (named : Bool) (site : SavedSite F imports homes q named a parent place off i path c src)
    (recover : Recovery D imports homes q a parent off src c refs)
    (keep : Preserves homes x) (free : q.pending.lookup x = none) (dest : local_type F x = some c)
    (layout : HasLayout D c) (use : LoadUse F c q i path x pending raw xs)
    (next : Segment F imports n edge homes
      {q.put x (if named then q.fromSlot imports a off i path refs else refs) with pending} xs tail) :
    Segment F imports n edge homes q raw (.assign x (.load place) ⨾ tail) :=
  .restoreUsing named site recover .same keep free dest layout (.ordinary use) next

theorem Segment.weakenLinks {F : Frame D} {imports n edge homes} {q : State} {xs b} {links : Local → Aliases}
    (weaker : ∀ i path ref, links i path = some ref → q.links i path = some ref)
    (rest : Segment F imports n edge homes (q.withLinks links) xs b) :
    Segment F imports n edge homes q xs b :=
  .weakenFacts (fun i p ref h => .inl (weaker i p ref h)) rest

theorem Segment.prepare {F : Frame D} {imports n edge homes q x stmt ops params c reads prior cursor xs tail options}
    (step : TraceStep q stmt prior cursor xs)
    (op : Computation F imports q x stmt ops params c) (prediction : Prediction F imports q x stmt ops params options)
    (inputs : Operands F q.live q.hidden (q.consumed ops) params ops reads)
    (dest : local_type F x = some c) (keep : Preserves homes x)
    (free : q.reusable x = true) (unused : ∀ e ∈ xs, e.1 ≠ x)
    (next : Segment F imports n edge homes
      (({q with tracing := cursor}.prepare x (q.waiting ops) (q.resultLinks stmt)
        (q.copies stmt reads)).note x options |>.afterCall stmt) xs tail) :
    Segment F imports n edge homes q (reads ++ prior) (stmt ⨾ tail) := by
  refine .prepareCases (groups := [[]]) step op prediction inputs dest keep free unused ?_ ?_
  · exact fun _ _ _ _ _ _ _ => ⟨[],.head _,by simp [Observed]⟩
  · intro r h
    cases List.mem_singleton.mp h
    exact next

theorem Segment.compute {F : Frame D} {imports n edge homes q q' x i stmt ops params reads c xs tail rest options}
    (op : Computation F imports q x stmt ops params c) (prediction : Prediction F imports q x stmt ops params options)
    (inputs : Operands F q.live q.hidden q.pending params ops reads)
    (dest : local_type F x = some c) (keep : Preserves homes x)
    (out : Destination F homes ((q.put x (q.resultLinks stmt)).note x options) x c i q' tail rest)
    (next : Segment F imports n edge homes (q'.afterCall stmt) xs tail) :
    Segment F imports n edge homes q (reads ++ (i,⟨[],.write⟩) :: xs) (stmt ⨾ rest) := by
  refine .classify (groups := [[]]) op prediction .complete inputs dest keep out ?_ ?_
  · exact fun _ _ _ _ _ _ _ => ⟨[],.head _,by simp [Observed]⟩
  · intro r h
    cases List.mem_singleton.mp h
    exact next

end Rust.Storage.Linear
