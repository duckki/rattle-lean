-- Local: Function-wide borrow characterization and single-block witnesses.
module

public import Rust.Correctness.BorrowSafety
public import Rust.Proofs.BorrowSafety.Join
public import Rust.Proofs.BorrowSafety.Places
public import Rust.Proofs.BorrowSafety.Regions
public import Rust.Proofs.BorrowSafety.Steps

@[expose] public section
namespace Rust.Borrow.Flow
open Rust.Coverage Rust.Correctness
open Places
open Rattle.Language (Function local_types)

variable {src : Source} {f : Function} {g : Graph Step}

theorem Step.product_issue (a : Loan) (pre dest : Path) :
    a.issue ∈ (Step.borrowProduct a pre dest).source := by
  cases pre <;> simp [Step.source,Step.events]

theorem Environment.inactive_of_lookup {env : Environment} {s : Slot} {o : Origin}
    (h : env.lookup s = some o) : env.inactive s = env.absent s := by
  simp [Environment.inactive,h]

theorem initialAt_inactive (s : Source) (n : Nat) (a : Slot) :
    (initialAt s n).inactive a = false := by
  simp [Environment.inactive,initialAt]

private theorem mapped_origin {env : Environment} {xs : List Slot} {ys : List Origin} {s : Slot}
    (ok : xs.mapM env.lookup = some ys) (mem : s ∈ xs) :
    ∃ a ∈ ys, env.lookup s = some a := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases h : env.lookup x <;> cases rest : xs.mapM env.lookup <;> simp [h,rest] at ok
    subst ys
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,.head _,h⟩
    obtain ⟨a,member,get⟩ := ih rest later
    exact ⟨a,.tail _ member,get⟩

/-- Every possible component of a selected origin is covered by the
    joined origin, including the paths of any earlier selection. -/
def Root.Covers (whole part : Root) :=
  part.group = whole.group ∧ part.slots ⊆ whole.slots

private theorem Root.mem_insertSlot {p q : Slot} {ps : List Slot} :
    p ∈ insertSlot q ps ↔ p = q ∨ p ∈ ps := by
  induction ps with
  | nil => simp [insertSlot]
  | cons a ps ih =>
    rw [insertSlot]
    split
    · rename_i eq
      simp [beq_iff_eq.mp eq]
    split
    · simp
    · simp only [List.mem_cons,ih]
      exact or_left_comm

private theorem Root.mem_collect {p : Slot} {ps : List Slot} :
    p ∈ collect ps ↔ p ∈ ps := by
  induction ps <;> simp [collect, mem_insertSlot, *]

theorem Root.combine_covers {x y : Root} {more : List Slot}
    (same : y.group = x.group) (sub : y.slots ⊆ x.slots ++ more) :
    (x.combine more).Covers y := by
  refine ⟨by simpa using same,?_⟩
  intro p hp
  have mem : p ∈ collect (x.slots ++ more) := mem_collect.mpr (sub hp)
  cases x with
  | input s | choices s _ =>
    simp only [Root.combine]
    split <;> rename_i eq <;> rw [eq] at mem <;> first | exact mem | contradiction
  | static | fresh | thread | provider _ =>
    cases y <;> simp [Root.group,Root.slots] at same hp

/-- Checking all candidate slots implies the same check for any of
    the contributing origins, whether it was already joined or not. -/
theorem Root.Covers.project {whole part : Root} (h : whole.Covers part)
    (check : Root → Prop) (test : Slot → Prop)
    (single : ∀ s, check (.input s) ↔ test s)
    (many : ∀ s rest, check (.choices s rest) ↔ ∀ p ∈ s :: rest, test p)
    (ok : check whole) : check part := by
  obtain ⟨same,sub⟩ := h
  cases part <;> cases whole <;> simp [Root.group] at same
  all_goals try exact ok
  case provider.provider => exact same.symm ▸ ok
  case input.input a b =>
    have eq : a = b := List.mem_singleton.mp (sub (.head _))
    exact eq.symm ▸ ok
  case input.choices a b rest =>
    exact (single a).mpr ((many b rest).mp ok a (sub (.head _)))
  case choices.input a rest b =>
    refine (many a rest).mpr ?_
    intro p mem
    have eq : p = b := List.mem_singleton.mp (sub mem)
    exact eq.symm ▸ (single b).mp ok
  case choices.choices a left b right =>
    exact (many a left).mpr fun p mem => (many b right).mp ok p (sub mem)

theorem Root.Covers.satisfies {whole part : Root} (h : whole.Covers part)
    {rs : Regions} {target : Option Nat} (ok : rs.Satisfies (some whole) target) :
    rs.Satisfies (some part) target := by
  cases target with
  | none => trivial
  | some b =>
    exact h.project (fun r => rs.Satisfies (some r) (some b))
      (fun s => ∃ a, rs.region s = some a ∧ Outlives rs a b) (fun _ => .rfl) (fun _ _ => .rfl) ok

theorem Root.Covers.permitsStore {whole part : Root} (h : whole.Covers part)
    {rs : Regions} {dst : Slot} (ok : rs.permitsStore dst (some whole)) :
    rs.permitsStore dst (some part) :=
  h.project (fun r => rs.permitsStore dst (some r)) (fun s => (s,dst) ∈ rs.stores)
    (fun _ => .rfl) (fun _ _ => .rfl) ok

/-- Conditional choices cannot relax agreement between two recorded
    origins, even when other inputs of this result are absent. -/
theorem CompatibleSources.regions {src : Source} {env : Environment} {s t d : Slot}
    {a b : Origin} (agree : CompatibleSources src env s t d)
    (left : env.lookup s = some a) (right : env.lookup t = some b)
    (common : a.root.map Root.group = b.root.map Root.group) :
    a.root.bind src.regions.ofRoot = b.root.bind src.regions.ofRoot := by
  rcases agree.2.2 with missing | ⟨_,x,hx,rest⟩
  · simp [Environment.omitted,left] at missing
  rcases rest with missing | ⟨y,hy,same⟩
  · simp [Environment.omitted,right] at missing
  cases Option.some.inj (left.symm.trans hx)
  cases Option.some.inj (right.symm.trans hy)
  exact same common

/-- The join starts at an actual input and retains every alternative
    unless the environment records its absence and has no origin for
    it. This includes every expired loan and every unknown component. -/
theorem Route.liveSources_valid {r : Route} {first d : Slot} (env : Environment)
    (initial : (first,d) ∈ r.links) :
    let p := r.liveSources env first d
    (p.1,d) ∈ p.2.links ∧ p.2.links ⊆ r.links ∧
    ∀ s, (s,d) ∈ r.links → env.omitted s = false → (s,d) ∈ p.2.links := by
  simp only [Route.liveSources]
  split
  · exact ⟨initial,List.Subset.refl _,fun _ h _ => h⟩
  split
  · exact ⟨initial,List.Subset.refl _,fun _ h _ => h⟩
  · rename_i p hit
    have test := List.find?_some hit
    have eq : p.2 = d := eq_of_beq test
    subst d
    refine ⟨List.mem_of_find?_eq_some hit,fun _ h => (List.mem_filter.mp h).1,?_⟩
    intro s mem present
    exact List.mem_filter.mpr ⟨mem,by simp [present]⟩

/-- A joined origin cannot acquire a new root, lose a candidate's paths
    or loan keys, or conceal a candidate's invalidation. -/
theorem joinedOrigin.source {env : Environment} {r : Route} {first d s : Slot} {o : Origin}
    (get : joinedOrigin env r first d = some o) (mem : (s,d) ∈ r.links) :
    ∃ a, env.lookup s = some a ∧ (o.valid → a.valid) ∧
      (∀ k ∈ a.keys, k ∈ o.keys) ∧
      ∀ root, o.root = some root → ∃ part, a.root = some part ∧ root.Covers part := by
  have other (ne : s ≠ first) : s ∈ r.otherInputs first d := by
    exact List.mem_filterMap.mpr ⟨(s,d),mem,by simp [ne]⟩
  unfold joinedOrigin at get
  cases base : env.lookup first with
  | none => simp [base] at get
  | some b =>
    by_cases empty : (r.otherInputs first d).isEmpty = true
    · simp [base,empty] at get
      subst o
      have eq : s = first := by
        apply Decidable.byContradiction
        intro ne
        have hit := other ne
        rw [List.isEmpty_iff.mp empty] at hit
        contradiction
      subst s
      exact ⟨b,base,id,fun _ h => h,fun root h => ⟨root,h,rfl,List.Subset.refl _⟩⟩
    cases more : (r.otherInputs first d).mapM env.lookup with
    | none => simp [base,empty,more] at get
    | some os =>
      simp [base,empty,more] at get
      subst o
      by_cases same : s = first
      · subst s
        refine ⟨b,base,fun ok => (Bool.and_eq_true_iff.mp ok).1,?_,?_⟩
        · intro k hit
          simp [hit]
        intro root eq
        dsimp only at eq
        split at eq
        · obtain ⟨root,prior,rfl⟩ := Option.map_eq_some_iff.mp eq
          exact ⟨root,prior,Root.combine_covers rfl (fun _ h => List.mem_append_left _ h)⟩
        · contradiction
      obtain ⟨a,member,look⟩ := mapped_origin more (other same)
      refine ⟨a,look,fun ok => List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 a member,?_,?_⟩
      · intro k hit
        exact List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,member,hit⟩))
      intro root eq
      dsimp only at eq
      split at eq
      · rename_i common
        obtain ⟨root,prior,rfl⟩ := Option.map_eq_some_iff.mp eq
        have group := common a member
        rw [prior,Option.map_some] at group
        obtain ⟨part,source,shared⟩ := Option.map_eq_some_iff.mp group
        refine ⟨part,source,Root.combine_covers shared ?_⟩
        intro p path
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨a,member,by simpa [source] using path⟩
      · contradiction

private theorem mapped_source {env : Environment} {xs : List Slot} {ys : List Origin} {a : Origin}
    (ok : xs.mapM env.lookup = some ys) (mem : a ∈ ys) :
    ∃ s ∈ xs, env.lookup s = some a := by
  induction xs generalizing ys with
  | nil => simp at ok; subst ys; contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases h : env.lookup x <;> cases rest : xs.mapM env.lookup <;> simp [h,rest] at ok
    subst ys
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,.head _,h⟩
    obtain ⟨s,member,get⟩ := ih rest later
    exact ⟨s,.tail _ member,get⟩

private theorem Root.Covers.combine {whole part : Root} (h : whole.Covers part)
    {more : List Slot} (sub : more ⊆ whole.slots) : whole.Covers (part.combine more) := by
  refine ⟨by simpa using h.1,?_⟩
  have all : collect (part.slots ++ more) ⊆ whole.slots := by
    intro p hit
    exact (List.mem_append.mp (mem_collect.mp hit)).elim (@h.2 p) (@sub p)
  cases part with
  | input s | choices s _ =>
    simp only [Root.combine]
    split <;> rename_i eq <;> rw [eq] at all <;> first | exact h.2 | exact all
  | static | fresh | thread | provider _ => exact h.2

/-- Every root covering all the inputs also covers the joined result.
    Together with `joinedOrigin.source` this characterizes the exact set
    of possible input components, even for repeated or nested choices. -/
theorem joinedOrigin.least {env : Environment} {r : Route} {first d : Slot} {o : Origin}
    (get : joinedOrigin env r first d = some o) (initial : (first,d) ∈ r.links)
    {bound : Root} (all : ∀ s, (s,d) ∈ r.links →
      ∃ a part, env.lookup s = some a ∧ a.root = some part ∧ bound.Covers part) :
    ∃ root, o.root = some root ∧ bound.Covers root := by
  obtain ⟨b,x,base,root,start⟩ := all first initial
  unfold joinedOrigin at get
  by_cases empty : (r.otherInputs first d).isEmpty = true
  · simp [base,empty] at get
    exact ⟨x,get ▸ root,start⟩
  cases more : (r.otherInputs first d).mapM env.lookup with
  | none => simp [base,empty,more] at get
  | some os =>
    have covers (a : Origin) (mem : a ∈ os) :
        ∃ y, a.root = some y ∧ bound.Covers y := by
      obtain ⟨s,other,found⟩ := mapped_source more mem
      obtain ⟨⟨t,u⟩,link,eq⟩ := List.mem_filterMap.mp other
      simp only at eq
      split at eq
      · rename_i test
        obtain ⟨rfl,_⟩ := Bool.and_eq_true_iff.mp test |>.imp_left eq_of_beq
        cases Option.some.inj eq
        obtain ⟨a',y,hit,out,h⟩ := all s link
        cases Option.some.inj (hit.symm.trans found)
        exact ⟨_,out,h⟩
      · contradiction
    have common : ∀ p ∈ os, p.root.map Root.group = b.root.map Root.group := by
      intro a mem
      obtain ⟨y,eq,h⟩ := covers a mem
      simp [eq,root,h.1,start.1]
    simp [base,empty,more] at get
    subst o
    let extra := os.flatMap fun p => p.root.toList.flatMap Root.slots
    refine ⟨x.combine extra,?_,start.combine ?_⟩
    · dsimp only
      split
      · rw [root]; rfl
      · contradiction
    · intro p mem
      obtain ⟨a,hit,member⟩ := List.mem_flatMap.mp mem
      obtain ⟨y,eq,h⟩ := covers a hit
      exact h.2 (by simpa [eq] using member)

/-- Any root for the larger join covers a root for a nonempty subset.
    A mixed join that lacks an external root cannot pass the result check. -/
theorem joinedOrigin.restrict {env : Environment} {r t : Route} {first next d : Slot}
    {a b : Origin} {whole : Root} (left : joinedOrigin env r first d = some a)
    (right : joinedOrigin env t next d = some b) (finish : (next,d) ∈ t.links)
    (sub : ∀ s, (s,d) ∈ t.links → (s,d) ∈ r.links) (root : a.root = some whole) :
    ∃ part, b.root = some part ∧ whole.Covers part := by
  apply joinedOrigin.least right finish
  intro s hit
  obtain ⟨o,found,_,_,roots⟩ := joinedOrigin.source left (sub s hit)
  obtain ⟨part,eq,h⟩ := roots whole root
  exact ⟨o,part,found,eq,h⟩

/-- Independence of the first source, link order and duplicates for
    any lifetime check that projects to the contributing components. -/
theorem joinedOrigin.test {env : Environment} {r t : Route} {first next d : Slot}
    {a b : Origin} (left : joinedOrigin env r first d = some a)
    (right : joinedOrigin env t next d = some b)
    (start : (first,d) ∈ r.links) (finish : (next,d) ∈ t.links)
    (same : ∀ s, (s,d) ∈ r.links ↔ (s,d) ∈ t.links)
    (check : Option Root → Prop)
    (project : ∀ {u v : Root}, u.Covers v → check (some u) → check (some v)) :
    check a.root ↔ check b.root := by
  have ab := fun {x} => joinedOrigin.restrict left right finish (fun s => (same s).mpr) (whole := x)
  have ba := fun {x} => joinedOrigin.restrict right left start (fun s => (same s).mp) (whole := x)
  cases l : a.root with
  | none =>
    cases v : b.root with
    | none => rfl
    | some _ => obtain ⟨_,h,_⟩ := ba v; simp [l] at h
  | some _ =>
    obtain ⟨_,v,uv⟩ := ab l
    obtain ⟨_,eq,vu⟩ := ba v
    rw [l] at eq
    cases eq
    rw [v]
    exact ⟨project uv,project vu⟩

/-- Reordering links or changing the first source cannot change a
    region or store test. Repeating a link also leaves both tests intact. -/
theorem joinedOrigin.lifetimes {env : Environment} {r t : Route} {first next d : Slot}
    {a b : Origin} (left : joinedOrigin env r first d = some a)
    (right : joinedOrigin env t next d = some b)
    (start : (first,d) ∈ r.links) (finish : (next,d) ∈ t.links)
    (same : ∀ s, (s,d) ∈ r.links ↔ (s,d) ∈ t.links)
    (rs : Regions) (dst : Slot) (target : Option Nat) :
    (rs.permitsStore dst a.root ↔ rs.permitsStore dst b.root) ∧
    (rs.Satisfies a.root target ↔ rs.Satisfies b.root target) := by
  exact ⟨joinedOrigin.test left right start finish same (rs.permitsStore dst)
        (fun h => h.permitsStore),
    joinedOrigin.test left right start finish same (fun root => rs.Satisfies root target)
        (fun h => h.satisfies)⟩

theorem Root.Covers.within {whole part : Root} (h : whole.Covers part) {arity : Nat}
    (ok : whole.Within arity) : part.Within arity :=
  h.project (Root.Within arity) (fun s => s.1 < arity) (fun _ => .rfl) (fun _ _ => .rfl) ok

theorem Root.Covers.mayReturn {whole part : Root} (h : whole.Covers part) {src : Source}
    {d : Slot} (ok : whole.MayReturn src d) : part.MayReturn src d :=
  h.project (Root.MayReturn src d) (fun s => src.outlivesResult s.1)
    (fun _ => .rfl) (fun _ _ => .rfl) ok

/-- A return requires every candidate parameter, even when the first
    link already has a declared bound. -/
theorem joinedOrigin.returns {env : Environment} {r t : Route} {first next d : Slot}
    {a b : Origin} (left : joinedOrigin env r first d = some a)
    (right : joinedOrigin env t next d = some b)
    (start : (first,d) ∈ r.links) (finish : (next,d) ∈ t.links)
    (same : ∀ s, (s,d) ∈ r.links ↔ (s,d) ∈ t.links)
    (src : Source) (arity : Nat) (slot : Slot) :
    (∃ u, a.root = some u ∧ u.Within arity ∧ u.MayReturn src slot) ↔
    (∃ u, b.root = some u ∧ u.Within arity ∧ u.MayReturn src slot) := by
  apply joinedOrigin.test left right start finish same
    (fun root => ∃ u, root = some u ∧ u.Within arity ∧ u.MayReturn src slot)
  rintro u v h ⟨_,eq,fit,allowed⟩
  cases eq
  exact ⟨v,rfl,h.within fit,h.mayReturn allowed⟩

theorem routedOrigin.eq_map (env : Environment) (r : Route) (s d : Slot) :
    routedOrigin env r s d = (joinedOrigin env r s d).map
      (fun o => o.protect (r.viewParents env s d)) := by
  unfold routedOrigin
  cases r.viewParents env s d with
  | nil => cases joinedOrigin env r s d <;> simp [Origin.protect]
  | cons => rfl

theorem Origin.protect_facts (o : Origin) (chain : List Origin) :
    (o.protect chain).root = o.root ∧ (o.protect chain).valid = o.valid ∧
      ∀ k ∈ o.keys, k ∈ (o.protect chain).keys := by
  unfold protect
  split
  · exact ⟨rfl,rfl,fun _ h => h⟩
  exact ⟨rfl,rfl,fun _ h => List.mem_eraseDups.mpr (List.mem_append_left _ h)⟩

/-- Projecting a view cannot add an escape route, mask an expired
    source or drop a key from any candidate in a join. -/
theorem routedOrigin.source {env : Environment} {r : Route} {first d s : Slot} {o : Origin}
    (get : routedOrigin env r first d = some o) (mem : (s,d) ∈ r.links) :
    ∃ a, env.lookup s = some a ∧ (o.valid → a.valid) ∧
      (∀ k ∈ a.keys, k ∈ o.keys) ∧
      ∀ root, o.root = some root → ∃ part, a.root = some part ∧ root.Covers part := by
  rw [routedOrigin.eq_map] at get
  obtain ⟨b,h,rfl⟩ := Option.map_eq_some_iff.mp get
  obtain ⟨a,old,ok,keys,roots⟩ := joinedOrigin.source h mem
  obtain ⟨same,valid,kept⟩ := b.protect_facts (r.viewParents env first d)
  exact ⟨a,old,fun t => ok (valid ▸ t),fun k hk => kept k (keys k hk),
    fun root eq => roots root (same.symm.trans eq)⟩

/-- The local result depends on every intermediate loan, including
    keys that were absent from the outer receiver. -/
theorem routedOrigin.localKey {env : Environment} {r : Route} {s d : Slot} {o p : Origin}
    (get : routedOrigin env r s d = some o) (localRoot : o.root = none)
    (member : p ∈ r.viewParents env s d) : ∀ k ∈ p.keys, k ∈ o.keys := by
  rw [routedOrigin.eq_map] at get
  obtain ⟨b,h,rfl⟩ := Option.map_eq_some_iff.mp get
  have root := (b.protect_facts _).1.symm.trans localRoot
  have nonempty : (r.viewParents env s d).isEmpty = false := by
    cases eq : r.viewParents env s d with
    | nil => rw [eq] at member; contradiction
    | cons => rfl
  intro k hk
  simp only [Origin.protect,root,Option.isSome_none,nonempty,Bool.or_false,
    Bool.false_eq_true,↓reduceIte]
  exact List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,member,hk⟩))

/-- Every link of a successful assignment either names a definitely
    absent payload or contributes its full set of loans and lifetime
    obligations. This statement concerns the original, unfiltered links. -/
theorem route.source {env : Environment} {r : Route} {d s : Slot} {o : Origin}
    (get : (route env r).lookup d = some o) (link : (s,d) ∈ r.links) :
    (env.absent s = true ∧ env.lookup s = none) ∨
    ∃ a, env.lookup s = some a ∧ (o.valid → a.valid) ∧
      (∀ k ∈ a.keys, k ∈ o.keys) ∧
      ∀ root, o.root = some root → ∃ part, a.root = some part ∧ root.Covers part := by
  by_cases missing : env.omitted s = true
  · exact .inl (by simpa [Environment.omitted] using missing)
  right
  have present : env.omitted s = false := by simpa using missing
  simp only [route] at get
  cases h : r.links.find? (fun p => p.2 == d) with
  | none => exact False.elim (List.find?_eq_none.mp h _ link (by simp))
  | some pair =>
      obtain ⟨t,u⟩ := pair
      have test := List.find?_some h
      obtain rfl : u = d := eq_of_beq test
      rw [h] at get
      have selected := Route.liveSources_valid env (List.mem_of_find?_eq_some h)
      exact routedOrigin.source get (selected.2.2 s link present)

theorem WithinRegion.primary {env slot root target ret}
    (fits : WithinRegion src env slot root target ret)
    : src.regions.Satisfies root target := by
  unfold WithinRegion at fits
  split at fits
  · exact fits
  · exact fits.1

/-- A named bound applies to every enclosing lender, including
    when an anonymous temporary delayed the check. -/
theorem WithinRegion.lender {env slot root target ret r}
    (fits : WithinRegion src env slot root target ret)
    (mem : r ∈ env.lenders slot src.kind)
    : src.regions.Satisfies r target := by
  unfold WithinRegion at fits
  split at fits
  · rename_i empty
    rw [empty] at mem
    contradiction
  · exact fits.2.2 _ mem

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

theorem follows_append (src : Source) (f : Function) (env : Environment)
    (xs ys : List Step)
    : Follows src f env (xs ++ ys)
      ↔ Follows src f env xs ∧ Follows src f (xs.foldl update env) ys := by
  induction xs generalizing env with
  | nil => simp [Follows]
  | cons a xs ih => simp only [List.cons_append,Follows,ih,List.foldl_cons,and_assoc]

def single (xs : List Step) : Graph Step
  | 0 => some (xs,[])
  | _ + 1 => none

/-- Different paths may need different complete witnesses, as when a
    call has correlated return and write effects. -/
theorem paths_checks (matchesGraph : Matches src f g)
    (complete
      : ∀ ys,
          PrefixOf g 0 ys
          → ∃ xs,
              ys <+: xs
              ∧ Follows src f (initial src f) xs
              ∧ ∀ i,
                  i < (local_types f).length
                  → AcceptsFrom (src.permissions i) (decide (i < f.parameters.length))
                      (uses xs i))
    : Checks src f g := by
  refine ⟨⟨matchesGraph,?_⟩,?_⟩
  · intro ys path
    obtain ⟨_,⟨zs,rfl⟩,flow,_⟩ := complete ys path
    exact ((follows_append _ _ _ _ _).mp flow).1
  · intro ys path i hi
    obtain ⟨_,⟨zs,rfl⟩,_,access⟩ := complete ys path
    have eq : uses (ys ++ zs) i = uses ys i ++ uses zs i := by
      simp [uses,onLocal]
    have ok := access i hi
    rw [eq] at ok
    generalize decide (i < f.parameters.length) = b at ok ⊢
    cases b
    · exact ((check_append _ none _ _).mp ok).1
    · exact ((check_append _ (some (fun _ => available)) _ _).mp ok).1

theorem linear_checks {xs : List Step}
    (matchesGraph : Matches src f g)
    (flow : Follows src f (initial src f) xs)
    (access
      : ∀ i,
          i < (local_types f).length
          → AcceptsFrom (src.permissions i) (decide (i < f.parameters.length))
              (uses xs i))
    (pref : ∀ ys, PrefixOf g 0 ys → ys <+: xs)
    : Checks src f g := by
  exact paths_checks matchesGraph fun ys path => ⟨xs,pref ys path,flow,access⟩

theorem single_checks {xs : List Step}
    (matchesGraph : Matches src f (single xs))
    (flow : Follows src f (initial src f) xs)
    (access
      : ∀ i,
          i < (local_types f).length
          → AcceptsFrom (src.permissions i) (decide (i < f.parameters.length))
              (uses xs i))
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
    simp [Source.components,kind,fields,Route.promote,Under] at mem
    subst item
    simp [Route.promote,Route.fresh]
  · intro slot mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨⟨rfl,List.prefix_refl _⟩,kind,List.not_mem_nil,.inl List.not_mem_nil, by simp [Route.threads,Route.promote],by simp [Route.fresh,Route.promote]⟩

theorem static_transfer (src : Source) (n : Nat)
    (kind : src.reference n = some false) (fields : src.fields n = [])
    : CanRoute src (initialAt src n) (Route.promote n)
      ∧ AllowedAt src n (Flow.update (initialAt src n) (.route (Route.promote n)))
          (.giveBack n) := by
  refine ⟨can_promote _ _ _ kind fields,rfl,?_⟩
  intro p m ref
  cases p
  case cons => simp [Source.kind,fields] at ref
  have shared : src.kind (n,[]) = some false := kind
  have present : src.conditional (n,[]) (n,[]) = false := by simp [Source.conditional]
  simp only [present,Bool.false_and,Bool.false_eq_true,ite_false]
  refine ⟨
    ⟨some .static,[],true⟩,
    .static,
    by
      simp only [update,writeThrough,changedOwner.initial,refresh.unchanged,replacedKeys.initial,Origin.rebind_empty]
      simp [route,Route.promote,view,initialAt,Under,installedFrom,
        guard,failure,Route.writesResult,Route.underResult,Route.fresh,Route.statics],
    ⟨rfl,by simp⟩,
    rfl,
    trivial,
    shared,?_
  ⟩
  cases src.regions.region (n,[]) <;> simp [WithinRegion,update,writeThrough,route,Route.promote,view,initialAt,installedFrom,guard,failure,Route.writesResult,Route.underResult,Under] <;> trivial

/-- A zero-argument body that writes an immutable promotion to its
    result and returns needs no permissions or lifetime bounds. -/
theorem static_return
    : ∀ src f,
        f.parameters.length = 0
        → 0 < (local_types f).length
        → src.reference 0 = some false
        → src.fields 0 = []
        → src.accesses f 0 = some ([(0,⟨[],.write⟩),(0,⟨[],.move⟩)],[])
        → src.routes 0 = some [(0,Route.promote 0)]
        → Rust.BorrowSafe src f := by
  intro src f arity bound kind fields events routes
  let xs : List Step := [.route (Route.promote 0),.giveBack 0]
  refine ⟨single xs,single_checks ?_ ?_ ?_⟩
  · refine ⟨fun i => i = 0,rfl,?_⟩
    rintro _ rfl
    refine ⟨xs,[],rfl,events,by simp,?_,by simp [xs],routes,fun _ _ => by rw [arity]; rfl⟩
    intro i u mem
    simp [xs,Step.events,Route.events,Route.promote] at mem
    rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact bound
  · have valid := static_transfer src 0 kind fields
    simp only [xs,Follows,Allowed,initial,arity]
    exact ⟨joint_of_open rfl (valid.1) CompatibleStorage.idle,
      joint_of_open rfl (valid.2) CompatibleStorage.idle,trivial⟩
  · intro i _
    rw [arity]
    cases i with
    | zero => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | succ => trivial

end Rust.Borrow.Flow
