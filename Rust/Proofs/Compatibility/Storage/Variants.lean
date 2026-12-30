-- Local: Extract and restore exclusive fields sharing a selector through control flow.
module

public import Rust.Proofs.Compatibility.Storage.Homes
public import Rust.Logic.Typing.Storage.Variants

@[expose] public section
namespace Rust.Storage
open Rattle Rattle.Language Rattle.Assertions Rattle.Denotation Rattle.Triples
open Rattle.Triples.State Rattle.Sep.Statements Rust.References Rust.Transfers Rust.Proofs

variable {C : Type} {D : Declarations} {base : Local → Pointer}
  {gs : List VariantCell} {g : VariantCell} {slots : Slots C} {u v : Local → Bool}
  {o target : Origin} {s t : Sources}

theorem payloads_same {p : Pointer} {fields : List VariantPayload}
    (same : ∀ x ∈ fields, s x.key = t x.key ∧ u x.key = v x.key) :
    payloads C D p s u fields = payloads C D p t v fields := by
  induction fields with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨src,bit⟩ := same x (.head _)
    rw [payloads,payloads,src,bit,ih (fun y h => same y (.tail _ h))]

/-- Only the selected field changes. Every sibling keeps its own
    initialization bit and the observations saved with its value. -/
theorem payloads_focus {p : Pointer} {fields : List VariantPayload} {x : VariantPayload}
    (unique : (fields.map VariantPayload.key).Nodup) (mem : x ∈ fields) :
    ∃ rest, payloads C D p s u fields = payloadCell C D p x (u x.key) (s x.key) ∗ rest ∧
      ∀ t v, (∀ i, i ≠ x.key → s i = t i ∧ u i = v i) →
        payloads C D p t v fields = payloadCell C D p x (v x.key) (t x.key) ∗ rest := by
  induction fields with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | hit
    · refine ⟨_,rfl,?_⟩
      intro t v h
      rw [payloads,← payloads_same (s := s) (u := u) (t := t) (v := v) (fields := ys)
        (fun z hz => h _ fun eq => fresh (List.mem_map.mpr ⟨z,hz,eq⟩))]
    obtain ⟨rest,before,after⟩ := ih tail hit
    refine ⟨payloadCell C D p y (u y.key) (s y.key) ∗ rest,?_,?_⟩
    · rw [payloads,before]; ac_rfl
    intro t v h
    obtain ⟨src,bit⟩ := h y.key fun eq => fresh (List.mem_map.mpr ⟨x,hit,eq.symm⟩)
    rw [payloads,after t v h,src,bit]
    ac_rfl

theorem payloads_weaken {p : Pointer} {fields : List VariantPayload}
    (keep : ∀ x ∈ fields, (v x.key → u x.key) ∧ (s x.key).Implies (t x.key)) :
    Entails (payloads C D p s u fields) (payloads C D p t v fields) := by
  induction fields with
  | nil => exact entails_refl _
  | cons x xs ih =>
    apply Assertions.frame _ (ih (fun y h => keep y (.tail _ h)))
    obtain ⟨bit,src⟩ := keep x (.head _)
    rintro view bank ⟨pt,q,bytes,⟨eq,aligned,w,dec,valid,good⟩,heap⟩
    refine ⟨pt,q,bytes,⟨eq,aligned,w,dec,?_,fun b => src b w (good b)⟩,heap⟩
    cases h : v x.key with
    | true => rw [bit h] at valid; exact valid
    | false => exact ⟨valid.1,trivial,by simp [VariantPayload.view]⟩

theorem variantShare_same
    (same : ∀ i ∈ g.keys, s i = t i ∧ u i = v i) :
    variantShare C D base g s u = variantShare C D base g t v := by
  apply congrArg someA
  funext k
  unfold variantBody payloadShare
  apply congrArg (_ ∗ ·)
  apply payloads_same
  intro x h
  obtain ⟨src,bit⟩ := same _ (List.mem_map_of_mem h)
  exact ⟨src,by simp only [withGuards,bit]⟩

theorem variantSlots_same
    (same : ∀ i ∈ gs.flatMap VariantCell.keys, s i = t i ∧ u i = v i) :
    variantSlots C D base s u gs = variantSlots C D base t v gs := by
  induction gs with
  | nil => rfl
  | cons head tail ih =>
    rw [List.flatMap_cons] at same
    rw [variantSlots,variantSlots,variantShare_same (t := t) (v := v)
      (fun i h => same i (List.mem_append_left _ h)),ih (fun i h => same i (List.mem_append_right _ h))]

theorem variantFields_local (pool : Pred C) :
    LocalTo (variantKeys gs) (fun s u => variantSlots C D base s u gs ∗ pool) := by
  intro src dst a b agree
  exact congrArg (fun z => z ∗ pool) (variantSlots_same fun i h =>
    agree i i (.scalar .non_null) (List.mem_map.mpr ⟨i,h,rfl⟩))

theorem variantShare_cases {B : Type} {L : Logic (space C)} {claim : Claim}
    {t : Code B} {post : B → Pred C} {rest : Pred C}
    (each : ∀ k ∈ g.values, Triple L claim (variantBody C D base g s u k ∗ rest) t post) :
    Triple L claim (variantShare C D base g s u ∗ rest) t post := by
  have cases' : Entails (variantShare C D base g s u ∗ rest)
      (someA fun k : {k // k ∈ g.values} => variantBody C D base g s u k.val ∗ rest) := by
    rintro _ _ ⟨left,right,join,⟨k,h⟩,r⟩
    exact ⟨k,left,right,join,h,r⟩
  exact consequence cases' (Rust.Proofs.unpack fun k => each k.val k.property) (fun _ => entails_refl _)

theorem variantShare_restore {k : Nat} {rest : Pred C} (mem : k ∈ g.values)
    (keep : ∀ i ∈ g.keys, withGuards g.guards v k i → u i) :
    Entails (selectorShare C D base g k ∗ payloadShare C D base g s u ∗ rest)
      (variantShare C D base g s v ∗ rest) := by
  rw [← sep_assoc]
  apply Assertions.frame _ (entails_refl _)
  have changeBits : Entails (payloadShare C D base g s u)
      (payloadShare C D base g s (withGuards g.guards v k)) :=
    payloads_weaken fun _ h => ⟨keep _ (List.mem_map_of_mem h),fun _ _ x => x⟩
  exact fun view bank h => ⟨⟨k,mem⟩,Assertions.frame (entails_refl _) changeBits view bank h⟩

theorem withGuards_outside {i k : Nat} (free : i ∉ g.keys) :
    withGuards g.guards u k i = u i := by
  unfold withGuards
  have no : (g.guards.any fun (key,states) => key == i && states.contains k) = false := by
    rw [Bool.eq_false_iff]
    intro hit
    obtain ⟨_,mem,test⟩ := List.any_eq_true.mp hit
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
    exact free (List.mem_map.mpr ⟨x,h,eq_of_beq (Bool.and_eq_true_iff.mp test).1⟩)
  rw [no,Bool.or_false]

theorem withGuards_admitted {k i : Nat}
    (admits : k ∈ guardedValues g.guards g.values u) :
    withGuards g.guards u k i → u i := by
  intro h
  rcases Bool.or_eq_true_iff.mp h with hit | extra
  · exact hit
  obtain ⟨⟨key,states⟩,mem,h⟩ := List.any_eq_true.mp extra
  obtain ⟨eq,found⟩ := Bool.and_eq_true_iff.mp h
  have rule := List.all_eq_true.mp (List.mem_filter.mp admits).2 _ mem
  have same : key = i := eq_of_beq eq
  subst key
  simpa [show k ∈ states from List.contains_iff_mem.mp found] using rule

/-- A field initialized on every incoming path can be taken out of
    the existential selector assertion without inspecting the word. -/
theorem variantShare_active {x : VariantPayload}
    (unique : g.keys.Nodup) (mem : x ∈ g.payloads) (active : u x.key = true) :
    ∃ rest, ∀ t : Sources, (∀ i, i ≠ x.key → s i = t i) →
      variantShare C D base g t u = payloadCell C D (base g.holder) x true (t x.key) ∗ rest := by
  have piece (k : {k // k ∈ g.values}) : ∃ rest, ∀ t : Sources,
      (∀ i, i ≠ x.key → s i = t i) → variantBody C D base g t u k.val =
        payloadCell C D (base g.holder) x true (t x.key) ∗ rest := by
    obtain ⟨rest,_,focus⟩ := payloads_focus (C := C) (D := D) (p := base g.holder)
      (s := s) (u := withGuards g.guards u k.val) unique mem
    have on : withGuards g.guards u k.val x.key = true := by simp [withGuards,active]
    refine ⟨selectorShare C D base g k.val ∗ rest,?_⟩
    intro t same
    rw [variantBody,payloadShare,focus t _ (fun i ne => ⟨same i ne,rfl⟩),on]; ac_rfl
  let rest := fun k => Classical.choose (piece k)
  refine ⟨someA rest,?_⟩
  intro t same
  have split := fun k => Classical.choose_spec (piece k) t same
  apply assertion_eq
  · rintro _ _ ⟨k,h⟩
    dsimp only at h
    rw [split k] at h
    obtain ⟨a,b,j,left,right⟩ := h
    exact ⟨a,b,j,left,k,right⟩
  · rintro _ _ ⟨a,b,j,left,k,right⟩
    exact ⟨k,by dsimp only; rw [split k]; exact ⟨a,b,j,left,right⟩⟩

theorem variantFields_weaken
    (kept : ∀ i ∈ gs.flatMap VariantCell.keys, (v i → u i) ∧ (s i).Implies (t i)) :
    Entails (variantSlots C D base s u gs) (variantSlots C D base t v gs) := by
  induction gs with
  | nil => exact entails_refl _
  | cons g gs ih =>
    rw [List.flatMap_cons] at kept
    apply Assertions.frame _ (ih fun i h => kept i (List.mem_append_right _ h))
    rintro view bank ⟨k,sat⟩
    refine ⟨k,Assertions.frame (entails_refl _) (payloads_weaken ?_) view bank sat⟩
    intro x h
    obtain ⟨bit,src⟩ := kept x.key (List.mem_append_left _ (List.mem_map_of_mem h))
    exact ⟨fun h => Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp h).imp_left bit),src⟩

/-- Extract one selector and its payloads. Restoring the frame can
    change the origins and initialization of any of these keys, and
    must agree with the incoming frame everywhere else. -/
theorem variantFields_focus (unique : (gs.flatMap VariantCell.keys).Nodup) (mem : g ∈ gs) :
    ∃ rest, g.keys.Nodup ∧
      variantSlots C D base s u gs = variantShare C D base g s u ∗ rest ∧
      ∀ t v, (∀ i, i ∉ g.keys → s i = t i ∧ u i = v i) →
      variantSlots C D base t v gs = variantShare C D base g t v ∗ rest := by
  induction gs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.flatMap_cons] at unique
    obtain ⟨first,tail,disjoint⟩ := List.nodup_append.mp unique
    rcases List.mem_cons.mp mem with rfl | back
    · refine ⟨_,first,rfl,?_⟩
      intro t v h
      rw [variantSlots,← variantSlots_same (s := s) (u := u) (t := t) (v := v)
        (gs := xs) (fun i hi => h i fun bad => disjoint i bad i hi rfl)]
    obtain ⟨rest,nodup,before,after⟩ := ih tail back
    refine ⟨variantShare C D base x s u ∗ rest,nodup,?_,?_⟩
    · rw [variantSlots,before]; ac_rfl
    intro t v h
    rw [variantSlots,after t v h,← variantShare_same (g := x) (s := s) (u := u) (t := t) (v := v)
      (fun i hi => h i fun bad => disjoint i hi i (List.mem_flatMap.mpr ⟨g,back,bad⟩) rfl)]
    ac_rfl

def Guarded (D : Declarations) (gs : List VariantCell) (base : Local → Pointer) (slots : Slots C) :=
  ∀ g ∈ gs, (∀ x ∈ g.payloads, (x.view false).extent D (base g.holder)) ∧ ∀ s u, ∃ rest,
    g.keys.Nodup ∧ slots s u = variantShare C D base g s u ∗ rest ∧
    ∀ t v, (∀ i, i ∉ g.keys → s i = t i ∧ u i = v i) →
      slots t v = variantShare C D base g t v ∗ rest

theorem Guarded.initial (unique : (gs.flatMap VariantCell.keys).Nodup)
    (bounds : ∀ g ∈ gs, ∀ x ∈ g.payloads, (x.view false).extent D (base g.holder)) (pool : Pred C) :
    Guarded D gs base (fun s u => variantSlots C D base s u gs ∗ pool) := by
  intro g h
  refine ⟨bounds _ h,?_⟩
  intro s u
  obtain ⟨rest,keys,before,after⟩ := variantFields_focus (C := C) (D := D) (base := base) (s := s) (u := u) unique h
  dsimp only
  exact ⟨rest ∗ pool,keys,by rw [before,sep_assoc],fun t v h => by rw [after t v h,sep_assoc]⟩

theorem Guarded.extend {a : Local} {c : Concrete} {p : Pointer}
    (guard : Guarded D gs base slots)
    (fresh : ∀ i ∈ gs.flatMap VariantCell.keys, a ≠ i) :
    Guarded D gs base (Storage.extend D base slots a c p) := by
  intro g h
  refine ⟨(guard g h).1,?_⟩
  intro s u
  obtain ⟨rest,keys,before,after⟩ := (guard g h).2 s u
  refine ⟨contents C D base (s a) c p (u a) ∗ allocation C .stack p (layout_for D c).size ∗ rest,keys,?_,?_⟩
  · rw [Storage.extend,before]; ac_rfl
  · intro t v old
    obtain ⟨o,b⟩ := old a fun mem => fresh a (List.mem_flatMap.mpr ⟨g,h,mem⟩) rfl
    rw [Storage.extend,after t v old,o,b]
    ac_rfl

theorem Guarded.frame (guard : Guarded D gs base slots) (bank : Pred C) :
    Guarded D gs base (fun s u => bank ∗ slots s u) := by
  intro g h
  refine ⟨(guard g h).1,?_⟩
  intro s u
  obtain ⟨rest,keys,before,after⟩ := (guard g h).2 s u
  dsimp only
  exact ⟨bank ∗ rest,keys,by rw [before]; ac_rfl,fun t v h => by rw [after t v h]; ac_rfl⟩

end Rust.Storage
