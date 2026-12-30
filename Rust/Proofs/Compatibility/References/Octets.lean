-- Local: Every successful layout encoding contains only legal bytes.
module

public import Rust.Logic.Typing.References.Types

@[expose] public section
namespace Rust.References.Octets
open Rattle Rattle.Language Rattle.Sep.Statements

theorem patch {xs ys : Bytes} (r : Range) (x : Valid xs) (y : Valid ys) :
    Valid (overwrite r xs ys) := by
  intro i
  rw [overwrite]
  split
  · apply x
  · apply y

private theorem number {order size n p} : Valid (number_bytes order size n p) := by
  have ok (a i : Nat) : is_byte (digits a p i) = true := by
    induction i generalizing a with
    | zero => exact Nat.blt_eq.mpr (Nat.mod_lt _ (by decide))
    | succ i ih => exact ih (a/256)
  intro i
  cases order <;> apply ok

private theorem listed {xs : List Byte} (test : Language.all is_byte xs) :
    Valid (from_list xs) := by
  intro i
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [Language.all,Bool.and_eq_true] at test
    cases i with
    | zero => exact test.1
    | succ i => exact ih test.2 i

private theorem only {α} {b : Bool} {x y : α} (h : only_if b x = some y) :
    b = true ∧ x = y := by cases b <;> simp_all [only_if]

private theorem result {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : Language.bind x f = some y) : ∃ v, x = some v ∧ f v = some y := by
  cases x <;> simp_all [Language.bind]

private def Safe (l : Layout) :=
  ∀ n v xs, l.encode n v = some xs → Valid xs

private theorem left {b : Bool} {xs : Bytes} {e : Option Bytes}
    (h : cond b e none = some xs) : e = some xs := by
  cases b <;> first | contradiction | exact h

private theorem right {b : Bool} {xs : Bytes} {e : Option Bytes}
    (h : cond b none e = some xs) : e = some xs := by
  cases b <;> first | contradiction | exact h

private theorem pattern {t f n xs} (h : pattern_bytes t f n = some xs) : Valid xs := by
  obtain ⟨_,rfl⟩ := only h
  exact number

private theorem scalar {t ty l} (h : scalar_layout t ty = some l) : Safe l := by
  cases ty <;> simp only [scalar_layout] at h <;> try contradiction
  all_goals cases h
  all_goals intro n v xs enc
  case unit =>
    cases v <;> try contradiction
    cases enc
    intro i
    rfl
  case bool =>
    cases v <;> try contradiction
    cases enc
    exact number
  case float =>
    cases v <;> try contradiction
    simp only [float_layout] at enc
    exact pattern (left enc)
  case maybe_nan =>
    cases v <;> try contradiction
    case maybe_nan own b =>
      cases b <;> simp only [maybe_nan_layout] at enc
      · exact pattern (left enc)
      · exact pattern (right (left enc))
  all_goals
    cases v <;> try contradiction
    obtain ⟨_,rfl⟩ := only enc
    exact number

private theorem fields {fs : List Field} (ok : ∀ f ∈ fs, Safe f.layout)
    {n vs xs} (enc : encode_fields n fs vs = some xs) : Valid xs := by
  induction fs generalizing vs xs with
  | nil =>
    cases vs <;> try contradiction
    cases enc
    intro i
    rfl
  | cons f fs ih =>
    cases vs with
    | no_values => contradiction
    | next_value v rest =>
      rw [encode_fields] at enc
      obtain ⟨first,head,tail⟩ := Option.bind_eq_some_iff.mp enc
      obtain ⟨more,rest,done⟩ := Option.bind_eq_some_iff.mp tail
      cases Option.some.inj done
      exact patch _ (ok f (by simp) _ _ _ head) (ih (fun g h => ok g (by simp [h])) rest)

private def SafeShape (s : Shape) := ∀ fs ∈ s.variants, ∀ f ∈ fs, Safe f.layout

private theorem aggregate {t c s} (ok : SafeShape s) : Safe (aggregate_layout t c s) := by
  intro n v xs enc
  cases v <;> try contradiction
  case aggregate ty k vs =>
    change cond (same_type ty c) (encode_variant t c s n k vs) none = some xs at enc
    cases h : same_type ty c <;> simp only [h,Bool.cond_false,Bool.cond_true] at enc
    · contradiction
    rw [encode_variant] at enc
    obtain ⟨fs,atK,more⟩ := Option.bind_eq_some_iff.mp enc
    obtain ⟨bytes,body,tag⟩ := Option.bind_eq_some_iff.mp more
    have init := fields (ok fs (List.mem_of_getElem? atK)) body
    cases e : tag_of_variant s k with
    | none =>
      rw [e,with_tag] at tag
      exact (only tag).2 ▸ init
    | some j =>
      rw [e,with_tag] at tag
      cases Option.some.inj tag
      exact patch _ number init

private theorem zipped {α β γ : Type} {ys : List β} {Q : β → Prop} (xs : List α)
    (h : ∀ y ∈ ys, Q y) (fn : α → β → γ) {z} (mem : z ∈ pair_up fn xs ys) :
    ∃ a b, Q b ∧ z = fn a b := by
  induction xs generalizing ys with
  | nil => simp [pair_up] at mem
  | cons x xs ih =>
    cases ys with
    | nil => simp [pair_up] at mem
    | cons y ys =>
      rw [pair_up,List.mem_cons] at mem
      rcases mem with rfl | tail
      · exact ⟨x,y,h y (by simp),rfl⟩
      · exact ih (fun u hu => h u (by simp [hu])) tail

private theorem visited {α β : Type} {fn : α → Option β} {ys xs} {P : β → Prop}
    (safe : ∀ a b, fn a = some b → P b) (data : Language.traverse fn xs = some ys) :
    ∀ y ∈ ys, P y := by
  induction xs generalizing ys with
  | nil =>
    cases data
    simp
  | cons x xs ih =>
    rw [Language.traverse] at data
    obtain ⟨a,hit,tail⟩ := result data
    obtain ⟨rest,more,done⟩ := result tail
    cases Option.some.inj done
    exact List.forall_mem_cons.mpr ⟨safe _ _ hit,ih more⟩

private theorem array {l} (h : Safe l) (n : Nat) : SafeShape (array_shape l n) := by
  intro fs mem f hf
  change fs ∈ [elements l 0 n] at mem
  cases List.mem_singleton.mp mem
  suffices ∀ k m, f ∈ elements l k m → Safe f.layout from this 0 n hf
  intro k m
  induction m generalizing k with
  | zero => simp [elements]
  | succ m ih =>
    rw [elements,List.mem_cons]
    rintro (rfl | rest)
    · exact h
    · exact ih _ rest

private theorem layoutShape {D : Declarations} {g : Concrete → Option Layout}
    (ih : ∀ t l, g t = some l → Safe l)
    {t s} (ok : shape_by D g t = some s) : SafeShape s := by
  cases t <;> try contradiction
  case array_of =>
    rw [shape_by] at ok
    obtain ⟨l,h,eq⟩ := result ok
    cases Option.some.inj eq
    exact array (ih _ _ h) _
  case simd_of =>
    rw [shape_by] at ok
    obtain ⟨l,h,eq⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨t,_,e⟩ := result h
    cases Option.some.inj eq
    exact array (ih _ _ e) _
  case instance_of =>
    rw [shape_by] at ok
    obtain ⟨d,_,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨types,_,tail⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨layouts,found,eq⟩ := result tail
    have safe : ∀ fs ∈ layouts, ∀ l ∈ fs, Safe l :=
      visited (fun _ _ hs => visited ih hs) found
    rw [arrange] at eq
    obtain ⟨_,rfl⟩ := only eq
    intro fs hfs f hf
    rw [shape_from] at hfs
    obtain ⟨offsets,ls,good,rfl⟩ := zipped _ safe _ hfs
    obtain ⟨n,l,h,rfl⟩ := zipped _ good _ hf
    exact h

private theorem composite {D : Declarations} {g : Concrete → Option Layout}
    (ih : ∀ t l, g t = some l → Safe l)
    {t l} (h : composite_layout D g t = some l) : Safe l := by
  rw [composite_layout] at h
  obtain ⟨s,sh,eq⟩ := result h
  cases Option.some.inj eq
  obtain ⟨source,found,ok⟩ := result sh
  rw [if_small] at ok
  obtain ⟨_,rfl⟩ := only ok
  exact aggregate (layoutShape ih found)

private theorem restrict {l : Layout} (h : Safe l) (t : Target) (limit : Option (Nat × Nat)) :
    Safe (restricted t limit l) := by
  rcases limit with _ | ⟨start,stop⟩
  · exact h
  intro n v xs enc
  simp only [restricted] at enc
  obtain ⟨ys,old,checked⟩ := result enc
  rw [if_outside] at checked
  obtain ⟨_,_,ok⟩ := result checked
  obtain ⟨_,rfl⟩ := only ok
  exact h _ _ _ old

private theorem within (D : Declarations) (depth : Nat) :
    ∀ t l, layout_within D depth t = some l → Safe l := by
  induction depth with
  | zero => intro t l h; contradiction
  | succ n ih =>
    intro t l h
    cases t with
    | scalar ty => exact scalar h
    | maybe_uninit_of t =>
      rw [layout_within] at h
      obtain ⟨inner,_,eq⟩ := result h
      cases Option.some.inj eq
      intro nans v xs enc
      cases v <;> try contradiction
      case any_bytes own bytes =>
        change cond (same_type own t) (only_if _ _) none = some xs at enc
        obtain ⟨checks,rfl⟩ := only (left enc)
        simp only [Bool.and_eq_true] at checks
        exact listed checks.2
    | instance_of id args =>
      rw [layout_within] at h
      obtain ⟨defn,_,more⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨layout,old,eq⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨plain,made,back⟩ := result old
      cases Option.some.inj eq
      cases Option.some.inj back
      exact restrict (composite ih made) D.target defn.repr.valid
    | array_of | simd_of => exact composite ih h
    | a_const | witness_of => contradiction

/-- Applies to actual writes at every choice of NaN bits. This fact
    comes from the encoder and is independent of the destination type. -/
theorem encoded {D : Declarations} {t v n xs}
    (layout : HasLayout D t) (h : (layout_for D t).encode n v = some xs) : Valid xs :=
  within D _ _ _ layout _ _ _ h

end Rust.References.Octets
