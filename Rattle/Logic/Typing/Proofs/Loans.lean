-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Correspondence for rattle/logic/typing/src/{Loans,Proofs/Loans}.antt.
module

public import Rattle.Logic.Typing.Fits

@[expose] public section
namespace Rattle.Typing

theorem in_with_variant (k : Nat) (part L : Loans)
    : part = in_variant k (with_variant k part L) := by
  induction k generalizing L with
  | zero => rfl
  | succ _ ih => exact ih (below .right L)

theorem marks_with_variant (k : Nat) (part L : Loans)
    : marks L = marks (with_variant k part L) := by
  cases k <;> rfl

private theorem only_marks (rs : List Key) (path : List Side)
    : marks_at path (.only rs) = marks (.only rs) := by
  induction path with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem anywhere_false (deep : Bool) (t : Trouble) (L : Loans)
    : anywhere deep t L = false
      ↔ ∀ path, Sees deep path → has t (marks_at path L) = false := by
  induction L with
  | only rs =>
      constructor
      · intro h p _
        rw [only_marks]
        exact h
      · exact fun h => h [] trivial
  | node m a b c ha hb hc =>
      simp only [anywhere, Bool.or_eq_false_iff, Bool.and_eq_false_iff, ha, hb, hc]
      constructor
      · rintro ⟨here, l, r, back⟩ (_ | ⟨s, p⟩) seen
        · exact here
        cases s with
        | left => exact l p seen
        | right => exact r p seen
        | behind =>
            rcases back with h | h
            · exact absurd seen.1 (by simp [h])
            · exact h p seen.2
      · intro h
        refine ⟨h [] trivial, fun p v => h (.left :: p) v, fun p v => h (.right :: p) v, ?_⟩
        cases deep
        · exact .inl rfl
        · exact .inr fun p v => h (.behind :: p) ⟨rfl, v⟩

theorem any_of_false (deep : Bool) (ts : List Trouble) (L : Loans)
    : any_of deep ts L = false ↔ Without deep ts L := by
  induction ts with
  | nil => exact ⟨fun _ => ⟨fun _ _ => trivial⟩, fun _ => rfl⟩
  | cons t ts ih =>
      rw [any_of, Bool.or_eq_false_iff, anywhere_false, ih]
      exact ⟨fun ⟨a,b⟩ => ⟨fun p v => ⟨a p v,b.at_path p v⟩⟩,
        fun h => ⟨fun p v => (h.at_path p v).1, ⟨fun p v => (h.at_path p v).2⟩⟩⟩

private theorem sees_all (p : List Side) : Sees true p := by
  induction p with
  | nil => trivial
  | cons s _ ih => cases s <;> first | exact ih | exact ⟨rfl, ih⟩

theorem whole_behind_iff (L : Loans) : is_whole_behind L = true ↔ IsWholeBehind L := by
  induction L with
  | only rs =>
      refine ⟨fun _ p q => ?_,fun _ => rfl⟩
      rw [only_marks]
      exact ⟨rfl,rfl,trivial⟩
  | node m a b c ha hb hc =>
      simp only [is_whole_behind, Bool.and_eq_true, Bool.not_eq_true', any_of_false, ha,
        hb, hc]
      constructor
      · rintro ⟨h, l, r, back⟩ (_ | ⟨s, p⟩) q
        · exact h.at_path q (sees_all q)
        cases s with
        | left => exact l p q
        | right => exact r p q
        | behind => exact back p q
      · intro h
        exact ⟨⟨fun p _ => h [] p⟩,fun p => h (.left :: p),fun p => h (.right :: p),
          fun p => h (.behind :: p)⟩

theorem settled_iff (L : Loans) : is_settled L = true ↔ IsSettled L := by
  induction L with
  | only _ => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | node m a b c ha hb hc =>
      simp only [is_settled, IsSettled, IsIntact, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', any_of_false, ha, hb, hc, and_assoc]

-- The premise of IsSpare.current_spare uses membership in Lean and
-- Boolean tests in Loans.antt. Neither formulation requires unique keys.
theorem live_keys_iff (keys : List Key) (live : List Live)
    : (∀ k, has_key keys k = true → is_live_key k live = true)
      ↔ (∀ k ∈ keys, ∃ a, (k,a) ∈ live) := by
  simp [has_key,is_live_key,Prod.exists]

private theorem only_at (rs : List Key) (p : List Side) (L : Loans)
    (h : has_only rs L = true)
    : marks_fit (marks_at p L) (marks (.only rs)) = true
      ∧ (marks_at p L).exact = (marks (.only rs)).exact := by
  induction L generalizing p with
  | only xs =>
      rw [only_marks]
      exact ⟨by simpa [marks_fit,marks,keys_fit,has_only,has] using h, rfl⟩
  | node m a b c ha hb hc =>
      simp only [has_only, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
      obtain ⟨⟨⟨fit,empty,guard⟩,l⟩,r,back⟩ := h
      match p with
      | [] =>
          refine ⟨fit,?_⟩
          change m.exact = ⟨false,none⟩
          have absent : m.exact.guard = none := by simpa using guard
          rw [← empty,← absent]
      | .left :: t => exact ha t l
      | .right :: t => exact hb t r
      | .behind :: t => exact hc t back

private theorem loans_fit_at (p : List Side) (L K : Loans) (h : loans_fit L K = true)
    : marks_fit (marks_at p L) (marks_at p K) = true
      ∧ (marks_at p L).exact = (marks_at p (with_exact L K)).exact := by
  induction K generalizing p L with
  | only rs =>
      rw [with_exact,only_marks]
      exact only_at rs p L h
  | node m a b c ha hb hc =>
      simp only [loans_fit, Bool.and_eq_true] at h
      match p with
      | [] => exact ⟨h.1.1,rfl⟩
      | .left :: t => exact ha t (below .left L) h.1.2
      | .right :: t => exact hb t (below .right L) h.2.1
      | .behind :: t => exact hc t (below .behind L) h.2.2

private theorem among_more {E : Atoms} {xs ys : List Key} {α : Rattle.Ownership.Lifetime}
    (h : keys_fit xs ys = true)
    : IsAmong E xs α → IsAmong E ys α := by
  simp [keys_fit,has_key] at h
  intro ok
  cases ok with
  | still_out k mem ends => exact .still_out k (h k mem) ends
  | expired a mem ends => exact .expired a mem ends

-- The Boolean check alone forgets the exact marks. Upstream compares
-- (loans_fit L K, with_exact L K) with (true, K).
def FitsByComputing (L K : Loans) := (loans_fit L K,with_exact L K) = (true,K)

theorem fits_computed (E : Atoms) (L K : Loans) (h : FitsByComputing L K)
    : Fits E L E K := by
  obtain ⟨ok,exactMarks⟩ := Prod.mk.inj h
  constructor
  intro p
  obtain ⟨fit,same⟩ := loans_fit_at p L K ok
  rw [exactMarks] at same
  simp only [marks_fit, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at fit
  obtain ⟨⟨w,r⟩,moved,broken⟩ := fit
  refine ⟨fun _ => among_more w, fun _ => among_more r, ?_, ?_,
    congrArg Exact.guard same, fun _ _ _ => id⟩
  · simp only [has,Bool.or_eq_true,same] at moved ⊢
    exact fun h => h.elim (fun t => moved.resolve_left (by simp [t])) Or.inr
  · intro b
    exact broken.resolve_left (by simp [show (marks_at p L).may_be_broken = true from b])

open Rattle.Ownership

def still_live (key : Key) (live : List Live) := live.filter (·.1 != key)

def now_ended (key : Key) : List Live → List Nat → List Nat
  | [], ended => ended
  | (k,a) :: rest, ended =>
      if k == key then a :: now_ended key rest ended else now_ended key rest ended

def end_key (key : Key) (E : Atoms) :=
  {E with live := still_live key E.live, ended := now_ended key E.live E.ended}

-- Preserve the order used to assemble a guard's spare token.
def now_live (new : Live) : List Live → List Live
  | [] => [new]
  | entry :: rest =>
      if new.1 < entry.1 then entry :: now_live new rest else new :: entry :: rest

def begin_key (new : Live) (E : Atoms) := {E with live := now_live new E.live}

private theorem ends_iff (live : List Live) (k : Key) (α : Lifetime)
    : EndsBy live k α ↔ (∃ a, (k,a) ∈ live ∧ α ⊑ [a]) ∨ k = forever := by
  induction live with
  | nil => simp [EndsBy]
  | cons entry rest ih =>
      rcases entry with ⟨i,a⟩
      simp only [EndsBy,ih,List.mem_cons,Prod.mk.injEq]
      grind

private theorem stays_live (new e : Live) (live : List Live) (mem : e ∈ live)
    : e ∈ now_live new live := by
  induction live with
  | nil => contradiction
  | cons first rest ih =>
      simp only [now_live]
      split <;> simp only [List.mem_cons] at * <;> grind

private theorem spare_insert {keys : List Key} (new : Live) (live : List Live)
    (absent : new.1 ∉ keys) (most : Nat) (τ : Token)
    : spare_of most keys live τ = spare_of most keys (now_live new live) τ := by
  rcases new with ⟨k,a⟩
  induction live with
  | nil => simp [now_live,spare_of,absent]
  | cons e rest ih =>
      rcases e with ⟨i,b⟩
      simp only [now_live]
      split
      · simp only [spare_of,← ih]
      · simp only [spare_of,ite_eq_right absent]

theorem fits_begin (E : Atoms) (new : Live) (fresh : is_live_key new.1 E.live = false)
    (L : Loans)
    : Fits E L (begin_key new E) L := by
  have more (keys : List Key) (α : Lifetime) :
      IsAmong E keys α → IsAmong (begin_key new E) keys α := by
    rintro (⟨k,mem,ends⟩ | ⟨a,mem,le⟩)
    · apply IsAmong.still_out k mem
      rw [ends_iff] at ends ⊢
      exact ends.imp_left fun ⟨a,h,l⟩ => ⟨a,stays_live new _ _ h,l⟩
    · exact .expired a mem le
  constructor
  intro p
  refine ⟨more _,more _,id,id,rfl,?_⟩
  rintro keys s _ (⟨all,rfl⟩ | ⟨a,mem,le⟩)
  · refine .current_spare (fun k h => ?_) (spare_insert new _ ?_ _ _)
    · obtain ⟨b,hb⟩ := all k h
      exact ⟨b,stays_live new _ _ hb⟩
    · intro h
      have live := (live_keys_iff _ _).mpr all new.1 (by simpa [has_key] using h)
      simp [fresh] at live
  · exact .stale_spare a mem le

private theorem now_ended_mem (key : Key) (live : List Live) (ended : List Nat) (a : Nat)
    : a ∈ now_ended key live ended ↔ (key,a) ∈ live ∨ a ∈ ended := by
  induction live with
  | nil => simp [now_ended]
  | cons e rest ih =>
      rcases e with ⟨i,b⟩
      by_cases h : i = key
      · subst i; simp [now_ended,ih,or_assoc]
      · simp [now_ended,h,Ne.symm h,ih]

private theorem among_after_end (E : Atoms) (key : Key) (keys : List Key)
    (real : forever ≠ key) (α : Lifetime)
    : IsAmong E keys α → IsAmong (end_key key E) (without_key key keys) α := by
  have kept (k : Key) (ne : k ≠ key) (mem : k ∈ keys) : k ∈ without_key key keys := by
    induction keys with
    | nil => contradiction
    | cons i rest ih =>
        by_cases h : i = key
        · subst i; simp [without_key,ne] at mem ⊢; exact ih mem
        · simp [without_key,h] at mem ⊢; exact mem.imp_right ih
  rintro (⟨k,mem,ends⟩ | ⟨a,mem,le⟩)
  · rw [ends_iff] at ends
    rcases ends with ⟨a,live,le⟩ | rfl
    · by_cases eq : k = key
      · subst k; exact .expired a ((now_ended_mem ..).mpr (.inl live)) le
      · exact .still_out k (kept k eq mem) ((ends_iff ..).mpr (.inl
          ⟨a,by simp [end_key,still_live,live,eq],le⟩))
    · exact .still_out forever (kept forever real mem) ((ends_iff ..).mpr (.inr rfl))
  · exact .expired a ((now_ended_mem ..).mpr (.inr mem)) le

private theorem spare_expires (key : Key) (keys : List Key) (a most : Nat)
    (live : List Live) (τ : Token) (held : key ∈ keys) (mem : (key,a) ∈ live)
    : a ∈ (spare_of most keys live τ).lifetime := by
  induction mem with
  | head => simp [spare_of,held,with_atom]
  | tail x _ ih =>
      rcases x with ⟨i,b⟩
      by_cases h : i ∈ keys <;> simp [spare_of,h,with_atom,ih]

private theorem spare_remove (key : Key) (keys : List Key) (most : Nat) (live : List Live)
    (τ : Token) (absent : key ∉ keys)
    : spare_of most keys live τ = spare_of most keys (still_live key live) τ := by
  induction live with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨i,a⟩
      unfold still_live at *
      by_cases h : i = key <;> simp [h,absent,spare_of,ih]

private theorem spare_after_end (E : Atoms) (key : Key) (keys : List Key) (s : Token)
    (h : IsSpare E keys s)
    : IsSpare (end_key key E) keys s := by
  cases h with
  | stale_spare a mem le => exact .stale_spare a ((now_ended_mem ..).mpr (.inr mem)) le
  | current_spare all eq =>
      subst s
      by_cases mem : key ∈ keys
      · obtain ⟨a,live⟩ := all key mem
        apply IsSpare.stale_spare a ((now_ended_mem ..).mpr (.inl live))
        intro b hb
        obtain rfl : b = a := by simpa using hb
        exact spare_expires key keys b _ _ _ mem live
      · refine .current_spare ?_ (spare_remove key keys _ _ _ mem)
        intro k hk
        obtain ⟨a,live⟩ := all k hk
        have ne : k ≠ key := fun e => mem (e ▸ hk)
        exact ⟨a,by simp [end_key,still_live,live,ne]⟩

private theorem ended_at (key : Key) (p : List Side) (L : Loans)
    : marks_at p (after_end key L)
      = {
        marks_at p L with
          writers := without_key key (marks_at p L).writers
          readers := without_key key (marks_at p L).readers
      } := by
  induction p generalizing L with
  | nil => cases L <;> rfl
  | cons s p ih =>
      have step : below s (after_end key L) = after_end key (below s L) := by
        cases L <;> cases s <;> rfl
      simp only [marks_at, step, ih]

theorem fits_end (E : Atoms) (key : Key) (L : Loans) (real : forever ≠ key)
    : Fits E L (end_key key E) (after_end key L) := by
  constructor
  intro p
  rw [ended_at]
  exact ⟨among_after_end E key _ real,among_after_end E key _ real,id,id,rfl,
    fun keys s _ => spare_after_end E key keys s⟩

end Rattle.Typing
