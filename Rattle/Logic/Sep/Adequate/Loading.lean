-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Inverting both passes of the static loader. See sep/src/State/Initial.antt.
module

public import Rattle.Logic.Sep.Adequate.Start

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Memory
  Rattle.Triples Rattle.Triples.State Rattle.Ownership
open Rattle.Triples.State.Fresh (Bank view)

variable {C : Type} {m : RunClaims} {p : Program} {z : Placement p.declarations.target}
  {mem : Memory} {item : Static} {items : List Static}

def static_from (p : Program) (z : Placement p.declarations.target) (id : StaticId) :=
  (position_of id p.statics).map fun i => pointer_into i (z.of_static id)

def initial_bytes (p : Program) (z : Placement p.declarations.target) (item : Static)
    (c : Context) (l : Layout) :=
  Language.bind (value_of_constant p z item.id c item.initial)
    (l.encode (z.of_nans item.id))

structure Loaded (p : Program) (z : Placement p.declarations.target) (item : Static) where
  env : Environment
  layout : Layout
  bytes : Bytes
  terms : instantiate p.declarations ⟨0,item.terms⟩ [] = some env
  laid_out : type_layout ⟨p.declarations,env⟩ item.type = some layout
  encoded : initial_bytes p z item ⟨p.declarations,env⟩ layout = some bytes
  nonzero : 0 < z.of_static item.id
  aligned : z.of_static item.id % layout.align = 0
  fits : z.of_static item.id + layout.size < address_space p.declarations.target

def Loaded.block (x : Loaded p z item) : Block :=
  let r := range (z.of_static item.id) x.layout.size
  {
    new_block (.static item.id) r (overwrite r x.bytes (fun _ => .uninit)) with
      writable := item.writable
  }

def DisjointBlocks (a b : Block) :=
  a.kind ≠ b.kind ∧ ∀ i, has_address a i = true → has_address b i = true → False

inductive LoadedList (p : Program) (z : Placement p.declarations.target)
    : List Static → Memory → Prop where
  | nil : LoadedList p z [] []
  | cons {item : Static} {items : List Static} {mem : Memory} (x : Loaded p z item)
    : (∀ b ∈ mem, DisjointBlocks x.block b) → LoadedList p z items mem
      → LoadedList p z (item :: items) (x.block :: mem)

private theorem checked {n : Nat} {test : Nat → Bool} (ok : all_below n test = true)
    {j} (lt : j < n)
    : test j = true := by
  induction n with
  | zero => contradiction
  | succ n ih =>
      rw [all_below,Bool.and_eq_true] at ok
      by_cases e : j = n
      · exact e.symm ▸ ok.1
      exact ih ok.2 (by omega)

private theorem clear_of {b : Block} {r : Range} (ok : is_clear_of r b = true)
    {i} (old : has_address b i = true) (new : in_range r i = true)
    : False := by
  have live : b.live = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp old).1).1
  have prev : in_range b.addresses i = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp old).1).2
  simp [in_range,leb,ltb,end_of] at prev new
  have yes : overlap b.addresses r = true := by simp [overlap,ltb,end_of]; omega
  simp [is_clear_of,live,yes] at ok
  have no := checked ok (j := i - r.start) (by omega)
  simp [Nat.add_sub_of_le new.1,old] at no

private theorem every {test : Block → Bool} (h : Language.all test mem = true)
    {b} (hb : b ∈ mem)
    : test b = true := by
  induction mem with
  | nil => contradiction
  | cons a l ih =>
      rw [Language.all,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hb with rfl|e
      · exact h.1
      exact ih h.2 e

private theorem bound {α β : Type} {a : Result α} {f : α → Result β} {b : β}
    (h : (a >>= f) = .done b)
    : ∃ x, a = .done x ∧ f x = .done b := by
  cases a with
  | done x => exact ⟨x,rfl,h⟩
  | _ => contradiction

private theorem value {α : Type} {x : Option α} {v} (h : required x = .done v)
    : x = some v := by cases x <;> cases h; rfl

private theorem allowed {x : Bool} {v} (h : Memory.assume x = .done v) : x = true := by
  cases x <;> cases h; rfl

private theorem added {later : Memory}
    (h : add_static p z (initial_bytes p z) item mem = .done later)
    : ∃ x : Loaded p z item,
        later = mem ++ [x.block] ∧ ∀ b ∈ mem, DisjointBlocks b x.block := by
  rw [add_static] at h
  obtain ⟨_,fresh,h⟩ := bound h
  obtain ⟨env,envOk,h⟩ := bound h
  obtain ⟨l,layout,h⟩ := bound h
  obtain ⟨bytes,encoded,h⟩ := bound h
  obtain ⟨a,alloc,eq⟩ := bound h
  rw [allocate] at alloc
  obtain ⟨_,pos,alloc⟩ := bound alloc
  obtain ⟨_,fits,alloc⟩ := bound alloc
  obtain ⟨_,clear,done⟩ := bound alloc
  cases done
  cases eq
  have loc := allowed pos
  have size := allowed fits
  simp [ltb,eqb,new_block,range,end_of] at loc size
  let x : Loaded p z item := ⟨env,l,bytes,value envOk,value layout,value encoded,
    loc.1,loc.2,size⟩
  refine ⟨x,rfl,?_⟩
  intro b hb
  constructor
  · intro same
    change b.kind = .static item.id at same
    unfold require at fresh
    cases test : Language.all (fun old => !(holds_static item.id old)) mem <;> rw [test] at fresh <;> try contradiction
    have no := every test hb
    simp [holds_static,same,eqb] at no
  · intro i old new
    apply clear_of (every (allowed clear) hb) old
    simpa [Loaded.block,has_address,new_block,Language.any] using new

private theorem loaded_suffix {later : Memory}
    (h : add_statics p z (initial_bytes p z) items mem = .done later)
    : ∃ tail,
        later = mem ++ tail
        ∧ LoadedList p z items tail
        ∧ ∀ b ∈ mem, ∀ c ∈ tail, DisjointBlocks b c := by
  induction items generalizing mem with
  | nil =>
      cases h
      exact ⟨[],by simp,.nil,by simp⟩
  | cons item items ih =>
      rw [add_statics] at h
      obtain ⟨_,one,h⟩ := bound h
      obtain ⟨x,rfl,fresh⟩ := added one
      obtain ⟨tail,e,t,apart⟩ := ih h
      refine ⟨x.block :: tail,by simp [e],.cons x (apart _ (by simp)) t,?_⟩
      intro b hb c hc
      rcases List.mem_cons.mp hc with rfl|l
      · exact fresh _ hb
      exact apart _ (by simp [hb]) _ l

theorem loaded (h : initial_memory p z = .done mem) : LoadedList p z p.statics mem := by
  unfold initial_memory at h
  obtain ⟨_,_,h⟩ := bound h
  obtain ⟨tail,eq,g,_⟩ := loaded_suffix h
  simpa [eq] using g

namespace LoadedList

theorem lookup (h : LoadedList p z items mem) {j : Nat} {b} (get : mem[j]? = some b)
    : ∃ item,
      ∃ x : Loaded p z item, b = x.block ∧ position_of item.id items = some j := by
  induction h generalizing j with
  | nil => simp at get
  | @cons item items mem x apart h ih =>
      cases j with
      | zero =>
          cases get
          exact ⟨item,x,rfl,by simp [position_of,eqb]⟩
      | succ j =>
          change mem[j]? = some b at get
          obtain ⟨other,y,rfl,pos⟩ := ih get
          have diff : item.id ≠ other.id := fun e =>
            (apart _ (List.mem_of_getElem? get)).1 (congrArg BlockKind.static e)
          exact ⟨other,y,rfl,by simp [position_of,eqb,diff,pos,Language.bind]⟩

theorem exists_block (h : LoadedList p z items mem) {id j}
    (pos : position_of id items = some j)
    : ∃ b, mem[j]? = some b ∧ b.kind = .static id := by
  induction h generalizing j with
  | nil => contradiction
  | @cons item items mem x _ _ ih =>
      by_cases e : item.id = id
      · subst id; simp [position_of,eqb] at pos
        subst j
        exact ⟨_,rfl,rfl⟩
      simp [position_of,eqb,e] at pos
      cases g : position_of id items <;> rw [g] at pos <;> try contradiction
      cases pos
      obtain ⟨b,eq,kind⟩ := ih g
      exact ⟨b,eq,kind⟩

private theorem located {j a} (live : occupies (shapes mem) j a = true)
    : ∃ b, mem[j]? = some b ∧ has_address b a = true := by
  cases e : mem[j]? with
  | none => simp [occupies,shapes,e] at live
  | some b =>
      refine ⟨b,rfl,?_⟩
      simpa [occupies,shapes,e,has_address] using live

theorem apart (h : LoadedList p z items mem) : AreApart (shapes mem) := by
  intro i j a u v
  obtain ⟨b,eb,hb⟩ := located u
  obtain ⟨c,ec,hc⟩ := located v
  clear u v
  induction h generalizing i j with
  | nil => simp at eb
  | cons x dis _ ih =>
      cases i <;> cases j
      · rfl
      · cases eb
        exact False.elim ((dis c (List.mem_of_getElem? (by exact ec))).2 a hb hc)
      · cases ec
        exact False.elim ((dis b (List.mem_of_getElem? (by exact eb))).2 a hc hb)
      · exact congrArg Nat.succ (ih _ _ eb ec)

theorem complete (h : LoadedList p z items mem) (t)
    : Complete (fun i => label_of (shapes mem i)) t [] := by
  intro b r id found
  cases e : mem[b]? with
  | none => simp [shapes,e,label_of] at found
  | some x =>
      obtain ⟨_,y,rfl,_⟩ := h.lookup e
      simp [shapes,e,label_of,Loaded.block,new_block] at found

theorem pointers (h : LoadedList p z p.statics mem)
    (agree : ∀ id q, m.static_pointer id = some q → static_from p z id = some q)
    : StaticsPlaced m (fun i => label_of (shapes mem i)) := by
  intro id q eq
  obtain ⟨j,atJ,rfl⟩ := Option.map_eq_some_iff.mp (agree id q eq)
  obtain ⟨b,get,kind⟩ := h.exists_block atJ
  refine ⟨⟨j,b.addresses,by simp [shapes,get,label_of,kind]⟩,?_⟩
  intro l r label
  cases e : mem[l]? with
  | none => simp [shapes,e,label_of] at label
  | some b =>
      obtain ⟨item,x,rfl,pos⟩ := h.lookup e
      simp [shapes,e,label_of,Loaded.block,new_block] at label
      obtain ⟨rfl,rfl⟩ := label
      rw [pos] at atJ
      cases atJ
      rfl

end LoadedList
end Rattle.Sep.Adequate
