-- Local: Keep initialized heap cells separate from unrelated call resources.
module

public import Rust.Logic.Typing.Storage.Linear
public import Rust.Proofs.Compatibility.References.Store

@[expose] public section
namespace Rust.Storage.Linear
open Rattle Rattle.Language Rattle.Assertions Rattle.Denotation
open Rattle.Triples Rattle.Triples.State Rattle.Sep.Statements Rust.References Rust.Transfers

variable {D : Declarations} {C : Type} {args : RegisterTypes}

/-- Resources accumulated from calls. A callee name is not an
    allocation identity. Record all values returned under a name
    and keep this history independent of later byte refinements. -/
structure Supply (C : Type) where
  stock : Pred C
  raw : Pred C
  erase : Entails stock raw
  issued : Nat → Option Value → Prop

def Supply.empty : Supply C := ⟨emp,emp,entails_refl _,fun _ _ => False⟩

def Supply.grow (bank : Supply C) (extra : Pred C) (stmt : Statement) (v : Value) : Supply C :=
  ⟨extra ∗ bank.stock,extra ∗ bank.raw,Assertions.frame (entails_refl _) bank.erase,
    fun id out => bank.issued id out ∨ (directEntry stmt = some id ∧ out = some v)⟩

def Supply.forget (bank : Supply C) : Supply C :=
  ⟨bank.raw,bank.raw,entails_refl _,bank.issued⟩
/-- A call can supply many different pointers over its dynamic lifetime.
    This list keeps each allocation and its decoding evidence separate. -/
structure Allocation where
  id : Nat
  -- A failed variant projection contributes no storage. Keep its
  -- entry so repeated calls still invalidate uniqueness.
  address : Option Pointer
  cell : Concrete
  saved : Option RecordedValues

def Allocation.entry (a : Allocation) : Nat × Option RecordedValues := (a.id,a.saved)

def Records (xs : RecordedValues) (v : Value) : Prop :=
  ∀ path w u, (path,w) ∈ xs → follow (some v) path = some u → u = w

def Allocation.valid (D : Declarations) (a : Allocation) (v : Value) :=
  HasType D a.cell v ∧ ∀ xs, a.saved = some xs → Records xs v

def reserved (C : Type) (D : Declarations) (c : Concrete) : Option Pointer → Pred C
  | some p => StorageFor C D c p
  | none => emp

def Allocation.bytes (C : Type) (D : Declarations) (a : Allocation) : Pred C :=
  reserved C D a.cell a.address

def Allocation.share (C : Type) (D : Declarations) (a : Allocation) : Pred C :=
  match a.saved with
  | none => a.bytes C D
  | some _ =>
    match a.address with
    | some p => ReferentAs C D a.cell (a.valid D) true (.ptr p)
    | none => emp

theorem Allocation.erase (a : Allocation) : Entails (a.share C D) (a.bytes C D) := by
  obtain ⟨id, _ | p, c, _ | fields⟩ := a <;> try exact entails_refl _
  simp only [share,bytes,reserved]
  rintro w r ⟨p,_,xs,⟨eq,aligned,_⟩,own⟩
  cases eq
  exact ⟨aligned,xs,own⟩

def inventory (f : Allocation → Pred C) (rest : Pred C) : List Allocation → Pred C
  | [] => rest
  | a :: as => f a ∗ inventory f rest as

theorem inventory.frame (f : Allocation → Pred C) (rest extra : Pred C) (xs : List Allocation) :
    inventory f (extra ∗ rest) xs = extra ∗ inventory f rest xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [inventory,inventory,ih]
    ac_rfl

theorem inventory.erase (xs : List Allocation) (rest : Pred C) :
    Entails (inventory (Allocation.share C D) rest xs) (inventory (Allocation.bytes C D) rest xs) := by
  induction xs with
  | nil => exact entails_refl _
  | cons a _ ih => exact Assertions.frame a.erase ih

def Allocates (args : RegisterTypes) (id : Nat) (cell : Concrete) (trail : Trail) :=
  ∃ path nz bounded, args.returns ⟨id,[]⟩ = .storage cell path trail nz bounded

theorem allocationOf_iff {s : Statement} {id : Nat} :
    allocationOf args s = some id ↔ directEntry s = some id ∧ ∃ c trail, Allocates args id c trail := by
  unfold allocationOf
  cases h : directEntry s with
  | none => simp
  | some i =>
    simp only [Bind.bind,Option.bind,Option.some.injEq]
    constructor
    · intro ok
      cases r : args.returns ⟨i,[]⟩ <;> rw [r] at ok <;> try contradiction
      case storage c path trail nz b =>
        cases ok
        exact ⟨rfl,c,trail,path,nz,b,r⟩
    · rintro ⟨rfl,c,trail,path,nz,b,r⟩
      rw [r]
      rfl

@[simp] theorem State.refined_deposits (q : State) (r : Refinements) :
    (q.refined r).deposits = q.deposits := by
  induction r with
  | nil => rfl
  | cons p _ ih => cases p <;> exact ih

def Contributes (D : Declarations) (args : RegisterTypes) (stmt : Statement) (extra : Pred C) (v : Value) :=
  ∀ id cell trail, directEntry stmt = some id → Allocates args id cell trail →
    ∃ p : Option Pointer, follow (some v) trail = p.map Value.ptr ∧ extra = reserved C D cell p

def allocationEntry (args : RegisterTypes) (e : Nat × Option RecordedValues) : Bool :=
  match args.returns ⟨e.1,[]⟩ with
  | .storage .. => true
  | _ => false

theorem logged {stmt : Statement} {q : State} {names}
    (ok : (q.afterCall stmt).deposits = some names) (args : RegisterTypes) :
    ∃ previous, q.deposits = some previous ∧ names.filter (allocationEntry args) =
      match allocationOf args stmt with
      | none => previous.filter (allocationEntry args)
      | some id => (id,none) :: previous.filter (allocationEntry args) := by
  cases key : directEntry stmt with
  | none =>
    simp only [State.afterCall,key] at ok
    exact ⟨names,ok,by simp [allocationOf,key]⟩
  | some id =>
    simp only [State.afterCall,key,Option.map_eq_some_iff] at ok
    obtain ⟨previous,h,rfl⟩ := ok
    refine ⟨previous,h,?_⟩
    cases r : args.returns ⟨id,[]⟩
    all_goals simp only [allocationOf,key,Bind.bind,Option.bind,List.filter_cons,allocationEntry,r]
    all_goals try rfl

/-- A disabled journal makes no claim about the history. When enabled,
    account for every publication of a qualifying pointer. In particular,
    no earlier instance can be silently replaced by the most recent one. -/
def Supply.Covers (D : Declarations) (args : RegisterTypes) (s : Supply C) (ds : Option Deposits) :=
  ∀ names, ds = some names → ∃ (xs : List Allocation) (rest : Pred C),
    xs.map Allocation.entry = names.filter (allocationEntry args) ∧
    s.stock = inventory (Allocation.share C D) rest xs ∧
    s.raw = inventory (Allocation.bytes C D) rest xs ∧
    ∀ id cell trail v, Allocates args id cell trail → s.issued id v →
      ∃ a ∈ xs, a.id = id ∧ a.cell = cell ∧ follow v trail = a.address.map Value.ptr

theorem Supply.idle {s : Supply C} : s.Covers D args none := by
  intro _ h
  contradiction

theorem Supply.start (cycles : Bool) :
    (Supply.empty (C := C)).Covers D args (if cycles then some [] else none) := by
  cases cycles
  · exact idle
  intro names eq
  cases eq
  exact ⟨[],emp,rfl,rfl,rfl,by intros; contradiction⟩

theorem Supply.Covers.grow {s : Supply C} {q : State} {stmt : Statement} {extra : Pred C} {v : Value}
    (h : s.Covers D args q.deposits) (provided : Contributes D args stmt extra v) :
    (s.grow extra stmt v).Covers D args (q.afterCall stmt).deposits := by
  intro names active
  obtain ⟨before,tracked,namesEq⟩ := logged active args
  rw [namesEq]
  obtain ⟨xs,rest,eq,stock,raw,prior⟩ := h _ tracked
  cases key : allocationOf args stmt with
  | none =>
    refine ⟨xs,extra ∗ rest,eq,?_,?_,?_⟩
    · rw [inventory.frame,← stock]; rfl
    · rw [inventory.frame,← raw]; rfl
    intro id cell trail out rule announced
    rcases announced with old | ⟨called,_⟩
    · exact prior _ _ _ _ rule old
    have same := allocationOf_iff.mpr ⟨called,cell,trail,rule⟩
    rw [key] at same
    contradiction
  | some id =>
    obtain ⟨call,c,trail,rule⟩ := allocationOf_iff.mp key
    obtain ⟨p,found,rfl⟩ := provided _ _ _ call rule
    let a : Allocation := ⟨id,p,c,none⟩
    refine ⟨a :: xs,rest,by rw [List.map_cons,eq]; rfl,?_,?_,?_⟩
    · rw [inventory,← stock]; rfl
    · rw [inventory,← raw]; rfl
    intro j cell result out other announced
    rcases announced with old | ⟨called,rfl⟩
    · obtain ⟨b,member,hit⟩ := prior _ _ _ _ other old
      exact ⟨_,.tail _ member,hit⟩
    obtain rfl := Option.some.inj (call.symm.trans called)
    obtain ⟨_,_,_,yes⟩ := rule
    obtain ⟨_,_,_,also⟩ := other
    rw [yes] at also
    cases also
    exact ⟨a,.head _,rfl,rfl,found⟩

def Supply.withStock (s : Supply C) (p : Pred C) (weaker : Entails p s.raw) : Supply C :=
  ⟨p,s.raw,weaker,s.issued⟩

theorem inventory.extract (f : Allocation → Pred C) (rest : Pred C) (left right : List Allocation)
    (a : Allocation) :
    inventory f rest (left ++ a :: right) = f a ∗ inventory f rest (left ++ right) := by
  induction left with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,inventory,ih]
    ac_rfl

/-- Two observations can use the same base address when the checked
    history contains a single invocation of the storage provider. -/
theorem Supply.Covers.sameRoot {s : Supply C} {q : State} {id cell a b}
    (h : s.Covers D args q.deposits) (slot : UniqueDeposit q id)
    (rule : Allocates args id cell []) (ha : s.issued id (some a))
    (hb : s.issued id (some b))
    : ∃ p, a = .ptr p ∧ b = .ptr p := by
  obtain ⟨xs,_,eq,_,_,all⟩ := h _ slot.split
  obtain ⟨_,_,_,declared⟩ := (show Allocates args id cell [] from rule)
  have enabled : allocationEntry args (id,slot.prior) = true := by
    simp [allocationEntry,declared]
  rw [List.filter_append,List.filter_cons_of_pos enabled] at eq
  obtain ⟨left,tail,rfl,before,cut⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨entry,right,rfl,_,after⟩ := List.map_eq_cons_iff.mp cut
  have sole : ∀ other ∈ left ++ entry :: right, other.id = id → other = entry := by
    intro other mem key
    apply Classical.byContradiction
    intro different
    have remaining : other ∈ left ++ right := by
      simp only [List.mem_append,List.mem_cons] at mem ⊢
      exact mem.imp_right (fun hit => hit.resolve_left different)
    have history := List.mem_map_of_mem (f := Allocation.entry) remaining
    rw [List.map_append,before,after,← List.filter_append] at history
    exact slot.unique _ (List.mem_filter.mp history).1 key
  obtain ⟨aa,ma,ka,_,va⟩ := all _ _ _ _ rule ha
  obtain ⟨bb,mb,kb,_,vb⟩ := all _ _ _ _ rule hb
  rw [sole _ ma ka] at va
  rw [sole _ mb kb] at vb
  change some a = entry.address.map Value.ptr at va
  change some b = entry.address.map Value.ptr at vb
  cases address : entry.address with
  | none => simp [address] at va
  | some p => exact ⟨p,by simpa [address] using va,by simpa [address] using vb⟩

/-- Focusing an allocation exposes its share and a frame which also
    contains every other initialized allocation. An update changes only
    this share. In particular, old publications keep exactly their
    original identity and raw-byte guarantee. -/
theorem Supply.Covers.locate {s : Supply C} {q : State} {id cell trail v w}
    (h : s.Covers D args q.deposits) (slot : UniqueDeposit q id)
    (rule : Allocates args id cell trail) (issued : s.issued id v) (get : follow v trail = some w) :
    ∃ (p : Pointer) (rest : Pred C), w = .ptr p ∧
      s.stock = Allocation.share C D ⟨id,some p,cell,slot.prior⟩ ∗ rest ∧
      ∀ fields : RecordedValues,
        let next := Allocation.share C D ⟨id,some p,cell,some fields⟩ ∗ rest
        ∃ forget : Entails next s.raw, (s.withStock next forget).Covers D args (slot.replace fields).deposits := by
  obtain ⟨xs,rest,eq,stock,raw,all⟩ := h _ slot.split
  have enabled (old : Option RecordedValues) : allocationEntry args (id,old) = true := by
    obtain ⟨_,_,_,hit⟩ := rule
    simp [allocationEntry,hit]
  rw [List.filter_append,List.filter_cons_of_pos (enabled _)] at eq
  obtain ⟨left,tail,rfl,before,cut⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨item,right,rfl,selected,after⟩ := List.map_eq_cons_iff.mp cut
  obtain ⟨key,p,ty,old⟩ := item
  obtain ⟨keq,oeq⟩ := Prod.mk.inj (show (key,old) = (id,slot.prior) from selected)
  subst key old
  obtain ⟨a,mem,hit,typed,selected⟩ := all _ _ _ _ rule issued
  have same : a = ⟨id,p,ty,slot.prior⟩ := by
    simp only [List.mem_append,List.mem_cons] at mem
    apply Classical.byContradiction
    intro missing
    have inList : a ∈ left ++ right := by simp only [List.mem_append]; exact mem.imp_right (fun x => x.resolve_left missing)
    have known := List.mem_map_of_mem (f := Allocation.entry) inList
    rw [List.map_append,before,after] at known
    rw [← List.filter_append] at known
    exact slot.unique _ (List.mem_filter.mp known).1 hit
  subst a
  change ty = cell at typed
  subst ty
  rw [get] at selected
  change some w = p.map Value.ptr at selected
  obtain _ | p := p
  · contradiction
  cases selected
  refine ⟨p,inventory (Allocation.share C D) rest (left ++ right),rfl,?_,?_⟩
  · rw [stock,inventory.extract]
  intro fields
  let saved : Allocation := ⟨id,some p,cell,some fields⟩
  let xs := left ++ saved :: right
  have sameRaw : s.raw = inventory (Allocation.bytes C D) rest xs := by
    unfold xs
    rw [raw,inventory.extract,inventory.extract]
    rfl
  refine ⟨?_,?_⟩
  · rw [sameRaw]
    have weaker := inventory.erase (D := D) xs rest
    unfold xs at weaker
    rw [inventory.extract] at weaker
    exact weaker
  intro names active
  cases active
  refine ⟨xs,rest,?_,?_,sameRaw,?_⟩
  · simp only [xs,List.map_append,before,List.map_cons,after,List.filter_append,List.filter_cons_of_pos (enabled _)]
    rfl
  · exact (inventory.extract (Allocation.share C D) rest left right saved).symm
  intro j c result val alloc has
  obtain ⟨b,member,kept⟩ := all _ _ _ _ alloc has
  simp only [List.mem_append,List.mem_cons] at member
  rcases member with mem | rfl | mem
  · exact ⟨b,List.mem_append_left _ mem,kept⟩
  · exact ⟨saved,List.mem_append_right _ (.head _),kept⟩
  · exact ⟨b,List.mem_append_right _ (.tail _ mem),kept⟩

end Rust.Storage.Linear
