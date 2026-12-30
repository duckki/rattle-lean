-- Local: Agreement on the origins a suffix can observe.
module

public import Rust.Proofs.Coverage.EnvSupport

@[expose] public section
namespace Rust.Coverage.FlowCheck.Live
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow
open Rattle.Language (Function Local)
open Rattle.Typing (Side Key)

variable {s : Source} {a b : Environment} {i : Local}

/-- A join can forget a local only as a whole. All fields and paths
    of every observed local agree, including absent components, expired
    origins and each of the additional lifetime bounds. -/
structure At (s : Source) (a b : Environment) (i : Local) : Prop where
  lookup : ∀ p, a.lookup (i,p) = b.lookup (i,p)
  absent : ∀ p, a.absent (i,p) = b.absent (i,p)
  lenders : ∀ p, a.lenders (i,p) s.kind = b.lenders (i,p) s.kind

/-- Active keys and stored loans are global, even after the last use
    of their original holders. -/
structure Common (a b : Environment) : Prop where
  active : a.active = b.active
  pins : a.pins = b.pins
  holes : a.holes = b.holes
  layout : a.unfoldings = b.unfoldings
  recent : a.recent = b.recent
  scope : a.scope = b.scope
  renewals : a.renewals = b.renewals

structure Related (s : Source) (a b : Environment) (live : List Local) : Prop extends Common a b where
  localAt : ∀ i ∈ live, At s a b i
  /-- A later indirect store can follow every link of an active loan
      chain, including owners that have no further direct reads. -/
  onLoan : ∀ k u, a.active k = some u → At s a b u.loan.owner

theorem At.trans {c} (h : At s a b i) (k : At s b c i) : At s a c i :=
  ⟨fun p => (h.lookup p).trans (k.lookup p),fun p => (h.absent p).trans (k.absent p),
    fun p => (h.lenders p).trans (k.lenders p)⟩

theorem Related.trans {c xs} (h : Related s a b xs) (k : Related s b c xs) :
    Related s a c xs :=
  ⟨⟨h.active.trans k.active,h.pins.trans k.pins,h.holes.trans k.holes,h.layout.trans k.layout,h.recent.trans k.recent,
    h.scope.trans k.scope,h.renewals.trans k.renewals⟩,
    fun i mem => (h.localAt i mem).trans (k.localAt i mem),
    fun key u hit => (h.onLoan key u hit).trans (k.onLoan key u (h.active ▸ hit))⟩

theorem Common.ready {o} (h : Common a b) : Ready a o ↔ Ready b o := by
  simp only [Ready,h.active]

theorem At.via {p m} (h : At s a b i) (keys : Common a b) :
    ViaSlot s a (i,p) m ↔ ViaSlot s b (i,p) m := by
  simp only [ViaSlot,h.lookup,keys.ready]

theorem At.through {p q m} (h : At s a b i) (keys : Common a b) :
    Through s a i m p q ↔ Through s b i m p q := by
  induction q generalizing p with
  | nil => rfl
  | cons side q ih => cases side <;> simp only [Through,h.via keys,ih]

theorem derefs {pre path t} (mem : t ∈ dereferences i pre path) : t.1 = i := by
  induction path generalizing pre with
  | nil => contradiction
  | cons side path ih =>
    cases side <;> simp only [dereferences,List.mem_cons] at mem
    · exact ih mem
    · exact ih mem
    · rcases mem with rfl | mem
      · rfl
      exact ih mem

theorem At.lookupAt {t : Slot} (h : At s a b i) (eq : t.1 = i) :
    a.lookup t = b.lookup t := by subst i; exact h.lookup t.2

theorem any_eq {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.any_cons,List.any_cons,h _ (.head _),ih fun i mem => h i (.tail _ mem)]

theorem all_eq {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons,List.all_cons,h _ (.head _),ih fun i mem => h i (.tail _ mem)]

theorem filterMap_eq {α β : Type} {l : List α} {p q : α → Option β} (h : ∀ x ∈ l, p x = q x) :
    l.filterMap p = l.filterMap q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons,List.filterMap_cons,h _ (.head _),ih fun i mem => h i (.tail _ mem)]

theorem At.parents {p q} (h : At s a b i) :
    Flow.parents a i p q = Flow.parents b i p q := by
  apply filterMap_eq
  exact fun _ mem => h.lookupAt (derefs mem)

theorem At.orig {l : Loan} (h : At s a b l.owner) : originOf a l = originOf b l := by
  simp only [originOf,h.parents]

theorem At.enclosing {xs} (h : At s a b i) (sub : ∀ t ∈ xs, t.1 = i) :
    Flow.enclosing a s.kind xs = Flow.enclosing b s.kind xs := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨j,p⟩ := t
    obtain rfl : j = i := sub _ (.head _)
    have rest := fun t mem => sub t (List.mem_cons_of_mem _ mem)
    cases ts with
    | nil => simp only [Flow.enclosing,h.lenders]
    | cons u us =>
      conv => lhs; rw [Flow.enclosing]
      conv => rhs; rw [Flow.enclosing]
      rw [h.lenders,h.lookupAt (rest _ (.head _)),ih rest]

theorem At.inactive {p} (h : At s a b i) :
    a.inactive (i,p) = b.inactive (i,p) := by
  simp only [Environment.inactive,h.absent,h.lookup]
  congr 2
  apply any_eq
  rintro ⟨j,p⟩ mem
  have e : j = i := derefs mem
  subst j
  exact h.absent p

theorem At.region {p o r ret} (h : At s a b i) :
    WithinRegion s a (i,p) o r ret ↔ WithinRegion s b (i,p) o r ret := by
  simp only [WithinRegion,h.lenders]

theorem observed_local {base unread item} (mem : item ∈ s.observed base unread) :
    item.1.1 = base.1 := by
  have seen : item ∈ s.components base := by
    cases unread with
    | nil => exact mem
    | cons => exact (List.mem_filter.mp mem).1
  exact (of_decide_eq_true (List.mem_filter.mp seen).2).1.symm

theorem At.operand {x : Input} {unread} (h : At s a b x.slot.1) (keys : Common a b) :
    OperandOk s a x unread ↔ OperandOk s b x unread := by
  unfold OperandOk
  split
  · rw [h.through keys]
    apply and_congr_right
    intro _
    apply forall_congr'
    rintro ⟨⟨j,p⟩,m⟩
    apply forall_congr'
    intro mem
    have eq : j = x.slot.1 := observed_local mem
    subst j
    simp only [h.inactive,h.via keys]
  simp only [Reachable,h.through keys]

theorem At.moving {x : Input} {unread} (h : At s a b x.slot.1) (keys : Common a b) :
    Moving s a x unread ↔ Moving s b x unread := by
  simp only [Moving,h.operand keys,h.through keys,Environment.origins,h.lookup,keys.active]

theorem At.owners (h : At s a b i) (keys : Common a b) :
    Flow.owners a i = Flow.owners b i := by
  simp only [Flow.owners,Environment.origins,h.lookup,keys.active]

theorem At.fits {l : Loan} {p} (h : At s a b l.owner) :
    LoanFits s a l p ↔ LoanFits s b l p := by
  unfold LoanFits
  split
  · rfl
  simp only [WithinRegion,issue,h.orig,List.drop_length,List.prefix_refl,true_and,ite_true,
    h.enclosing (xs := (dereferences l.owner [] l.path).reverse)
      (fun _ mem => derefs (List.mem_reverse.mp mem))]

end Rust.Coverage.FlowCheck.Live
