-- Local: Derive Rattle triples for whole-local transfers between Rust stack homes.
module

public import Rust.Proofs.Compatibility.Resources
public import Rust.Proofs.BorrowSafety.Blocks
public import Rust.Proofs.BorrowSafety.Initialization
public import Rust.Logic.Typing.Storage.Homes
public import Rust.Proofs.Compatibility.References.Scalars
public import Rust.Proofs.Compatibility.References.Store
public import Rust.Proofs.Compatibility.Storage.Scope

@[expose] public section
namespace Rust.Storage

open Rattle Rattle.Language Rattle.Assertions Rattle.Denotation Rattle.Triples
open Rattle.Triples.State Rattle.Sep.Statements Rust.References Rust.Transfers Rust.Proofs
open Rust.Borrow.Places Rust.Borrow.Flow Rust.Compatibility

/-- A move changes permission to use the source. Its bytes stay in memory.
    This bit tracks a physical write, including the prologue's argument spills. -/
def written (s : Point) (i : Local) := (s.locals i).isSome

/-- Initialization follows the borrow trace. The pointer information
    follows the operations that actually produced the stored values. -/
abbrev Slots (C : Type) := Sources → (Local → Bool) → Pred C

/-- Stack cells start uninitialized and acquire contents only through
    checked Rattle stores. Unlike an imported referent, a written cell
    retains the byte validity established by encoding. -/
def StackCell (C : Type) (D : Declarations) (c : Concrete) (accept : Value → Prop)
    (p : Pointer) : Pred C :=
  someA fun xs : Bytes =>
    given (p.address % (layout_for D c).align = 0 ∧ Octets.Valid xs ∧ DecodesAs D c accept xs)
      (bytes_at C .whole p (layout_for D c).size xs)

def contents (C : Type) (D : Declarations) (base : Local → Pointer)
    (o : Origin) (c : Concrete) (p : Pointer) (ready : Bool) :=
  if ready then
    StackCell C D c (HoldsValue D base o c) p
  else
    StorageFor C D c p

/-- One frame exposes the old contents and accepts any new origin
    justified by the store. Other slots and the allocation stay framed. -/
def Home {C : Type} (D : Declarations) (base : Local → Pointer)
    (slots : Slots C) (i : Local) (c : Concrete) (p : Pointer) :=
  ∀ sources init,
    ∃ rest,
      slots sources init = contents C D base (sources i) c p (init i) ∗ rest
      ∧ ∀ o,
          slots (replace sources i o) (set init i)
          = StackCell C D c (HoldsValue D base o c) p ∗ rest

variable {sources : Sources} {o : Origin} {args : RegisterTypes} {base : Local → Pointer}
  {C : Type} {D : Declarations}
  {F : Frame D} {L : Logic (space C)}
  {m : RunClaims} {claim : Claim} {l : Locals} {p q : Pointer} {ty : Ty}
  {c : Concrete} {i j a b : Local} {src : Source} {f : Language.Function}
  {s : Point} {move : Bool} {xs : List Step} {slots : Slots C}
  {post : Flow → Pred C}

theorem release_contents {ready : Bool}
    : Entails (contents C D base o c p ready) (StorageFor C D c p) := by
  cases ready
  · exact entails_refl _
  · rintro _ _ ⟨bytes,⟨align,_,_⟩,owned⟩
    exact ⟨align,bytes,owned⟩

def wholeWrite : Use → Bool
  | ⟨[],.write⟩ => true
  | _ => false

/-- A physical home stays decodable after a move. Only a whole-slot
    write can turn uninitialized storage into a decodable home. -/
def writes (init : Local → Bool) (events : List Borrow.Places.Event) (i : Local) :=
  init i || (onLocal i events).any wholeWrite

private theorem written_uses (state : Option Borrow.Places.State) (us : List Use)
    : (us.foldl afterUse state).isSome
      = (state.isSome || (us.filter actual).any wholeWrite) := by
  induction us generalizing state with
  | nil => simp
  | cons u us ih =>
      rw [List.foldl_cons,ih]
      obtain ⟨p,a⟩ := u
      cases state <;> cases p <;> cases a <;> simp [afterUse,actual,wholeWrite]

theorem written_after (s : Point) (xs : List Step)
    : written (s.after xs) = writes (written s) (xs.flatMap Step.source) := by
  funext i
  simp only [written,Point.after,writes,written_uses,visible_uses]

def reads (events : List Borrow.Places.Event) : Rust.Coverage.Traces :=
  fun i => onLocal i events

theorem checked_reads (locals : F.locals = local_types f) (valid : ValidBlock src f s xs)
    : Initialized F (written s) (reads (xs.flatMap Step.source)) := by
  intro i hi
  have check := valid.2 i (by simpa [locals] using hi)
  rw [reads,← visible_uses]
  apply same_first
  unfold written
  cases h : s.locals i with
  | some => rfl
  | none =>
      rw [h] at check
      change AcceptsFrom _ false _ at check
      unfold AcceptsFrom at check
      cases eq : fromEntry false (uses xs i) <;> simp [eq] at check ⊢

theorem reads_cons (e : Borrow.Places.Event) (xs)
    : reads (e :: xs) = before (some e) (reads xs) := by
  funext i
  obtain ⟨j,u⟩ := e
  by_cases same : i = j
  · subst j; simp [reads,onLocal,before]
  · simp [reads,onLocal,before,same,Ne.symm same]

theorem writes_set (init : Local → Bool) (xs : List Borrow.Places.Event)
    : writes init ((j,⟨[],.write⟩) :: xs) = writes (set init j) xs := by
  funext k
  by_cases eq : j = k <;> simp [writes,onLocal,Transfers.set,eq,show (k = j) = (j = k) from propext eq_comm,wholeWrite]

@[simp]
theorem writes_nil (init : Local → Bool) : writes init [] = init := by
  funext k; simp [writes,onLocal]

theorem read_home {init : Local → Bool} (machine : L.machine_state = machine_state C m)
    (ready : init i = true)
    (home : Home D base slots i c p) (place : Located F l (.deref (.copy a) ty) p c)
    (layout : HasLayout D c) (dest : local_type F b = some c)
    : Triple L claim (slots sources init)
        (run_statement (context_for F) F.locals (.assign b (.load (.deref (.copy a) ty)))
          l)
        (fun r =>
          given
            (∃ v,
              HoldsValue D base (sources i) c v ∧ r = .normally (Denotation.update l b v))
            (slots sources init)) := by
  obtain ⟨rest,eq,_⟩ := home sources init
  rw [eq,ready]
  apply (Read.load_from (accept := HoldsValue D base (sources i) c)
    (fun _ h => h.1) machine place layout dest ?_).sound
  rintro view r ⟨left,right,together,⟨bytes,⟨aligned,wf,decoded⟩,owns⟩,carried⟩
  refine ⟨.whole,bytes,rest,aligned,decoded,⟨left,right,together,owns,carried⟩,?_⟩
  rintro u bank ⟨x,y,h,hx,hy⟩
  exact ⟨x,y,h,⟨bytes,⟨aligned,wf,decoded⟩,hx⟩,hy⟩

theorem writeStack {accept : Value → Prop} {pre carry : Pred C} {place : Place}
    {x : Value} {op : Operand}
    (machine : L.machine_state = machine_state C m) (atPlace : Located F l place p c)
    (shape : HasLayout D c)
    (valid : ∀ nans, ∃ xs, (layout_for D c).encode nans x = some xs ∧ DecodesAs D c accept xs)
    (source : Denotation.read (context_for F) l op = some x)
    (storage : Entails pre (StorageFor C D c p)) :
    Instructions.Effects L claim (pre ∗ carry)
      (run_statement (context_for F) F.locals (.store place op) l)
      (fun flow => given (flow = .normally l) (StackCell C D c accept p ∗ carry)) := by
  apply Write.store_into machine atPlace shape valid source
  rintro view r ⟨left,right,together,before,carried⟩
  obtain ⟨aligned,bytes,owns⟩ := storage view left before
  refine ⟨bytes,carry,aligned,⟨left,right,together,owns,carried⟩,?_⟩
  rintro ys wf decodes u bank ⟨a,b,j,stored,rest⟩
  exact ⟨a,b,j,⟨ys,⟨aligned,wf,decodes⟩,stored⟩,rest⟩

theorem encode_home {v : Value}
    (storable : Stores D c o) (typed : HasType D c v) (same : o.Holds base v)
    (nans : Nat)
    : ∃ xs,
        (layout_for D c).encode nans v = some xs
        ∧ DecodesAs D c (HoldsValue D base o c) xs := by
  cases o with
  | root i =>
      change c = .scalar .non_null at storable
      subst c
      obtain ⟨xs,enc,dec⟩ := Write.non_null_roundtrip typed nans
      exact ⟨xs,enc,v,dec,typed,same⟩
  | tags _ | refined _ =>
      obtain ⟨bytes,enc⟩ := typed.2
      obtain ⟨xs,encoded,decode⟩ := storable v bytes enc nans
      exact ⟨xs,encoded,v,decode _ (fun _ => Write.overwritten),typed,same⟩
  | value =>
      obtain ⟨xs,enc,w,dec,hw⟩ := storable v typed nans
      exact ⟨xs,enc,w,dec,hw,trivial⟩

theorem replace_same {i : Local} (h : sources i = o) : replace sources i o = sources := by
  funext j
  by_cases eq : j = i <;> simp [replace,eq,h]

variable {count : Nat} {g : Graph Step}

/-- Spill a typed argument into a stack home. The same frame surrounds
    the old storage and the newly initialized value. -/
theorem spill_step {init : Local → Bool} {v : Value}
    (machine : L.machine_state = machine_state C m)
    (slot : Home D base slots i c p) (address : l a = some (.ptr p))
    (typeOf : concrete (context_for F) ty = some c) (layout : HasLayout D c)
    (storable : Stores D c (sources i)) (read : l b = some v) (typed : HasType D c v)
    (same : (sources i).Holds base v) :
    Triple L claim (slots sources init)
      (run_statement (context_for F) F.locals (.store (.deref (.copy a) ty) (.copy b)) l)
      (fun r => given (r = .normally l) (slots sources (set init i))) := by
  obtain ⟨_,before,after⟩ := slot sources init
  specialize after (sources i)
  rw [replace_same rfl] at after
  rw [before,after]
  exact (writeStack (op := .copy b) machine
          ((Projection.base typeOf).locate address) layout
          (encode_home storable typed same) read release_contents).sound

theorem spill {init : Local → Bool} {tail : Body} {v : Value}
    (machine : L.machine_state = machine_state C m)
    (slot : Home D base slots i c p) (address : l a = some (.ptr p))
    (typeOf : concrete (context_for F) ty = some c) (layout : HasLayout D c)
    (storable : Stores D c (sources i)) (read : l b = some v) (typed : HasType D c v)
    (same : (sources i).Holds base v)
    (rest : Setup L F claim src f g count tail l (slots sources (set init i)) post)
    : Setup L F claim src f g count (.store (.deref (.copy a) ty) (.copy b) ⨾ tail)
        l (slots sources init) post :=
  .store (spill_step machine slot address typeOf layout storable read typed same) rest

end Rust.Storage
