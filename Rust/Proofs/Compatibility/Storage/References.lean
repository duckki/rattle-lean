-- Local: Recover spilled parameter pointers and frame the caller's cells around stack operations.
module

public import Rust.Logic.Typing.Storage.Arguments
public import Rust.Proofs.Compatibility.Storage.Components
public import Rust.Proofs.Compatibility.References.Operations

@[expose] public section
namespace Rust.Storage
open Rattle Rattle.Language Rattle.Assertions Rattle.Denotation Rattle.Triples
open Rattle.Triples.State Rattle.Sep.Statements Rust.References Rust.Transfers Rust.Proofs
open Rust.Borrow.Places Rust.Compatibility

variable {C : Type} {D : Declarations} {F : Frame D} {L : Logic (space C)}
  {m : RunClaims} {claim : Claim} {args : RegisterTypes} {homes : Homes}
  {base : Local → Pointer} {slots : Slots C}
  {init : Local → Bool} {l : Locals} {carry : Pred C} {post : Flow → Pred C}
  {sources : Sources} {r i cursor : Local} {address : Place} {pre : Path} {place : Place}
  {path : Path}
  {c : Concrete}

/-- The footprint is independent of the write history of the stack slots.
    The remainder keeps every other cell and every stack allocation. -/
def Cells (D : Declarations) (args : RegisterTypes) (base : Local → Pointer)
    (slots : Slots C) (carry : Pred C) :=
  ∀ sources init,
    ∃ (P : Local → Value → Pred C) (rest : Pred C),
      (∀ i ∈ args.roots, Footprint D (P i) (args.cap i) (args.fields i))
      ∧ slots sources init = rest ∗ (bundle P base args.roots ∗ carry)

theorem Cells.carried (owned : Cells D args base slots carry) (init : Local → Bool)
    : ∃ rest, slots sources init = rest ∗ carry := by
  obtain ⟨_,_,_,eq⟩ := owned sources init
  rw [eq,← sep_assoc]
  exact ⟨_,rfl⟩

/-- Extract the footprints in argument order, once per distinct root.
    The unused holders and each footprint's private remainder stay framed. -/
theorem lend_roots {P : Local → Value → Pred C} {roots selected : List Local}
    (own : ∀ i ∈ roots, Footprint D (P i) (args.cap i) (args.fields i))
    (distinct : selected.Nodup) (present : selected ⊆ roots)
    : ∃ rest, bundle P base roots = rest ∗ lent C D args base selected := by
  induction selected generalizing roots with
  | nil => exact ⟨_,(sep_emp _).symm⟩
  | cons i rest ih =>
      obtain ⟨fresh,more⟩ := List.nodup_cons.mp distinct
      have root : i ∈ roots := present (.head _)
      obtain ⟨privatePart,split⟩ := (own i root).split (base i)
      have sub : rest ⊆ roots.erase i := by
        intro j member
        have ne : j ≠ i := fun h => fresh (h ▸ member)
        exact (List.mem_erase_of_ne ne).mpr (present (.tail _ member))
      obtain ⟨other,eq⟩ := ih (fun j h => own j (List.mem_of_mem_erase h)) more sub
      refine ⟨privatePart ∗ other,?_⟩
      rw [bundle_erase root,split,eq,lent]
      ac_rfl

theorem Through.nonempty
    (ref : Through F args homes sources r i cursor address pre place path c)
    : pre ++ path ≠ [] := by
  obtain ⟨_,proj,_⟩ := ref.field
  clear ref
  cases proj with
  | base => simp
  | member => simp [Borrow.Places.field]

theorem Through.written
    (ref : Through F args homes sources r i cursor address pre place path c)
    (init : Local → Bool) (xs : List Borrow.Places.Event)
    : writes init ((i,⟨pre ++ path,.write⟩) :: xs) = writes init xs := by
  funext k
  have ne := ref.nonempty
  generalize pre ++ path = total at *
  cases total with
  | nil => contradiction
  | cons x rest =>
      by_cases eq : i = k <;> simp [writes,onLocal,eq,wholeWrite]

theorem Through.initialized {xs : Rust.Coverage.Traces}
    (ref : Through F args homes sources r i cursor address pre place path c)
    (valid : Initialized F init (before (some (i,⟨pre ++ path,.write⟩)) xs))
    : init i = true ∧ Initialized F init xs := by
  have ready : init i = true := by
    specialize valid i ref.bound
    have ne := ref.nonempty
    cases h : init i with
    | true => rfl
    | false =>
        generalize pre ++ path = total at *
        cases total with
        | nil => contradiction
        | cons => simp [before,fromEntry,h,afterInitialization] at valid
  exact ⟨ready,after_access valid (.inl ready)⟩

/-- Read the pointer from its home, then resolve the projection starting
    from that exact pointer. No pointer equality is required of the caller. -/
theorem Through.locate {tail : Body}
    (ref : Through F args homes sources r i cursor address pre place path c)
    (machine : L.machine_state = machine_state C m)
    (cells : Cells D args base slots carry) (inv : Installed D base homes slots l)
    (ready : init i = true)
    (next
      : ∀ p rest,
          let l' := Denotation.update l cursor (.ptr (base r))
          Located F l' place p c
          → slots sources init = Referent C D c (args.cap r) (.ptr p) ∗ rest
          → Triple L claim (slots sources init)
              (run_body (context_for F) F.locals tail l') post)
    : Triple L claim (slots sources init)
        (run_body (context_for F) F.locals (followAt address cursor tail) l) post := by
  obtain ⟨off,proj,member⟩ := ref.field
  obtain ⟨P,frame,own,split⟩ := cells sources init
  obtain ⟨root,field⟩ := cell_member member
  obtain ⟨rest,part⟩ := bundle_part (base := base) (own r root) root field
  rw [followAt,run_body]
  apply bind_when (ref.pointer.read machine inv ready rfl ref.reg)
  rintro _ ⟨v,⟨_,pointer⟩,rfl⟩
  change v = .ptr (base r) at pointer
  rw [pointer]
  apply next (offset_by (base r) off) (frame ∗ rest ∗ carry)
  · exact proj.locate (by simp [Denotation.update,eqb])
  · rw [split,part]; ac_rfl

theorem Origins.cons {os vs src v}
    (more : Origins base os vs) (head : Origin.Holds base v src)
    : Origins base (src :: os) (v :: vs) := by
  intro n o get
  cases n with
  | zero =>
      cases Option.some.inj get
      exact ⟨v,rfl,head⟩
  | succ n => exact more n o get

theorem Origins.root {os vs} {n i : Nat} (actual : Origins base os vs)
    (source : os[n]? = some (.root i))
    : vs[n]? = some (.ptr (base i)) := by
  obtain ⟨v,get,h⟩ := actual n _ source
  change v = .ptr (base i) at h
  exact h ▸ get

def Invocations (D : Declarations) (L : Logic (space C)) (claim : Claim)
    (args : RegisterTypes) (base : Local → Pointer) (A : Pred C) :=
  ∀ {sources callee params result vs},
    CallSite args sources callee params result
    → ArgumentTypes D params vs
    → Origins base sources vs
    → CallAt D L claim (args.returns callee) A callee vs result

theorem invocations (calls : CallContracts D L claim args carry)
    (borrow : CellContracts D L claim args carry)
    (cells : Cells D args base slots carry)
    : Invocations D L claim args base (slots sources init) := by
  intro os callee params result vs site typed actual
  obtain ⟨P,frame,own,eq⟩ := cells sources init
  rw [eq]
  cases site with
  | plain declared => exact (calls _ _ _ declared vs typed).release.forget.frame.frame
  | @cell site mem distinct fromSlot =>
      have sub : site.loans.map Prod.snd ⊆ args.roots := by
        intro i h
        obtain ⟨⟨n,j⟩,get,eq⟩ := List.mem_map.mp h
        cases eq
        exact (fromSlot n j get).1
      obtain ⟨rest,extract⟩ := lend_roots (base := base) own distinct sub
      rw [extract,sep_assoc rest]
      apply CallAt.frame
      apply CallAt.frame
      apply borrow site mem base vs typed
      intro n i h
      exact actual.root (fromSlot n i h).2

end Rust.Storage
