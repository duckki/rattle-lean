-- Local: Relate Rust loan origins to pointer registers and Rattle ownership.
module

public import Rust.Logic.Typing.References.Operations
public import Rust.Proofs.Compatibility.References.Safety
public import Rust.Proofs.BorrowSafety.Blocks

@[expose] public section
namespace Rust.References

open Rattle Rattle.Language Rattle.Assertions Rattle.Triples.State Rattle.Typing
open Rattle.Denotation (Locals offset_by)
open Rust.Borrow.Places Rust.Borrow.Flow

section
variable {C : Type} {D : Declarations} {P : Value → Pred C} {cap : Bool}
  {fields : List (Nat × Concrete)} {off : Nat} {c : Concrete}

theorem Footprint.whole : Footprint D (Referent C D c cap) cap [(0,c)] := by
  constructor
  · intro p
    refine ⟨emp,?_⟩
    simp only [cells,sep_emp]
    rfl
  · intro d t h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact FitsOffset.base

private theorem extract (p : Pointer) (member : (off,c) ∈ fields)
    : ∃ rest,
        cells C D cap p fields = Referent C D c cap (.ptr (offset_by p off)) ∗ rest := by
  induction fields with
  | nil => contradiction
  | cons a fields ih =>
      obtain ⟨d,t⟩ := a
      rcases List.mem_cons.mp member with first | later
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj first
        exact ⟨_,rfl⟩
      obtain ⟨rest,eq⟩ := ih later
      refine ⟨Referent C D t cap (.ptr (offset_by p d)) ∗ rest,?_⟩
      rw [cells,eq]
      ac_rfl

theorem Footprint.part (own : Footprint D P cap fields) (member : (off,c) ∈ fields)
    : Part D P c off cap := by
  intro p
  obtain ⟨other,split⟩ := own.split p
  obtain ⟨rest,eq⟩ := extract (C := C) (D := D) (cap := cap) p member
  exact ⟨rest ∗ other,by rw [split,eq,sep_assoc]⟩

end

/-- Only valid origins constrain the registers. A loan end may invalidate
    several descendants without changing any machine register or byte. -/
structure Views (src : Source) (env : Borrow.Flow.Environment) (cap : Local → Bool)
    (base : Local → Pointer) (starts : Locations) (l : Locals)
    : Prop where
  referencesOnly : src.addressBindings = []
  live
    : ∀ i o m,
        env.origins i = some o
        → o.valid = true
        → src.reference i = some m
        → l i = some (.ptr (offset_by (base (starts i).1) (starts i).2))
          ∧ (m = true → cap (starts i).1 = true)

variable {cap : Local → Bool} {off : Nat} {src : Source} {env : Borrow.Flow.Environment}
  {base : Local → Pointer}
  {starts : Locations}
  {l : Locals} {i j : Local} {m : Bool} {path : Path} {k : Key}

theorem Views.initial {f : Language.Function} (plain : src.addressBindings = [])
    (input
      : ∀ i m,
          i < f.parameters.length
          → src.reference i = some m
          → l i = some (.ptr (base i)) ∧ m = cap i)
    : Views src (Borrow.Flow.initial src f) cap base initialLocations l := by
  refine ⟨plain,?_⟩
  intro j o m origin _ ty
  have bound : j < f.parameters.length := by
    apply Classical.byContradiction
    intro h
    simp [Environment.origins,Borrow.Flow.initial,initialAt,h,Source.addressOrigin,Source.address,plain] at origin
  obtain ⟨v,rfl⟩ := input j m bound ty
  exact ⟨v,id⟩

theorem Views.via (views : Views src env cap base starts l) (access : Via src env i m)
    : l i = some (.ptr (offset_by (base (starts i).1) (starts i).2))
      ∧ (m = true → cap (starts i).1 = true) := by
  obtain ⟨o,t,origin,ready,ty,mode⟩ := access
  have ordinary : src.reference i = some t := by
    simpa [Source.accessKind,Source.kind,Source.address,views.referencesOnly] using ty
  obtain ⟨ptr,perm⟩ := views.live i o t origin ready.1 ordinary
  exact ⟨ptr,perm ∘ mode⟩

theorem Views.overwrite {v : Value} (views : Views src env cap base starts l)
    (plain : src.reference j = none)
    : Views src env cap base starts (Denotation.update l j v) := by
  refine ⟨views.referencesOnly,?_⟩
  intro i o m origin valid ty
  have ne : i ≠ j := by rintro rfl; simp [plain] at ty
  simpa [Denotation.update,eqb,ne] using views.live i o m origin valid ty

theorem Views.consume {slot : Borrow.Flow.Slot} (views : Views src env cap base starts l)
    : Views src (Borrow.Flow.consume env slot) cap base starts l := by
  refine ⟨views.referencesOnly,?_⟩
  intro i o m origin valid ty
  simp only [Environment.origins,Borrow.Flow.consume] at origin
  split at origin
  · contradiction
  exact views.live i o m origin valid ty

theorem Views.removed {slot : Borrow.Flow.Slot} (views : Views src env cap base starts l)
    : Views src (Borrow.Flow.destroyAt env slot) cap base starts l := by
  refine ⟨views.referencesOnly,?_⟩
  intro i o m origin valid ty
  simp only [Environment.origins,Borrow.Flow.destroyAt] at origin
  split at origin
  · contradiction
  exact views.live i o m origin valid ty

theorem Views.finish (views : Views src env cap base starts l)
    : Views src (expire env k) cap base starts l := by
  refine ⟨views.referencesOnly,?_⟩
  intro i o m origin valid ty
  simp only [Environment.origins,expire,Option.map_eq_some_iff] at origin
  obtain ⟨old,get,eq⟩ := origin
  split at eq
  · subst o; contradiction
  · subst o; exact views.live i old m get valid ty

theorem Views.borrow {reserved : Bool} (views : Views src env cap base starts l)
    (ok : CanIssue src env ⟨i,j,k,.behind :: path,m⟩)
    : Views src (issue env ⟨i,j,k,.behind :: path,m⟩ reserved) cap base
        (focus starts j ((starts i).1,(starts i).2 + off))
        (Denotation.update l j
          (.ptr (offset_by (base (starts i).1) ((starts i).2 + off)))) := by
  refine ⟨views.referencesOnly,?_⟩
  intro r o t origin valid ty
  by_cases eq : r = j
  · subst r
    have child : src.reference j = some m := ok.2.2.1
    cases Option.some.inj (child.symm.trans ty)
    exact ⟨by simp [Denotation.update,eqb,focus],by simpa [focus] using (views.via ok.2.2.2.1.1).2⟩
  have old : env.origins r = some o := by
    simpa [Environment.origins,issue,eq] using origin
  simpa [Denotation.update,eqb,focus,eq] using views.live r o t old valid ty

theorem Views.activate {a : Loan} (views : Views src env cap base starts l)
    : Views src (Borrow.Flow.update env (.activate a)) cap base starts l :=
  ⟨views.referencesOnly,views.live⟩

theorem Views.read (views : Views src env cap base starts l)
    (ok : OperandOk src env ⟨(i,.behind :: path),false⟩)
    : l i = some (.ptr (offset_by (base (starts i).1) (starts i).2)) := by
  apply (views.via (i := i) (m := false) ?_).1
  unfold OperandOk at ok
  split at ok
  · exact ok.1.1
  · exact ok.2.1

theorem Views.store (views : Views src env cap base starts l)
    (ok : Reachable src env i (.behind :: path) true)
    : l i = some (.ptr (offset_by (base (starts i).1) (starts i).2))
      ∧ cap (starts i).1 = true := by
  obtain ⟨ptr,mode⟩ := views.via (i := i) (m := true) ok.2.1
  exact ⟨ptr,mode rfl⟩

end Rust.References
