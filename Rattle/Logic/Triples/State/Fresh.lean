-- Reference: rattle/logic/sep/src/State/Fresh.antt
-- Reference: rattle/logic/sep/src/State/Initial.antt
-- A concrete initial allocation for the safety judgment.
module

public import Rattle.Logic.Ownership.Setting
public import Rattle.Logic.Assertions.GhostLaws
public import Rattle.Logic.Assertions.Separation
public import Rattle.Logic.Triples.Proofs

@[expose] public section
namespace Rattle.Triples.State.Fresh
open Rattle.Assertions Rattle.Machine Rattle.Ownership

abbrev Bank (C : Type) := Ghost.Bank (schema C)
def view : View := fun _ => false
def initial : World := ⟨[], empty_history, [], []⟩

variable {C : Type} {m : RunClaims}

-- The two sides normally own disjoint tables. The machine and the
-- ledger each hold half of the same report on sleepers.
def system_at (C : Type) (n : Nat)
    : (i : Table) → Nat → Nat → Nat → Ghost.Cell (payload C i)
  | .bytes, _, _, _ => .part Ghost.full none
  | .accesses, _, _, _ => .part Ghost.full false
  | .snapshots, _, _, _ => .unused
  | .blocks, _, _, _ => .part Ghost.full .unmade
  | .exposures, _, _, _ => .part Ghost.full false
  | .locals, _, _, _ => .part (Ghost.half Ghost.full) []
  | .addresses, _, _, _ => .part Ghost.full ()
  | .sleeps, _, _, _ => .part Ghost.full none
  | .waits, i, _, _ =>
      if i = 0 then
        .part (Ghost.half Ghost.full) (some (fun _ => none,fun _ => view))
      else
        .empty
  | .log, i, _, _ => if i = 0 then .part (Ghost.half Ghost.full) [] else .empty
  | .setbacks, i, _, _ =>
      if i < n then
        .part Ghost.full false
      else if i = n then
        .part (Ghost.half Ghost.full) true
      else
        .empty
  | _, _, _, _ => .empty

def system (C : Type) := system_at C 0

-- One initial loan witnesses a value that is already known. Phase 0
-- is the step token, phase 1 records the deposit and phase 2 is the key.
def site : Site := ⟨0,1,2,0,view⟩

def lender_bank (P : Formula C) : Bank C :=
  fun t i _ _ =>
    match t with
    | .loans => if i = 0 then .entry ([],P,site) else .empty
    | .phases => if i = 2 then .part Ghost.full (.closed view) else .empty
    | _ => .empty

def owners_at (P : Formula C) (joined : Bool)
    : (i : Table) → Nat → Nat → Nat → Ghost.Cell (payload C i)
  | .waits, i, j, k => system C .waits i j k
  | .owed, _, _, _ => .part (Ghost.half Ghost.full) []
  | .promises, _, _, _ => .part Ghost.full none
  | .stakes, _, _, _ => .part (Ghost.half Ghost.full) .vacant
  | .receipts, _, _, _ => .part Ghost.full ()
  | .running, i, _, _ =>
      if joined && i == 0 then .part Ghost.full () else .empty
  | .closing, i, _, _ =>
      if i = 0 then
        if joined then .part (Ghost.half Ghost.full) true else .part Ghost.full false
      else
        .empty
  | .atoms, _, _, _ => .part Ghost.full true
  | .notes, _, _, _ => .part Ghost.full (.value_is (.number 0))
  | .cells, _, _, _ => .part Ghost.full (.number 0)
  | .phases, 1, _, _ => .part (Ghost.half Ghost.full) (.closed view)
  | .phases, 2, _, _ => .empty
  | .phases, _, _, _ => .part Ghost.full (.closed view)
  | .loans, 0, _, _ => .entry ([],P,site)
  | .loans, _ + 1, _, _ => .unused
  | .fractions, _, _, _
  | .invariants, _, _, _
  | .predicates, _, _, _
  | .algebras, _, _, _
  | .retired, _, _, _
  | .laws, _, _, _ => .unused
  | _, _, _, _ => .empty

def owners (P : Formula C) := owners_at P false

def take (rs : Bank C) (f : Table → Nat → Bool) : Bank C :=
  fun i j k l => if f i j then rs i j k l else .empty

theorem divide (f : Table → Nat → Bool) {P Q : Pred C} {rs : Bank C}
    (hp : P.holds view (take rs f))
    (hq : Q.holds view (take rs fun t i => !(f t i)))
    : (sep P Q).holds view rs := by
  refine ⟨_,_,?_,hp,hq⟩
  intro i j k l
  unfold take
  dsimp only
  by_cases e : f i j = true
  · simp [e]; exact .left _
  · simp [e]; exact .right _

theorem split (names : List Table) {P Q : Pred C} {rs : Bank C}
    (hp : P.holds view (take rs fun t _ => names.contains t))
    (hq : Q.holds view (take rs fun t _ => !(names.contains t)))
    : (sep P Q).holds view rs :=
  divide _ hp hq

theorem give {rs : Bank C} {i : Table}
    {p : Nat → Nat → Nat → Ghost.Cell (payload C i)}
    (h : ∀ j k l, p j k l = rs i j k l)
    : (Ghost.ownsAt (F := schema C) i p).holds view rs := by
  intro j k l
  rw [h]
  exact ⟨_,.left _⟩

private theorem empty_slots {rs : Bank C} {i : Table} {B : Nat → payload C i → Pred C}
    (h : ∀ j k l, rs i j k l = .unused)
    : (someA (slots C i B emp)).holds view rs := by
  refine ⟨0,rs,(space C).unit,(space C).right_unit _,?_,fun _ _ _ _ _ _ => trivial⟩
  apply give
  intro j k l
  rw [h]
  rfl

private theorem empty_coherent {mem : Memory.Memory}
    : Coherent (contents_of mem) empty_history :=
  ⟨
    fun _ _ h => False.elim (Bool.false_ne_true h),
    fun _ h => False.elim (Bool.false_ne_true h),
    (fun _ _ h => nomatch h),
    fun _ => trivial
  ⟩

def spare (mem : Memory.Memory) (a : Nat) : Option Unit :=
  if mem.any (Memory.has_address · a) then none else some ()

def system_for (C : Type) (mem : Memory.Memory) (n : Nat)
    : (i : Table) → Nat → Nat → Nat → Ghost.Cell (payload C i)
  | .bytes, i, a, k => Ghost.fragment (kept_piece (contents_of mem i a) k)
  | .accesses, i, _, _ =>
      if (shapes mem i).isNone then .part Ghost.full false else .empty
  | .blocks, i, _, _ => Ghost.fragment (block_piece (shapes mem i))
  | .exposures, i, _, _ => .part Ghost.full ((shapes mem i).any (·.exposed))
  | .addresses, i, _, _ => Ghost.fragment ((spare mem i).map fun x => (.whole,x))
  | t,i,j,k => system_at C n t i j k

theorem system_ready_for {mem : Memory.Memory} (n : Nat)
    (apart : AreApart (shapes mem))
    (statics : StaticsPlaced m (fun i => label_of (shapes mem i)))
    (locals : ∀ t, Complete (fun i => label_of (shapes mem i)) t [])
    (allowed : m.Allowed [])
    : (machine_state C m {initial with memory := mem} n).holds view
        (system_for C mem n) := by
  apply split [.bytes,.accesses,.snapshots,.blocks,.exposures,.addresses,.locals]
  · apply split [.bytes,.snapshots]
    · refine ⟨empty_coherent (mem := mem),?_⟩
      apply split [.bytes]
      · exact give fun _ _ _ => rfl
      · apply split []
        · trivial
        · exact empty_slots fun _ _ _ => rfl
    · apply split [.blocks,.exposures,.addresses,.accesses]
      · refine ⟨apart,?_⟩
        apply split [.accesses]
        · apply give
          intro i j k
          change Ghost.fragment (if (shapes mem i).isNone then some (.whole,false) else none) =
            if (shapes mem i).isNone then .part Ghost.full false else .empty
          split <;> rfl
        · apply split [.blocks]
          · exact give fun _ _ _ => rfl
          · apply split [.exposures]
            · refine ⟨fun _ => .whole,?_⟩
              apply give
              intro i j k
              simp only [ite_self]
              rfl
            · refine ⟨spare mem,?_,give fun _ _ _ => rfl⟩
              intro a h
              simp [spare] at h
              obtain ⟨b,hb,addr⟩ := h
              obtain ⟨i,hi,get⟩ := List.mem_iff_getElem.mp hb
              exact ⟨i,by simp [occupies,shapes,hi,get,Memory.has_address] at addr ⊢; exact addr⟩
      · exact ⟨statics,fun _ => [],locals,give fun _ _ _ => rfl⟩
  · apply split [.sleeps,.waits]
    · let roster : Roster initial.sleepers initial.history.woken :=
        ⟨fun _ => none,fun _ => view,fun _ _ => id,fun _ _ => Nat.zero_le _⟩
      refine ⟨roster,?_⟩
      apply split [.sleeps]
      · refine ⟨0,fun _ _ => rfl,?_⟩
        apply split []
        · trivial
        · exact give fun _ _ _ => rfl
      · apply give
        intro j k l
        cases j <;> rfl
    · apply split [.log]
      · refine ⟨allowed,?_⟩
        apply give
        intro j k l
        cases j <;> rfl
      · apply divide (fun _ i => decide (i < n))
        · apply give
          intro j k l
          change _ = if decide (j < n) then system_at C n .setbacks j k l else .empty
          by_cases e : j < n <;> simp [e,system_at,Ghost.fragment,Ghost.weight] <;> rfl
        · refine ⟨.half .whole,?_⟩
          apply give
          intro j k l
          change _ = if !(decide (j < n)) then system_at C n .setbacks j k l else .empty
          by_cases e : j < n
          · simp [e,show j ≠ n by omega,Ghost.fragment] <;> rfl
          · by_cases x : j = n <;> simp [e,x,system_at,Ghost.fragment,Ghost.weight] <;> rfl

theorem system_ready_at (n : Nat) (statics : ∀ i, m.static_pointer i = none)
    (allowed : m.Allowed [])
    : (machine_state C m initial n).holds view (system_at C n) := by
  have e : system_at C n = system_for C [] n := by
    funext t a i j
    cases t <;> rfl
  rw [e]
  apply system_ready_for (mem := []) n _ _ _ allowed
  · exact fun _ _ _ h => False.elim (Bool.false_ne_true h)
  · intro i p hp; rw [statics] at hp; contradiction
  · intro _ _ _ _ h; contradiction

theorem system_ready (statics : ∀ i, m.static_pointer i = none) (allowed : m.Allowed [])
    : (machine_state C m initial 0).holds view (system C) :=
  system_ready_at 0 statics allowed

def emptyBook : Book where
  debts _ := []
  promises _ := none
  relies _ := none
  woken _ := view
  stands _ := trivial
  covered _ _ h := nomatch h
  retired := []
  absent _ h := nomatch h
  paid := []
  pays _ := trivial

-- Both halves start in the ledger. One of them is the supply of names.
private theorem empty_pages {rs : Bank C}
    (owed : ∀ j k l, rs Table.owed j k l = .part (Ghost.half Ghost.full) [])
    (waits : ∀ j k l, rs Table.waits j k l = system C Table.waits j k l)
    (promises : ∀ j k l, rs Table.promises j k l = .part Ghost.full none)
    (retired : ∀ j k l, rs Table.retired j k l = .unused)
    : (pages C emptyBook).holds view rs := by
  apply split [.owed]
  · exact give fun j k l => (owed j k l).symm
  · let r := take rs fun t _ => ![Table.owed].contains t
    let left : Bank C := fun t _ _ _ => match t with
      | Table.promises => .part (Ghost.half Ghost.full) none
      | _ => .empty
    let rest : Bank C := fun t => match t with
      | Table.promises => left Table.promises
      | other => r other
    have hj : (space C).join left rest r := by
      intro t i j k
      cases t <;> try exact .right _
      change Ghost.Join _ _ (rs Table.promises i j k)
      rw [promises]
      exact .parts (by simp only [Ghost.half]; grind)
    refine ⟨left,rest,hj,give (fun _ _ _ => rfl),?_⟩
    apply split [.waits]
    · apply give
      intro j k l
      change _ = rs Table.waits j k l
      rw [waits]
      cases j <;> rfl
    · apply split [.promises]
      · exact ⟨0,give fun _ _ _ => rfl⟩
      · apply split [.retired]
        · apply split [.retired]
          · exact give fun j k l => (retired j k l).symm
          · trivial
        · trivial

theorem lender_ready (P : Formula C)
    : (Stored.lender_for 0 [] P).holds view (lender_bank P) := by
  refine ⟨site, Nat.le_refl _, ?_⟩
  apply split [.loans]
  · exact give fun _ _ _ => rfl
  · apply split [.phases]
    · apply give
      intro j k l
      match j with
      | 0 | 1 | 2 | _ + 3 => rfl
    · exact fun _ => id

def ledger_bank (C : Type) (joined : Bool) : Bank C :=
  take (owners_at .truth joined)
    fun t _ =>
      [Table.owed,.promises,.waits,.retired,.stakes,.receipts,.closing,.running].contains
        t

theorem ledger_ready (joined : Bool) (main : joined = false → m.retires_main = false)
    : (ledger C m).holds view (ledger_bank C joined) := by
  apply split [.owed,.promises,.waits,.retired]
  · exact ⟨emptyBook,empty_pages (by intros; rfl) (by intros; rfl)
      (by intros; rfl) (by intros; rfl)⟩
  · apply split [.stakes,.receipts]
    · refine ⟨fun _ => Stake.vacant,?_⟩
      apply split [.stakes]
      · exact give fun _ _ _ => rfl
      · refine ⟨0,fun _ _ => rfl,?_⟩
        apply split []
        · trivial
        · exact give fun _ _ _ => rfl
    · cases joined with
      | false =>
          refine ⟨true,main rfl,?_⟩
          apply give
          intro j k l
          cases j <;> rfl
      | true =>
          refine ⟨false,?_⟩
          apply split [.closing]
          · refine ⟨.half .whole,?_⟩
            apply give
            intro j k l
            cases j <;> rfl
          · unfold running
            split
            · apply give
              intro j k l
              cases j <;> rfl
            · trivial

-- The ownership resources can be prepared before the machine supplies
-- the ledger. Keep the ledger separate until the actual placement is known.
def client (interpret : C → Pred C) (m : RunClaims) :=
  let names :=
    someA (supply C .atoms true)
    ∗ (someA (supply C .notes (.value_is (.number 0))) ∗ someA (unused C .predicates))
    ∗ (someA (supply C .cells (.number 0)) ∗ someA (unused C .algebras))
    ∗ someA (supply C .phases (.closed view))
    ∗ emp
  let loans :=
    someA fun age => someA (slots C .loans (Stored.loan_slot interpret age) emp)
  let fractions := someA (slots C .fractions Stored.fraction_slot emp)
  let invariants := someA (slots C .invariants (Stored.invariant_slot interpret) emp)
  ((((names ∗ loans) ∗ fractions) ∗ invariants) ∗ Stored.law_slots interpret m)

theorem with_ledger (interpret : C → Pred C) (m : RunClaims)
    : client interpret m ∗ ledger C m
      = Stored.world interpret m emp ∗ Stored.law_slots interpret m := by
  simp only [client,Stored.world,Stored.borrow_world,Stored.loan_world,
    Stored.unused_names, sep_emp]
  ac_rfl

def client_bank (P : Formula C) : Bank C :=
  take (owners_at P false)
    fun t _ =>
      [
        Table.atoms,
        .notes,
        .cells,
        .phases,
        .loans,
        .fractions,
        .invariants,
        .predicates,
        .algebras,
        .laws
      ].contains
        t

theorem client_ready (interpret : C → Pred C)
    {P : Formula C} (stored : (Stored.mean interpret P).holds view (space C).unit)
    : (client interpret m).holds view (client_bank P) := by
  apply divide (fun t n => !(t == .laws || (t == .phases && n == 0)))
  · apply split [.atoms,.notes,.cells,.phases,.predicates,.algebras,.loans,.fractions,
      .owed,.promises,.waits,.retired,.stakes,.receipts,.closing,.running]
    · apply divide (fun t _ => t != .fractions)
      · apply divide (fun t i => !(t == .loans || (t == .phases && i == 1)))
        · apply split [.atoms]
          · exact ⟨0,give fun _ _ _ => rfl⟩
          · apply split [.notes,.predicates]
            · apply split [.notes]
              · exact ⟨0,give fun _ _ _ => rfl⟩
              · exact ⟨0,give fun _ _ _ => rfl⟩
            · apply split [.cells,.algebras]
              · apply split [.cells]
                · exact ⟨0,give fun _ _ _ => rfl⟩
                · exact ⟨0,give fun _ _ _ => rfl⟩
              · apply split [.phases]
                · refine ⟨3,?_⟩
                  apply give
                  intro j k l
                  match j with
                  | 0 | 1 | 2 | _ + 3 => rfl
                · trivial
        · refine ⟨0,1,?_⟩
          apply divide (fun t i => t == .loans && i != 0)
          · apply give
            intro j k l
            cases j <;> rfl
          · intro w grows a b j _
            apply (Ghost.each_below 1 _).mono grows j
            apply split [.loans,.phases]
            · refine ⟨([],P,site),?_⟩
              apply split [.loans]
              · apply give
                intro i k l
                cases i <;> rfl
              · refine ⟨Nat.le_refl 0,true,.closed view,?_⟩
                apply split [.phases]
                · apply give
                  intro i k l
                  match i with
                  | 0 | 1 | 2 | _ + 3 => rfl
                · apply split []
                  · exact (Stored.mean interpret P).mono (fun _ => id)
                      ((space C).comm ((space C).right_unit _)) stored
                  · exact ⟨view,(fun _ h => False.elim (Bool.false_ne_true h)),
                      fun _ _ _ _ _ _ _ => ⟨(fun _ h => False.elim (Bool.false_ne_true h)),trivial⟩⟩
            · trivial
      · exact empty_slots fun _ _ _ => rfl
    · exact empty_slots fun _ _ _ => rfl
  · apply split [.laws]
    · exact empty_slots fun _ _ _ => rfl
    · apply give
      intro j k l
      cases j <;> rfl

theorem owners_ready_for (interpret : C → Pred C) (joined : Bool)
    (main : joined = false → m.retires_main = false)
    {P : Formula C} (stored : (Stored.mean interpret P).holds view (space C).unit)
    : (sep (Stored.world interpret m emp) (Stored.law_slots interpret m)).holds view
        (owners_at P joined) := by
  rw [← with_ledger]
  refine ⟨_,_,?_,client_ready interpret stored,ledger_ready joined main⟩
  intro t i j k
  cases t <;> first | exact .left _ | exact .right _ | skip
  · match i with
    | 0 | 1 | 2 | _ + 3 => exact .left _
  · cases i <;> exact .left _

theorem owners_ready_at (interpret : C → Pred C) (joined : Bool)
    (main : if joined then m.joins_all = false else m.retires_main = false)
    {P : Formula C} (stored : (Stored.mean interpret P).holds view (space C).unit)
    : (sep (Stored.world interpret m emp) (Stored.law_slots interpret m)).holds view
        (owners_at P joined) :=
  owners_ready_for interpret joined (by rintro rfl; exact main) stored

theorem owners_ready (interpret : C → Pred C) (main : m.retires_main = false)
    {P : Formula C} (stored : (Stored.mean interpret P).holds view (space C).unit)
    : (sep (Stored.world interpret m emp) (Stored.law_slots interpret m)).holds view
        (owners P) :=
  owners_ready_at interpret false main stored

def together_at (P : Formula C) (n : Nat) (joined : Bool) : Bank C :=
  fun t =>
    match t with
    | .waits =>
        fun i _ _ =>
          if i = 0 then
            .part Ghost.full (some (fun _ => none,fun _ => view))
          else
            .empty
    | .bytes => system C .bytes
    | .accesses => system C .accesses
    | .snapshots => system C .snapshots
    | .blocks => system C .blocks
    | .exposures => system C .exposures
    | .locals => system C .locals
    | .addresses => system C .addresses
    | .sleeps => system C .sleeps
    | .log => system C .log
    | .setbacks => system_at C n .setbacks
    | t => owners_at P joined t

theorem compatible_at (P : Formula C) (n : Nat) (joined : Bool)
    : (space C).join (owners_at P joined) (system_at C n) (together_at P n joined) := by
  intro t i j k
  cases t <;> first | exact .left _ | exact .right _ | skip
  cases i with
  | zero => exact .parts (by simp only [Ghost.half]; grind)
  | succ _ => exact .left _

private def together (P : Formula C) := together_at P 0 false

private theorem compatible (P : Formula C)
    : (space C).join (owners P) (system C) (together P) :=
  compatible_at P 0 false

def credits (C : Type) : Bank C :=
  fun t _ _ _ =>
    match t with
    | .credits => .part Ghost.full none
    | _ => .empty

private def fresh (P : Formula C) : Bank C :=
  fun t =>
    match t with
    | .credits => credits C .credits
    | t => together P t

private def combined (P : Formula C) : Bank C :=
  fun t =>
    match t with
    | .phases =>
        fun i j k =>
          if i = 2 then .part Ghost.full (.closed view) else fresh P .phases i j k
    | t => fresh P t

private theorem combine_lender (P : Formula C)
    : (space C).join (lender_bank P) (fresh P) (combined P) := by
  intro t i j k
  cases t <;> try exact .right _
  · match i with
    | 0 | 1 | _ + 3 => exact .right _
    | 2 => exact .left _
  · cases i
    · exact .entries _
    · exact .right _

theorem possible_with_lender {interpret : C → Pred C} {D : Language.Declarations}
    {contracts : Contracts C} {pre : Pred C} {P : Formula C}
    (statics : ∀ i, m.static_pointer i = none) (allowed : m.Allowed [])
    (main : m.retires_main = false)
    (stored : (Stored.mean interpret P).holds view (space C).unit)
    (hp : pre.holds view (lender_bank P))
    : PossibleAt (Stored.setting interpret D m contracts).logic initial 0 view pre := by
  refine ⟨combined P, lender_bank P, fresh P, combine_lender P, hp,
    credits C, together P, ?_, ⟨0,give (fun _ _ _ => rfl)⟩,
    owners P, system C, compatible P, owners_ready interpret main stored, system_ready statics allowed⟩
  intro t i j k
  cases t <;> first | exact .left _ | exact .right _

/-- The empty machine, credit supply and ownership world can coexist.
    In particular a derivation cannot dismiss a fault at this entry point
    by assuming their incompatibility. -/
theorem possible_at {interpret : C → Pred C} {D : Language.Declarations}
    {contracts : Contracts C} {P : Pred C}
    (statics : ∀ i, m.static_pointer i = none) (allowed : m.Allowed [])
    (main : m.retires_main = false) (hp : P.holds view (space C).unit)
    : PossibleAt (Stored.setting interpret D m contracts).logic initial 0 view P := by
  apply possible_with_lender (P := .truth) statics allowed main trivial
  exact P.mono (fun _ => id) ((space C).comm ((space C).right_unit _)) hp

end Rattle.Triples.State.Fresh
