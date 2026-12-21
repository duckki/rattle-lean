-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The loader's resources in sep/src/Proofs/Adequacy.antt.
module

public import Rattle.Logic.Sep.Adequate.Statics

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Memory
  Rattle.Triples Rattle.Triples.State Rattle.Ownership
open Rattle.Triples.State.Fresh (Bank view)

variable {C : Type} {m : RunClaims} {p : Program} {z : Placement p.declarations.target}
  {mem : Memory}

variable {interpret : C → Pred C} {D : Declarations} {contracts : Contracts C}
  {n credits : Nat}
local notation "L" => Typing.Setting.logic (Stored.setting interpret D m contracts)

def first_credits (C : Type) (credits : Nat) :=
  Ghost.each_below credits fun i => var C .credits i .whole none

def first_share (C : Type) (m : RunClaims) :=
  if m.retires_main then var C .stakes 0 (.half .whole) .vacant else running C m .whole

def first_log (C : Type) := var C .log 0 (.half .whole) []

def setback_bound (C : Type) :=
  someA fun i => someA fun q => var C .setbacks i q true

def endowment (C : Type) (m : RunClaims) (p : Program)
    (z : Placement p.declarations.target) (credits : Nat) :=
  ledger C m
  ∗ statics_bytes C p z p.statics
  ∗ first_log C
  ∗ (obligations C 0 [] ∗ var C .locals 0 (.half .whole) [])
  ∗ setback_bound C
  ∗ first_credits C credits
  ∗ first_share C m

/-- The fresh machine owns every cell of the machine tables exclusively.
The remaining tables are available for the client's ghost resources. -/
def machine_table : Table → Bool
  | .atoms
  | .notes
  | .cells
  | .phases
  | .loans
  | .fractions
  | .invariants
  | .predicates
  | .algebras
  | .laws => false
  | _ => true

def machine_fresh (C : Type) : Pred C where
  holds _ r :=
    ∀ f t,
      (space C).join r f t → ∀ i, machine_table i = true → ∀ j k l, f i j k l = .empty
  mono := by
    intro _ _ _ _ _ _ j h f t u
    obtain ⟨y,g,e⟩ := (space C).assoc j u
    intro i yes a b c
    have z := g i a b c
    rw [h y t e i yes] at z
    exact (show ∀ {X : Type} {a b : Ghost.Cell X}, Ghost.Join a b .empty → b = .empty
      from by intro X a b j; cases j <;> rfl) z

theorem machine_possible {G : Pred C} {r : Bank C} (g : G.holds view r)
    (free : ∀ i, machine_table i = true → ∀ j k l, r i j k l = .empty)
    : Valid (machine_fresh C ∗ G) := by
  let a : Bank C := fun i _ _ _ => if machine_table i then .unused else .empty
  let b : Bank C := fun i j k l => if machine_table i then .unused else r i j k l
  refine ⟨b,a,r,?_,?_,g⟩
  · intro i j k l
    cases e : machine_table i with
    | false => simp [a,b,e]; exact .right _
    | true => rw [free i e]; simp [a,b,e]; exact .left _
  intro f t u i yes j k l
  have s := u i j k l
  simp only [a,yes,ite_true] at s
  exact (show ∀ {X : Type} {a b : Ghost.Cell X}, Ghost.Join .unused a b → a = .empty
    from by intro X a b j; cases j; rfl) s

namespace Endowment

theorem credits_ready (count : Nat)
    : Entails (supply C .credits none 0)
        (supply C .credits none count ∗ first_credits C count) := by
  induction count with
  | zero => rw [first_credits,Ghost.each_below,sep_emp]; exact entails_refl _
  | succ count ih =>
      have e : Entails (supply C .credits none count)
          (supply C .credits none (count+1) ∗ var C .credits count .whole none) := by
        apply Ghost.split
        intro i j k
        by_cases a : i = count
        · subst i; simp [show ¬ count+1 ≤ count by omega]; exact .to_second _
        by_cases h : count < i
        · simp [a,Nat.le_of_lt h,show count + 1 ≤ i from h]; exact .to_first _
        simp [a,show ¬ count ≤ i by omega,show ¬ count+1 ≤ i by omega]
        exact .to_first _
      rw [first_credits,Ghost.each_below,← sep_assoc]
      exact ih.then' (frame e (entails_refl _))

private def extra (C : Type) (m : RunClaims) (n : Nat) : Bank C
  | .locals,_,_,_ => .part (Ghost.half Ghost.full) []
  | .owed,_,_,_ => .part (Ghost.half Ghost.full) []
  | .stakes,_,_,_ => .part (Ghost.half Ghost.full) .vacant
  | .running,i,_,_ => if m.retires_main || i != 0 then .empty else .part Ghost.full ()
  | .log,i,_,_ => if i = 0 then .part (Ghost.half Ghost.full) [] else .empty
  | .setbacks,i,_,_ => if i = n then .part (Ghost.half Ghost.full) true else .empty
  | .horizons,_,_,_ => .part Ghost.full false
  | .credits,_,_,_ => .part Ghost.full none
  | _,_,_,_ => .empty

private def running_share (C : Type) (m : RunClaims) :=
  if m.retires_main then emp else running C m .whole

private theorem extra_ready
    : (reserve C 0
        ∗ supply C .credits none 0
        ∗ first_log C
        ∗ setback_bound C
        ∗ running_share C m).holds
        view (extra C m n) := by
  apply Fresh.split [.horizons,.owed,.locals,.stakes]
  · apply Fresh.split [.horizons]
    · exact Fresh.give fun _ _ _ => rfl
    apply Fresh.split [.owed]
    · exact Fresh.give fun _ _ _ => rfl
    apply Fresh.split [.locals] <;> exact Fresh.give fun _ _ _ => rfl
  apply Fresh.split [.credits]
  · exact Fresh.give fun _ _ _ => rfl
  apply Fresh.split [.log]
  · apply Fresh.give
    intro i j k; cases i <;> rfl
  apply Fresh.split [.setbacks]
  · refine ⟨n,.half .whole,?_⟩
    apply Fresh.give
    intro i j k
    change Ghost.fragment (if i = n then some (.half .whole,true) else none) =
      if i = n then .part (Ghost.half Ghost.full) true else .empty
    split <;> rfl
  unfold running_share running
  split
  · trivial
  rename_i openGate
  split
  · apply Fresh.give
    intro i j k
    change Ghost.fragment (if i = 0 then some (.whole,()) else none) =
      if m.retires_main || i != 0 then .empty else .part Ghost.full ()
    cases i <;> simp [openGate] <;> rfl
  trivial

private def resources (C : Type) (m : RunClaims) (n : Nat) : Bank C
  | .owed,_,_,_ => .part Ghost.full []
  | .stakes,_,_,_ => .part Ghost.full .vacant
  | .running,i,_,_ => if i = 0 then .part Ghost.full () else .empty
  | .promises,i,j,k => Fresh.ledger_bank C m.retires_main Table.promises i j k
  | .retired,i,j,k => Fresh.ledger_bank C m.retires_main Table.retired i j k
  | .receipts,i,j,k => Fresh.ledger_bank C m.retires_main Table.receipts i j k
  | .closing,i,j,k => Fresh.ledger_bank C m.retires_main Table.closing i j k
  | .waits,i,j,k => Fresh.ledger_bank C m.retires_main Table.waits i j k
  | t,i,j,k => extra C m n t i j k

private theorem shares
    : (space C).join (Fresh.ledger_bank C m.retires_main)
        (extra C m n) (resources C m n) := by
  intro t i j k
  cases t <;> first | exact .left _ | exact .right _ |
    exact .parts (by simp only [Ghost.half]; grind) | skip
  cases e : m.retires_main <;> cases i <;>
    simp [resources,extra,Fresh.ledger_bank,Fresh.take,Fresh.owners_at,e] <;>
    first | exact .left _ | exact .right _

private theorem static_join (s : State.Stored) (k : Nat)
    : ∃ t, Ghost.Join (Ghost.fragment (kept_piece s k)) (Statics.offered s k) t := by
  cases s with
  | absent => exact ⟨_,.left _⟩
  | stored x w =>
      cases w <;> cases k
      · exact ⟨.part (Ghost.half Ghost.full) (some x),
          .parts (by change (Ghost.half (Ghost.half Ghost.full)).amount +
            (Ghost.half (Ghost.half Ghost.full)).amount = _; simp only [Ghost.half]; grind)⟩
      · exact ⟨.part Ghost.full none,.parts (by change (Ghost.half Ghost.full).amount + (Ghost.half Ghost.full).amount = _; simp only [Ghost.half]; grind)⟩
      · exact ⟨.part Ghost.full (some x),.parts (by change (Ghost.half Ghost.full).amount + (Ghost.half Ghost.full).amount = _; simp only [Ghost.half]; grind)⟩
      · exact ⟨_,.right _⟩

set_option maxHeartbeats 900000 in
private theorem allocate_cell (C : Type) (m : RunClaims) (mem : Memory) (n : Nat)
    (i : Table) (j k l : Nat)
    : ∃ x y,
        Ghost.Join (Fresh.system_for C mem n i j k l) (resources C m n i j k l) x
        ∧ Ghost.Join x (Statics.grants C mem i j k l) y
        ∧ (machine_table i = false → y = .empty) := by
  cases i <;> first
    | exact ⟨_,_,.left _,.left _,fun h => by contradiction⟩
    | exact ⟨_,_,.right _,.left _,fun h => by contradiction⟩
    | exact ⟨_,_,.left _,.left _,fun _ => rfl⟩
    | exact ⟨.part Ghost.full _,_,.parts (by simp only [Ghost.half]; grind),.left _,
        fun h => by contradiction⟩
    | skip
  case bytes =>
    obtain ⟨y,u⟩ := static_join (contents_of mem j k) l
    exact ⟨_,y,.left _,u,fun h => by contradiction⟩
  case accesses =>
    change ∃ x y : Ghost.Cell Bool,
      Ghost.Join (if (shapes mem j).isNone then .part Ghost.full false else .empty) .empty x ∧
      Ghost.Join x (if (shapes mem j).isNone then .empty else .part Ghost.full false) y ∧ _
    split
    · exact ⟨_,_,.left _,.left _,by simp [machine_table]⟩
    exact ⟨_,_,.left _,.right _,by simp [machine_table]⟩
  case addresses =>
    change ∃ x y : Ghost.Cell Unit,
      Ghost.Join (Ghost.fragment ((Fresh.spare mem j).map fun a => (.whole,a))) .empty x ∧
      Ghost.Join x (if (Fresh.spare mem j).isNone then .part Ghost.full () else .empty) y ∧ _
    cases Fresh.spare mem j
    · exact ⟨_,_,.left _,.right _,by simp [machine_table]⟩
    · exact ⟨_,_,.left _,.left _,by simp [machine_table]⟩
  case waits =>
    cases j
    · exact ⟨.part Ghost.full _,_,.parts (by simp only [Ghost.half]; grind),.left _,
        by simp [machine_table]⟩
    · exact ⟨_,_,.left _,.left _,by simp [machine_table]⟩
  case log =>
    cases j
    · exact ⟨.part Ghost.full _,_,.parts (by simp only [Ghost.half]; grind),.left _,
        by simp [machine_table]⟩
    · exact ⟨_,_,.left _,.left _,by simp [machine_table]⟩
  case setbacks =>
    by_cases e : j = n
    · subst j
      simp only [Fresh.system_for,Fresh.system_at,resources,extra,ite_true,Nat.lt_irrefl,
        ite_false]
      exact ⟨.part Ghost.full _,_,.parts (by simp only [Ghost.half]; grind),.left _,
        by simp [machine_table]⟩
    simp only [resources,extra,ite_eq_right e]
    exact ⟨_,_,.left _,.left _,by simp [machine_table]⟩

private theorem resources_ready
    : (ledger C m
        ∗ reserve C 0
        ∗ supply C .credits none 0
        ∗ first_log C
        ∗ setback_bound C
        ∗ running_share C m).holds
        view (resources C m n) :=
  ⟨_,_,shares,Fresh.ledger_ready m.retires_main id,extra_ready⟩

private theorem prepare (credits : Nat)
    : ((L).mint
        ∗ reserve C 1
        ∗ ledger C m
        ∗ first_log C
        ∗ (L).thread_start 0
        ∗ setback_bound C
        ∗ first_credits C credits
        ∗ first_share C m).holds
        view (resources C m n) := by
  let S := support interpret D m contracts
  have start : Entails (reserve C 0)
      (((L).thread_start 0 ∗ (L).vacant_stake 0) ∗ reserve C 1) := S.fresh 0 view
  have issue : Entails (supply C .credits none 0)
      ((L).mint ∗ first_credits C credits) :=
    (credits_ready credits).then' (frame (fun _ _ h => ⟨credits,h⟩) (entails_refl _))
  have stake : Entails ((L).vacant_stake 0 ∗ running_share C m) (first_share C m) := by
    unfold first_share running_share
    split
    · exact discard
    exact fun _ _ ⟨a,b,j,_,h⟩ => (running C m .whole).mono (fun _ => id) ((space C).comm j) h
  have h := (frame (entails_refl _) (frame start (frame issue (entails_refl _))))
    _ _ (resources_ready (m := m) (C := C) (n := n))
  rw [show ((L).mint ∗ reserve C 1 ∗ ledger C m ∗ first_log C ∗ (L).thread_start 0 ∗
      setback_bound C ∗ first_credits C credits ∗ first_share C m) =
      first_share C m ∗ (L).mint ∗ reserve C 1 ∗ ledger C m ∗ first_log C ∗
        (L).thread_start 0 ∗ setback_bound C ∗ first_credits C credits by ac_rfl]
  apply frame stake (entails_refl _) _ _
  apply (show ∀ {P Q : Pred C},
                P = Q → Q.holds view (resources C m n) → P.holds view (resources C m n)
          from by rintro _ _ rfl; exact id)
    _ h
  ac_rfl

theorem state_initial (loaded : initial_memory p z = .done mem)
    (agree : ∀ id q, m.static_pointer id = some q → static_from p z id = some q)
    (allows : m.Allowed []) (credits n : Nat)
    : Entails (machine_fresh C)
        (upd
          ((L).machine_state (initial mem) n
            ∗ (L).mint
            ∗ reserve C 1
            ∗ endowment C m p z credits)) := by
  let cell := allocate_cell C m mem n
  let x : Bank C := fun t i j k => (cell t i j k).choose
  let y : Bank C := fun t i j k => (cell t i j k).choose_spec.choose
  have a : (space C).join (Fresh.system_for C mem n) (resources C m n) x :=
    fun t i j k => (cell t i j k).choose_spec.choose_spec.1
  have b : (space C).join x (Statics.grants C mem) y :=
    fun t i j k => (cell t i j k).choose_spec.choose_spec.2.1
  have list := Adequate.loaded loaded
  have mach : ((L).machine_state (initial mem) n).holds view (Fresh.system_for C mem n) :=
    Fresh.system_ready_for n list.apart (list.pointers agree) list.complete allows
  let Q := (L).mint ∗ reserve C 1 ∗ ledger C m ∗ first_log C ∗ (L).thread_start 0 ∗
      setback_bound C ∗ first_credits C credits ∗ first_share C m
  let P := ((L).machine_state (initial mem) n ∗ Q) ∗ statics_bytes C p z p.statics
  have proof : P.holds view y :=
    ⟨_,_,b,⟨_,_,a,mach,prepare credits⟩,Statics.ready list⟩
  have eq : (L).machine_state (initial mem) n ∗ (L).mint ∗ reserve C 1 ∗
      endowment C m p z credits = P := by
    unfold endowment P Q
    change _ ∗ _ ∗ _ ∗ ledger C m ∗ _ ∗ first_log C ∗ (L).thread_start 0 ∗ _ = _
    ac_rfl
  rw [eq]
  rintro v r h f ⟨t,j⟩
  let out : Bank C := fun i a b c => if machine_table i then y i a b c else f i a b c
  refine ⟨
    y,
    P.mono (v := view) (fun _ e => False.elim (Bool.false_ne_true e))
      ((space C).right_unit _) proof,
    out,?_
  ⟩
  intro i l u d
  cases e : machine_table i with
  | true =>
      simp only [out,e,ite_true,h f t j i e]
      exact .left _
  | false =>
      have empty : y i l u d = .empty := (cell i l u d).choose_spec.choose_spec.2.2 e
      simp only [out,e,Bool.false_eq_true,ite_false,empty]
      exact .right _

end Endowment

/-- Client obligations for a successful placement. Ghost resources may
depend on the placement. They must coexist with a fresh machine. -/
structure Proved (interpret : C → Pred C) (D : Declarations) (m : RunClaims)
    (contracts : Contracts C) (p : Program) (z : Placement p.declarations.target)
    (i : Invocation) where
  pointers : ∀ id q, m.static_pointer id = some q → static_from p z id = some q
  allows_nothing : m.Allowed []
  ghosts : Pred C
  possible : Valid (machine_fresh C ∗ ghosts)
  credits : Nat
  starts
    : Entails (ghosts ∗ endowment C m p z credits)
        ( let logic := (Stored.setting interpret D m contracts).logic
          upd ((logic.world ∗ logic.outer) ∗ shift logic (main_call logic i)))

variable {i : Invocation}

theorem Proved.resources (h : Proved interpret D m contracts p z i)
    (ok : initial_memory p z = .done mem) (n : Nat)
    : Live L (initial mem) n (empty_history.views 0) (main_call L i) (reserve C 1) := by
  let S := support interpret D m contracts
  have init := h.possible.update (Endowment.state_initial (interpret := interpret)
    (D := D) (contracts := contracts) ok h.pointers h.allows_nothing h.credits n)
  have begin : Valid ((h.ghosts ∗ endowment C m p z h.credits) ∗
      (L).machine_state (initial mem) n ∗ (L).mint ∗ reserve C 1) :=
    Valid.permute (by ac_rfl) init
  apply shift_live S.toObjectiveState
  have ready : Valid (shift L (main_call L i) ∗ everything L (initial mem) n ∗
      (L).mint ∗ reserve C 1) := by
    unfold everything
    exact Valid.permute (by ac_rfl) (begin.update h.starts)
  exact ready

theorem started_of_proved (defined : ∀ z, initial_memory p z ≠ .undefined)
    (h : ∀ z mem, initial_memory p z = .done mem → Proved interpret D m contracts p z i)
    : Started (support interpret D m contracts) p i where
  defined := defined
  resources z mem ok := (h z mem ok).resources ok

end Rattle.Sep.Adequate
