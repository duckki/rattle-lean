-- Local: Prove the RefCell reader-count transitions and permit transfers in Rattle.
module

public import Rust.Logic.Typing.Library.RefCell.Shared
public import Rust.Proofs.Compatibility.Library.RefCell

import Rust.Proofs.Compatibility.References.Scalars

@[expose] public section

namespace Rust.Library.RefCell

open Rattle Rattle.Assertions Rattle.Denotation Rattle.Language Rattle.Ownership
  Rattle.Sep.Statements
open Rattle.Trees Rattle.Triples Rattle.Triples.State Rust.Boundary
open Rust.Transfers Rust.References

variable {C : Type} {L : Logic (space C)} {claims : RunClaims} {c : Claim}
  {p : Pointer} {F : Pred C} {permit : ReaderPermits C}

private theorem decoded_counter {n : Nat} (fits : n < 2 ^ 64)
    : read_number x86_64.endianness 8
        (overwrite (range 0 8) (counterBytes n) (fun _ => .uninit))
      = some n :=
  Write.stored_number _ _ _ _ fits

/-- A successful read issues one guard's count. The saturated counter is preserved. -/
theorem try_read {n : Nat} (fits : n < 2 ^ 63)
    (machine : L.machine_state = machine_state C claims)
    : Triple L c (counterAt C p n ∗ F) (tryRead p)
        (fun v =>
          given (v = decide (n + 1 < 2 ^ 63))
            (counterAt C p (if n + 1 < 2 ^ 63 then n + 1 else n) ∗ F)) := by
  unfold tryRead
  apply Bind.bind_when (read_counter n machine)
  rintro _ rfl
  have limit : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  have next : n + 1 < 2 ^ 64 := by omega
  rw [decoded_counter (Nat.lt_trans fits limit)]
  simp only [Nat.mod_eq_of_lt next, Nat.zero_lt_succ, true_and]
  split <;> rename_i success
  · simp only [success, decide_true]
    exact write_counter machine
  · simp only [success, decide_false]
    exact Triple.ret (fun _ _ h => ⟨rfl,h⟩)

/-- Releasing a live reader removes exactly one count. -/
theorem release_reader {n : Nat} (positive : 0 < n) (fits : n < 2 ^ 63)
    (machine : L.machine_state = machine_state C claims)
    : Triple L c (counterAt C p n ∗ F) (releaseReader p)
        (fun v => given (v = .unit) (counterAt C p (n - 1) ∗ F)) := by
  unfold releaseReader
  apply Bind.bind_when (read_counter n machine)
  rintro _ rfl
  have limit : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  rw [decoded_counter (Nat.lt_trans fits limit)]
  simp only [positive, fits, and_self, ite_true]
  exact write_counter machine

/-- A writer sees the actual reader count. A positive count blocks acquisition
    and leaves that count intact. -/
theorem try_writer {n : Nat} (fits : n < 2 ^ 63)
    (machine : L.machine_state = machine_state C claims)
    : Triple L c (counterAt C p n ∗ F) (tryAcquire p)
        (fun v =>
          given (v = (n == 0))
            ((if n = 0 then flag C p true else counterAt C p n) ∗ F)) := by
  unfold tryAcquire
  apply Bind.bind_when (read_counter n machine)
  rintro _ rfl
  have limit : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  rw [decoded_counter (Nat.lt_trans fits limit)]
  cases n with
  | zero => exact write_counter machine
  | succ => exact Triple.ret (fun _ _ h => ⟨rfl,h⟩)

private theorem reader_state {idle live : List Nat}
    (valid : (idle ++ live).Nodup ∧ live.length < 2 ^ 63)
    : readers permit p idle live = counterAt C p live.length ∗ permits permit idle :=
  assertion_eq (fun _ _ h => h.2) (fun _ _ h => ⟨valid,h⟩)

private theorem move_permit (id : Nat) (idle live : List Nat)
    : ((id :: idle) ++ live).Perm (idle ++ id :: live) := by
  simpa only [List.cons_append,List.nil_append,List.append_assoc]
    using (List.perm_append_comm (l₁ := [id]) (l₂ := idle)).append_right live

/-- Observing the counter of a cell with shared guards yields the encoded
    length of the live-permit list and preserves that list. -/
theorem readers_count {idle live : List Nat}
    (machine : L.machine_state = machine_state C claims)
    : Triple L c (readers permit p idle live ∗ F) (loadFlag p)
        (fun bytes =>
          given (read_number x86_64.endianness 8 bytes = some live.length)
            (readers permit p idle live ∗ F)) := by
  change Triple L c (given _ _ ∗ F) _ _
  rw [factor_fact]
  apply Bind.with_fact
  intro valid
  rw [sep_assoc]
  apply Bind.consequence (entails_refl _)
    (read_counter (rest := permits permit idle ∗ F) live.length machine)
  rintro _ v r ⟨rfl,owned⟩
  have limit : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  refine ⟨decoded_counter (Nat.lt_trans valid.2 limit),?_⟩
  rw [reader_state valid,sep_assoc]
  exact owned

/-- Borrowing transfers an unused permit out of the cell and increments the
    stored count. Each returned guard carries its own permit. -/
theorem borrow_run {a : SharedAbi} {id : Nat} {idle live : List Nat}
    (fits : live.length + 1 < 2 ^ 63)
    (machine : L.machine_state = machine_state C claims)
    : Triple L c (readers permit p (id :: idle) live ∗ F) (a.borrow [.ptr p])
        (fun v =>
          given (v = a.guardValue p)
            ((readers permit p idle (id :: live) ∗ permit id) ∗ F)) := by
  unfold readers
  rw [factor_fact]
  apply Bind.with_fact
  rintro ⟨distinct,within⟩
  simp only [sep_assoc, SharedAbi.borrow]
  have read := try_read (c := c) (p := p) (F := permits permit (id :: idle) ∗ F) within machine
  simp only [fits,decide_true,ite_true] at read
  apply Bind.bind_when read
  rintro _ rfl
  apply Triple.ret
  intro v r owned
  refine ⟨rfl,?_⟩
  have resulting : (idle ++ id :: live).Nodup := (move_permit id idle live).nodup distinct
  have ok : (idle ++ id :: live).Nodup ∧ (id :: live).length < 2 ^ 63 := ⟨resulting,fits⟩
  have state := reader_state (permit := permit) (p := p) ok
  change (readers permit p idle (id :: live) ∗ (permit id ∗ F)).holds v r
  rw [state]
  have reorder : counterAt C p (live.length + 1) ∗ (permits permit (id :: idle) ∗ F) =
      (counterAt C p (id :: live).length ∗ permits permit idle) ∗ (permit id ∗ F) := by
    simp only [permits,List.length_cons]
    ac_rfl
  rwa [← reorder]

/-- Dropping any live reader, in either order, returns its permit to the
    cell. The stored count becomes the length of the remaining list. -/
theorem drop_run {a : SharedAbi} {id : Nat} {idle left right : List Nat}
    (machine : L.machine_state = machine_state C claims)
    : Triple L c ((readers permit p idle (left ++ id :: right) ∗ permit id) ∗ F)
        (dropReader [a.guardValue p])
        (fun v =>
          given (v = .unit) (readers permit p (id :: idle) (left ++ right) ∗ F)) := by
  rw [sep_assoc]
  change Triple L c (given _ _ ∗ (permit id ∗ F)) _ _
  rw [factor_fact]
  apply Bind.with_fact
  rintro ⟨distinct,within⟩
  have count : (left ++ id :: right).length = (left ++ right).length + 1 := by simp; omega
  have next : ((id :: idle) ++ (left ++ right)).Nodup := by
    have moved := (move_permit id (idle ++ left) right).symm.nodup
      (by simpa only [List.append_assoc] using distinct)
    simpa only [List.cons_append,List.append_assoc] using moved
  have small : (left ++ right).length < 2 ^ 63 := by omega
  have state := reader_state (permit := permit) (p := p) ⟨next,small⟩
  change Triple L c ((counterAt C p (left ++ id :: right).length ∗ permits permit idle) ∗
    (permit id ∗ F)) (releaseReader p) _
  rw [sep_assoc,count]
  refine Bind.consequence (entails_refl _)
    (release_reader (n := (left ++ right).length + 1) (by omega) (by omega)
      (F := permits permit idle ∗ (permit id ∗ F)) machine) ?_
  intro _ v r ⟨same,owned⟩
  refine ⟨same,?_⟩
  rw [state]
  simp only [Nat.add_sub_cancel] at owned
  simp only [permits]
  have order : counterAt C p (left ++ right).length ∗ (permits permit idle ∗ (permit id ∗ F)) =
      (counterAt C p (left ++ right).length ∗ (permit id ∗ permits permit idle)) ∗ F := by
    ac_rfl
  rwa [← order]

theorem writer_run {a : SharedAbi} {idle live : List Nat}
    (machine : L.machine_state = machine_state C claims)
    : Triple L c (readers permit p idle live ∗ F) (a.cell.acquire [.ptr p])
        (fun v =>
          given (v = a.cell.borrowResult p (!live.isEmpty))
            ((if live.isEmpty then
                flag C p true ∗ permits permit idle
              else
                readers permit p idle live)
              ∗ F)) := by
  change Triple L c (given _ _ ∗ F) _ _
  rw [factor_fact]
  apply Bind.with_fact
  rintro ⟨distinct,within⟩
  simp only [sep_assoc, Abi.acquire]
  apply Bind.bind_when (try_writer (p := p) (F := permits permit idle ∗ F) within machine)
  rintro _ rfl
  cases live with
  | nil =>
      apply Triple.ret
      intro v r h
      refine ⟨rfl,?_⟩
      change ((flag C p true ∗ permits permit idle) ∗ F).holds v r
      rw [sep_assoc]
      exact h
  | cons id rest =>
      apply Triple.ret
      intro v r h
      refine ⟨rfl,?_⟩
      change (readers permit p idle (id :: rest) ∗ F).holds v r
      rw [reader_state ⟨distinct,within⟩,sep_assoc]
      exact h

/-- The selected provider implements the effect row at the linked call. -/
theorem shared_meets {D : Declarations} {a : SharedAbi}
    {imports : Nat → Option SharedEntry} {api : Callee → Effect C → Prop}
    (interpret : C → Pred C)
    (writer
      : ∀ p,
          a.cell.InBounds D p
          → ∀ busy, HasType D a.cell.result (a.cell.borrowResult p busy))
    (typedReader : ∀ p, a.cell.InBounds D p → HasType D a.guard (a.guardValue p))
    {me : Nat} {callee : Callee} {vs : List Value} {result : Concrete}
    (row : (effectContracts D api).Ghost (.call callee vs result))
    (selected : SharedRegistered a permit D imports callee row.val)
    : let L := (Stored.setting interpret D claims (effectContracts D api)).logic
      Triple L ⟨me,partial_fold⟩ (L.pre me (.call callee vs result) row)
        (match imports callee.id with
          | some entry => a.provider entry vs
          | none => node .fault)
        (L.post me (.call callee vs result) row) := by
  intro L
  obtain ⟨e,_,resultEq,args⟩ := row
  change SharedRegistered a permit D imports callee e at selected
  change result = e.result at resultEq
  subst result
  cases selected with
  | borrow which idle live bounds fits =>
      simp only [which,SharedAbi.provider]
      exact meets_exact (typedReader _ bounds) (borrow_run fits (claims := claims) rfl)
  | drop which idle left right =>
      simp only [which,SharedAbi.provider]
      exact meets_exact ⟨rfl,_,rfl⟩ (drop_run (claims := claims) rfl)
  | writer which idle live bounds =>
      simp only [which,SharedAbi.provider]
      exact meets_exact (writer _ bounds _) (writer_run (claims := claims) rfl)

end Rust.Library.RefCell
