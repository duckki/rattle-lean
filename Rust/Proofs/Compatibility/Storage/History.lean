-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rust.Proofs.Compatibility.Storage.Spec
public import Rust.Logic.BorrowSafety.Analysis.LocalCoverage

import Rust.Proofs.Compatibility.References.Read

@[expose] public section
namespace Rust.Storage
open Rust.References
open Rattle Rattle.Language Rattle.Memory Rattle.Machine

variable {t : Target} {me : ThreadId} {w : World} {m : Memory} {a n align : Nat}

private theorem recorded (seen : Seen me w) (op : MemoryOp) (choice : MemoryChoice op)
    {answer : MemoryAnswer op} {entry : Machine.Access}
    (memory : perform_memory t op choice w.memory = .done (answer,m))
    (event : plain_access op answer = some entry)
    : ∃ after,
        perform t me (.plain op) choice w = .done (answer,after)
        ∧ after.memory = m
        ∧ Seen me after := by
  have visible : sees_conflicts (w.history.views me) entry 0 w.history.accesses = true := by
    apply Read.seen_all
    intro i old h _
    rw [Nat.zero_add]
    exact seen i (List.getElem?_eq_some_iff.mp h).choose
  let next := Read.afterAccess w.history me entry
  refine ⟨
    {w with memory := m,history := next,trace := refusals op answer w.trace},?_,
    rfl,?_
  ⟩
  · simp only [perform,perform_plain,memory]
    change (do
      let h ← (match plain_access op answer with
        | some x => record_access me x w.history
        | none => Result.done w.history)
      Result.done (answer,{w with memory := m,history := h,trace := refusals op answer w.trace})) = _
    rw [event]
    have step : record_access me entry w.history = .done next := by
      rw [record_access,visible]
      rfl
    simp only [step]
    rfl
  · intro k hk
    change k < next.accesses.length at hk
    change next.views me k = true
    simp [next,Read.afterAccess,learn] at hk
    simp [next,Read.afterAccess,learn,Machine.join,eqb]
    by_cases eq : w.history.accesses.length = k
    · exact .inl eq
    · exact .inr (seen k (by omega))

def stack (a n : Nat) (xs : Bytes) := new_block .stack (range a n) xs

private theorem found (m : Memory) (a n : Nat) (xs : Bytes)
    : access (m ++ [stack a n xs]) (pointer_into m.length a) n
      = .done (m.length,stack a n xs) := by
  have get : (m ++ [stack a n xs])[m.length]? = some (stack a n xs) := by simp
  rw [access]
  change (do
    let b ← required (m ++ [stack a n xs])[m.length]?
    require (b.live && is_inside (range a n) b.addresses)
    require (!Language.any (overlap (range a n)) b.holes)
    Result.done (m.length,b)) = _
  rw [get]
  have inside : is_inside (range a n) (range a n) = true := by simp [is_inside,leb]
  change (do
    require (true && is_inside (range a n) (range a n))
    require true
    Result.done (m.length,stack a n xs)) = _
  rw [inside]
  rfl

private def fill (a n : Nat) (xs : Bytes) :=
  overwrite (range a n) xs (fun _ => .uninit)

private theorem store (m : Memory) (xs : Bytes) (aligned : a % align = 0)
    : perform_memory t (.store (pointer_into m.length a) n align xs) ()
        (m ++ [stack a n (fun _ => .uninit)])
      = .done ((),m ++ [stack a n (fill a n xs)]) := by
  simp only [perform_memory,store_bytes]
  change (do
    let mem ← (require (eqb (a % align) 0) >> cond (eqb n 0)
      (Result.done (m ++ [stack a n (fun _ => .uninit)]))
      (access _ _ n >>= write_block _ _ n xs))
    Result.done ((),mem)) = _
  rw [aligned,found]
  by_cases z : n = 0
  · subst n
    have eq : fill a 0 xs = fun _ => .uninit := by
      funext i
      have empty : in_range (range a 0) i = false := by simp only [Bool.eq_false_iff,ne_eq,Read.member]; omega
      simp [fill,overwrite,empty]
    rw [eq]
    rfl
  have nz : eqb n 0 = false := by simp [eqb,Bool.eq_false_iff,Nat.beq_eq,z]
  rw [nz]
  change Result.done ((),(m ++ [_]).set m.length (stack a n (fill a n xs))) = _
  simp [List.set_append_right]
  rfl

private theorem load (m : Memory) (xs : Bytes) (aligned : a % align = 0)
    : let mem := m ++ [stack a n (fill a n xs)]
      perform_memory t (.load (pointer_into m.length a) n align) () mem
      = .done (fill 0 n xs,mem) := by
  intro mem
  have same : overwrite (range 0 n) (from_offset a (fill a n xs)) (fun _ => .uninit) = fill 0 n xs := by
    funext i
    have test : in_range (range a n) (a+i) = in_range (range 0 n) i := by
      apply Bool.eq_iff_iff.mpr
      rw [Read.member,Read.member]; omega
    simp only [fill,overwrite,from_offset]
    cases h : in_range (range 0 n) i
    · rfl
    · simp [range] at test h ⊢
      rw [test,h]
  simp only [perform_memory,load_bytes,mem]
  change (do
    let data ← (require (eqb (a % align) 0) >>
      cond (eqb n 0) (Result.done (fun _ : Nat => Byte.uninit))
        (do
          let hit ← access mem (pointer_into m.length a) n
          Result.done (overwrite (range 0 n)
            (from_offset a hit.2.contents) (fun _ => .uninit))))
    Result.done (data,mem)) = _
  unfold mem
  rw [aligned,found]
  cases h : eqb n 0
  · change Result.done (overwrite (range 0 n) (from_offset a (fill a n xs)) (fun _ => .uninit),_) = _
    rw [← same]
    rfl
  · have z : n = 0 := by simpa [eqb] using h
    subst n
    have eq : fill 0 0 xs = fun _ => .uninit := by
      funext i
      have empty : in_range (range 0 0) i = false := by simp only [Bool.eq_false_iff,ne_eq,Read.member]; omega
      simp [fill,overwrite,empty]
    rw [eq]
    rfl

private theorem free (m : Memory) (xs : Bytes)
    : perform_memory t (.free_stack (pointer_into m.length a) n) () (m ++ [stack a n xs])
      = .done ((),m ++ [{stack a n xs with live := false}]) := by
  simp only [perform_memory,deallocate,found,Bind.bind,Memory.bind]
  have test : eqb n (stack a n xs).addresses.size = true := by simp [stack,new_block,range,eqb]
  rw [test]
  change Result.done ((),(m ++ [_]).set m.length {stack a n xs with live := false}) = _
  simp [List.set_append_right]
  rfl

private theorem stale (m : Memory) (xs : Bytes) (pos : 0 < n) (aligned : a % align = 0)
    : perform_memory t (.load (pointer_into m.length a) n align) ()
        (m ++ [{stack a n xs with live := false}])
      = .undefined := by
  have nz : eqb n 0 = false := by simp [eqb,Bool.eq_false_iff,Nat.beq_eq,Nat.ne_of_gt pos]
  have bad : access (m ++ [{stack a n xs with live := false}]) (pointer_into m.length a) n =
      .undefined := by
    let dead := {stack a n xs with live := false}
    have get : (m ++ [dead])[m.length]? = some dead := by simp
    rw [access]
    change (do
      let b ← required (m ++ [dead])[m.length]?
      require (b.live && is_inside (range a n) b.addresses)
      require (!Language.any (overlap (range a n)) b.holes)
      Result.done (m.length,b)) = _
    rw [get]
    rfl
  simp only [perform_memory,load_bytes,nz,Bool.cond_false,bad]
  change (do
    let bytes ← (require (eqb (a % align) 0) >> (do
      let hit ← (Result.undefined : Result (Nat × Block))
      Result.done (overwrite (range 0 n) (from_offset a hit.2.contents) (fun _ => .uninit))))
    Result.done (bytes,_)) = _
  rw [aligned]
  rfl

theorem fresh (t : Target) (m : Memory) (a n align : Nat)
    : let op := perform_memory t (.allocate_stack n align) a m
      op = .impossible
      ∨ 0 < a
        ∧ a + n < address_space t
        ∧ a % align = 0
        ∧ Language.all (is_clear_of (range a n)) m = true
        ∧ op = .done (pointer_into m.length a, m ++ [stack a n (fun _ => .uninit)]) := by
  intro op
  let ok := ltb 0 a && eqb (a % align) 0
  let fits := ltb (a+n) (address_space t)
  let apart := Language.all (is_clear_of (range a n)) m
  have eq : op = (do
      assume ok
      assume fits
      assume apart
      Result.done (pointer_into m.length a,m ++ [stack a n (fun _ => .uninit)])) := rfl
  rw [eq]
  cases h : ok
  · exact .inl rfl
  cases e : fits
  · exact .inl rfl
  cases clear : apart
  · exact .inl rfl
  simp [ok,ltb,eqb] at h
  simp [fits,ltb] at e
  exact .inr ⟨h.1,e,h.2,clear,rfl⟩

/-- All allocator choices, including impossible placements. Successful
    choices produce fresh provenance, support a full initialization and
    load, and leave the old blocks in place when the scope ends. -/
theorem stack_round_trip
    : ∀ (t : Target) (me : ThreadId) (w : World) (addr size align : Nat) (xs : Bytes),
        Seen me w
        → let begin := perform t me (.plain (.allocate_stack size align)) addr w
          begin = .impossible
          ∨ ∃ p allocated written loaded freed block,
              begin = .done (p,allocated)
              ∧ p = pointer_into w.memory.length addr
              ∧ 0 < addr
              ∧ addr + size < address_space t
              ∧ addr % align = 0
              ∧ perform t me (.plain (.store p size align xs)) () allocated
                = .done ((),written)
              ∧ perform t me (.plain (.load p size align)) () written
                = .done (overwrite (range 0 size) xs (fun _ => .uninit),loaded)
              ∧ perform t me (.plain (.free_stack p size)) () loaded = .done ((),freed)
              ∧ Seen me freed
              ∧ freed.memory = w.memory ++ [block]
              ∧ block.live = false
              ∧ (0 < size
                  → perform t me (.plain (.load p size align)) () freed
                    = .undefined) := by
  intro t me w addr size align xs seen begin
  let p := pointer_into w.memory.length addr
  let event := fun write => Machine.Access.mk ⟨w.memory.length,range addr size⟩ write false
  rcases fresh t w.memory addr size align with bad | ⟨pos,fits,aligned,_,alloc⟩
  · left
    simp only [begin,perform,perform_plain,bad]
    rfl
  right
  obtain ⟨w₁,first,h₁,s₁⟩ := recorded seen (.allocate_stack size align) addr
    (entry := event true) alloc rfl
  have put := store (t := t) (n := size) w.memory xs aligned
  rw [← h₁] at put
  obtain ⟨w₂,second,h₂,s₂⟩ := recorded s₁ (.store p size align xs) ()
    (entry := event true) put rfl
  have get := load (t := t) (n := size) w.memory xs aligned
  dsimp only at get
  rw [← h₂] at get
  obtain ⟨w₃,third,h₃,s₃⟩ := recorded s₂ (.load p size align) ()
    (entry := event false) get rfl
  have release := free (t := t) (a := addr) (n := size) w.memory (fill addr size xs)
  rw [← h₂,← h₃] at release
  obtain ⟨w₄,fourth,h₄,s₄⟩ := recorded s₃ (.free_stack p size) ()
    (entry := event true) release rfl
  refine ⟨p,w₁,w₂,w₃,w₄,_,first,rfl,pos,fits,aligned,second,third,fourth,s₄,h₄,rfl,?_⟩
  intro nz
  have bad := stale (t := t) w.memory (fill addr size xs) nz aligned
  simp only [perform,perform_plain,p,h₄,bad]
  rfl

end Rust.Storage
