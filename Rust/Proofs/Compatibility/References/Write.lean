-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rust.Proofs.Compatibility.References.Read

import Rattle.Logic.Sep.Adequate.State

@[expose] public section
namespace Rust.References.Write
open Rattle Rattle.Language Rattle.Memory Rattle.Machine Rattle.Denotation
open Rattle.Triples Rattle.Triples.State Rattle.Assertions Rattle.Ownership
open Rust.References.Read (entails_of_eq member)

variable {C : Type} {p : Pointer} {xs ys : Bytes} {size align a b me : Nat}
  {h : History} {w : World} {v : View} {r s t : Fresh.Bank C} {c d : Contents}

-- A full client share and the machine's matching share jointly own the
-- value. Only this pair can change the byte without disturbing a frame.
private def combined (c : Contents) (b a : Nat) (x : Byte) : Ghost.Pieces (Option Byte) :=
  fun i j k =>
    if i = b ∧ j = a then
      some (.whole,if k = 0 then some x else none)
    else
      kept_piece (c i j) k

private theorem halves {x : Byte} (ok : c b a = .stored x true) (i j k : Nat)
    : Ghost.Splits (combined c b a x i j k)
        (if i = b ∧ in_range (range a 1) j then value_piece .whole x k else none)
        (kept_piece (c i j) k) := by
  have single : in_range (range a 1) j = true ↔ j = a := by rw [member]; omega
  unfold combined
  simp only [single]
  by_cases e : i = b ∧ j = a
  · obtain ⟨rfl,rfl⟩ := e
    simp only [and_self,↓reduceIte,ok]
    cases k
    · exact .in_halves .whole (some x)
    · exact .to_first _
  simp only [e,↓reduceIte]
  exact .to_second _

private def Agreement (c d : Contents) (b a : Nat) (x y : Byte) :=
  c b a = .stored x true
  ∧ d b a = .stored y true
  ∧ ∀ i j, ¬ (i = b ∧ j = a) → d i j = c i j

private theorem modify_one {x y : Byte} (hit : Agreement c d b p.address x y)
    (id : block_id p = some b)
    : Entails (at_view (byte_at C .whole p x) v ∗ values_state C c)
        (upd (at_view (byte_at C .whole p y) v ∗ values_state C d)) := by
  let value := fun x => over C .bytes ⟨b,range p.address 1⟩ (fun _ => value_piece .whole x)
  have one : Entails (value x ∗ values_state C c) (owns C .bytes (combined c b p.address x)) :=
    Ghost.combine (halves hit.1)
  have two : Entails (owns C .bytes (combined d b p.address y)) (value y ∗ values_state C d) :=
    Ghost.split (halves hit.2.1)
  have change : Entails (owns C .bytes (combined c b p.address x))
      (upd (owns C .bytes (combined d b p.address y))) := by
    apply Ghost.change
    intro i j k
    unfold combined
    split
    · exact .becomes _ _
    next e => rw [hit.2.2 i j e]; exact .stays _
  let rest : Pred C := at_view ((someA fun V : View =>
    over C .accesses ⟨b,range p.address 1⟩ (fun _ k => if V k then none else some (.whole,false))
      ∗ seen V) ∗ var C .addresses p.address .whole ()) v
  have eq (z : Byte) : at_view (byte_at C .whole p z) v = value z ∗ rest := by
    apply assertion_eq
    · rintro u r ⟨other,e,owned⟩
      cases Option.some.inj (id.symm.trans e)
      exact entails_of_eq (sep_assoc _ _ _) v r owned
    · intro u r owned
      exact ⟨b,id,entails_of_eq (sep_assoc _ _ _).symm v r owned⟩
  rw [eq,eq]
  apply Entails.then'
    (entails_of_eq (show _ = (value x ∗ values_state C c) ∗ rest from by ac_rfl))
  apply upd_then (upd_frame (one.then' change))
  exact preserve ((frame two (entails_refl _)).then' (entails_of_eq (by ac_rfl)))

private def patch (c : Contents) (b a n : Nat) (ys : Bytes) : Contents :=
  fun i j => if i = b ∧ in_range (range a n) j then .stored (ys (j - a)) true else c i j

private theorem modify_values (id : block_id p = some b)
    (valid : ∀ i, i < size → c b (p.address + i) = .stored (xs i) true)
    : Entails (at_view (bytes_at C .whole p size xs) v ∗ values_state C c)
        (upd
          (at_view (bytes_at C .whole p size ys) v
            ∗ values_state C (patch c b p.address size ys))) := by
  induction size with
  | zero =>
      have eq : patch c b p.address 0 ys = c := by
        funext i j
        simp [patch,member]
        omega
      rw [eq]
      exact preserve (entails_refl _)
  | succ n ih =>
      let addr := {p with address := p.address + n}
      let before := patch c b p.address n ys
      let after := patch c b p.address (n+1) ys
      have last : Agreement before after b addr.address (xs n) (ys n) := by
        refine ⟨?_,?_,?_⟩
        · simp [before,addr,patch,member,valid n (by omega)]
        · simp [after,addr,patch,member]
        · intro i j ne
          simp only [addr] at ne
          have eq : (i = b ∧ (p.address ≤ j ∧ j < p.address + (n+1))) ↔
              (i = b ∧ (p.address ≤ j ∧ j < p.address + n)) := by omega
          simp only [before,after,patch,member,eq]
      have first := ih (fun i lt => valid i (by omega))
      have next := modify_one (C := C) (p := addr) (v := v) last id
      let A := fun z => at_view (byte_at C .whole addr z) v
      let B := fun bs => at_view (bytes_at C .whole p n bs) v
      change Entails ((A (xs n) ∗ B xs) ∗ values_state C c)
        (upd ((A (ys n) ∗ B ys) ∗ values_state C after))
      apply Entails.then'
        (entails_of_eq (show _ = (B xs ∗ values_state C c) ∗ A (xs n) by ac_rfl))
      apply upd_then (upd_frame first)
      apply Entails.then'
        (entails_of_eq
          (show _ = (A (xs n) ∗ values_state C before) ∗ B ys by dsimp only [before,B]; ac_rfl))
      apply upd_then (upd_frame next)
      exact preserve (entails_of_eq (by dsimp only [A]; ac_rfl))

def writing (b a n : Nat) : Machine.Access := ⟨⟨b,range a n⟩,true,false⟩

-- The new write invalidates all atomic messages touching this range.
-- Bytes of locations with surviving messages have not changed.
private theorem stable (l : Location)
    (miss : (true && collide l ⟨b,range a size⟩) = false)
    (i : Nat) (hi : in_range l.addresses i = true)
    : patch c b a size ys l.block i = c l.block i := by
  unfold patch
  split
  next hit =>
    have clash : collide l ⟨b,range a size⟩ = true := by
      simp [collide,hit.1,eqb,overlap,ltb,end_of,range]
      have inside := member.mp hit.2
      simp [in_range,ltb,leb,end_of] at hi
      omega
    rw [clash] at miss
    contradiction
  rfl

def records (C : Type) (h : History) :=
  Ghost.each_below h.accesses.length fun k => recorded C k h.accesses[k]?

theorem record_write
    : Entails (Read.mark C b a size h.accesses.length .whole ∗ records C h)
        (upd (records C (Read.afterAccess h me (writing b a size)))) := by
  let A := writing b a size
  let next := Read.afterAccess h me A
  let part := over C .accesses A.location
    (fun _ k => if h.accesses.length = k then some (.whole,true) else none)
  have change : Entails (Read.mark C b a size h.accesses.length .whole) (upd part) := by
    apply Ghost.change
    intro i j k
    dsimp only [A,writing]
    by_cases e : i = b ∧ in_range (range a size) j = true <;> simp only [e,and_self,↓reduceIte]
    · split
      · exact .becomes _ _
      exact .stays _
    exact .stays _
  apply upd_then (upd_frame change)
  apply preserve
  change Entails (part ∗ records C h) (records C next)
  have len : next.accesses.length = h.accesses.length + 1 := by simp [next,Read.afterAccess,learn]
  unfold records
  rw [len,Ghost.each_below]
  apply frame
  · have last : next.accesses[h.accesses.length]? = some A := by simp [next,Read.afterAccess,learn]
    rw [last]
    exact fun _ _ held => ⟨.whole,held⟩
  · apply Read.each_map
    intro i lt
    have eq : next.accesses[i]? = h.accesses[i]? := Read.earlier lt A
    rw [eq]
    exact entails_refl _

private theorem bytes_update (id : block_id p = some b)
    (valid : ∀ i, i < size → c b (p.address + i) = .stored (xs i) true)
    : let next := Read.afterAccess h me (writing b p.address size)
      Entails (at_view (bytes_at C .whole p size xs) (h.views me) ∗ bytes_state C c h)
        (upd
          (at_view (bytes_at C .whole p size ys) (next.views me)
            ∗ bytes_state C (patch c b p.address size ys) next)) := by
  intro next
  rintro u r ⟨x,y,j,owned,consistent,rest⟩
  let marker := Read.mark C b p.address size h.accesses.length .whole
  let new := patch c b p.address size ys
  let grant := fun bs => at_view (bytes_at C .whole p size bs) (next.views me)
  have split
      : Entails (at_view (bytes_at C .whole p size xs) (h.views me))
          (marker ∗ grant xs) := by
    have view : next.views me = Machine.join (eqb h.accesses.length) (h.views me) := by
      simp [next, Read.afterAccess, learn, eqb]
    unfold grant
    rw [view]
    exact Read.record_span id (consistent.views me)
  have source := frame split
    (entails_refl (values_state C c ∗ records C h ∗ snapshots_state C h))
    u r ⟨x,y,j,owned,rest⟩
  have values : Entails (grant xs ∗ values_state C c) (upd (grant ys ∗ values_state C new)) :=
    modify_values id valid
  have log : Entails (marker ∗ records C h) (upd (records C next)) := record_write
  have history : Entails (snapshots_state C h) (snapshots_state C next) := Read.snapshots
  have ok : Coherent new next := Read.coherent consistent stable
  refine Entails.then' (entails_of_eq ?_)
    (upd_then (upd_frame (F := (marker ∗ records C h) ∗ snapshots_state C h) values) ?_) u
    r source
  · ac_rfl
  apply Entails.then'
    (entails_of_eq
      (show _ = (marker ∗ records C h) ∗
        (grant ys ∗ values_state C new) ∗ snapshots_state C h by ac_rfl))
  apply upd_then (upd_frame log)
  apply preserve
  apply Entails.then'
    (entails_of_eq
      (show _ = grant ys ∗ values_state C new ∗
        records C next ∗ snapshots_state C h by ac_rfl))
  apply frame (entails_refl _)
  exact fun _ _ h => ⟨ok,frame (entails_refl _) (frame (entails_refl _) history) _ _ h⟩

private theorem checked_store (aligned : p.address % align = 0) (j : (space C).join r s t)
    (own : (bytes_at C .whole p size xs).holds (w.history.views me) r)
    (sys : (bytes_state C (contents_of w.memory) w.history).holds (w.history.views me) s)
    (ys : Bytes)
    : ∃ mem,
        store_bytes w.memory p size align ys = .done mem
        ∧ shapes mem = shapes w.memory
        ∧ (block_id p = none → mem = w.memory ∧ size = 0)
        ∧ ∀ b,
            block_id p = some b
            → contents_of mem = patch (contents_of w.memory) b p.address size ys
              ∧ (∀ i,
                  i < size → contents_of w.memory b (p.address + i) = .stored (xs i) true)
              ∧ sees_conflicts (w.history.views me) (writing b p.address size) 0
                  w.history.accesses
                = true := by
  by_cases zero : size = 0
  · subst size
    refine ⟨w.memory,?_,rfl,fun _ => ⟨rfl,rfl⟩,?_⟩
    · rw [store_bytes, aligned]
      rfl
    intro b _
    refine ⟨?_,fun i h => by omega,Read.seen_all ?_⟩
    · funext i j
      simp [patch,member]
      omega
    · intro k old _ conflictAt
      simp [conflict,collide,writing] at conflictAt
      obtain ⟨_,impossible,_⟩ := Read.common conflictAt.2
      omega
  have pos := Nat.pos_of_ne_zero zero
  obtain ⟨b,block,id,get,atByte,write,visible⟩ :=
    Read.accessible true (fun _ => rfl) j own sys pos
  have ok := Read.access_ok pos id get (fun i hi => (atByte i hi).1)
  have writable := write rfl
  let changed := {block with contents := overwrite (range p.address size) ys block.contents}
  let mem := w.memory.set b changed
  have here : mem[b]? = some changed := by
    have bound := (List.getElem?_eq_some_iff.mp get).choose
    simp [mem,bound]
  have other (i : Nat) (ne : i ≠ b) : mem[i]? = w.memory[i]? := by
    simp [mem,Ne.symm ne]
  refine ⟨mem,?_,?_,fun bad => by rw [id] at bad; contradiction,?_⟩
  · have nz : eqb size 0 = false := by simp [eqb,Bool.eq_false_iff,Nat.beq_eq,zero]
    simp only [store_bytes,aligned,nz,Bool.cond_false,ok]
    change write_block w.memory p size ys (b,block) = _
    unfold mem changed
    rw [write_block,writable]
    rfl
  · funext i
    unfold shapes
    by_cases e : i = b
    · subst i; rw [here,get]; rfl
    rw [other i e]
  intro d eq
  cases Option.some.inj (id.symm.trans eq)
  refine ⟨?_,?_,visible⟩
  · funext i a
    by_cases e : i = b
    · subst i
      have same : has_address changed a = has_address block a := rfl
      cases hit : in_range (range p.address size) a with
      | false =>
          simp only [contents_of,here,patch,hit,Bool.false_eq_true,and_false,↓reduceIte,
            get, stored_in,same]
          simp [changed,overwrite,hit]
      | true =>
          have inside := member.mp hit
          have live := (atByte (a-p.address) (by omega)).1
          rw [show p.address + (a-p.address) = a by omega] at live
          simp only [contents_of,here,patch,hit,and_self,↓reduceIte,stored_in,same,live]
          simp [changed,overwrite,hit,writable]
          rfl
    simp [contents_of,patch,e,other i e]
  · intro i hi
    obtain ⟨live,value⟩ := atByte i hi
    simp [contents_of,get,stored_in,live,value,writable]

private theorem advance {L : Logic (space C)} {m : RunClaims} {n : Nat}
    {F : Pred C} {mem : Memory} (machine : L.machine_state = machine_state C m)
    (id : block_id p = some b) (same : shapes mem = shapes w.memory)
    (changed : contents_of mem = patch (contents_of w.memory) b p.address size ys)
    (valid : ∀ i, i < size → contents_of w.memory b (p.address + i) = .stored (xs i) true)
    : let h := Read.afterAccess w.history me (writing b p.address size)
      let next := {w with memory := mem, history := h}
      Entails
        (at_view (bytes_at C .whole p size xs ∗ F) (w.history.views me)
          ∗ everything L w n)
        (upd
          (everything L next n
            ∗ at_view (bytes_at C .whole p size ys ∗ F) (h.views me))) := by
  intro h next
  have update : Entails
      (at_view (bytes_at C .whole p size xs) (w.history.views me) ∗ machine_state C m w n)
      (upd (at_view (bytes_at C .whole p size ys) (h.views me) ∗ machine_state C m next n)) := by
    unfold machine_state heap_state
    dsimp only [next]
    rw [same,changed]
    simp only [← sep_assoc]
    repeat' apply upd_frame
    exact bytes_update id valid
  have growth : Grows (w.history.views me) (h.views me) := by
    intro i hi
    simp [h,Read.afterAccess,learn,Machine.join,eqb,hi]
  have keep : Entails (at_view F (w.history.views me)) (at_view F (h.views me)) :=
    fun _ _ => F.mono growth ((space C).right_unit _)
  rw [at_sep,at_sep,everything,everything,machine]
  apply Entails.then'
    (entails_of_eq
      (show _ = (at_view (bytes_at C .whole p size xs)
        (w.history.views me) ∗ machine_state C m w n) ∗
          at_view F (w.history.views me) ∗ L.world ∗ L.outer by ac_rfl))
  apply upd_then (upd_frame update)
  apply preserve
  apply Entails.then' (frame (entails_refl _) (frame keep (entails_refl _)))
  exact entails_of_eq (by ac_rfl)

/-- Plain stores require the full share. On success the same ownership
    describes the new bytes and the writing thread has seen the store. -/
theorem store {L : Logic (space C)} {m : RunClaims} {F : Pred C}
    {claim : Claim} {K : Unit → Pred C}
    (machine : L.machine_state = machine_state C m)
    (aligned : p.address % align = 0)
    (post : Entails (bytes_at C .whole p size ys ∗ F) (K ()))
    : Entails (bytes_at C .whole p size xs ∗ F)
        (performs L claim (.plain (.store p size align ys)) K) := by
  intro v r held
  let R := space C
  refine ⟨
    0,
    R.unit,
    r,
    R.comm (R.right_unit _),
    trivial,
    v,
    r,
    R.unit,
    R.right_unit _,?_,
    fun _ => id
  ⟩
  intro w n larger u _ s t j sys f compatible
  have atView := (bytes_at C .whole p size xs ∗ F).mono larger (R.right_unit _) held
  have world : (machine_state C m w n).holds u s := by
    rw [← machine]
    exact Read.right _ _ sys
  have heap := discard _ _ (discard _ _ (Sep.Adequate.machine_objective
    (m := m) (w := w) (n := n) (C := C) u (w.history.views claim.thread) s world))
  obtain ⟨mem,wrote,same,empty,hit⟩ := checked_store (xs := xs) (w := w)
    (me := claim.thread) aligned j (discard _ _ atView) heap ys
  let next := match block_id p with
    | none => w.history
    | some b => Read.afterAccess w.history claim.thread (writing b p.address size)
  let after := {w with memory := mem,history := next}
  have step (choice)
      : perform L.target claim.thread (.plain (.store p size align ys)) choice w
        = .done ((),after) := by
    simp only [perform,perform_plain,perform_memory,wrote]
    change (do
      let h ← (match plain_access (.store p size align ys) () with
        | some a => record_access claim.thread a w.history
        | none => Result.done w.history)
      Result.done ((), {w with memory := mem, history := h})) = _
    simp only [plain_access, access_at,after,next]
    cases id : block_id p with
    | none => rfl
    | some b =>
        have done : record_access claim.thread (writing b p.address size) w.history =
            .done (Read.afterAccess w.history claim.thread (writing b p.address size)) := by
          rw [record_access,(hit b id).2.2]
          rfl
        change (do
          let h ← record_access claim.thread (writing b p.address size) w.history
          Result.done ((),{w with memory := mem, history := h})) = _
        rw [done]
        rfl
  have change
      : Entails
          (at_view (bytes_at C .whole p size xs ∗ F) (w.history.views claim.thread)
            ∗ everything L w n)
          (upd
            (everything L after n
              ∗ at_view (bytes_at C .whole p size ys ∗ F)
                  (after.history.views claim.thread))) := by
    unfold after next
    cases id : block_id p with
    | none =>
        obtain ⟨rfl,rfl⟩ := empty id
        exact preserve (entails_of_eq (sep_comm _ _))
    | some b => exact advance machine id same (hit b id).1 (hit b id).2.1
  refine ⟨t,⟨fun choice => ?_, ?_⟩,compatible⟩
  · rw [step]; intro bad; cases bad
  intro reply _ _ g consistent
  obtain ⟨choice,answer,after',done,_⟩ := reply
  rw [step] at done
  cases done
  obtain ⟨t',⟨x,y,both,state,rest⟩,compatible'⟩ :=
    change u t ⟨r,s,j,atView,sys⟩ g consistent
  exact ⟨t',⟨x,y,both,state,post _ _ rest⟩,compatible'⟩

end Rust.References.Write
