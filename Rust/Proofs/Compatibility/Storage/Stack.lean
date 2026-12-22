-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rust.Proofs.Compatibility.References.Write
public import Rust.Proofs.Compatibility.Storage.History

import Rattle.Logic.Sep.Adequate.State

@[expose] public section
namespace Rust.Storage
open Rust.References
open Rattle Rattle.Language Rattle.Memory Rattle.Machine Rattle.Triples
open Rattle.Triples.State Rattle.Assertions Rattle.Ownership
open Rust.References.Read (entails_of_eq member right)

variable {C : Type} {p : Pointer} {b a n : Nat} {xs : Bytes} {v : View}

private theorem parallel {P Q F G : Pred C} (left : Entails P (upd Q))
    (right : Entails F (upd G))
    : Entails (P ∗ F) (upd (Q ∗ G)) := by
  apply upd_then (upd_frame left)
  rw [sep_comm,sep_comm Q]
  exact upd_frame right

-- Collect the three kinds of ownership in bytes_at by table. A fresh
-- block has no old accesses, so it can supply every exclusion marker.
private def values (C : Type) (b a n : Nat) (xs : Bytes) :=
  over C .bytes ⟨b,range a n⟩ (fun j => value_piece .whole (xs (j - a)))

private def markers (C : Type) (b a n : Nat) :=
  over C .accesses ⟨b,range a n⟩ (fun _ _ => some (.whole,false))

private def addresses (C : Type) (a n : Nat) :=
  owns C .addresses fun j _ _ => if in_range (range a n) j then some (.whole,()) else none

private theorem interval {i : Table} {t x y : Ghost.Pieces (payload C i)}
    (split : ∀ j k l, Ghost.Splits (t j k l) (x j k l) (y j k l))
    : owns C i t = owns C i x ∗ owns C i y :=
  assertion_eq (Ghost.split split) (Ghost.combine split)

private theorem over_next {i : Table} (part : Nat → Nat → Ghost.Piece (payload C i))
    : over C i ⟨b,range a (n + 1)⟩ part
      = over C i ⟨b,range (a + n) 1⟩ (fun _ => part (a + n))
        ∗ over C i ⟨b,range a n⟩ part := by
  apply interval
  intro j k l
  simp only [member]
  by_cases last : k = a+n
  · subst k
    simp [Nat.add_assoc]
    exact .to_first _
  have e : (a ≤ k ∧ k < a + (n+1)) ↔ (a ≤ k ∧ k < a + n) := by omega
  simp only [e,show ¬(a+n ≤ k ∧ k < a+n+1) by omega,and_false,↓reduceIte]
  exact .to_second _

private theorem addresses_next
    : addresses C a (n + 1) = var C .addresses (a + n) .whole () ∗ addresses C a n := by
  apply interval
  intro j k l
  simp only [member]
  by_cases last : j = a+n
  · subst j
    simp
    exact .to_first _
  have e : (a ≤ j ∧ j < a + (n+1)) ↔ (a ≤ j ∧ j < a + n) := by omega
  simp only [e,last,↓reduceIte]
  exact .to_second _

private theorem grant (id : block_id p = some b)
    : Entails
        (values C b p.address n xs ∗ markers C b p.address n ∗ addresses C p.address n)
        (at_view (bytes_at C .whole p n xs) v) := by
  induction n with
  | zero => exact fun _ _ _ => trivial
  | succ n ih =>
      let l : Location := ⟨b,range (p.address+n) 1⟩
      let x := over C .bytes l (fun _ => value_piece .whole (xs n))
      let y := over C .accesses l (fun _ _ => some (.whole,false))
      let z := var C .addresses (p.address+n) .whole ()
      have last : Entails (x ∗ y ∗ z)
          (at_view (byte_at C .whole {p with address := p.address+n} (xs n)) v) := by
        rw [← sep_assoc]
        rintro _ _ ⟨r,s,j,⟨u,w,t,bytes,access⟩,addr⟩
        exact ⟨b,id,r,s,j,⟨u,w,t,bytes,Fresh.view,w,(space C).unit,
          (space C).right_unit _,access,fun _ e => nomatch e⟩,addr⟩
      unfold values markers at *
      rw [
        over_next (C := C) (i := .bytes)
          (fun j => value_piece .whole (xs (j - p.address))),over_next (i := .accesses),
        addresses_next,Nat.add_sub_cancel_left]
      apply Entails.then' _ (frame last ih)
      exact entails_of_eq (by dsimp only [x,y,z,l]; ac_rfl)

private theorem collect (id : block_id p = some b)
    : Entails (at_view (bytes_at C .whole p n xs) v)
        (values C b p.address n xs ∗ addresses C p.address n) := by
  induction n with
  | zero =>
      have empty : ∀ j, in_range (range p.address 0) j = false := by
        intro j; simp [Bool.eq_false_iff,member]
      unfold values addresses over
      simp only [empty,Bool.false_eq_true,and_false,↓reduceIte]
      have none (i : Table) : Entails (emp (R := space C)) (owns C i fun _ _ _ => none) :=
        Ghost.nothing _
      exact (entails_of_eq (emp_sep _).symm).then' (frame (none _) (none _))
  | succ n ih =>
      let x := over C .bytes ⟨b,range (p.address+n) 1⟩ (fun _ => value_piece .whole (xs n))
      let z := var C .addresses (p.address+n) .whole ()
      have last : Entails (at_view (byte_at C .whole {p with address := p.address+n} (xs n)) v)
          (x ∗ z) := by
        rintro _ r ⟨other,e,h⟩
        cases Option.some.inj (id.symm.trans e)
        exact frame discard (entails_refl _) v r h
      unfold values at *
      rw [
        over_next (C := C) (i := .bytes)
          (fun j => value_piece .whole (xs (j - p.address))),addresses_next,
        Nat.add_sub_cancel_left]
      apply (frame last ih).then'
      exact entails_of_eq (by dsimp only [x,z]; ac_rfl)

-- The same change of the bytes table works in both directions. The
-- "absent" side holds the entire share at every unused coordinate.
private structure Region (empty full : Contents) (b a n : Nat) (xs : Bytes) : Prop where
  absent : ∀ j, in_range (range a n) j = true → empty b j = .absent
  present : ∀ j, in_range (range a n) j = true → full b j = .stored (xs (j - a)) true
  outside : ∀ i j, ¬(i = b ∧ in_range (range a n) j) → full i j = empty i j

private theorem Region.transfer {empty full : Contents} (h : Region empty full b a n xs)
    : Entails (values_state C empty) (upd (values C b a n xs ∗ values_state C full))
      ∧ Entails (values C b a n xs ∗ values_state C full)
          (upd (values_state C empty)) := by
  let joined : Ghost.Pieces (Option Byte) := fun i j k =>
    if i = b ∧ in_range (range a n) j then
      some (.whole,if k = 0 then some (xs (j-a)) else none)
    else kept_piece (empty i j) k
  have split : owns C .bytes joined = values C b a n xs ∗ values_state C full := by
    apply interval
    intro i j k
    unfold joined
    by_cases e : i = b ∧ in_range (range a n) j = true
    · obtain ⟨rfl,hit⟩ := e
      simp only [hit,and_self,↓reduceIte,h.present _ hit]
      cases k
      · exact .in_halves .whole _
      · exact .to_first _
    simp only [e,↓reduceIte,h.outside _ _ e]
    exact .to_second _
  rw [← split]
  constructor <;> apply Ghost.change <;> intro i j k <;> unfold joined <;> split
  all_goals first | exact .stays _ | (rename_i hit; rw [hit.1,h.absent _ hit.2]; exact .becomes _ _)

private theorem Region.stable {empty full : Contents} (h : Region empty full b a n xs)
    (l : Location) (miss : (true && collide l ⟨b,range a n⟩) = false)
    (i : Nat) (hi : in_range l.addresses i = true)
    : full l.block i = empty l.block i := by
  apply h.outside
  intro hit
  have clash : collide l ⟨b,range a n⟩ = true := by
    simp [collide,hit.1,eqb,overlap,ltb,end_of,range]
    have inside := member.mp hit.2
    simp [in_range,ltb,leb,end_of] at hi
    omega
  rw [clash] at miss
  contradiction

private def reserve (C : Type) (s : Shapes) :=
  owns C .accesses fun b _ _ => if (s b).isNone then some (.whole,false) else none

private def blocks (C : Type) (s : Shapes) :=
  owns C .blocks fun b _ _ => block_piece (s b)

private def token (C : Type) (b a n : Nat) :=
  var C .blocks b (.half .whole) (.in_use .stack (range a n))

-- An absent or freed block and a live stack block have identical
-- labels and exposure flags. Only the allocation state changes.
private structure Slot (old live : Shapes) (b a n : Nat) : Prop where
  unused : ∀ j, occupies old b j = false
  used : ∀ j, occupies live b j = in_range (range a n) j
  active : block_piece (live b) = some (.half .whole,.in_use .stack (range a n))
  other : ∀ i, i ≠ b → live i = old i
  labels : label_of (live b) = label_of (old b)
  exposed : (live b).any (·.exposed) = (old b).any (·.exposed)

variable {old live : Shapes}

private theorem Slot.block_split (h : Slot old live b a n)
    : owns C .blocks
        (fun i _ _ =>
          if i = b then
            some (.whole,.in_use .stack (range a n))
          else
            block_piece (old i))
      = token C b a n ∗ blocks C live := by
  apply interval
  intro i j k
  by_cases e : i = b
  · subst i
    simp only [↓reduceIte,h.active]
    exact .in_halves _ _
  simp only [e,↓reduceIte,h.other _ e]
  exact .to_second _

private theorem Slot.activate (h : Slot old live b a n) (fresh : old b = none)
    : Entails (blocks C old) (upd (token C b a n ∗ blocks C live)) := by
  rw [← h.block_split]
  apply Ghost.change
  intro i j k
  by_cases e : i = b <;> simp only [e,↓reduceIte]
  · rw [fresh]; exact .becomes _ _
  exact .stays _

private theorem Slot.retire (h : Slot old live b a n)
    (dead : block_piece (old b) = some (.half .whole,.freed .stack (range a n)))
    : Entails (token C b a n ∗ blocks C live) (upd (blocks C old)) := by
  rw [← h.block_split]
  let both := fun i (_ _ : Nat) => if i = b then
    some (Share.whole,BlockState.freed .stack (range a n)) else block_piece (old i)
  have split : owns C .blocks both =
      var C .blocks b (.half .whole) (.freed .stack (range a n)) ∗ blocks C old := by
    apply interval
    intro i j k
    unfold both
    by_cases e : i = b
    · subst i
      simp only [↓reduceIte,dead]
      exact .in_halves _ _
    simp only [e,↓reduceIte]
    exact .to_second _
  apply upd_then _ (preserve ((entails_of_eq split).then' right))
  apply Ghost.change
  intro i j k
  unfold both
  by_cases e : i = b <;> simp only [e,↓reduceIte]
  · exact .becomes _ _
  exact .stays _

private theorem Slot.same (h : Slot old live b a n)
    : (fun i => label_of (live i)) = (fun i => label_of (old i))
      ∧ exposures_state C live = exposures_state C old := by
  have same : (fun i => (live i).any (·.exposed)) = (fun i => (old i).any (·.exposed)) := by
    funext i
    by_cases e : i = b
    · exact e.symm ▸ h.exposed
    rw [h.other _ e]
  constructor
  · funext i
    by_cases e : i = b
    · exact e.symm ▸ h.labels
    rw [h.other _ e]
  · have eq (i) := congrFun same i
    unfold exposures_state
    simp only [eq]

private def pool (C : Type) (spare : Nat → Option Unit) :=
  owns C .addresses fun a _ _ => (spare a).map fun x => (.whole,x)

private theorem Slot.take (h : Slot old live b a n)
    (clear : ∀ i j, in_range (range a n) j = true → occupies old i j = false)
    : Entails (spare_addresses C old) (addresses C a n ∗ spare_addresses C live) := by
  rintro v r ⟨spare,ok,owned⟩
  let rest := fun j => if in_range (range a n) j then none else spare j
  have split : Entails (pool C spare) (addresses C a n ∗ pool C rest) := by
    apply Ghost.split
    intro j _ _
    unfold rest
    cases hit : in_range (range a n) j with
    | false => exact .to_second _
    | true =>
        cases eq : spare j with
        | none =>
            obtain ⟨i,busy⟩ := ok j eq
            rw [clear _ _ hit] at busy
            contradiction
        | some => exact .to_first _
  obtain ⟨x,y,j,own,others⟩ := split v r owned
  refine ⟨x,y,j,own,rest,?_,others⟩
  intro k e
  unfold rest at e
  split at e
  next hit => exact ⟨b,(h.used k).trans hit⟩
  obtain ⟨i,busy⟩ := ok k e
  have ne : i ≠ b := by rintro rfl; rw [h.unused] at busy; contradiction
  exact ⟨i,by unfold occupies; rw [h.other _ ne]; exact busy⟩

private theorem Slot.give (h : Slot old live b a n)
    : Entails (addresses C a n ∗ spare_addresses C live) (spare_addresses C old) := by
  rintro v r ⟨x,y,j,own,spare,ok,others⟩
  let rest := fun k => if in_range (range a n) k then some () else spare k
  refine ⟨rest,?_,?_⟩
  · intro k e
    unfold rest at e
    split at e
    · contradiction
    next miss =>
      obtain ⟨i,busy⟩ := ok k e
      have ne : i ≠ b := by rintro rfl; exact miss ((h.used k).symm.trans busy)
      exact ⟨i,by unfold occupies at *; rw [h.other _ ne] at busy; exact busy⟩
  intro k u w
  simp only [rest]
  cases hit : in_range (range a n) k
  · exact (Ghost.contains.extend (others k u w) (j .addresses k u w).comm)
  · have addr := own k u w
    simp only [hit,↓reduceIte] at addr
    exact Ghost.contains.extend addr (j .addresses k u w)

private theorem Slot.begin_layout (h : Slot old live b a n)
    (fresh : old b = none) (made : (live b).isNone = false)
    (clear : ∀ i j, in_range (range a n) j = true → occupies old i j = false)
    : Entails (layout_state C old)
        (upd
          (markers C b a n ∗ token C b a n ∗ addresses C a n ∗ layout_state C live)) := by
  have record : Entails (reserve C old) (markers C b a n ∗ reserve C live) := by
    let extra := owns C .accesses fun i j _ =>
      if i = b ∧ ¬ in_range (range a n) j then some (.whole,false) else none
    apply Entails.then' _ (discard (Q := extra))
    rw [sep_comm]
    have first : Entails (reserve C old)
        (var C .accesses b .whole false ∗ reserve C live) := by
      apply Ghost.split
      intro i _ _
      by_cases e : i = b
      · subst i
        simp only [fresh,made,↓reduceIte,Bool.false_eq_true]
        exact .to_first _
      simp only [e,↓reduceIte,h.other _ e]
      exact .to_second _
    have part : Entails (var C .accesses b .whole false) (extra ∗ markers C b a n) := by
      apply Ghost.split
      intro i j _
      by_cases e : i = b <;> cases hit : in_range (range a n) j <;>
        simp only [e,↓reduceIte,not_true_eq_false,not_false_eq_true,Bool.false_eq_true,
          and_self,and_false,false_and] <;> first | exact .to_first _ | exact .to_second _
    rw [← sep_assoc]
    exact first.then' (frame part (entails_refl _))
  rintro v r ⟨apart,held⟩
  have after : AreApart live := by
    intro i k j hi hk
    have same (u) (ne : u ≠ b) : occupies live u j = occupies old u j := by
      unfold occupies; rw [h.other _ ne]
    by_cases e : i = b
    · subst i
      by_cases f : k = b
      · exact f.symm
      rw [same _ f,clear _ _ ((h.used j).symm.trans hi)] at hk
      contradiction
    by_cases f : k = b
    · subst k
      rw [same _ e,clear _ _ ((h.used j).symm.trans hk)] at hi
      contradiction
    exact apart _ _ j ((same _ e).symm.trans hi) ((same _ f).symm.trans hk)
  have start := frame record (frame (entails_refl (blocks C old))
    (frame (entails_of_eq (h.same (C := C)).2.symm) (h.take clear))) v r held
  refine upd_then (parallel (preserve (entails_refl _))
    (upd_frame (h.activate (C := C) fresh))) ?_ v r start
  apply preserve
  apply Entails.then' _ (frame (entails_refl _) (frame (entails_refl _)
    (frame (entails_refl _) (show Entails (reserve C live ∗ blocks C live ∗
      exposures_state C live ∗ spare_addresses C live) (layout_state C live)
      from fun _ _ h => ⟨after,h⟩))))
  exact entails_of_eq (by ac_rfl)

private theorem Slot.end_layout (h : Slot old live b a n)
    (dead : block_piece (old b) = some (.half .whole,.freed .stack (range a n)))
    (made : (live b).isNone = (old b).isNone)
    : Entails (token C b a n ∗ addresses C a n ∗ layout_state C live)
        (upd (layout_state C old)) := by
  have same (u) (ne : u ≠ b) (j) : occupies live u j = occupies old u j := by
    unfold occupies; rw [h.other _ ne]
  have eq : reserve C live = reserve C old := by
    have aux (i) : (live i).isNone = (old i).isNone := by
      by_cases e : i = b
      · subst i; exact made
      rw [h.other _ e]
    simp only [reserve,aux]
  rintro v r ⟨x,y,j,t,u,w,k,addr,apart,held⟩
  have after : AreApart old := by
    intro i l a hi hl
    have f : i ≠ b := by rintro rfl; rw [h.unused] at hi; contradiction
    have g : l ≠ b := by rintro rfl; rw [h.unused] at hl; contradiction
    exact apart _ _ a ((same _ f a).trans hi) ((same _ g a).trans hl)
  have step := parallel (h.retire (C := C) dead)
    (preserve (frame (entails_of_eq eq)
      (frame (entails_of_eq (h.same (C := C)).2) h.give)))
  have before : (token C b a n ∗ addresses C a n ∗ reserve C live ∗ blocks C live ∗
      exposures_state C live ∗ spare_addresses C live).holds v r :=
    ⟨x,y,j,t,u,w,k,addr,held⟩
  refine (entails_of_eq ?_).then' (upd_then step ?_) v r before
  · ac_rfl
  apply preserve
  rw [← sep_assoc,sep_comm (blocks C old),sep_assoc]
  exact fun _ _ own => ⟨after,own⟩

variable {m : RunClaims} {h : History} {me : ThreadId} {mem mem' : Memory}
  {P Q : Pred C}

private theorem heap_change
    (stable
      : ∀ l : Location,
          (true && collide l ⟨b,range a n⟩) = false
          → ∀ i,
              in_range l.addresses i = true
              → contents_of mem' l.block i = contents_of mem l.block i)
    (tables
      : Bounded (h.views me) h.accesses.length
        → Entails (P ∗ values_state C (contents_of mem) ∗ blocks_state C m (shapes mem))
            (upd
              (Q
                ∗ Read.mark C b a n h.accesses.length .whole
                ∗ values_state C (contents_of mem')
                ∗ blocks_state C m (shapes mem'))))
    : Entails (P ∗ heap_state C m mem h)
        (upd
          (Q ∗ heap_state C m mem' (Read.afterAccess h me (Write.writing b a n)))) := by
  let next := Read.afterAccess h me (Write.writing b a n)
  rintro v r ⟨u,w,j,owned,x,y,k,⟨ok,bytes⟩,layout⟩
  have input : (P ∗ (values_state C (contents_of mem) ∗ Write.records C h ∗
      snapshots_state C h) ∗ blocks_state C m (shapes mem)).holds v r :=
    ⟨u,w,j,owned,x,y,k,bytes,layout⟩
  have step := upd_frame (F := Write.records C h ∗ snapshots_state C h)
      (tables (ok.views me))
  refine (entails_of_eq ?_).then' (upd_then step ?_) v r input
  · ac_rfl
  have log := parallel (Write.record_write (C := C) (b := b) (a := a) (size := n)
      (h := h) (me := me))
    (preserve (Read.snapshots (h := h) (me := me) (a := Write.writing b a n)))
  apply Entails.then'
    (entails_of_eq
      (show _ =
        (Read.mark C b a n h.accesses.length .whole ∗ Write.records C h) ∗ snapshots_state C h ∗
          Q ∗ values_state C (contents_of mem') ∗ blocks_state C m (shapes mem') by ac_rfl
      ))
  rw [← sep_assoc]
  apply upd_then (upd_frame log)
  apply preserve
  apply Entails.then'
    (entails_of_eq
      (show _ = Q ∗
        (values_state C (contents_of mem') ∗ Write.records C next ∗ snapshots_state C next) ∗
          blocks_state C m (shapes mem') by dsimp only [next]; ac_rfl))
  exact frame (entails_refl _)
    (frame (fun _ _ h => ⟨Read.coherent ok stable,h⟩) (entails_refl _))

private theorem record (id : block_id p = some b)
    (bound : Bounded (h.views me) h.accesses.length)
    : Entails (at_view (bytes_at C .whole p n xs) (h.views me))
        (Read.mark C b p.address n h.accesses.length .whole
          ∗ at_view (bytes_at C .whole p n xs)
              ((Read.afterAccess h me (Write.writing b p.address n)).views me)) := by
  have eq : (Read.afterAccess h me (Write.writing b p.address n)).views me =
      Machine.join (eqb h.accesses.length) (h.views me) := by
    simp [Read.afterAccess,learn,eqb]
  rw [eq]
  exact Read.record_span id bound

private theorem create (id : block_id p = some b)
    (slot : Slot (shapes mem) (shapes mem') b p.address n)
    (region : Region (contents_of mem) (contents_of mem') b p.address n xs)
    (fresh : shapes mem b = none) (made : (shapes mem' b).isNone = false)
    (clear
      : ∀ i j, in_range (range p.address n) j = true → occupies (shapes mem) i j = false)
    : let next := Read.afterAccess h me (Write.writing b p.address n)
      Entails (heap_state C m mem h)
        (upd
          (at_view (bytes_at C .whole p n xs ∗ allocation C .stack p n) (next.views me)
            ∗ heap_state C m mem' next)) := by
  intro next
  rw [← emp_sep (heap_state C m mem h)]
  apply heap_change region.stable
  intro bound
  rw [emp_sep]
  unfold blocks_state
  rw [(slot.same (C := C)).1]
  apply upd_then (parallel (region.transfer (C := C)).1
    (upd_frame (slot.begin_layout fresh made clear)))
  apply preserve
  have issue := (grant (C := C) (n := n) (xs := xs) (v := h.views me) id).then'
    (record id bound)
  have tok : Entails (token C b p.address n)
      (at_view (allocation C .stack p n) (next.views me)) := fun _ _ owned => ⟨b,id,owned⟩
  apply Entails.then' (entails_of_eq (show _ =
      ((values C b p.address n xs ∗ markers C b p.address n ∗ addresses C p.address n) ∗
        token C b p.address n) ∗ values_state C (contents_of mem') ∗ layout_state C (shapes mem') ∗
        given (StaticsPlaced m (fun i => label_of (shapes mem i)))
          (locals_state C (fun i => label_of (shapes mem i))) from by ac_rfl))
  apply Entails.then' (frame (frame issue tok) (entails_refl _))
  rw [at_sep]
  exact entails_of_eq (by dsimp only [next]; ac_rfl)

private theorem destroy (id : block_id p = some b)
    (slot : Slot (shapes mem') (shapes mem) b p.address n)
    (region : Region (contents_of mem') (contents_of mem) b p.address n xs)
    (dead
      : block_piece (shapes mem' b)
        = some (.half .whole,.freed .stack (range p.address n)))
    (made : (shapes mem b).isNone = (shapes mem' b).isNone)
    : Entails
        (at_view (bytes_at C .whole p n xs ∗ allocation C .stack p n) (h.views me)
          ∗ heap_state C m mem h)
        (upd
          (heap_state C m mem'
            (Read.afterAccess h me (Write.writing b p.address n)))) := by
  rw [← emp_sep (heap_state C m mem' _)]
  apply heap_change (fun l e i hi => (region.stable l e i hi).symm)
  intro bound
  rw [emp_sep,at_sep]
  have take := (record (C := C) (xs := xs) (n := n) id bound).then'
    (frame (entails_refl _) (collect id))
  have tok : Entails (at_view (allocation C .stack p n) (h.views me)) (token C b p.address n) := by
    rintro _ _ ⟨d,e,t⟩
    cases Option.some.inj (id.symm.trans e)
    exact t
  apply (frame (frame take tok) (entails_refl _)).then'
  unfold blocks_state
  rw [(slot.same (C := C)).1]
  have delta := parallel (region.transfer (C := C)).2
    (upd_frame (F := given (StaticsPlaced m (fun i => label_of (shapes mem' i)))
      (locals_state C (fun i => label_of (shapes mem' i)))) (slot.end_layout dead made))
  apply Entails.then' _ (parallel (preserve (entails_refl _)) delta)
  exact entails_of_eq (by dsimp only; ac_rfl)

private theorem at_index {X : Type} {f : X → Bool} {l : List X} {x : X}
    (h : Language.all f l = true) (get : l[b]? = some x)
    : f x = true := by
  induction l generalizing b with
  | nil => simp at get
  | cons y ys ih =>
      obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp h
      cases b with
      | zero => cases Option.some.inj get; exact first
      | succ => exact ih rest get

private theorem below {f : Nat → Bool} (h : all_below n f = true) (lt : b < n)
    : f b = true := by
  induction n with
  | zero => omega
  | succ n ih =>
      obtain ⟨last,earlier⟩ := Bool.and_eq_true_iff.mp h
      by_cases e : b = n
      · exact e.symm ▸ last
      exact ih earlier (by omega)

private theorem separated (clear : Language.all (is_clear_of (range a n)) mem = true)
    (i j : Nat) (inside : in_range (range a n) j = true)
    : occupies (shapes mem) i j = false := by
  unfold occupies shapes
  cases get : mem[i]? with
  | none => rfl
  | some obj =>
      change has_address obj j = false
      apply Bool.eq_false_iff.mpr
      intro hit
      have ok := at_index clear get
      have bounds := member.mp inside
      have inObj := hit
      simp [has_address,in_range,leb,ltb,end_of] at inObj
      have meet : (obj.live && overlap obj.addresses (range a n)) = true := by
        simp [inObj.1.1,overlap,range,end_of,ltb]; omega
      rw [is_clear_of,meet] at ok
      have out : (!has_address obj (a + (j - a))) = true :=
        below (f := fun k => !has_address obj (a+k)) (n := n) ok (by omega)
      rw [show a + (j - a) = j by omega,hit] at out
      contradiction

private def appended (mem : Memory) (a n : Nat) := mem ++ [stack a n (fun _ => .uninit)]

private theorem issue (clear : Language.all (is_clear_of (range a n)) mem = true)
    : let p := pointer_into mem.length a
      let next := Read.afterAccess h me (Write.writing mem.length a n)
      Entails (heap_state C m mem h)
        (upd
          (at_view (bytes_at C .whole p n (fun _ => .uninit) ∗ allocation C .stack p n)
              (next.views me)
            ∗ heap_state C m (appended mem a n) next)) := by
  have here : (appended mem a n)[mem.length]? = some (stack a n (fun _ => .uninit)) := by
    simp [appended]
  have other (i) (ne : i ≠ mem.length) : (appended mem a n)[i]? = mem[i]? := by
    by_cases lt : i < mem.length
    · exact List.getElem?_append_left lt
    rw [List.getElem?_eq_none (by simp [appended]; omega),
      List.getElem?_eq_none (by omega)]
  intro p next
  apply create (b := mem.length) (p := p) rfl _ _ _ _ (separated clear)
  · constructor
    · intro j; simp [occupies,shapes]
    · intro j; unfold occupies shapes; rw [here]
      simp [p,pointer_into,stack,new_block,has_address,Language.any]
    · unfold shapes; rw [here]; rfl
    · intro i ne; unfold shapes; rw [other i ne]
    · unfold shapes; rw [here,List.getElem?_eq_none (Nat.le_refl _)]; rfl
    · unfold shapes; rw [here,List.getElem?_eq_none (Nat.le_refl _)]; rfl
  · constructor
    · intro j _; simp [contents_of,stored_in]
    · intro j hit; change in_range (range a n) j = true at hit; simp [contents_of,here,stored_in,stack,new_block,has_address,Language.any,hit]
    · intro i j miss
      by_cases eq : i = mem.length
      · subst i
        simp only [not_and,true_implies,p,pointer_into] at miss
        simp [contents_of,here,stored_in,stack,new_block,has_address,Language.any,miss]
      unfold contents_of; rw [other i eq]
  · simp [shapes]
  · unfold shapes; rw [here]; rfl

-- The reserve for an unused block excludes old records on that
-- provenance even if other threads used the same physical addresses.
private theorem no_conflicts {r : Fresh.Bank C} (sys : (heap_state C m mem h).holds v r)
    : sees_conflicts (h.views me) (Write.writing mem.length a n) 0 h.accesses = true := by
  obtain ⟨x,y,j,⟨_,rest⟩,layout⟩ := sys
  have records := discard _ _ (right _ _ rest)
  have reserved : (reserve C (shapes mem)).holds v y :=
    discard _ _ (discard _ _ layout).2
  apply Read.seen_all
  intro k old get clash
  simp [conflict,collide,Write.writing,eqb] at clash
  obtain ⟨same,overlap⟩ := clash
  obtain ⟨i,_,hit⟩ := Read.common overlap
  have recd := Read.each_at (C := C) (P := fun t => recorded C t h.accesses[t]?)
    (List.getElem?_eq_some_iff.mp get).choose v x records
  rw [get] at recd
  obtain ⟨q,mark⟩ := recd
  obtain ⟨_,agree,_⟩ := (j .accesses mem.length (a+i) k).comm.sub
    (reserved mem.length (a+i) k) (mark mem.length (a+i) k)
  simp [shapes,same,hit,Ghost.fragment] at agree
  have := agree.remaining
  contradiction

private structure Live (mem : Memory) (b : Nat) (obj : Block) (p : Pointer) (n : Nat)
    (xs : Bytes)
    : Prop where
  id : block_id p = some b
  get : mem[b]? = some obj
  kind : obj.kind = .stack
  alive : obj.live = true
  size : obj.addresses = range p.address n
  bytes
    : ∀ j,
        in_range (range p.address n) j = true
        → has_address obj j = true
          ∧ obj.contents j = xs (j - p.address)
          ∧ obj.writable = true

variable {obj : Block}

private theorem same_state {x y : BlockState} {c : Ghost.Cell BlockState}
    (j : Ghost.Join (.part (Ghost.half Ghost.full) x) (.part (Ghost.half Ghost.full) y) c)
    : x = y := by cases j; rfl

private theorem checked {r s t : Fresh.Bank C} (j : (space C).join r s t)
    (own : (bytes_at C .whole p n xs ∗ allocation C .stack p n).holds v r)
    (sys : (heap_state C m mem h).holds v s)
    : ∃ b obj,
        Live mem b obj p n xs
        ∧ sees_conflicts v (Write.writing b p.address n) 0 h.accesses = true := by
  obtain ⟨b,id,tok⟩ := right _ _ own
  have bank : (blocks C (shapes mem)).holds v s :=
    discard _ _ (right _ _ (discard _ _ (right _ _ sys)).2)
  obtain ⟨_,agree,_⟩ := (j .blocks b 0 0).sub (tok b 0 0) (bank b 0 0)
  simp only [↓reduceIte,shapes] at agree
  cases get : mem[b]? with
  | none => rw [get] at agree; cases agree
  | some blk =>
      have ok : blk.live = true ∧ blk.kind = .stack ∧ blk.addresses = range p.address n := by
        rw [get] at agree
        simp only [Option.map_some,block_piece] at agree
        split at agree
        next alive =>
          have e : BlockState.in_use .stack (range p.address n) =
              BlockState.in_use blk.kind blk.addresses := same_state agree
          exact ⟨alive,(BlockState.in_use.inj e).1.symm,(BlockState.in_use.inj e).2.symm⟩
        cases agree
      refine ⟨b,blk,?_⟩
      by_cases empty : n = 0
      · subst n
        refine ⟨⟨id,get,ok.2.1,ok.1,ok.2.2,?_⟩,Read.seen_all ?_⟩
        · intro i e; rw [member] at e; omega
        · intro k old _ clash
          simp [conflict,collide,Write.writing] at clash
          obtain ⟨_,lt,_⟩ := Read.common clash.2
          omega
      obtain ⟨i,other,ptr,found,hit,write,visible⟩ :=
        Read.accessible (xs := xs) (p := p) (q := .whole) true (fun _ => rfl) j
          (discard _ _ own) (discard _ _ sys) (Nat.pos_of_ne_zero empty)
      cases Option.some.inj (id.symm.trans ptr)
      cases Option.some.inj (get.symm.trans found)
      refine ⟨⟨id,get,ok.2.1,ok.1,ok.2.2,?_⟩,visible⟩
      intro k inside
      rw [member] at inside
      have atK := hit (k-p.address) (by omega)
      rw [show p.address + (k-p.address) = k by omega] at atK
      exact ⟨atK.1,atK.2,write rfl⟩

private theorem Live.free (h : Live mem b obj p n xs) {target : Target}
    : perform_memory target (.free_stack p n) () mem
      = .done ((),mem.set b {obj with live := false}) := by
  have holes : Language.any (overlap (range p.address n)) obj.holes = false := by
    apply Read.no_holes
    intro i hi
    have hit := (h.bytes (p.address+i) (by rw [member]; omega)).1
    simp [has_address] at hit
    exact hit.2
  have valid : access mem p n = .done (b,obj) := by
    rw [access,h.id]
    change (do
      let blk ← required mem[b]?
      require (blk.live && is_inside (range p.address n) blk.addresses)
      require (!Language.any (overlap (range p.address n)) blk.holes)
      Result.done (b,blk)) = _
    rw [h.get]
    change (do
      require (obj.live && is_inside (range p.address n) obj.addresses)
      require (!Language.any (overlap (range p.address n)) obj.holes)
      Result.done (b,obj)) = _
    have inside : is_inside (range p.address n) obj.addresses = true := by simp [h.size,is_inside,leb]
    rw [h.alive,inside,holes]
    rfl
  simp only [perform_memory,deallocate,valid,Bind.bind,Memory.bind,h.kind,h.size]
  have eq : eqb n (range p.address n).size = true := by simp [range,eqb]
  rw [eq]
  rfl

private theorem reclaim (live : Live mem b obj p n xs)
    : Entails
        (at_view (bytes_at C .whole p n xs ∗ allocation C .stack p n) (h.views me)
          ∗ heap_state C m mem h)
        (upd
          (heap_state C m (mem.set b {obj with live := false})
            (Read.afterAccess h me (Write.writing b p.address n)))) := by
  let after := mem.set b {obj with live := false}
  have here : after[b]? = some {obj with live := false} := by
    have lt := (List.getElem?_eq_some_iff.mp live.get).choose
    simp [after,lt]
  have other (i) (ne : i ≠ b) : after[i]? = mem[i]? := by simp [after,Ne.symm ne]
  apply destroy (mem' := after) live.id
  · constructor
    · intro j; simp [occupies,shapes,here,has_address]
    · intro j
      unfold occupies shapes; rw [live.get]
      change has_address obj j = _
      cases hit : in_range (range p.address n) j with
      | false => simp [has_address,live.size,hit]
      | true => exact (live.bytes j hit).1
    · simp [shapes,live.get,block_piece,live.kind,live.alive,live.size]
    · intro i ne; unfold shapes; rw [other i ne]
    · simp [shapes,live.get,here,label_of,live.kind]
    · simp [shapes,live.get,here]
  · constructor
    · intro j _; simp [contents_of,here,stored_in,has_address]
    · intro j inside
      obtain ⟨hit,value,write⟩ := live.bytes j inside
      simp [contents_of,live.get,stored_in,hit,value,write]
    · intro i j miss
      by_cases eq : i = b
      · subst i
        simp only [not_and,true_implies] at miss
        simp [contents_of,here,live.get,stored_in,has_address,live.size,miss]
      unfold contents_of; rw [other i eq]
  · simp [shapes,here,block_piece,live.kind,live.size]
  · simp [shapes,here,live.get]

variable {L : Logic (space C)} {claim : Claim} {F : Pred C}

private def changed (w : World) (me : ThreadId) (mem : Memory) (event : Machine.Access) :=
  {w with memory := mem,history := Read.afterAccess w.history me event}

private theorem perform_write {target : Target} {w : World} {op : MemoryOp}
    {answer : MemoryAnswer op} {choice : MemoryChoice op} {event : Machine.Access}
    (step : perform_memory target op choice w.memory = .done (answer,mem'))
    (plain : plain_access op answer = some event)
    (trace : refusals op answer w.trace = w.trace)
    (visible : sees_conflicts (w.history.views me) event 0 w.history.accesses = true)
    : perform target me (.plain op) choice w
      = .done (answer,changed w me mem' event) := by
  simp only [perform,perform_plain,step]
  change (do
    let h ← (match plain_access op answer with
      | some a => record_access me a w.history
      | none => Result.done w.history)
    Result.done (answer,{w with memory := mem',history := h,trace := refusals op answer w.trace})) = _
  rw [plain,trace]
  have done : record_access me event w.history = .done (Read.afterAccess w.history me event) := by
    rw [record_access,visible]; rfl
  simp only [done]; rfl

-- Lift a heap update through the rest of the machine invariant and
-- through an arbitrary assertion carried by the surrounding scope.
private theorem request {op : MemoryOp} {K : MemoryAnswer op → Pred C}
    (machine : L.machine_state = machine_state C m)
    (choices
      : ∀ (w : World) (r s t : Fresh.Bank C),
          (space C).join r s t
          → P.holds (w.history.views claim.thread) r
          → (heap_state C m w.memory w.history).holds (w.history.views claim.thread) s
          → ∀ choice,
              perform L.target claim.thread (.plain op) choice w = .impossible
              ∨ ∃ answer mem' event,
                  let after := changed w claim.thread mem' event
                  perform L.target claim.thread (.plain op) choice w
                    = .done (answer,after)
                  ∧ Entails
                      (at_view P (w.history.views claim.thread)
                        ∗ heap_state C m w.memory w.history)
                      (upd
                        (at_view (K answer) (after.history.views claim.thread)
                          ∗ heap_state C m mem' after.history)))
    {T : MemoryAnswer op → Pred C} (post : ∀ a, Entails (K a ∗ F) (T a))
    : Entails (P ∗ F) (performs L claim (.plain op) T) := by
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
  have atView := (P ∗ F).mono larger (R.right_unit _) held
  have world : (machine_state C m w n).holds u s := by
    rw [← machine]
    exact right _ _ sys
  have heap := discard _ _ (Sep.Adequate.machine_objective
    (m := m) (w := w) (n := n) (C := C) u (w.history.views claim.thread) s world)
  have answers := choices w r s t j (discard _ _ atView) heap
  refine ⟨t,⟨fun choice => ?_, ?_⟩,compatible⟩
  · rcases answers choice with bad | ⟨_,_,_,good,_⟩
    · rw [bad]; intro e; cases e
    rw [good]; intro e; cases e
  intro reply _ _
  obtain ⟨choice,answer,after,done,grows⟩ := reply
  rcases answers choice with bad | ⟨value,mem',event,good,step⟩
  · rw [bad] at done; cases done
  rw [good] at done
  cases done
  let next := changed w claim.thread mem' event
  have keep : Entails (at_view F (w.history.views claim.thread))
      (at_view F (next.history.views claim.thread)) := fun _ _ => F.mono grows (R.right_unit _)
  have update : Entails (at_view P (w.history.views claim.thread) ∗ machine_state C m w n)
      (upd (at_view (K answer) (next.history.views claim.thread) ∗ machine_state C m next n)) := by
    unfold machine_state
    rw [← sep_assoc,← sep_assoc (at_view (K answer) _)]
    exact upd_frame step
  have out : Entails (at_view (P ∗ F) (w.history.views claim.thread) ∗ everything L w n)
      (upd (everything L next n ∗ at_view (T answer) (next.history.views claim.thread))) := by
    rw [at_sep,everything,everything,machine]
    apply Entails.then' (entails_of_eq (show _ =
      (at_view P (w.history.views claim.thread) ∗ machine_state C m w n) ∗
      at_view F (w.history.views claim.thread) ∗ L.world ∗ L.outer from by ac_rfl))
    apply upd_then (parallel update (preserve (frame keep (entails_refl _))))
    apply preserve
    apply Entails.then' _ (frame (entails_refl _) (show Entails
      (at_view (K answer ∗ F) (next.history.views claim.thread))
      (at_view (T answer) (next.history.views claim.thread)) from fun _ => post answer _))
    rw [at_sep]
    exact entails_of_eq (by ac_rfl)
  exact out u t ⟨r,s,j,atView,sys⟩

/-- Every successful allocation supplies both the block token and
    exclusive, initially uninitialized bytes. No prior view is required. -/
theorem allocate_stack {align : Nat} {K : Pointer → Pred C}
    (machine : L.machine_state = machine_state C m)
    (post
      : ∀ p : Pointer,
          0 < p.address
          → p.address + n < address_space L.target
          → p.address % align = 0
          → Entails
              ((bytes_at C .whole p n (fun _ => .uninit) ∗ allocation C .stack p n) ∗ F)
              (K p))
    : Entails F (performs L claim (.plain (.allocate_stack n align)) K) := by
  let grant := fun p : Pointer => given
    (0 < p.address ∧ p.address + n < address_space L.target ∧ p.address % align = 0)
    (bytes_at C .whole p n (fun _ => .uninit) ∗ allocation C .stack p n)
  rw [← emp_sep F]
  apply request (op := .allocate_stack n align) (K := grant) machine
  · intro w r s t j own heap addr
    rcases fresh L.target w.memory addr n align with bad | ⟨pos,fits,aligned,clear,step⟩
    · left; simp only [perform,perform_plain,bad]; rfl
    let event := Write.writing w.memory.length addr n
    right
    refine ⟨pointer_into w.memory.length addr,appended w.memory addr n,event,
      perform_write (op := .allocate_stack n align) step rfl rfl (no_conflicts heap),?_⟩
    change Entails (emp ∗ _) _
    rw [emp_sep]
    apply upd_then (issue (me := claim.thread) clear)
    exact preserve (frame (fun _ _ h => ⟨⟨pos,fits,aligned⟩,h⟩) (entails_refl _))
  · rintro p v r ⟨s,t,j,⟨⟨pos,fits,align⟩,owned⟩,carry⟩
    exact post p pos fits align v r ⟨s,t,j,owned,carry⟩

/-- Release needs the matching live stack token and all bytes. Their
    contents need not decode, so unwritten slots can also be released. -/
theorem free_stack {K : Unit → Pred C} (machine : L.machine_state = machine_state C m)
    (post : Entails F (K ()))
    : Entails ((bytes_at C .whole p n xs ∗ allocation C .stack p n) ∗ F)
        (performs L claim (.plain (.free_stack p n)) K) := by
  apply request (K := fun _ => emp) machine
  · intro w r s t j owned heap choice
    obtain ⟨b,obj,live,visible⟩ := checked (p := p) (xs := xs) (n := n) j owned heap
    have event : plain_access (.free_stack p n) () = some (Write.writing b p.address n) := by
      simp [plain_access,access_at,live.id,Write.writing,Language.bind]
    right
    refine ⟨(),_,_,perform_write (op := .free_stack p n) live.free event rfl visible,?_⟩
    exact upd_then (reclaim live) (preserve (entails_of_eq (emp_sep _).symm))
  · intro a; rw [emp_sep]; exact post

end Rust.Storage
