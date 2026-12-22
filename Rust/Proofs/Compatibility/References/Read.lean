-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rattle.Logic.Triples.State.Fresh

import Rattle.Logic.Sep.Adequate.State

@[expose] public section
namespace Rust.References.Read
open Rattle Rattle.Language Rattle.Memory Rattle.Machine Rattle.Denotation
open Rattle.Triples Rattle.Triples.State Rattle.Assertions Rattle.Ownership

variable {C : Type} {p : Pointer} {q : Share} {xs : Bytes} {size align b me : Nat}
  {h : History} {w : World} {v : View} {r s t : Fresh.Bank C}

theorem entails_of_eq {R : Resources} {P Q : Assertion R} (e : P = Q) : Entails P Q :=
  e ▸ entails_refl _

theorem right {R : Resources} {P Q : Assertion R} : Entails (P ∗ Q) Q := by
  rw [sep_comm]
  exact discard

theorem each_at {P : Nat → Pred C} {i n : Nat} (lt : i < n)
    : Entails (Ghost.each_below n P) (P i) := by
  induction n with
  | zero => omega
  | succ n ih =>
      rw [Ghost.each_below]
      by_cases e : i = n
      · subst i; exact discard
      · rw [sep_comm]
        exact discard.then' (ih (by omega))

theorem each_map {P Q : Nat → Pred C} {n : Nat} (f : ∀ i, i < n → Entails (P i) (Q i))
    : Entails (Ghost.each_below n P) (Ghost.each_below n Q) := by
  induction n with
  | zero => exact entails_refl _
  | succ n ih => exact frame (f n (by omega)) (ih fun i hi => f i (by omega))

private theorem at_address {a : Nat} : in_range (range a 1) a = true := by
  simp [in_range, range, end_of, leb, ltb]

theorem member {a start n : Nat}
    : in_range (range start n) a = true ↔ start ≤ a ∧ a < start + n := by
  simp [range, in_range, end_of, leb, ltb]

theorem common {l : Range} {start n : Nat} (overlaps : overlap l (range start n) = true)
    : ∃ i, i < n ∧ in_range l (start + i) = true := by
  simp [overlap, range, ltb, end_of] at overlaps
  refine ⟨l.start - start, by omega, ?_⟩
  simp [in_range, leb, ltb, end_of]
  omega

private def reading (b a n : Nat) : Machine.Access := ⟨⟨b,range a n⟩, false, false⟩

-- A value share must agree with the heap's share at the same block
-- and address. An absent byte has no compatible value share.
private theorem byte_present {a : Nat} {x : Byte} {mem : Memory}
    (j : (space C).join r s t)
    (own : (over C .bytes ⟨b,range a 1⟩ (fun _ => value_piece q x)).holds v r)
    (sys : (values_state C (contents_of mem)).holds v s)
    : ∃ block,
        mem[b]? = some block ∧ has_address block a = true ∧ block.contents a = x := by
  obtain ⟨_, agree, _⟩ := (j .bytes b a 0).sub (own b a 0) (sys b a 0)
  simp only [at_address, and_self, ↓reduceIte, contents_of, value_piece] at agree
  cases get : mem[b]? with
  | none => rw [get] at agree; cases agree
  | some block =>
      rw [get, stored_in] at agree
      split at agree
      · refine ⟨block, rfl, by assumption, ?_⟩
        cases agree
        rfl
      · cases agree

-- An unseen write would contradict the history's marker. With a whole
-- share, even the marker of an unseen read cannot coexist with ours.
private theorem write_seen {a k : Nat} {old : Machine.Access} {V : View}
    (j : (space C).join r s t)
    (own
      : (over C .accesses ⟨b,range a 1⟩
          (fun _ i => if V i then none else some (q,false))).holds
          v r)
    (sys : (recorded C k (some old)).holds v s)
    (same : old.location.block = b) (touch : in_range old.location.addresses a = true)
    (write : old.writes = true ∨ q = .whole)
    : V k = true := by
  obtain ⟨q', recd⟩ := sys
  obtain ⟨_, agree, _⟩ := (j .accesses b a k).sub (own b a k) (recd b a k)
  cases e : V k with
  | true => rfl
  | false =>
      simp [same, touch, e, at_address, Ghost.fragment] at agree
      rcases write with written | rfl
      · rw [written] at agree
        cases agree
      · have := agree.remaining
        contradiction

theorem seen_all {new : Machine.Access} {log : List Machine.Access} {first : Nat}
    (seen : ∀ i old, log[i]? = some old → conflict old new = true → v (first + i) = true)
    : sees_conflicts v new first log = true := by
  induction log generalizing first with
  | nil => rfl
  | cons old rest ih =>
      simp only [sees_conflicts, Bool.and_eq_true]
      refine ⟨?_, ih fun i a get => ?_⟩
      · cases e : conflict old new with
        | false => rfl
        | true => exact seen 0 old rfl e
      · simpa [Nat.add_assoc, Nat.add_comm 1] using seen (i+1) a get

theorem accessible {mem : Memory} (write : Bool) (full : write = true → q = .whole)
    (j : (space C).join r s t) (own : (bytes_at C q p size xs).holds v r)
    (sys : (bytes_state C (contents_of mem) h).holds v s)
    (pos : 0 < size)
    : ∃ b block,
        block_id p = some b
        ∧ mem[b]? = some block
        ∧ (∀ i,
            i < size
            → has_address block (p.address + i) = true
              ∧ block.contents (p.address + i) = xs i)
        ∧ (write = true → block.writable = true)
        ∧ sees_conflicts v ⟨⟨b,range p.address size⟩,write,false⟩ 0 h.accesses
          = true := by
  have value := discard _ _ sys.2
  have log := discard _ _ (right _ _ sys.2)
  have part (i : Nat) (hi : i < size) := each_at (C := C)
    (P := fun k => byte_at C q {p with address := p.address + k} (xs k)) hi v r own
  obtain ⟨b, id, _⟩ := part 0 pos
  change block_id p = some b at id
  have span (i : Nat) (hi : i < size) :
      (span_at C q ⟨b,range (p.address + i) 1⟩ (fun _ => xs i)).holds v r := by
    obtain ⟨d, e, h⟩ := part i hi
    cases Option.some.inj (id.symm.trans e)
    exact discard _ _ h
  have found (i : Nat) (hi : i < size) :=
    byte_present (q := q) (x := xs i) (a := p.address + i) (b := b) j
      (discard _ _ (span i hi)) value
  obtain ⟨block,get,_⟩ := found 0 pos
  refine ⟨b, block, id, get, ?_, ?_, seen_all ?_⟩
  · intro i hi
    obtain ⟨other, eq, ok⟩ := found i hi
    cases Option.some.inj (get.symm.trans eq)
    exact ok
  · intro yes
    have v0 := discard _ _ (span 0 pos)
    obtain ⟨_,agree,_⟩ := (j .bytes b p.address 1).sub (v0 b p.address 1) (value b p.address 1)
    obtain ⟨other,eq,live,_⟩ := found 0 pos
    cases Option.some.inj (get.symm.trans eq)
    change has_address block p.address = true at live
    simp [contents_of,get,stored_in,live,at_address,value_piece,full yes,Ghost.fragment]
      at agree
    cases wr : block.writable with
    | true => rfl
    | false =>
        rw [wr] at agree
        have := agree.remaining
        contradiction
  · intro k old atK clashes
    simp [conflict, collide, eqb, Nat.beq_eq] at clashes
    obtain ⟨⟨same, overlap⟩, written⟩ := clashes
    obtain ⟨i, hi, touch⟩ := common overlap
    have record := each_at (C := C) (P := fun n => recorded C n h.accesses[n]?)
      (List.getElem?_eq_some_iff.mp atK).choose v s log
    rw [atK] at record
    obtain ⟨V, acc⟩ := right _ _ (span i hi)
    rw [Nat.zero_add]
    exact (right (R := space C) v r acc) k (write_seen (q := q) (a := p.address+i) (b := b)
      (V := V) j (discard (R := space C) v r acc) record same touch (written.imp_right full))

theorem no_holes {a n : Nat} {holes : List Range}
    (clear : ∀ i, i < n → Language.any (fun l => in_range l (a + i)) holes = false)
    : Language.any (overlap (range a n)) holes = false := by
  induction holes with
  | nil => rfl
  | cons head rest ih =>
      simp only [Language.any, Bool.or_eq_false_iff] at clear ⊢
      refine ⟨?_, ih fun i hi => (clear i hi).2⟩
      apply Bool.eq_false_iff.mpr
      intro h
      have eq : overlap head (range a n) = true := by
        simpa only [overlap, Nat.max_comm, Nat.min_comm] using h
      obtain ⟨i, hi, hit⟩ := common eq
      exact Bool.false_ne_true ((clear i hi).1.symm.trans hit)

theorem access_ok {mem : Memory} {block : Block} (pos : 0 < size)
    (id : block_id p = some b) (get : mem[b]? = some block)
    (all : ∀ i, i < size → has_address block (p.address + i) = true)
    : access mem p size = .done (b,block) := by
  simp only [has_address, Bool.and_eq_true, Bool.not_eq_true'] at all
  have first := (all 0 pos).1
  have last := (all (size - 1) (by omega)).1.2
  have inside : is_inside (range p.address size) block.addresses = true := by
    simp [is_inside, in_range, range, end_of, leb, ltb] at first last ⊢
    omega
  have holes := no_holes (fun i hi => (all i hi).2)
  rw [access, id]
  change (do
    let blk ← required mem[b]?
    require (blk.live && is_inside (range p.address size) blk.addresses)
    require (!Language.any (overlap (range p.address size)) blk.holes)
    Result.done (b, blk)) = _
  rw [get]
  change (do
    require (block.live && is_inside (range p.address size) block.addresses)
    require (!Language.any (overlap (range p.address size)) block.holes)
    Result.done (b, block)) = _
  rw [first.1, inside, holes]
  rfl

def afterAccess (h : History) (me : Nat) (a : Machine.Access) :=
  learn me (eqb h.accesses.length)
    {
      h with
        accesses := h.accesses ++ [a]
        messages := fun l => cond (a.writes && collide l a.location) [] (h.messages l)
    }

private def readBytes (size : Nat) (xs : Bytes) : Bytes :=
  overwrite (range 0 size) xs (fun _ => .uninit)

private theorem checked_bytes (aligned : p.address % align = 0) (j : (space C).join r s t)
    (own : (bytes_at C q p size xs).holds (w.history.views me) r)
    (sys : (bytes_state C (contents_of w.memory) w.history).holds (w.history.views me) s)
    : load_bytes w.memory p size align = .done (readBytes size xs)
      ∧ ∀ b,
          block_id p = some b
          → sees_conflicts (w.history.views me) (reading b p.address size) 0
              w.history.accesses
            = true := by
  by_cases zero : size = 0
  · subst size
    constructor
    · have empty : readBytes 0 xs = fun _ => .uninit := by
        funext i
        have outside : in_range (range 0 0) i = false := by simp [Bool.eq_false_iff, member]
        simp [readBytes, overwrite, outside]
      rw [empty, load_bytes, aligned]
      rfl
    · intro b _
      apply seen_all
      intro i old _ clashes
      simp [conflict, collide, reading] at clashes
      obtain ⟨_,impossible,_⟩ := common clashes.1.2
      omega
  have pos := Nat.pos_of_ne_zero zero
  obtain ⟨b,block,id,get,atByte,_,visible⟩ := accessible false (by intro h; contradiction) j own sys pos
  have ok := access_ok pos id get (fun i hi => (atByte i hi).1)
  have bytes
      : overwrite (range 0 size) (from_offset p.address block.contents) (fun _ => .uninit)
        = readBytes size xs := by
    funext i
    simp only [readBytes, overwrite]
    cases e : in_range (range 0 size) i with
    | false => rfl
    | true => exact (atByte i (by simpa using (member.mp e).2)).2
  have load : load_bytes w.memory p size align = .done (readBytes size xs) := by
    have nz : eqb size 0 = false := by simp [eqb, Bool.eq_false_iff, Nat.beq_eq, Nat.ne_of_gt pos]
    simp only [load_bytes, aligned, nz, Bool.cond_false, ok]
    exact congrArg Result.done bytes
  refine ⟨load, ?_⟩
  intro other e
  cases Option.some.inj (id.symm.trans e)
  exact visible

-- An empty load can have no block provenance. In that case there is
-- no history entry. A tagged zero-byte access still gets a timestamp.
private def readWorld (w : World) (me : Nat) (p : Pointer) (size : Nat) : World :=
  match block_id p with
  | none => w
  | some b => {w with history := afterAccess w.history me (reading b p.address size)}

private theorem performed {target : Target} (aligned : p.address % align = 0)
    (j : (space C).join r s t)
    (own : (bytes_at C q p size xs).holds (w.history.views me) r)
    (sys : (bytes_state C (contents_of w.memory) w.history).holds (w.history.views me) s)
    : ∀ choice,
        perform target me (.plain (.load p size align)) choice w
        = .done (readBytes size xs, readWorld w me p size) := by
  obtain ⟨load,visible⟩ := checked_bytes (w := w) (me := me) aligned j own sys
  intro choice
  simp only [perform, perform_plain, perform_memory, load]
  change (do
    let h ← (match plain_access (.load p size align) (readBytes size xs) with
        | some a => record_access me a w.history
        | none => Result.done w.history)
    Result.done (readBytes size xs, {w with history := h})) = _
  simp only [plain_access, access_at, readWorld]
  cases id : block_id p with
  | none => rfl
  | some b =>
      have log : record_access me (reading b p.address size) w.history =
          .done (afterAccess w.history me (reading b p.address size)) := by
        rw [record_access, visible b id]
        rfl
      change (do
        let h ← record_access me (reading b p.address size) w.history
        Result.done (readBytes size xs, {w with history := h})) = _
      rw [log]
      rfl

theorem earlier {as : List Machine.Access} {k : Nat} (lt : k < as.length)
    (a : Machine.Access)
    : (as ++ [a])[k]? = as[k]? :=
  List.getElem?_append_left lt

theorem coherent {c d : Contents} {a : Machine.Access} (ok : Coherent c h)
    (stable
      : ∀ l : Location,
          (a.writes && collide l a.location) = false
          → ∀ i, in_range l.addresses i = true → d l.block i = c l.block i)
    : Coherent d (afterAccess h me a) := by
  have length : (afterAccess h me a).accesses.length = h.accesses.length + 1 := by
    simp [afterAccess, learn]
  constructor
  · intro t k e
    rw [length]
    have old := ok.views t k
    by_cases eq : t = me
    · subst t
      simp [afterAccess, learn, Machine.join, eqb, Nat.beq_eq] at e
      rcases e with rfl | e
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (old e)
    · simp [afterAccess, learn, eqb, Nat.beq_eq, eq] at e
      exact Nat.lt_succ_of_lt (old e)
  · intro k e
    rw [length]
    exact Nat.lt_succ_of_lt (ok.fenced k e)
  · intro l m member k e
    rw [length]
    cases eq : a.writes && collide l a.location with
    | true => simp only [afterAccess,learn,eq,Bool.cond_true,List.not_mem_nil] at member
    | false =>
        simp only [afterAccess,learn,eq,Bool.cond_false] at member
        exact Nat.lt_succ_of_lt (ok.released l m member k e)
  · intro l
    have latest := ok.latest l
    change IsLatest d (h.accesses ++ [a]) l (cond (a.writes && collide l a.location) [] (h.messages l))
    cases eq : a.writes && collide l a.location
    case true => trivial
    simp only [Bool.cond_false]
    cases e : h.messages l with
    | nil => trivial
    | cons x xs =>
        rw [e] at latest
        obtain ⟨current, write, atK, rest⟩ := latest
        refine ⟨fun i hi => (stable l eq i hi).trans (current i hi), write, ?_, rest⟩
        exact (earlier (List.getElem?_eq_some_iff.mp atK).choose _).trans atK

theorem snapshots {a : Machine.Access}
    : Entails (snapshots_state C h) (snapshots_state C (afterAccess h me a)) := by
  have grows (old : History) (e : Extends old h) : Extends old (afterAccess h me a) := by
    refine ⟨?_, ?_, ?_, e.fenced, e.woken⟩
    · simpa [afterAccess, learn] using Nat.le_succ_of_le e.longer
    · intro k lt
      exact (earlier (Nat.lt_of_lt_of_le lt e.longer) _).trans (e.accesses k lt)
    · intro l pos untouched
      have missed := untouched h.accesses.length a e.longer (by simp [afterAccess, learn])
      simp only [afterAccess,learn,missed,Bool.and_false,Bool.cond_false]
      apply e.messages l pos
      intro k x lo get
      exact untouched k x lo ((earlier (List.getElem?_eq_some_iff.mp get).choose _).trans get)
  rintro v r ⟨n, u, f, j, free, fill⟩
  refine ⟨n,u,f,j,free,?_⟩
  intro v' more b t k emp
  refine each_map ?_ v' t (fill v' more b t k emp)
  rintro i _ x y ⟨old, j, k, join, entry, ext, unit⟩
  exact ⟨old, j, k, join, entry, grows old ext, unit⟩

-- At the new time the thread no longer needs a marker excluding unseen
-- writes. Transfer precisely that share to the new history record.
def mark (C : Type) (b a n time : Nat) (q : Share) :=
  over C .accesses ⟨b,range a n⟩ (fun _ k => if time = k then some (q,false) else none)

private theorem byte_mark {x : Byte} {time : Nat} (id : block_id p = some b)
    (bound : Bounded v time)
    : Entails (at_view (byte_at C q p x) v)
        (mark C b p.address 1 time q
          ∗ at_view (byte_at C q p x) (Machine.join (eqb time) v)) := by
  rintro w r ⟨i, hi, h⟩
  cases Option.some.inj (id.symm.trans hi)
  obtain ⟨span, addr, j, ⟨val, access, k, bytes, V, bits, seen, z, own, visible⟩, ha⟩ := h
  let V' := Machine.join (eqb time) V
  have fresh : V time = false := by
    apply Bool.eq_false_iff.mpr
    exact fun e => Nat.lt_irrefl _ (bound _ (visible _ e))
  have split : Entails
      (over C .accesses ⟨b,range p.address 1⟩ (fun _ k => if V k then none else some (q,false)))
      (mark C b p.address 1 time q ∗
        over C .accesses ⟨b,range p.address 1⟩ (fun _ k => if V' k then none else some (q,false))) := by
    apply Ghost.split
    intro i a k
    by_cases atTime : time = k
    · subst k
      simp [V', Machine.join, eqb, fresh]
      exact .to_first _
    · have e : eqb time k = false := by simp [eqb, Bool.eq_false_iff, Nat.beq_eq, atTime]
      simp [V', Machine.join, e, atTime]
      exact .to_second _
  obtain ⟨given, keep, part, grant, held⟩ := split v bits own
  obtain ⟨a,j1,t1⟩ := (space C).assoc part z
  obtain ⟨d,j2,t2⟩ := (space C).assoc t1 ((space C).comm k)
  obtain ⟨f,j3,t3⟩ := (space C).assoc t2 j
  refine ⟨given,f,t3,grant,b,id,d,addr,j3,⟨val,a,(space C).comm j2,bytes,
    V',keep,seen,j1,held,?_⟩,ha⟩
  intro i e
  simp only [V', Machine.join, Bool.or_eq_true] at e ⊢
  exact e.imp_right (visible i)

theorem record_span {time : Nat} (id : block_id p = some b) (bound : Bounded v time)
    : Entails (at_view (bytes_at C q p size xs) v)
        (mark C b p.address size time q
          ∗ at_view (bytes_at C q p size xs) (Machine.join (eqb time) v)) := by
  induction size with
  | zero =>
      have empty : Entails (emp (R := space C)) (mark C b p.address 0 time q) := by
        intro _ r _ j a k
        have e : in_range (range p.address 0) a = false := by
          simp [Bool.eq_false_iff, member]
        simp only [e, Bool.false_eq_true, and_false, ↓reduceIte]
        exact ⟨_, .right _⟩
      exact fun w r h => ⟨(space C).unit,r,(space C).comm ((space C).right_unit _),
        empty w _ trivial,h⟩
  | succ n ih =>
      have combine
          : Entails (mark C b (p.address + n) 1 time q ∗ mark C b p.address n time q)
              (mark C b p.address (n + 1) time q) := by
        apply Ghost.combine
        intro i a k
        simp only [member]
        by_cases last : a = p.address + n
        · subst a
          simp [Nat.add_assoc]
          exact .to_first _
        · have notLast : ¬ (p.address + n ≤ a ∧ a < p.address + n + 1) := by omega
          have eq : (p.address ≤ a ∧ a < p.address + (n+1)) ↔
              (p.address ≤ a ∧ a < p.address + n) := by omega
          simp only [notLast, and_false, ↓reduceIte, eq]
          exact .to_second _
      unfold bytes_at
      rw [Ghost.each_below, at_sep, at_sep]
      apply (frame (byte_mark (p := {p with address := p.address + n}) id bound) ih).then'
      apply Entails.then' _ (frame combine (entails_refl _))
      exact entails_of_eq (by dsimp only [bytes_at]; ac_rfl)

private theorem reorder {P Q T : Pred C} (h : P.holds v r) (e : Entails Q T) (eq : P = Q)
    : T.holds v r :=
  e _ _ (eq ▸ h)

private theorem add_record {c : Contents} (id : block_id p = some b)
    : let a := reading b p.address size
      let next := afterAccess h me a
      Entails (at_view (bytes_at C q p size xs) (h.views me) ∗ bytes_state C c h)
        (at_view (bytes_at C q p size xs) (next.views me) ∗ bytes_state C c next) := by
  intro a next
  have view : next.views me = Machine.join (eqb h.accesses.length) (h.views me) := by
    simp [next, afterAccess, learn, eqb]
  have records : Entails
      (mark C b p.address size h.accesses.length q ∗
        Ghost.each_below h.accesses.length (fun k => recorded C k h.accesses[k]?))
      (Ghost.each_below next.accesses.length (fun k => recorded C k next.accesses[k]?)) := by
    have len : next.accesses.length = h.accesses.length + 1 := by simp [next,afterAccess,learn]
    rw [len, Ghost.each_below]
    apply frame
    · have last : next.accesses[h.accesses.length]? = some a := by
        simp [next, afterAccess, learn]
      rw [last]
      exact fun _ _ grant => ⟨q, grant⟩
    · apply each_map
      intro i lt
      have eq : next.accesses[i]? = h.accesses[i]? := earlier lt a
      rw [eq]
      exact entails_refl _
  rw [view]
  rintro v r ⟨x, y, j, grant, ok, rest⟩
  have ready := frame (record_span (q := q) (size := size) (xs := xs) id (ok.views me))
    (entails_refl (values_state C c ∗ Ghost.each_below h.accesses.length
      (fun k => recorded C k h.accesses[k]?) ∗ snapshots_state C h)) v r ⟨x,y,j,grant,rest⟩
  have goal := frame (entails_refl (at_view (bytes_at C q p size xs) (next.views me)))
    (frame (entails_refl (values_state C c)) (frame records
      (snapshots (h := h) (a := a) (me := me))))
  rw [view] at goal
  obtain ⟨u, f, both, haveBytes, after⟩ := reorder ready goal (by ac_rfl)
  exact ⟨u,f,both,haveBytes,coherent ok (fun _ _ _ _ => rfl),after⟩

private theorem update {m : RunClaims} {n : Nat} (id : block_id p = some b)
    : let next := {w with history := afterAccess w.history me (reading b p.address size)}
      Entails
        (at_view (bytes_at C q p size xs) (w.history.views me) ∗ machine_state C m w n)
        (at_view (bytes_at C q p size xs) (next.history.views me)
          ∗ machine_state C m next n) := by
  intro next
  unfold machine_state heap_state
  simp only [← sep_assoc]
  repeat' apply frame _ (entails_refl _)
  exact add_record id

variable {L : Logic (space C)} {m : RunClaims} {F : Pred C}

private theorem updated {n : Nat} (machine : L.machine_state = machine_state C m)
    : let next := readWorld w me p size
      Entails
        (at_view (bytes_at C q p size xs ∗ F) (w.history.views me) ∗ everything L w n)
        (everything L next n
          ∗ at_view (bytes_at C q p size xs ∗ F) (next.history.views me)) := by
  unfold readWorld
  cases id : block_id p
  · exact entails_of_eq (sep_comm _ _)
  rename_i b
  intro next
  have growth : Grows (w.history.views me) (next.history.views me) := by
    intro i hi
    simp [next,afterAccess,learn,Machine.join,eqb,hi]
  have keep : Entails (at_view F (w.history.views me)) (at_view F (next.history.views me)) :=
    fun _ _ => F.mono growth ((space C).right_unit _)
  have both := frame (update (q := q) (xs := xs) (w := w) (me := me) (size := size)
    (C := C) (m := m) (n := n) id) (frame keep (entails_refl (L.world ∗ L.outer)))
  rw [at_sep, at_sep, everything, everything, machine]
  exact (entails_of_eq (by ac_rfl) |>.then' both).then' (entails_of_eq (by ac_rfl))

/-- Plain reads return the claimed bytes and preserve the same share.
    The proof accounts for the new access in the machine history. -/
theorem load {c : Claim} {K : Bytes → Pred C}
    (machine : L.machine_state = machine_state C m)
    (aligned : p.address % align = 0)
    (post
      : Entails (bytes_at C q p size xs ∗ F)
          (K (overwrite (range 0 size) xs (fun _ => .uninit))))
    : Entails (bytes_at C q p size xs ∗ F)
        (performs L c (.plain (.load p size align)) K) := by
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
  have atView := (bytes_at C q p size xs ∗ F).mono larger (R.right_unit _) held
  have world : (machine_state C m w n).holds u s := by
    rw [← machine]
    exact right _ _ sys
  have heap := discard _ _ (discard _ _ (Sep.Adequate.machine_objective
    (m := m) (w := w) (n := n) (C := C) u (w.history.views c.thread) s world))
  have step := performed (target := L.target) (q := q) (xs := xs) (w := w)
    (me := c.thread) aligned j (discard _ _ atView) heap
  refine ⟨t,⟨fun choice => ?_, ?_⟩,compatible⟩
  · rw [step]; intro bad; cases bad
  intro reply _ _ g consistent
  obtain ⟨choice,answer,after,done,_⟩ := reply
  rw [step] at done
  cases done
  have finished := updated (q := q) (xs := xs) (size := size) (me := c.thread)
    (w := w) (n := n) (F := F) (p := p) machine u t ⟨r,s,j,atView,sys⟩
  obtain ⟨x,y,both,state,rest⟩ := finished
  exact ⟨t,⟨x,y,both,state,post _ _ rest⟩,consistent⟩

end Rust.References.Read
