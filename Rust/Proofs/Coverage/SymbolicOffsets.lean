-- Local: Carry exact scratch values only as far as their consumers.
module

public import Rust.Proofs.Coverage.SymbolicRanges

@[expose] public section
namespace Rust.Coverage.Symbolic.Numeric
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.Storage Rust.Storage.Linear Rust.References

variable {D : Declarations} {F : Frame D} {args : RegisterTypes} {q : State}
  {n edge hs xs tail} {x a i : Local} {k : IntTy} {m : Nat}

theorem unsignedBound (h : fits k (.pos m)) : m < 2 ^ width k := by
  cases k <;> simp [fits,min_value,max_value,width,is_signed,Integers.leb_ℤ,
    Integers.positive_part,Integers.negative_part,leb] at h ⊢ <;> omega

theorem wrapExact (h : fits k (.pos m)) : wrap k (.pos m) = .pos m := by
  simp [wrap,to_bits,Integers.modulo,Nat.mod_eq_of_lt (unsignedBound h),from_bits,h]

theorem constantWord (ok : fits (unsigned_word D.target) (.pos m)) :
    scalar_value (context_for F) .usize m = some (.int (unsigned_word D.target) (.pos m)) := by
  have ty := (has_type_iff (F := F) (ty := .usize) (c := .scalar (.int (unsigned_word D.target))) rfl).mpr
    (integer_typed_iff.mpr ok)
  have known : concrete (context_for F) .usize = some (.scalar (.int (unsigned_word D.target))) := rfl
  simp [scalar_value,known,Language.bind,constant_value,ltb,unsignedBound ok,only_if,from_bits,ok,ty]

/-- Declaring a physical scratch register keeps the source access
    pending. Refining its value does not create another logical operand. -/
def scratch (q : State) (x : Local) := (q.prepare x q.pending).note x none

def extra (q : State) (x : Local) (k : IntTy) (v : Nat) :=
  (q.record x [] (.number k v)).links

def Extends (q : State) (links : Local → Aliases) :=
  ∀ i p v, q.links i p = some v → links i p = some v

private theorem unknown (q : State) (x : Local) : (q.note x none).links = q.links := by
  funext i p
  cases p <;> simp [State.note,resultObservation,numberLink,exactAggregate]

theorem extended (q : State) (x : Local) (k : IntTy) (v : Nat) :
    Extends (scratch q x) (extra (scratch q x) x k v) := by
  intro i p ref old
  simp only [extra,State.record]
  split
  · rename_i h
    simp [scratch,unknown,State.prepare,State.install,untracked,h.1] at old
  · exact old

theorem installed {links x refs i p v}
    (h : Extends q links) (eq : q.install x untracked i p = some v) :
    (q.withLinks links).install x refs i p = some v := by
  by_cases e : i = x
  · simp [State.install,e,untracked] at eq
  simp only [State.install,e,↓reduceIte] at eq ⊢
  obtain ⟨w,mem,out⟩ := Option.bind_eq_some_iff.mp eq
  exact Option.bind_eq_some_iff.mpr ⟨w,h i p w mem,out⟩

/-- Each instruction is total at the proved operands. The continuation
    receives the exact natural result and can discard the previous one. -/
theorem step {links rv ops types}
    (prev : Extends q links) (shape : pureOperands rv = some ops)
    (eval : ∀ l, (q.withLinks links).Facts l →
      evaluate (context_for F) l rv = gives (.int k (.pos m)))
    (typed : fits k (.pos m)) (inputs : Operands F q.live q.hidden (q.consumed ops) types ops [])
    (wait : q.waiting ops = q.pending) (copies : q.copies (.assign x rv) [] = [])
    (dest : local_type F x = some (.scalar (.int k))) (keep : Preserves hs x)
    (free : q.reusable x = true) (hidden : ∀ e ∈ xs, e.1 ≠ x)
    (next : Segment F args n edge hs ((scratch q x).withLinks (extra (scratch q x) x k m)) xs tail) :
    Segment F args n edge hs (q.withLinks links) xs (.assign x rv ⨾ tail) := by
  refine .prepareCases (reads := []) (groups := [[.number x [] k m]]) .same
    (.expression shape ?_) (.localResult .unknown) inputs dest keep free hidden ?_ ?_
  · intro l _ facts _ _
    exact ⟨_,integer_typed_iff.mpr typed,eval l facts⟩
  · intro l _ v facts _ _ out
    have eq := (eval l facts).symm.trans (out _ rfl shape)
    simp [gives] at eq
    subst v
    exact ⟨_,.head _,by simp [Observed,Refinement.holds,enable,Denotation.update,eqb,Storage.Linear.follow]⟩
  · intro r mem
    cases List.mem_singleton.mp mem
    change Segment _ _ _ _ _
      ((((q.withLinks links).prepare x (q.waiting ops) ((q.withLinks links).resultLinks (.assign x rv))
        (q.copies (.assign x rv) [])).note x none).record x [] (.number k m)) _ _
    rw [wait,copies]
    refine .weakenLinks (links := extra (scratch q x) x k m) ?_ next
    intro j p ref old
    simp only [extra,State.record] at old ⊢
    by_cases e : j = x ∧ p = []
    · simpa [e] using old
    · simp only [e,↓reduceIte,scratch,unknown,State.prepare] at old ⊢
      exact installed prev old


abbrev Temp (q : State) (x : Local) (ops : List Operand) (xs : Linear.Trace) :=
  q.consumed ops = [] ∧ q.waiting ops = q.pending ∧
    q.reusable x = true ∧ ∀ e ∈ xs, e.1 ≠ x

theorem size {t c}
    (source : concrete (context_for F) t = some c) (layout : HasLayout D c)
    (ok : fits (unsigned_word D.target) (.pos (layout_for D c).size))
    (ty : local_type F x = some (.scalar (.int (unsigned_word D.target)))) (keep : Preserves hs x)
    (tmp : Temp q x [] xs)
    (next : Segment F args n edge hs ((scratch q x).withLinks
      (extra (scratch q x) x (unsigned_word D.target) (layout_for D c).size)) xs tail) :
    Segment F args n edge hs q xs (.assign x (.size_of t) ⨾ tail) := by
  refine step (links := q.links) (types := []) (fun _ _ _ => id) rfl ?_ ok ?_
    tmp.2.1 rfl ty keep tmp.2.2.1 tmp.2.2.2 next
  · intro l _
    simp only [evaluate,source,Language.bind,with_layout]
    unfold HasLayout at layout
    simp [context_for,layout,usize_value]
  · rw [tmp.1]; exact .nil

def product (m : Nat) (a : Local) : Rvalue :=
  .binary (.mul .wrapping) .usize (.constant .usize m) (.copy a)

theorem times {v}
    (factor : fits (unsigned_word D.target) (.pos m))
    (bound : fits (unsigned_word D.target) (.pos (m*v)))
    (src : local_type F a = some (.scalar (.int (unsigned_word D.target))))
    (ty : local_type F x = some (.scalar (.int (unsigned_word D.target)))) (keep : Preserves hs x)
    (tmp : Temp (scratch q a) x [.constant .usize m,.copy a] xs)
    (next : Segment F args n edge hs ((scratch (scratch q a) x).withLinks
      (extra (scratch (scratch q a) x) x (unsigned_word D.target) (m*v))) xs tail) :
    Segment F args n edge hs ((scratch q a).withLinks (extra (scratch q a) a (unsigned_word D.target) v))
      xs (.assign x (product m a) ⨾ tail) := by
  let k := unsigned_word D.target
  refine step (types := [.scalar (.int k),.scalar (.int k)]) (extended q a _ _) rfl
    ?_ bound ?_ tmp.2.1 rfl ty keep tmp.2.2.1 tmp.2.2.2 next
  · intro l facts
    have get : l a = some (.int (unsigned_word D.target) (.pos v)) := facts.number a [] (unsigned_word D.target) v (by
      simp [State.withLinks,extra,State.record])
    have good := fun u (fits : fits k (.pos u)) =>
      (has_type_iff (F := F) (ty := .usize) (c := .scalar (.int k)) rfl).mpr (integer_typed_iff.mpr fits)
    have eq : eqb_IntTy k k = true := by cases k <;> rfl
    dsimp only [k] at good eq
    simp [evaluate,product,read_as,Denotation.read,get,constantWord (F := F) factor,
      good m factor,only_if,Language.bind,binary_value,is_shift,eq,int_binary,int_result,
      Integers.mul,wrapExact bound,binary_mode,gives_in,gives]
  · rw [tmp.1]
    refine .constant (constantWord factor) (integer_typed_iff.mpr factor) (.temporary src ?_ ?_ .nil)
    all_goals simp [scratch,State.note,State.prepare,enable]

theorem signed
    (ok : fits (unsigned_word D.target) (.pos m))
    (bound : fits (signed_word D.target) (.pos m))
    (src : local_type F a = some (.scalar (.int (unsigned_word D.target))))
    (ty : local_type F x = some (.scalar (.int (signed_word D.target)))) (keep : Preserves hs x)
    (tmp : Temp (scratch q a) x [.copy a] xs)
    (next : Segment F args n edge hs ((scratch (scratch q a) x).withLinks
      (extra (scratch (scratch q a) x) x (signed_word D.target) m)) xs tail) :
    Segment F args n edge hs ((scratch q a).withLinks (extra (scratch q a) a (unsigned_word D.target) m))
      xs (.assign x (.truncating_cast .usize .isize (.copy a)) ⨾ tail) := by
  refine step (types := [.scalar (.int (unsigned_word D.target))]) (extended q a _ _) rfl
    ?_ bound ?_ tmp.2.1 rfl ty keep tmp.2.2.1 tmp.2.2.2 next
  · intro l facts
    have get : l a = some (.int (unsigned_word D.target) (.pos m)) := facts.number a [] _ m (by
      simp [State.withLinks,extra,State.record])
    have good := (has_type_iff (F := F) (ty := .usize) (c := .scalar (.int (unsigned_word D.target)))
      rfl).mpr (integer_typed_iff.mpr ok)
    have dest : concrete (context_for F) .isize = some (.scalar (.int (signed_word D.target))) := rfl
    simp [evaluate,cast_by,read_as,Denotation.read,get,good,only_if,dest,Language.bind,
      truncated_value,wrapExact bound]
  · rw [tmp.1]
    refine .temporary src ?_ ?_ .nil
    all_goals simp [scratch,State.note,State.prepare,enable]


theorem Extends.facts {links l} (more : Extends q links)
    (h : (q.withLinks links).Facts l) : q.Facts l := by
  refine ⟨h.known,fun _ _ _ _ e => h.number _ _ _ _ (more _ _ _ e),?_,
    fun _ _ e => h.function _ _ (more _ _ _ e),fun _ _ e => h.selected _ _ (more _ _ _ e),
    fun _ _ _ _ e => h.lower _ _ _ _ (more _ _ _ e),
    fun _ _ _ _ e => h.upper _ _ _ _ (more _ _ _ e),fun _ _ _ e => h.excluded _ _ _ (more _ _ _ e),
    fun _ _ _ _ e => h.same _ _ _ _ (more _ _ _ e),
    fun _ _ _ _ _ _ e => h.distance _ _ _ _ _ _ (more _ _ _ e)⟩
  intro a p ok
  simp only [Option.any_eq_true] at ok
  obtain ⟨v,get,nonnull⟩ := ok
  apply h.nonzero
  simp only [Option.any_eq_true]
  exact ⟨v,more _ _ _ get,nonnull⟩

/-- A subslice is identified by a displacement and the matching
    remaining length. The source path must describe the entire region
    or a residual interval excluding all its named elements. -/
abbrev Interval (q : State) (r : RegionInput) (i a x len start cut : Nat)
    (path : Borrow.Places.Path) (exact : Bool) (k : IntTy) :=
  q.live i = true ∧ i ≠ x ∧ q.links i [] = some (.parameter r.root exact) ∧
  q.pending = [(a,i,Borrow.Places.field 0)] ∧ q.links a [] = some (.same i [(0,0)]) ∧
  q.links len [] = some (.distance i [(0,1)] k (.exact cut)) ∧
  q.hidden len = true ∧ len ≠ x ∧ start ≤ cut ∧
  (path = [.behind] ∨ path = [.behind,.right] ∧ r.indexing.covers start (cut-start) = true)

theorem displace {d r len start cut path exact count c action h t}
    (region : RegionInput.valid r F args) (scale : start ∈ r.scales)
    (within : Interval (scratch q d) r i a x len start cut path exact (unsigned_word D.target))
    (lower : (scratch q d).atLeast i [(0,1)] (unsigned_word D.target) count)
    (pos : 0 < count) (fit : start ≤ count) (mode : loan action)
    (src : local_type F a = some c)
    (dest : local_type F x = some (.scalar .raw_pointer)) (keep : Preserves hs x)
    (free : (scratch q d).pending.lookup x = none)
    (available : (scratch q d).live x = false ∨ (scratch q d).hidden x = true)
    (hidden : ∀ e ∈ xs, e.1 ≠ x)
    (next : Segment F args n edge hs ((scratch q d).prepare x [] nonzeroLink) xs
      (.assign h (.construct t 0 [.copy x,.copy len]) ⨾ tail)) :
    Segment F args n edge hs ((scratch q d).withLinks
        (extra (scratch q d) d (signed_word D.target) (start * (layout_for D (resolve F r.ty)).size)))
      ((i,⟨path,action⟩) :: xs) (.assign x (.intrinsic .offset [.copy a,.copy d]) ⨾
        .assign h (.construct t 0 [.copy x,.copy len]) ⨾ tail) := by
  let off := start * (layout_for D (resolve F r.ty)).size
  let links := extra (scratch q d) d (signed_word D.target) off
  let state := (scratch q d).withLinks links
  have more : Extends (scratch q d) links := extended q d _ _
  obtain ⟨live,distinct,base,pending,data,length,secret,ne,le,range⟩ := within
  have source : RegionSource args state i (r.view F) := .input (more _ _ _ base) region.1
  have use : IntervalPath D args state i off cut path :=
    .inr ⟨r.view F,start,source,rfl,rfl,le,(region.2.2.2 _ scale).1,rfl,range⟩
  refine .shift (.interval live pending (more _ _ _ data) (more _ _ _ length) secret ne use
    rfl mode rfl) (.elements source rfl (more _ _ _ data) src
    (fun l facts => lower l (more.facts facts)) pos (Nat.mul_le_mul_right _ fit))
    ?_ ?_ dest keep free available hidden (.weakenFacts (links := (scratch q d).install x nonzeroLink) ?_ next)
  · simp [extra,State.withLinks,State.record,off]
  · simp [scratch,State.note,State.prepare,State.withLinks,enable]
  · intro j p ref eq
    by_cases same : j = x
    · subst j
      cases p with
      | nil =>
        have nr : ref = .nonzero := by
          simpa [State.install,nonzeroLink,Link.afterWrite,Link.retained,Link.preserves] using eq.symm
        exact .inr ⟨nr,by
          simp [State.prepare,State.install,advancedLink,Link.afterWrite,Link.retained,Link.preserves,
            Link.nonNull,distinct]⟩
      | cons => simp [State.install,nonzeroLink] at eq
    · apply Or.inl
      apply installed more
      simpa only [State.install,same,↓reduceIte] using eq

end Rust.Coverage.Symbolic.Numeric
