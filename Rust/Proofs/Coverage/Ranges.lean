-- Local: Check register projections and numerical lower bounds against Rattle evaluation.
module

public import Rust.Proofs.Coverage.Arithmetic
public import Rust.Proofs.BorrowSafety.Indices
public import Rust.Proofs.Typing.References.Contracts

@[expose] public section
namespace Rust.Coverage.Ranges
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements Rust.References
open Rust.Storage.Linear

variable {D : Declarations} {F : Frame D} {q : State} {i j x m n : Nat}

/-- A copied product retains every component of the original register
    until that register is replaced. Only record the projections needed
    by the continuation. -/
theorem copy {path params} (ne : i ≠ x) :
    Classifies F q x (.assign x (.operand (.copy i))) [.copy i] params
      [[.same x path i path]] := by
  intro l vs v _ _ _ result
  have eq := result _ rfl rfl
  cases h : l i <;> simp [evaluate,Denotation.read,h,gives] at eq
  subst v
  exact ⟨_,.head _,by simp [Observed,Refinement.holds,enable,Denotation.update,eqb,ne,h]⟩

theorem field {k params} (ne : i ≠ x) :
    Classifies F q x (.assign x (.extract (.copy i) k j)) [.copy i] params
      [[.same x [] i [(k,j)]]] := by
  intro l vs v _ _ _ result
  have eq := result _ rfl rfl
  cases h : l i with
  | none => simp [evaluate,Denotation.read,h,Language.bind,gives] at eq
  | some w =>
    cases w <;> simp [evaluate,Denotation.read,h,Language.bind,gives,eqb] at eq
    case aggregate c tag fs =>
      by_cases same : tag = k
      · subst tag
        cases get : (from_values fs)[j]? <;> simp [get,gives] at eq
        subst v
        exact ⟨_,.head _,by
          simp [Observed,Refinement.holds,enable,Denotation.update,eqb,ne,h,Storage.Linear.follow,get]⟩
      · simp [same] at eq

abbrev word (D : Declarations) := unsigned_word D.target

/-- Exposing a pointer's address gives two exhaustive cases. The
    positive case also describes the original live pointer component.
    Neither case grants permission to dereference that pointer. -/
def addressCases (D : Declarations) (x a : Local) (trail : Trail) : List Refinements :=
  [[.number x [] (word D) 0,.values x [.int (word D) (.pos 0)]],
    [.lower x [] (word D) 1,.nonzero a trail]]

theorem addressCases_sound {a trail}
    (source : (i = a ∧ trail = []) ∨ q.links i [] = some (.same a trail))
    (live : q.live a) (fresh : a ≠ x) :
    Classifies F q x (.assign x (.intrinsic .addr [.copy i])) [.copy i]
      [.scalar .raw_pointer] (addressCases D x a trail) := by
  intro l vs v facts reads types result
  cases types with
  | @cons _ w _ _ typed rest =>
    cases rest
    obtain ⟨_,_,enc⟩ := typed
    cases w <;> try contradiction
    case ptr p =>
      have read : l i = some (.ptr p) := by
        cases h : l i <;> simp [Language.traverse,Denotation.read,h,Language.bind] at reads
        simp [reads]
      have orig : Storage.Linear.follow (l a) trail = some (.ptr p) := by
        rcases source with ⟨rfl,rfl⟩ | link
        · exact read
        · exact (facts.same i [] a trail link live).symm.trans read
      have ev := result _ rfl rfl
      rw [evaluate,reads] at ev
      have val : v = .int (word D) (.pos p.address) := by
        change gives (usize_value (context_for F) p.address) = gives v at ev
        exact (Trees.Node.ret.inj (Option.some.inj ev)).symm
      subst v
      by_cases zero : p.address = 0
      · refine ⟨_,.head _,?_⟩
        simp [Observed,Refinement.holds,enable,Denotation.update,eqb,zero,Storage.Linear.follow]
      · refine ⟨_,.tail _ (.head _),?_⟩
        simp [Observed,Refinement.holds,enable,Denotation.update,eqb,fresh,live,orig,Storage.Linear.follow,zero]
        exact Nat.pos_of_ne_zero zero


/-- A subtraction certificate establishes order on the actual operands.
    The refinement is checked on the updated register file, so an
    assignment cannot keep an equality to an overwritten source. -/
def Difference (F : Frame D) (q : State) (x i : Local) (y : Operand) (r : Refinement) :=
  ∀ l, q.Facts l → ∃ a b : Nat, b ≤ a ∧
    l i = some (.int (word D) (.pos a)) ∧
    Denotation.read (context_for F) l y = some (.int (word D) (.pos b)) ∧
    r.holds (enable q.live x) (Denotation.update l x (.int (word D) (.pos (a-b))))

theorem Difference.result {y r l vs} (h : Difference F q x i y r) (facts : q.Facts l)
    (reads : Language.traverse (Denotation.read (context_for F) l) [.copy i,y] = some vs)
    (types : ArgumentTypes D [.scalar (.int (word D)),.scalar (.int (word D))] vs) :
    ∃ v, HasType D (.scalar (.int (word D))) v ∧
      evaluate (context_for F) l (.binary (.sub .strict) .usize (.copy i) y) = gives v ∧
      r.holds (enable q.live x) (Denotation.update l x v) := by
  obtain ⟨a,b,le,hx,hy,after⟩ := h l facts
  have get : Denotation.read (context_for F) l (.copy i) = some (.int (word D) (.pos a)) := hx
  simp [Language.traverse,get,hy,Language.bind] at reads
  subst vs
  cases types with
  | cons first _ =>
    have bound := word_bound (F := F) (n := a) first
    have op := strict_sub (i := b) D.target bound
    rw [ite_eq_left le] at op
    have good := (has_type_iff (F := F) (ty := .usize) (c := .scalar (.int (word D))) rfl).mpr first
    refine ⟨_,word_typed (F := F) (Nat.lt_of_le_of_lt (Nat.sub_le a b) bound),?_,after⟩
    simp [evaluate,read_as,get,hy,good,only_if,Language.bind,word,op,binary_mode,gives_in,gives,usize_value]
    rfl

theorem Difference.typed {args y r} (h : Difference F q x i y r) :
    Computation F args q x (.assign x (.binary (.sub .strict) .usize (.copy i) y))
      [.copy i,y] [.scalar (.int (word D)),.scalar (.int (word D))] (.scalar (.int (word D))) := by
  refine .expression rfl ?_
  intro l vs facts reads types
  obtain ⟨v,ty,ev,_⟩ := h.result facts reads types
  exact ⟨v,ty,ev⟩

theorem Difference.post {y r} (h : Difference F q x i y r) :
    Classifies F q x (.assign x (.binary (.sub .strict) .usize (.copy i) y))
      [.copy i,y] [.scalar (.int (word D)),.scalar (.int (word D))] [[r]] := by
  intro l vs v facts reads types result
  obtain ⟨t,_,ev,after⟩ := h.result facts reads types
  have eq := ev.symm.trans (result _ rfl rfl)
  simp [gives] at eq
  subst v
  exact ⟨_,.head _,fun p mem => (List.mem_singleton.mp mem).symm ▸ after⟩

/-- Subtracting the measured index from the original field recovers
    the distance with the precision that was actually established. -/
def recovered (x : Local) (k : IntTy) : Distance → Refinement
  | .exact d => .values x [.int k (.pos d)]
  | .atLeast d => .lower x [] k d

theorem recovered_holds {gap : Distance} {d k} (ok : gap.contains d)
    (live : Local → Bool) (l : Locals) :
    (recovered x k gap).holds (enable live x) (Denotation.update l x (.int k (.pos d))) := by
  cases gap <;> simp_all [Distance.contains,recovered,Refinement.holds,enable,Denotation.update,
    eqb,Storage.Linear.follow]

/-- Either an exact nonnegative value or a lower bound can justify
    subtraction and indexed access. Retain the exact value in the
    state for later equality tests. -/
def boundAt (q : State) (i : Local) (path : Trail) :
    Option (Σ k m, PLift (q.atLeast i path k m)) :=
  match h : q.links i path with
  | some (.lower t m) => some ⟨t,m,⟨fun _ facts => facts.lower _ _ _ _ h⟩⟩
  | some (.number t m) => some ⟨t,m,⟨fun _ facts => ⟨m,Nat.le_refl _,facts.number _ _ _ _ h⟩⟩⟩
  | _ => none

/-- A field or a position a known distance below it can be decreased
    by another constant. The original bound must cover both decrements. -/
def shift (F : Frame D) (q : State) (x i a : Local) (trail : Trail) (d : Nat) (y : Operand)
    (link : (d = 0 ∧ q.links i [] = some (.same a trail)) ∨
      q.links i [] = some (.distance a trail (word D) (.exact d))) :
    Option (Σ r, PLift (Difference F q x i y r)) := do
  match boundAt q a trail, read : Denotation.read (context_for F) (Results.fixed q) y with
  | some ⟨k,m,root⟩,some (.int t (.pos n)) =>
    if h : k = word D ∧ t = word D ∧ d + n ≤ m ∧ a ≠ x ∧ q.live a = true then
      return ⟨.distance x a trail (word D) (.exact (d+n)),⟨by
        obtain ⟨rfl,rfl,le,ne,live⟩ := h
        intro l facts
        obtain ⟨v,lo,hv⟩ := root.down l facts
        have value : l i = some (.int (word D) (.pos (v-d))) := by
          rcases link with ⟨rfl,same⟩ | part
          · exact (facts.same _ _ _ _ same live).trans hv
          · obtain ⟨u,r,atIndex,total,rel⟩ := facts.distance _ _ _ _ _ _ part live
            change r = d at rel
            subst r
            cases Option.some.inj (hv.symm.trans total)
            simpa [Storage.Linear.follow] using atIndex
        refine ⟨v-d,n,by omega,value,Results.fixed_read facts read,?_⟩
        simp [Refinement.holds,AtDistance,Distance.contains,enable,Denotation.update,eqb,ne,hv]
        omega⟩⟩
    else none
  | _,_ => none

/-- A difference is bounded by its minuend, even if a comparison
    establishes that minuend's upper bound only after subtraction. -/
theorem remainderBound {j a b trail d y}
    (lhs : q.links i [] = some (.same a trail)) (live : q.live a)
    (rhs : y = Operand.copy j) (link : q.links j [] = some (.same b [])) (other : q.live b)
    (rel : q.links b [] = some (.distance a trail (word D) d)) (ne : a ≠ x) :
    Difference F q x i y (.distance x a trail (word D) (.atLeast 0)) := by
  intro l facts
  obtain ⟨n,m,value,total,_⟩ := facts.distance _ _ _ _ _ _ rel live
  refine ⟨n+m,n,Nat.le_add_right _ _,(facts.same _ _ _ _ lhs live).trans total,?_,?_⟩
  · rw [rhs]; exact (facts.same _ _ _ _ link other).trans value
  · rw [Nat.add_sub_cancel_left]
    refine ⟨by simp [enable],fun _ => ⟨m,n,?_,?_,Nat.zero_le n⟩⟩
    · simp [Denotation.update,eqb]
    · simpa [Denotation.update,eqb,ne,Nat.add_comm] using total

def difference (F : Frame D) (q : State) (x i : Local) (y : Operand) :
    Option (Σ r, PLift (Difference F q x i y r)) := do
  match link : q.links i [] with
  | some (.lower k m) =>
    match read : Denotation.read (context_for F) (Results.fixed q) y with
    | some (.int t (.pos n)) =>
      if h : k = word D ∧ t = word D ∧ n ≤ m then
        return ⟨.lower x [] (word D) (m-n),⟨by
          obtain ⟨rfl,rfl,le⟩ := h
          intro l facts
          obtain ⟨a,lo,hx⟩ := facts.lower _ _ _ _ link
          refine ⟨a,n,Nat.le_trans le lo,hx,Results.fixed_read facts read,?_⟩
          simp [Refinement.holds,enable,Denotation.update,eqb,Storage.Linear.follow]
          omega⟩⟩
      else none
    | _ => none
  | some (.same a trail) =>
    if live : q.live a then
      -- Subtraction recovers the proved distance or lower bound only
      -- when both operands refer to the same live component.
      if let .copy j := y then
        if let some (.distance _ _ _ d) := q.links j [] then
          if ok : y = .copy j ∧ q.links j [] = some (.distance a trail (word D) d) then
            return ⟨recovered x (word D) d,⟨by
              intro l facts
              obtain ⟨n,m,value,total,rel⟩ := facts.distance _ _ _ _ _ _ ok.2 live
              refine ⟨n+m,n,Nat.le_add_right _ _,(facts.same _ _ _ _ link live).trans total,?_,?_⟩
              · rw [ok.1]; exact value
              · rw [Nat.add_sub_cancel_left]
                exact recovered_holds rel _ _⟩⟩
        if let some (.same b []) := q.links j [] then
          if let some (.distance _ _ _ d) := q.links b [] then
            if ok : y = .copy j ∧ q.links j [] = some (.same b []) ∧ q.live b = true ∧
                q.links b [] = some (.distance a trail (word D) d) then
              if fresh : a ≠ x then
                if d matches .atLeast 0 then
                  return ⟨_,⟨remainderBound link live ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 fresh⟩⟩
              return ⟨recovered x (word D) d,⟨by
                intro l facts
                obtain ⟨n,m,value,total,rel⟩ := facts.distance _ _ _ _ _ _ ok.2.2.2 live
                refine ⟨n+m,n,Nat.le_add_right _ _,(facts.same _ _ _ _ link live).trans total,?_,?_⟩
                · rw [ok.1]; exact (facts.same _ _ _ _ ok.2.1 ok.2.2.1).trans value
                · rw [Nat.add_sub_cancel_left]
                  exact recovered_holds rel _ _⟩⟩
      shift F q x i a trail 0 y (.inl ⟨rfl,link⟩)
    else none
  | some (.distance a trail k (.exact d)) =>
    if kind : k = word D then
      shift F q x i a trail d y (.inr (kind ▸ link))
    else none
  | _ => none

/-- Classify an offset using only facts valid for every possible length.
    The prefix and suffix may share the same region. -/
def fixedPath (order : ElementIndexing) (m i : Nat) (side : Bool) :
    Option (Σ path, PLift (∀ n : Nat, m ≤ n → (if side then 0 < i ∧ i ≤ n else i < n) →
      order.path n (if side then n-i else i) = path)) :=
  match order,side with
  | .grouped,_ => some ⟨[.behind,.left],⟨by intros; rfl⟩⟩
  | .fromStart count,false => some ⟨ElementIndexing.slot count i,⟨by intros; rfl⟩⟩
  | .fromEnd count,true =>
    some ⟨ElementIndexing.slot count (i-1),⟨by
      intro n _ ok
      simp [ElementIndexing.path] at ok ⊢
      rw [show n - (n-i) = i by omega]⟩⟩
  | .ends front back,side =>
    if fixed : Borrow.Slice.fixed front back i m side then
      some ⟨ElementIndexing.slot none (Borrow.Slice.position front back i side),⟨by
        intro n lo valid
        rw [ElementIndexing.path,Borrow.Slice.slot_eq fixed lo valid]⟩⟩
    else none
  | _,_ => none

/-- Recover an optional lower bound independently of the actual
    offset. A one-sided suffix needs no bound beyond its own index. -/
def lengthBound (q : State) (i : Local) (path : Trail) (k : IntTy) :
    Σ m : Nat, PLift (∀ l, q.Facts l → ∀ n, Rust.Storage.Linear.follow (l i) path = some (.int k (.pos n)) → m ≤ n) :=
  match boundAt q i path with
  | some ⟨t,m,proof⟩ =>
    if eq : t = k then
      ⟨m,⟨by
        intro l facts n size
        subst t
        obtain ⟨a,lo,get⟩ := proof.down l facts
        rw [size] at get
        cases get
        exact lo⟩⟩
    else ⟨0,⟨by intros; omega⟩⟩
  | _ => ⟨0,⟨by intros; omega⟩⟩

/-- Both a fixed index below a known lower bound and a position at
    positive distance from the end establish the same semantic fact. -/
def inRegion (D : Declarations) (q : State) (i idx : Local) (r : RegionView) :
    Option (Σ path, PLift (InRegion D q i idx r path)) := do
  match link : q.links idx [] with
  | some (.distance a path k d) =>
    if h : a = i ∧ path = r.length ∧ k = unsigned_word D.target ∧ 0 < d.minimum ∧
        (r.indexing = .grouped ∨ d = .exact d.minimum) then
      let ⟨bound,lo⟩ := lengthBound q i r.length (unsigned_word D.target)
      let ⟨selected,agrees⟩ ← fixedPath r.indexing bound d.minimum true
      return ⟨selected,⟨by
        obtain ⟨rfl,rfl,rfl,pos,order⟩ := h
        intro l facts live
        obtain ⟨j,m,get,len,rel⟩ := facts.distance _ _ _ _ _ _ link live
        have gap := Distance.bound rel
        refine ⟨j,j+m,by omega,get,len,?_⟩
        have fixed := agrees.down (j+m) (lo.down l facts _ len) (by simp; omega)
        rcases order with grouped | exactGap
        · rw [grouped] at fixed ⊢; exact fixed
        · rw [exactGap] at rel
          change m = d.minimum at rel
          rwa [show j + m - d.minimum = j by omega] at fixed⟩⟩
    else none
  | some (.number k j) =>
    match boundAt q i r.length with
    | some ⟨t,m,size⟩ =>
      if h : k = unsigned_word D.target ∧ t = unsigned_word D.target ∧ j < m then
        let ⟨selected,agrees⟩ ← fixedPath r.indexing m j false
        return ⟨selected,⟨by
          obtain ⟨rfl,rfl,lt⟩ := h
          intro l facts _
          obtain ⟨n,lo,len⟩ := size.down l facts
          have valid := Nat.lt_of_lt_of_le lt lo
          exact ⟨j,n,valid,facts.number _ _ _ _ link,len,agrees.down n lo valid⟩⟩⟩
      else none
    | _ => none
  | _ => none

theorem natural {k v} (unsigned : is_signed k = false)
    (typed : HasType D (.scalar (.int k)) v) : ∃ a, v = .int k (.pos a) := by
  obtain ⟨z,rfl⟩ := integer_input typed
  cases z with
  | pos n => exact ⟨_,rfl⟩
  | negsuc n =>
    have ok := integer_typed_iff.mp typed
    simp [fits,min_value,unsigned,Integers.leb_ℤ,Integers.positive_part,
      Integers.negative_part,leb,Nat.ble_eq] at ok

def compareNatural (op : BinaryOp) (a b : Nat) : Bool :=
  match op with
  | .eq => decide (a = b)
  | .ne => decide (a ≠ b)
  | .lt => decide (a < b)
  | .le => decide (a ≤ b)
  | .gt => decide (a > b)
  | .ge => decide (a ≥ b)
  | _ => false

/-- A comparison with a natural constant is constant from this point
    onwards. The earlier values can be checked individually. -/
def cutoff (op : BinaryOp) (n : Nat) : Nat :=
  match op with
  | .ge | .lt => n
  | _ => n + 1

theorem compareAbove {op n a m} (cut : cutoff op n ≤ m) (lo : m ≤ a) :
    compareNatural op a n = compareNatural op m n := by
  cases op <;> simp [compareNatural,cutoff] at * <;> omega

/-- Eliminate the impossible outcome of a comparison if every value
    admitted by the current lower bound has the same result. -/
def guardBits (op : BinaryOp) (n lo : Nat) :=
  if cutoff op n ≤ lo then [compareNatural op lo n] else [true,false]

theorem guardBits_cover {op n lo a} (prior : lo ≤ a) :
    compareNatural op a n ∈ guardBits op n lo := by
  unfold guardBits
  split
  · next cut => exact List.mem_singleton.mpr (compareAbove cut prior)
  · cases compareNatural op a n <;> simp

/-- Intersect a previous minimum with the chosen side of a comparison.
    A strict upper bound one above the minimum fixes the exact value. -/
def fromGuard (op : BinaryOp) (n lo : Nat) (bit : Bool) : Distance :=
  let upper := fun stop => if stop ≤ lo + 1 then Distance.exact lo else .atLeast lo
  let except := if lo = n then Distance.atLeast (lo+1) else .atLeast lo
  match op with
  | .eq => if bit then .exact n else except
  | .ne => if bit then except else .exact n
  | .lt => if bit then upper n else .atLeast (max lo n)
  | .ge => if bit then .atLeast (max lo n) else upper n
  | .le => if bit then upper (n+1) else .atLeast (max lo (n+1))
  | .gt => if bit then .atLeast (max lo (n+1)) else upper (n+1)
  | _ => .atLeast lo

theorem fromGuard_sound {op n lo a} (prior : lo ≤ a) :
    (fromGuard op n lo (compareNatural op a n)).contains a := by
  cases op <;> simp [fromGuard,compareNatural] <;>
    (repeat' split) <;> simp [Distance.contains] <;> omega

/-- Both predicting a known branch and splitting a new comparison use
    the actual Rattle evaluator, including the concrete operand type. -/
theorem evaluated {op ty x y k n a l v}
    (cmp : compareOp op = true)
    (t : concrete (context_for F) ty = some (.scalar (.int k)))
    (hx : Denotation.read (context_for F) l x = some (.int k (.pos a)))
    (hy : Denotation.read (context_for F) l y = some (.int k (.pos n)))
    (first : HasType D (.scalar (.int k)) (.int k (.pos a)))
    (ev : evaluate (context_for F) l (.binary op ty x y) = gives v) :
    v = .bool (compareNatural op a n) := by
  cases op <;> try contradiction
  all_goals
    have eq : eqb_IntTy k k = true := by cases k <;> rfl
    simp [evaluate,read_as,hx,hy,(has_type_iff t).mpr first,only_if,Language.bind,
      binary_value,eq,int_binary,comparison,binary_mode,gives_in,gives,Integers.leb_ℤ,
      Integers.ltb_ℤ,Integers.eqb_ℤ,Integers.positive_part,Integers.negative_part,
      eqb,leb,ltb,compareNatural] at ev ⊢
    first | exact ev.symm | subst v; simp <;> omega

def guarded (x r : Local) (path : Trail) (op : BinaryOp) (k : IntTy) (n lo : Nat) (bit : Bool) :
    Refinements :=
  [.values x [.bool bit],match fromGuard op n lo bit with
    | .exact m => .literal r path (.int k (.pos m))
    | .atLeast m => .lower r path k m]

def reverseTest : BinaryOp → BinaryOp
  | .lt => .gt
  | .le => .ge
  | .gt => .lt
  | .ge => .le
  | op => op

theorem reverseTest_eq (op : BinaryOp) (a b : Nat) :
    compareNatural (reverseTest op) a b = compareNatural op b a := by
  cases op <;> simp [reverseTest,compareNatural] <;> omega

/-- Put the measured operand on the left. A constant may come from a
    register, provided its value is established in the current state. -/
def Measures (F : Frame D) (q : State) (op : BinaryOp) (a b : Operand) (k : IntTy)
    (i n : Nat) (cmp : BinaryOp) :=
  (cmp = op ∧ a = .copy i ∧ Denotation.read (context_for F) (Results.fixed q) b = some (.int k (.pos n))) ∨
  (cmp = reverseTest op ∧ b = .copy i ∧ Denotation.read (context_for F) (Results.fixed q) a = some (.int k (.pos n)))

def measure (F : Frame D) (q : State) (op : BinaryOp) (a b : Operand) (k : IntTy) :
    Option (Σ info : Local × Nat × BinaryOp, PLift (Measures F q op a b k info.1 info.2.1 info.2.2)) := do
  let fixed := Denotation.read (context_for F) (Results.fixed q)
  match form : a, bound : fixed b with
  | .copy i,some (.int t (.pos n)) =>
    if e : t = k then return ⟨(i,n,op),⟨.inl ⟨rfl,form,e ▸ bound⟩⟩⟩ else none
  | _,_ =>
    match form : b, bound : fixed a with
    | .copy i,some (.int t (.pos n)) =>
      if e : t = k then return ⟨(i,n,reverseTest op),⟨.inr ⟨rfl,form,e ▸ bound⟩⟩⟩ else none
    | _,_ => none

/-- An unsigned comparison yields two actual register reads and the
    result of comparing their mathematical values. -/
theorem compared {op k ty a b vs v l}
    (unsigned : is_signed k = false)
    (t : concrete (context_for F) ty = some (.scalar (.int k)))
    (which : compareOp op = true)
    (reads : Language.traverse (Denotation.read (context_for F) l) [a,b] = some vs)
    (types : ArgumentTypes D [.scalar (.int k),.scalar (.int k)] vs)
    (ev : evaluate (context_for F) l (.binary op ty a b) = gives v) :
    ∃ u w : Nat,
      Denotation.read (context_for F) l a = some (.int k (.pos u)) ∧
      Denotation.read (context_for F) l b = some (.int k (.pos w)) ∧
      v = .bool (compareNatural op u w) := by
  cases types with
  | cons ha rest =>
    cases rest with
    | cons hb done =>
      cases done
      obtain ⟨u,rfl⟩ := natural unsigned ha
      obtain ⟨w,rfl⟩ := natural unsigned hb
      cases left : Denotation.read (context_for F) l a <;>
        cases right : Denotation.read (context_for F) l b <;>
        simp [Language.traverse,left,right,Language.bind] at reads
      obtain ⟨rfl,rfl⟩ := reads
      exact ⟨u,w,rfl,rfl,evaluated which t left right ha ev⟩

theorem tested {op k ty a b vs v l cmp}
    (unsigned : is_signed k = false)
    (t : concrete (context_for F) ty = some (.scalar (.int k)))
    (which : compareOp op = true)
    (form : Measures F q op a b k i n cmp)
    (facts : q.Facts l)
    (reads : Language.traverse (Denotation.read (context_for F) l) [a,b] = some vs)
    (types : ArgumentTypes D [.scalar (.int k),.scalar (.int k)] vs)
    (ev : evaluate (context_for F) l (.binary op ty a b) = gives v) :
    ∃ u : Nat, l i = some (.int k (.pos u)) ∧ v = .bool (compareNatural cmp u n) := by
  obtain ⟨u,w,left,right,out⟩ := compared unsigned t which reads types ev
  rcases form with ⟨rfl,rfl,known⟩ | ⟨rfl,rfl,known⟩
  · cases Option.some.inj (right.symm.trans (Results.fixed_read facts known))
    exact ⟨u,left,out⟩
  · cases Option.some.inj (left.symm.trans (Results.fixed_read facts known))
    exact ⟨w,right,by rw [reverseTest_eq]; exact out⟩

theorem splitGuard {op ty a b k n lo r path how}
    (cmp : compareOp op = true) (unsigned : is_signed k = false)
    (t : concrete (context_for F) ty = some (.scalar (.int k)))
    (form : Measures F q op a b k i n how)
    (source : (i = r ∧ path = []) ∨ q.links i [] = some (.same r path))
    (prior : ∀ l, q.Facts l → ∀ a, Storage.Linear.follow (l r) path = some (.int k (.pos a)) → lo ≤ a)
    (live : q.live r) (ne : r ≠ x) :
    Classifies F q x (.assign x (.binary op ty a b)) [a,b]
      [.scalar (.int k),.scalar (.int k)] ((guardBits how n lo).map (guarded x r path how k n lo)) := by
  intro l vs v facts reads types result
  obtain ⟨a,left,rfl⟩ := tested unsigned t cmp form facts reads types (result _ rfl rfl)
  have hs : Storage.Linear.follow (l r) path = some (.int k (.pos a)) := by
    rcases source with ⟨rfl,rfl⟩ | link
    · exact left
    · exact (facts.same _ _ _ _ link live).symm.trans left
  let b := compareNatural how a n
  have ok : (fromGuard how n lo b).contains a := fromGuard_sound (prior l facts a hs)
  have mem : b ∈ guardBits how n lo := guardBits_cover (prior l facts a hs)
  refine ⟨_,List.mem_map_of_mem (f := guarded x r path how k n lo) mem,?_⟩
  cases h : fromGuard how n lo b with
  | exact m =>
    rw [h] at ok
    change a = m at ok
    subst m
    simp [guarded,h,Observed,Refinement.holds,enable,Denotation.update,eqb,ne,live,hs,b]
  | atLeast m =>
    rw [h] at ok
    change m ≤ a at ok
    simp [guarded,h,Observed,Refinement.holds,enable,Denotation.update,eqb,ne,live,hs,ok,b]

/-- Orders between two currently held values. Each branch records
    which operand is the smaller one, including equality on the
    non-strict side. The names survive reloading the same slots. -/
def orderTest : BinaryOp → Bool
  | .lt | .le | .gt | .ge => true
  | _ => false

def orderFact (a b : Local) (k : IntTy) (op : BinaryOp) (bit : Bool) : Refinement :=
  match op,bit with
  | .lt,true | .ge,false => .distance a b [] k (.atLeast 1)
  | .le,true | .gt,false => .distance a b [] k (.atLeast 0)
  | .lt,false | .ge,true => .distance b a [] k (.atLeast 0)
  | _,_ => .distance b a [] k (.atLeast 1)

def orders (x a b : Local) (k : IntTy) (op : BinaryOp) : List Refinements :=
  [[.values x [.bool true],orderFact a b k op true],
   [.values x [.bool false],orderFact a b k op false]]

theorem distanceOf {u w n : Nat} {k : IntTy} (h : u + n ≤ w) :
    AtDistance k (.atLeast n) (some (.int k (.pos u))) (some (.int k (.pos w))) :=
  ⟨u,w-u,rfl,by rw [Nat.add_sub_of_le (by omega : u ≤ w)],by simp [Distance.contains]; omega⟩

theorem establishesRelation {a b k ty op}
    (test : orderTest op = true) (cmp : compareOp op = true) (unsigned : is_signed k = false)
    (t : concrete (context_for F) ty = some (.scalar (.int k)))
    (first : q.links i [] = some (.same a [])) (second : q.links j [] = some (.same b []))
    (la : q.live a) (lb : q.live b) (na : a ≠ x) (nb : b ≠ x) :
    Classifies F q x (.assign x (.binary op ty (.copy i) (.copy j))) [.copy i,.copy j]
      [.scalar (.int k),.scalar (.int k)] (orders x a b k op) := by
  intro l vs v facts reads types result
  obtain ⟨u,w,left,right,rfl⟩ :=
    compared unsigned t cmp reads types (result _ rfl rfl)
  have ha : l a = some (.int k (.pos u)) := (facts.same _ _ _ _ first la).symm.trans left
  have hb : l b = some (.int k (.pos w)) := (facts.same _ _ _ _ second lb).symm.trans right
  cases h : compareNatural op u w
  case' true => refine ⟨_,.head _,?_⟩
  case' false => refine ⟨_,.tail _ (.head _),?_⟩
  all_goals
    cases op <;> try contradiction
    all_goals
      simp [compareNatural] at h
      simp [orderFact,Observed,Refinement.holds,enable,Denotation.update,eqb,na,nb,la,lb,ha,hb,
        Storage.Linear.follow]
      exact distanceOf (by omega)

def ordered (x i r : Local) (path : Trail) (k : IntTy) : List Refinements :=
  [[.values x [.bool true],.lower r path k 1,.distance i r path k (.atLeast 1)],
   [.values x [.bool false]]]

theorem establishesOrder {k ty r path}
    (unsigned : is_signed k = false)
    (t : concrete (context_for F) ty = some (.scalar (.int k)))
    (link : q.links j [] = some (.same r path)) (live : q.live r) (other : q.live i)
    (ne : r ≠ x) (fresh : i ≠ x) :
    Classifies F q x (.assign x (.binary .lt ty (.copy i) (.copy j))) [.copy i,.copy j]
      [.scalar (.int k),.scalar (.int k)] (ordered x i r path k) := by
  intro l vs v facts reads types result
  obtain ⟨u,w,left,right,rfl⟩ :=
    compared unsigned t rfl reads types (result _ rfl rfl)
  cases h : compareNatural .lt u w with
  | false => exact ⟨_,.tail _ (.head _),by simp [Observed,Refinement.holds,enable,Denotation.update,eqb]⟩
  | true =>
    have lt : u < w := by simpa [compareNatural] using h
    have atLeft : l i = some (.int k (.pos u)) := left
    have atRoot := (facts.same _ _ _ _ link live).symm.trans right
    have bound : 1 ≤ w := by omega
    have distance : AtDistance k (.atLeast 1) (l i) (Storage.Linear.follow (l r) path) :=
      ⟨u,w-u,atLeft,by rw [Nat.add_sub_of_le (Nat.le_of_lt lt)]; exact atRoot,
        by simp [Distance.contains]; omega⟩
    refine ⟨_,.head _,?_⟩
    simp [Observed,Refinement.holds,enable,Denotation.update,eqb,ne,fresh,live,other,distance]
    simp [atRoot,bound]

/-- A comparison with one known integer can exclude that exact value.
    The comparison result and the observed operand are refined together. -/
def EqualityTest (F : Frame D) (q : State) (a b : Operand) (k : IntTy) (i : Local)
    (z : Integers.ℤ) :=
  (a = .copy i ∧ Denotation.read (context_for F) (Results.fixed q) b = some (.int k z)) ∨
  (b = .copy i ∧ Denotation.read (context_for F) (Results.fixed q) a = some (.int k z))

def equalityTest (F : Frame D) (q : State) (a b : Operand) (k : IntTy) :
    Option (Σ info : Local × Integers.ℤ, PLift (EqualityTest F q a b k info.1 info.2)) := do
  let fixed := Denotation.read (context_for F) (Results.fixed q)
  match form : a, bound : fixed b with
  | .copy i,some (.int t z) =>
    if e : t = k then return ⟨(i,z),⟨.inl ⟨form,e ▸ bound⟩⟩⟩ else none
  | _,_ =>
    match form : b, bound : fixed a with
    | .copy i,some (.int t z) =>
      if e : t = k then return ⟨(i,z),⟨.inr ⟨form,e ▸ bound⟩⟩⟩ else none
    | _,_ => none

private theorem integerEquality (a b : Integers.ℤ) :
    Integers.eqb_ℤ a b = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  cases a <;> cases b <;>
    simp [Integers.eqb_ℤ,Integers.positive_part,Integers.negative_part,eqb,Nat.beq_eq] <;> omega

theorem equalityResult {op k ty a b vs v l}
    (test : op = BinaryOp.eq ∨ op = .ne)
    (t : concrete (context_for F) ty = some (.scalar (.int k)))
    (reads : Language.traverse (Denotation.read (context_for F) l) [a,b] = some vs)
    (types : ArgumentTypes D [.scalar (.int k),.scalar (.int k)] vs)
    (ev : evaluate (context_for F) l (.binary op ty a b) = gives v) :
    ∃ u w, Denotation.read (context_for F) l a = some (.int k u) ∧
      Denotation.read (context_for F) l b = some (.int k w) ∧
      v = .bool (if u = w then decide (op = .eq) else !decide (op = .eq)) := by
  cases types with
  | cons ha rest =>
    cases rest with
    | cons hb done =>
      cases done
      obtain ⟨u,rfl⟩ := integer_input ha
      obtain ⟨w,rfl⟩ := integer_input hb
      cases left : Denotation.read (context_for F) l a <;>
        cases right : Denotation.read (context_for F) l b <;>
        simp [Language.traverse,left,right,Language.bind] at reads
      obtain ⟨rfl,rfl⟩ := reads
      refine ⟨u,w,rfl,rfl,?_⟩
      have eq : eqb_IntTy k k = true := by cases k <;> rfl
      rcases test with rfl | rfl <;>
        simp [evaluate,read_as,left,right,(has_type_iff t).mpr ha,only_if,Language.bind,
          binary_value,eq,int_binary,comparison,binary_mode,gives_in,gives,integerEquality] at ev <;>
        subst v <;> by_cases e : u = w <;> simp [e]

def excluded (q : State) (i : Local) : List Value :=
  match q.links i [] with
  | some (.excludes vs) => vs
  | _ => []

def equalityCases (q : State) (x i : Local) (v : Value) (positive : Bool) : List Refinements :=
  [[.values x [.bool positive]],
   [.values x [.bool (!positive)],.excludes i [] (v :: excluded q i)]]

theorem equalityCases_sound {op k ty a b z}
    (test : op = BinaryOp.eq ∨ op = .ne)
    (t : concrete (context_for F) ty = some (.scalar (.int k)))
    (form : EqualityTest F q a b k i z)
    (live : q.live i) (fresh : i ≠ x) :
    Classifies F q x (.assign x (.binary op ty a b)) [a,b]
      [.scalar (.int k),.scalar (.int k)] (equalityCases q x i (.int k z) (decide (op = .eq))) := by
  intro l vs v facts reads types result
  obtain ⟨u,w,left,right,rfl⟩ := equalityResult test t reads types (result _ rfl rfl)
  by_cases eq : u = w
  · refine ⟨_,.head _,?_⟩
    simp [Observed,Refinement.holds,enable,Denotation.update,eqb,eq]
  · have away : l i ≠ some (.int k z) := by
      rcases form with ⟨rfl,fixed⟩ | ⟨rfl,fixed⟩
      · cases Option.some.inj (right.symm.trans (Results.fixed_read facts fixed))
        change l i = _ at left
        simp [left,eq]
      · cases Option.some.inj (left.symm.trans (Results.fixed_read facts fixed))
        change l i = _ at right
        simp [right,Ne.symm eq]
    have prior : ∀ a ∈ excluded q i, l i ≠ some a := by
      unfold excluded
      split
      · next vs h => exact facts.excluded i [] vs h
      · simp
    refine ⟨_,.tail _ (.head _),?_⟩
    simp [Observed,Refinement.holds,enable,Denotation.update,eqb,eq,live,fresh,away,
      Storage.Linear.follow]
    exact prior

/-- For a new comparison retain the source component of the operand.
    Merely copying its old bound would lose the link needed to prove a
    stronger one at the successor. Other uses can keep the bound itself. -/
def measured (x : Local) : Body → Bool
  | .seq (.assign _ (.binary op _ a b)) _ =>
    compareOp op && (a == .copy x || b == .copy x)
  | _ => false

/-- Retain the identity of the length when a later subtraction needs
    its exact relation to the original header. -/
def subtracted (x : Local) : Body → Bool
  | .seq (.assign _ (.binary (.sub .strict) .usize (.copy y) _)) _ => x == y
  | .seq (.assign _ (.extract ..)) (.seq (.assign _ (.binary (.sub .strict) .usize (.copy y) _)) _) => x == y
  | _ => false

def capped (q : State) (i : Local) (k : IntTy) (limit : Nat) :=
  ∀ l, q.Facts l → ∃ a : Nat, a ≤ limit ∧ l i = some (.int k (.pos a))

/-- Use the live end of an inequality, including one recovered from
    the result of subtracting two ordered operands. -/
def ceilingAt (q : State) (i : Local) (k : IntTy) :
    Option (Σ n, PLift (capped q i k n)) := do
  match link : q.links i [] with
  | some (.upper t n) =>
    if h : t = k then return ⟨n,⟨by
      subst t
      exact fun _ facts => facts.upper _ _ _ _ link⟩⟩
    else none
  | some (.distance a trail t gap) =>
    let some (.upper _ n) ← pure (q.links a trail) | none
    if h : t = k ∧ q.live a = true ∧ q.links a trail = some (.upper k n) then
      return ⟨n,⟨by
        obtain ⟨rfl,live,upper⟩ := h
        intro l facts
        obtain ⟨u,d,val,source,_⟩ := facts.distance _ _ _ _ _ _ link live
        obtain ⟨v,le,read⟩ := facts.upper _ _ _ _ upper
        cases Option.some.inj (read.symm.trans source)
        exact ⟨u,by omega,val⟩⟩⟩
    else none
  | _ => none

theorem underLimit {op ty a b k n bound how}
    (cmp : compareOp op = true) (unsigned : is_signed k = false)
    (t : concrete (context_for F) ty = some (.scalar (.int k)))
    (form : Measures F q op a b k i n how)
    (cap : capped q i k bound) (lt : bound < n) :
    Classifies F q x (.assign x (.binary op ty a b)) [a,b]
      [.scalar (.int k),.scalar (.int k)] [[.values x [.bool (compareNatural how 0 n)]]] := by
  intro l vs v facts reads types result
  obtain ⟨m,get,rfl⟩ := tested unsigned t cmp form facts reads types (result _ rfl rfl)
  obtain ⟨u,le,read⟩ := cap l facts
  cases Option.some.inj (read.symm.trans get)
  have val : compareNatural how m n = compareNatural how 0 n := by
    cases how <;> simp [compareNatural] <;> omega
  simp [Observed,Refinement.holds,Denotation.update,eqb,enable,val]

def limitsAbove (op : BinaryOp) (bit : Bool) : Bool :=
  match op with
  | .lt | .le => bit
  | .gt | .ge => !bit
  | _ => false

def limits (x r : Local) (path : Trail) (how : BinaryOp) (k : IntTy) (n : Nat)
    (bit : Bool) : Refinements :=
  [.values x [.bool bit], if limitsAbove how bit then .upper r path k n else .lower r path k n]

theorem splitLimits {op ty a b k n r path how}
    (cmp : compareOp op = true) (unsigned : is_signed k = false)
    (t : concrete (context_for F) ty = some (.scalar (.int k)))
    (form : Measures F q op a b k i n how) (order : orderTest how)
    (source : q.links i [] = some (.same r path)) (live : q.live r) (ne : r ≠ x) :
    Classifies F q x (.assign x (.binary op ty a b)) [a,b]
      [.scalar (.int k),.scalar (.int k)] ([false,true].map (limits x r path how k n)) := by
  intro l vs v facts reads types result
  obtain ⟨m,get,rfl⟩ := tested unsigned t cmp form facts reads types (result _ rfl rfl)
  have hs : Storage.Linear.follow (l r) path = some (.int k (.pos m)) :=
    (facts.same _ _ _ _ source live).symm.trans get
  let bit := compareNatural how m n
  have mem : bit ∈ [false,true] := by cases h : bit <;> simp
  have bounded : if limitsAbove how bit then m ≤ n else n ≤ m := by
    cases how <;> try contradiction
    all_goals simp [limitsAbove,bit,compareNatural] <;> (try split) <;> omega
  refine ⟨_,List.mem_map_of_mem (f := limits x r path how k n) mem,?_⟩
  by_cases h : limitsAbove how bit = true
  · simp only [h,↓reduceIte] at bounded
    simp only [limits,h,↓reduceIte]
    simp [Observed,Refinement.holds,enable,Denotation.update,eqb,ne,live,hs,bounded,bit]
  · simp [h] at bounded
    simp [limits,h]
    simp [Observed,Refinement.holds,enable,Denotation.update,eqb,ne,live,hs,bounded,bit]

def keep (q : State) (i : Local) (path : Trail) (x : Local) (tail : Body) : Bool :=
  match q.links i path with
  | some (.number ..) | some (.same ..) => true
  | some (.lower ..) => !measured x tail
  | _ => false

/-- Preserve the identity of a copied scalar component. The associated
    equality is invalidated whenever its source register is replaced. -/
def classify (F : Frame D) (q : State) (x : Local) (tail : Body) :
    (stmt : Statement) → (ops : List Operand) → (params : List Concrete) →
    Option (Σ groups, PLift (Classifies F q x stmt ops params groups))
  | .assign dst (.intrinsic .addr [.copy i]),ops,params => do
    let .seq (.assign _ (.binary op _ _ _)) _ := tail | none
    guard (compareOp op)
    let (a,trail) := match q.links i [] with
      | some (.same r p) => (r,p)
      | _ => (i,[])
    -- Keep a tracked pointer's read contract across an address test.
    guard (!(q.links a trail matches some (.graph ..)))
    if h : dst = x ∧ ops = [.copy i] ∧ params = [.scalar .raw_pointer] ∧
        ((i = a ∧ trail = []) ∨ q.links i [] = some (.same a trail)) ∧ q.live a = true ∧ a ≠ x then
      return ⟨addressCases D x a trail,⟨by
        obtain ⟨rfl,rfl,rfl,src,live,fresh⟩ := h
        exact addressCases_sound src live fresh⟩⟩
    else none
  | .assign dst (.operand (.copy i)),ops,params => do
    if let .seq (.assign _ (.intrinsic .addr [.copy a])) _ := tail then
      if h : a = x ∧ dst = x ∧ ops = [.copy i] ∧ i ≠ x then
        return ⟨[[.same x [] i []]],⟨by rw [h.2.1,h.2.2.1]; exact copy h.2.2.2⟩⟩
    let .seq (.assign y (.extract (.copy a) k j)) after := tail | none
    guard (a == x && !keep q i [(k,j)] y after)
    guard (local_type F y = some (.scalar (.int (word D))))
    if h : dst = x ∧ ops = [.copy i] ∧ i ≠ x then
      return ⟨[ [.same x [(k,j)] i [(k,j)]] ],⟨by rw [h.1,h.2.1]; exact copy h.2.2⟩⟩
    else none
  | .assign dst (.extract (.copy i) k j),ops,params => do
    guard (!keep q i [(k,j)] x tail)
    guard (local_type F x = some (.scalar (.int (word D))))
    if h : dst = x ∧ ops = [.copy i] ∧ i ≠ x then
      return ⟨[ [.same x [] i [(k,j)]] ],⟨by rw [h.1,h.2.1]; exact field h.2.2⟩⟩
    else none
  | .assign dst (.binary (.sub .strict) .usize (.copy i) y),ops,params => do
    let ⟨r,proof⟩ ← difference F q x i y
    if h : dst = x ∧ ops = [.copy i,y] ∧ params = [.scalar (.int (word D)),.scalar (.int (word D))] then
      return ⟨[[r]],⟨by rw [h.1,h.2.1,h.2.2]; exact proof.down.post⟩⟩
    else none
  | .assign dst (.binary op ty a b),ops,params => do
    match t : concrete (context_for F) ty with
    | some (.scalar (.int k)) =>
      if is_signed k then
        if test : op = BinaryOp.eq ∨ op = .ne then
          let ⟨(i,z),proof⟩ ← equalityTest F q a b k
          guard ((q.links i []).all fun r => r matches .excludes _)
          if h : dst = x ∧ ops = [a,b] ∧ params = [.scalar (.int k),.scalar (.int k)] ∧
              q.live i = true ∧ i ≠ x then
            return ⟨equalityCases q x i (.int k z) (decide (op = .eq)),⟨by
              rw [h.1,h.2.1,h.2.2.1]
              exact equalityCases_sound test t proof.down h.2.2.2.1 h.2.2.2.2⟩⟩
        failure
      if let (.copy i,.copy j) := (a,b) then
        if let (some (.same r []),some (.same s [])) := (q.links i [],q.links j []) then
          if h : dst = x ∧ a = .copy i ∧ b = .copy j ∧ ops = [.copy i,.copy j] ∧
              params = [.scalar (.int k),.scalar (.int k)] ∧ orderTest op = true ∧
              compareOp op = true ∧ is_signed k = false ∧ q.links i [] = some (.same r []) ∧
              q.links j [] = some (.same s []) ∧ q.live r = true ∧ q.live s = true ∧
              r ≠ x ∧ s ≠ x then
            return ⟨orders x r s k op,⟨by
              obtain ⟨rfl,rfl,rfl,rfl,rfl,test,cmp,unsigned,l,r,la,lb,na,nb⟩ := h
              exact establishesRelation test cmp unsigned t l r la lb na nb⟩⟩
      if let (.lt,.copy i,.copy j) := (op,a,b) then
        if (Results.fixed q i).isNone then
          if let some (.same r path) := q.links j [] then
            if h : dst = x ∧ op = .lt ∧ a = .copy i ∧ b = .copy j ∧
                ops = [.copy i,.copy j] ∧ params = [.scalar (.int k),.scalar (.int k)] ∧
                is_signed k = false ∧ q.links j [] = some (.same r path) ∧
                q.live r = true ∧ q.live i = true ∧ r ≠ x ∧ i ≠ x then
              return ⟨ordered x i r path k,⟨by
                obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,unsigned,link,live,other,ne,fresh⟩ := h
                exact establishesOrder unsigned t link live other ne fresh⟩⟩
      guard (compareOp op && !is_signed k)
      let ⟨⟨i,n,how⟩,check⟩ ← measure F q op a b k
      if ok : dst = x ∧ ops = [a,b] ∧ params = [.scalar (.int k),.scalar (.int k)] ∧
          compareOp op = true ∧ is_signed k = false then
        if let some ⟨u,cap⟩ := ceilingAt q i k then
          if lt : u < n then
            return ⟨[[.values x [.bool (compareNatural how 0 n)]]],⟨by
              obtain ⟨rfl,rfl,rfl,cmp,un⟩ := ok
              exact underLimit cmp un t check.down cap.down lt⟩⟩
        if let some (.same r path) := q.links i [] then
          if q.remembered r then
            if ready : orderTest how = true ∧ q.links i [] = some (.same r path) ∧
                q.live r = true ∧ r ≠ x then
              return ⟨[false,true].map (limits x r path how k n),⟨by
                obtain ⟨rfl,rfl,rfl,cmp,un⟩ := ok
                exact splitLimits cmp un t check.down ready.1 ready.2.1 ready.2.2.1 ready.2.2.2⟩⟩
      let (r,path) := match q.links i [] with
        | some (.same a p) => (a,p)
        | _ => (i,[])
      guard ((q.links r path).all fun v => v matches .lower ..)
      if h : dst = x ∧ ops = [a,b] ∧ params = [.scalar (.int k),.scalar (.int k)] ∧
          compareOp op = true ∧ is_signed k = false ∧
          ((i = r ∧ path = []) ∨ q.links i [] = some (.same r path)) ∧
          q.live r = true ∧ r ≠ x then
        let ⟨lo,prior⟩ := lengthBound q r path k
        return ⟨(guardBits how n lo).map (guarded x r path how k n lo),⟨by
          obtain ⟨rfl,rfl,rfl,cmp,unsigned,source,live,ne⟩ := h
          exact splitGuard cmp unsigned t check.down source prior.down live ne⟩⟩
      else none
    | _ => none
  | _,_,_ => none

end Rust.Coverage.Ranges
